import asyncio
import json
import subprocess
import sys
import time

import z3


def bfs(N, regenera):
    inicial = [(0, False)] * N
    inicial[0] = (0, True)
    inicial = tuple(inicial)

    fila = [inicial]
    vistos = {inicial}
    pos = 0
    encontrou_erro = False

    while (pos < len(fila)):
        estado = fila[pos]
        pos += 1
        dentro = 0

        for i, (fase, tem) in enumerate(estado):
            opcoes = []

            if (fase == 2):
                dentro += 1

            if (fase == 0):
                opcoes.append((1, tem, False))
            if (fase == 1 and tem):
                opcoes.append((2, True, False))
            if (fase == 2 or (fase == 0 and tem)):
                opcoes.append((0, False, True))
            if (regenera and fase == 1 and not tem):
                opcoes.append((1, True, False))

            for nova_fase, tem_agora, passa in opcoes:
                novo = list(estado)
                novo[i] = (nova_fase, tem_agora)

                if (passa):
                    j = (i + 1) % N
                    novo[j] = (novo[j][0], True)

                novo = tuple(novo)
                if (novo not in vistos):
                    vistos.add(novo)
                    fila.append(novo)

        if (dentro >= 2):
            encontrou_erro = True

    if (encontrou_erro):
        return "inseguro"
    return "seguro"


def dominio(variaveis):
    limites = []
    for x in variaveis:
        limites.append(z3.And(x >= 0, x <= 1))
    return z3.And(limites)


def passar_a_inteiros(s):
    bits = s.X + s.Xp
    s.X = [z3.Int("i_" + str(x)) for x in s.X]
    s.Xp = [z3.Int("i_" + str(x)) for x in s.Xp]

    trocas = []
    for bit, inteiro in zip(bits, s.X + s.Xp):
        trocas.append((bit, inteiro == 1))

    for origem, destino in s.ramos:
        atual = True
        seguinte = True

        if (origem == "anel"):
            atual = dominio(s.X)
        if (destino == "anel"):
            seguinte = dominio(s.Xp)

        regra = z3.substitute(s.ramos[origem, destino], *trocas)
        s.ramos[origem, destino] = z3.And(atual, seguinte, regra)


def spacer(s):
    X, Y = s.X, s.Xp
    tipos = [x.sort() for x in X]
    anel = z3.Function("Anel", *tipos, z3.BoolSort())
    solver = z3.SolverFor("HORN")

    inicio = s.ramos["inicio", "anel"]
    passo = s.ramos["anel", "anel"]
    erro = s.ramos["anel", "erro"]

    solver.add(z3.ForAll(Y, z3.Implies(inicio, anel(*Y))))
    solver.add(z3.ForAll(X + Y, z3.Implies(z3.And(anel(*X), passo), anel(*Y))))
    solver.add(z3.ForAll(X, z3.Implies(z3.And(anel(*X), erro), False)))

    res = solver.check()
    inv = None
    if (res == z3.sat):
        inv = solver.model().eval(anel(*X))

    stats = solver.statistics()
    consultas = None
    if ("SPACER num queries" in stats.keys()):
        consultas = stats.get_key_value("SPACER num queries")

    return str(res), inv, consultas


def tamanho(formula):
    total = 1
    for filho in formula.children():
        total += tamanho(filho)
    return total


def medir(N, variante, metodo):
    from exercicio1 import funcoes15

    _, defs = asyncio.run(funcoes15.run())
    PDR, criar_anel, criar_sf, model_check, itp, original, regeneracao, validar = defs["api15"]

    if (variante == "original"):
        transicao = original
    elif (variante == "regeneracao"):
        transicao = regeneracao
    else:
        raise ValueError(variante)

    inicio = time.perf_counter()
    inv = None

    if (metodo == "itp"):
        sf = criar_sf(N, transicao)

        try:
            res, certificado, registo = model_check(sf, itp, max_iter=16, max_maj=14)
        except RuntimeError as e:
            if ("unknown" not in str(e).lower()):
                raise
            segundos = round(time.perf_counter() - inicio, 3)
            return "unknown", segundos, None, None

        pares = set()
        for n, m, passo, nota in registo:
            pares.add((n, m))
        contador = len(pares)

        if (res == "safe"):
            inv = certificado[0]

    else:
        s = criar_anel(N, transicao)
        passar_a_inteiros(s)

        if (metodo == "pdr"):
            pdr = PDR(s, max_N=20, max_passos=2000)
            res, certificado = pdr.resolve()
            contador = pdr.N

            if (res == "sat"):
                inv = certificado["anel"]

        elif (metodo == "spacer"):
            res, inv, contador = spacer(s)

        else:
            raise ValueError(metodo)

    segundos = round(time.perf_counter() - inicio, 3)
    nos = None

    if (inv is not None):
        b = criar_anel(N, transicao)

        if (metodo != "itp"):
            trocas = []
            for inteiro, bit in zip(s.X, b.X):
                trocas.append((inteiro, z3.If(bit, 1, 0)))
            inv = z3.substitute(inv, *trocas)

        for teste in validar(b, inv):
            assert teste == z3.unsat

        nos = tamanho(z3.simplify(inv))

    nomes = {
        "safe": "seguro",
        "sat": "seguro",
        "unsafe": "inseguro",
        "unsat": "inseguro",
        "unknown": "unknown",
    }
    return nomes[res], segundos, contador, nos


def comparar(limite=60, max_n=5):
    linhas = []
    ultimo = None

    unidades = {
        "pdr": "frames",
        "itp": "pares (n,m)",
        "spacer": "consultas",
    }

    for N in range(2, max_n + 1):
        completo = True

        for variante in ("original", "regeneracao"):
            regenera = (variante == "regeneracao")
            if (regenera):
                esperado = "inseguro"
            else:
                esperado = "seguro"

            if (N <= 3):
                assert bfs(N, regenera) == esperado

            for metodo in unidades:
                cmd = [sys.executable, "-B", __file__, str(N), variante, metodo]

                try:
                    saida = subprocess.check_output(cmd, text=True, timeout=limite)
                    res, tempo, contador, nos = json.loads(saida.splitlines()[-1])
                except subprocess.TimeoutExpired:
                    res, tempo, contador, nos = "timeout", None, None, None

                if (res in ("seguro", "inseguro")):
                    assert res == esperado, (N, variante, metodo, res)
                else:
                    completo = False

                linhas.append({
                    "N": N,
                    "variante": variante,
                    "método": metodo,
                    "resultado": res,
                    "segundos": tempo,
                    "contador": contador,
                    "unidade": unidades[metodo],
                    "nós": nos,
                })

        if (not completo):
            break
        ultimo = N

    return linhas, ultimo


if __name__ == "__main__":
    if (len(sys.argv) != 4):
        sys.exit("Uso: python comparacao.py N original|regeneracao pdr|itp|spacer")

    n, variante, metodo = sys.argv[1:]
    print(json.dumps(medir(int(n), variante, metodo)))