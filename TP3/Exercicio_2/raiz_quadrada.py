# /// script
# dependencies = ["marimo", "z3-solver"]
# requires-python = ">=3.14"
# ///

import marimo

__generated_with = "0.26.0"
app = marimo.App(width="medium")

with app.setup:
    import marimo as mo
    import z3
    from math import isqrt


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 1. CFA

    O programa começa em `system`, em cada iteração do ciclo testa se o próximo quadrado $s \leq n$. Dividimos o ciclo em si em duas "partições" porque a soma $s + t$ usa o valor de $t$ já atualizado.
    """)


@app.cell
def _():
    mo.mermaid("""
    flowchart TD
        system(["system<br/>Ler n com 0 <= n < B<br/>r, s, t = 0, 1, 1"])
        condicao{"condicao<br/>s <= n ?"}
        candidato["candidato<br/>r = r + 1<br/>t = t + 2"]
        soma["soma<br/>s = s + t"]
        stop(["stop<br/>Devolver r"])
        error(["error<br/>Overflow na soma"])

        system --> condicao
        condicao --> |True| candidato
        condicao --> |False| stop
        candidato --> |"s + t <= 2^w - 1"| soma
        candidato --> |"s + t > 2^w - 1"| error
        soma --> condicao
    """)


@app.function
def bv(valor, w):
    return z3.BitVecVal(valor, w)


@app.function
def percurso(n, s, t, w, tipo):
    if (tipo == "BitVec"):
        continua = z3.ULE(s, n)
        soma_cabe = z3.BVAddNoOverflow(s, t, False)
    else:
        continua = (s <= n)
        soma_cabe = (s + t <= 2**w - 1)

    sempre = True

    return {
        "system": {"condicao": sempre},
        "condicao": {"candidato": continua, "stop": z3.Not(continua)},
        "candidato": {"soma": soma_cabe, "error": z3.Not(soma_cabe)},
        "soma": {"condicao": sempre},
        "stop": {},
        "error": {},
    }


@app.function
def estado(nome, w, tipo):
    variaveis = {}

    for campo in ("n", "r", "s", "t"):
        nome_z3 = f"{nome}_{campo}"

        if (tipo == "Int"):
            variaveis[campo] = z3.Int(nome_z3)
        elif (tipo == "BitVec"):
            variaveis[campo] = z3.BitVec(nome_z3, w)
        else:
            raise ValueError("Tipo inváldio, permitidos: Int | BitVec")

    return variaveis


@app.function
def update(local, prev, w, tipo):
    next = prev.copy()

    if (local == "system"):
        if (tipo == "BitVec"):
            zero, um = bv(0, w), bv(1, w)
        else:
            zero, um = 0, 1

        next["r"], next["s"], next["t"] = zero, um, um

    elif (local == "candidato"):
        next["r"] = prev["r"] + 1
        next["t"] = prev["t"] + 2

    elif (local == "soma"):
        next["s"] = prev["s"] + prev["t"]

    elif (local not in ("condicao", "stop", "error")):
        raise ValueError(f"Local Inválido: {local}")

    return next


@app.function
def init_valido(n, w, B, tipo):
    maior = min(B - 1, 2**w - 1)

    if (maior < 0):
        return False

    if (tipo == "BitVec"):
        return z3.ULE(n, bv(maior, w))

    return z3.And(n >= 0, n <= maior)


@app.function
def T(local, prev, next, w, B, tipo):
    expected = update(local, prev, w, tipo)
    condicoes = []

    for campo in prev:
        condicoes.append(next[campo] == expected[campo])

    if (local == "system"):
        condicoes.append(init_valido(prev["n"], w, B, tipo))

    return z3.And(condicoes)


@app.function
def init_cfa(w, B, tipo):
    if (w < 2 or w & 1):
        raise ValueError("w tem de ser positivo e par")

    prev = estado("prev", w, tipo)
    next = estado("next", w, tipo)

    ramos_prev = percurso(prev["n"], prev["s"], prev["t"], w, tipo)
    ramos_next = percurso(next["n"], next["s"], next["t"], w, tipo)

    transicoes = {}
    for local in ramos_prev:
        transicoes[local] = T(local, prev, next, w, B, tipo)

    def wp(local, Q):
        saidas = list(next.values())
        return z3.ForAll(saidas, z3.Implies(transicoes[local], Q))

    return {
        "w": w,
        "B": B,
        "tipo": tipo,
        "prev": prev,
        "next": next,
        "locais": list(ramos_prev),
        "ramos_prev": ramos_prev,
        "ramos_next": ramos_next,
        "T": transicoes,
        "wp": wp,
    }


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Como representamos o CFA

    Cada caixinha do diagrama corresponde a um local do programa.
    A função `update` diz o que muda dentro de cada caixa e `percurso` indica quando podemos seguir cada seta. Em `candidato` atualizamos $r$ e $t$. Só depois verificamos se $s + t$ cabe em $w$ bits, porque a soma aqui já usa o novo valor de $t$.

    A relação $T$ verifica se os valores à saída da caixa correspondem aos valores esperados. A função `wp` permite fazer a pergunta ao contrário: o que tem de ser verdade à entrada para garantir uma condição à saída?

    Em `BitVec`, usamos `BVAddNoOverflow` para saber se $s + t$ cabe nos $w$ bits antes de guardar a soma. Se somássemos primeiro, o resultado podia dar a volta antes e esconder o overflow.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 2. Sistemas de CHCs

    Construímos dois sistemas a partir das mesmas setas do CFA. A diferença é o momento em que olhamos para os valores de cada caixinha:

    - Na versão **pré**, olhamos para a entrada das caixas. Para passar de uma caixa para a seguinte, aplicamos a atualização da primeira e testamos a guarda com os valores atualizados.
    - Na versão **pós**, olhamos para a saída das caixas. Como a primeira caixa já fez a sua atualização, testamos logo a guarda. Se pudermos seguir essa seta, aplicamos a atualização da caixa seguinte.

    Por exemplo, ao sair de `candidato` a guarda da soma tem de usar o novo $t$. Na versão pré temos de calcular esse $t$ primeiro, na versão pós já o temos.

    Cada sistema tem nove cláusulas totais: uma para cada uma das seis setas, uma para a entrada em `system`, uma para garantir que a raiz está certa em `stop` e outra para impedir que se chegue a `error`.

    Para verificar $r^2 \leq n < (r+1)^2$ em `BitVec`, alargamos os valores antes de fazer as contas. No pior caso, $r+1=2^w$, logo o seu quadrado é $2^{2w}$ e precisamos de $2w+1$ bits.
    """)


@app.function
def init_predicados(cfa, prefixo):
    if (cfa["tipo"] == "BitVec"):
        tipo = z3.BitVecSort(cfa["w"])
    else:
        tipo = z3.IntSort()

    predicados = {}

    for local in cfa["locais"]:
        nome = f"{prefixo}_{local}"
        predicados[local] = z3.Function(nome, tipo, tipo, tipo, tipo, z3.BoolSort())

    return predicados


@app.function
def pos_condicao(X, w, tipo):
    r = X["r"]
    n = X["n"]

    if (tipo == "BitVec"):
        r = z3.ZeroExt(w + 1, r)
        n = z3.ZeroExt(w + 1, n)

        return z3.And(
            z3.ULE(r * r, n),
            z3.ULT(n, (r + 1) * (r + 1)),
        )

    return z3.And(r * r <= n, n < (r + 1) * (r + 1))


@app.function
def sistema_chcs(cfa, pre):
    prev = cfa["prev"]
    next = cfa["next"]
    antes = list(prev.values())
    depois = list(next.values())

    if (pre):
        predicados = init_predicados(cfa, "P")
        ramos = cfa["ramos_next"]
    else:
        predicados = init_predicados(cfa, "Q")
        ramos = cfa["ramos_prev"]

    clausulas = {}

    for origem, destinos in ramos.items():
        for destino, guarda in destinos.items():
            if (pre):
                transicao = cfa["T"][origem]
            else:
                transicao = cfa["T"][destino]

            corpo = z3.And(predicados[origem](*antes), transicao, guarda)
            nome = f"{origem} -> {destino}"
            clausulas[nome] = z3.Implies(corpo, predicados[destino](*depois))

    if (pre):
        clausulas["entrada"] = predicados["system"](*antes)
    else:
        clausulas["entrada"] = z3.Implies(cfa["T"]["system"], predicados["system"](*depois))

    correto = pos_condicao(prev, cfa["w"], cfa["tipo"])
    resultado_errado = z3.And(predicados["stop"](*antes), z3.Not(correto))
    clausulas["resultado"] = z3.Implies(resultado_errado, False)
    clausulas["seguranca"] = z3.Implies(predicados["error"](*antes), False)

    return {
        "cfa": cfa,
        "predicados": predicados,
        "variaveis": antes + depois,
        "clausulas": clausulas,
    }


@app.function
def chcs_pre(cfa):
    return sistema_chcs(cfa, True)


@app.function
def chcs_pos(cfa):
    return sistema_chcs(cfa, False)


@app.function
def validar_modelo(chcs, modelo, timeout):
    variaveis = list(chcs["cfa"]["prev"].values())
    argumentos = []

    for i, variavel in enumerate(variaveis):
        argumento = z3.Var(i, variavel.sort())
        argumentos.append((variavel, argumento))

    assercoes = {}
    substituicoes = []

    for local, predicado in chcs["predicados"].items():
        modelo.eval(predicado(0, 0, 0, 0), model_completion=True)
        formula = modelo.eval(predicado(*variaveis))
        assercoes[local] = formula

        formula_com_argumentos = z3.substitute(formula, *argumentos)
        substituicoes.append((predicado, formula_com_argumentos))

    validacao = {}

    for nome, clausula in chcs["clausulas"].items():
        teste = z3.Solver()
        teste.set(timeout=timeout)

        clausula_do_modelo = z3.substitute_funs(clausula, *substituicoes)
        teste.add(z3.Not(clausula_do_modelo))
        validacao[nome] = str(teste.check())

    return assercoes, validacao


@app.function
def spacer(chcs, timeout):
    from time import perf_counter

    solver = z3.SolverFor("HORN")
    solver.set(timeout=timeout)

    for clausula in chcs["clausulas"].values():
        solver.add(z3.ForAll(chcs["variaveis"], clausula))

    inicio = perf_counter()
    estado = solver.check()
    segundos = round(perf_counter() - inicio, 3)
    resultado = {"estado": str(estado), "segundos": segundos}

    if (estado == z3.unknown):
        resultado["motivo"] = solver.reason_unknown()

    elif (estado == z3.unsat):
        cfa = chcs["cfa"]
        n = B_max(cfa["w"])

        if (n < cfa["B"]):
            traco = simular(n, cfa["w"])
            if (traco[-1][0] == "error" and validar_traco(cfa, traco)):
                resultado["contraexemplo"] = traco

    elif (estado == z3.sat):
        modelo = solver.model()
        assercoes, validacao = validar_modelo(chcs, modelo, timeout)
        resultado["modelo"] = assercoes
        resultado["validacao"] = validacao

    return resultado


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 3. Maior limite seguro

    O maior valor que cabe em $w$ bits é $M=2^w-1$. E portanto queremos saber até que valor de `n` conseguimos correr o ciclo sem tentar guardar um quadrado maior do que $M$.

    No início de cada teste do ciclo, `r` é a raiz que já encontrámos e `s` é o próximo quadrado a testar. Por isso temos $r^2 \leq n$ e $s=(r+1)^2$. Também temos $t=2r+1$. Quando entramos no ciclo, aumentamos `r` em 1 e `t` em 2. Ao somar o novo `t` a `s`, obtemos o quadrado: $(r+2)^2$.

    Se tomarmos o $k$ como $k=2^{w/2}-1$. O quadrado $k^2$ ainda cabe mas $(k+1)^2=2^w$ já ultrapassa $M$.

    - Se $n<k^2$, só entramos no ciclo quando $(r+1)^2 \leq n < k^2$. Logo $r+2 \leq k$ e o próximo quadrado ainda cabe.
    - Se $n=k^2$, chegamos a `s` igual a `n`. Como a guarda é $s \leq n$, entramos **mais uma vez**. É aí que tentamos calcular $(k+1)^2$ e chegamos a `error`.

    Os incrementos de `r` e `t` também cabem. Quando entramos no corpo, $r+1 \leq k$, portanto o novo `r` é no máximo $k$ e o novo `t` é no máximo $2k+1 \leq M$.

    Então o primeiro `n` que dá erro é $k^2$. Como é pedido $n<B$, o maior limite seguro é $B_{\max}(w)=k^2$. Com 4 bits, por exemplo, $B_{\max}=9$: até `n = 8` é seguro e `n = 9` já dá erro.

    Quando chegamos a `stop`, sabemos que $r^2 \leq n$ e que o próximo quadrado já é maior que `n`. E é mesmo essa condição que queríamos: $r^2 \leq n < (r+1)^2$
    """)


@app.function
def B_max(w):
    if (w < 2 or w & 1):
        raise ValueError("w tem de ser positivo e par")

    k = 2 ** (w // 2) - 1
    return k * k


@app.function
def simular(n, w):
    maior = 2**w - 1
    if (not 0 <= n <= maior):
        raise ValueError("n tem de caber em w bits")

    traco = [("system", (n, 0, 0, 0))]
    r, s, t = 0, 1, 1

    while True:
        traco.append(("condicao", (n, r, s, t)))
        if (s > n):
            traco.append(("stop", (n, r, s, t)))
            return traco

        traco.append(("candidato", (n, r, s, t)))
        r, t = r + 1, t + 2

        if (s + t > maior):
            traco.append(("error", (n, r, s, t)))
            return traco

        traco.append(("soma", (n, r, s, t)))
        s = s + t


@app.function
def validar_traco(cfa, traco):
    if (not traco):
        return False

    if (traco[0][0] != "system" or traco[-1][0] not in ("stop", "error")):
        return False

    w = cfa["w"]
    maior = 2**w - 1

    for i in range(len(traco) - 1):
        origem, antes = traco[i]
        destino, depois = traco[i + 1]

        ramos = cfa["ramos_next"].get(origem, {})
        if (destino not in ramos):
            return False

        trocas = []
        estados = [(cfa["prev"], antes), (cfa["next"], depois)]

        for estado_z3, valores in estados:
            if (len(valores) != 4):
                return False

            for simbolo, valor in zip(estado_z3.values(), valores):
                if (valor < 0 or valor > maior):
                    return False

                if (cfa["tipo"] == "BitVec"):
                    constante = bv(valor, w)
                else:
                    constante = z3.IntVal(valor)

                trocas.append((simbolo, constante))

        passo = z3.And(cfa["T"][origem], ramos[destino])
        passo_com_valores = z3.substitute(passo, *trocas)
        if (not z3.is_true(z3.simplify(passo_com_valores))):
            return False

    return True


@app.function
def testar_largura(w):
    primeiro_erro = None

    for n in range(2**w):
        traco = simular(n, w)
        local, valores = traco[-1]

        if (local == "stop"):
            r = valores[1]
            assert r == isqrt(n)
        elif (primeiro_erro is None):
            primeiro_erro = n

    B = B_max(w)
    assert primeiro_erro == B

    traco = simular(B, w)
    assert traco[-1][0] == "error"

    for tipo in ("Int", "BitVec"):
        cfa_com_erro = init_cfa(w, B + 1, tipo)
        cfa_seguro = init_cfa(w, B, tipo)

        assert validar_traco(cfa_com_erro, traco)
        assert not validar_traco(cfa_seguro, traco)

    return {
        "w": w,
        "entradas testadas": 2**w,
        "primeiro erro": primeiro_erro,
    }


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Contraexemplo com quatro bits
    Com $B=10$, a entrada $n=9$ é válida. Na última passagem por `candidato`, o novo ímpar é 7 e a soma $9+7=16$ ultrapassa 15. Cada linha da tabela contém os valores à entrada da caixa indicada.
    """)


@app.cell
def _():
    traco = simular(9, 4)
    cfa = init_cfa(4, 10, "BitVec")
    assert validar_traco(cfa, traco)

    _linhas = []
    for _local, (n, r, s, t) in traco:
        _linhas.append({"local": _local, "n": n, "r": r, "s": s, "t": t})

    mo.ui.table(_linhas, pagination=False)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 4. Terminação
    Usamos a função de ranking $\rho=n-r$ em inteiros matemáticos. Num estado ativo, $r\geq0$ e $r^2\leq n$ implicam $r\leq n$. Em cada volta completa, $n$ mantém-se e $r$ aumenta um. Assim o ranking começa não negativo e desce exatamente uma unidade. Para voltar de novo ao corpo teria de continuar não negativo. Como não existe uma sequência infinita estritamente decrescente de naturais, o ciclo termina. Quando a soma transborda, chegamos diretamente ao terminal `error`.

    Verificamos o invariante por inicialização e preservação e testamos a pós-condição em `stop`. Com $B=B_{max}$ verificamos ainda que a guarda do erro é impossível. Para a terminação usamos também $B=2^w$, que admite todas as entradas. Duas cláusulas de Horn proíbem um ranking negativo num estado ativo e uma volta sem descida. Usamos a representação `Int` para estas identidades matemáticas; a verificação de capacidade dos incrementos e a guarda da soma justificam a passagem à execução com bits.
    """)


@app.function
def inv_ciclo(X, w, B):
    n, r = X["n"], X["r"]
    s, t = X["s"], X["t"]
    maximo = 2**w - 1

    return z3.And(
        init_valido(n, w, B, "Int"),
        r >= 0,
        r * r <= n,
        s == (r + 1) * (r + 1),
        s <= maximo,
        t == 2 * r + 1,
    )


@app.function
def rho(X):
    return X["n"] - X["r"]


@app.function
def provar_ciclo(w, B, timeout=3000):
    cfa = init_cfa(w, B, "Int")
    antes = cfa["prev"]
    maximo = 2**w - 1

    inicial = update("system", antes, w, "Int")
    candidato = update("candidato", antes, w, "Int")
    depois = update("soma", candidato, w, "Int")

    entra_no_ciclo = cfa["ramos_prev"]["condicao"]["candidato"]
    ramos_candidato = percurso(candidato["n"], candidato["s"], candidato["t"], w, "Int")
    soma_cabe = ramos_candidato["candidato"]["soma"]

    invariante = inv_ciclo(antes, w, B)
    ativo = z3.And(invariante, entra_no_ciclo)
    volta_completa = z3.And(ativo, soma_cabe)

    entrada_valida = init_valido(antes["n"], w, B, "Int")
    incrementos_cabem = z3.And(candidato["r"] <= maximo, candidato["t"] <= maximo)
    sai_do_ciclo = z3.And(invariante, z3.Not(entra_no_ciclo))

    obrigacoes = {
        "inicializacao": z3.Implies(entrada_valida, inv_ciclo(inicial, w, B)),
        "preservacao": z3.Implies(volta_completa, inv_ciclo(depois, w, B)),
        "incrementos cabem": z3.Implies(ativo, incrementos_cabem),
        "stop correto": z3.Implies(sai_do_ciclo, pos_condicao(antes, w, "Int")),
    }

    if (B <= B_max(w)):
        obrigacoes["error inacessivel"] = z3.Implies(ativo, soma_cabe)

    resultados = {}
    for nome, formula in obrigacoes.items():
        solver = z3.Solver()
        solver.set(timeout=timeout)
        solver.add(z3.Not(formula))
        resultados[nome] = str(solver.check())

    solver_ranking = z3.SolverFor("HORN")
    solver_ranking.set(timeout=timeout)

    ranking_negativo = z3.And(ativo, rho(antes) < 0)
    ranking_nao_desce = z3.And(volta_completa, rho(depois) >= rho(antes))

    for erro in (ranking_negativo, ranking_nao_desce):
        clausula = z3.Implies(erro, False)
        solver_ranking.add(z3.ForAll(list(antes.values()), clausula))

    resultados["CHCs de ranking"] = str(solver_ranking.check())
    return resultados


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Validação das provas
    Nas primeiras colunas, pedimos ao Z3 um exemplo em que a propriedade falhe. Se der `unsat`, esse exemplo não existe. Na última coluna, verificamos as duas regras do ranking em conjunto. Aqui o resultado esperado é `sat`: o ranking é pelo menos zero enquanto o ciclo está ativo e desce em cada volta completa.
    """)


@app.cell
def _():
    _linhas = []

    for _w in (2, 4, 6, 8, 10, 12, 32, 64):
        for B in (B_max(_w), 2**_w):
            linha = {"w": _w, "B": str(B)}
            linha.update(provar_ciclo(_w, B))
            _linhas.append(linha)

    mo.ui.table(_linhas, pagination=False)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Execução direta
    Para cada largura par de 2 a 12 bits, percorremos todos os valores representáveis de $n$. Comparamos cada execução que chega a `stop` com `math.isqrt` e confirmamos o primeiro erro. Para a entrada de fronteira, validamos cada passo do traço contra as guardas e a relação $T$ nos dois tipos.
    """)


@app.cell
def _():
    _linhas = []
    for _w in range(2, 13, 2):
        _linhas.append(testar_largura(_w))

    mo.ui.table(_linhas, pagination=False)


@app.function
def experiencias(timeout):
    tabela = []
    detalhes = {}

    for w in (2, 4, 6, 8):
        limite = B_max(w)
        for B in (limite, limite + 1):
            for tipo in ("BitVec", "Int"):
                cfa = init_cfa(w, B, tipo)

                for nome in ("pre", "pos"):
                    if (nome == "pre"):
                        chcs = chcs_pre(cfa)
                    else:
                        chcs = chcs_pos(cfa)

                    resultado = spacer(chcs, timeout)
                    detalhes[w, B, tipo, nome] = resultado

                    validadas = ""
                    if (resultado["estado"] == "sat"):
                        respostas = list(resultado["validacao"].values())
                        quantas = respostas.count("unsat")
                        validadas = f"{quantas}/{len(respostas)}"

                    tabela.append({
                        "w": w,
                        "B": B,
                        "tipo": tipo,
                        "sistema": nome,
                        "estado": resultado["estado"],
                        "segundos": resultado["segundos"],
                        "validadas": validadas,
                        "motivo": resultado.get("motivo", ""),
                    })

    return tabela, detalhes


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Experiências com o Spacer
    Usamos o mesmo timeout de 1000 ms por consulta e testamos os dois lados do limite para 2, 4, 6 e 8 bits, demos um segundo a cada consulta para comparar todos os casos com o mesmo limite e conseguir correr a tabela toda em pouco tempo. Com `sat`, confirmamos separadamente as nove cláusulas do modelo. Com `unsat`, procuramos o percurso concreto na fronteira. Um `unknown` é inconclusivo; a prova por invariante acima continua a aplicar-se.
    """)


@app.cell
def _():
    tabela_chcs, detalhes_chcs = experiencias(1000)
    mo.ui.table(tabela_chcs, pagination=False)
    return (detalhes_chcs,)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    Com 2 e 4 bits, as versões pré e pós em `BitVec` deram `sat` para `B_max` e `unsat` para `B_max + 1`. Ao aumentar o limite em 1, passamos a aceitar o primeiro `n` que dá overflow.

    Com 6 e 8 bits, o tempo acabou em todos os testes. Em `Int`, só obtivemos uma resposta para o caso de 2 bits com `B_max + 1`, que deu `unsat`. Nos restantes, o Spacer devolveu `unknown`.
    """)


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ### Um modelo e as suas cláusulas
    Para inspecionar um resultado `sat`, mostramos a interpretação dos predicados e a verificação de cada cláusula do primeiro modelo encontrado.
    """)


@app.cell
def _(detalhes_chcs):
    vista = mo.md("Nenhum modelo foi devolvido com este timeout.")

    for caso, resultado in detalhes_chcs.items():
        if (resultado["estado"] == "sat"):
            modelo = []
            for _local, formula in resultado["modelo"].items():
                modelo.append({"local": _local, "asserção": str(formula)})

            regras = []
            for nome, resposta in resultado["validacao"].items():
                regras.append({"cláusula": nome, "negação": resposta})

            vista = mo.vstack([
                mo.md(f"**(w, B, tipo, sistema)** = `{caso}`"),
                mo.ui.table(modelo),
                mo.ui.table(regras),
            ])
            break

    vista


@app.cell(hide_code=True)
def _():
    mo.md(r"""
    ## 5. Bónus

    **Escala.** Na tabela `Validação das provas` usamos a mesma prova para 32 e 64 bits. Com $B=B_{\max}$, a coluna «error inacessivel» dá `unsat` em ambos. Enumerar as entradas exigiria $2^w$ simulações. O Spacer também tem de procurar um invariante com produtos de variáveis, enquanto aqui verificamos diretamente o invariante que já conhecemos.

    **Com sinal.** A entrada continua a ser não negativa. Agora o maior positivo é $M=2^{w-1}-1$. Para $w\geq4$ par, seja $k=\lfloor\sqrt M\rfloor$. Se $n<k^2$, o próximo quadrado que calculamos cabe. Com $n=k^2$, o ciclo entra mais uma vez e tenta guardar $(k+1)^2>M$. Assim, $B_{\max}=k^2$. Os incrementos de $r$ e $t$ também cabem: o maior novo ímpar é $2k+1$, que vale 5 com 4 bits e é no máximo $k^2$ a partir dos 6 bits. Por isso continuam a aplicar-se a prova do resultado e o ranking $n-r$.

    Com 2 bits há uma exceção. Para $n=1$, os estados $(r,s,t)$ no teste do ciclo são $(0,1,1)$, $(1,0,-1)$, $(-2,1,1)$, $(-1,0,-1)$ e de novo $(0,1,1)$. O incremento de `t` dá a volta antes da soma. Não há erro em $s + t$ para nenhuma das duas entradas possíveis, e qualquer $B\geq2$ admite ambas. O maior limite que garante também a terminação é $B=1$.
    """)


@app.function
def raiz_sinal(n, w):
    if (w < 2 or w & 1):
        raise ValueError("w tem de ser positivo e par")

    metade = 2**(w - 1)
    if (not 0 <= n < metade):
        raise ValueError("n tem de ser não negativo e caber com sinal")

    def guardar(valor):
        return (valor + metade) % (2 * metade) - metade

    r, s, t = 0, 1, 1
    vistos = set()
    while (s <= n):
        if ((r, s, t) in vistos):
            return "ciclo", r
        vistos.add((r, s, t))

        r, t = guardar(r + 1), guardar(t + 2)
        if (not -metade <= s + t < metade):
            return "error", r
        s += t

    return "stop", r


@app.cell
def _():
    _linhas = []
    for _w in range(2, 13, 2):
        maior = 2**(_w - 1) - 1
        limite = isqrt(maior)**2
        primeiro_erro = None

        for entrada in range(maior + 1):
            fim, raiz = raiz_sinal(entrada, _w)
            if (_w == 2 and entrada == 1):
                assert fim == "ciclo"
            elif (entrada < limite):
                assert fim == "stop" and raiz == isqrt(entrada)
            else:
                assert fim == "error"
                if (primeiro_erro is None):
                    primeiro_erro = entrada

        _linhas.append({"w": _w, "entradas testadas": maior + 1,
                        "primeiro erro": primeiro_erro})

    mo.ui.table(_linhas, pagination=False)


if __name__ == "__main__":
    app.run()
