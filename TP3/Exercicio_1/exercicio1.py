import marimo

__generated_with = "0.26.0"
app = marimo.App()


@app.cell
def _():
    from z3 import And, Or, Bool, Not, Solver, sat, substitute, unsat, BoolSort

    return And, Bool, BoolSort, Not, Or, Solver, sat, substitute


@app.cell
def _():
    import marimo as mo

    return (mo,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # TP3 — Exercício 1: exclusão mútua num anel com testemunho

    ## Modelo proposicional

    Modelámos em Z3 um anel com $N$ processos, numerados de $0$ a $N-1$.
    O modelo tem três partes. A condição $I$ diz como o anel começa, $T$ diz
    que passos pode dar e $E$ identifica os estados de erro.

    ### Estado e condição inicial

    Usámos três bits por processo. O bit $w_i$ indica que o processo está
    à espera, $c_i$ indica que está na secção crítica e $t_i$ indica que tem
    o testemunho. Quando $w_i$ e $c_i$ são falsos, o processo está inativo.

    Começamos com todos os processos inativos e só o processo 0 tem o
    testemunho. Com $N=2$, isto dá `001 | 000` na ordem $(w,c,t)$.
    """)


@app.cell
def _(And, Bool, Not):
    def criar_estado(N, instante):
        estado = []
        for i in range(N):
            w = Bool(f"w{i}_{instante}")
            c = Bool(f"c{i}_{instante}")
            t = Bool(f"t{i}_{instante}")
        
            estado.append((w, c, t))

        return estado

    def condicao_inicial(estado):
        w0, c0, t0 = estado[0]
        condicoes = [Not(w0), Not(c0), t0]

        for w, c, t in estado[1:]:
            condicoes.extend([Not(w), Not(c), Not(t)])

        return And(condicoes)

    return condicao_inicial, criar_estado


@app.cell
def _(condicao_inicial, criar_estado):
    estado0 = criar_estado(2, 0)
    I = condicao_inicial(estado0)
    return I, estado0


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Ações dos processos

    Em cada passo, um processo executa uma das quatro ações da tabela.
    A condição diz quando a ação pode acontecer e o efeito diz o que muda
    no estado seguinte.

    | Ação | Condição | Efeito |
    | --- | --- | --- |
    | Pedir | O processo está inativo. | Passa a estar à espera. |
    | Entrar | Está à espera e tem o testemunho. | Deixa de esperar e entra na secção crítica com o testemunho. |
    | Sair | Está na secção crítica. | Passa a inativo e entrega o testemunho ao vizinho. |
    | Passar | Está inativo e tem o testemunho. | Entrega o testemunho ao vizinho e continua inativo. |

    Calculamos o vizinho de $i$ com $(i+1)\bmod N$, por isso o processo 0 é
    o vizinho do último processo. Em cada ação, os bits que ficam fora do
    efeito mantêm o valor que tinham antes.
    """)


@app.cell
def _(And, Not, Or):
    def _transferir_testemunho(atual, i, seguinte):
        vizinho = (i + 1) % len(atual)
        condicoes = [seguinte[vizinho][2]]

        if i != vizinho:
            condicoes.append(Not(seguinte[i][2]))

        for j in range(len(atual)):
            if j != i and j != vizinho:
                condicoes.append(seguinte[j][2] == atual[j][2])

        return condicoes

    def pedir(atual, i, seguinte):
        condicoes = [
            Not(atual[i][0]), Not(atual[i][1]),
            seguinte[i][0],
        ]

        for j in range(len(atual)):
            w, c, t = atual[j]
            w_prox, c_prox, t_prox = seguinte[j]

            condicoes.extend([c_prox == c, t_prox == t])
        
            if j != i:
                condicoes.append(w_prox == w)

        return And(condicoes)


    def entrar(atual, i, seguinte):
        condicoes = [
            atual[i][0], Not(atual[i][1]), atual[i][2],
            Not(seguinte[i][0]), seguinte[i][1],
        ]

        for j in range(len(atual)):
            w, c, t = atual[j]
            w_prox, c_prox, t_prox = seguinte[j]

            condicoes.append(t_prox == t)
            if j != i:
                condicoes.extend([w_prox == w, c_prox == c])

        return And(condicoes)

    def sair(atual, i, seguinte):
        condicoes = [
            atual[i][1],
            Not(seguinte[i][0]), Not(seguinte[i][1]),
        ]
        condicoes.extend(_transferir_testemunho(atual, i, seguinte))

        for j in range(len(atual)):
            if j != i:
                condicoes.extend([
                    seguinte[j][0] == atual[j][0],
                    seguinte[j][1] == atual[j][1],
                ])

        return And(condicoes)

    def passar(atual, i, seguinte):
        condicoes = [
            Not(atual[i][0]), Not(atual[i][1]), atual[i][2],
        ]
        condicoes.extend(_transferir_testemunho(atual, i, seguinte))

        for j in range(len(atual)):
            condicoes.extend([
                seguinte[j][0] == atual[j][0],
                seguinte[j][1] == atual[j][1],
            ])

        return And(condicoes)

    def regenerar(atual, i, seguinte):
        condicoes = [
            atual[i][0], Not(atual[i][2]),
            seguinte[i][2],
        ]

        for j in range(len(atual)):
            w, c, t = atual[j]
            w_prox, c_prox, t_prox = seguinte[j]

            condicoes.extend([w_prox == w, c_prox == c])

            if j != i:
                condicoes.append(t_prox == t)

        return And(condicoes)


    def transicao_processos(atual, i, seguinte):
        return Or(
            pedir(atual, i, seguinte),
            entrar(atual, i, seguinte),
            sair(atual, i, seguinte),
            passar(atual, i, seguinte),
        )

    return regenerar, transicao_processos


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Relação de transição e estado de erro

    Juntámos com `Or` as ações de todos os processos. Assim, $T(s,s')$ vale
    quando uma dessas ações permite passar do estado atual $s$ para $s'$.

    Para detetar o erro, considerámos cada par de processos uma vez. Basta
    que os dois processos de um par estejam na secção crítica para que $E$
    seja verdadeira.

    $$
    E(s)=\bigvee_{0\leq i<j<N}\bigl(c_i(s)\land c_j(s)\bigr).
    $$
    """)


@app.cell
def _(And, Or, transicao_processos):
    def transicao(atual, seguinte):
        opcoes = []
    
        for i in range(len(atual)):
            opcoes.append(transicao_processos(atual, i, seguinte))

        return Or(opcoes)

    def erro(estado):
        pares = []

        for i in range(len(estado)):
            for j in range(i + 1, len(estado)):
                pares.append(And(estado[i][1], estado[j][1]))

        return Or(pares)                    

    return erro, transicao


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Verificação a um passo

    Para $N=2$, perguntámos ao Z3 se um único passo a partir do estado
    inicial pode levar ao erro. Usámos a fórmula
    $I(s_0)\land T(s_0,s_1)\land E(s_1)$.

    Obtivemos `unsat`, pelo que a exclusão mútua é respeitada em todos os
    passos que saem do estado inicial.
    """)


@app.cell
def _(I, Solver, criar_estado, erro, estado0, transicao):
    estado1 = criar_estado(len(estado0), 1)
    T = transicao(estado0, estado1)

    _solver = Solver()
    _solver.add(I, T, erro(estado1))
    print(_solver.check())


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Falha da $k$-indução

    A propriedade que queremos provar é $\neg E(s)$. No passo indutivo,
    procurámos um traço $s_0,\ldots,s_k$ com $k$ transições válidas. Os
    primeiros $k$ estados têm de ser seguros e o último tem de estar em
    erro. Podemos partir de qualquer estado seguro $s_0$. A condição
    inicial $I$ pertence ao caso base.

    Também exigimos que os estados do traço sejam distintos. Para comparar
    dois estados, basta encontrar um bit $(w,c,t)$ de algum processo com
    valor diferente. A consulta ao Z3 ficou assim

    $$
    \left(\bigwedge_{i=0}^{k-1} \bigl(\neg E(s_i)\land T(s_i,s_{i+1})\bigr)\right)
    \land E(s_k)
    \land \bigwedge_{0\le i<j\le k} (s_i\ne s_j).
    $$

    Um resultado `sat` dá-nos um contraexemplo ao passo indutivo para
    o valor de $k$ que testámos.
    """)


@app.cell
def _(Not, Or, Solver, criar_estado, erro, sat, transicao):
    def passo_indutivo(N, k):
        solver = Solver()
        estados = []

        for i in range(k + 1):
            estados.append(criar_estado(N, i))

        for i in range(k):
            solver.add(Not(erro(estados[i])))
            solver.add(transicao(estados[i], estados[i+1]))

        solver.add(erro(estados[k]))


        for i in range(k):
            for j in range(i + 1, k + 1):
                diferencas = []

                for p in range(N):
                    for bit in range(3):
                        diferencas.append(estados[i][p][bit] != estados[j][p][bit])

                solver.add(Or(diferencas))

        resultado = solver.check()

        if resultado == sat:
            modelo = solver.model()

            valores = []

            for estado in estados:
                passo = []

                for w, c, t in estado:
                    vw = modelo.eval(w)
                    vc = modelo.eval(c)
                    vt = modelo.eval(t)

                    passo.append((vw, vc, vt))

                valores.append(passo)

            return resultado, valores

        return resultado, None

    return (passo_indutivo,)


@app.cell
def _(passo_indutivo):
    for _N in range(2, 4):
        for _k in range(1, 4):
            _resultado, _traco = passo_indutivo(_N, _k)
            print(f"N={_N}, k={_k}: {_resultado}")

            if _traco is not None:
                for _instante, _estado in enumerate(_traco):
                    print(f"  s{_instante} = {_estado}")


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Resultados e contraexemplo

    Obtivemos `sat` nas seis consultas com $N\in\{2,3\}$ e
    $k\in\{1,2,3\}$. A tabela mostra um contraexemplo para $N=2$ e $k=2$.
    Os bits de cada processo estão na ordem $(w,c,t)$.

    | Estado | Processo 0 | Processo 1 | Ação que leva a este estado |
    | --- | --- | --- | --- |
    | $s_0$ | `101` | `101` | Estado de partida do passo indutivo |
    | $s_1$ | `011` | `101` | O processo 0 entra na secção crítica |
    | $s_2$ | `011` | `011` | O processo 1 entra na secção crítica |

    Em $s_0$ e $s_1$ a exclusão mútua ainda é respeitada. Em $s_2$, os
    dois processos estão na secção crítica ao mesmo tempo.

    Este traço começa com dois testemunhos. A partir de $I$, começamos com
    um só. As ações `pedir` e `entrar` deixam o testemunho com quem já o
    tem, e `sair` e `passar` entregam-no ao vizinho. Como todas as ações
    conservam o número de testemunhos, o estado $s_0$ da tabela é inacessível
    a partir de $I$.
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Verificação da exclusão mútua

    Para $N=2$, verificámos a segurança do protocolo original com o PDR e
    com o algoritmo de interpolantes e invariantes. Do PDR, extraímos o
    invariante do local `anel`. No segundo algoritmo, usámos o Spacer para
    calcular os interpolantes através de cláusulas de Horn com restrições
    (CHCs). Mostramos as duas fórmulas em SMT-LIB.

    Para confirmar cada invariante $J$, fizemos três consultas ao Z3 na
    função `verificar_invariante`. Em cada uma procurámos um contraexemplo.

    | O que se verifica | Contraexemplo procurado pelo Z3 |
    | --- | --- |
    | Estado inicial | $I(X') \land \neg J(X')$ |
    | Preservação pelas transições | $J(X) \land T(X,X') \land \neg J(X')$ |
    | Exclusão do erro | $J(X) \land E(X)$ |

    No ramo `inicio` → `anel`, a condição inicial refere-se ao estado
    à chegada, por isso usa $X'$. Usámos `linha` para escrever o invariante
    com esses mesmos bits. Os três resultados `unsat` confirmam que o
    invariante vale no início, continua a valer após cada passo e exclui
    a possibilidade de dois processos na secção crítica ao mesmo tempo.
    """)


@app.cell
def _():
    from pdr_lia import app as app_pdr

    return (app_pdr,)


@app.cell
async def _(app_pdr):
    _notebook_pdr = await app_pdr.embed()
    PDR = _notebook_pdr.defs["PDR"]
    return (PDR,)


@app.cell
def _(condicao_inicial, criar_estado, erro, substitute, transicao):
    class SistemaPDR:
        def __init__(self, atual, seguinte, ramos):
            self.X = []
            self.Xp = []

            for i in range(len(atual)):
                self.X.extend(atual[i])
                self.Xp.extend(seguinte[i])

            self.init = "inicio"
            self.error = "erro"
            self.locais = [self.init, "anel", self.error]
            self.ramos = ramos

        def linha(self, formula):
            pares = []

            for i in range(len(self.X)):
                pares.append((self.X[i], self.Xp[i]))

            return substitute(formula, *pares)

        def entradas(self, local):
            ramos_de_entrada = []

            for origem, destino in self.ramos:
                if destino == local:
                    condicao = self.ramos[(origem, destino)]
                    ramos_de_entrada.append((origem, condicao))

            return ramos_de_entrada

    def criar_sistema_pdr(N, relacao_transicao=transicao):
        atual = criar_estado(N, 0)
        seguinte = criar_estado(N, 1)

        ramos = {}
        ramos[("inicio", "anel")] = condicao_inicial(seguinte)
        ramos[("anel", "anel")] = relacao_transicao(atual, seguinte)
        ramos[("anel", "erro")] = erro(atual)

        return SistemaPDR(atual, seguinte, ramos)

    return (criar_sistema_pdr,)


@app.cell
def _(Not, Solver):
    def verificar_invariante(sistema_pdr, invariante):
        invariante_seguinte = sistema_pdr.linha(invariante)
    
        solverI = Solver()
        inicial = sistema_pdr.ramos[("inicio", "anel")]
        solverI.add(inicial, Not(invariante_seguinte))
        resultadoI = solverI.check()

        solverT = Solver()
        transicao = sistema_pdr.ramos[("anel", "anel")]
        solverT.add(invariante, transicao, Not(invariante_seguinte))
        resultadoT = solverT.check()

        solverE = Solver()
        erro = sistema_pdr.ramos[("anel", "erro")]
        solverE.add(invariante, erro)
        resultadoE = solverE.check()

        return resultadoI, resultadoT, resultadoE


    return (verificar_invariante,)


@app.cell
def _(PDR, criar_sistema_pdr, verificar_invariante):
    _N = 2
    _sistema_pdr = criar_sistema_pdr(_N)
    _pdr = PDR(_sistema_pdr)
    _resultado, _invariantes = _pdr.resolve()
    print(f"PDR para N={_N} — {_resultado}")

    if _resultado == "sat":
        _invariante = _invariantes["anel"]
        _resI, _resT, _resE = verificar_invariante(_sistema_pdr, _invariante)
        print("Invariante em anel")
        print(_invariante.sexpr())
        print(f"Estado inicial {_resI} | Transição {_resT} | Exclusão do erro {_resE}")


@app.cell
def _():
    from cap4_1_mc_interpolantes import app as app_interpolantes

    return (app_interpolantes,)


@app.cell
async def _(app_interpolantes):
    _notebook = await app_interpolantes.embed()

    SFOTS = _notebook.defs["SFOTS"]
    model_check = _notebook.defs["model_check"]
    interpolante_chc = _notebook.defs["INTERPOLANTES"]["Spacer (CHC)"]
    return SFOTS, interpolante_chc, model_check


@app.cell
def _(BoolSort, SFOTS, condicao_inicial, criar_estado, erro, transicao):
    def criar_sistema_interpolantes(N, relacao_transicao=transicao):
        estado_base = criar_estado(N, 0)
        tipos = {}
        nomes_por_processo = []

        for w, c, t in estado_base:
            nomes = (w.decl().name(), c.decl().name(), t.decl().name())
            nomes_por_processo.append(nomes)

            for nome in nomes:
                tipos[nome] = BoolSort()

        def converter_estado(estado_dicionario):
            estado = []

            for (nome_w, nome_c, nome_t) in nomes_por_processo:
                w = estado_dicionario[nome_w]
                c = estado_dicionario[nome_c]
                t = estado_dicionario[nome_t]

                estado.append((w, c, t))

            return estado

        def I(estado):
            return condicao_inicial(converter_estado(estado))

        def T(atual, seguinte):
            return relacao_transicao(converter_estado(atual), converter_estado(seguinte))

        def E(estado):
            return erro(converter_estado(estado))

        return SFOTS(tipos, I, T, E)

    return (criar_sistema_interpolantes,)


@app.cell
def _(
    criar_sistema_interpolantes,
    criar_sistema_pdr,
    interpolante_chc,
    model_check,
    verificar_invariante,
):
    _N = 2
    _sistema_interpolantes = criar_sistema_interpolantes(_N)
    _veredicto, _certificado, _registo = model_check(_sistema_interpolantes, interpolante_chc)
    print(f"Interpolantes via CHCs para N={_N} — {_veredicto}")

    if _veredicto == "safe":
        _invariante = _certificado[0]
        _sistema_pdr = criar_sistema_pdr(_N)
        _resI, _resT, _resE = verificar_invariante(_sistema_pdr, _invariante)
        print("Invariante em anel")
        print(_invariante.sexpr())
        print(f"Estado inicial {_resI} | Transição {_resT} | Exclusão do erro {_resE}")


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Variante com regeneração do testemunho

    Acrescentámos a ação `regenerar`. Um processo à espera e sem testemunho
    pode obter um testemunho passando o seu bit $t$ a verdadeiro. Os outros
    bits ficam iguais. A relação $T_{\mathrm{var}}$ inclui as quatro ações
    originais e a regeneração.

    Para $N=2$, obtivemos `unsat` no PDR e `unsafe` no algoritmo de
    interpolantes e invariantes via CHCs. Nesta implementação do PDR,
    `unsat` significa que o erro é alcançável.

    Com o BMC, procurámos um traço de exatamente $k$ passos que partisse
    da configuração inicial e chegasse a um estado com dois processos
    na secção crítica. Usámos a consulta seguinte

    $$
    I(s_0) \land
    \left(\bigwedge_{i=0}^{k-1} T_{\mathrm{var}}(s_i,s_{i+1})\right)
    \land E(s_k).
    $$

    Quando obtivemos `sat`, reconstruímos o traço com os valores que o
    modelo do Z3 atribuiu aos bits de cada processo.
    """)


@app.cell
def _(Or, regenerar, transicao_processos):
    def transicao_variante(atual, seguinte):
        opcoes = []
    
        for i in range(len(atual)):
            opcoes.append(Or(transicao_processos(atual, i, seguinte), regenerar(atual, i, seguinte)))

        return Or(opcoes)

    return (transicao_variante,)


@app.cell
def _(PDR, criar_sistema_pdr, transicao_variante):
    _N = 2
    _sistema_pdr = criar_sistema_pdr(_N, transicao_variante)
    _pdr = PDR(_sistema_pdr)
    _resultado = _pdr.resolve()[0]
    print(f"PDR com regeneração para N={_N} — {_resultado}")


@app.cell
def _(
    criar_sistema_interpolantes,
    interpolante_chc,
    model_check,
    transicao_variante,
):
    _N = 2
    _sistema_interpolantes = criar_sistema_interpolantes(_N, transicao_variante)
    _veredicto = model_check(_sistema_interpolantes, interpolante_chc)[0]
    print(f"Interpolantes via CHCs com regeneração para N={_N} — {_veredicto}")


@app.cell
def _(Solver, condicao_inicial, criar_estado, erro, sat, transicao_variante):
    def bmc_variante(N, k):
        estados = []
    
        for i in range(k + 1):
            estados.append(criar_estado(N, i))

        solver = Solver()
        solver.add(condicao_inicial(estados[0]))

        for i in range(k):
            solver.add(transicao_variante(estados[i], estados[i+1]))

        solver.add(erro(estados[k]))

        resultado = solver.check()

        if resultado == sat:
            modelo = solver.model()
            valores = []
        
            for estado in estados:
                passo = []

                for w, c, t in estado:
                    vw = modelo.eval(w)
                    vc = modelo.eval(c)
                    vt = modelo.eval(t)

                    passo.append((vw, vc, vt))

                valores.append(passo)

            return resultado, valores
    
        return resultado, None

    return (bmc_variante,)


@app.cell
def _(bmc_variante):
    for _N in range(2, 4):
        for _k in range(1, 6):
            _resultado, _traco = bmc_variante(_N, _k)
            print(f"N={_N}, k={_k}: {_resultado}")

            if _traco is not None:
                for _instante, _estado in enumerate(_traco):
                    print(f"  s{_instante} = {_estado}")


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ### Traço de erro obtido com BMC

    Para $N=2$ e $N=3$, obtivemos `unsat` para $k\in\{1,2,3,4\}$
    e `sat` para $k=5$. A tabela mostra um dos traços que obtivemos com
    dois processos. Os bits estão na ordem $(w,c,t)$.

    | Estado | Processo 0 | Processo 1 | Ação que leva a este estado |
    | --- | --- | --- | --- |
    | $s_0$ | `001` | `000` | Configuração inicial |
    | $s_1$ | `001` | `100` | O processo 1 pede entrada |
    | $s_2$ | `001` | `101` | O processo 1 regenera o testemunho |
    | $s_3$ | `001` | `011` | O processo 1 entra na secção crítica |
    | $s_4$ | `101` | `011` | O processo 0 pede entrada |
    | $s_5$ | `011` | `011` | O processo 0 entra na secção crítica |

    O passo decisivo é o que leva a $s_2$. O processo 1 regenera o
    testemunho enquanto o processo 0 ainda tem o seu. A partir daí, cada
    um consegue entrar na secção crítica com o próprio testemunho. Em
    $s_5$, os dois têm $c=1$ e a exclusão mútua falha.
    """)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Comparação dos métodos

    Para cada tamanho do anel correu-se os três métodos nas duas variantes. Queremos saber se chegam à mesma conclusão e como muda o tempo quando aumentamos o número de processos. Para dois e três processos, confirmamos também o resultado por BFS percorrendo todos os estados alcançáveis.

    Na tabela cada método tem o seu contador. No PDR contamos frames, nos interpolantes contamos os pares distintos `(n,m)` e no Spacer contamos as consultas internas. Para comparar os invariantes, a escrita foi feita para cada um sobre os bits do anel, simplificamos a fórmula e contamos os seus nós incluindo as repetições. Confirmamos que cada invariante vale no início, se mantém após uma transição e exclui o erro.

    Fomos de dois processos até cinco parando no primeiro tamanho em que algum método fica sem resposta conclusiva. Cada execução tem um limite de 60 segundos. A coluna `segundos` mede a construção do modelo e a procura da resposta. O limite de 60 segundos inclui também o arranque e a validação. No PDR permitimos até 20 frames e 2000 passos. Nos interpolantes usamos `max_iter=16` e `max_maj=14`.
    """)


@app.cell
def funcoes15(
    PDR,
    criar_sistema_interpolantes,
    criar_sistema_pdr,
    interpolante_chc,
    model_check,
    transicao,
    transicao_variante,
    verificar_invariante,
):
    api15 = (
        PDR,
        criar_sistema_pdr,
        criar_sistema_interpolantes,
        model_check,
        interpolante_chc,
        transicao,
        transicao_variante,
        verificar_invariante,
    )


@app.cell
def _(mo):
    from comparacao import comparar

    linhas15, ultimo15 = comparar()

    mensagem15 = "Nenhum tamanho teve seis respostas conclusivas."
    if (ultimo15 is not None):
        mensagem15 = f"O maior N com seis respostas conclusivas foi **{ultimo15}**."

    mo.vstack([mo.ui.table(linhas15, pagination=False), mo.md(mensagem15),])


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    Para dois e três processos, os três métodos concordaram que o anel original é seguro e que a regeneração permite violar a exclusão mútua. Com quatro processos, o PDR atingiu o limite de 60 segundos nas duas variantes, enquanto os interpolantes só conseguiram concluir o caso com regeneração, em 14,48 segundos. O Spacer foi o único a concluir os dois casos para quatro processos ambos em menos de um segundo.
    """)


if __name__ == "__main__":
    app.run()
