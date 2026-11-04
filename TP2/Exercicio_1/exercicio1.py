import marimo

__generated_with = "0.24.2"
app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo

    return (mo,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # TP2 — Exercício 1: autómato celular

    Considera-se uma grelha de células booleanas, em que 0 representa uma
    célula morta e 1 representa uma célula viva. As células normais ocupam
    as posições $(i,j) \in \{1,\ldots,N\}^2$, com $N > 16$.

    No estado inicial, estão vivas as nove células com $i,j \leq 3$.
    As células da fronteira inicial mantêm os valores escolhidos no início;
    as da fronteira final mantêm-se mortas.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Estado inicial

    O estado é uma grelha $(N+2) \times (N+2)$. Os índices de 1 a $N$
    correspondem às células normais. A linha e a coluna de índice 0 formam
    a fronteira inicial; a linha e a coluna de índice $N+1$ formam a
    fronteira final.

    Cada célula da fronteira inicial é escolhida de forma independente,
    com probabilidade $1/2$ de estar viva. O parâmetro `seed` permite reproduzir
    a mesma escolha num exemplo concreto.

    Há $2^{2N+1}$ estados iniciais possíveis: um por cada escolha dos valores
    da fronteira inicial. A função `criar_estado_inicial_com_fronteira`
    permite construir qualquer um deles.
    """)
    return


@app.cell
def _():
    import random
    import time

    return random, time


@app.cell
def _(random):
    def criar_estado_inicial_com_fronteira(n, fronteira):
        if n <= 16:
            raise ValueError("N tem de ser maior que 16")
        if len(fronteira) != 2 * n + 1 or any(
            valor not in (0, 1) for valor in fronteira
        ):
            raise ValueError("A fronteira inicial tem de ter 2N+1 valores booleanos")

        estado = [[False for _ in range(n + 2)] for _ in range(n + 2)]

        for j in range(n + 1):
            estado[0][j] = bool(fronteira[j])
        for i in range(1, n + 1):
            estado[i][0] = bool(fronteira[n + i])

        for i in range(1, 4):
            for j in range(1, 4):
                estado[i][j] = True

        return tuple(tuple(linha) for linha in estado)

    def criar_estado_inicial(n, seed=None):
        if n <= 16:
            raise ValueError("N tem de ser maior que 16")

        rng = random.Random(seed)
        fronteira = [rng.randint(0, 1) for _ in range(2 * n + 1)]
        return criar_estado_inicial_com_fronteira(n, fronteira)

    def eh_estado_valido(estado):
        n = len(estado) - 2
        return (
            n > 16
            and all(len(linha) == n + 2 for linha in estado)
            and all(type(valor) is bool for linha in estado for valor in linha)
            and not any(estado[n + 1])
            and not any(estado[i][n + 1] for i in range(n + 1))
        )

    def eh_estado_inicial(estado):
        if not eh_estado_valido(estado):
            return False

        n = len(estado) - 2
        vivas = {(i, j) for i in range(1, 4) for j in range(1, 4)}
        return all(
            estado[i][j] == ((i, j) in vivas)
            for i in range(1, n + 1)
            for j in range(1, n + 1)
        )

    return (
        criar_estado_inicial,
        criar_estado_inicial_com_fronteira,
        eh_estado_inicial,
        eh_estado_valido,
    )


@app.cell
def _(criar_estado_inicial, mo):
    n = 17
    estado0 = criar_estado_inicial(n, seed=2026)
    vivas_normais = sum(
        estado0[i][j]
        for i in range(1, n + 1)
        for j in range(1, n + 1)
    )
    vivas_fronteira = (
        sum(estado0[0][j] for j in range(n + 1))
        + sum(estado0[i][0] for i in range(1, n + 1))
    )

    mo.md(
        f"Para $N={n}$, o estado inicial tem **{vivas_normais} células normais vivas** "
        f"e **{vivas_fronteira} células vivas na fronteira inicial**."
    )
    return estado0, n


@app.cell
def _(mo):
    mo.md(r"""
    ## Evolução e propriedades

    Uma célula morta nasce quando tem exatamente três vizinhos vivos.
    Uma célula viva sobrevive quando tem dois ou três vizinhos vivos.
    Nos restantes casos, a célula fica morta.

    São vizinhas as células cuja diferença máxima entre índices é 1,
    excluindo a própria célula. Cada célula normal tem assim até oito
    vizinhos, incluindo os diagonais.

    Consideram-se duas relações de transição: a atualização de uma célula
    normal escolhida por passo e a atualização simultânea de todas as
    células normais. No segundo caso, todas usam o mesmo estado anterior
    para contar os vizinhos. As células das fronteiras conservam o valor.

    No modo individual, cada uma das $N^2$ células normais pode ser a
    escolhida para o passo seguinte. No modo simultâneo, há um único
    sucessor. A função `sucessores` devolve uma lista com as transições
    possíveis a partir de um estado.

    Atualizar uma célula pode manter o seu valor. Nesse caso, uma transição
    individual pode regressar ao mesmo estado.

    As propriedades a verificar são a não alcançabilidade do estado em que
    todas as células normais estão mortas e a ausência de células normais
    permanentemente mortas ou vivas.
    """)
    return


@app.cell
def _(eh_estado_valido):
    def contar_vizinhos(estado, i, j):
        n = len(estado) - 2
        if not (1 <= i <= n and 1 <= j <= n):
            raise ValueError("A célula tem de pertencer à grelha normal")

        return sum(
            estado[i + di][j + dj]
            for di in (-1, 0, 1)
            for dj in (-1, 0, 1)
            if di != 0 or dj != 0
        )

    def proximo_valor(estado, i, j):
        vizinhos = contar_vizinhos(estado, i, j)
        return vizinhos == 3 or (estado[i][j] and vizinhos == 2)

    def transicao(estado, modo, celula=None):
        if not eh_estado_valido(estado):
            raise ValueError(
                "O estado deve ter N > 16, células booleanas e fronteira final morta"
            )

        n = len(estado) - 2

        seguinte = [list(linha) for linha in estado]

        if modo == "individual":
            if celula is None:
                raise ValueError("Indica a célula normal a atualizar")

            i, j = celula
            seguinte[i][j] = proximo_valor(estado, i, j)
        elif modo == "simultaneo":
            for i in range(1, n + 1):
                for j in range(1, n + 1):
                    seguinte[i][j] = proximo_valor(estado, i, j)
        else:
            raise ValueError("O modo deve ser 'individual' ou 'simultaneo'")

        return tuple(tuple(linha) for linha in seguinte)

    def sucessores(estado, modo):
        if not eh_estado_valido(estado):
            raise ValueError(
                "O estado deve ter N > 16, células booleanas e fronteira final morta"
            )

        n = len(estado) - 2
        resultados = []

        if modo == "individual":
            for i in range(1, n + 1):
                for j in range(1, n + 1):
                    seguinte = transicao(estado, modo, (i, j))
                    resultados.append(((i, j), seguinte))
        elif modo == "simultaneo":
            seguinte = transicao(estado, modo)
            resultados.append((None, seguinte))
        else:
            raise ValueError("O modo deve ser 'individual' ou 'simultaneo'")

        return resultados

    return sucessores, transicao


@app.cell
def _(estado0, mo, n, transicao):
    modo = "simultaneo"
    celula = (1, 1)
    estado1 = transicao(
        estado0,
        modo,
        celula if modo == "individual" else None,
    )
    alteradas = sum(
        estado0[i][j] != estado1[i][j]
        for i in range(1, n + 1)
        for j in range(1, n + 1)
    )

    mo.md(
        f"No modo **{modo}**, mudaram **{alteradas} células normais** "
        "na primeira transição."
    )
    return


@app.cell
def _(
    criar_estado_inicial_com_fronteira,
    eh_estado_inicial,
    estado0,
    mo,
    n,
    sucessores,
):
    fronteira_morta = criar_estado_inicial_com_fronteira(n, [0] * (2 * n + 1))
    assert eh_estado_inicial(estado0)
    assert eh_estado_inicial(fronteira_morta)

    individuais = len(sucessores(estado0, "individual"))
    simultaneos = len(sucessores(estado0, "simultaneo"))

    mo.md(
        f"Para $N={n}$, há **{2 ** (2 * n + 1)} estados iniciais possíveis**. "
        f"Do estado mostrado, existem **{individuais} escolhas** no modo individual "
        f"e **{simultaneos}** no modo simultâneo."
    )
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Verificação das propriedades

    Para cada $N$, a FSM fica definida pelos estados aceites por
    `eh_estado_valido`, pelos estados iniciais aceites por
    `eh_estado_inicial` e pela relação de transição dada por `sucessores`.

    As propriedades devem valer para todos os estados iniciais permitidos
    e todas as escolhas de transição. Para mostrar que uma propriedade é
    falsa, basta encontrar um contraexemplo válido.

    O estado de erro considera apenas as células normais: as células da
    fronteira podem continuar vivas. Um percurso que alcance esse estado
    refuta a primeira propriedade. Para refutar a segunda, vamos usar os
    percursos que chegam ao estado de erro.

    As fronteiras dos exemplos são escolhidas explicitamente. Cada uma
    dessas configurações tem probabilidade $2^{-(2N+1)}$ de ser gerada,
    pelo que todas são admitidas pelo enunciado.
    """)
    return


@app.cell
def _(eh_estado_inicial, sucessores):
    def celulas_vivas(estado):
        n = len(estado) - 2
        vivas = []
        for i in range(1, n + 1):
            for j in range(1, n + 1):
                if estado[i][j]:
                    vivas.append((i, j))
        return vivas

    def estado_de_erro(estado):
        return len(celulas_vivas(estado)) == 0

    def percurso_valido(percurso, modo):
        if not percurso or not eh_estado_inicial(percurso[0]):
            return False

        for passo in range(len(percurso) - 1):
            encontrado = False
            for celula, seguinte in sucessores(percurso[passo], modo):
                if seguinte == percurso[passo + 1]:
                    encontrado = True
                    break
            if not encontrado:
                return False
        return True

    def eh_estado_estavel(estado, modo):
        for celula, seguinte in sucessores(estado, modo):
            if seguinte != estado:
                return False
        return True

    def tabela_percurso(percurso, celulas=None):
        linhas = [
            "| Passo | Atualização | Normais vivas | Posições vivas |",
            "| --- | --- | --- | --- |",
        ]
        for passo in range(len(percurso)):
            vivas = celulas_vivas(percurso[passo])
            if passo == 0:
                atualizacao = "início"
            elif celulas is None:
                atualizacao = "todas"
            else:
                atualizacao = str(celulas[passo - 1])

            linhas.append(
                f"| {passo} | {atualizacao} | {len(vivas)} | {vivas} |"
            )
        return "\n".join(linhas)

    return (
        celulas_vivas,
        eh_estado_estavel,
        estado_de_erro,
        percurso_valido,
        tabela_percurso,
    )


@app.cell
def _(mo):
    mo.md(r"""
    ### Propriedade 1: nunca se alcança o estado de erro

    **Modo individual.** Escolhemos toda a fronteira inicial morta.
    Atualizamos, por ordem, $(1,2)$, $(2,1)$, $(1,1)$, $(2,3)$, $(2,2)$,
    $(1,3)$, $(3,1)$, $(3,2)$ e $(3,3)$.

    Nos respetivos passos, estas células têm 5, 4, 1, 4, 4, 0, 1, 1 e 0
    vizinhos vivos. Todas morrem quando são atualizadas, ficando as células
    normais completamente mortas ao fim de nove transições.
    """)
    return


@app.cell
def _(
    criar_estado_inicial_com_fronteira,
    estado_de_erro,
    mo,
    n,
    percurso_valido,
    tabela_percurso,
    transicao,
):
    _fronteira = [0] * (2 * n + 1)
    _inicial = criar_estado_inicial_com_fronteira(n, _fronteira)

    ordem_individual = [
        (1, 2), (2, 1), (1, 1), (2, 3), (2, 2),
        (1, 3), (3, 1), (3, 2), (3, 3),
    ]
    percurso_individual = [_inicial]
    for _celula in ordem_individual:
        _seguinte = transicao(percurso_individual[-1], "individual", _celula)
        percurso_individual.append(_seguinte)

    assert percurso_valido(percurso_individual, "individual")
    assert estado_de_erro(percurso_individual[-1])

    mo.md(tabela_percurso(percurso_individual, ordem_individual))
    return (percurso_individual,)


@app.cell
def _(mo):
    mo.md(r"""
    **Modo simultâneo.** Escolhemos a fronteira inicial com apenas
    $(0,4)$ viva. Atualizando todas as células normais em cada
    passo, chegamos ao estado de erro ao fim de sete transições.

    A tabela mostra todas as células normais vivas em cada estado do
    percurso. As restantes células normais estão mortas.
    """)
    return


@app.cell
def _(
    criar_estado_inicial_com_fronteira,
    estado_de_erro,
    mo,
    n,
    percurso_valido,
    tabela_percurso,
    transicao,
):
    _fronteira = [0] * (2 * n + 1)
    _fronteira[4] = 1
    _inicial = criar_estado_inicial_com_fronteira(n, _fronteira)

    percurso_simultaneo = [_inicial]
    for _passo in range(7):
        _seguinte = transicao(percurso_simultaneo[-1], "simultaneo")
        percurso_simultaneo.append(_seguinte)

    assert percurso_valido(percurso_simultaneo, "simultaneo")
    assert estado_de_erro(percurso_simultaneo[-1])

    mo.md(tabela_percurso(percurso_simultaneo))
    return (percurso_simultaneo,)


@app.cell
def _(mo):
    mo.md(r"""
    ### Propriedade 2: nenhuma célula normal fica permanentemente morta ou viva

    Nos dois percursos apresentados, a célula $(N,N)$ começa morta e nunca
    muda de valor. Ambos terminam no estado de erro, em que todas as células
    normais estão mortas.

    Com a fronteira toda morta no modo individual, nenhuma célula pode
    nascer a partir desse estado. No modo simultâneo, a única célula viva
    da fronteira é $(0,4)$, que não basta para fazer nascer uma célula normal.
    Assim, os estados finais podem repetir-se indefinidamente e $(N,N)$
    permanece morta nos dois modos.

    A verificação abaixo confirma que a célula está morta em todo o
    percurso e compara todos os sucessores dos estados finais com os
    próprios estados. Observar apenas alguns passos iguais não seria
    suficiente para justificar uma afirmação sobre todas as escolhas futuras.
    """)
    return


@app.cell
def _(
    eh_estado_estavel,
    mo,
    n,
    percurso_individual,
    percurso_simultaneo,
):
    assert all(not estado[n][n] for estado in percurso_individual)
    assert all(not estado[n][n] for estado in percurso_simultaneo)

    estavel_individual = eh_estado_estavel(percurso_individual[-1], "individual")
    estavel_simultaneo = eh_estado_estavel(percurso_simultaneo[-1], "simultaneo")
    assert estavel_individual
    assert estavel_simultaneo

    mo.md(
        f"Para $N={n}$, a célula **$({n},{n})$ permanece morta** nos dois "
        "percursos. Os estados finais são estáveis nos respetivos modos. "
        "A segunda propriedade é, portanto, falsa."
    )
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Testes com diferentes dimensões

    Repetimos os testes para $N=17$, $N=25$ e $N=40$. Verificamos a
    configuração inicial, a conservação das fronteiras, a atualização
    individual, os dois percursos até ao erro e os estados finais estáveis.

    Testamos também um oscilador: três células vivas em linha horizontal
    passam a uma linha vertical e regressam à posição inicial após duas
    transições simultâneas. Isto verifica um padrão que muda de estado,
    além dos contraexemplos apresentados.

    Os testes com valores concretos complementam a justificação geral
    para $N>16$; por si só, não provam uma afirmação para todos os valores
    de $N$.
    """)
    return


@app.cell
def _(
    celulas_vivas,
    criar_estado_inicial,
    criar_estado_inicial_com_fronteira,
    eh_estado_estavel,
    eh_estado_inicial,
    eh_estado_valido,
    estado_de_erro,
    percurso_valido,
    sucessores,
    transicao,
):
    def verificar_modelo(tamanho):
        inicial = criar_estado_inicial(tamanho, seed=2026)
        assert inicial == criar_estado_inicial(tamanho, seed=2026)
        assert eh_estado_inicial(inicial)
        assert celulas_vivas(inicial) == [
            (i, j) for i in range(1, 4) for j in range(1, 4)
        ]

        alternativas = sucessores(inicial, "individual")
        assert len(alternativas) == tamanho * tamanho
        for escolhida, seguinte in alternativas:
            assert eh_estado_valido(seguinte)
            assert seguinte[0] == inicial[0]
            assert seguinte[-1] == inicial[-1]
            for i in range(tamanho + 2):
                assert seguinte[i][0] == inicial[i][0]
                assert seguinte[i][-1] == inicial[i][-1]
            for i in range(1, tamanho + 1):
                for j in range(1, tamanho + 1):
                    if (i, j) != escolhida:
                        assert seguinte[i][j] == inicial[i][j]

        seguinte = transicao(inicial, "simultaneo")
        assert seguinte[0] == inicial[0]
        assert seguinte[-1] == inicial[-1]
        for i in range(tamanho + 2):
            assert seguinte[i][0] == inicial[i][0]
            assert seguinte[i][-1] == inicial[i][-1]

        fronteira = [0] * (2 * tamanho + 1)
        percurso = [criar_estado_inicial_com_fronteira(tamanho, fronteira)]
        for escolhida in [
            (1, 2), (2, 1), (1, 1), (2, 3), (2, 2),
            (1, 3), (3, 1), (3, 2), (3, 3),
        ]:
            percurso.append(transicao(percurso[-1], "individual", escolhida))
        assert percurso_valido(percurso, "individual")
        assert [len(celulas_vivas(estado)) for estado in percurso] == [
            9, 8, 7, 6, 5, 4, 3, 2, 1, 0
        ]
        assert estado_de_erro(percurso[-1])
        assert all(not estado[tamanho][tamanho] for estado in percurso)
        assert eh_estado_estavel(percurso[-1], "individual")
        assert not percurso_valido([percurso[0], percurso[-1]], "individual")

        fronteira = [0] * (2 * tamanho + 1)
        fronteira[4] = 1
        percurso = [criar_estado_inicial_com_fronteira(tamanho, fronteira)]
        for passo in range(7):
            percurso.append(transicao(percurso[-1], "simultaneo"))
        assert percurso_valido(percurso, "simultaneo")
        assert estado_de_erro(percurso[-1])
        assert [len(celulas_vivas(estado)) for estado in percurso] == [
            9, 6, 9, 7, 9, 5, 2, 0
        ]
        assert all(not estado[tamanho][tamanho] for estado in percurso)
        assert eh_estado_estavel(percurso[-1], "simultaneo")
        assert all(not estado_de_erro(estado) for estado in percurso[:-1])
        assert not percurso_valido([percurso[0], percurso[-1]], "simultaneo")

        grelha = [[False for j in range(tamanho + 2)] for i in range(tamanho + 2)]
        for j in (4, 5, 6):
            grelha[5][j] = True
        horizontal = tuple(tuple(linha) for linha in grelha)
        vertical = transicao(horizontal, "simultaneo")
        assert celulas_vivas(vertical) == [(4, 5), (5, 5), (6, 5)]
        assert transicao(vertical, "simultaneo") == horizontal
        assert not eh_estado_estavel(horizontal, "simultaneo")
        assert not eh_estado_inicial(horizontal)
        assert not percurso_valido([], "simultaneo")

    return (verificar_modelo,)


@app.cell
def _(mo, verificar_modelo):
    _linhas = ["| N | Testes de correção |", "| --- | --- |"]
    for _tamanho in (17, 25, 40):
        verificar_modelo(_tamanho)
        _linhas.append(f"| {_tamanho} | Todos passaram |")

    mo.md("\n".join(_linhas))
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Eficiência e escalabilidade

    Medimos o tempo médio de cinco chamadas a `transicao` para grelhas de
    dimensão crescente. Em cada tamanho, usamos o mesmo estado inicial,
    gerado com `seed=2026`. No modo individual, escolhemos a célula $(1,1)$.
    A criação do estado e a apresentação da tabela ficam fora da medição.

    O módulo `time` faz parte do Python. A função `time.perf_counter()`
    permite medir o intervalo entre o início e o fim das chamadas.
    Os tempos são apresentados em milissegundos e variam com o computador
    e com a carga do sistema.
    """)
    return


@app.cell
def _(criar_estado_inicial, mo, time, transicao):
    _repeticoes = 5
    _linhas = [
        "| N | Transição individual (ms) | Transição simultânea (ms) |",
        "| --- | --- | --- |",
    ]
    for _tamanho in (17, 25, 50, 100, 200):
        _estado = criar_estado_inicial(_tamanho, seed=2026)
        _tempos = []
        for _modo in ("individual", "simultaneo"):
            _celula = (1, 1) if _modo == "individual" else None
            _inicio = time.perf_counter()
            for _repeticao in range(_repeticoes):
                transicao(_estado, _modo, _celula)
            _tempo = (time.perf_counter() - _inicio) * 1000 / _repeticoes
            _tempos.append(_tempo)
        _linhas.append(f"| {_tamanho} | {_tempos[0]:.3f} | {_tempos[1]:.3f} |")

    mo.md("\n".join(_linhas))
    return


@app.cell
def _(mo):
    mo.md(r"""
    A função `sucessores` no modo individual constrói uma lista com
    $N^2$ estados completos. Medimos também esse custo, com três repetições
    por dimensão. Limitamos este teste a $N=50$ para evitar guardar listas
    muito grandes durante a execução normal do notebook.

    A coluna de células guardadas conta $N^2(N+2)^2$ posições nas grelhas
    da lista. É uma contagem de posições, não uma medição de bytes de memória.
    """)
    return


@app.cell
def _(criar_estado_inicial, mo, sucessores, time):
    _repeticoes = 3
    _linhas = [
        "| N | Escolhas individuais | Células guardadas | Tempo médio (ms) |",
        "| --- | --- | --- | --- |",
    ]
    for _tamanho in (17, 25, 40, 50):
        _estado = criar_estado_inicial(_tamanho, seed=2026)
        _inicio = time.perf_counter()
        for _repeticao in range(_repeticoes):
            sucessores(_estado, "individual")
        _tempo = (time.perf_counter() - _inicio) * 1000 / _repeticoes
        _escolhas = _tamanho * _tamanho
        _posicoes = _escolhas * (_tamanho + 2) ** 2
        _linhas.append(
            f"| {_tamanho} | {_escolhas} | {_posicoes} | {_tempo:.3f} |"
        )

    mo.md("\n".join(_linhas))
    return


@app.cell
def _(mo):
    mo.md(r"""
    **Interpretação dos custos.** Guardar um estado ocupa espaço da ordem
    de $N^2$. Uma transição individual altera apenas uma célula, mas esta
    implementação valida e copia a grelha inteira, pelo que demora
    $O(N^2)$. A transição simultânea também demora $O(N^2)$: percorre todas
    as células normais e consulta oito vizinhos para cada uma.

    Construir a lista de sucessores individuais custa $O(N^4)$ em tempo
    e em espaço, porque são produzidas $N^2$ cópias completas da grelha.
    A validação de um percurso de $L$ transições individuais custa
    $O(LN^4)$, pois volta a construir os sucessores em cada passo.
    Assim, duplicar $N$ multiplica aproximadamente por quatro o trabalho
    de uma transição e por dezasseis o trabalho de construir todos os
    sucessores individuais. As medições podem afastar-se dessas razões
    devido aos custos de memória e à variabilidade dos tempos.

    **Limite do modelo explícito.** Existem $2^{2N+1}$ estados iniciais e
    $2^{N^2+2N+1}$ estados válidos ao considerar todas as fronteiras iniciais.
    Para uma fronteira fixa, existem $2^{N^2}$ configurações normais
    possíveis, embora nem todas sejam necessariamente alcançáveis.
    Enumerar a FSM inteira torna-se impraticável mesmo para $N=17$.

    Os testes mostram que conseguimos calcular transições para grelhas
    maiores, mas não tornam viável explorar todos esses estados.
    A resolução usa percursos curtos e um argumento de estabilidade,
    juntamente com a justificação para qualquer $N>16$.
    """)
    return


@app.cell
def _(mo):
    mo.md(r"""
    ## Conclusões

    | Propriedade | Individual | Simultâneo |
    | --- | --- | --- |
    | Nunca se alcança o estado de erro | Falsa: erro em 9 passos | Falsa: erro em 7 passos |
    | Nenhuma célula fica permanentemente morta ou viva | Falsa: célula $(N,N)$ sempre morta | Falsa: célula $(N,N)$ sempre morta |

    **Os contraexemplos funcionam para qualquer $N>16$.** No percurso
    individual, apenas são atualizadas as nove células do bloco inicial.
    Acrescentar linhas ou colunas mortas não altera essas transições.

    No percurso simultâneo apresentado para $N=17$, as células normais vivas
    nunca ultrapassam a linha 4 nem a coluna 5. Ao aumentar $N$, as novas
    células e as novas partes da fronteira inicial são escolhidas mortas.
    Ficam longe das células vivas e não podem nascer, pois não têm três
    vizinhos vivos. Por indução nos passos do percurso, as mesmas posições
    continuam vivas em cada estado, chegando ao erro no passo 7. As
    fronteiras inferior e direita não influenciam este percurso.

    O argumento da célula permanentemente morta também não depende de $N$:
    $(N,N)$ fica longe das células vivas em ambos os percursos. Os estados
    finais são estáveis, pelo que ela continua morta indefinidamente.

    Estes resultados refutam as propriedades universais. Não significam
    que todas as fronteiras levem ao erro ou que todos os percursos sejam
    estáveis. Não foi necessário enumerar todo o espaço de estados: os
    percursos válidos e os estados finais estáveis constituem os contraexemplos.
    """)
    return


if __name__ == "__main__":
    app.run()
