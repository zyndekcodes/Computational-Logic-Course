import marimo

app = marimo.App(width="medium")


@app.cell
def _():
    import marimo as mo

    return (mo,)


@app.cell
def _(mo):
    mo.md(
        r"""
        # TP2 — Exercício 1: autómato celular

        Considera-se uma grelha de células booleanas, em que 0 representa uma
        célula morta e 1 representa uma célula viva. As células normais ocupam
        as posições $(i,j) \in \{1,\ldots,N\}^2$, com $N > 16$.

        No estado inicial, apenas $(1,1)$, $(1,2)$, $(2,1)$ e $(2,2)$ estão vivas.
        As células da fronteira inicial mantêm os valores escolhidos no início;
        as da fronteira final mantêm-se mortas.
        """
    )
    return


@app.cell
def _(mo):
    mo.md(
        r"""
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
        """
    )
    return


@app.cell
def _():
    import random

    return (random,)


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

        for i, j in ((1, 1), (1, 2), (2, 1), (2, 2)):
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
        vivas = {(1, 1), (1, 2), (2, 1), (2, 2)}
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
    return (estado0, n)


@app.cell
def _(mo):
    mo.md(
        r"""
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

        As propriedades a verificar são a não alcançabilidade do estado em que
        todas as células normais estão mortas e a ausência de células normais
        permanentemente mortas ou vivas.
        """
    )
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

    return contar_vizinhos, proximo_valor, sucessores, transicao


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
    return (estado1, modo)


@app.cell
def _(criar_estado_inicial_com_fronteira, eh_estado_inicial, estado0, mo, n, sucessores):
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


if __name__ == "__main__":
    app.run()
