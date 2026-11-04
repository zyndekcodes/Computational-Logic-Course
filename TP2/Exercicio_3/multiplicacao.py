# /// script
# requires-python = ">=3.12,<3.13"
# dependencies = ["marimo==0.25.2", "z3-solver==4.16.0.0"]
# ///

"""Notebook sobre a multiplicacao de inteiros do TP2."""

import marimo

__generated_with = "0.25.2"
app = marimo.App(width="medium", app_title="TP2 - Multiplicação de inteiros")


@app.cell
def _():
    import inspect
    import json
    from pathlib import Path

    import marimo as mo
    import z3

    import modelo as m
    import verificacao as v
    return Path, inspect, json, m, mo, v, z3


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # TP2 Exercício 3 Multiplicação de inteiros

    **Lógica Computacional 2026/2027**

    Grupo 8: Gonçalo Faria e Ângelo Fernandes.

    Neste exercício verificamos o algoritmo do professor. Modelamos o CFA como
    um SFOTS, verificamos o invariante por k-indução e analisamos a segurança
    e a terminação.

    Usamos vetores de 8 bits na execução principal e comparamos larguras de
    4, 6, 8, 12 e 16 bits nas medições. Um resultado `unknown` fica como
    inconclusivo. As demonstrações apresentam os argumentos que valem para
    qualquer largura.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Programa e decisões de modelação

    ```python
    x, y, z = a, b, 0
    while y != 0:
        if y % 2 == 0:
            x, y = 2*x, y//2
        else:
            y, z = y-1, z+x
    ```

    Representamos o estado por $(pc,a,b,x,y,z)$. Usamos $n$ bits para cada valor
    numérico e 3 bits para `pc`, que distingue os sete nodos do diagrama.
    Mantemos os dois erros separados e executamos as ações ao **sair** de cada
    nodo. Assim, o estado guarda os valores à entrada do nodo, como no
    documento do professor.

    No modelo principal usamos naturais de $0$ a $2^n-1$, com `ULT`, `ULE`
    e `LShR`. Há overflow quando o resultado não cabe nesse intervalo.
    Os valores são atualizados módulo $2^n$ e, se houver overflow, a execução
    segue diretamente para o erro. O ramo normal não fica disponível nesse caso.

    **Interpretação do overflow:** como o texto de apoio também descreve
    overflow *com sinal*, comparamos as duas interpretações. Não tratamos carry e
    overflow de sinal como a mesma coisa. O limite da alínea c) chega no caso
    sem sinal, mas não com sinal: com 8 bits, $15\times15=225>127$.
    Mais à frente apresentamos esse contraexemplo.

    Em `init`, fixamos $x=a,y=b,z=0$; a ação do nodo volta a copiar esses valores.
    Assim, o invariante pode ser escrito desde o estado inicial. Se esses valores
    fossem arbitrários, a propriedade teria de começar em `skip`.
    `stop` e os dois erros ficam absorventes para interpretar execuções infinitas.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Alínea a Estado inicial e transição

    Em $I(s)$ fixamos `pc=init`, $x=a$, $y=b$ e $z=0$. Mantemos os operandos
    $a,b$ constantes. Para $T(s,s')$, juntamos os casos da tabela com uma
    disjunção e mantemos os campos que não aparecem na ação.

    | Origem | Condição | Ação e destino |
    |---|---|---|
    | init | verdadeira | $(x',y',z')=(a,b,0)$, skip |
    | skip | $y=0$ | stop |
    | skip | $y>0$ par | left |
    | skip | $y>0$ ímpar | right |
    | left | verdadeira | $(x',y',z')=(2x,\lfloor y/2\rfloor,z)$; erro se não cabe, senão skip |
    | right | verdadeira | $(x',y',z')=(x,y-1,z+x)$; erro se não cabe, senão skip |
    | stop ou erro | verdadeira | mantém o estado |

    Sem sinal, detetamos overflow em `left` quando
    $x>\lfloor(2^n-1)/2\rfloor$ e em `right` quando a soma modular fica
    menor que $z$. Fazemos estes testes explicitamente: o Z3 não lança uma
    exceção de overflow.
    """)
    return


@app.cell(hide_code=True)
def _(inspect, m, mo):
    mo.md("### Código do modelo\n\n```python\n" + inspect.getsource(m) + "\n```")
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Exemplo de execução

    Para ver o percurso, usamos um exemplo de 8 bits. Cada linha mostra
    os valores à entrada de um nodo do CFA.
    """)
    return


@app.cell
def _(mo):
    # Estas entradas podem ser alteradas para experimentar outro percurso.
    a_exemplo = 13
    b_exemplo = 11
    mo.md(f"Exemplo: **a={a_exemplo}, b={b_exemplo}, n=8**.")
    return a_exemplo, b_exemplo


@app.cell
def _(a_exemplo, b_exemplo, m, mo, v):
    caminho = m.simular(a_exemplo, b_exemplo, 8)
    mo.md(v.tabela_markdown(v.tabela_caminho(caminho)))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Alínea b Invariante por k indução

    Verificamos $P(s):xy+z=ab\pmod{2^n}$. Nesta fase trabalhamos módulo $2^n$;
    só podemos passar à igualdade de inteiros depois de excluir a perda de bits.

    Usamos duas consultas na k-indução. Na **base**, procuramos uma violação de $P$
    num prefixo que começa em $I$. No **passo**, procuramos $k$ estados consecutivos
    com $P$ seguidos de um sem $P$. Não acrescentamos $I$ ao passo: este tem de
    funcionar para qualquer segmento que cumpra as hipóteses indutivas.

    Com $k=1$, podemos obter `sat` por causa de um estado `left` com $y$ ímpar,
    que não é alcançável. Isso não representa um erro numa execução real.
    Com $k=2$, a transição anterior já força a paridade correta e obtemos
    `unsat` nas larguras verificadas. Também seria possível juntar o invariante de
    controlo e usar $k=1$.

    Algebricamente, no ramo par $(2x)(y/2)+z=xy+z$; no ímpar,
    $x(y-1)+(z+x)=xy+z$. Ambas as identidades também valem módulo $2^n$,
    mesmo no passo que chega ao erro, pois a ação ocorre antes da escolha do ramo.
    """)
    return


@app.cell
def _(mo):
    # Usamos 8 bits como referencia; com 4 ou 6 as consultas sao mais rapidas.
    bits_prova = 8
    mo.md(f"Largura das consultas seguintes: **n={bits_prova}**. "
          "Usamos 30 s por consulta nas provas b/c e 3 s na tabela de escala. "
          "Para repetir noutra largura, basta alterar `bits_prova` nesta célula.")
    return (bits_prova,)


@app.cell
def _(bits_prova, mo, v):
    resultado_b = v.verificar_modular(bits_prova, timeout_ms=30000)
    mo.md(f"Base: **{resultado_b['base']['estado']}**; passo k=2: "
          f"**{resultado_b['passo']['estado']}**; provado: **{resultado_b['provado']}**.")
    return (resultado_b,)


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Alínea c Segurança com operandos limitados

    Escrevemos $M=2^n$. Para representar a hipótese $a,b<\sqrt M$ com inteiros,
    usamos $a,b\leq\lfloor\sqrt{M-1}\rfloor$. Assim também cobrimos $n$ ímpar,
    sem arredondar $n/2$ para baixo. Da hipótese obtemos $ab<M$.

    Para provar a segurança, juntamos a `não erro` o controlo, a hipótese de
    entrada e a igualdade **exata** $xy+z=ab$. Nesta igualdade alargamos os
    valores para $2n$ bits, onde até o máximo $xy+z$ cabe sem wraparound.
    De facto, $xy+z\leq(M-1)^2+(M-1)<M^2=2^{2n}$.
    Mantemos os dados do SFOTS com $n$ bits; só alargamos a fórmula de prova.

    No ramo par, $y\geq2$ e $2x\leq xy\leq ab<M$. No ímpar,
    $z+x\leq z+xy=ab<M$. Por isso, nenhuma ação pode ir para erro. Verificamos
    o invariante reforçado por indução com $k=1$, um caso particular de
    k-indução. Não assumimos que os estados intermédios satisfazem o inicial.

    Em `stop`, $y=0$; a igualdade exata dá $z=ab$. Assim, a segurança liga a
    propriedade modular da alínea b) ao resultado inteiro pretendido.
    """)
    return


@app.cell
def _(bits_prova, mo, v):
    resultado_c = v.verificar_seguranca(bits_prova, timeout_ms=30000)
    mo.md(f"Base: **{resultado_c['base']['estado']}**; passo fortalecido k=1: "
          f"**{resultado_c['passo']['estado']}**; provado: **{resultado_c['provado']}**.")
    return (resultado_c,)


@app.cell(hide_code=True)
def _(inspect, m, mo, v):
    exemplo_sinal = m.simular(15, 15, 8, "com_sinal")
    mo.md(inspect.cleandoc(r"""
        ### Comparação com overflow de sinal

        Ao usar overflow de sinal no mesmo CFA, obtemos erro para $a=b=15,n=8$,
        apesar de cumprir o limite do enunciado. Nessa interpretação, a alínea c)
        não se verifica tal como está escrita. Mantemos esta semântica no
        código para permitir repetir o exemplo.

        Uma condição suficiente, distinta da original, é $ab<2^{n-1}$,
        com operandos inicialmente não negativos. Analisamos esta hipótese à parte,
        sem a confundir com o limite original.
        """) + "\n\n" + v.tabela_markdown(v.tabela_caminho(exemplo_sinal)))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Alínea d Animação e terminação

    Para entradas livres, verificamos $\mathbf{AF}(stop\lor erro)$, ou
    $\mathbf G\mathbf F(stop\lor erro)$ nas execuções absorventes. Isto é
    **terminar**, eventualmente com erro. A propriedade mais forte
    $\mathbf{AF}(stop)$ não vale para entradas arbitrárias; por exemplo,
    $a=200,b=2,n=8$ produz erro em `left`. Com a hipótese da alínea c), a
    segurança exclui erro e obtemos $\mathbf{AF}(stop)$.

    Usamos a variante $R=0$ nos terminais e $R=2\,u(y)+\delta(pc)$ nos restantes,
    onde $u$ é a interpretação sem sinal e $\delta$ vale 3 em `init`, 2 em
    `skip` e 1 em `left/right`. Codificamos $R$ com $n+2$ bits: o máximo
    $2^{n+1}+1$ cabe, pelo que a ordem unsigned é uma ordem natural sem wraparound.

    Em `init` e na escolha do ramo, $R$ desce 1. Em `left`,
    $2y+1\to y+2$, com $y\geq2$. Em `right`, $2y+1\to2y$.
    Ao chegar a um terminal desce para 0. O invariante de controlo garante
    as condições de cada caso. Como não existem bloqueios nem descidas
    infinitas nos naturais, todas as execuções chegam a um terminal.
    Não é necessária uma hipótese de fairness.

    Em `eventualmente_terminal`, codificamos a disjunção temporal num prefixo.
    Como complemento à variante, verificamos a negação dessa fórmula até $4n$
    passos, usando o limite demonstrado na análise de complexidade.
    """)
    return


@app.cell
def _(bits_prova, mo, v):
    resultado_d = v.verificar_terminacao(bits_prova)
    mo.md(f"Controlo indutivo: **{resultado_d['controlo']['provado']}**; "
          f"rank positivo: **{resultado_d['rank_positivo']['estado']}**; "
          f"rank desce: **{resultado_d['rank_desce']['estado']}**; "
          f"terminação provada: **{resultado_d['provado']}**.")
    return (resultado_d,)


@app.cell
def _(mo, v):
    # Usamos 4 bits e 16 passos para complementar a prova por variante.
    resultado_temporal = v.verificar_animacao_limitada(4)
    resultado_temporal_seguro = v.verificar_animacao_limitada(
        4, "enunciado", so_sucesso=True
    )
    mo.md(
        "Verificação temporal limitada, **n=4** e **16 passos**. "
        f"Negação de atingir `stop` ou erro: **{resultado_temporal['estado']}**. "
        "Sob a hipótese da alínea c), negação de atingir `stop`: "
        f"**{resultado_temporal_seguro['estado']}**. "
        "Cada `unsat` exclui o respetivo contraexemplo neste desenrolamento."
    )
    return resultado_temporal, resultado_temporal_seguro


@app.cell(hide_code=True)
def _(inspect, mo, v):
    mo.md("### Código das obrigações de prova\n\n```python\n" + inspect.getsource(v) + "\n```")
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Testes e capacidade de escalar

    Em `testes.py` reunimos seis testes: produtos e percursos, todas as
    entradas de 4 bits nos dois modelos com comparação das transições Z3,
    k-indução do invariante, segurança, terminação e contraprovas, e determinismo
    com prioridade do erro. Correm com `python -B -m unittest -v testes`.

    Em `experiencias.py`, medimos as consultas com a mesma seed e um timeout
    explícito. A tabela mostra as medições guardadas, não estimativas.
    Um resultado `unknown` é **inconclusivo**, não é prova nem contraexemplo.
    As demonstrações para qualquer $n$ distinguem-se das consultas Z3, que só
    certificam a largura usada em cada consulta.
    """)
    return


@app.cell(hide_code=True)
def _(Path, json, mo, v):
    ficheiro_resultados = Path(__file__).resolve().parent / "resultados" / "verificacao.json"
    dados_medidos = json.loads(ficheiro_resultados.read_text(encoding="utf-8"))
    linhas_escala = []
    for linha_medida in dados_medidos["provas_por_largura"]:
        for nome_prova in ("modular", "seguranca"):
            medicao = linha_medida[nome_prova]
            linhas_escala.append(dict(n=linha_medida["n"], prova=nome_prova,
                                     base=medicao["base"]["estado"],
                                     passo=medicao["passo"]["estado"],
                                     segundos=round(medicao["base"]["segundos"] +
                                                    medicao["passo"]["segundos"], 4)))
    texto_medicoes = (
        f"Ambiente medido: Python {dados_medidos['ambiente']['python']}, "
        f"Z3 {dados_medidos['ambiente']['z3']}. "
        f"Timeout por consulta: {dados_medidos['ambiente']['timeout_ms_por_consulta']} ms.\n\n"
        + v.tabela_markdown(linhas_escala)
    )
    mo.md(texto_medicoes)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Complexidade e limites

    Numa execução sem erro, para $b>0$, há exatamente
    $\operatorname{bitlength}(b)-1+\operatorname{popcount}(b)$ iterações,
    no máximo $2n-1$. Cada iteração ocupa dois passos do CFA; incluindo `init`
    e a passagem a `stop`, são no máximo $4n$ transições. Um erro só encurta
    o percurso. Para $b=0$ são duas transições.
    Contando operações sobre palavras fixas, obtemos $O(n)$ operações.
    Contando o custo por bit, somas e deslocamentos custam $O(n)$, pelo que
    obtemos $O(n^2)$ nesta implementação. Não confundimos isto com o limite
    ótimo da multiplicação.

    O estado ocupa $5n+3$ bits. Um desenrolamento de $k$ passos usa $O(kn)$
    bits de estado, mas as multiplicações nas fórmulas tornam a pesquisa mais
    pesada. O tempo do solver não tem garantia polinomial; não extrapolamos
    os resultados de 8 bits para uma certificação automática de 64 bits.

    `simular` guarda o percurso para inspeção, usando até $O(n^2)$ bits no
    modelo simples. Sem guardar o percurso, bastam $O(n)$ bits de estado.

    A comparação sem/com sinal esclarece a interpretação do overflow;
    os testes e as medições verificam o modelo e mostram os limites do solver.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Fontes e reprodução

    - *Lógica Computacional 2026-2027 - Trabalhos Práticos*, pp. 1-3 e 7,
      PDF fornecido no contexto da cadeira.
    - *Lógica Computacional: Multiplicação de Inteiros*, pp. 1-6; em particular,
      CFA na p. 2 e semântica dos nodos na p. 3.
    - [Microsoft Z3 Guide, Bitvectors](https://microsoft.github.io/z3guide/docs/theories/Bitvectors/).
    - [Documentação Marimo](https://docs.marimo.io/guides/exporting/).

    Os comandos e o resumo do trabalho estão no README do TP2 (`../README.md`).
    As demonstrações e a análise de complexidade estão neste notebook.
    """)
    return


if __name__ == "__main__":
    app.run()
