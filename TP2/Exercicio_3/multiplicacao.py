# /// script
# requires-python = ">=3.12,<3.13"
# dependencies = ["marimo==0.25.2", "z3-solver==4.16.0.0"]
# ///

"""TP2, exercicio 3: multiplicacao de inteiros."""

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
    from bonus_convolucao import multiplicar_convolucao
    return Path, inspect, json, m, mo, multiplicar_convolucao, v, z3


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    # TP2 Exercício 3 Multiplicação de inteiros

    **Lógica Computacional 2026/2027**

    Grupo: Gonçalo Faria e Ângelo Fernandes.

    O objetivo é verificar o algoritmo do professor, não substituir esse
    algoritmo por um multiplicador mais rápido. Construímos o SFOTS, verificamos
    o invariante por k-indução, analisamos a segurança e provamos a terminação.
    O exercício 1 do grupo é desenvolvido separadamente pelo Ângelo.

    A execução principal usa vetores de 8 bits. As medições comparam larguras
    de 4, 6, 8, 12 e 16 bits. Um resultado `unknown` é mantido como inconclusivo;
    as demonstrações matemáticas explicam quais os argumentos que valem para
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

    O estado é $(pc,a,b,x,y,z)$. Os cinco valores numéricos têm $n$ bits;
    `pc` tem 3 bits para representar os sete nodos do diagrama. Mantemos os dois
    erros distintos. As ações executam-se ao **sair** de cada nodo: o estado
    contém os valores à sua entrada, tal como no documento do professor.

    Por omissão, os dados são naturais de $0$ a $2^n-1$. Usamos `ULT`, `ULE`
    e `LShR`. Overflow significa que a operação não cabe nesse intervalo.
    A ação atualiza os valores módulo $2^n$ e o destino é imediatamente o erro;
    nunca se permite escolher também o ramo normal.

    **Ambiguidade do enunciado:** o texto de apoio também descreve overflow
    *com sinal*. Para não confundir carry com overflow de sinal, implementamos
    ambas as interpretações. O limite da alínea c) é suficiente sem sinal,
    mas não com sinal: com 8 bits, $15\times15=225>127$. A comparação com
    sinal é apresentada adiante; não é ocultada nem dada como uma prova positiva.

    Normalizamos `init` com $x=a,y=b,z=0$, que a sua ação volta a copiar.
    Isto permite enunciar o invariante também no estado inicial; se os valores
    de entrada de `init` fossem arbitrários, a propriedade começaria em `skip`.
    `stop` e ambos os erros são absorventes, para interpretar execuções infinitas.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Alínea a Estado inicial e transição

    $I(s)$ fixa `pc=init`, $x=a$, $y=b$, $z=0$. Os operandos $a,b$ são
    constantes em todas as transições. A relação $T(s,s')$ é a disjunção dos
    seguintes casos, mantendo inalterado tudo o que não é indicado.

    | Origem | Condição | Ação e destino |
    |---|---|---|
    | init | verdadeira | $(x',y',z')=(a,b,0)$, skip |
    | skip | $y=0$ | stop |
    | skip | $y>0$ par | left |
    | skip | $y>0$ ímpar | right |
    | left | verdadeira | $(x',y',z')=(2x,\lfloor y/2\rfloor,z)$; erro se não cabe, senão skip |
    | right | verdadeira | $(x',y',z')=(x,y-1,z+x)$; erro se não cabe, senão skip |
    | stop ou erro | verdadeira | mantém o estado |

    No caso sem sinal, `left` não cabe se $x>\lfloor(2^n-1)/2\rfloor$.
    `right` não cabe se a soma modular ficar menor que $z$. As fórmulas não
    tentam descobrir o erro a partir de uma exceção do Z3, porque ela não existe.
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

    O exemplo usa 8 bits. Cada linha é a entrada de um nodo do CFA.
    """)
    return


@app.cell
def _(mo):
    # Alterar estes valores no editor volta a calcular o percurso.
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

    A propriedade é $P(s):xy+z=ab\pmod{2^n}$. Não se pode ler esta igualdade
    modular como uma igualdade de inteiros sem demonstrar que não houve perda.

    A k-indução usa duas consultas. A **base** procura uma violação de $P$
    num prefixo iniciado em $I$. O **passo** procura $k$ estados consecutivos
    com $P$ seguidos de um sem $P$. O passo não contém $I$: tem de funcionar
    para qualquer segmento que satisfaça as hipóteses indutivas.

    Para $k=1$, o passo simples pode dar `sat`: admite, por exemplo, `left`
    com $y$ ímpar, que não é alcançável. Não é um contraexemplo à execução.
    Para $k=2$, a transição anterior já força a paridade correta e as consultas
    são `unsat` nas larguras verificadas. Alternativamente, acrescentar o
    invariante de controlo permite a indução com $k=1$.

    Algebricamente, no ramo par $(2x)(y/2)+z=xy+z$; no ímpar,
    $x(y-1)+(z+x)=xy+z$. Ambas as identidades também valem módulo $2^n$,
    mesmo no passo que chega ao erro, pois a ação ocorre antes da escolha do ramo.
    """)
    return


@app.cell
def _(mo):
    # 4 ou 6 bits sao mais rapidos; 8 e a largura da execucao de referencia.
    bits_prova = 8
    mo.md(f"Largura das consultas seguintes: **n={bits_prova}**. "
          "As provas b/c usam 30 s por consulta; a tabela de escala usa 3 s. "
          "Alterar `bits_prova` nesta célula para repetir noutra largura.")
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

    Seja $M=2^n$. A hipótese é $a,b<\sqrt M$. Para operandos inteiros,
    codificamos exatamente $a,b\leq\lfloor\sqrt{M-1}\rfloor$, sem arredondar
    $n/2$ para baixo quando $n$ é ímpar. Logo $ab<M$.

    Para provar segurança, fortalecemos `não erro` com o controlo, a hipótese
    de entrada e a igualdade **exata** $xy+z=ab$. Nesta igualdade usamos
    extensões a $2n$ bits: até o máximo $xy+z$ cabe, portanto ela não esconde
    wraparound. O SFOTS continua a ter dados de $n$ bits; só a fórmula de prova
    usa a representação alargada.

    No ramo par, $y\geq2$ e $2x\leq xy\leq ab<M$. No ímpar,
    $z+x\leq z+xy=ab<M$. Nenhuma ação pode ir para erro. O fortalecimento é
    provado por indução com $k=1$, caso particular de k-indução, sem assumir
    que os estados intermédios continuam a satisfazer o inicial.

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

        O mesmo CFA com overflow de sinal chega a erro para $a=b=15,n=8$,
        apesar de cumprir o limite do enunciado. Logo, nessa leitura, a alínea c)
        não é verdadeira tal como está escrita. O código disponibiliza essa
        semântica para reproduzir o problema.

        Uma condição suficiente, distinta da original, é $ab<2^{n-1}$,
        com operandos inicialmente não negativos. Não alteramos silenciosamente
        o limite original para obter `unsat`.
        """) + "\n\n" + v.tabela_markdown(v.tabela_caminho(exemplo_sinal)))
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Alínea d Animação e terminação

    A propriedade universal é $\mathbf{AF}(stop\lor erro)$, ou
    $\mathbf G\mathbf F(stop\lor erro)$ nas execuções absorventes. Isto é
    **terminar**, eventualmente com erro. A propriedade mais forte
    $\mathbf{AF}(stop)$ não vale para entradas arbitrárias; por exemplo,
    $a=200,b=2,n=8$ produz erro em `left`. Com a hipótese da alínea c), a
    segurança exclui erro e obtemos $\mathbf{AF}(stop)$.

    A variante é $R=0$ nos terminais e $R=2\,u(y)+\delta(pc)$ nos restantes,
    onde $u$ é a interpretação sem sinal e $\delta$ vale 3 em `init`, 2 em
    `skip` e 1 em `left/right`. Codificamos $R$ com $n+2$ bits: o máximo
    $2^{n+1}+1$ cabe, pelo que a ordem unsigned é uma ordem natural sem wraparound.

    Em `init` e na escolha do ramo, $R$ desce 1. Em `left`,
    $2y+1\to y+2$, com $y\geq2$. Em `right`, $2y+1\to2y$.
    Ao chegar a um terminal desce para 0. O invariante de controlo garante
    as condições de cada caso. Como não existem bloqueios nem descidas
    infinitas nos naturais, todas as execuções chegam a um terminal.
    Não foi acrescentada uma hipótese de fairness.

    A função `eventualmente_terminal` codifica a disjunção temporal num prefixo.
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
    # O desenrolamento usa 4 bits e 16 passos; a prova por variante esta acima.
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

    `testes.py` tem seis testes de aceitação: produtos e percursos, todas as
    entradas de 4 bits nos dois modelos com comparação das transições Z3,
    k-indução do invariante, segurança, terminação e contraprovas, e determinismo
    com prioridade do erro. Executam-se com `python -B -m unittest -v testes`.

    `experiencias.py` mede as consultas com a mesma seed e um timeout explícito.
    O ficheiro seguinte contém medições reais, não números estimados. Uma linha
    com `unknown` significa **inconclusivo**, não prova nem contraexemplo.
    As provas matemáticas anteriores são paramétricas em $n$; uma consulta Z3
    só certifica a largura usada nessa consulta.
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

    Para $b>0$, há exatamente
    $\operatorname{bitlength}(b)-1+\operatorname{popcount}(b)$ iterações,
    no máximo $2n-1$. Cada iteração ocupa dois passos do CFA; incluindo `init`
    e a passagem a `stop`, são no máximo $4n$ transições. Para $b=0$ são duas.
    Contando operações sobre palavras fixas, são $O(n)$ operações. No modelo
    de custo por bit, somas e deslocamentos custam $O(n)$, dando $O(n^2)$
    para esta implementação simples. Isto não é o limite ótimo de multiplicação.

    O estado ocupa $5n+3$ bits. Um desenrolamento de $k$ passos usa $O(kn)$
    bits de estado, mas as multiplicações nas fórmulas tornam a pesquisa mais
    pesada. O tempo do solver não tem garantia polinomial; não extrapolamos
    os resultados de 8 bits para uma certificação automática de 64 bits.

    `simular` guarda o percurso para inspeção, usando até $O(n^2)$ bits no
    modelo simples. Sem guardar o percurso, bastam $O(n)$ bits de estado.

    O enunciado não identifica bónus separados. As comparações sem/com sinal,
    a verificação exaustiva e o estudo de escala são extensões deste trabalho.
    """)
    return


@app.cell(hide_code=True)
def _(mo):
    mo.md(r"""
    ## Nota opcional Multiplicação abaixo de n log n

    O manuscrito *Integer multiplication below n log n* (OpenAI, 23/09/2026)
    anuncia $O(n(\log n)^{1-\kappa})$, com $\kappa=2^{-182}$, numa máquina
    de Turing com um número fixo de fitas. É uma afirmação sobre complexidade
    assintótica; o próprio artigo refere constantes e limiares enormes.
    Não é uma aceleração prática deste programa nem uma prova nossa do resultado.

    A introdução reduz a multiplicação a convoluções e procura poupar no movimento
    dos dados e nas camadas de transformadas. Ficamos por esta ideia de alto
    nível. O repositório dos autores avisa que há resultados sem formalização
    completa e possíveis problemas; esta nota não certifica o manuscrito.
    Não se deve confundir limite superior com prova de complexidade ótima.

    Fontes: [manuscrito original](https://github.com/openai/math/blob/main/preprints/Integer-multiplication-below-n-log-n-September-23-2026/paper.pdf)
    e [estado da coleção](https://github.com/openai/math).
    """)
    return


@app.cell(hide_code=True)
def _(inspect, mo, multiplicar_convolucao):
    demo_convolucao = multiplicar_convolucao(13, 11)
    mo.md(inspect.cleandoc(r"""
    ### Ilustração independente da redução a convolução

    Escrevendo $a=\sum_i a_i2^i$ e $b=\sum_j b_j2^j$, segue-se pela
    distributividade que $ab=\sum_k(\sum_{i+j=k}a_i b_j)2^k$.
    Os coeficientes são uma convolução dos bits; depois propagam-se os carries.
    A implementação abaixo usa dois ciclos: continua a ter custo quadrático,
    **não** reproduz a melhoria do manuscrito e não substitui o CFA.
    """) + f"\n\nPara 13 e 11: coeficientes `{demo_convolucao['coeficientes']}`, "
           f"produto **{demo_convolucao['produto']}**.\n\n```python\n" +
           inspect.getsource(multiplicar_convolucao) + "\n```")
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

    `README.md` reúne os comandos. A discussão está em `relatorio.md`.
    """)
    return


if __name__ == "__main__":
    app.run()
