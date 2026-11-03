# TP2 Exercício 3 Multiplicação de inteiros

Lógica Computacional 2026/2027. Gonçalo Faria e Ângelo Fernandes.

Modelação do algoritmo de multiplicação através de um SFOTS em Z3. O notebook
apresenta o estado e as transições, a k-indução do invariante, a segurança e
a terminação. O relatório desenvolve as provas, as decisões e a complexidade.

## Abrir e executar

Usar Python **3.12**. As dependências estão fixadas em `requirements.txt`
e na metadata do notebook. Executar os comandos na pasta que contém
`multiplicacao.py`, que no repositório é `TP2/Exercicio_3`:

```bash
python3.12 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -m marimo edit multiplicacao.py
```

Se o ambiente já existir, basta o último comando. O notebook importa os módulos
da mesma pasta e lê `resultados/verificacao.json`; não deve ser movido sozinho.

## Testar

```bash
.venv/bin/python -B -m unittest -v testes
.venv/bin/python -m marimo check --strict multiplicacao.py
.venv/bin/python -B experiencias.py
```

Os seis testes cobrem produtos, a comparação exaustiva das transições de
4 bits, k-indução, segurança, terminação e determinismo. Incluem as duas
interpretações de overflow e a função complementar de convolução.

As experiências atualizam `resultados/verificacao.json` e `resultados/escala.csv`.
Por omissão, as consultas da tabela de escala têm um limite de 3 segundos;
as provas de referência de 8 bits usam 30 segundos por consulta. Para alterar
o limite da tabela:

```bash
.venv/bin/python -B experiencias.py --timeout-ms 5000
```

`unsat` na base **e** no passo significa prova para a largura escolhida.
`sat` no passo indutivo pode ser um segmento não alcançável. `unknown` é
inconclusivo, nunca prova. As provas matemáticas paramétricas estão no relatório.

## Estrutura

| Ficheiro | Conteúdo |
|---|---|
| `multiplicacao.py` | Notebook principal, com explicação, código integral e consultas executadas |
| `modelo.py` | Estado, inicial, transição, overflow, invariantes, variante e simulador |
| `verificacao.py` | k-indução, BMC e obrigações de terminação |
| `testes.py` | Seis testes de aceitação, incluindo comparação exaustiva de 4 bits |
| `experiencias.py` | Reproduz e guarda as medições e contraexemplos |
| `bonus_convolucao.py` | Ilustração curta da multiplicação por convolução, sem acelerar o CFA |
| `relatorio.md` | Decisões de modelação, demonstrações e complexidade |
| `requirements.txt` | Dependências de execução |
| `requirements-export.txt` | Dependências adicionais para exportar |
| `resultados/` | Resultados JSON/CSV, notebook executado em HTML e cópia PDF |
| `referencias/` | Cópias dos dois PDFs da cadeira e artigo opcional |

A licença da coleção do artigo opcional está em `referencias/licenca_artigo.txt`.

## Pontos de interpretação a não perder

O modelo principal é unsigned e satisfaz a segurança da alínea c). A leitura
de overflow **com sinal**, também discutida pelo professor, não é equivalente:
`15*15` com 8 bits satisfaz o limite de entrada mas excede 127. Essa variante
é implementada e o contraexemplo está explicado. Não se usa a segurança sem
sinal como prova da propriedade com sinal.

Terminar para entradas arbitrárias significa chegar a `stop` **ou** erro.
Chegar sempre a `stop` é provado sob a hipótese que impede overflow.

O enunciado não tem bónus explícitos para este exercício. As extensões estão
separadas das quatro alíneas obrigatórias. A nota sobre multiplicação abaixo
de `n log n` não altera o algoritmo pedido.

## Exportações

O HTML e o PDF em `resultados/` permitem consultar a execução sem instalar
as dependências. Para os atualizar depois de alterar o notebook:

```bash
.venv/bin/python -m pip install -r requirements-export.txt
.venv/bin/python -m playwright install chromium --only-shell
.venv/bin/python -m marimo export html multiplicacao.py -o resultados/multiplicacao.html --force
.venv/bin/python -m marimo export pdf multiplicacao.py -o resultados/multiplicacao.pdf --no-include-inputs --no-rasterize-outputs --force
```

O código do modelo e das provas é mostrado no conteúdo do notebook e mantém-se
visível no PDF, mesmo com `--no-include-inputs`.
