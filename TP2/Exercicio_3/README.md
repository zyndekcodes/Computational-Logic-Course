# TP2 Exercício 3 Multiplicação de inteiros

Lógica Computacional 2026/2027. Grupo 8: Gonçalo Faria e Ângelo Fernandes.

Neste exercício modelo o algoritmo de multiplicação como um SFOTS em Z3.
No notebook explico o estado e as transições, verifico o invariante por
k-indução e analiso a segurança e a terminação. No relatório desenvolvo as
provas, as decisões de modelação e a complexidade.

## Abrir e executar

Uso Python **3.12**, com as dependências fixadas em `requirements.txt`
e na metadata do notebook. Para preparar o ambiente e abrir o trabalho,
corro estes comandos na pasta de `multiplicacao.py` (no repositório,
`TP2/Exercicio_3`):

```bash
python3.12 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python -m marimo edit multiplicacao.py
```

Se já tiver o ambiente criado, corro só o último comando. Mantenho o notebook
com os módulos da mesma pasta e `resultados/verificacao.json`, que é lido
durante a execução.

## Testar

```bash
.venv/bin/python -B -m unittest -v testes
.venv/bin/python -m marimo check --strict multiplicacao.py
.venv/bin/python -B experiencias.py
```

Nos seis testes cubro produtos, comparação exaustiva das transições de
4 bits, k-indução, segurança, terminação e determinismo. Testo também as
duas interpretações de overflow e a função complementar de convolução.

Ao correr as experiências, atualizo `resultados/verificacao.json` e
`resultados/escala.csv`. Uso um limite de 3 segundos nas consultas da tabela
de escala e 30 segundos por consulta nas provas de referência de 8 bits.
Para alterar o limite da tabela, uso:

```bash
.venv/bin/python -B experiencias.py --timeout-ms 5000
```

Só considero a propriedade provada para a largura escolhida com `unsat`
na base **e** no passo. Um `sat` no passo pode representar um segmento não
alcançável. Trato `unknown` como inconclusivo. No relatório deixo também as
demonstrações para qualquer largura.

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

Guardo a licença da coleção do artigo opcional em `referencias/licenca_artigo.txt`.

## Pontos de interpretação a não perder

Uso unsigned no modelo principal e verifico a segurança da alínea c). A leitura
de overflow **com sinal**, também discutida pelo professor, não é equivalente:
`15*15` com 8 bits satisfaz o limite de entrada mas excede 127. Essa variante
também está no código e explico o contraexemplo no notebook. Não uso a
segurança sem sinal como prova da propriedade com sinal.

Terminar para entradas arbitrárias significa chegar a `stop` **ou** erro.
Provo que chego sempre a `stop` sob a hipótese que impede overflow.

Como o enunciado não tem bónus explícitos, separo as extensões das quatro
alíneas obrigatórias. Na nota sobre multiplicação abaixo de `n log n`
não altero o algoritmo pedido.

## Exportações

Deixo o HTML e o PDF em `resultados/` para permitir a leitura da execução sem
instalar as dependências. Para os atualizar depois de alterar o notebook,
uso:

```bash
.venv/bin/python -m pip install -r requirements-export.txt
.venv/bin/python -m playwright install chromium --only-shell
.venv/bin/python -m marimo export html multiplicacao.py -o resultados/multiplicacao.html --force
.venv/bin/python -m marimo export pdf multiplicacao.py -o resultados/multiplicacao.pdf --no-include-inputs --no-rasterize-outputs --force
```

Mostro o código do modelo e das provas no conteúdo do notebook, por isso
fica visível no PDF mesmo com `--no-include-inputs`.
