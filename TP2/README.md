# TP2 — Exercícios 1 e 3

Lógica Computacional 2026/2027

Grupo 8 — Gonçalo Faria e Ângelo Fernandes

## Exercício 1 — Game of Life

Estudo de uma variante do Conway's Game of Life através de uma máquina de estados finita.

### Problema

As células normais formam uma grelha $N \times N$, com $N > 16$. No estado inicial, apenas as células $(1,1)$, $(1,2)$, $(2,1)$ e $(2,2)$ estão vivas. As células da fronteira inicial têm valores fixos escolhidos aleatoriamente; as da fronteira final estão sempre mortas.

Cada célula normal evolui segundo a regra B3/S23. O modelo considera duas formas de atualização: uma célula por transição ou todas as células em simultâneo.

Pretende-se verificar se o estado em que todas as células normais estão mortas é alcançável e se alguma célula normal pode permanecer morta ou viva para sempre.

### Uso de LLMs

O ChatGPT foi utilizado como apoio para:

- dar contexto e compreender as regras do Game of Life;
- esclarecer o uso da library Random, apresentação de texto e tabelas no Marimo;
- esclarecer autotransições e a validação de percursos;
- validar contraexemplos apresentados para as duas propriedades.

[Link da conversa](https://chatgpt.com/s/cx_6aea937be2dc81919e463c1631ec2c01).

### Abrir o notebook

Na pasta `Exercicio_1`:

```bash
marimo edit exercicio1.py
```

## Exercício 3 — Multiplicação de inteiros

Modelação e verificação do algoritmo de multiplicação fornecido pelo professor, através de um SFOTS em Z3.

### Problema

O estado inclui a posição no CFA e os valores de `a`, `b`, `x`, `y` e `z`. Os dados são representados por BitVecs de `n` bits. O trabalho está dividido nas quatro alíneas:

- **a)** definir o estado inicial, as transições e os estados de erro por overflow;
- **b)** verificar o invariante `x*y + z = a*b` por k-indução;
- **c)** provar que não há erro quando `a,b < sqrt(2**n)`;
- **d)** expressar e provar a terminação.

### Decisões e resultados

Usamos entradas não negativas e interpretação unsigned no modelo principal. As ações são executadas à saída dos nodos e o erro tem prioridade quando há overflow.

O invariante modular é verificado com `k=2`. Para a segurança, reforçamos a propriedade com o controlo do CFA e a igualdade exata, alargando os valores a `2*n` bits apenas na prova. Em `stop`, temos `y=0` e, portanto, `z=a*b`.

Também comparamos a interpretação com sinal: com 8 bits, `15*15=225` cumpre o limite de entrada, mas ultrapassa 127. A prova de segurança sem sinal não se aplica a esse caso.

Para entradas livres, terminar significa chegar a `stop` ou erro. Sob a hipótese da alínea c), todas as execuções chegam a `stop`. A prova usa uma variante natural que diminui em cada transição não terminal.

Numa execução sem erro, para `b>0`, há `bit_length(b)-1 + popcount(b)` iterações, no máximo `2*n-1`. Cada uma ocupa duas transições; com a inicialização e a passagem a `stop`, obtemos o limite de `4*n`. Um erro só encurta o percurso. Para `b=0`, são duas transições. O algoritmo usa `O(n)` operações sobre palavras ou `O(n**2)` operações de bit.

Só consideramos uma propriedade provada pelo Z3 quando as consultas necessárias dão `unsat`. Um resultado `unknown` é inconclusivo. As demonstrações e a análise de complexidade estão no notebook.

### Uso de LLMs

Recorremos ao ChatGPT como apoio para:

- compreender Python e Z3: sintaxe, BitVecs, operações, comparações e overflow;
- discutir a tradução do CFA, os invariantes, a k-indução, a segurança e a terminação;
- preparar boilerplate e código auxiliar, sobretudo testes unitários com `unittest`, execução de consultas, experiências, JSON/CSV, tabelas e organização do Marimo.

O apoio incluiu discussão conceptual da lógica principal. Os pedidos de geração de código concentraram-se sobretudo nas partes auxiliares.

[Link da conversa](https://chatgpt.com/s/cx_6aeaa56b610481918b63e2c355bea06e).

### Abrir o notebook e testar

Usamos Python 3.12. Na pasta `Exercicio_3`:

```bash
python3.12 -m venv .venv
.venv/bin/python -m pip install marimo==0.25.2 z3-solver==4.16.0.0
.venv/bin/python -m marimo edit multiplicacao.py
```

Para correr os seis testes:

```bash
.venv/bin/python -B -m unittest -v testes
```

O notebook usa `modelo.py`, `verificacao.py` e `resultados/verificacao.json`. O ficheiro `experiencias.py` gera as medições JSON/CSV. Em `resultados/` estão também as versões HTML e PDF para leitura.
