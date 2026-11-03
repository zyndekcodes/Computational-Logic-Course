# Multiplicação de inteiros no TP2

Lógica Computacional 2026/2027. Grupo 8: Gonçalo Faria e Ângelo Fernandes.
Exercício 3.

## Objetivo e âmbito

Neste exercício modelo o autómato fornecido como um SFOTS e verifico
`x*y + z = a*b` por k-indução. Depois analiso a segurança com operandos
limitados e a terminação. Sigo o algoritmo do professor, sem o substituir
por outro. Em `multiplicacao.py` junto a explicação, o código e os resultados.

O enunciado não apresenta alíneas de bónus para este exercício. Como extensões,
incluo a comparação de duas interpretações de overflow, a correspondência
com um simulador independente, a análise de escala e uma nota bibliográfica.

## Modelo do programa

Represento um estado por `s = (pc,a,b,x,y,z)`. Os dados têm `n` bits e `pc`
tem 3 bits, para distinguir `init`, `skip`, `left`, `right`, `stop` e os dois
nodos de erro. O predicado de domínio exclui o código de controlo 7.
Os operandos `a,b` não mudam durante uma execução.

Guardo no estado os valores à entrada do nodo. Em cada transição executo
a ação do nodo de origem e escolho o ramo de saída. Por isso, em
`skip -> left` ainda não dobro `x`; só o faço ao sair de `left`.
Com esta escolha mantenho a correspondência com o CFA, não apenas com
o resultado final da multiplicação.

Em `init`, fixo `x=a,y=b,z=0`; a ação do nodo volta a fazer essa atribuição.
Assim, não altero o comportamento a partir de `skip` e consigo enunciar o
invariante da alínea b) desde o primeiro estado. Se deixasse esses valores
arbitrários, teria de verificar a propriedade só depois da inicialização.

As transições mantêm todos os campos que não são escritos. Em particular,
`a,b` mantêm-se mesmo nos erros. Há um único sucessor para cada estado no
domínio: em `skip`, os casos zero, positivo par e positivo ímpar são disjuntos
e exaustivos na interpretação unsigned. Nos nodos de ação, o teste de overflow
escolhe um único destino. Nos terminais, acrescento uma transição que mantém
o estado. Com isto apenas prolongo a observação de um programa que já
terminou; não acrescento novas execuções não terminantes do programa.

## Significado de overflow

No modelo principal interpreto os dados como naturais entre `0` e `2**n-1`.
Uso `ULT/ULE` nas comparações e `LShR` na divisão por dois. Faço as ações
módulo `2**n`, mas envio a execução para erro quando o resultado matemático
ultrapassa a capacidade. Em `left`, testo `x > (2**n-1)//2`; em `right`,
deteto o carry quando a soma modular fica menor que `z`.

Não trato este carry como overflow de sinal de uma ALU. Como o texto de
apoio também descreve esse caso, incluo a opção `com_sinal`.
Nessa interpretação, a capacidade positiva é `2**(n-1)-1` e as funções
`BVAddNoOverflow` e `BVAddNoUnderflow` verificam os dois extremos do intervalo
com sinal. As entradas são inicialmente não negativas, como no programa.

Encontro uma diferença importante entre as duas leituras: com `n=8` e
`a=b=15`, os operandos cumprem `a,b < 2**(n/2)`, mas o produto 225 não cabe
no intervalo com sinal, cujo máximo é 127. O modelo com sinal encontra erro
em `right`. Portanto, a segurança pedida na alínea c) não é verdadeira nessa
interpretação. Uso a interpretação sem sinal como modelo principal,
pois torna compatíveis o limite da alínea c) e a capacidade disponível.
Analiso a versão com sinal à parte, sem alterar a hipótese original.

Dou prioridade ao erro: escolho o destino com uma expressão condicional,
em vez de deixar o ramo normal disponível ao mesmo tempo. Os dados de
saída já contêm o resultado modular, pois a ação é executada antes do ramo.

## Invariante modular e k indução

Uso `P(s)` para a igualdade `x*y+z = a*b` módulo `2**n`.
Na inicialização, `x=a,y=b,z=0`, logo P é verdadeira. No ramo par, com `y`
par, `(2*x)*(y/2)+z = x*y+z`; no ramo ímpar,
`x*(y-1)+(z+x) = x*y+z`. As restantes transições mantêm os dados ou
inicializam-nos corretamente. Estas identidades também valem no anel modular.
O passo que chega ao erro não destrói esta igualdade modular.

Para `k>=1`, na base procuro um modelo de

```
I(s0) and T(s0,s1) and ... and T(s[k-1],s[k])
      and (not P(s0) or ... or not P(s[k]))
```

No passo indutivo procuro um modelo de

```
T(s0,s1) and ... and T(s[k-1],s[k])
and P(s0) and ... and P(s[k-1]) and not P(s[k])
```

Só considero a propriedade provada para a largura usada quando obtenho
`unsat` nas duas consultas. Não conto `unknown`, incluindo timeout, como
sucesso. Também não volto a assumir `I(s0)` no passo indutivo.

P isolada não é 1-indutiva. Por exemplo, um estado artificial `left` com
`a=b=x=y=1,z=0` satisfaz P, mas executa a divisão de um `y` ímpar e destrói
a igualdade. Tal estado não é alcançável no CFA. Com `k=2`, o estado anterior
obriga a que a entrada em `left` tenha `y` positivo par; em `right`, positivo
ímpar. Assim, consigo fechar a indução. Em alternativa, posso juntar o
controlo a P e obter um invariante reforçado que é 1-indutivo.

O argumento vale para qualquer `n`, mas não uso uma consulta concreta do Z3
como prova para todas as larguras. Guardo as larguras ensaiadas e os resultados
em `resultados/verificacao.json`.

## Segurança e resultado inteiro

Escrevo `M=2**n`. A hipótese do enunciado é `a,b < sqrt(M)`. Para dados
inteiros é exatamente `a,b <= isqrt(M-1)`, incluindo `n` ímpar. Logo,
`a*b < M`. Não uso a aproximação `a,b < 2**(n//2)`, que seria mais forte
quando `n` é ímpar.

A igualdade modular, por si só, não impede overflow. Por isso reforço a
propriedade de segurança com `E: x*y+z=a*b` como igualdade inteira, a hipótese
de entrada, o controlo do CFA e os limites não negativos das variáveis.
Codifico E com extensões unsigned a `2*n` bits. Não perco informação, pois

```
0 <= x*y+z <= (2**n-1)**2 + (2**n-1) < 2**(2*n).
```

Mantenho os dados do modelo com `n` bits e uso as extensões apenas na prova.
No invariante reforçado Q incluo `not erro`. Não assumo E sem a verificar:
na base verifico Q no inicial e, no passo, verifico
`Q(s) and T(s,t) => Q(t)`, isto é, k-indução com `k=1`.

Na base, E decorre da inicialização e a hipótese garante os limites. No passo:

- `init` e `skip` preservam a igualdade e o controlo.
- Em `left`, o controlo garante `y>=2`. Como os valores são naturais,
  `2*x <= x*y <= a*b < M`. Não há overflow e a identidade do ramo par
  preserva E.
- Em `right`, `y>=1`, logo `z+x <= z+x*y = a*b < M`. Também não há overflow
  e a identidade do ramo ímpar preserva E.
- `stop` mantém o estado. Os erros estão excluídos pela própria propriedade.

Com este argumento justifico o reforço do invariante, em vez de me apoiar
apenas em alguns produtos de exemplo. Em `stop`, o controlo garante `y=0`;
E implica então `z=a*b` como igualdade inteira.

Para a interpretação com sinal, uma condição suficiente diferente é
`a*b < 2**(n-1)`, com operandos inicialmente não negativos. O mesmo raciocínio
aplica-se usando a capacidade positiva com sinal. Essa condição está
implementada como `produto_cabe`, que analiso sem a confundir com a hipótese original.

## Animação e terminação

Sem restrições adicionais aos operandos, verifico a propriedade
`AF(stop or erro)`: todas as execuções acabam num dos terminais. Não é
`AF(stop)`, que seria falsa para entradas que causam overflow. Por exemplo,
`a=200,b=2,n=8` termina no erro de `left`. Nos estados absorventes, atingir
um terminal equivale a permanecer nele.

Uso a seguinte variante natural, onde `u(y)` é o valor unsigned:

```
R(s) = 0                            se s e terminal
R(s) = 2*u(y) + 3                   em init
R(s) = 2*u(y) + 2                   em skip
R(s) = 2*u(y) + 1                   em left ou right
```

Codifico R com `n+2` bits. O máximo é `2**(n+1)+1`, que cabe nessa largura,
pelo que não há wraparound na variante. Primeiro verifico o invariante de
controlo por indução. Depois analiso cada transição não terminal:

- `init -> skip` e `skip -> left/right`: R diminui 1.
- `skip` com `y=0` vai para `stop`, com R de 2 para 0.
- `left` com `y>=2` par: R passa de `2*y+1` para `y+2`, estritamente menor.
- `right` com `y>=1` ímpar: R passa de `2*y+1` para `2*y`.
- Um ramo de erro vai diretamente para R igual a 0.

Com o Z3 verifico a positividade fora dos terminais e a descida estrita.
Ao separar os casos do CFA, também confirmo que não há bloqueios.
Uma execução infinita fora dos terminais exigiria uma cadeia
infinita estritamente decrescente de naturais, o que é impossível. Não é
necessária uma hipótese de fairness, porque o modelo é determinista.

Em `eventualmente_terminal`, junto as posições terminais de um prefixo.
Como verificação adicional, nego essa fórmula e desenrolo `4*n` passos;
o limite resulta da contagem abaixo, não de uma escolha arbitrária. Sob a
hipótese da alínea c), também verifico o alvo mais forte `stop`.

## Testes e medições

Nos seis testes incluo produtos de 8 a 32 bits, zero permitido pelo programa,
os dois tipos de overflow, indução, terminação até 64 bits e determinismo.
No teste exaustivo percorro as 256
entradas unsigned de 4 bits e as 64 entradas não negativas com sinal.
Comparo cada transição do simulador com a relação Z3 e confirmo que o
produto exato é devolvido quando cabe, ou que há erro quando não cabe.

No simulador uso inteiros Python e operações diretas, sem chamar as fórmulas
Z3 para decidir o sucessor. Assim consigo comparar as duas implementações.
Para testar a prioridade do erro, tento ainda selecionar outro destino
quando a duplicação excede a capacidade.

Nas experiências uso Python 3.12, Marimo 0.25.2 e Z3 4.16.0, com seed 0 e
timeouts explícitos. Meço os tempos no ambiente local, pelo que podem variar.
Em `escala.csv` separo base e passo; em `verificacao.json` guardo também os
contraexemplos e a razão dos resultados inconclusivos. Não uso os tempos
medidos como prova da complexidade assintótica do solver.

## Complexidade

Para `b>0`, há `bit_length(b)-1` divisões por dois e `popcount(b)` subtrações
de um. Logo há exatamente `bit_length(b)-1+popcount(b)` iterações, no máximo
`2*n-1`. Sem erro, cada iteração ocupa dois passos do CFA, mais dois para
inicialização e chegada a `stop`: no máximo `4*n` transições. Um erro só
encurta o percurso. Para `b=0`, são duas transições.

Se contar operações sobre palavras de tamanho fixo, obtenho `O(n)`.
Se contar o custo por bit das somas e deslocamentos, obtenho `O(n**2)`
operações de bit. Uso `O(n)` bits para o estado e até `O(n**2)` bits para
guardar o percurso. Distingo esta contagem da complexidade ótima de
multiplicar inteiros de tamanho arbitrário.

O SFOTS tem `5*n+3` bits de estado e no máximo `7*2**(5*n)` estados válidos
antes das restrições de alcançabilidade. Um desenrolamento de k passos usa
`O(k*n)` bits de estado. A codificação elementar das multiplicações pode
introduzir circuitos quadráticos em n. Isso não torna a procura do solver
polinomial: mantenho os resultados inconclusivos nas larguras maiores.

## Nota bibliográfica opcional

O manuscrito *Integer multiplication below n log n*, OpenAI, 23/09/2026,
anuncia um limite `O(n*(log n)**(1-kappa))`, com `kappa=2**(-182)`, no modelo
de Turing multifita. A introdução usa convoluções e procura reduzir o custo
de movimentos de dados e camadas de transformadas. As constantes e os
limiares são descritos como enormes. O repositório distingue resultados em
diferentes estados de verificação. Não certifico este manuscrito nem
reimplemento o seu algoritmo.

Incluo esta nota como contexto sobre um limite superior assintótico, não
como otimização do CFA, prova de otimalidade ou bónus pedido. Deixo o artigo
em `referencias/`, separado da solução, com a licença da coleção em
`referencias/licenca_artigo.txt`.

Para ilustrar só o primeiro passo, implemento em `bonus_convolucao.py` uma
convolução elementar de bits e a propagação de carries. A identidade resulta
da distributividade: se `a=sum(a_i*2**i)` e `b=sum(b_j*2**j)`, então o produto
é `sum_k(sum_{i+j=k}(a_i*b_j)*2**k)`. Os dois ciclos continuam quadráticos.
Nesta experiência não implemento as redes ou transformadas do artigo,
nem tento reproduzir a demonstração das suas 73 páginas.

## Utilização de IA

Usei IA como apoio neste trabalho, sobretudo para:

- **Entender Python e Z3:** esclarecer a sintaxe, os BitVecs, as operações,
  as comparações e a deteção de overflow.
- **Apoiar o raciocínio do projeto:** discutir a tradução do CFA, os invariantes,
  a k-indução, a segurança e a terminação.
- **Gerar código auxiliar:** execução de consultas, experiências, exportação
  de JSON/CSV, tabelas, testes e organização do notebook Marimo.

IA não foi usada apenas para esclarecer sintaxe: também recorri a esse apoio para
discutir conceitos da lógica principal, os pedidos de código "diretos" estiveram
sobretudo concentrados nas partes auxiliares.

**Link da conversa:** `https://chatgpt.com/share/6aea7442-698c-83eb-90b8-0f303d2101fd`

## Referências

1. *Lógica Computacional 2026–2027 - Trabalhos Práticos*, pp. 1–3 e 7.
2. *Lógica Computacional: Multiplicação de Inteiros*, pp. 1–6, sobretudo o
   diagrama na p. 2 e a semântica dos nodos na p. 3.
3. [Microsoft, Z3 Guide, Bitvectors](https://microsoft.github.io/z3guide/docs/theories/Bitvectors/).
4. [Marimo, exportação de notebooks](https://docs.marimo.io/guides/exporting/).
5. [OpenAI, manuscrito de multiplicação](https://github.com/openai/math/blob/main/preprints/Integer-multiplication-below-n-log-n-September-23-2026/paper.pdf)
   e [estado da coleção](https://github.com/openai/math), consultados em 26/10/2026.