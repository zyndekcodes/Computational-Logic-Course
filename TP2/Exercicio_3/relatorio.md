# Multiplicação de inteiros no TP2

Lógica Computacional 2026/2027. Grupo: Gonçalo Faria e Ângelo Fernandes.
Exercício 3.

## Objetivo e âmbito

O exercício pede um SFOTS do autómato fornecido, a verificação do invariante
`x*y + z = a*b` por k-indução, a segurança com operandos limitados e a
terminação. Não pede desenvolver um novo algoritmo de multiplicação. O
notebook `multiplicacao.py` reúne a explicação, o código e os resultados.

O enunciado não apresenta alíneas de bónus para este exercício. Como extensões,
incluímos a comparação de duas interpretações de overflow, a correspondência
com um simulador independente, a análise de escala e uma nota bibliográfica.

## Modelo do programa

Representamos um estado por `s = (pc,a,b,x,y,z)`. Os dados têm `n` bits e `pc`
tem 3 bits, para distinguir `init`, `skip`, `left`, `right`, `stop` e os dois
nodos de erro. O predicado de domínio exclui o código de controlo 7.
Os operandos `a,b` não mudam durante uma execução.

O estado guarda os valores à entrada do nodo. Uma transição executa a ação
do nodo de origem e escolhe o ramo de saída. Assim, `skip -> left` não dobra
`x`; é a transição seguinte, saída de `left`, que o faz. Esta distinção evita
uma implementação que até produzisse o produto certo, mas não modelasse o CFA.

Em `init`, escolhemos `x=a,y=b,z=0`. A ação de `init` volta a fazer essa
atribuição. É uma normalização dos valores de entrada desse nodo, que não
altera o comportamento a partir de `skip`. Permite que o invariante da alínea
b) seja verdadeiro desde o primeiro estado. Se esses valores fossem deixados
arbitrários, seria necessário restringir a propriedade aos estados posteriores
à inicialização.

As transições mantêm todos os campos que não são escritos. Em particular,
`a,b` mantêm-se mesmo nos erros. Há um único sucessor para cada estado no
domínio: em `skip`, os casos zero, positivo par e positivo ímpar são disjuntos
e exaustivos na interpretação unsigned. Nos nodos de ação, o teste de overflow
escolhe um único destino. Nos terminais, acrescentámos uma transição que
mantém o estado. Esta totalização não acrescenta execuções não terminantes
do programa: apenas prolonga a observação dos estados em que já terminou.

## Significado de overflow

O modelo principal interpreta os dados como naturais entre `0` e `2**n-1`.
As comparações usam `ULT/ULE` e a divisão por dois usa `LShR`. As ações são
modulares, mas uma ação cujo resultado matemático ultrapasse a capacidade
vai obrigatoriamente para o erro respetivo. Para `left`, testa-se
`x > (2**n-1)//2`; para `right`, a soma modular menor que `z` deteta o carry.

Não identificamos este carry com o overflow de sinal de uma ALU. O texto de
apoio também descreve este último, pelo que disponibilizamos `com_sinal`.
Nessa interpretação, a capacidade positiva é `2**(n-1)-1` e as funções
`BVAddNoOverflow` e `BVAddNoUnderflow` verificam os dois extremos do intervalo
com sinal. As entradas são inicialmente não negativas, como no programa.

Existe uma diferença substantiva entre as duas leituras: com `n=8` e
`a=b=15`, os operandos cumprem `a,b < 2**(n/2)`, mas o produto 225 não cabe
no intervalo com sinal, cujo máximo é 127. O modelo com sinal encontra erro
em `right`. Portanto, a segurança pedida na alínea c) não é verdadeira nessa
interpretação. Adotamos a interpretação sem sinal como modelo principal,
pois torna compatíveis o limite da alínea c) e a capacidade disponível.
A versão com sinal é analisada separadamente, sem alterar a hipótese original.

O erro tem prioridade: o destino usa uma expressão condicional, em vez de
dois ramos concorrentes em que o normal continuasse permitido. Os dados de
saída já contêm o resultado modular, pois a ação é executada antes do ramo.

## Invariante modular e k indução

Seja `P(s)` a igualdade `x*y+z = a*b` no anel dos inteiros módulo `2**n`.
Na inicialização, `x=a,y=b,z=0`, logo P é verdadeira. No ramo par, com `y`
par, `(2*x)*(y/2)+z = x*y+z`; no ramo ímpar,
`x*(y-1)+(z+x) = x*y+z`. As restantes transições mantêm os dados ou
inicializam-nos corretamente. Estas identidades também valem no anel modular.
O passo que chega ao erro não destrói esta igualdade modular.

Para `k>=1`, a base procura um modelo de

```
I(s0) and T(s0,s1) and ... and T(s[k-1],s[k])
      and (not P(s0) or ... or not P(s[k]))
```

O passo indutivo procura um modelo de

```
T(s0,s1) and ... and T(s[k-1],s[k])
and P(s0) and ... and P(s[k-1]) and not P(s[k])
```

Só se ambas as consultas forem `unsat` se obtém uma prova para a largura
usada. `unknown`, incluindo timeout, não é tratado como sucesso. No passo
não se volta a assumir `I(s0)`.

P isolada não é 1-indutiva. Por exemplo, um estado artificial `left` com
`a=b=x=y=1,z=0` satisfaz P, mas executa a divisão de um `y` ímpar e destrói
a igualdade. Tal estado não é alcançável no CFA. Com `k=2`, o estado anterior
obriga a que a entrada em `left` tenha `y` positivo par; em `right`, positivo
ímpar. Assim, a indução é suficiente. O controlo também pode ser acrescentado
a P para obter um fortalecimento 1-indutivo.

O argumento é paramétrico em `n`; as consultas concretas do Z3 não quantificam
sobre todas as larguras. As larguras realmente ensaiadas e os resultados
estão em `resultados/verificacao.json`.

## Segurança e resultado inteiro

Escreva-se `M=2**n`. A hipótese do enunciado é `a,b < sqrt(M)`. Para dados
inteiros é exatamente `a,b <= isqrt(M-1)`, incluindo `n` ímpar. Logo,
`a*b < M`. Não se usa a aproximação `a,b < 2**(n//2)`, que seria mais forte
quando `n` é ímpar.

A igualdade modular, por si só, não impede overflow. Fortalecemos a propriedade
de segurança com a igualdade inteira `E: x*y+z=a*b`, a hipótese de entrada,
o controlo do CFA e os limites não negativos das variáveis. E é codificada
com extensões unsigned a `2*n` bits. Não perde informação, pois

```
0 <= x*y+z <= (2**n-1)**2 + (2**n-1) < 2**(2*n).
```

O modelo continua a usar dados de `n` bits. As extensões pertencem apenas à
propriedade de prova. O fortalecimento Q inclui explicitamente `not erro`.
Não se assume E sem a verificar: a base demonstra Q no inicial e o passo
comprova `Q(s) and T(s,t) => Q(t)`, isto é, k-indução com `k=1`.

Na base, E decorre da inicialização e a hipótese garante os limites. No passo:

- `init` e `skip` preservam a igualdade e o controlo.
- Em `left`, o controlo garante `y>=2`. Como os valores são naturais,
  `2*x <= x*y <= a*b < M`. Não há overflow e a identidade do ramo par
  preserva E.
- Em `right`, `y>=1`, logo `z+x <= z+x*y = a*b < M`. Também não há overflow
  e a identidade do ramo ímpar preserva E.
- `stop` mantém o estado. Os erros estão excluídos pela própria propriedade.

Esta prova mostra por que motivo se fortalece o invariante, em vez de testar
apenas execuções de alguns produtos. Em `stop`, o controlo garante `y=0`;
E implica então `z=a*b` como igualdade inteira.

Para a interpretação com sinal, uma condição suficiente diferente é
`a*b < 2**(n-1)`, com operandos inicialmente não negativos. O mesmo raciocínio
aplica-se usando a capacidade positiva com sinal. Essa condição está
implementada como `produto_cabe`, sem ser apresentada como a hipótese original.

## Animação e terminação

Sem restrições adicionais aos operandos, a propriedade correta é
`AF(stop or erro)`: todas as execuções acabam num dos terminais. Não é
`AF(stop)`, que seria falsa para entradas que causam overflow. Por exemplo,
`a=200,b=2,n=8` termina no erro de `left`. Nos estados absorventes, atingir
um terminal equivale a permanecer nele.

Usamos a variante natural seguinte, onde `u(y)` é o valor unsigned:

```
R(s) = 0                            se s e terminal
R(s) = 2*u(y) + 3                   em init
R(s) = 2*u(y) + 2                   em skip
R(s) = 2*u(y) + 1                   em left ou right
```

R é codificada com `n+2` bits. O máximo é `2**(n+1)+1`, que cabe nessa
largura, logo não há wraparound na variante. O invariante de controlo é
provado primeiro por indução. Para cada transição de um estado não terminal:

- `init -> skip` e `skip -> left/right`: R diminui 1.
- `skip` com `y=0` vai para `stop`, com R de 2 para 0.
- `left` com `y>=2` par: R passa de `2*y+1` para `y+2`, estritamente menor.
- `right` com `y>=1` ímpar: R passa de `2*y+1` para `2*y`.
- Um ramo de erro vai diretamente para R igual a 0.

O Z3 verifica a positividade fora dos terminais e a descida estrita. A prova
de totalidade da transição, feita pela partição dos casos do CFA, exclui
bloqueios. Uma execução infinita fora dos terminais exigiria uma cadeia
infinita estritamente decrescente de naturais, o que é impossível. Não é
necessária uma hipótese de fairness, porque o modelo é determinista.

`eventualmente_terminal` codifica a disjunção de estados terminais num prefixo.
Como verificação adicional, negamos essa fórmula e desenrolamos `4*n` passos;
o limite resulta da contagem abaixo, não de uma escolha arbitrária. Sob a
hipótese da alínea c), também se verifica o alvo mais forte `stop`.

## Testes e medições

Os seis testes de aceitação incluem produtos de 8 a 32 bits, zero permitido
pelo programa, os dois tipos de overflow, indução,
terminação até 64 bits e determinismo. O teste exaustivo percorre as 256
entradas unsigned de 4 bits e as 64 entradas não negativas com sinal.
Compara cada transição do simulador com a relação Z3 e confirma que o
produto exato é devolvido quando cabe, ou que há erro quando não cabe.

O simulador usa inteiros Python e operações diretas. Não chama as fórmulas
Z3 para decidir o sucessor, o que permite uma comparação independente. Para
obrigar a testar a prioridade do erro, há ainda uma consulta que tenta
selecionar outro destino quando a duplicação excede a capacidade.

As experiências usam Python 3.12, Marimo 0.25.2 e Z3 4.16.0, com seed 0 e
timeouts explícitos. Os tempos são medições do ambiente local e podem variar.
`escala.csv` separa base e passo; `verificacao.json` conserva também os
contraexemplos e a razão de resultados inconclusivos. Não se interpreta uma
medição de tempo como prova de complexidade assintótica do solver.

## Complexidade

Para `b>0`, há `bit_length(b)-1` divisões por dois e `popcount(b)` subtrações
de um. Logo há exatamente `bit_length(b)-1+popcount(b)` iterações, no máximo
`2*n-1`. Sem erro, cada iteração ocupa dois passos do CFA, mais dois para
inicialização e chegada a `stop`: no máximo `4*n` transições. Um erro só
encurta o percurso. Para `b=0`, são duas transições.

No modelo de palavras de tamanho fixo, há `O(n)` operações. Com custo por
bit e implementação elementar das somas e deslocamentos, são `O(n**2)`
operações de bit. O estado usa `O(n)` bits; guardar todo o percurso usa até
`O(n**2)` bits. Não confundimos esta contagem de iterações com a complexidade
ótima de multiplicar inteiros de tamanho arbitrário.

O SFOTS tem `5*n+3` bits de estado e no máximo `7*2**(5*n)` estados válidos
antes das restrições de alcançabilidade. Um desenrolamento de k passos usa
`O(k*n)` bits de estado. A codificação elementar das multiplicações pode
introduzir circuitos quadráticos em n. Isso não torna a procura do solver
polinomial: os resultados inconclusivos nas larguras maiores são conservados.

## Nota bibliográfica opcional

O manuscrito *Integer multiplication below n log n*, OpenAI, 23/09/2026,
anuncia um limite `O(n*(log n)**(1-kappa))`, com `kappa=2**(-182)`, no modelo
de Turing multifita. A introdução usa convoluções e procura reduzir o custo
de movimentos de dados e camadas de transformadas. As constantes e os
limiares são descritos como enormes. O repositório distingue resultados em
diferentes estados de verificação. Não certificamos este manuscrito nem
reimplementamos o seu algoritmo.

É uma nota sobre um limite superior assintótico, não uma otimização do CFA,
uma prova de complexidade ótima ou um bónus pedido no enunciado. O artigo
original fica em `referencias/`, separado da solução, com a licença da coleção
em `referencias/licenca_artigo.txt`.

Para ilustrar apenas o primeiro passo, `bonus_convolucao.py` implementa uma
convolução elementar de bits e a propagação de carries. A identidade resulta
da distributividade: se `a=sum(a_i*2**i)` e `b=sum(b_j*2**j)`, então o produto
é `sum_k(sum_{i+j=k}(a_i*b_j)*2**k)`. Os dois ciclos continuam quadráticos.
Esta pequena experiência não implementa as redes ou transformadas do artigo,
nem pretende inferir ou reproduzir a demonstração das suas 73 páginas.

## Referências

1. *Lógica Computacional 2026–2027 - Trabalhos Práticos*, pp. 1–3 e 7.
2. *Lógica Computacional: Multiplicação de Inteiros*, pp. 1–6, sobretudo o
   diagrama na p. 2 e a semântica dos nodos na p. 3.
3. [Microsoft, Z3 Guide, Bitvectors](https://microsoft.github.io/z3guide/docs/theories/Bitvectors/).
4. [Marimo, exportação de notebooks](https://docs.marimo.io/guides/exporting/).
5. [OpenAI, manuscrito de multiplicação](https://github.com/openai/math/blob/main/preprints/Integer-multiplication-below-n-log-n-September-23-2026/paper.pdf)
   e [estado da coleção](https://github.com/openai/math), consultados em 26/10/2026.
