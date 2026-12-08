# Modelagem e verificação de acesso concorrente a `view[1]` (SharedArrayBuffer + Atomics)

## 1. Objetivo

Modelar formalmente o exemplo `ex14.2` (uma thread principal e nove Web Workers compartilhando um `SharedArrayBuffer`) e verificar, com model checking, a propriedade:

> **"Apenas um worker por vez deve acessar `view[1]` para escrita."**

O trabalho responde se o código **viola ou não** essa propriedade. A modelagem parte da semântica real de `Atomics.wait` e `Atomics.notify`: elas implementam bloqueio e despertar condicional sobre um valor da memória compartilhada, e **não** são exclusão mútua (não há lock, mutex nem posse de região crítica).

**Resposta obtida: a propriedade é violada.**


## 2. Modelagem do sistema

### Princípios

1. **`Atomics.wait(view,0,0)` é uma guarda lógica**, não uma aquisição de lock: se `flag = 0`, o worker bloqueia; se `flag ≠ 0`, retorna imediatamente.
2. **`Atomics.notify` só altera quem pode progredir.** O `notify(view,0)` da main não tem contagem e acorda **todos** os bloqueados; o `notify(view,0,1)` do worker acorda no máximo um, escolhido não deterministicamente.
3. **`view[1] = view[1] - 1` não é atômico.** É modelado em dois passos, `Read` e `Write`, com uma variável local `tmp`, de modo que outras ações possam intercalar entre eles.
4. **Não existe estado de "posse exclusiva".** Os estados dos workers são explícitos: `wait`, `blocked`, `store0`, `read`, `write`, `store1`, `notify`, `end`.

### Variáveis

| Variável | Corresponde a |
|---|---|
| `flag` | `view[0]` |
| `counter` | `view[1]` |
| `pc[w]` | ponto de execução de cada worker |
| `waiters` | workers suspensos em `Atomics.wait(view,0,0)` |
| `left[w]` | iterações restantes do laço |
| `tmp[w]` | valor lido de `view[1]` (meio do read-modify-write) |
| `mpc` | ponto de execução da thread principal |

### Ações

| Ação TLA+ | Código JavaScript | Efeito |
|---|---|---|
| `MainTrabalha` | laço `view[1]=view[1]+1` | `counter' = counter + MainWork` |
| `MainSinaliza` | `Atomics.store(view,0,1)` | `flag' = 1` |
| `MainNotifica` | `Atomics.notify(view,0)` | todos os `waiters` vão para `store0` |
| `Wait(w)` | `Atomics.wait(view,0,0)` | `flag = 0`: `blocked`; senão `store0` |
| `Store0(w)` | `Atomics.store(view,0,0)` | `flag' = 0` |
| `Read(w)` | leitura de `view[1]` | `tmp[w]' = counter` |
| `Write(w)` | escrita em `view[1]` | `counter' = tmp[w] - 1` |
| `Store1(w)` | `Atomics.store(view,0,1)` | `flag' = 1` |
| `Notify(w)` | `Atomics.notify(view,0,1)` | acorda no máximo um worker |

Trechos centrais do módulo:

```tla
\* wait é guarda: só bloqueia se flag = 0
Wait(w) ==
    /\ pc[w] = "wait"
    /\ IF flag = 0
         THEN /\ pc' = [pc EXCEPT ![w] = "blocked"]
              /\ waiters' = waiters \cup {w}
         ELSE /\ pc' = [pc EXCEPT ![w] = "store0"]
              /\ waiters' = waiters
    /\ UNCHANGED <<flag, counter, left, tmp, mpc>>

\* notify sem contagem: acorda TODOS os bloqueados
MainNotifica ==
    /\ mpc = "notify"
    /\ pc' = [w \in Workers |-> IF w \in waiters THEN "store0" ELSE pc[w]]
    /\ waiters' = {}
    /\ mpc' = "done"
    /\ UNCHANGED <<flag, counter, left, tmp>>
```

### Escala

Os valores reais (90000 e 10000 iterações, 9 workers) são substituídos por constantes pequenas (`MainWork`, `Iter`, `Workers`). O espaço de estados fica tratável e o comportamento relevante é mantido, pois a violação depende do intercalamento de poucas ações, e não da quantidade de iterações.

## 3. Propriedade de segurança

Enunciado: **"Apenas um worker por vez deve acessar `view[1]` para escrita."**

```tla
Escrevendo == {w \in Workers : pc[w] \in {"read", "write"}}
ApenasUmEscritor == Cardinality(Escrevendo) <= 1
```

Em lógica temporal, é o invariante `[](Cardinality(Escrevendo) <= 1)`, verificado como `INVARIANT ApenasUmEscritor`.

**Por que `Escrevendo` inclui `read` e `write`?** Em um modelo de intercalação, `Write` é uma única transição, então dois workers nunca estariam nele ao mesmo tempo, e a propriedade seria trivialmente verdadeira. A exclusão pretendida é sobre o trecho `view[1]=view[1]-1` inteiro, da leitura à gravação. Essa é a região que deveria ser crítica.

**Propriedade complementar.** Se houvesse exclusão, nenhuma atualização do contador se perderia:

```tla
SemPerdaDeAtualizacao ==
    (\A w \in Workers : pc[w] = "end")
        => counter = MainWork - Cardinality(Workers) * Iter
```

## 4. Verificação com TLC

### Como executar

```bash
# propriedade principal (3 workers, Iter=2, MainWork=6)
java -cp tla2tools.jar tlc2.TLC -config AtomicsWorkers.cfg AtomicsWorkers.tla

# perda de atualização (2 workers, Iter=1, MainWork=2)
java -cp tla2tools.jar tlc2.TLC -config AtomicsWorkers_perda.cfg AtomicsWorkers.tla
```

Rode cada configuração separadamente, porque o TLC para no primeiro invariante violado.

### Resultados

Os números abaixo foram obtidos por busca exaustiva em largura, com um verificador em Python que replica as transições do módulo. O TLC não foi executado na geração deste texto. Ao rodá-lo, o veredito deve coincidir, e os traces devem ser equivalentes (por ser busca em largura, ambos devolvem contraexemplos mínimos). **Cole aqui a saída real do TLC antes de entregar.**

| Configuração | Estados alcançáveis | Estados que violam `ApenasUmEscritor` | Estados finais que violam `SemPerdaDeAtualizacao` |
|---|---|---|---|
| 2 workers, Iter=1, MainWork=2 | 273 | 26 | 2 |
| 3 workers, Iter=2, MainWork=6 | 68949 | 28632 | 252 |

Resultado: **as duas propriedades são violadas** em ambas as configurações.

### Contraexemplo 1: workers que passam direto pelo `wait` (7 estados)

Depois que a main faz `flag = 1`, os workers que ainda não chegaram ao `wait` não bloqueiam. Dois deles passam pela guarda antes de qualquer `Store0`. Nenhum `notify` é necessário.

```
1. Init
2. MainTrabalha     counter=2
3. MainSinaliza     flag=1
4. Wait(w1) passa   pc[w1]=store0
5. Wait(w2) passa   pc[w2]=store0
6. Store0(w1)       flag=0, pc[w1]=read
7. Store0(w2)       flag=0, pc[w2]=read    <-- w1 e w2 em read/write: VIOLA
```

### Contraexemplo 2: `notify` acordando um worker enquanto outro escreve (8 estados)

```
1. Init
2. MainTrabalha
3. MainSinaliza
4. Wait(w1) passa
5. Store0(w1)               pc[w1]=read, flag=0
6. Wait(w2) bloqueia        flag=0, waiters={w2}
7. MainNotifica             acorda w2 -> store0
8. Store0(w2)               pc[w2]=read    <-- w1 e w2 em read/write: VIOLA
```

No código real, o `notify(view,0)` sem contagem acorda todos os nove workers de uma vez, o que torna o cenário ainda mais amplo.

### Contraexemplo 3: perda de atualização (2 workers, 17 estados)

Valor esperado: `2 - 2*1 = 0`; valor obtido: `counter = 1`. Os dois workers leem `counter = 2` e ambos gravam `1`:

```
Read(w1):  tmp[w1] = 2
Read(w2):  tmp[w2] = 2
Write(w1): counter = 1
Write(w2): counter = 1     <-- um decremento foi perdido
```

## 5. Conclusão

**A propriedade "apenas um worker por vez deve acessar `view[1]` para escrita" é violada.** O modelo mostra execuções válidas em que dois ou mais workers estão simultaneamente na região `read/write`, e execuções que terminam com o contador diferente do esperado.

Causas:

- `Atomics.wait/notify` não é exclusão mútua: `wait` é só uma guarda sobre `flag`, e `notify` não transfere posse.
- O `notify(view,0)` da main acorda todos os workers bloqueados, e workers que chegam depois do `store(view,0,1)` nem chegam a bloquear.
- O `store(view,0,0)` de um worker não impede que os demais, já liberados, avancem.
- `view[1]=view[1]-1` é leitura seguida de escrita, sem atomicidade, o que causa atualizações perdidas.

Correções possíveis (propostas, não verificadas neste trabalho):

1. Trocar o laço por `Atomics.sub(view, 1, 1)`, que torna cada decremento atômico e elimina a perda de atualização.
2. Se a exigência for exclusão mútua sobre a região, implementar um mutex em outra posição (por exemplo `view[2]`) com `Atomics.compareExchange` para adquirir (0 para 1), usando `wait(view,2,1)` e `notify(view,2,1)` apenas para dormir e acordar. A exclusão vem do `compareExchange`, e não do `wait/notify`.

**Lição de modelagem:** tratar `wait/notify` como mutex produziria um modelo em que a propriedade parece valer, uma falsa sensação de correção. Modelar estados explícitos e guardas sobre a memória compartilhada permite que o model checking revele os intercalamentos que o código real admite.
