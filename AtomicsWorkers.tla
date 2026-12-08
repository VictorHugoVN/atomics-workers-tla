---------------------------- MODULE AtomicsWorkers ----------------------------
(***************************************************************************)
(* Modelo de main14.2.js + worker14.2.js (SharedArrayBuffer + Atomics).     *)
(*                                                                         *)
(*   view[0] -> flag     (usada em Atomics.wait / store / notify)           *)
(*   view[1] -> counter  (contador compartilhado)                           *)
(*                                                                         *)
(* IMPORTANTE: Atomics.wait/notify NÃO é mutex. wait vira uma GUARDA sobre  *)
(* flag; notify só muda quem pode progredir. Não existe estado de "posse". *)
(* O laço view[1]=view[1]-1 é modelado em DOIS passos (read e write), pois  *)
(* em JS não é atômico.                                                     *)
(***************************************************************************)
EXTENDS Integers, FiniteSets

CONSTANTS Workers,   \* conjunto de workers, ex.: {w1, w2, w3}
          Iter,      \* iterações do laço de cada worker (código real: 10000)
          MainWork   \* incrementos da main (código real: 90000)

VARIABLES flag,      \* view[0]
          counter,   \* view[1]
          pc,        \* estado lógico de cada worker
          waiters,   \* workers bloqueados em Atomics.wait(view,0,0)
          left,      \* iterações restantes de cada worker
          tmp,       \* valor lido de view[1] (parte local do read-modify-write)
          mpc        \* estado da thread principal

vars == <<flag, counter, pc, waiters, left, tmp, mpc>>

PCs == {"wait", "blocked", "store0", "read", "write", "store1", "notify", "end"}

TypeOK ==
    /\ flag \in {0, 1}
    /\ counter \in Int
    /\ pc \in [Workers -> PCs]
    /\ waiters \subseteq Workers
    /\ left \in [Workers -> 0..Iter]
    /\ tmp \in [Workers -> Int]
    /\ mpc \in {"work", "store", "notify", "done"}

Init ==
    /\ flag = 0
    /\ counter = 0
    /\ pc = [w \in Workers |-> "wait"]
    /\ waiters = {}
    /\ left = [w \in Workers |-> Iter]
    /\ tmp = [w \in Workers |-> 0]
    /\ mpc = "work"

(* ----------------------------- Thread principal ------------------------ *)

\* laço view[1]=view[1]+1 (só a main age; workers estão bloqueados ou ainda não chegaram)
MainTrabalha ==
    /\ mpc = "work"
    /\ counter' = counter + MainWork
    /\ mpc' = "store"
    /\ UNCHANGED <<flag, pc, waiters, left, tmp>>

\* Atomics.store(view,0,1)
MainSinaliza ==
    /\ mpc = "store"
    /\ flag' = 1
    /\ mpc' = "notify"
    /\ UNCHANGED <<counter, pc, waiters, left, tmp>>

\* Atomics.notify(view,0)  -- SEM contagem: acorda TODOS os bloqueados
MainNotifica ==
    /\ mpc = "notify"
    /\ pc' = [w \in Workers |-> IF w \in waiters THEN "store0" ELSE pc[w]]
    /\ waiters' = {}
    /\ mpc' = "done"
    /\ UNCHANGED <<flag, counter, left, tmp>>

(* --------------------------------- Workers ----------------------------- *)

\* Atomics.wait(view,0,0): bloqueia só se flag = 0; senão retorna imediatamente
Wait(w) ==
    /\ pc[w] = "wait"
    /\ IF flag = 0
         THEN /\ pc' = [pc EXCEPT ![w] = "blocked"]
              /\ waiters' = waiters \cup {w}
         ELSE /\ pc' = [pc EXCEPT ![w] = "store0"]
              /\ waiters' = waiters
    /\ UNCHANGED <<flag, counter, left, tmp, mpc>>

\* Atomics.store(view,0,0)
Store0(w) ==
    /\ pc[w] = "store0"
    /\ flag' = 0
    /\ pc' = [pc EXCEPT ![w] = "read"]
    /\ UNCHANGED <<counter, waiters, left, tmp, mpc>>

\* início de view[1] = view[1] - 1 : leitura de view[1]
Read(w) ==
    /\ pc[w] = "read"
    /\ IF left[w] > 0
         THEN /\ tmp' = [tmp EXCEPT ![w] = counter]
              /\ pc'  = [pc EXCEPT ![w] = "write"]
         ELSE /\ pc'  = [pc EXCEPT ![w] = "store1"]
              /\ tmp' = tmp
    /\ UNCHANGED <<flag, counter, waiters, left, mpc>>

\* fim de view[1] = view[1] - 1 : escrita em view[1] com valor possivelmente velho
Write(w) ==
    /\ pc[w] = "write"
    /\ counter' = tmp[w] - 1
    /\ left' = [left EXCEPT ![w] = @ - 1]
    /\ pc' = [pc EXCEPT ![w] = "read"]
    /\ UNCHANGED <<flag, waiters, tmp, mpc>>

\* Atomics.store(view,0,1)
Store1(w) ==
    /\ pc[w] = "store1"
    /\ flag' = 1
    /\ pc' = [pc EXCEPT ![w] = "notify"]
    /\ UNCHANGED <<counter, waiters, left, tmp, mpc>>

\* Atomics.notify(view,0,1): acorda no máximo 1 worker, escolha não determinística
Notify(w) ==
    /\ pc[w] = "notify"
    /\ \/ /\ waiters = {}
          /\ pc' = [pc EXCEPT ![w] = "end"]
          /\ waiters' = waiters
       \/ \E x \in waiters :
            /\ pc' = [pc EXCEPT ![w] = "end", ![x] = "store0"]
            /\ waiters' = waiters \ {x}
    /\ UNCHANGED <<flag, counter, left, tmp, mpc>>

AcaoWorker(w) ==
    \/ Wait(w) \/ Store0(w) \/ Read(w) \/ Write(w) \/ Store1(w) \/ Notify(w)

\* estado final (evita que o TLC reporte deadlock quando tudo terminou)
Terminou ==
    /\ mpc = "done"
    /\ \A w \in Workers : pc[w] \in {"end", "blocked"}
    /\ UNCHANGED vars

Next ==
    \/ MainTrabalha
    \/ MainSinaliza
    \/ MainNotifica
    \/ (\E w \in Workers : AcaoWorker(w))
    \/ Terminou

Spec == Init /\ [][Next]_vars

(***************************************************************************)
(* PROPRIEDADES                                                             *)
(***************************************************************************)

\* Workers que estão no laço que modifica view[1] (região que deveria ser exclusiva)
Escrevendo == {w \in Workers : pc[w] \in {"read", "write"}}

\* "Apenas um worker por vez deve acessar view[1] para escrita"
ApenasUmEscritor == Cardinality(Escrevendo) <= 1

\* Consequência: sem corrida, ao fim counter = MainWork - |Workers| * Iter
SemPerdaDeAtualizacao ==
    (\A w \in Workers : pc[w] = "end")
        => counter = MainWork - Cardinality(Workers) * Iter

=============================================================================
