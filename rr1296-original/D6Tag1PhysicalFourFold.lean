import D6Tag1PhysicalFoldOne
set_option linter.all false

namespace D6Tag1PhysicalOrchestration
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6PhysicalQuotient
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
structure Stage (A : Type*) (h l m : Nat) where
  H : Fin h→Port (Fin 364) A
  G : Fin l→Port (Fin 364) A
  err : Fin m→Port (Fin 364) A
def stageStep (d : Fin 364→A) {n h l m : Nat} (st : Stage A h l m) (D : Fin (n+1)→PT)
    (target inv : Fin n→PT) (e : PT) : Stage A (h+(n+1)-1) (l-n) (max m (h+n-1)) :=
  let dT:=padded (List.ofFn D)
  let E:=removeE d dT st.G st.err target inv e
  ⟨removeH d st.H D,quotTape d (n:=n) dT st.G,removeErr d st.H st.err E⟩
def residual (φ : A→+*K) (d : Fin 364→A) (q : A) (N : K[X]) {h l m : Nat}
    (st : Stage A h l m) : Prop :=
  N=pol φ d st.H*pol φ d st.G+C (φ q)*pol φ d st.err
structure Fibre (A : Type*) (n : Nat) where
  D : Fin (n+1)→Port (Fin 364) A
  target : Fin n→Port (Fin 364) A
  inv : Fin n→Port (Fin 364) A
  e : Port (Fin 364) A
def useFibre (d : Fin 364→A) {n h l m : Nat} (st : Stage A h l m) (f : Fibre A n) :=
  stageStep d st f.D f.target f.inv f.e
def legalStep (φ : A→+*K) (d : Fin 364→A) (q : A) (N : K[X])
    {n h l m : Nat} (st : Stage A h l m) (f : Fibre A n) : Prop :=
  (pol φ d f.D).Monic ∧ (pol φ d f.D).natDegree=n ∧
  N%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.target ∧
  (pol φ d f.inv*pol φ d st.H)%ₘ(pol φ d f.D)=
      (1+C (φ q)*C (value φ d f.e))%ₘ(pol φ d f.D)
theorem useFibre_preserves (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (N : K[X]) {n h l m : Nat} (st : Stage A h l m) (f : Fibre A n)
    (hr : residual φ d q N st) (hl : legalStep φ d q N st f) :
    residual φ d q N (useFibre d st f) :=
  actual_fold_one_physical φ d hd q f.D hl.1 hl.2.1 st.H st.G st.err f.target f.inv f.e N hr hl.2.2.1 hl.2.2.2
def foldTag1 (d : Fin 364→A) {m : Nat} (st : Stage A 7 28 m)
    (f0 f1 : Fibre A 3) (f2 f3 : Fibre A 6) :
    Stage A 25 10 (max (max (max (max m 9) 12) 18) 24) :=
  useFibre d (useFibre d (useFibre d (useFibre d st f0) f1) f2) f3
theorem foldTag1_physical_residual (φ : A→+*K) (d : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (N : K[X]) {m : Nat} (st : Stage A 7 28 m)
    (f0 f1 : Fibre A 3) (f2 f3 : Fibre A 6)
    (hr : residual φ d q N st)
    (h0 : legalStep φ d q N st f0)
    (h1 : legalStep φ d q N (useFibre d st f0) f1)
    (h2 : legalStep φ d q N (useFibre d (useFibre d st f0) f1) f2)
    (h3 : legalStep φ d q N (useFibre d (useFibre d (useFibre d st f0) f1) f2) f3) :
    residual φ d q N (foldTag1 d st f0 f1 f2 f3) :=
  useFibre_preserves φ d hd q N _ f3 (useFibre_preserves φ d hd q N _ f2
    (useFibre_preserves φ d hd q N _ f1 (useFibre_preserves φ d hd q N st f0 hr h0) h1) h2) h3
#print axioms foldTag1_physical_residual
end D6Tag1PhysicalOrchestration
