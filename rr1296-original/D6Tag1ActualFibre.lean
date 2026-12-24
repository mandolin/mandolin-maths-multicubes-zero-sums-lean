
import D6Tag1OnFiber
set_option linter.all false
namespace D6Tag1PhysicalOrchestration
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral D6LiteralAdjMV GammaActualActiveFloor
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
local notation "PT" => Port (Fin 364) A
structure RawFibre (A : Type*) (n : Nat) where
  D : Fin (n+2)→Port (Fin 364) A
  u : Fin (n+1)→Port (Fin 364) A
  z : Fin (n+1)→Port (Fin 364) A
  v : Fin (n+1)→Port (Fin 364) A
noncomputable def materializeFibre (d raw : Fin 364→A) (j : Fin 4) {n l : Nat}
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT) (H : Fin l→PT)
    (f : RawFibre A n) : Fibre A (n+1) :=
  ⟨f.D,onFiberTape d a b c f.u f.z f.v f.D,supportInv d raw j f.D H,supportE d raw j f.D H⟩
theorem actual_fibre_legal (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (j : Fin 4) {n h l m : Nat} (st : Stage A h l m)
    (a : Fin 12→PT) (b : Fin 10→PT) (c : Fin 8→PT) (f : RawFibre A n)
    (hm : (pol φ d f.D).Monic) (hn : (pol φ d f.D).natDegree=n+1)
    (hz : ((pol φ d f.z)^3-GammaActualLowerTerminal.P)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.v)
    (hu : (pol φ d a+pol φ d b*pol φ d f.z+pol φ d c*(pol φ d f.z)^2)%ₘ(pol φ d f.D)=C (φ q)*pol φ d f.u)
    (hr : d (supportRead j)=raw (supportRead j)*
      (actualSupportD d n (padded (List.ofFn f.D)) (List.ofFn st.H)).1.num+raw (supportReadNext j)*q) :
    legalStep φ d q (norm3 GammaActualLowerTerminal.P (pol φ d a) (pol φ d b) (pol φ d c))
      st (materializeFibre d raw j a b c st.H f) :=
  ⟨hm,hn,onFiberTape_residual φ d hd q a b c f.u f.z f.v f.D hm hn hz hu,
    supportInv_rem φ d raw hd q j f.D st.H hm hn hr⟩
#print axioms actual_fibre_legal
end D6Tag1PhysicalOrchestration
