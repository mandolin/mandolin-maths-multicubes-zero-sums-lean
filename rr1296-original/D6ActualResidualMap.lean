import D6ActualSremTape
import D6ActualRingNewton
import D6ActualStageNaturality
set_option linter.all false
namespace D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {A B : Type*} [CommRing A] [CommRing B]
def plainE (invN : Nat→A) (R : A) (fs : Fin 4→Fact A) (i : Nat) : A :=
  ringNewton invN (fun n=>tot R (trace4 R fs n)) i
def plainW (invN : Nat→A) (R : A) (fs : Fin 4→Fact A) (sh : Fin 4→Nat) (n : Nat) : A :=
  ∑ i : Fin (n+1), ((-1:A)^i.val * ∏ j : Fin 4,momAt R (fs j) (i.val+sh j))*plainE invN R fs (n-i.val)
theorem plainE_map (φ : A→+*B) (invN : Nat→A) (R : A) (fs : Fin 4→Fact A) (i : Nat) :
    φ (plainE invN R fs i)=plainE (φ∘invN) (φ R) (fun j=>mapFact φ (fs j)) i := by
  simp only [plainE,ringNewton_map]
  congr 1
  funext n
  exact actual_trace4_map φ R fs n
theorem plainW_map (φ : A→+*B) (invN : Nat→A) (R : A) (fs : Fin 4→Fact A) (sh : Fin 4→Nat) (n : Nat) :
    φ (plainW invN R fs sh n)=plainW (φ∘invN) (φ R) (fun j=>mapFact φ (fs j)) sh n := by
  simp [plainW,map_sum,map_prod,actual_momAt_map,plainE_map]
theorem sremTape_map (φ : A→+*B) (p e : Nat→A) (i : Nat) :
    φ (sremTape p e i)=sremTape (φ∘p) (φ∘e) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [sremTape,sremTape]
    simp only [map_sub,map_sum,map_mul,Function.comp_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [ih _ j.isLt]
def truncated (d : Nat) (a : Nat→A) (n : Nat) : A := if n≤d then a n else 0
def conv (a b : Nat→A) (n : Nat) : A := ∑ i : Fin (n+1),a i.val*b (n-i.val)
def prodResidual (a b c d e : Nat→A) (i : Nat) : A :=
  let p := fun n=>conv (truncated 80 a) (truncated 80 b) n-conv (truncated 80 c) (truncated 80 d) n
  p i - conv (truncated 79 (sremTape p e)) (truncated 81 e) i
theorem prodResidual_map (φ : A→+*B) (a b c d e : Nat→A) (i : Nat) :
    φ (prodResidual a b c d e i)=prodResidual (φ∘a) (φ∘b) (φ∘c) (φ∘d) (φ∘e) i := by
  have ht (n : Nat) (f : Nat→A) : φ∘truncated n f=truncated n (φ∘f) := by
    funext k
    by_cases hk : k≤n <;> simp [truncated,hk]
  have hc (f g : Nat→A) : φ∘conv f g=conv (φ∘f) (φ∘g) := by
    funext k
    simp [conv,map_sum]
  have hs (f g : Nat→A) : φ∘sremTape f g=sremTape (φ∘f) (φ∘g) := by
    funext k
    exact sremTape_map φ f g k
  let p := fun n=>conv (truncated 80 a) (truncated 80 b) n-conv (truncated 80 c) (truncated 80 d) n
  let p' := fun n=>conv (truncated 80 (φ∘a)) (truncated 80 (φ∘b)) n-conv (truncated 80 (φ∘c)) (truncated 80 (φ∘d)) n
  have hp : φ∘p=p' := by
    funext k
    change φ (conv (truncated 80 a) (truncated 80 b) k - conv (truncated 80 c) (truncated 80 d) k) = p' k
    rw [map_sub]
    change (φ∘conv (truncated 80 a) (truncated 80 b)) k - (φ∘conv (truncated 80 c) (truncated 80 d)) k = p' k
    rw [hc,hc,ht,ht,ht,ht]
  change φ (p i-conv (truncated 79 (sremTape p e)) (truncated 81 e) i) = p' i - conv (truncated 79 (sremTape p' (φ∘e))) (truncated 81 (φ∘e)) i
  rw [map_sub]
  change (φ∘p) i-(φ∘conv (truncated 79 (sremTape p e)) (truncated 81 e)) i = _
  rw [hp,hc,ht,ht,hs,hp]
#print axioms plainW_map
#print axioms prodResidual_map
end D6ActualJbase


