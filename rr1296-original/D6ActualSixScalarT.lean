import D6ActualEVFinalMap
import D6ActualScalarTLanes
set_option linter.all false
namespace D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Tensor
variable {A B : Type*} [CommRing A] [CommRing B]
def actualSixScalarT (δ : Fin 4→A) (j : Fin 4) (U : Fin 16→Six A) (k : Fin 16) : Six A :=
  if k.val.testBit j.val then U (xorAt k (mark j)) else (U (xorAt k (mark j))).scale (δ j)
theorem actualSixScalarT_read (φ : A→+*B) (t : Fin 4→B) (δ : Fin 4→A) (u ii : B)
    (h : ∀ k,t k^2=φ (δ k)) (j : Fin 4) (U : Fin 16→Six A) :
    evalLanes φ t u ii (actualSixScalarT δ j U) = t j * evalLanes φ t u ii U := by
  have he k : eval6 u ii ((actualSixScalarT δ j U k).map φ) =
      scalarTLanes (φ∘δ) j (fun i=>eval6 u ii ((U i).map φ)) k := by
    unfold actualSixScalarT scalarTLanes
    split_ifs <;> simp [six_map_scale,eval6_scale]
  simp only [evalLanes,he]
  exact physical_scalar_t_eval (φ∘δ) t h j _
#print axioms actualSixScalarT_read
end D6ActualJbase

