import D6ActualRegularSpecialize
set_option linter.all false
namespace D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K L : Type*} [Field K] [Field L]
theorem plainE_real (R : K) (f : Fin 4→Fact K) (n : Nat) :
    plainE (fun n=>(n:K)⁻¹) R f n = tot R (newtonReg R (trace4 R f) n) :=
  ringNewton_matches R (trace4 R f) n
theorem plainW_real (R : K) (f : Fin 4→Fact K) (sh : Fin 4→Nat) (n : Nat) :
    plainW (fun n=>(n:K)⁻¹) R f sh n = physicalExtraShift R f sh n := by
  simp [plainW,physicalExtraShift,plainE_real]
theorem physical_E_map (φ : K→+*L) (R : K) (f : Fin 4→Fact K) :
    φ∘(fun n=>tot R (newtonReg R (trace4 R f) n)) =
      (fun n=>tot (φ R) (newtonReg (φ R) (trace4 (φ R) (fun j=>mapFact φ (f j))) n)) := by
  have hi : φ ∘ (fun n : Nat=>(n:K)⁻¹) = fun n : Nat=>(n:L)⁻¹ := by funext n; simp
  funext n
  change φ (tot R (newtonReg R (trace4 R f) n)) = _
  rw [←plainE_real,plainE_map,hi,plainE_real]
theorem physical_W_map (φ : K→+*L) (R : K) (f : Fin 4→Fact K) (sh : Fin 4→Nat) :
    φ∘physicalExtraShift R f sh=physicalExtraShift (φ R) (fun j=>mapFact φ (f j)) sh := by
  have hi : φ ∘ (fun n : Nat=>(n:K)⁻¹) = fun n : Nat=>(n:L)⁻¹ := by funext n; simp
  funext n
  change φ (physicalExtraShift R f sh n) = _
  rw [←plainW_real,plainW_map,hi,plainW_real]
theorem actualPhysicalResidual_map (φ : K→+*L) (R : K) (f : Fin 4→Fact K)
    (j : Fin 4) (a b c d i : Nat) :
    let E := fun n=>tot R (newtonReg R (trace4 R f) n)
    let W := fun m=>physicalExtraShift R f (shAt j m)
    let F := fun j=>mapFact φ (f j)
    let E' := fun n=>tot (φ R) (newtonReg (φ R) (trace4 (φ R) F) n)
    let W' := fun m=>physicalExtraShift (φ R) F (shAt j m)
    φ (prodResidual (W a) (W b) (W c) (W d) E i) = prodResidual (W' a) (W' b) (W' c) (W' d) E' i := by
  dsimp only
  rw [prodResidual_map,physical_W_map,physical_W_map,physical_W_map,physical_W_map,physical_E_map]
#print axioms actualPhysicalResidual_map
end D6ActualJbase


