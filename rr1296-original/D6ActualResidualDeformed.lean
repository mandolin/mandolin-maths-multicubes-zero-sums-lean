import D6ActualResidualMap
import D6ActualExtraV3
set_option linter.all false
namespace D6ActualJbase
open Polynomial GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
variable {K : Type*} [Field K]
def combineFact (R : K) (f : Fact K) : Fact K := ⟨f.c,R*f.B,R*f.a,f.d⟩
theorem actual_combined_moment (R : K) (f : Fact K) (n : Nat) :
    momentState R f n=momentState 1 (combineFact R f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [momentState,combineFact,ih]
theorem actual_combined_momAt (R : K) (f : Fact K) (n : Nat) :
    momAt R f n=momAt 1 (combineFact R f) n := by
  unfold momAt
  split_ifs
  · rfl
  · rfl
  · rw [actual_combined_moment R f]
theorem actual_combined_scalar (R : K) (f : Fact K) (n : Nat) :
    scalarReg R f n=scalarReg 1 (combineFact R f) n := by
  induction n with
  | zero => simp [scalarReg,combineFact]; ring
  | succ n ih => simp [scalarReg,combineFact,ih]
theorem actual_combined_traceAt (R : K) (f : Fact K) (n : Nat) :
    tot R (traceAt R f n)=tot 1 (traceAt 1 (combineFact R f) n) := by
  unfold traceAt
  split_ifs
  · simp [tot]
  · simp [tot,combineFact]
  · exact congrArg (fun x : K×K×K=>x.2.2)
      ((actual_trace_register R f (n-2)).trans ((actual_combined_scalar R f (n-2)).trans (actual_trace_register 1 (combineFact R f) (n-2)).symm))
theorem actual_combined_trace4 (R : K) (fs : Fin 4→Fact K) (n : Nat) :
    tot R (trace4 R fs n)=tot 1 (trace4 1 (fun j=>combineFact R (fs j)) n) := by
  rw [actual_trace4,actual_trace4]
  rw [actual_combined_traceAt R (fs 0),actual_combined_traceAt R (fs 1),actual_combined_traceAt R (fs 2),actual_combined_traceAt R (fs 3)]
noncomputable def deformedFact (R : K) (f : Fact K) : Fact K[X] :=
  ⟨C f.c,C (R*f.B),C (R*f.a)-X,C f.d⟩
theorem deformedFact_at_zero (R : K) (f : Fact K) :
    mapFact (evalRingHom (0:K)) (deformedFact R f)=combineFact R f := by
  simp [mapFact,deformedFact,combineFact]
noncomputable def actualResidualT (R : K) (fs : Fin 4→Fact K) (j : Fin 4) (m n o p i : Nat) : K[X] :=
  let polys := fun j=>deformedFact R (fs j)
  let invN := fun n : Nat=>C ((n:K)⁻¹)
  let h := fun k=>plainW invN 1 polys (shAt j k)
  prodResidual (h m) (h n) (h o) (h p) (plainE invN 1 polys) i
theorem actualResidualT_eval_zero (R : K) (fs : Fin 4→Fact K) (j : Fin 4) (m n o p i : Nat) :
    (actualResidualT R fs j m n o p i).eval 0 =
      prodResidual (physicalExtraShift R fs (shAt j m)) (physicalExtraShift R fs (shAt j n))
        (physicalExtraShift R fs (shAt j o)) (physicalExtraShift R fs (shAt j p))
        (fun i=>tot R (newtonReg R (trace4 R fs) i)) i := by
  let l := evalRingHom (0:K)
  let invN := fun n : Nat=>C ((n:K)⁻¹)
  let polys := fun j=>deformedFact R (fs j)
  have hMap (k : Fin 4) : mapFact l (polys k) = combineFact R (fs k) := deformedFact_at_zero R (fs k)
  have hE : l ∘ plainE invN 1 polys = fun i=>tot R (newtonReg R (trace4 R fs) i) := by
    funext i
    change l (plainE invN 1 polys i) = _
    rw [plainE_map]
    simp only [map_one,hMap]
    have hl : l ∘ invN = fun n:Nat=>(n:K)⁻¹ := by funext n; simp [l,invN]
    rw [hl]
    unfold plainE
    rw [←ringNewton_matches]
    congr 1
    funext n
    exact (actual_combined_trace4 R fs n).symm
  have hW (q : Nat) : l ∘ plainW invN 1 polys (shAt j q)=physicalExtraShift R fs (shAt j q) := by
    funext n
    change l (plainW invN 1 polys (shAt j q) n) = _
    simp only [plainW,physicalExtraShift,map_sum,map_mul,map_pow,map_neg,map_one,map_prod,actual_momAt_map,deformedFact_at_zero]
    apply Finset.sum_congr rfl
    intro a _
    rw [←congrFun hE (n-a.val)]
    simp only [map_one,hMap,Function.comp_apply,←actual_combined_momAt]
  change l (prodResidual _ _ _ _ _ _) = _
  rw [prodResidual_map,hW,hW,hW,hW,hE]
#print axioms actualResidualT_eval_zero
end D6ActualJbase


