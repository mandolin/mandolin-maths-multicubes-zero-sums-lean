import D5HasseSeedCoeffs
import D5SameTargetD2
namespace D5PhaseBeforeHasse
open QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5OuterLocalBridge
open D5ActualCommonScale D5LocalPhaseFamily D5PhaseReplay D5PhaseSyncNorms D5PhasePolynomial

variable {K:Type*}[Field K]
/-- A constructed local phase, independently of any rational Hasse seed,
    yields the beta norm witness by division by the actual unit lambda. -/
theorem phase_to_beta (d A C0 Z:K)(W:Six d A)(L:Q A)(hL:IsUnit L)
    (hW:W*star W=(scalar d A L*star (scalar d A L))*beta d A C0 Z):
    ∃ w:Six d A,w*star w=beta d A C0 Z:=by
  let u:Q A:=((hL.unit⁻¹: (Q A)ˣ):Q A)
  have hu:u*L=1:=by
    calc
      _=u*(hL.unit:Q A):=congrArg (fun z:Q A=>u*z) hL.unit_spec.symm
      _=1:=Units.inv_mul _
  let S:=scalar d A u
  let T:=scalar d A L
  have hST:S*T=1:=by
    change scalar d A u*scalar d A L=1
    rw [←map_mul,hu,map_one]
  refine ⟨S*W,?_⟩
  rw [star_mul]
  calc
    _=(S*star S)*(W*star W):=by ring
    _= ((S*T)*star (S*T))*beta d A C0 Z:=by rw [hW,star_mul];dsimp [T];ring
    _ = _:=by simp [hST]

theorem actual_PhaseAt_to_beta (p:PrimePlace)(d U V c Z X Y:ℚ)
    (x:Fin 8→ℤ_[p.val])(h:PhaseAt p d U V c Z X Y x):
    ∃ w:Six (d:LF p) ((U*V:ℚ):LF p),
      w*star w=beta (d:LF p) ((U*V:ℚ):LF p) ((c*V:ℚ):LF p) (Z:LF p):=
  phase_to_beta _ _ _ _ _ _ h.1 h.2.2.1

#print axioms phase_to_beta
#print axioms actual_PhaseAt_to_beta
end D5PhaseBeforeHasse

