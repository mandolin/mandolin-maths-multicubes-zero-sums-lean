import D5PhaseContinuous
import D5PhaseBaseChange
namespace D5PhaseVector
open QuadraticAlgebra D5SixNormBridge D5PhasePolynomial D5PhaseBaseChange D5PhaseContinuous
variable {K:Type*}[Field K]

def phaseVec (d A:K)(wstar:Tri A)(eta:Q A)(x:Fin 6→K):Fin 8→K:=
  let w:=wPoly d A wstar eta x
  let l:=lambdaPoly d A eta x
  ![(w 0).re,(w 1).re,(w 2).re,(w 0).im,(w 1).im,(w 2).im,l.re,l.im]

theorem phaseVec_base_change {L:Type*}[Field L](f:K→+*L)(d A:K)
    (wstar:Tri A)(eta:Q A)(x:Fin 6→K):
    (fun i=>f (phaseVec d A wstar eta x i))=
      phaseVec (f d) (f A) (Tmap f A wstar) (Qmap f A eta) (fun i=>f (x i)):=by
  have hw:=w_base_change f d A wstar eta x
  have hl:=lambda_base_change f d A eta x
  unfold phaseVec
  rw [←hw,←hl]
  funext i
  fin_cases i <;> rfl

variable {p:ℕ}[Fact p.Prime]
local notation "PK" => ℚ_[p]

theorem phaseVec_continuous (d A:PK)(wstar:Tri A)(eta:Q A):
    Continuous (fun x:Fin 6→ℤ_[p]=>phaseVec d A wstar eta (fun i=>(x i:PK))) :=by
  apply continuous_pi
  intro i
  obtain ⟨hw,hl⟩:=phase_continuous d A wstar eta
  fin_cases i
  · exact (hw 0).1
  · exact (hw 1).1
  · exact (hw 2).1
  · exact (hw 0).2
  · exact (hw 1).2
  · exact (hw 2).2
  · exact hl.1
  · exact hl.2

/-- Even after dividing by the one globally fixed, nonzero ordinary R,
    actual eight-coordinate output is continuous. -/
theorem phaseVec_scaled_continuous (d A R:PK)(wstar:Tri A)(eta:Q A):
    Continuous (fun x:Fin 6→ℤ_[p]=>fun i=>phaseVec d A wstar eta (fun i=>(x i:PK)) i / R) :=by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp (phaseVec_continuous d A wstar eta)).div_const R

#print axioms phaseVec_base_change
#print axioms phaseVec_scaled_continuous
end D5PhaseVector
