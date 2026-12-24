import D6Tag1UpperFromFold
import D6Tag1InputBridge
set_option linter.all false
namespace D6Tag1ActualCRT
open Polynomial AdjoinRoot
variable {A K : Type*} [CommRing A] [Field K]
def ctrEta (raw : Fin 364→A) : A := raw 274
def ctrXi (raw : Fin 364→A) : A := raw 275
theorem session274_identity (φ : A→+*K) (raw d : Fin 364→A) (q : A)
    (hd : φ (d 274)≠0) (he : d 274=ctrEta raw+ctrXi raw*q) :
    φ (ctrEta raw)/φ (d 274)=1+φ q*(-φ (ctrXi raw)/φ (d 274)) := by
  have h := congrArg φ he
  simp only [map_add,map_mul] at h
  field_simp
  linear_combination -h
theorem actualTag1_crt_hG (φ : A→+*K) (raw d : Fin 364→A) (q : A)
    (hd : φ (d 274)≠0) (he : d 274=ctrEta raw+ctrXi raw*q) (D Y G0 T : K[X]) :
    let a := (Y-G0)%ₘ D
    let ρ := φ (ctrEta raw)/φ (d 274)
    let η := -φ (ctrXi raw)/φ (d 274)
    let g := G0+(C ρ*a+C (φ q)*T)
    let W := C η*a+T
    mk D g=mk D Y+of D (φ q)*mk D W := by
  have h := session274_identity φ raw d q hd he
  dsimp only
  rw [h]
  simp only [map_add,map_mul,AdjoinRoot.mk_C,map_one]
  have h₁ : mk D ((Y-G0)%ₘ D)=mk D Y-mk D G0 := by rw [GammaActualUpperRemainders.mk_rem_eq,map_sub]
  rw [h₁]
  ring
#print axioms session274_identity
#print axioms actualTag1_crt_hG
end D6Tag1ActualCRT


