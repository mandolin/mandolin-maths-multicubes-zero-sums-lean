import D5AtlasInitialBadShape
namespace D5AtlasInitialBoundary
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawSeedGuardComplete D5AtlasInitialBadShape
variable {K:Type*}[Field K][CharZero K]
def row (c:K):Fin 5→K:=![c,1,-1,-c,0]
def K0 (c w:K):K:=c^6-1-4*w^3
def D0 (r w:K):K:=3*r^2+1+4*w^3
def swap23 (P:Fin 5→K):Fin 5→K:=![P 0,P 2,P 1,P 3,P 4]
theorem rzero (c w:K):Araw c 0 w=fun i=>K0 c w*row c i:=by
  funext i
  fin_cases i <;> simp [Araw,Sraw,K0,row] <;> ring
theorem czero (r w:K):Araw 0 r w=fun i=> -(D0 r w)*row 0 i:=by
  funext i
  fin_cases i <;> simp [Araw,Sraw,D0,row] <;> ring
theorem row_polar (c:K)(P:Fin 5→K):polar (row c) P=c^2*(P 0+P 3)+(P 1+P 2):=by
  simp [row,polar];ring
theorem rowzero_secant (P:Fin 5→K):secant (row 0) P=fun i=>(P 1+P 2)*swap23 P i:=by
  funext i
  fin_cases i <;> simp [row,secant,polar,swap23] <;> ring
theorem swap23_not_bad (P:Fin 5→K)(h01:P 0≠P 1)(h02:P 0≠P 2)
    (hOpp:∀ i j:Fin 5,i≠j→P i+P j≠0):
    ¬(E1 (swap23 P)∨E2 (swap23 P)∨E3 (swap23 P)):=by
  apply target_not_bad
  · exact h02
  · exact h01
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | apply hOpp <;> decide
theorem rowzero_not_bad (P:Fin 5→K)(h01:P 0≠P 1)(h02:P 0≠P 2)
    (hOpp:∀ i j:Fin 5,i≠j→P i+P j≠0):
    ¬(E1 (secant (row 0) P)∨E2 (secant (row 0) P)∨E3 (secant (row 0) P)):=by
  rw [rowzero_secant,bad_scale _ _ (hOpp 1 2 (by decide))]
  exact swap23_not_bad P h01 h02 hOpp
/-- Actual c=0 boundary: the only possibility of a forbidden outside
condition is the explicit single scalar equation D0=0. -/
theorem czero_bad (P:Fin 5→K)(r w:K)(h01:P 0≠P 1)(h02:P 0≠P 2)
    (hOpp:∀ i j:Fin 5,i≠j→P i+P j≠0)
    (h:polar (Araw 0 r w) P=0∨E1 (secant (Araw 0 r w) P)∨E2 (secant (Araw 0 r w) P)∨E3 (secant (Araw 0 r w) P)):
    D0 r w=0:=by
  by_contra hD
  have hs: -(D0 r w)≠0:=neg_ne_zero.mpr hD
  rw [czero] at h
  rcases h with hd|hb
  · rw [(polar_scale (row 0) P _).1,row_polar,zero_pow (by decide:2≠0),zero_mul,zero_add] at hd
    exact mul_ne_zero (pow_ne_zero _ hs) (hOpp 1 2 (by decide)) hd
  · rw [show secant (fun i=> -(D0 r w)*row 0 i) P=fun i=> (-(D0 r w))^2*secant (row 0) P i from secant_scale _ P _,bad_scale _ _ (pow_ne_zero _ hs)] at hb
    exact rowzero_not_bad P h01 h02 hOpp hb
#print axioms rzero
#print axioms czero
#print axioms row_polar
#print axioms rowzero_secant
#print axioms swap23_not_bad
#print axioms rowzero_not_bad
#print axioms czero_bad
end D5AtlasInitialBoundary
