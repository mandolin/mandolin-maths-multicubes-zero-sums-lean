import RR1296D3ActiveFormalOrder
namespace RR1296D3ActiveSupportConditions
open D3Isolated Polynomial RR1296D3ActiveCurvePoints RR1296D3ActiveSimpleRoots
open RR1296D3ActiveFormalOrder
variable {K : Type*} [Field K] [CharZero K]
def delta (y : Fin 4 → K) : K := (2-y 3)/(2+y 3)
def supportConditions (y : Fin 4 → K) : Prop :=
  y 0*y 1≠1 ∧ y 0^2-2*y 2*y 0+1≠0 ∧ y 0^2+delta y≠0 ∧
  1-2*y 2*y 1+y 1^2≠0 ∧ 1+delta y*y 1^2≠0 ∧
  (delta y-1)^2+4*delta y*y 2^2≠0
theorem actual_root_equations (y : Fin 4 → K) (g : Fin 4) (a : K) :
    (rrVariableDivisor y g).eval a =
    if g=0 then a^3+y 0 else if g=1 then a^3+(y 1)⁻¹
      else if g=2 then a^6+2*y 2*a^3+1 else a^6+delta y := by
  fin_cases g <;> simp [rrVariableDivisor,delta] <;> ring
theorem distinct_active_roots (x y : Fin 4 → K) (hg : goodParams x y)
    (hs : supportConditions y) (g k : Fin 4) (hneq : g≠k) (a : K)
    (ha : (rrVariableDivisor y g).eval a=0) :
    (rrVariableDivisor y k).eval a≠0 := by
  obtain ⟨_,_,_,hy1,_,_,_⟩ := hg
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := hs
  intro hb
  have E0 : a^3+y 0=0 → a^3= -y 0 := fun h => eq_neg_of_add_eq_zero_left h
  have E1 : a^3+(y 1)⁻¹=0 → a^3= -(y 1)⁻¹ := fun h => eq_neg_of_add_eq_zero_left h
  have p01 (a0 : a^3+y 0=0) (a1 : a^3+(y 1)⁻¹=0) : False := by
    apply h01
    have H := (E0 a0).symm.trans (E1 a1)
    have he : y 0=(y 1)⁻¹ := by linear_combination -H
    rw [he,inv_mul_cancel₀ hy1]
  have p02 (a0 : a^3+y 0=0) (a2 : a^6+2*y 2*a^3+1=0) : False := by
    apply h02
    rw [show (6:Nat)=3*2 by decide,pow_mul,E0 a0] at a2
    linear_combination a2
  have p03 (a0 : a^3+y 0=0) (a3 : a^6+delta y=0) : False := by
    apply h03
    rw [show (6:Nat)=3*2 by decide,pow_mul,E0 a0] at a3
    linear_combination a3
  have p12 (a1 : a^3+(y 1)⁻¹=0) (a2 : a^6+2*y 2*a^3+1=0) : False := by
    apply h12
    rw [show (6:Nat)=3*2 by decide,pow_mul,E1 a1] at a2
    field_simp [hy1] at a2
    linear_combination a2
  have p13 (a1 : a^3+(y 1)⁻¹=0) (a3 : a^6+delta y=0) : False := by
    apply h13
    rw [show (6:Nat)=3*2 by decide,pow_mul,E1 a1] at a3
    field_simp [hy1] at a3
    linear_combination a3
  have p23 (a2 : a^6+2*y 2*a^3+1=0) (a3 : a^6+delta y=0) : False := by
    apply h23
    have E : 2*y 2*a^3=delta y-1 := by linear_combination a2-a3
    have E' := congrArg (fun z:K => z^2) E
    linear_combination -E'+4*y 2^2*a3
  rw [actual_root_equations] at ha hb
  fin_cases g <;> fin_cases k <;> simp at hneq ha hb
  all_goals first | exact p01 ha hb | exact p01 hb ha | exact p02 ha hb | exact p02 hb ha |
    exact p03 ha hb | exact p03 hb ha | exact p12 ha hb | exact p12 hb ha |
    exact p13 ha hb | exact p13 hb ha | exact p23 ha hb | exact p23 hb ha

theorem actual_active_Z_nonzero (x y : Fin 4 → K) (hg : goodParams x y)
    (hx0 : x 0≠0) (hx1 : x 1≠0) (g : Fin 4) (a : K)
    (ha : (rrVariableDivisor y g).eval a=0) :
    (rrVariableZ x y g).eval a≠0 := by
  have H := active_root_formula x y g a hg ha
  obtain ⟨hE,hE3,_,hy1,hx2,hy3p,hy3m⟩ := hg
  intro hz
  rw [hz,zero_pow (by decide : 3≠0),mul_zero] at H
  have hA : a^6=1 := by linear_combination -H
  rw [actual_root_equations] at ha
  fin_cases g
  · simp at ha
    have E := hE 0
    change y 0^2=4*x 0^3+1 at E
    have E' := eq_neg_of_add_eq_zero_left ha
    rw [show (6:Nat)=3*2 by decide,pow_mul,E'] at hA
    have E0 : 4*x 0^3=0 := by linear_combination hA-E
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx0) E0
  · simp at ha
    have E := hE 1
    change y 1^2=4*x 1^3+1 at E
    have E' := eq_neg_of_add_eq_zero_left ha
    rw [show (6:Nat)=3*2 by decide,pow_mul,E'] at hA
    field_simp [hy1] at hA
    have E0 : 4*x 1^3=0 := by linear_combination -hA-E
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx1) E0
  · simp at ha
    have E := hE 2
    change y 2^2=4*x 2^3+1 at E
    have q : y 2*a^3= -1 := by linear_combination (ha-hA)/2
    have q2 := congrArg (fun z:K => z^2) q
    have H2 : y 2^2=1 := by
      calc
        y 2^2 = y 2^2*a^6 := by rw [hA,mul_one]
        _ = (y 2*a^3)^2 := by ring
        _ = 1 := by rw [q]; ring
    have E0 : 4*x 2^3=0 := by linear_combination H2-E
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx2) E0
  · simp at ha
    rw [hA] at ha
    unfold delta at ha
    have hp : 2+y 3≠0 := by simpa [add_comm] using hy3p
    field_simp [hp] at ha
    norm_num at ha
#print axioms actual_root_equations
#print axioms distinct_active_roots
#print axioms actual_active_Z_nonzero
end RR1296D3ActiveSupportConditions