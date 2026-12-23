import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.GrindInstances
namespace D5InitialSeed
variable {K : Type*} [Field K]
structure Five where
  x1 : K
  x2 : K
  x3 : K
  x4 : K
  x5 : K

def C (P:Five (K:=K)) : K := P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3
def b (A P : Five (K:=K)) : K :=
  A.x1^2*P.x1+A.x2^2*P.x2+A.x3^2*P.x3+A.x4^2*P.x4+A.x5^2*P.x5
def scale (d:K) (P:Five (K:=K)) : Five (K:=K) :=
  ⟨d*P.x1,d*P.x2,d*P.x3,d*P.x4,d*P.x5⟩
def sub (P Q:Five (K:=K)) : Five (K:=K) :=
  ⟨P.x1-Q.x1,P.x2-Q.x2,P.x3-Q.x3,P.x4-Q.x4,P.x5-Q.x5⟩

theorem five_eq (P Q:Five (K:=K))
    (h1:P.x1=Q.x1) (h2:P.x2=Q.x2) (h3:P.x3=Q.x3)
    (h4:P.x4=Q.x4) (h5:P.x5=Q.x5) : P=Q := by
  cases P; cases Q; simp_all

theorem scale_mul (d e:K) (P:Five (K:=K)) :
    scale d (scale e P)=scale (d*e) P := by
  apply five_eq <;> simp only [scale,mul_assoc]

theorem scale_cubic (d:K) (P:Five (K:=K)) :
    C (scale d P)=d^3*C P := by
  unfold C scale
  grind

theorem cubic_polar_expansion (d q:K) (A P:Five (K:=K)) :
    C (sub (scale d P) (scale q A)) =
      d^3*C P-3*d^2*q*b P A+3*d*q^2*b A P-q^3*C A := by
  unfold C b sub scale
  grind

theorem polar_first (d q:K) (A P:Five (K:=K)) :
    b A (sub (scale d P) (scale q A))=d*b A P-q*C A := by
  unfold b C sub scale
  grind

theorem polar_second (d q:K) (A P:Five (K:=K)) :
    b (sub (scale d P) (scale q A)) A =
      d^2*b P A-2*d*q*b A P+q^2*C A := by
  unfold b C sub scale
  grind

/-- Actual secant T_A P from C5-IndependentGlobalAudit §0;
    no modular normalization or projective division. -/
def secant (A P:Five (K:=K)) : Five (K:=K) :=
  sub (scale (b A P) P) (scale (b P A) A)

theorem secant_cubic (A P:Five (K:=K)) (ha:C A=0) (hp:C P=0) :
    C (secant A P)=0 := by
  unfold secant
  rw [cubic_polar_expansion,ha,hp]
  grind

theorem secant_first_polar (A P:Five (K:=K)) (ha:C A=0) :
    b A (secant A P)=(b A P)^2 := by
  unfold secant
  rw [polar_first,ha]
  grind

theorem secant_second_polar (A P:Five (K:=K)) (ha:C A=0) :
    b (secant A P) A = -(b A P)^2*b P A := by
  unfold secant
  rw [polar_second,ha]
  grind

/-- Actual involution on the open b(A,P)≠0. The cubic homogeneity
    scale is *exactly* b(A,P)^3, not a forgotten normalization. -/
theorem secant_twice (A P:Five (K:=K)) (ha:C A=0) :
    secant A (secant A P)=scale ((b A P)^3) P := by
  change sub (scale (b A (secant A P)) (secant A P))
    (scale (b (secant A P) A) A)=scale ((b A P)^3) P
  rw [secant_first_polar A P ha,secant_second_polar A P ha]
  unfold secant
  apply five_eq <;> simp only [scale,sub] <;> grind

-- Paired order (S1,S3), (S2,S4), singleton S5.
def U (P:Five (K:=K)) : K := P.x1+P.x3
def V (P:Five (K:=K)) : K := P.x2+P.x4
def X (P:Five (K:=K)) : K := P.x1-P.x3
def Y (P:Five (K:=K)) : K := P.x2-P.x4
def Z (P:Five (K:=K)) : K := P.x5

theorem paired_cubic (P:Five (K:=K)) :
    4*C P=(U P)^3+3*U P*(X P)^2+(V P)^3+3*V P*(Y P)^2+4*(Z P)^3 := by
  unfold C U V X Y Z
  grind

def T (c r:K) : K := 6*c*r
def D (r:K) : K := 3*r^2
def K0 (c w:K) : K := c^6-1-4*w^3

/-- Actual S from the private original C5 §1; A is its fixed
    permutation tau^-1 and does not affect any cubic identity. -/
def seed (c r w:K) : Five (K:=K) :=
  ⟨-T c r*c^2+D r-K0 c w, T c r+c*(D r+K0 c w),
    -T c r*c^2-D r+K0 c w, T c r-c*(D r+K0 c w),
    2*T c r*w⟩

theorem seed_U (c r w:K) : U (seed c r w) = -2*T c r*c^2 := by
  unfold U seed
  grind

theorem seed_V (c r w:K) : V (seed c r w)=2*T c r := by
  unfold V seed
  grind

theorem seed_X (c r w:K) : X (seed c r w)=2*(D r-K0 c w) := by
  unfold X seed
  grind

theorem seed_Y (c r w:K) : Y (seed c r w)=2*c*(D r+K0 c w) := by
  unfold Y seed
  grind

theorem seed_Z (c r w:K) : Z (seed c r w)=2*T c r*w := rfl

theorem seed_cubic (c r w:K) : C (seed c r w)=0 := by
  unfold C seed T D K0
  grind

/-- The exact normalized target vector for U/V=-c², X/V=x,
    Y/V=y, Z/V=w. -/
def normalized (c x y w:K) : Five (K:=K) :=
  ⟨-c^2+x,1+y,-c^2-x,1-y,2*w⟩

theorem normalized_cubic (c x y w:K) :
    C (normalized c x y w) =
      2*(3*(y^2-c^2*x^2)-K0 c w) := by
  unfold C normalized K0
  grind

/-- Constructive inverse for the normalized point: r=y+c*x. -/
theorem seed_inverse (c x y w:K)
    (H:3*(y^2-c^2*x^2)=K0 c w) :
    seed c (y+c*x) w=scale (T c (y+c*x)) (normalized c x y w) := by
  apply five_eq <;> simp only [seed,scale,normalized,T,D,K0] <;> unfold K0 at H <;> grind

/-- The actual four normalized coordinates imply the original
    ordered target, including the singleton, at exact common scale.
    No change of target is made in reconstructing the seed. -/
theorem normalized_original (P:Five (K:=K)) (c x y w:K)
    (hU:U P=-c^2*V P) (hX:X P=x*V P)
    (hY:Y P=y*V P) (hZ:Z P=w*V P) :
    scale (V P) (normalized c x y w)=scale 2 P := by
  simp only [U,V,X,Y,Z] at hU hX hY hZ
  apply five_eq <;> simp only [scale,normalized,V] <;> grind

/-- Original §1 actual image-on-open bridge from a fixed target P.
    The square-root witness c and normalized coordinates are supplied
    by the algebraically closed field; the formula reconstructs the
    same point exactly up to the stated nonzero factor. -/
theorem actual_seed_proportional (P:Five (K:=K)) (c x y w:K)
    (hC:C P=0) (hV:V P≠0) (h2:(2:K)≠0) (h6:(6:K)≠0)
    (hc:c≠0) (hr:y+c*x≠0)
    (hU:U P=-c^2*V P) (hX:X P=x*V P)
    (hY:Y P=y*V P) (hZ:Z P=w*V P) :
    ∃ r : K, r≠0 ∧ T c r≠0 ∧
      scale (V P) (seed c r w)=scale (2*T c r) P := by
  have E := normalized_original P c x y w hU hX hY hZ
  have EC := congrArg C E
  rw [scale_cubic,scale_cubic,hC,mul_zero] at EC
  have hn : C (normalized c x y w)=0 :=
    (mul_eq_zero.mp EC).resolve_left (pow_ne_zero _ hV)
  rw [normalized_cubic] at hn
  have H0 := (mul_eq_zero.mp hn).resolve_left h2
  have H := sub_eq_zero.mp H0
  refine ⟨y+c*x,hr,mul_ne_zero (mul_ne_zero h6 hc) hr,?_⟩
  rw [seed_inverse c x y w H,scale_mul,mul_comm (V P),← scale_mul,E,scale_mul,mul_comm]

/-- The actual fixed order tau=tau13 tau12, applied right to left. -/
def tau (P:Five (K:=K)) : Five (K:=K) := ⟨P.x3,P.x1,P.x2,P.x4,P.x5⟩
def tauInv (P:Five (K:=K)) : Five (K:=K) := ⟨P.x2,P.x3,P.x1,P.x4,P.x5⟩
def initialA (c r w:K) : Five (K:=K) := tauInv (seed c r w)

theorem tau_inverse (P:Five (K:=K)) : tau (tauInv P)=P ∧ tauInv (tau P)=P := by
  cases P
  exact ⟨rfl,rfl⟩

theorem initialA_cubic (c r w:K) : C (initialA c r w)=0 := by
  have H := seed_cubic c r w
  unfold initialA tauInv C at *
  grind

theorem secant_swap (A P:Five (K:=K)) : secant A P=scale (-1) (secant P A) := by
  apply five_eq <;> simp only [secant,scale,sub] <;> grind

/-- The actual inverse identities are denominator-free equalities.
    When V is nonzero they determine the square c², w and, after
    choosing the sign of c, r uniquely. -/
theorem seed_inverse_coordinates (c r w:K) :
    U (seed c r w)= -c^2*V (seed c r w) ∧
    Z (seed c r w)=w*V (seed c r w) ∧
    Y (seed c r w)+c*X (seed c r w)=r*V (seed c r w) := by
  rw [seed_U, seed_V,seed_Z,seed_Y,seed_X]
  unfold T D
  grind

theorem seed_V_nonzero (c r w:K) (h2:(2:K)≠0) (h6:(6:K)≠0)
    (hc:c≠0) (hr:r≠0) : V (seed c r w)≠0 := by
  rw [seed_V]
  exact mul_ne_zero h2 (mul_ne_zero (mul_ne_zero h6 hc) hr)

/-- Root sign selection, not an additional hypothesis on the target:
    unless both normalized differences vanish, at least one sign
    of the nonzero square-root gives a nonzero r. -/
theorem choose_root_sign (c x y:K) (h2:(2:K)≠0) (hc:c≠0)
    (hxy:x≠0∨y≠0) :
    ∃ q:K,q^2=c^2 ∧ q≠0 ∧ y+q*x≠0 := by
  by_cases H:y+c*x=0
  · refine ⟨-c,by grind,neg_ne_zero.mpr hc,?_⟩
    intro H'
    have Hx : (2:K)*(c*x)=0 := by grind
    have Hy : (2:K)*y=0 := by grind
    have hx : x=0 := (mul_eq_zero.mp ((mul_eq_zero.mp Hx).resolve_left h2)).resolve_left hc
    have hy : y=0 := (mul_eq_zero.mp Hy).resolve_left h2
    exact hxy.elim (fun hx' => hx' hx) (fun hy' => hy' hy)
  · exact ⟨c,rfl,hc,H⟩

/-- Construct the parameters for an arbitrary fixed target in the
    open, using solely the available square root of -U/V (guaranteed
    by algebraic closedness). Then return exactly the same ordered
    target up to the written nonzero projective scale. -/
theorem actual_seed_open_inverse (P:Five (K:=K))
    (hC:C P=0) (hU0:U P≠0) (hV:V P≠0)
    (h2:(2:K)≠0) (h6:(6:K)≠0)
    (hxy:X P≠0∨Y P≠0)
    (hroot:∃ c:K,c^2= -(U P)/V P) :
    ∃ c r w : K,c≠0 ∧ r≠0 ∧ T c r≠0 ∧
      scale (V P) (seed c r w)=scale (2*T c r) P := by
  obtain ⟨c,hc⟩ := hroot
  have hcV : c^2*V P= -U P := by rw [hc,div_mul_cancel₀ _ hV]
  have hc0 : c≠0 := by
    intro hz
    rw [hz,zero_pow (by decide),zero_mul] at hcV
    exact hU0 (by grind)
  let x := X P/V P
  let y := Y P/V P
  let w := Z P/V P
  have hx : x*V P=X P := div_mul_cancel₀ _ hV
  have hy : y*V P=Y P := div_mul_cancel₀ _ hV
  have hw : w*V P=Z P := div_mul_cancel₀ _ hV
  have hxy' : x≠0∨y≠0 := by
    rcases hxy with hx0 | hy0
    · exact Or.inl (by intro hz; rw [hz,zero_mul] at hx; exact hx0 hx.symm)
    · exact Or.inr (by intro hz; rw [hz,zero_mul] at hy; exact hy0 hy.symm)
  obtain ⟨q,hqc,hq0,hr⟩ := choose_root_sign c x y h2 hc0 hxy'
  have Hq : U P= -q^2*V P := by rw [hqc]; grind
  obtain ⟨r,hr0,ht,hscale⟩ :=
    actual_seed_proportional P q x y w hC hV h2 h6 hq0 hr Hq hx.symm hy.symm hw.symm
  exact ⟨q,r,w,hq0,hr0,ht,hscale⟩

/-- Version for the actual initial center A=tau^-1 S in §1. -/
theorem actual_initialA_open_inverse (P:Five (K:=K))
    (hC:C P=0) (hU0:U P≠0) (hV:V P≠0)
    (h2:(2:K)≠0) (h6:(6:K)≠0)
    (hxy:X P≠0∨Y P≠0)
    (hroot:∃ c:K,c^2= -(U P)/V P) :
    ∃ c r w : K,c≠0 ∧ r≠0 ∧
      scale (V P) (tau (initialA c r w))=scale (2*T c r) P := by
  obtain ⟨c,r,w,hc,hr,ht,hscale⟩ :=
    actual_seed_open_inverse P hC hU0 hV h2 h6 hxy hroot
  refine ⟨c,r,w,hc,hr,?_⟩
  unfold initialA
  rw [(tau_inverse _).1]
  exact hscale

#print axioms tau_inverse
#print axioms initialA_cubic
#print axioms secant_swap
#print axioms seed_inverse_coordinates
#print axioms seed_V_nonzero
#print axioms choose_root_sign
#print axioms actual_seed_open_inverse
#print axioms actual_initialA_open_inverse
#print axioms cubic_polar_expansion
#print axioms secant_cubic
#print axioms secant_twice
#print axioms paired_cubic
#print axioms seed_cubic
#print axioms seed_inverse
#print axioms actual_seed_proportional
end D5InitialSeed
namespace D5SeedFiber
open D5InitialSeed
variable {K:Type*}[Field K]

theorem seed_ratio_inverse (c r w:K)(hV:V (seed c r w)≠0):
    U (seed c r w)/V (seed c r w)= -c^2 ∧
    Z (seed c r w)/V (seed c r w)=w ∧
    r=Y (seed c r w)/V (seed c r w)+c*(X (seed c r w)/V (seed c r w)) := by
  obtain ⟨hU,hZ,hR⟩:=seed_inverse_coordinates c r w
  refine ⟨?_,?_,?_⟩
  · rw [hU,mul_div_cancel_right₀ _ hV]
  · rw [hZ,mul_div_cancel_right₀ _ hV]
  · have H:=congrArg (fun z:K=>z/V (seed c r w)) hR
    change (Y (seed c r w)+c*X (seed c r w))/V (seed c r w)=r*V (seed c r w)/V (seed c r w) at H
    rw [add_div,mul_div_assoc,mul_div_cancel_right₀ _ hV] at H
    exact H.symm

theorem seed_projective_fiber_two (c r w c' r' w':K)
    (h2:(2:K)≠0)(h6:(6:K)≠0)(hc:c≠0)(hr:r≠0)(hc':c'≠0)(hr':r'≠0)
    (hU:U (seed c r w)/V (seed c r w)=U (seed c' r' w')/V (seed c' r' w'))
    (hX:X (seed c r w)/V (seed c r w)=X (seed c' r' w')/V (seed c' r' w'))
    (hY:Y (seed c r w)/V (seed c r w)=Y (seed c' r' w')/V (seed c' r' w'))
    (hZ:Z (seed c r w)/V (seed c r w)=Z (seed c' r' w')/V (seed c' r' w')) :
    (c'=c ∧ r'=r ∧ w'=w) ∨
    (c'= -c ∧ r'=r-2*c*(X (seed c r w)/V (seed c r w)) ∧ w'=w) := by
  obtain ⟨hU1,hZ1,hR1⟩:=seed_ratio_inverse c r w (seed_V_nonzero c r w h2 h6 hc hr)
  obtain ⟨hU2,hZ2,hR2⟩:=seed_ratio_inverse c' r' w' (seed_V_nonzero c' r' w' h2 h6 hc' hr')
  rw [hU1,hU2] at hU
  rw [hZ1,hZ2] at hZ
  rw [←hX,←hY] at hR2
  have hs : c'^2=c^2 := by grind
  have H:(c'-c)*(c'+c)=0 := by
    calc
      _ = c'^2-c^2 := by ring
      _ = 0 := by rw [hs,sub_self]
  rcases mul_eq_zero.mp H with Hl|Hr
  · have heq:c'=c:=sub_eq_zero.mp Hl
    rw [heq] at hR2
    exact Or.inl ⟨heq,hR2.trans hR1.symm,hZ.symm⟩
  · have heq:c'=-c:=by grind
    rw [heq] at hR2
    refine Or.inr ⟨heq,?_,hZ.symm⟩
    let X0:=X (seed c r w)/V (seed c r w)
    let Y0:=Y (seed c r w)/V (seed c r w)
    change r=Y0+c*X0 at hR1
    change r'=Y0+(-c)*X0 at hR2
    change r'=r-2*c*X0
    calc
      r'=Y0+(-c)*X0 := hR2
      _=(Y0+c*X0)-2*c*X0 := by ring
      _=r-2*c*X0 := by rw [←hR1]

#print axioms seed_ratio_inverse
#print axioms seed_projective_fiber_two
end D5SeedFiber
