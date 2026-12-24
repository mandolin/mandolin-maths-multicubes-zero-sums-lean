import D5RayFirstAvoid
import D5AtlasRawSecondZGuard
import D5ActualPadicAvoid
namespace D5AtlasRawCenterGuards
open D5AtlasRawAxes D5RayMove D5RayFirstAvoid D5RaySecondAvoid D5AtlasRawSecondZGuard
open MvPolynomial
variable {R:Type*}[CommRing R]
def mid (P:Fin 5→R)(a b:R):R:=
  let Q:=rawFirst P a b
  (Q 0+Q 2)*(Q 1+Q 3)*(Q 1+Q 4)*
    ((Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2)*(Q 1+Q 4-Q 3)
def firstG (P:Fin 5→R)(a b:R):R:=rawD P a b*rawFirst P a b 4*mid P a b
def D2 (Q:Fin 5→R)(a k:R):R:=a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2
def last (Q:Fin 5→R)(a k:R):R:=
  let W:=secondW Q a k
  (U W+V W)*((U W)^3+(V W)^3+4*(Z W)^3)
def secondG (Q:Fin 5→R)(a k:R):R:=D2 Q a k*V (secondW Q a k)*Z (secondW Q a k)*last Q a k

theorem mid_map {T:Type*}[CommRing T](f:R→+*T)(P:Fin 5→R)(a b:R):
    f (mid P a b)=mid (fun i=>f (P i)) (f a) (f b):=by
  simp only [mid,map_add,map_sub,map_pow,map_mul,congrFun (raw_first_map f P a b)]
theorem last_map {T:Type*}[CommRing T](f:R→+*T)(Q:Fin 5→R)(a k:R):
    f (last Q a k)=last (fun i=>f (Q i)) (f a) (f k):=by
  simp only [last,U,V,Z,map_add,map_mul,map_pow,map_ofNat,congrFun (D5RaySecondGlobalWitness.second_map f Q a k)]
theorem first_axis_part_map {T:Type*}[CommRing T](f:R→+*T)(P:Fin 5→R)(a b:R):
    f (rawD P a b*rawFirst P a b 4)=rawD (fun i=>f (P i)) (f a) (f b)*rawFirst (fun i=>f (P i)) (f a) (f b) 4:=by
  simp only [rawD,map_mul,map_add,map_pow,congrFun (raw_first_map f P a b)]
theorem second_axis_part_map {T:Type*}[CommRing T](f:R→+*T)(Q:Fin 5→R)(a k:R):
    f (D2 Q a k*V (secondW Q a k)*Z (secondW Q a k))=
      D2 (fun i=>f (Q i)) (f a) (f k)*V (secondW (fun i=>f (Q i)) (f a) (f k))*Z (secondW (fun i=>f (Q i)) (f a) (f k)):=by
  simp only [D2,V,Z,map_add,map_mul,map_pow,congrFun (D5RaySecondGlobalWitness.second_map f Q a k)]

theorem firstG_map {T:Type*}[CommRing T](f:R→+*T)(P:Fin 5→R)(a b:R):
    f (firstG P a b)=firstG (fun i=>f (P i)) (f a) (f b):=by
  rw [firstG,map_mul,first_axis_part_map,mid_map];rfl
theorem secondG_map {T:Type*}[CommRing T](f:R→+*T)(Q:Fin 5→R)(a k:R):
    f (secondG Q a k)=secondG (fun i=>f (Q i)) (f a) (f k):=by
  rw [secondG,map_mul,second_axis_part_map,last_map];rfl

noncomputable def firstGP (P:Fin 5→R):MvPolynomial (Fin 2) R:=
  firstG (fun i=>C (P i)) (MvPolynomial.X 0) (MvPolynomial.X 1)
noncomputable def secondGP (Q:Fin 5→R):MvPolynomial (Fin 2) R:=
  secondG (fun i=>C (Q i)) (MvPolynomial.X 0) (MvPolynomial.X 1)

variable {K:Type*}[Field K][CharZero K]
/-- Genuine same first target over arbitrary char0 field. The
    geometric witnesses may be in an algebraic closure; the product
    in the original polynomial ring is nonzero. -/
theorem first_nonzero (P:Fin 5→K)
    (hu:P 0+P 1≠0)(hv:P 2+P 3≠0)(hs:(P 0+P 1)+(P 2+P 3)≠0)
    (hK:(P 0+P 1)*(P 0-P 1)^2+(P 2+P 3)*(P 2-P 3)^2≠0)(hz:P 4≠0):
    firstGP P≠0:=by
  let Qp:Fin 5→MvPolynomial (Fin 2) K:=fun i=>C (P i)
  let M:=mid Qp (MvPolynomial.X 0) (MvPolynomial.X 1)
  let A:=rawD Qp (MvPolynomial.X 0) (MvPolynomial.X 1)*rawFirst Qp (MvPolynomial.X 0) (MvPolynomial.X 1) 4
  have HA:A≠0:=by
    intro E
    have H:=first_axis_part_map (MvPolynomial.eval ![1,0]) Qp (MvPolynomial.X 0) (MvPolynomial.X 1)
    change (MvPolynomial.eval ![1,0]) A=_ at H
    rw [E,map_zero] at H
    have E0:(P 0+P 1)*((P 0+P 1)*P 4)=0:=by
      have H0:=H.symm
      simp only [Qp,eval_C,eval_X,Matrix.cons_val_zero,Matrix.cons_val_succ] at H0
      rw [first_Z] at H0
      simpa [rawD] using H0
    exact mul_ne_zero hu (mul_ne_zero hu hz) E0
  have HM:M≠0:=by
    let L:=AlgebraicClosure K
    let f:K→+*L:=algebraMap K L
    let p:Fin 5→L:=fun i=>f (P i)
    have hu':p 0+p 1≠0:=by change f (P 0)+f (P 1)≠0;rw [←map_add];exact (map_ne_zero f).2 hu
    have hv':p 2+p 3≠0:=by change f (P 2)+f (P 3)≠0;rw [←map_add];exact (map_ne_zero f).2 hv
    have hs':(p 0+p 1)+(p 2+p 3)≠0:=by dsimp [p];rw [←map_add,←map_add,←map_add];exact (map_ne_zero f).2 hs
    have hK':(p 0+p 1)*(p 0-p 1)^2+(p 2+p 3)*(p 2-p 3)^2≠0:=by
      dsimp [p]
      rw [←map_add,←map_sub,←map_pow,←map_mul,←map_add,←map_sub,←map_pow,←map_mul,←map_add]
      exact (map_ne_zero f).2 hK
    obtain ⟨d,hd⟩:=IsAlgClosed.exists_pow_nat_eq (-(p 0+p 1)/(p 2+p 3)) (n:=2) (by decide)
    have hD:firstD (p 0) (p 1) (p 2) (p 3) 1 d=0:=by
      simp only [firstD,one_pow,mul_one,hd];rw [mul_comm (p 2+p 3),div_mul_cancel₀ _ hv'];ring
    obtain ⟨b,hb,hB,hA,hv0,hk0⟩:=first_geometric_good (p 0) (p 1) (p 2) (p 3) (p 4) d hu' hv' hs' hK' (by norm_num) hD
    have hDb:firstD (p 0) (p 1) (p 2) (p 3) 1 b=0:=by
      rcases hb with rfl|rfl
      · exact hD
      · simpa [firstD] using hD
    obtain ⟨_,_,_,hDiff,hJ⟩:=first_D_zero_units (p 0+p 1) (p 2+p 3) (p 0-p 1) (p 2-p 3) 1 b hu' hv' hs' hK' (Or.inl one_ne_zero) hDb
    let Q:=firstQ (p 0) (p 1) (p 2) (p 3) (p 4) 1 b
    have HE:Q 1+Q 4-Q 3=firstJ (p 0) (p 1) (p 2) (p 3) 1 b*(1-b):=by
      simp [Q,firstQ,hDb];ring
    have hExtra:Q 1+Q 4-Q 3≠0:=by rw [HE];exact mul_ne_zero hJ hDiff
    have Hmid:mid p 1 b≠0:=by
      change (Q 0+Q 2)*(Q 1+Q 3)*(Q 1+Q 4)*secondK Q*(Q 1+Q 4-Q 3)≠0
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hB hA) hv0) hk0) hExtra
    intro E
    have H:=mid_map (eval₂Hom f ![1,b]) Qp (MvPolynomial.X 0) (MvPolynomial.X 1)
    change (eval₂Hom f ![1,b]) M=_ at H
    rw [E,map_zero] at H
    exact Hmid (by simpa [Qp,p] using H.symm)
  exact mul_ne_zero HA HM

/-- Genuine second polynomial over arbitrary char0 field, using
    the actual norm guard geometric lemma and axis singleton. -/
theorem second_nonzero (Q:Fin 5→K)
    (hB:Q 0+Q 2≠0)(hA:Q 1+Q 3≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0)(hz:Q 4≠0):
    secondGP Q≠0:=by
  let Qp:Fin 5→MvPolynomial (Fin 2) K:=fun i=>C (Q i)
  let M:=last Qp (MvPolynomial.X 0) (MvPolynomial.X 1)
  let A:=D2 Qp (MvPolynomial.X 0) (MvPolynomial.X 1)*V (secondW Qp (MvPolynomial.X 0) (MvPolynomial.X 1))*Z (secondW Qp (MvPolynomial.X 0) (MvPolynomial.X 1))
  have HA:A≠0:=by
    intro E
    have H:=second_axis_part_map (MvPolynomial.eval ![1,0]) Qp (MvPolynomial.X 0) (MvPolynomial.X 1)
    change (MvPolynomial.eval ![1,0]) A=_ at H
    rw [E,map_zero] at H
    have E0:(Q 1+Q 3)*Q 4=0:=by simpa [Qp,D2,second_axis,swap13,V,Z] using H.symm
    exact mul_ne_zero hA hz E0
  have HM:M≠0:=by
    let L:=AlgebraicClosure K
    let f:K→+*L:=algebraMap K L
    let q:Fin 5→L:=fun i=>f (Q i)
    have hB':q 0+q 2≠0:=by change f (Q 0)+f (Q 2)≠0;rw [←map_add];exact (map_ne_zero f).2 hB
    have hv':q 1+q 4≠0:=by change f (Q 1)+f (Q 4)≠0;rw [←map_add];exact (map_ne_zero f).2 hv
    have hK':(q 0+q 2)*(q 0-q 2)^2+(q 1+q 4)*(q 1-q 4)^2≠0:=by
      dsimp [q]
      rw [←map_add,←map_sub,←map_pow,←map_mul,←map_add,←map_sub,←map_pow,←map_mul,←map_add]
      exact (map_ne_zero f).2 hK
    let v: L:=(q 1+q 4)*(q 0+q 2)
    have hvB:v≠0:=mul_ne_zero hv' hB'
    obtain ⟨d,hd⟩:=IsAlgClosed.exists_pow_nat_eq (-(1:L)/v) (n:=2) (by decide)
    have hD:(1:L)^2+v*d^2=0:=by rw [one_pow,hd,mul_comm v,div_mul_cancel₀ _ hvB];ring
    obtain ⟨hS,hN⟩:=second_geometric_good q 1 d hB' hv' hK' (Or.inl one_ne_zero) hD (by norm_num)
    have Hlast:last q 1 d≠0:=mul_ne_zero hS hN
    intro E
    have H:=last_map (eval₂Hom f ![1,d]) Qp (MvPolynomial.X 0) (MvPolynomial.X 1)
    change (eval₂Hom f ![1,d]) M=_ at H
    rw [E,map_zero] at H
    exact Hlast (by simpa [Qp,q] using H.symm)
  exact mul_ne_zero HA HM
#print axioms firstG_map
#print axioms secondG_map
#print axioms first_nonzero
#print axioms second_nonzero
end D5AtlasRawCenterGuards


