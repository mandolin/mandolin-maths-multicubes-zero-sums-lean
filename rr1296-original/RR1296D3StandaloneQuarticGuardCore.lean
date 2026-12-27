import Lean

namespace RR1296D3StandaloneQuarticYGridCore
def step : Int := 6048901458645703645312
def seed (j:Nat):Int :=
  match j with
  | 0=>55426
  | 1=>36591
  | 2=>33476
  | 3=>848
  | _=>0
def y (t:Nat→Int) (j:Nat):Int := seed j + step*t j
def rad (t:Nat→Int) (j:Nat):Int :=
  match j with
  | 0=>2
  | 1=>2*(y t 0*y t 0-1)
  | 2=>2*(y t 1*y t 1-1)
  | 3=>2*(y t 2*y t 2-1)
  | 4=>y t 3*y t 3-4
  | _=>0
def zeroInput : Nat→Int := fun _=>0

theorem y_residue (m:Int)(hm:m∣step)(t:Nat→Int)(j:Nat):
    y t j % m=seed j % m := by
  unfold y
  rw [Int.add_emod,Int.mul_emod,Int.emod_eq_zero_of_dvd hm]
  simp

theorem quad_congr (a b m c d:Int)(h:a%m=b%m):
    (c*(a*a-d))%m=(c*(b*b-d))%m := by
  have hs : (a*a)%m=(b*b)%m := by
    rw [Int.mul_emod a a m,Int.mul_emod b b m,h]
  have hd : (a*a-d)%m=(b*b-d)%m := by
    rw [Int.sub_emod (a*a) d m, Int.sub_emod (b*b) d m,hs]
  rw [Int.mul_emod c (a*a-d) m,Int.mul_emod c (b*b-d) m,hd]

theorem rad_residue (m:Int)(hm:m∣step)(t:Nat→Int)
    (j:Nat)(hj:j<5): rad t j%m=rad zeroInput j%m := by
  have H:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
  have hseed(k:Nat): y zeroInput k=seed k:=by simp [y,zeroInput]
  have hgrid(k:Nat):y t k%m=y zeroInput k%m:=by
    rw [hseed]
    exact y_residue m hm t k
  rcases H with H|H|H|H|H <;> subst j
  · rfl
  · exact quad_congr _ _ _ 2 1 (hgrid 0)
  · exact quad_congr _ _ _ 2 1 (hgrid 1)
  · exact quad_congr _ _ _ 2 1 (hgrid 2)
  · simpa [rad] using quad_congr _ _ _ 1 4 (hgrid 3)

def primeAt(k:Nat):Int :=
 match k with
 | 0=>2
 | 1=>43
 | 2=>2287
 | 3=>13
 | 4=>17
 | _=>1

def exponent(k j:Nat):Nat :=
 if k=0 then
   match j with
   |0=>1
   |1=>1
   |2=>6
   |3=>1
   |4=>2
   |_=>0
 else if j=k then 1 else 0

theorem seed_level (k j:Nat)(hk:k<5)(hj:j<5) :
    rad zeroInput j % (primeAt k)^exponent k j = 0 ∧
    rad zeroInput j % (primeAt k)^(exponent k j+1) ≠ 0 := by
  have K:k=0∨k=1∨k=2∨k=3∨k=4:=by omega
  have J:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
  rcases K with K|K|K|K|K <;> subst k <;>
    rcases J with J|J|J|J|J <;> subst j <;> decide

theorem step_div_levels (k j:Nat)(hk:k<5)(hj:j<5) :
    (primeAt k)^exponent k j ∣ step ∧
    (primeAt k)^(exponent k j+1) ∣ step := by
  have K:k=0∨k=1∨k=2∨k=3∨k=4:=by omega
  have J:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
  rcases K with K|K|K|K|K <;> subst k <;>
    rcases J with J|J|J|J|J <;> subst j <;> decide

/-- Exact prime-power divisibility and failure at the next power hold
for each of the 25 entries, for every integer grid t. -/
theorem grid_level (t:Nat→Int)(k j:Nat)(hk:k<5)(hj:j<5) :
    rad t j % (primeAt k)^exponent k j = 0 ∧
    rad t j % (primeAt k)^(exponent k j+1) ≠ 0 := by
  obtain ⟨hl,hu⟩:=step_div_levels k j hk hj
  obtain ⟨sl,su⟩:=seed_level k j hk hj
  exact ⟨(rad_residue _ hl t j hj).trans sl,
    fun H=>su ((rad_residue _ hu t j hj).symm.trans H)⟩

theorem every_rad_nonzero (t:Nat→Int)(j:Nat)(hj:j<5):
    rad t j≠0:=by
  intro h
  have H:=(grid_level t 0 j (by decide) hj).2
  simp [h] at H

theorem step_div_sample : (100049:Int)∣step:=by decide

theorem y_sample (t:Nat→Int)(j:Nat):
    y t j%100049=seed j%100049 :=
  y_residue _ step_div_sample t j

theorem rad_sample (t:Nat→Int)(j:Nat)(hj:j<5):
    rad t j%100049=rad zeroInput j%100049 :=
  rad_residue _ step_div_sample t j hj

#print axioms y_residue
#print axioms quad_congr
#print axioms rad_residue
#print axioms seed_level
#print axioms step_div_levels
#print axioms grid_level
#print axioms every_rad_nonzero
#print axioms step_div_sample
#print axioms y_sample
#print axioms rad_sample
end RR1296D3StandaloneQuarticYGridCore


namespace RR1296D3StandaloneQuarticGuardGridCore
def seed (j:Nat):Int :=
 match j with
 |0=>55426
 |1=>36591
 |2=>33476
 |3=>848
 |_=>0

def deg (j:Nat):Nat := if j<2 then 3 else 6

def dc (y:Nat→Int)(j k:Nat):Int :=
 match j with
 |0=>if k=0 then y 0 else if k=3 then 1 else 0
 |1=>if k=0 then 1 else if k=3 then y 1 else 0
 |2=>if k=0 then 1 else if k=3 then 2*y 2 else if k=6 then 1 else 0
 |3=>if k=0 then 2-y 3 else if k=6 then 2+y 3 else 0
 |_=>0

def deriv (y:Nat→Int)(j k:Nat):Int :=
 ((k+1:Nat):Int)*dc y j (k+1)

def branch (k:Nat):Int := if k=0 then -1 else if k=6 then 1 else 0

theorem add_mod_congr (a b c d m:Int)(h:a%m=b%m)(h':c%m=d%m):
    (a+c)%m=(b+d)%m := by
  rw [Int.add_emod a c m,Int.add_emod b d m,h,h']

theorem sub_mod_congr (a b c d m:Int)(h:a%m=b%m)(h':c%m=d%m):
    (a-c)%m=(b-d)%m := by
  rw [Int.sub_emod a c m,Int.sub_emod b d m,h,h']

theorem mul_mod_congr (a b c d m:Int)(h:a%m=b%m)(h':c%m=d%m):
    (a*c)%m=(b*d)%m := by
  rw [Int.mul_emod a c m,Int.mul_emod b d m,h,h']

/-- Coefficients of the four actual cleared fibre polynomials, not samples
of their evaluation. Arbitrary Y and arbitrary modulus covered. -/
theorem dc_congr (y z:Nat→Int)(m:Int)
    (h:∀ j,j<4→y j%m=z j%m)(j k:Nat)(hj:j<4):
    dc y j k%m=dc z j k%m := by
  have J:j=0∨j=1∨j=2∨j=3:=by omega
  have h2:=mul_mod_congr 2 2 (y 2) (z 2) m rfl (h 2 (by decide))
  have h3m:=sub_mod_congr 2 2 (y 3) (z 3) m rfl (h 3 (by decide))
  have h3p:=add_mod_congr 2 2 (y 3) (z 3) m rfl (h 3 (by decide))
  rcases J with J|J|J|J <;> subst j <;>
    by_cases K0:k=0 <;> by_cases K3:k=3 <;> by_cases K6:k=6 <;>
    simp [dc,K0,K3,K6,h 0 (by decide),h 1 (by decide),h2,h3m,h3p]

theorem deriv_congr (y z:Nat→Int)(m:Int)
    (h:∀ j,j<4→y j%m=z j%m)(j k:Nat)(hj:j<4):
    deriv y j k%m=deriv z j k%m :=
  mul_mod_congr _ _ _ _ _ rfl (dc_congr y z m h j (k+1) hj)

theorem dc_zero_above_degree (y:Nat→Int)(j k:Nat)(hj:j<4)(hk:deg j<k):
    dc y j k=0 := by
  have J:j=0∨j=1∨j=2∨j=3:=by omega
  rcases J with J|J|J|J <;> subst j <;> simp [deg] at hk <;>
    have K0:k≠0:=by omega
  all_goals have K3:k≠3:=by omega
  all_goals by_cases K6:k=6
  all_goals simp [dc,K0,K3,K6] at *
  all_goals omega

theorem dc_zero_above_six (y:Nat→Int)(j k:Nat)(hj:j<4)(hk:6<k):
    dc y j k=0 := by
  apply dc_zero_above_degree y j k hj
  unfold deg
  split <;> omega

theorem deriv_zero_above_five (y:Nat→Int)(j k:Nat)(hj:j<4)(hk:5<k):
    deriv y j k=0 := by
  unfold deriv
  rw [dc_zero_above_six y j (k+1) hj (by omega),Int.mul_zero]

theorem seed_d_constant_leading (j:Nat)(hj:j<4):
    dc seed j 0 % 100049≠0 ∧ dc seed j (deg j) % 100049≠0 ∧
    deriv seed j (deg j-1)%100049≠0 := by
  have J:j=0∨j=1∨j=2∨j=3:=by omega
  rcases J with J|J|J|J <;> subst j <;> decide

/-- Same actual residue seed guarantees constant, leading and derivative
leading coefficient nonzero in Z (in fact already nonzero modulo p). -/
theorem dc_actual_nonzero (y:Nat→Int)
    (h:∀ j,j<4→y j%100049=seed j%100049)(j:Nat)(hj:j<4):
    dc y j 0 ≠0 ∧ dc y j (deg j)≠0 ∧ deriv y j (deg j-1)≠0 := by
  obtain ⟨hs,hl,hd⟩:=seed_d_constant_leading j hj
  have Hc:=dc_congr y seed 100049 h j 0 hj
  have Hl:=dc_congr y seed 100049 h j (deg j) hj
  have Hd:=deriv_congr y seed 100049 h j (deg j-1) hj
  refine ⟨?_,?_,?_⟩
  · intro z; rw [z] at Hc; simp at Hc; exact hs Hc.symm
  · intro z; rw [z] at Hl; simp at Hl; exact hl Hl.symm
  · intro z; rw [z] at Hd; simp at Hd; exact hd Hd.symm

#print axioms add_mod_congr
#print axioms sub_mod_congr
#print axioms mul_mod_congr
#print axioms dc_congr
#print axioms deriv_congr
#print axioms dc_zero_above_degree
#print axioms dc_zero_above_six
#print axioms deriv_zero_above_five
#print axioms seed_d_constant_leading
#print axioms dc_actual_nonzero
end RR1296D3StandaloneQuarticGuardGridCore

namespace RR1296D3StandaloneQuarticQuarticNormCore
open Lean.Grind

def norm3 {R:Type}[CommRing R](a b c q:R):R :=
  a^3+b^3*q+c^3*q^2-3*a*b*c*q

theorem norm3_identity {R:Type}[CommRing R](a b c s:R):
    norm3 a b c (s^3)=
      (a+b*s+c*s^2)*(a^2-b*c*s^3+(c^2*s^3-a*b)*s+(b^2-a*c)*s^2):=by
  unfold norm3
  grind

theorem norm3_zero {R:Type}[CommRing R](a b c s q:R)(hq:s^3=q)
    (h:a+b*s+c*s^2=0):norm3 a b c q=0:=by
  rw [←hq,norm3_identity,h,Semiring.zero_mul]

structure N5 (R:Type) where
  n0:R
  n1:R
  n2:R
  n3:R
  n4:R

def coeffs {R:Type}[CommRing R](a b0 c0 c1:R):N5 R where
  n0:=c0^3
  n1:=3*c0^2*c1+b0^3-3*a*b0*c0
  n2:=3*c0*c1^2+6*b0^2+a^3-3*a*(b0*c1+2*c0)
  n3:=c1^3+12*b0-6*a*c1
  n4:=8

def eval5 {R:Type}[CommRing R](n:N5 R)(z:R):R :=
  n.n0+n.n1*z+n.n2*z^2+n.n3*z^3+n.n4*z^4

theorem coeffs_eval {R:Type}[CommRing R](a b0 c0 c1 z:R):
    eval5 (coeffs a b0 c0 c1) z=norm3 (c0+c1*z) (b0+2*z) a z:=by
  simp only [coeffs,eval5,norm3]
  grind

def h0 {R:Type}[CommRing R](n:N5 R)(y:R):R :=
  eval5 n (-y)

def h1 {R:Type}[CommRing R](n:N5 R)(y:R):R :=
  n.n0*y^4-n.n1*y^3+n.n2*y^2-n.n3*y+n.n4

def l2 {R:Type}[CommRing R](n:N5 R)(y:R):R :=
  n.n0-n.n2+2*y*n.n3+(1-4*y^2)*n.n4
def m2 {R:Type}[CommRing R](n:N5 R)(y:R):R :=
  n.n1-2*y*n.n2+(4*y^2-1)*n.n3+(4*y-8*y^3)*n.n4
def h2 {R:Type}[CommRing R](n:N5 R)(y:R):R :=
  (l2 n y)^2-2*y*l2 n y*m2 n y+(m2 n y)^2

def l3 {R:Type}[CommRing R](n:N5 R)(y:R):R :=
  (2+y)^2*n.n0-(2+y)*(2-y)*n.n2+(2-y)^2*n.n4
def m3 {R:Type}[CommRing R](n:N5 R)(y:R):R :=
  (2+y)^2*n.n1-(2+y)*(2-y)*n.n3
def h3 {R:Type}[CommRing R](n:N5 R)(y:R):R :=
  (2+y)*(l3 n y)^2+(2-y)*(m3 n y)^2

theorem elim0 {R:Type}[CommRing R](n:N5 R)(y z:R)(hd:z+y=0)
    (hn:eval5 n z=0):h0 n y=0:=by
  have hz:z= -y:=by grind
  rw [h0,←hz,hn]

theorem homog4 {R:Type}[CommRing R](n:N5 R)(y z:R):
    y^4*eval5 n z =
      n.n0*y^4+n.n1*(y*z)*y^3+n.n2*(y*z)^2*y^2+
      n.n3*(y*z)^3*y+n.n4*(y*z)^4:=by
  unfold eval5
  grind

theorem elim1 {R:Type}[CommRing R](n:N5 R)(y z:R)(hd:y*z+1=0)
    (hn:eval5 n z=0):h1 n y=0:=by
  have hz:y*z= -1:=by grind
  have H:=homog4 n y z
  rw [hz,hn,Semiring.mul_zero] at H
  unfold h1
  grind

theorem reduce2 {R:Type}[CommRing R](n:N5 R)(y z:R):
    eval5 n z=l2 n y+m2 n y*z+
      (n.n4*z^2+(n.n3-2*y*n.n4)*z+(n.n2-2*y*n.n3+(4*y^2-1)*n.n4))*
       (z^2+2*y*z+1):=by
  unfold eval5 l2 m2
  grind

theorem elim2 {R:Type}[CommRing R](n:N5 R)(y z:R)(hd:z^2+2*y*z+1=0)
    (hn:eval5 n z=0):h2 n y=0:=by
  have H:=reduce2 n y z
  rw [hd,hn] at H
  simp only [Semiring.mul_zero,Semiring.add_zero] at H
  have Heq:h2 n y=(m2 n y)^2*(z^2+2*y*z+1)-
      (m2 n y*z+2*y*m2 n y-l2 n y)*(l2 n y+m2 n y*z):=by
    unfold h2
    grind
  rw [Heq,hd,←H]
  simp only [Semiring.mul_zero]
  grind

theorem reduce3 {R:Type}[CommRing R](n:N5 R)(y z:R):
    (2+y)^2*eval5 n z=l3 n y+m3 n y*z+
      (n.n4*((2+y)*z^2-(2-y))+(2+y)*n.n3*z+(2+y)*n.n2)*
       ((2+y)*z^2+2-y):=by
  unfold eval5 l3 m3
  grind

theorem elim3 {R:Type}[CommRing R](n:N5 R)(y z:R)(hd:(2+y)*z^2+2-y=0)
    (hn:eval5 n z=0):h3 n y=0:=by
  have H:=reduce3 n y z
  rw [hd,hn] at H
  simp only [Semiring.mul_zero,Semiring.add_zero] at H
  have Heq:h3 n y=(m3 n y)^2*((2+y)*z^2+2-y)-
      (2+y)*(m3 n y*z-l3 n y)*(l3 n y+m3 n y*z):=by
    unfold h3
    grind
  rw [Heq,hd,←H]
  simp only [Semiring.mul_zero]
  grind

#print axioms norm3_identity
#print axioms norm3_zero
#print axioms coeffs_eval
#print axioms elim0
#print axioms homog4
#print axioms elim1
#print axioms reduce2
#print axioms elim2
#print axioms reduce3
#print axioms elim3
end RR1296D3StandaloneQuarticQuarticNormCore

namespace RR1296D3StandaloneQuarticTripleNorm
open Lean.Grind RR1296D3StandaloneQuarticQuarticNormCore

structure T where
  a:Int
  b:Int
  c:Int

def C (x:Int):T:=⟨x,0,0⟩
def U:T:=⟨0,1,0⟩
def U2:T:=⟨0,0,1⟩
def plus (x y:T):T:=⟨x.a+y.a,x.b+y.b,x.c+y.c⟩
def minus (x y:T):T:=⟨x.a-y.a,x.b-y.b,x.c-y.c⟩
def neg (x:T):T:=⟨-x.a,-x.b,-x.c⟩
def times (x y:T):T:=
  ⟨x.a*y.a+2*(x.b*y.c+x.c*y.b),
    x.a*y.b+x.b*y.a+2*x.c*y.c,
    x.a*y.c+x.b*y.b+x.c*y.a⟩
def power (x:T):Nat→T
 |0=>C 1
 |n+1=>times (power x n) x
instance : Add T:=⟨plus⟩
instance : Sub T:=⟨minus⟩
instance : Neg T:=⟨neg⟩
instance : Mul T:=⟨times⟩
instance : Pow T Nat:=⟨power⟩

def castI (R:Type)[CommRing R](x:Int):R:=@IntCast.intCast R Lean.Grind.Ring.intCast x
def value {R:Type}[CommRing R](u:R)(x:T):R:=
  castI R x.a+castI R x.b*u+castI R x.c*u^2

theorem value_C {R:Type}[CommRing R](u:R)(x:Int):
    value u (C x)=castI R x:=by
  simp only [value,C,castI,Ring.intCast_zero]
  grind
theorem value_U {R:Type}[CommRing R](u:R):value u U=u:=by
  simp only [value,U,castI,Ring.intCast_zero,Ring.intCast_one]
  grind
theorem value_U2 {R:Type}[CommRing R](u:R):value u U2=u^2:=by
  simp only [value,U2,castI,Ring.intCast_zero,Ring.intCast_one]
  grind
theorem value_add {R:Type}[CommRing R](u:R)(x y:T):
    value u (x+y)=value u x+value u y:=by
  change value u (plus x y)=_
  simp only [value,plus,castI,Ring.intCast_add]
  grind
theorem value_sub {R:Type}[CommRing R](u:R)(x y:T):
    value u (x-y)=value u x-value u y:=by
  change value u (minus x y)=_
  simp only [value,minus,castI,Ring.intCast_sub]
  grind
theorem value_neg {R:Type}[CommRing R](u:R)(x:T):
    value u (-x)= -value u x:=by
  change value u (neg x)=_
  simp only [value,neg,castI,Ring.intCast_neg]
  grind

theorem value_mul {R:Type}[CommRing R](u:R)(hu:u^3=2)(x y:T):
    value u (x*y)=value u x*value u y:=by
  have c2:@IntCast.intCast R Ring.intCast (2:Int)=(2:R):=Ring.intCast_ofNat 2
  change value u (times x y)=_
  simp only [value,times,castI,Ring.intCast_add,Ring.intCast_mul,c2]
  grind

theorem value_pow {R:Type}[CommRing R](u:R)(hu:u^3=2)(x:T)(n:Nat):
    value u (x^n)=value u x^n:=by
  induction n with
  |zero=>
    change value u (C 1)=_
    rw [value_C,Semiring.pow_zero]
    exact Ring.intCast_one
  |succ n ih=>
    change value u (x^n*x)=_
    rw [value_mul u hu,ih,Semiring.pow_succ]

def coeffT (a b0 c0 c1:T):N5 T where
  n0:=c0^3
  n1:=C 3*c0^2*c1+b0^3-C 3*a*b0*c0
  n2:=C 3*c0*c1^2+C 6*b0^2+a^3-C 3*a*(b0*c1+C 2*c0)
  n3:=c1^3+C 12*b0-C 6*a*c1
  n4:=C 8

def mapN {R:Type}[CommRing R](u:R)(n:N5 T):N5 R :=
  ⟨value u n.n0,value u n.n1,value u n.n2,value u n.n3,value u n.n4⟩

theorem coeffT_value {R:Type}[CommRing R](u:R)(hu:u^3=2)(a b0 c0 c1:T):
    mapN u (coeffT a b0 c0 c1)=coeffs (value u a) (value u b0) (value u c0) (value u c1):=by
  have c2:castI R 2=(2:R):=Ring.intCast_ofNat 2
  have c3:castI R 3=(3:R):=Ring.intCast_ofNat 3
  have c6:castI R 6=(6:R):=Ring.intCast_ofNat 6
  have c8:castI R 8=(8:R):=Ring.intCast_ofNat 8
  have c12:castI R 12=(12:R):=Ring.intCast_ofNat 12
  simp only [mapN,coeffT,coeffs,value_add,value_sub,value_mul u hu,value_pow u hu,
    value_C,c2,c3,c6,c8,c12]

def h0T (n:N5 T)(y:T):T := n.n0+n.n1*(-y)+n.n2*(-y)^2+n.n3*(-y)^3+n.n4*(-y)^4
def h1T (n:N5 T)(y:T):T := n.n0*y^4-n.n1*y^3+n.n2*y^2-n.n3*y+n.n4
def l2T (n:N5 T)(y:T):T := n.n0-n.n2+C 2*y*n.n3+(C 1-C 4*y^2)*n.n4
def m2T (n:N5 T)(y:T):T := n.n1-C 2*y*n.n2+(C 4*y^2-C 1)*n.n3+(C 4*y-C 8*y^3)*n.n4
def h2T (n:N5 T)(y:T):T := (l2T n y)^2-C 2*y*l2T n y*m2T n y+(m2T n y)^2
def l3T (n:N5 T)(y:T):T :=
  (C 2+y)^2*n.n0-(C 2+y)*(C 2-y)*n.n2+(C 2-y)^2*n.n4
def m3T (n:N5 T)(y:T):T :=
  (C 2+y)^2*n.n1-(C 2+y)*(C 2-y)*n.n3
def h3T (n:N5 T)(y:T):T := (C 2+y)*(l3T n y)^2+(C 2-y)*(m3T n y)^2

def hT (n:N5 T)(y:T)(j:Nat):T :=
  match j with
  |0=>h0T n y
  |1=>h1T n y
  |2=>h2T n y
  |3=>h3T n y
  |_=>C 0
def hR {R:Type}[CommRing R](n:N5 R)(y:R)(j:Nat):R :=
  match j with
  |0=>h0 n y
  |1=>h1 n y
  |2=>h2 n y
  |3=>h3 n y
  |_=>0

theorem hT_value {R:Type}[CommRing R](u:R)(hu:u^3=2)(n:N5 T)(y:T)(j:Nat)(hj:j<4):
    value u (hT n y j)=hR (mapN u n) (value u y) j:=by
  have c1:castI R 1=(1:R):=Ring.intCast_one
  have c2:castI R 2=(2:R):=Ring.intCast_ofNat 2
  have c4:castI R 4=(4:R):=Ring.intCast_ofNat 4
  have c8:castI R 8=(8:R):=Ring.intCast_ofNat 8
  have J:j=0∨j=1∨j=2∨j=3:=by omega
  rcases J with J|J|J|J <;> subst j <;>
    simp only [hT,hR,h0T,h1T,h2T,h3T,l2T,m2T,l3T,m3T,
      h0,h1,h2,h3,l2,m2,l3,m3,eval5,mapN,
      value_add,value_sub,value_neg,value_mul u hu,value_pow u hu,value_C,c1,c2,c4,c8]

def nT (m:Int):N5 T:=
  coeffT (C 4+C 2*U+U2) (C m*(C 2+C 2*U+U2)) U2 (C (2*m)*(U+U2))

def hActual (m y:Int)(j:Nat):T:=hT (nT m) (C y) j

theorem nT_value {R:Type}[CommRing R](u:R)(hu:u^3=2)(m:Int):
    mapN u (nT m)=coeffs
      (4+2*u+u^2) (castI R m*(2+2*u+u^2)) (u^2) (2*castI R m*(u+u^2)):=by
  have c2:castI R 2=(2:R):=Ring.intCast_ofNat 2
  have c4:castI R 4=(4:R):=Ring.intCast_ofNat 4
  have hcm:castI R (2*m)=2*castI R m:=by
    calc
      castI R (2*m)=castI R 2*castI R m:=Ring.intCast_mul 2 m
      _=2*castI R m:=by rw [c2]
  simp only [nT,coeffT_value u hu,value_add,value_mul u hu,value_C,value_U,value_U2,c2,c4,hcm]

theorem hActual_value {R:Type}[CommRing R](u:R)(hu:u^3=2)(m y:Int)(j:Nat)(hj:j<4):
    value u (hActual m y j)=
      hR (coeffs (4+2*u+u^2) (castI R m*(2+2*u+u^2)) (u^2)
        (2*castI R m*(u+u^2))) (castI R y) j:=by
  rw [hActual,hT_value u hu _ _ _ hj,nT_value u hu,value_C]

def scalarNorm (x:T):Int:=norm3 x.a x.b x.c 2

theorem scalarNorm_value {R:Type}[CommRing R](x:T)(u:R)(hu:u^3=2)
    (h:value u x=0):castI R (scalarNorm x)=0:=by
  have c2:@IntCast.intCast R Ring.intCast (2:Int)=(2:R):=Ring.intCast_ofNat 2
  have c3:@IntCast.intCast R Ring.intCast (3:Int)=(3:R):=Ring.intCast_ofNat 3
  have H:=norm3_zero (castI R x.a) (castI R x.b) (castI R x.c) u 2 hu h
  simp only [scalarNorm,norm3,castI,Ring.intCast_add,Ring.intCast_sub,
    Ring.intCast_mul,Ring.intCast_pow,c2,c3] at H ⊢
  exact H

#print axioms value_add
#print axioms value_sub
#print axioms value_neg
#print axioms value_mul
#print axioms value_pow
#print axioms coeffT_value
#print axioms hT_value
#print axioms nT_value
#print axioms hActual_value
#print axioms scalarNorm_value
end RR1296D3StandaloneQuarticTripleNorm

namespace RR1296D3StandaloneQuarticQuarticGridNorm
open RR1296D3StandaloneQuarticGuardGridCore RR1296D3StandaloneQuarticTripleNorm
open RR1296D3StandaloneQuarticQuarticNormCore

def EqMod (p:Int)(x y:T):Prop :=
  x.a%p=y.a%p ∧ x.b%p=y.b%p ∧ x.c%p=y.c%p

theorem eqMod_refl (p:Int)(x:T):EqMod p x x:=⟨rfl,rfl,rfl⟩
theorem eqMod_C (p a b:Int)(h:a%p=b%p):EqMod p (C a) (C b):=⟨h,rfl,rfl⟩

theorem eqMod_add (p:Int)(a b c d:T)(h:EqMod p a b)(H:EqMod p c d):
    EqMod p (a+c) (b+d):=by
  obtain ⟨h0,h1,h2⟩:=h
  obtain ⟨H0,H1,H2⟩:=H
  change EqMod p (plus a c) (plus b d)
  unfold EqMod plus
  exact ⟨add_mod_congr _ _ _ _ _ h0 H0,add_mod_congr _ _ _ _ _ h1 H1,
    add_mod_congr _ _ _ _ _ h2 H2⟩

theorem eqMod_sub (p:Int)(a b c d:T)(h:EqMod p a b)(H:EqMod p c d):
    EqMod p (a-c) (b-d):=by
  obtain ⟨h0,h1,h2⟩:=h
  obtain ⟨H0,H1,H2⟩:=H
  change EqMod p (minus a c) (minus b d)
  unfold EqMod minus
  exact ⟨sub_mod_congr _ _ _ _ _ h0 H0,sub_mod_congr _ _ _ _ _ h1 H1,
    sub_mod_congr _ _ _ _ _ h2 H2⟩

theorem eqMod_neg (p:Int)(a b:T)(h:EqMod p a b):
    EqMod p (-a) (-b):=by
  obtain ⟨h0,h1,h2⟩:=h
  change EqMod p (neg a) (neg b)
  unfold EqMod neg
  refine ⟨?_,?_,?_⟩
  · simpa using sub_mod_congr 0 0 _ _ p rfl h0
  · simpa using sub_mod_congr 0 0 _ _ p rfl h1
  · simpa using sub_mod_congr 0 0 _ _ p rfl h2

theorem eqMod_mul (p:Int)(a b c d:T)(h:EqMod p a b)(H:EqMod p c d):
    EqMod p (a*c) (b*d):=by
  obtain ⟨h0,h1,h2⟩:=h
  obtain ⟨H0,H1,H2⟩:=H
  change EqMod p (times a c) (times b d)
  unfold EqMod times
  refine ⟨?_,?_,?_⟩ <;>
    repeat' first
    | rfl
    | apply add_mod_congr
    | apply mul_mod_congr
    | assumption

theorem eqMod_pow (p:Int)(a b:T)(h:EqMod p a b)(n:Nat):
    EqMod p (a^n) (b^n):=by
  induction n with
  |zero=>exact eqMod_refl _ _
  |succ n ih=>
    change EqMod p (a^n*a) (b^n*b)
    exact eqMod_mul _ _ _ _ _ ih h

theorem hT_congr (n:N5 T)(p:Int)(a b:T)(h:EqMod p a b)
    (j:Nat)(hj:j<4):EqMod p (hT n a j) (hT n b j):=by
  have J:j=0∨j=1∨j=2∨j=3:=by omega
  rcases J with J|J|J|J <;> subst j <;>
    simp only [hT,h0T,h1T,h2T,h3T,l2T,m2T,l3T,m3T] <;>
    repeat' first
    | exact h
    | apply eqMod_refl
    | apply eqMod_add
    | apply eqMod_sub
    | apply eqMod_neg
    | apply eqMod_mul
    | apply eqMod_pow

theorem int_pow_congr (p a b:Int)(h:a%p=b%p)(n:Nat):a^n%p=b^n%p:=by
  induction n with
  |zero=>simp
  |succ n ih=>rw [Int.pow_succ,Int.pow_succ];exact mul_mod_congr _ _ _ _ _ ih h

theorem int_neg_congr (p a b:Int)(h:a%p=b%p):(-a)%p=(-b)%p:=by
  simpa using sub_mod_congr 0 0 a b p rfl h

theorem scalarNorm_congr (p:Int)(a b:T)(h:EqMod p a b):
    scalarNorm a%p=scalarNorm b%p:=by
  obtain ⟨h0,h1,h2⟩:=h
  unfold scalarNorm norm3
  repeat' first
  | rfl
  | apply add_mod_congr
  | apply sub_mod_congr
  | apply mul_mod_congr
  | apply int_pow_congr
  | apply int_neg_congr
  | assumption

def expected (m:Int)(j:Nat):Int :=
  if m=1 then
    match j with |0=>32953 |1=>24648 |2=>28274 |3=>85951 |_=>0
  else
    match j with |0=>18870 |1=>15139 |2=>19152 |3=>85951 |_=>0

set_option maxHeartbeats 2000000 in
theorem seed_norm_exact (m:Int)(hm:m=1∨m= -1)(j:Nat)(hj:j<4):
    scalarNorm (hActual m (seed j) j)%100049=expected m j ∧
      expected m j≠0:=by
  have J:j=0∨j=1∨j=2∨j=3:=by omega
  rcases hm with H|H <;> subst m <;>
    rcases J with J|J|J|J <;> subst j <;> decide

theorem grid_norm_exact (m:Int)(hm:m=1∨m= -1)(t:Nat→Int)(j:Nat)(hj:j<4):
    scalarNorm (hActual m (RR1296D3StandaloneQuarticYGridCore.y t j) j)%100049=expected m j:=by
  have hy:RR1296D3StandaloneQuarticYGridCore.y t j%100049=seed j%100049:=RR1296D3StandaloneQuarticYGridCore.y_sample t j
  have H:=hT_congr (nT m) 100049 _ _ (eqMod_C _ _ _ hy) j hj
  exact (scalarNorm_congr _ _ _ H).trans (seed_norm_exact m hm j hj).1

theorem grid_norm_nonzero (m:Int)(hm:m=1∨m= -1)(t:Nat→Int)(j:Nat)(hj:j<4):
    scalarNorm (hActual m (RR1296D3StandaloneQuarticYGridCore.y t j) j)≠0:=by
  intro h
  have H:=grid_norm_exact m hm t j hj
  rw [h] at H
  simp at H
  exact (seed_norm_exact m hm j hj).2 H.symm

#print axioms eqMod_refl
#print axioms eqMod_C
#print axioms eqMod_add
#print axioms eqMod_sub
#print axioms eqMod_neg
#print axioms eqMod_mul
#print axioms eqMod_pow
#print axioms hT_congr
#print axioms int_pow_congr
#print axioms scalarNorm_congr
#print axioms seed_norm_exact
#print axioms grid_norm_exact
#print axioms grid_norm_nonzero
end RR1296D3StandaloneQuarticQuarticGridNorm

namespace RR1296D3StandaloneQuarticEliminationRing
open Lean.Grind

def d {R:Type}[CommRing R](y:Nat→R)(j:Nat)(s:R):R :=
 let z:=s^3
 match j with
 |0=>z+y 0
 |1=>y 1*z+1
 |2=>z^2+2*y 2*z+1
 |3=>(2+y 3)*z^2+(2-y 3)
 |_=>0

def derivative {R:Type}[CommRing R](y:Nat→R)(j:Nat)(s:R):R :=
 match j with
 |0=>3*s^2
 |1=>3*y 1*s^2
 |2=>6*s^2*(s^3+y 2)
 |3=>6*(2+y 3)*s^5
 |_=>0

def branch {R:Type}[CommRing R](s:R):R:=s^6-1

-- Exactly the established 14 pair/branch/derivative certificate order.
def leftIndex : Nat→Nat
 |0=>0 |1=>0 |2=>0 |3=>0 |4=>0
 |5=>1 |6=>1 |7=>1 |8=>1
 |9=>2 |10=>2 |11=>2
 |12=>3 |13=>3 |_=>0
def rightIndex : Nat→Nat
 |0=>0 |1=>0 |2=>1 |3=>2 |4=>3
 |5=>1 |6=>1 |7=>2 |8=>3
 |9=>2 |10=>2 |11=>3
 |12=>3 |13=>3 |_=>0
def kind : Nat→Nat
 |0=>2 |1=>1 |2=>0 |3=>0 |4=>0
 |5=>2 |6=>1 |7=>0 |8=>0
 |9=>2 |10=>1 |11=>0
 |12=>2 |13=>1 |_=>0

def left {R:Type}[CommRing R](y:Nat→R)(i:Nat)(s:R):R :=
 d y (leftIndex i) s
def right {R:Type}[CommRing R](y:Nat→R)(i:Nat)(s:R):R :=
 if kind i=0 then d y (rightIndex i) s
 else if kind i=1 then derivative y (rightIndex i) s
 else branch s

def ec {R:Type}[CommRing R](y:Nat→R)(i:Nat):R :=
 match i with
 |0=>y 0^2-1
 |1=>3*y 0
 |2=>1-y 0*y 1
 |3=>y 0^2-2*y 2*y 0+1
 |4=>(2+y 3)*y 0^2+2-y 3
 |5=>1-y 1^2
 |6=>3
 |7=>1-2*y 1*y 2+y 1^2
 |8=>(2+y 3)+(2-y 3)*y 1^2
 |9=>4*(1-y 2^2)
 |10=>36*(1-y 2^2)
 |11=>4*(y 2^2*(4-y 3^2)+y 3^2)
 |12=>4
 |13=>6*(2-y 3)
 |_=>0

def h9 {R:Type}[CommRing R](y:Nat→R)(s:R):R :=
 (-2*y 2)*s^3 + 2*(-2*y 2)*y 2 + 2
def h10 {R:Type}[CommRing R](y:Nat→R)(s:R):R :=
 (6*y 2)*s^3 + 2*(6*y 2)*y 2-6
def h11 {R:Type}[CommRing R](y:Nat→R)(s:R):R :=
 (-2*(2+y 3)*y 2)*s^3 + 2*(-2*(2+y 3)*y 2)*y 2+2*y 3

def A {R:Type}[CommRing R](y:Nat→R)(i:Nat)(s:R):R :=
 let z:=s^3
 match i with
 |0=>y 0-z
 |1=>3
 |2=> -y 1
 |3=> -(z+2*y 2-y 0)
 |4=> -(2+y 3)*(z-y 0)
 |5=> -(y 1*z-1)
 |6=>3
 |7=> -(y 1*z+2*y 1*y 2-1)
 |8=> -(2+y 3)*(y 1*z-1)
 |9=>(-2*y 2)^2+h9 y s
 |10=>(6*y 2)^2-6*h10 y s
 |11=>(-2*(2+y 3)*y 2)^2+(2+y 3)*h11 y s
 |12=>1
 |13=>6
 |_=>0

def B {R:Type}[CommRing R](y:Nat→R)(i:Nat)(s:R):R :=
 match i with
 |0=>1
 |1=> -s
 |2=>1
 |3=>1
 |4=>1
 |5=>y 1^2
 |6=> -s
 |7=>y 1^2
 |8=>y 1^2
 |9=> -h9 y s
 |10=>s*h10 y s
 |11=> -h11 y s
 |12=> -(2+y 3)
 |13=> -s
 |_=>0

/-- Literal integral elimination identities for all 14 real support cases.
All symbols y and s arbitrary in any commutative ring. -/
theorem syzygy {R:Type}[CommRing R](y:Nat→R)(i:Nat)(hi:i<14)(s:R):
    ec y i=A y i s * left y i s+B y i s * right y i s:=by
  have H:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12∨i=13:=by omega
  rcases H with H|H|H|H|H|H|H|H|H|H|H|H|H|H <;> subst i <;>
    simp [ec,A,B,left,right,leftIndex,rightIndex,kind,d,derivative,branch,h9,h10,h11] <;> grind

theorem no_common_zero {R:Type}[CommRing R](y:Nat→R)(i:Nat)(hi:i<14)
    (hec:ec y i≠0)(s:R):
    ¬(left y i s=0 ∧ right y i s=0):=by
  intro ⟨hl,hr⟩
  apply hec
  rw [syzygy y i hi s,hl,hr]
  simp only [Semiring.mul_zero,Semiring.add_zero]

#print axioms syzygy
#print axioms no_common_zero
end RR1296D3StandaloneQuarticEliminationRing

namespace RR1296D3StandaloneQuarticCoreConvEval
open Lean.Grind
def eval {R:Type}[CommRing R](a:Nat→R)(x:R):Nat→R
 |0=>0
 |n+1=>eval a x n + a n*x^n

def conv {R:Type}[CommRing R](a b:Nat→R)(k:Nat):Nat→R
 |0=>0
 |n+1=>conv a b k n + if n≤k then a n*b (k-n) else 0

theorem eval_add {R:Type}[CommRing R](a b:Nat→R)(x:R)(n:Nat):
    eval (fun j=>a j+b j) x n=eval a x n+eval b x n:=by
  induction n with
  |zero=>simp [eval]; grind
  |succ n ih=>simp only [eval,ih]; grind

theorem eval_congr {R:Type}[CommRing R](a b:Nat→R)(h:∀ j,a j=b j)(x:R)(n:Nat):
    eval a x n=eval b x n:=by
  have H:a=b:=funext h
  rw [H]

theorem eval_delta {R:Type}[CommRing R](x:R)(n:Nat)(hn:0<n):
    eval (fun j=>if j=0 then 1 else 0) x n=1:=by
  induction n with
  |zero=>omega
  |succ n ih=>
    by_cases H:n=0
    · subst n
      simp [eval]
      grind
    · have Hn:0<n:=by omega
      simp only [eval,if_neg H,ih Hn]
      grind

-- Fixed evaluator product (all coefficients up to degree 12).
-- First test is genuine ring equality, not fixed numerical samples.
set_option maxHeartbeats 1000000 in
theorem eval_conv7 {R:Type}[CommRing R](a b:Nat→R)(x:R)
    (hb:∀ j,6<j→b j=0):
    eval (fun k=>conv a b k 7) x 13=eval a x 7*eval b x 7:=by
  simp only [eval,conv]
  simp (config := {decide := true}) [hb 7 (by decide),hb 8 (by decide),hb 9 (by decide),hb 10 (by decide),hb 11 (by decide),hb 12 (by decide)]
  grind

#print axioms eval_add
#print axioms eval_congr
#print axioms eval_delta
#print axioms eval_conv7
end RR1296D3StandaloneQuarticCoreConvEval


namespace RR1296D3StandaloneQuarticActualQuarticNorm
open Lean.Grind RR1296D3StandaloneQuarticQuarticNormCore RR1296D3StandaloneQuarticTripleNorm
open RR1296D3StandaloneQuarticQuarticGridNorm RR1296D3StandaloneQuarticCoreConvEval

/-- EXACT doubled fixed quartic coefficient source, including m²,m³.
m=+1 for original q6, -1 for q7. -/
def q2coeff {R:Type}[CommRing R](u m:R)(k:Nat):R :=
 match k with
 |0=>u^2
 |1=>m*(2+2*u+u^2)
 |2=>m^2*(4+2*u+u^2)
 |3=>2*m^3*(u+u^2)
 |4=>2
 |_=>0

def q2 {R:Type}[CommRing R](u m s:R):R :=
 2*s^4+2*m^3*(u+u^2)*s^3+m^2*(4+2*u+u^2)*s^2+
   m*(2+2*u+u^2)*s+u^2

theorem q2_eval {R:Type}[CommRing R](u m s:R):
    eval (q2coeff u m) s 5=q2 u m s:=by
  simp [eval,q2coeff,q2]
  grind

theorem q2_rearrange {R:Type}[CommRing R](u m s:R)
    (hm:m=1∨m= -1):
    q2 u m s=(u^2+2*m*(u+u^2)*s^3)+
      (m*(2+2*u+u^2)+2*s^3)*s+(4+2*u+u^2)*s^2:=by
  rcases hm with H|H <;> subst m <;> unfold q2 <;> grind

theorem q2_kills_N {R:Type}[CommRing R](u m s:R)(hm:m=1∨m= -1)
    (h:q2 u m s=0):
    eval5 (coeffs (4+2*u+u^2) (m*(2+2*u+u^2)) (u^2)
      (2*m*(u+u^2))) (s^3)=0:=by
  rw [q2_rearrange _ _ _ hm] at h
  rw [coeffs_eval]
  have H:=norm3_zero (u^2+2*m*(u+u^2)*s^3)
      (m*(2+2*u+u^2)+2*s^3) (4+2*u+u^2) s (s^3) rfl h
  simpa using H

/-- Four actual D_j branches; no division by y1 or (2+y3) required. -/
theorem D_kills_H {R:Type}[CommRing R](n:N5 R)(y:Nat→R)(j:Nat)(hj:j<4)(s:R)
    (hD:RR1296D3StandaloneQuarticEliminationRing.d y j s=0)(hN:eval5 n (s^3)=0):
    hR n (y j) j=0:=by
  have J:j=0∨j=1∨j=2∨j=3:=by omega
  rcases J with J|J|J|J <;> subst j
  · exact elim0 n _ (s^3) hD hN
  · exact elim1 n _ (s^3) hD hN
  · exact elim2 n _ (s^3) hD hN
  · have H:(2+y 3)*(s^3)^2+2-y 3=0:=by
      simp only [RR1296D3StandaloneQuarticEliminationRing.d] at hD
      grind
    exact elim3 n _ (s^3) H hN

/-- All actual quartic-U support pairs, every four-integer grid, every
possible root u³=2, every s, in every ring receiving Z injectively.
The proof uses only direct integer norms and no Kummer field injectivity. -/
theorem actual_quartic_grid_no_common {R:Type}[CommRing R]
    (hinj:Function.Injective (castI R))(u:R)(hu:u^3=2)
    (m:Int)(hm:m=1∨m= -1)(t:Nat→Int)(j:Nat)(hj:j<4)(s:R):
    ¬(RR1296D3StandaloneQuarticEliminationRing.d (fun k=>castI R (RR1296D3StandaloneQuarticYGridCore.y t k)) j s=0 ∧
       q2 u (castI R m) s=0):=by
  intro ⟨hD,hQ⟩
  have hmR:castI R m=1∨castI R m= -1:=by
    rcases hm with H|H
    · left; rw [H]; exact Ring.intCast_one
    · right; rw [H]; change @IntCast.intCast R Ring.intCast (-1:Int)=_
      simp only [Ring.intCast_neg,Ring.intCast_one]
  let n:=coeffs (4+2*u+u^2) (castI R m*(2+2*u+u^2)) (u^2)
      (2*castI R m*(u+u^2))
  have hn:eval5 n (s^3)=0:=q2_kills_N u _ s hmR hQ
  have hh:hR n (castI R (RR1296D3StandaloneQuarticYGridCore.y t j)) j=0:=
    D_kills_H n (fun k=>castI R (RR1296D3StandaloneQuarticYGridCore.y t k)) j hj s hD hn
  have hv:value u (hActual m (RR1296D3StandaloneQuarticYGridCore.y t j) j)=0:=
    (hActual_value u hu m _ j hj).trans hh
  have hnz:=scalarNorm_value _ u hu hv
  have hz:scalarNorm (hActual m (RR1296D3StandaloneQuarticYGridCore.y t j) j)=0:=
    hinj (hnz.trans Ring.intCast_zero.symm)
  exact grid_norm_nonzero m hm t j hj hz

theorem actual_q2_coeff_grid_no_common {R:Type}[CommRing R]
    (hinj:Function.Injective (castI R))(u:R)(hu:u^3=2)
    (m:Int)(hm:m=1∨m= -1)(t:Nat→Int)(j:Nat)(hj:j<4)(s:R):
    ¬(RR1296D3StandaloneQuarticEliminationRing.d (fun k=>castI R (RR1296D3StandaloneQuarticYGridCore.y t k)) j s=0 ∧
       eval (q2coeff u (castI R m)) s 5=0):=by
  rw [q2_eval]
  exact actual_quartic_grid_no_common hinj u hu m hm t j hj s

#print axioms q2_eval
#print axioms q2_rearrange
#print axioms q2_kills_N
#print axioms D_kills_H
#print axioms actual_quartic_grid_no_common
#print axioms actual_q2_coeff_grid_no_common
end RR1296D3StandaloneQuarticActualQuarticNorm
