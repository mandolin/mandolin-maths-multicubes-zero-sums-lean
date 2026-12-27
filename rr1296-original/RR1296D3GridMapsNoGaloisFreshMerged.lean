import Lean.Elab.Tactic
open Lean.Grind
namespace RR1296D3EigenCore
variable {R I G : Type} [Field R]
def rel (v c : I → R) : List I → R
 | [] => 0
 | i :: l => c i * v i + rel v c l

theorem mul_cancel_zero (a b : R) (ha : a ≠ 0) (h : a*b=0) : b=0 := by
 have hi := Field.mul_inv_cancel ha
 calc
  b = (a*a⁻¹)*b := by rw [hi]; grind
  _ = (a*b)*a⁻¹ := by grind
  _ = 0 := by rw [h]; grind

end RR1296D3EigenCore

namespace RR1296D3FiveCharacterCore
open Lean.Grind RR1296D3EigenCore
variable {R : Type} [Field R]
structure FixedField (P : R→Prop) : Prop where
 one : P 1
 mul : ∀ a b,P a→P b→P (a*b)
 sub : ∀ a b,P a→P b→P (a-b)
 inv : ∀ a,P a→P a⁻¹

theorem fixed_pow (P:R→Prop)(hP:FixedField P)(x:R)(hx:P x)(n:Nat) : P (x^n) := by
 induction n with
 | zero => rw [Semiring.pow_zero]; exact hP.one
 | succ n ih =>
   rw [show n+1=n+1 from rfl,Semiring.pow_add]
   apply hP.mul _ _ ih
   have he : x^1=x := by grind
   rwa [he]
end RR1296D3FiveCharacterCore

namespace RR1296D3IntegralInjectionCore
open Lean.Grind RR1296D3EigenCore RR1296D3FiveCharacterCore
variable {R:Type} [Field R]
def ci (n:Int) : R := @IntCast.intCast R Ring.intCast n

theorem fixed_add (P:R→Prop)(hP:FixedField P)(a b:R)(ha:P a)(hb:P b) : P (a+b) := by
 have hz := hP.sub 1 1 hP.one hP.one
 have h0 : (1:R)-1=0 := by grind
 rw [h0] at hz
 have hb' := hP.sub 0 b hz hb
 have H := hP.sub a (0-b) ha hb'
 have he : a-(0-b)=a+b := by grind
 rwa [he] at H
end RR1296D3IntegralInjectionCore

namespace RR1296D3FractionCore
open Lean.Grind RR1296D3EigenCore RR1296D3FiveCharacterCore RR1296D3IntegralInjectionCore
variable {R:Type}[Field R]
def RatPred (x:R):Prop := ∃ a b:Int,b≠0∧x*ci b=ci a

theorem ci_zero : (ci (0:Int):R)=0:=Ring.intCast_zero
theorem ci_one : (ci (1:Int):R)=1:=Ring.intCast_ofNat 1
theorem ci_nonzero (hcast:Function.Injective (ci (R:=R)))(n:Int)(hn:n≠0):(ci n:R)≠0:=by
 intro H
 exact hn (hcast (H.trans ci_zero.symm))
theorem rat_int (n:Int):RatPred (ci n:R):=by
 refine ⟨n,1,by decide,?_⟩
 rw [ci_one]
 grind
theorem rat_field (hcast:Function.Injective (ci (R:=R))):FixedField (RatPred (R:=R)):=by
 constructor
 · rw [←ci_one];exact rat_int 1
 · intro x y hx hy
   obtain ⟨a,b,hb,hx⟩:=hx
   obtain ⟨c,d,hd,hy⟩:=hy
   refine ⟨a*c,b*d,Int.mul_ne_zero hb hd,?_⟩
   have hm (u v:Int):(ci (u*v):R)=ci u*ci v:=Ring.intCast_mul u v
   rw [hm,hm]
   grind
 · intro x y hx hy
   obtain ⟨a,b,hb,hx⟩:=hx
   obtain ⟨c,d,hd,hy⟩:=hy
   refine ⟨a*d-c*b,b*d,Int.mul_ne_zero hb hd,?_⟩
   have hm (u v:Int):(ci (u*v):R)=ci u*ci v:=Ring.intCast_mul u v
   have hs (u v:Int):(ci (u-v):R)=ci u-ci v:=Ring.intCast_sub u v
   rw [hm,hs,hm,hm]
   grind
 · intro x hx
   obtain ⟨a,b,hb,hx⟩:=hx
   by_cases ha:a=0
   · rw [ha,ci_zero] at hx
     have hx0:x=0:=mul_cancel_zero (ci b) x (ci_nonzero hcast b hb) (by simpa only [CommRing.mul_comm] using hx)
     rw [hx0]
     have H:(0:R)⁻¹=0:=by grind
     rw [H,←ci_zero]
     exact rat_int 0
   · refine ⟨b,a,ha,?_⟩
     have hx0:x≠0:=by
       intro h
       rw [h] at hx
       exact ci_nonzero hcast a ha (by grind)
     have hh:=Field.mul_inv_cancel hx0
     calc
      _=x⁻¹*(x*ci b):=by rw [hx]
      _=(x*x⁻¹)*ci b:=by grind
      _=_:=by rw [hh];grind

theorem rat_clear_power (hcast:Function.Injective (ci (R:=R)))(x:R)(s:Int)(n m:Nat)
 (hx:RatPred x)(h:x^n=(ci s)^m):
 ∃ a b:Int,b≠0 ∧ a^n=s^m*b^n:=by
 obtain ⟨a,b,hb,hx⟩:=hx
 refine ⟨a,b,hb,?_⟩
 have H:=congrArg (fun t:R=>t^n) hx
 rw [CommSemiring.mul_pow,h] at H
 have hp (a:Int)(n:Nat):(ci (a^n):R)=(ci a)^n:=Ring.intCast_pow a n
 have hm (a b:Int):(ci (a*b):R)=ci a*ci b:=Ring.intCast_mul a b
 apply hcast
 rw [hp,hm,hp,hp]
 exact H.symm

theorem int_sq_pos (b:Int)(hb:b≠0):0<b^2:=by
 by_cases hp:0<b
 · exact Int.pow_pos hp
 · have H:0< -b:=by omega
   have hh:=Int.pow_pos (m:=2) H
   have he:(-b)^2=b^2:=by grind
   rwa [he] at hh
theorem int_sq_nonneg (b:Int):0≤b^2:=by
 by_cases hb:b=0
 · subst b;decide
 · exact Int.le_of_lt (int_sq_pos b hb)
theorem rat_no_negative_square (hcast:Function.Injective (ci (R:=R)))(x:R)(s:Int)
 (hs:s<0)(hx:RatPred x):x^2≠ci s:=by
 intro h
 have hh:x^2=(ci s)^1:=by grind
 obtain ⟨a,b,hb,he⟩:=rat_clear_power hcast x s 2 1 hx hh
 have H1:=int_sq_nonneg a
 have H2:=int_sq_pos b hb
 have H3:=Int.mul_neg_of_neg_of_pos hs H2
 have H4:s^1=s:=by grind
 rw [H4] at he
 omega






end RR1296D3FractionCore

namespace RR1296D3QuadraticStepCore
open Lean.Grind RR1296D3EigenCore RR1296D3FiveCharacterCore RR1296D3IntegralInjectionCore
open RR1296D3FractionCore
variable {R:Type}[Field R]
def Eval2 (i a b:R):R:=a+b*i
def Span2 (P:R→Prop)(i y:R):Prop:=∃ a b:R,P a∧P b∧y=Eval2 i a b

theorem base_zero (P:R→Prop)(hP:FixedField P):P 0:=by
 have H:=hP.sub 1 1 hP.one hP.one
 have E:(1:R)-1=0:=by grind
 rwa [E] at H
theorem base_neg (P:R→Prop)(hP:FixedField P)(a:R)(ha:P a):P (-a):=by
 have H:=hP.sub 0 a (base_zero P hP) ha
 have E:(0:R)-a= -a:=by grind
 rwa [E] at H
theorem span2_base (P:R→Prop)(hP:FixedField P)(i y:R)(hy:P y):Span2 P i y:=by
 refine ⟨y,0,hy,base_zero P hP,?_⟩
 unfold Eval2
 grind
theorem span2_root (P:R→Prop)(hP:FixedField P)(i:R):Span2 P i i:=by
 refine ⟨0,1,base_zero P hP,hP.one,?_⟩
 unfold Eval2
 grind

theorem relation2 (P:R→Prop)(hP:FixedField P)(i r:R)(hi:i^2=r)
 (hn:∀ x,P x→x^2≠r)(a b:R)(ha:P a)(hb:P b)(H:Eval2 i a b=0):
 a=0∧b=0:=by
 unfold Eval2 at H
 by_cases hb0:b=0
 · exact ⟨by grind,hb0⟩
 · have hh:=Field.mul_inv_cancel hb0
   have H1:i=(-a)*b⁻¹:=by
     calc
      _=i*(b*b⁻¹):=by rw [hh];grind
      _=(b*i)*b⁻¹:=by grind
      _=(-a)*b⁻¹:=by
        have H0:b*i= -a:=by grind
        rw [H0]
   have hp:P i:=H1.symm ▸ hP.mul _ _ (base_neg P hP a ha) (hP.inv _ hb)
   exact False.elim (hn i hp hi)

theorem coeff2_unique (P:R→Prop)(hP:FixedField P)(i r:R)(hi:i^2=r)
 (hn:∀ x,P x→x^2≠r)(a b c d:R)(ha:P a)(hb:P b)(hc:P c)(hd:P d)
 (h:Eval2 i a b=Eval2 i c d):a=c∧b=d:=by
 have H:Eval2 i (a-c) (b-d)=0:=by unfold Eval2 at *;grind
 have hh:=relation2 P hP i r hi hn _ _ (hP.sub _ _ ha hc) (hP.sub _ _ hb hd) H
 grind
theorem span2_field (P:R→Prop)(hP:FixedField P)(i r:R)(hr:P r)(hi:i^2=r)
 (hn:∀ x,P x→x^2≠r):FixedField (Span2 P i):=by
 constructor
 · exact span2_base P hP i 1 hP.one
 · intro x y hx hy
   obtain ⟨a,b,ha,hb,hx⟩:=hx
   obtain ⟨c,d,hc,hd,hy⟩:=hy
   refine ⟨a*c+r*b*d,a*d+b*c,?_ ,?_,?_⟩
   · exact fixed_add P hP _ _ (hP.mul _ _ ha hc) (hP.mul _ _ (hP.mul _ _ hr hb) hd)
   · exact fixed_add P hP _ _ (hP.mul _ _ ha hd) (hP.mul _ _ hb hc)
   · rw [hx,hy]
     unfold Eval2
     grind
 · intro x y hx hy
   obtain ⟨a,b,ha,hb,hx⟩:=hx
   obtain ⟨c,d,hc,hd,hy⟩:=hy
   refine ⟨a-c,b-d,hP.sub _ _ ha hc,hP.sub _ _ hb hd,?_⟩
   rw [hx,hy]
   unfold Eval2
   grind
 · intro x hx
   by_cases hx0:x=0
   · rw [hx0];have H:(0:R)⁻¹=0:=by grind
     rw [H]
     exact span2_base P hP i 0 (base_zero P hP)
   obtain ⟨a,b,ha,hb,hx⟩:=hx
   let N:=a^2-r*b^2
   have hN:P N:=hP.sub _ _ (fixed_pow P hP a ha 2) (hP.mul _ _ hr (fixed_pow P hP b hb 2))
   have H:x*Eval2 i a (-b)=N:=by rw [hx];unfold Eval2 N;grind
   have hN0:N≠0:=by
     intro h
     have H0:=mul_cancel_zero x _ hx0 (H.trans h)
     have ha0:=relation2 P hP i r hi hn a (-b) ha (base_neg P hP b hb) H0
     have Hb:b=0:=by grind
     apply hx0
     rw [hx,ha0.1,Hb]
     unfold Eval2
     grind
   refine ⟨a*N⁻¹,(-b)*N⁻¹,hP.mul _ _ ha (hP.inv _ hN),hP.mul _ _ (base_neg P hP b hb) (hP.inv _ hN),?_⟩
   have H0:=Field.mul_inv_cancel hN0
   have H1:=Field.mul_inv_cancel hx0
   unfold Eval2 at *
   grind

theorem cube_norm2 (P:R→Prop)(hP:FixedField P)(i r:R)(hr:P r)(hi:i^2=r)
 (hn:∀ x,P x→x^2≠r)(x s:R)(hx:Span2 P i x)(hs:P s)(h:x^3=s):
 ∃ n:R,P n∧n^3=s^2:=by
 obtain ⟨a,b,ha,hb,hx⟩:=hx
 let A:=a^3+3*r*a*b^2
 let B:=3*a^2*b+r*b^3
 have h3:P (3:R):=by
   have H:=fixed_add P hP _ _ (fixed_add P hP 1 1 hP.one hP.one) hP.one
   have E:(1:R)+1+1=3:=by grind
   rwa [E] at H
 have hA:P A:=fixed_add P hP _ _ (fixed_pow P hP a ha 3)
   (hP.mul _ _ (hP.mul _ _ (hP.mul _ _ h3 hr) ha) (fixed_pow P hP b hb 2))
 have hB:P B:=fixed_add P hP _ _ (hP.mul _ _ (hP.mul _ _ h3 (fixed_pow P hP a ha 2)) hb)
   (hP.mul _ _ hr (fixed_pow P hP b hb 3))
 have H:Eval2 i A B=Eval2 i s 0:=by rw [hx] at h;unfold Eval2 A B at *;grind
 have hh:=coeff2_unique P hP i r hi hn A B s 0 hA hB hs (base_zero P hP) H
 have hconj:(Eval2 i a (-b))^3=s:=by
   have H0:(Eval2 i a (-b))^3=Eval2 i A (-B):=by unfold Eval2 A B;grind
   rw [H0,hh.1,hh.2]
   unfold Eval2
   grind
 refine ⟨a^2-r*b^2,hP.sub _ _ (fixed_pow P hP a ha 2) (hP.mul _ _ hr (fixed_pow P hP b hb 2)),?_⟩
 have H0:x*Eval2 i a (-b)=a^2-r*b^2:=by rw [hx];unfold Eval2;grind
 rw [←H0,CommSemiring.mul_pow,h,hconj]
 grind









end RR1296D3QuadraticStepCore

namespace RR1296D3PrimeOrderCore

def Prime (p:Nat):Prop := 1<p ∧ ∀ k:Nat,k∣p→k=1∨k=p

theorem prime_from_fin (p:Nat)(hp:1<p)
 (h:∀ k:Fin (p+1),p%k.val=0→k.val=1∨k.val=p) : Prime p := by
 refine ⟨hp,?_⟩
 intro k hk
 have H:=Nat.le_of_dvd (by omega : 0<p) hk
 exact h ⟨k,by omega⟩ (Nat.mod_eq_zero_of_dvd hk)

theorem prime_dvd_mul (p a b:Nat)(hp:Prime p)(h:p∣a*b):
 p∣a∨p∣b:=by
 obtain ⟨x,y,hx,hy,hxy⟩ := Nat.dvd_mul.mp h
 have hxP:x∣p:=⟨y,hxy.symm⟩
 rcases hp.2 x hxP with hx1|hxp
 · have hyP:y=p:=by rw [hx1,Nat.one_mul] at hxy; exact hxy
   exact Or.inr (by rwa [←hyP])
 · exact Or.inl (by rwa [←hxp])

def Order (p n k:Nat):Prop := ∃ c:Nat,n=p^k*c ∧ ¬p∣c

theorem order_exists (p n:Nat)(hp:1<p)(hn:0<n):∃ k,Order p n k:=by
 induction n using Nat.strongRecOn with
 | ind n ih =>
   by_cases h:p∣n
   · have H:=Nat.div_mul_cancel h
     have hq:0<n/p:=by
       apply Classical.byContradiction
       intro hz
       have he:n/p=0:=Nat.eq_zero_of_not_pos hz
       rw [he,Nat.zero_mul] at H
       omega
     obtain ⟨k,c,hc,hunit⟩:=ih (n/p) (Nat.div_lt_self hn hp) hq
     refine ⟨k+1,c,?_,hunit⟩
     rw [Nat.pow_succ]
     calc
      n = (n/p)*p := H.symm
      _ = p^k*c*p := by rw [hc]
      _ = _ := by ac_rfl
   · exact ⟨0,n,by simp,h⟩

theorem order_mul (p a b j k:Nat)(hp:Prime p)
 (ha:Order p a j)(hb:Order p b k):Order p (a*b) (j+k):=by
 obtain ⟨x,hx,hu⟩:=ha
 obtain ⟨y,hy,hv⟩:=hb
 refine ⟨x*y,?_,?_⟩
 · rw [hx,hy,Nat.pow_add]
   ac_rfl
 · intro h
   rcases prime_dvd_mul p x y hp h with h|h
   · exact hu h
   · exact hv h

theorem order_dvd (p n k:Nat)(h:Order p n k):p^k∣n:=by
 obtain ⟨c,hc,_⟩:=h
 exact ⟨c,hc⟩
theorem order_next (p n k:Nat)(hp:1<p)(h:Order p n k):¬ p^(k+1)∣n:=by
 obtain ⟨c,hc,hunit⟩:=h
 intro hd
 rw [hc,Nat.pow_succ] at hd
 exact hunit ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega : 0<p))).mp hd)

theorem order_from_dvd (p n k:Nat)(hp:1<p)(h:p^k∣n)(hn:¬p^(k+1)∣n):Order p n k:=by
 obtain ⟨c,hc⟩:=h
 refine ⟨c,hc,?_⟩
 intro hd
 apply hn
 rw [hc,Nat.pow_succ]
 exact (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega : 0<p))).mpr hd

theorem order_unique (p n j k:Nat)(hp:1<p)(hj:Order p n j)(hk:Order p n k):j=k:=by
 have step (a b:Nat)(ha:a<b):p^(a+1)∣p^b:=by
   have he:b=(a+1)+(b-(a+1)):=by omega
   have H:p^b=p^(a+1)*p^(b-(a+1)):= (congrArg (fun x:Nat=>p^x) he).trans (Nat.pow_add _ _ _)
   rw [H]
   exact Nat.dvd_mul_right _ _
 by_cases H:j<k
 · exact False.elim ((order_next p n j hp hj) (Nat.dvd_trans (step j k H) (order_dvd p n k hk)))
 by_cases H':k<j
 · exact False.elim ((order_next p n k hp hk) (Nat.dvd_trans (step k j H') (order_dvd p n j hj)))
 omega

theorem order_pow (p n k m:Nat)(hp:Prime p)(h:Order p n k):Order p (n^m) (k*m):=by
 induction m with
 | zero=>exact ⟨1,by simp,fun H=>by have E:=Nat.dvd_one.mp H; have hp1:=hp.1; omega⟩
 | succ m ih=>
   rw [Nat.pow_succ,Nat.mul_succ]
   exact order_mul p _ _ _ _ hp ih h

theorem int_order_from_mod (p:Nat)(z:Int)(k:Nat)(hp:1<p)
 (h:z%(Int.ofNat p)^k=0)(hn:z%(Int.ofNat p)^(k+1)≠0):Order p z.natAbs k:=by
 have h1: (Int.ofNat p)^k ∣ z := Int.dvd_iff_emod_eq_zero.mpr h
 have h2: ¬ (Int.ofNat p)^(k+1) ∣ z := fun H=>hn (Int.dvd_iff_emod_eq_zero.mp H)
 have hv: ((Int.ofNat p)^k).natAbs=p^k:=by rw [Int.natAbs_pow];rfl
 have hv2: ((Int.ofNat p)^(k+1)).natAbs=p^(k+1):=by rw [Int.natAbs_pow];rfl
 apply order_from_dvd p z.natAbs k hp
 · rw [←hv]
   exact Int.natAbs_dvd_natAbs.mpr h1
 · intro H
   rw [←hv2] at H
   exact h2 (Int.natAbs_dvd_natAbs.mp H)











end RR1296D3PrimeOrderCore

namespace RR1296D3FivePrimesCore
open RR1296D3PrimeOrderCore

theorem prime_by_trial (p B:Nat)(hp:1<p)(hbound:p<(B+1)*(B+1))
 (hsmall:∀ k:Fin (B+1),p%k.val=0→k.val=1∨k.val=p):Prime p:=by
 refine ⟨hp,?_⟩
 intro k hk
 obtain ⟨q,hq⟩:=hk
 have hqP:q∣p:=⟨k,by rw [Nat.mul_comm];exact hq⟩
 by_cases h:k≤B
 · exact hsmall ⟨k,by omega⟩ (Nat.mod_eq_zero_of_dvd ⟨q,hq⟩)
 by_cases h':q≤B
 · rcases hsmall ⟨q,by omega⟩ (Nat.mod_eq_zero_of_dvd hqP) with hq1|hqp
   · change q=1 at hq1
     have H:k=p:=by rw [hq1,Nat.mul_one] at hq; exact hq.symm
     exact Or.inr H
   · change q=p at hqp
     rw [hqp] at hq
     have H:p*1=p*k:=by rw [Nat.mul_one,Nat.mul_comm p k]; exact hq
     have H1:=Nat.mul_left_cancel (by omega : 0<p) H
     exact Or.inl H1.symm
 have H : (B+1)*(B+1)≤k*q:=Nat.mul_le_mul (by omega) (by omega)
 omega

theorem prime2 : Prime 2 := prime_by_trial 2 2 (by decide) (by decide) (by decide)
theorem prime43 : Prime 43 := prime_by_trial 43 6 (by decide) (by decide) (by decide)
theorem prime2287 : Prime 2287 := prime_by_trial 2287 47 (by decide) (by decide) (by decide)
theorem prime13 : Prime 13 := prime_by_trial 13 3 (by decide) (by decide) (by decide)
theorem prime17 : Prime 17 := prime_by_trial 17 4 (by decide) (by decide) (by decide)






end RR1296D3FivePrimesCore

namespace RR1296D3YGridCore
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











end RR1296D3YGridCore

namespace RR1296D3GridCubeClassCore
open RR1296D3PrimeOrderCore RR1296D3FivePrimesCore RR1296D3YGridCore
def pNat (k:Nat):Nat := (primeAt k).natAbs
def weight (k:Nat)(e:Fin 5→Fin 3):Nat :=
 exponent k 0*(e 0).val+exponent k 1*(e 1).val+exponent k 2*(e 2).val+
 exponent k 3*(e 3).val+exponent k 4*(e 4).val
def radProduct (t:Nat→Int)(e:Fin 5→Fin 3):Int :=
 (rad t 0)^(e 0).val*(rad t 1)^(e 1).val*(rad t 2)^(e 2).val*
 (rad t 3)^(e 3).val*(rad t 4)^(e 4).val

theorem grid_prime (k:Nat)(hk:k<5):Prime (pNat k):=by
 have H:k=0∨k=1∨k=2∨k=3∨k=4:=by omega
 rcases H with H|H|H|H|H <;> subst k
 · exact prime2
 · exact prime43
 · exact prime2287
 · exact prime13
 · exact prime17

theorem pNat_cast (k:Nat)(hk:k<5):Int.ofNat (pNat k)=primeAt k:=by
 have H:k=0∨k=1∨k=2∨k=3∨k=4:=by omega
 rcases H with H|H|H|H|H <;> subst k <;> rfl

theorem actual_rad_order (t:Nat→Int)(k j:Nat)(hk:k<5)(hj:j<5):
 Order (pNat k) (rad t j).natAbs (exponent k j):=by
 have H:=grid_level t k j hk hj
 have hp:1<pNat k:=(grid_prime k hk).1
 apply int_order_from_mod _ _ _ hp
 · rw [pNat_cast k hk]
   exact H.1
 · rw [pNat_cast k hk]
   exact H.2

theorem actual_product_order (t:Nat→Int)(k:Nat)(hk:k<5)(e:Fin 5→Fin 3):
 Order (pNat k) (radProduct t e).natAbs (weight k e):=by
 let hp:=grid_prime k hk
 have H0:=order_pow _ _ _ (e 0).val hp (actual_rad_order t k 0 hk (by decide))
 have H1:=order_pow _ _ _ (e 1).val hp (actual_rad_order t k 1 hk (by decide))
 have H2:=order_pow _ _ _ (e 2).val hp (actual_rad_order t k 2 hk (by decide))
 have H3:=order_pow _ _ _ (e 3).val hp (actual_rad_order t k 3 hk (by decide))
 have H4:=order_pow _ _ _ (e 4).val hp (actual_rad_order t k 4 hk (by decide))
 simp only [radProduct,Int.natAbs_mul,Int.natAbs_pow,weight]
 exact order_mul _ _ _ _ _ hp (order_mul _ _ _ _ _ hp (order_mul _ _ _ _ _ hp (order_mul _ _ _ _ _ hp H0 H1) H2) H3) H4

theorem radProduct_ne_zero (t:Nat→Int)(e:Fin 5→Fin 3):radProduct t e≠0:=by
 intro h
 have H:=actual_product_order t 0 (by decide) e
 rw [h] at H
 have hb : (0:Int).natAbs=0:=rfl
 rw [hb] at H
 exact order_next _ _ _ prime2.1 H (Nat.dvd_zero _)

theorem weight_other (e:Fin 5→Fin 3)(k:Fin 5)(hk:k.val≠0):
 weight k.val e=(e k).val:=by
 have H:k=1∨k=2∨k=3∨k=4:=by
   have h:=k.isLt
   omega
 rcases H with H|H|H|H <;> subst k <;> simp (config:={decide:=true}) [weight,exponent]
theorem weight_zero (e:Fin 5→Fin 3)(h:∀ k:Fin 5,k.val≠0→e k=0):
 weight 0 e=(e 0).val:=by
 have H1:=h 1 (by decide)
 have H2:=h 2 (by decide)
 have H3:=h 3 (by decide)
 have H4:=h 4 (by decide)
 simp [weight,exponent,H1,H2,H3,H4]

theorem small_mod_product (n m:Nat)(hn:n<3)(hm:m%3≠0)(h:(n*m)%3=0):n=0:=by
 rw [Nat.mul_mod] at h
 have hni:n%3=n:=Nat.mod_eq_of_lt hn
 rw [hni] at h
 have hm0:m%3=1∨m%3=2:=by
   have H:=Nat.mod_lt m (by decide : 0<3)
   omega
 rcases hm0 with h1|h2
 · rw [h1] at h; omega
 · rw [h2] at h; omega

/-- Integer clearing-denominator form of rational cube class independence.
It simultaneously covers norm exponents m=1,2,4 (and any 3-coprime m). -/
theorem rational_cube_norm_no_class (t:Nat→Int)(e:Fin 5→Fin 3)
 (m:Nat)(hm:m%3≠0)(a b:Int)(hb:b≠0)
 (h:a^3=(radProduct t e)^m*b^3):∀ j,e j=0:=by
 have ha:a≠0:=by
   intro hz
   rw [hz] at h
   have H1:=radProduct_ne_zero t e
   have hn (x:Int)(k:Nat)(hx:x≠0):x^k≠0:=by
     induction k with
     | zero=>simp
     | succ n ih=>rw [Int.pow_succ]; exact Int.mul_ne_zero ih hx
   have H2:b^3≠0:=hn b 3 hb
   have H3:(radProduct t e)^m≠0:=hn _ m H1
   have H4: (radProduct t e)^m*b^3≠0:=Int.mul_ne_zero H3 H2
   exact H4 (by simpa using h.symm)
 have hv (k:Nat)(hk:k<5):(weight k e*m)%3=0:=by
   let p:=pNat k
   have hp:=grid_prime k hk
   obtain ⟨u,hu⟩:=order_exists p a.natAbs hp.1 (Int.natAbs_pos.mpr ha)
   obtain ⟨v,hv⟩:=order_exists p b.natAbs hp.1 (Int.natAbs_pos.mpr hb)
   have H1:=order_pow p _ u 3 hp hu
   have H2:=order_pow p _ v 3 hp hv
   have H3:=order_pow p _ (weight k e) m hp (actual_product_order t k hk e)
   have H4:=order_mul p _ _ _ _ hp H3 H2
   have H:=congrArg Int.natAbs h
   rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at H
   rw [H] at H1
   have E:=order_unique p _ _ _ hp.1 H1 H4
   omega
 have hh (j:Fin 5)(hj:j.val≠0):e j=0:=by
   have H:=hv j.val j.isLt
   rw [weight_other e j hj] at H
   apply Fin.ext
   exact small_mod_product (e j).val m (e j).isLt hm H
 intro j
 by_cases hj:j.val=0
 · have H:=hv 0 (by decide)
   rw [weight_zero e hh] at H
   have hj0:j=0:=Fin.ext hj
   subst j
   apply Fin.ext
   exact small_mod_product (e 0).val m (e 0).isLt hm H
 · exact hh j hj









end RR1296D3GridCubeClassCore

namespace RR1296D3FiveRadicalCore
open Lean.Grind RR1296D3EigenCore
variable {R : Type} [Field R]
def p5 (r : Fin 5→R) (e : Fin 5→Nat) : R :=
  r 0 ^ e 0 * r 1 ^ e 1 * r 2 ^ e 2 * r 3 ^ e 3 * r 4 ^ e 4
def digits (e : Fin 5→Fin 3) : Fin 5→Nat := fun j=>(e j).val
def m5 (r : Fin 5→R) (e : Fin 5→Fin 3) : R := p5 r (digits e)
theorem p5_add (r:Fin 5→R)(e d:Fin 5→Nat) :
 p5 r (fun j=>e j+d j)=p5 r e*p5 r d := by
 simp only [p5,Semiring.pow_add]
 grind
theorem p5_nonzero (r:Fin 5→R)(e:Fin 5→Nat)(hr:∀ j,r j≠0) : p5 r e≠0 := by
 have hp (a:R)(n:Nat)(ha:a≠0) : a^n≠0 := by
   induction n with
   | zero => rw [Semiring.pow_zero]; grind
   | succ n ih =>
     rw [show n+1=n+1 from rfl,Semiring.pow_add]
     intro hz
     apply ih
     apply mul_cancel_zero a _ ha
     have h : a^1=a := by grind
     rw [h] at hz
     grind
 unfold p5
 have H1 := hp (r 0) (e 0) (hr 0)
 have H2 := hp (r 1) (e 1) (hr 1)
 have H3 := hp (r 2) (e 2) (hr 2)
 have H4 := hp (r 3) (e 3) (hr 3)
 have H5 := hp (r 4) (e 4) (hr 4)
 intro hz
 have hz4 := mul_cancel_zero (r 4 ^ e 4) _ H5 (by simpa only [CommRing.mul_comm] using hz)
 have hz3 := mul_cancel_zero (r 3 ^ e 3) _ H4 (by simpa only [CommRing.mul_comm] using hz4)
 have hz2 := mul_cancel_zero (r 2 ^ e 2) _ H3 (by simpa only [CommRing.mul_comm] using hz3)
 have hz1 := mul_cancel_zero (r 1 ^ e 1) _ H2 (by simpa only [CommRing.mul_comm] using hz2)
 exact H1 hz1
end RR1296D3FiveRadicalCore

namespace RR1296D3ActualBiquadratic
open Lean.Grind RR1296D3PrimeOrderCore RR1296D3FivePrimesCore RR1296D3GridCubeClassCore
open RR1296D3EigenCore RR1296D3FiveCharacterCore RR1296D3IntegralInjectionCore RR1296D3FractionCore RR1296D3QuadraticStepCore
open RR1296D3FiveRadicalCore RR1296D3YGridCore
variable {R:Type}[Field R]

theorem rat_no_three_square (hcast:Function.Injective (ci (R:=R)))(x:R)(hx:RatPred x):
 x^2≠ci (3:Int):=by
 intro h
 have hh:x^2=(ci (3:Int))^1:=by grind
 obtain ⟨a,b,hb,H⟩:=rat_clear_power hcast x 3 2 1 hx hh
 have H3:(3:Int)^1=3:=by decide
 rw [H3] at H
 have ha:a≠0:=by
   intro hz
   rw [hz] at H
   have he:(0:Int)^2=0:=by decide
   rw [he] at H
   exact Int.mul_ne_zero (by decide : (3:Int)≠0) (Int.pow_ne_zero hb) H.symm
 have hp:Prime 3:=prime_by_trial 3 1 (by decide) (by decide) (by decide)
 obtain ⟨u,hu⟩:=order_exists 3 a.natAbs hp.1 (Int.natAbs_pos.mpr ha)
 obtain ⟨v,hv⟩:=order_exists 3 b.natAbs hp.1 (Int.natAbs_pos.mpr hb)
 have HO:Order 3 3 1:=⟨1,by decide,by decide⟩
 have H1:=order_pow 3 _ u 2 hp hu
 have H2:=order_pow 3 _ v 2 hp hv
 have H4:=order_mul 3 _ _ _ _ hp HO H2
 have E:=congrArg Int.natAbs H
 rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow] at E
 change a.natAbs^2=3*b.natAbs^2 at E
 rw [E] at H1
 have X:=order_unique 3 _ _ _ hp.1 H1 H4
 omega

def Gaussian (i y:R):Prop:=Span2 RatPred i y
def Biquad (i z y:R):Prop:=Span2 (Gaussian i) (2*z+1) y

theorem ci_negOne : (ci (-1:Int):R)=(-1:R):=by
 calc
  _ = -(ci (1:Int):R):=Ring.intCast_neg 1
  _ = _:=by rw [ci_one]
theorem ci_three : (ci (3:Int):R)=3:=Ring.intCast_ofNat 3
theorem ci_negThree : (ci (-3:Int):R)=(-3:R):=by
 calc
  _ = -(ci (3:Int):R):=Ring.intCast_neg 3
  _ = _:=by rw [ci_three]
theorem ci_two : (ci (2:Int):R)=2:=Ring.intCast_ofNat 2

theorem gauss_field (hcast:Function.Injective (ci (R:=R)))(i:R)(hi:i^2=(-1:R)):
 FixedField (Gaussian i):=by
 have hr:RatPred (-1:R):=by rw [←ci_negOne];exact rat_int (-1)
 have hn:∀ x:R,RatPred x→x^2≠(-1:R):=by
   intro x hx
   rw [←ci_negOne]
   exact rat_no_negative_square hcast x (-1) (by decide) hx
 exact span2_field RatPred (rat_field hcast) i (-1) hr hi hn

theorem gauss_no_negThree (hcast:Function.Injective (ci (R:=R)))(i:R)(hi:i^2=(-1:R))
 (x:R)(hx:Gaussian i x):x^2≠(-3:R):=by
 intro h
 obtain ⟨a,b,ha,hb,H⟩:=hx
 have hp:=rat_field hcast
 have hr:RatPred (-1:R):=by rw [←ci_negOne];exact rat_int (-1)
 have hn:∀ x:R,RatPred x→x^2≠(-1:R):=by
   intro x hx
   rw [←ci_negOne]
   exact rat_no_negative_square hcast x (-1) (by decide) hx
 have h2:RatPred (2:R):=by rw [←ci_two];exact rat_int 2
 have h3:RatPred (-3:R):=by rw [←ci_negThree];exact rat_int (-3)
 have H1:Eval2 i (a^2-b^2) (2*a*b)=Eval2 i (-3) 0:=by rw [H] at h;unfold Eval2 at *;grind
 have hA:RatPred (a^2-b^2):=hp.sub _ _ (fixed_pow _ hp a ha 2) (fixed_pow _ hp b hb 2)
 have hB:RatPred (2*a*b):=hp.mul _ _ (hp.mul _ _ h2 ha) hb
 have he:=coeff2_unique RatPred hp i (-1) hi hn _ _ (-3) 0 hA hB h3 (base_zero RatPred hp) H1
 have htwo:(2:R)≠0:=by rw [←ci_two];exact ci_nonzero hcast 2 (by decide)
 have Hab:a*b=0:=mul_cancel_zero (2:R) _ htwo (by grind)
 by_cases ha0:a=0
 · have hsq:b^2=(3:R):=by grind
   rw [←ci_three] at hsq
   exact rat_no_three_square hcast b hb hsq
 · have hb0:=mul_cancel_zero a b ha0 Hab
   have hsq:a^2=(-3:R):=by grind
   rw [←ci_negThree] at hsq
   exact rat_no_negative_square hcast a (-3) (by decide) ha hsq

theorem biquad_setup (hcast:Function.Injective (ci (R:=R)))(i ζ:R)
 (hi:i^2=(-1:R))(hz:ζ^2+ζ+1=0):
 FixedField (Biquad i ζ) ∧ Biquad i ζ i ∧ Biquad i ζ ζ ∧ (∀ n:Int,Biquad i ζ (ci n)):=by
 have hQ:=rat_field hcast
 have hG:=gauss_field hcast i hi
 let w:=2*ζ+1
 have hw:w^2=(-3:R):=by dsimp [w];grind
 have hm3:Gaussian i (-3:R):=by
   apply span2_base RatPred hQ i
   rw [←ci_negThree]
   exact rat_int (-3)
 have hF:=span2_field (Gaussian i) hG w (-3) hm3 hw (gauss_no_negThree hcast i hi)
 have hiF:Biquad i ζ i:=span2_base _ hG w i (span2_root RatPred hQ i)
 have hwF:Biquad i ζ w:=span2_root _ hG w
 have hInt(n:Int):Biquad i ζ (ci n):=span2_base _ hG w _ (span2_base RatPred hQ i _ (rat_int n))
 have h2:Biquad i ζ (2:R):=by rw [←ci_two];exact hInt 2
 have h2n:(2:R)≠0:=by rw [←ci_two];exact ci_nonzero hcast 2 (by decide)
 have H2:=Field.mul_inv_cancel h2n
 have hzEq:ζ=(w-1)*(2:R)⁻¹:=by dsimp [w];grind
 have hzF:Biquad i ζ ζ:=by
   change Span2 (Gaussian i) w ζ
   exact Eq.mp (congrArg (fun y=>Span2 (Gaussian i) w y) hzEq.symm) (hF.mul _ _ (hF.sub _ _ hwF hF.one) (hF.inv _ h2))
 exact ⟨hF,hiF,hzF,hInt⟩

theorem biquad_norm4 (hcast:Function.Injective (ci (R:=R)))(i ζ:R)
 (hi:i^2=(-1:R))(hz:ζ^2+ζ+1=0)(x:R)(s:Int)
 (hx:Biquad i ζ x)(h:x^3=ci s):
 ∃ n:R,RatPred n∧n^3=(ci s)^4:=by
 have hQ:=rat_field hcast
 have hG:=gauss_field hcast i hi
 let w:=2*ζ+1
 have hw:w^2=(-3:R):=by dsimp [w];grind
 have hm3:Gaussian i (-3:R):=by
   apply span2_base RatPred hQ i
   rw [←ci_negThree];exact rat_int (-3)
 have hcs:Gaussian i (ci s):=span2_base RatPred hQ i _ (rat_int s)
 obtain ⟨n,hn,Hn⟩:=cube_norm2 _ hG w (-3) hm3 hw (gauss_no_negThree hcast i hi) x (ci s) hx hcs h
 have hr:RatPred (-1:R):=by rw [←ci_negOne];exact rat_int (-1)
 have hnr:∀ z:R,RatPred z→z^2≠(-1:R):=by
   intro z hp;rw [←ci_negOne];exact rat_no_negative_square hcast z (-1) (by decide) hp
 obtain ⟨m,hm,Hm⟩:=cube_norm2 _ hQ i (-1) hr hi hnr n ((ci s)^2) hn (fixed_pow _ hQ _ (rat_int s) 2) Hn
 refine ⟨m,hm,?_⟩
 grind

theorem actual_radProduct_cast (t:Nat→Int)(e:Fin 5→Fin 3):
 (ci (radProduct t e):R)=m5 (fun j=>ci (rad t j.val)) e:=by
 have hm (a b:Int):(ci (a*b):R)=ci a*ci b:=Ring.intCast_mul a b
 have hp (a:Int)(k:Nat):(ci (a^k):R)=(ci a)^k:=Ring.intCast_pow a k
 unfold radProduct m5 p5 digits
 rw [hm,hm,hm,hm,hp,hp,hp,hp,hp]
 rfl
theorem biquad_actual_no_class (hcast:Function.Injective (ci (R:=R)))(i ζ:R)
 (hi:i^2=(-1:R))(hz:ζ^2+ζ+1=0)(t:Nat→Int)
 (e:Fin 5→Fin 3)(x:R)(hx:Biquad i ζ x)
 (h:x^3=m5 (fun j=>ci (rad t j.val)) e):∀ j,e j=0:=by
 rw [← actual_radProduct_cast t e] at h
 obtain ⟨n,hn,Hn⟩:=biquad_norm4 hcast i ζ hi hz x (radProduct t e) hx h
 obtain ⟨a,b,hb,H⟩:=rat_clear_power hcast n (radProduct t e) 3 4 hn Hn
 exact rational_cube_norm_no_class t e 4 (by decide) a b hb H

theorem imaginary_coords (hcast:Function.Injective (ci (R:=R)))(i:R)(hi:i^2=(-1:R))
 (v w:Int)(H:(ci v:R)+i*ci w=0):v=0∧w=0:=by
 have hn:∀ x:R,RatPred x→x^2≠(-1:R):=by
   intro x hx; rw [←ci_negOne];exact rat_no_negative_square hcast x (-1) (by decide) hx
 have hh:Eval2 i (ci v) (ci w)=0:=by unfold Eval2;grind
 have h:=relation2 RatPred (rat_field hcast) i (-1) hi hn _ _ (rat_int v) (rat_int w) hh
 exact ⟨hcast (h.1.trans ci_zero.symm),hcast (h.2.trans ci_zero.symm)⟩









end RR1296D3ActualBiquadratic

namespace RR1296D3CubicStepCore
open Lean.Grind RR1296D3EigenCore RR1296D3FiveCharacterCore RR1296D3IntegralInjectionCore
variable {R:Type}[Field R]

def E3 (x a b c:R):R := a+b*x+c*x^2
def Span3 (P:R→Prop)(x y:R):Prop :=
 ∃ a b c:R,P a∧P b∧P c∧y=E3 x a b c

theorem fixed_zero (P:R→Prop)(hP:FixedField P):P 0:=by
 have H:=hP.sub 1 1 hP.one hP.one
 have E:(1:R)-1=0:=by grind
 rwa [E] at H
theorem fixed_neg (P:R→Prop)(hP:FixedField P)(a:R)(ha:P a):P (-a):=by
 have H:=hP.sub 0 a (fixed_zero P hP) ha
 have E:(0:R)-a= -a:=by grind
 rwa [E] at H

/-- A root x of X³−r has no nonzero relation of degree≤2 over P,
if r is not a cube in P. This is an elementary proof by polynomial
remainder and does not need Mathlib irreducibility. -/
theorem relation_unique (P:R→Prop)(hP:FixedField P)(x r:R)
 (hr:P r)(hx:x^3=r)(hn:∀ y,P y→y^3≠r)
 (a b c:R)(ha:P a)(hb:P b)(hc:P c)(h:E3 x a b c=0):
 a=0∧b=0∧c=0:=by
 have noX:¬P x:=fun H=>hn x H hx
 have lin (u v:R)(hu:P u)(hv:P v)(hh:u+v*x=0):u=0∧v=0:=by
   by_cases h0:v=0
   · rw [h0] at hh
     exact ⟨by grind,h0⟩
   · have hI:=Field.mul_inv_cancel h0
     have H : x=(-u)*v⁻¹:=by
       calc
        x=x*(v*v⁻¹):=by rw [hI]; grind
        _=(v*x)*v⁻¹:=by grind
        _=(-u)*v⁻¹:=by
          have he:v*x= -u:=by grind
          rw [he]
     exact False.elim (noX (H.symm ▸ hP.mul _ _ (fixed_neg P hP u hu) (hP.inv _ hv)))
 have hh : a+b*x+c*x^2=0:=h
 have H : (c*c*r-a*b)+(a*c-b*b)*x=0:=by grind
 have Hu:P (c*c*r-a*b):=hP.sub _ _ (hP.mul _ _ (hP.mul _ _ hc hc) hr) (hP.mul _ _ ha hb)
 have Hv:P (a*c-b*b):=hP.sub _ _ (hP.mul _ _ ha hc) (hP.mul _ _ hb hb)
 obtain ⟨Hu0,Hv0⟩:=lin _ _ Hu Hv H
 by_cases hc0:c=0
 · rw [hc0] at hh
   have Hl:a+b*x=0:=by grind
   exact ⟨(lin a b ha hb Hl).1,(lin a b ha hb Hl).2,hc0⟩
 · have hi:=Field.mul_inv_cancel hc0
   have Hcube : (b*c⁻¹)^3=r:=by
     have H1 : (b*c⁻¹)^3*c^3=r*c^3:=by grind
     have H2 : c^3≠0:=by
       intro h0
       have H:=congrArg (fun z:R=>z*(c⁻¹)^3) h0
       grind
     have Hdiff: c^3*((b*c⁻¹)^3-r)=0:=by grind
     have HD:=mul_cancel_zero _ _ H2 Hdiff
     grind
   exact False.elim (hn _ (hP.mul _ _ hb (hP.inv _ hc)) Hcube)

theorem coeff_unique (P:R→Prop)(hP:FixedField P)(x r:R)
 (hr:P r)(hx:x^3=r)(hn:∀ y,P y→y^3≠r)
 (a b c d e f:R)
 (ha:P a)(hb:P b)(hc:P c)(hd:P d)(he:P e)(hf:P f)
 (h:E3 x a b c=E3 x d e f):a=d∧b=e∧c=f:=by
 have H:E3 x (a-d) (b-e) (c-f)=0:=by unfold E3 at *; grind
 have H1:=relation_unique P hP x r hr hx hn _ _ _ (hP.sub _ _ ha hd) (hP.sub _ _ hb he) (hP.sub _ _ hc hf) H
 grind

theorem E3_mul (x r a b c d e f:R)(hx:x^3=r):
 E3 x a b c*E3 x d e f =
 E3 x (a*d+r*(b*f+c*e)) (a*e+b*d+r*c*f) (a*f+b*e+c*d):=by
 unfold E3
 grind

theorem E3_norm_mul (x r a b c:R)(hx:x^3=r):
 E3 x a b c * E3 x (a^2-r*b*c) (r*c^2-a*b) (b^2-a*c) =
 a^3+r*b^3+r^2*c^3-3*r*a*b*c:=by
 rw [E3_mul x r _ _ _ _ _ _ hx]
 unfold E3
 grind

theorem span3_of_base (P:R→Prop)(hP:FixedField P)(x y:R)(hy:P y):Span3 P x y:=by
 refine ⟨y,0,0,hy,fixed_zero P hP,fixed_zero P hP,?_⟩
 unfold E3
 grind

theorem span3_is_field (P:R→Prop)(hP:FixedField P)(x r:R)
 (hr:P r)(hx:x^3=r)(hn:∀ y,P y→y^3≠r):FixedField (Span3 P x) := by
 constructor
 · exact span3_of_base P hP x 1 hP.one
 · intro y z hy hz
   obtain ⟨a,b,c,ha,hb,hc,hy⟩:=hy
   obtain ⟨d,e,f,hd,he,hf,hz⟩:=hz
   refine ⟨a*d+r*(b*f+c*e),a*e+b*d+r*c*f,a*f+b*e+c*d,?_,?_,?_,?_⟩
   · exact fixed_add P hP _ _ (hP.mul _ _ ha hd) (hP.mul _ _ hr (fixed_add P hP _ _ (hP.mul _ _ hb hf) (hP.mul _ _ hc he)))
   · exact fixed_add P hP _ _ (fixed_add P hP _ _ (hP.mul _ _ ha he) (hP.mul _ _ hb hd)) (hP.mul _ _ (hP.mul _ _ hr hc) hf)
   · exact fixed_add P hP _ _ (fixed_add P hP _ _ (hP.mul _ _ ha hf) (hP.mul _ _ hb he)) (hP.mul _ _ hc hd)
   · rw [hy,hz,E3_mul x r _ _ _ _ _ _ hx]
 · intro y z hy hz
   obtain ⟨a,b,c,ha,hb,hc,hy⟩:=hy
   obtain ⟨d,e,f,hd,he,hf,hz⟩:=hz
   refine ⟨a-d,b-e,c-f,hP.sub _ _ ha hd,hP.sub _ _ hb he,hP.sub _ _ hc hf,?_⟩
   rw [hy,hz]
   unfold E3
   grind
 · intro y hy
   by_cases hy0:y=0
   · rw [hy0]
     have H:(0:R)⁻¹=0:=by grind
     rw [H]
     exact span3_of_base P hP x 0 (fixed_zero P hP)
   obtain ⟨a,b,c,ha,hb,hc,hy⟩:=hy
   let A:=a^2-r*b*c
   let B:=r*c^2-a*b
   let C:=b^2-a*c
   let N:=a^3+r*b^3+r^2*c^3-3*r*a*b*c
   have hA:P A:=hP.sub _ _ (fixed_pow P hP a ha 2) (hP.mul _ _ (hP.mul _ _ hr hb) hc)
   have hB:P B:=hP.sub _ _ (hP.mul _ _ hr (fixed_pow P hP c hc 2)) (hP.mul _ _ ha hb)
   have hC:P C:=hP.sub _ _ (fixed_pow P hP b hb 2) (hP.mul _ _ ha hc)
   have h3:P (3:R):=by
     have H:=fixed_add P hP 1 1 hP.one hP.one
     have H1:=fixed_add P hP _ _ H hP.one
     have E:(1:R)+1+1=3:=by grind
     rwa [E] at H1
   have hN:P N:=hP.sub _ _ (fixed_add P hP _ _
     (fixed_add P hP _ _ (fixed_pow P hP a ha 3) (hP.mul _ _ hr (fixed_pow P hP b hb 3)))
     (hP.mul _ _ (fixed_pow P hP r hr 2) (fixed_pow P hP c hc 3)))
     (hP.mul _ _ (hP.mul _ _ (hP.mul _ _ (hP.mul _ _ h3 hr) ha) hb) hc)
   have hprod:y*E3 x A B C=N:=by rw [hy]; exact E3_norm_mul x r a b c hx
   have hN0:N≠0:=by
     intro h0
     have H:=mul_cancel_zero y _ hy0 (hprod.trans h0)
     obtain ⟨HA,HB,HC⟩:=relation_unique P hP x r hr hx hn A B C hA hB hC H
     change a^2-r*b*c=0 at HA
     change r*c^2-a*b=0 at HB
     change b^2-a*c=0 at HC
     by_cases hc0:c=0
     · rw [hc0] at HC
       have hb0:b=0:=by
         by_cases hb0:b=0
         · exact hb0
         · have H:b*b=0:=by grind
           exact False.elim (hb0 (mul_cancel_zero _ _ hb0 H))
       rw [hc0,hb0] at HA
       have ha0:a=0:=by
         by_cases ha0:a=0
         · exact ha0
         · have H:a*a=0:=by grind
           exact False.elim (ha0 (mul_cancel_zero _ _ ha0 H))
       apply hy0
       rw [hy,ha0,hb0,hc0]
       unfold E3
       grind
     · have hi:=Field.mul_inv_cancel hc0
       have Hcube:(b*c⁻¹)^3=r:=by
         have H1:(b*c⁻¹)^3*c^3=r*c^3:=by grind
         have H2:c^3≠0:=by
           intro h0
           have H:=congrArg (fun z:R=>z*(c⁻¹)^3) h0
           grind
         have Hdiff:c^3*((b*c⁻¹)^3-r)=0:=by grind
         have H0:=mul_cancel_zero _ _ H2 Hdiff
         grind
       exact hn _ (hP.mul _ _ hb (hP.inv _ hc)) Hcube
   have hNinv:=hP.inv N hN
   refine ⟨A*N⁻¹,B*N⁻¹,C*N⁻¹,hP.mul _ _ hA hNinv,hP.mul _ _ hB hNinv,hP.mul _ _ hC hNinv,?_⟩
   have h1:=Field.mul_inv_cancel hN0
   have hy1:=Field.mul_inv_cancel hy0
   unfold E3 at *
   grind









end RR1296D3CubicStepCore

namespace RR1296D3CubeDescentCore
open Lean.Grind RR1296D3EigenCore RR1296D3FiveCharacterCore RR1296D3IntegralInjectionCore RR1296D3CubicStepCore
variable {R:Type}[Field R]
def cubA (r a b c:R):R:=a^3+r*b^3+r^2*c^3+6*r*a*b*c
def cubB (r a b c:R):R:=3*a^2*b+3*r*a*c^2+3*r*b^2*c
def cubC (r a b c:R):R:=3*a^2*c+3*a*b^2+3*r*b*c^2

theorem cubeE3 (x r a b c:R)(hx:x^3=r):
 (E3 x a b c)^3=E3 x (cubA r a b c) (cubB r a b c) (cubC r a b c):=by
 unfold E3 cubA cubB cubC
 grind
theorem fixed_ofNat (P:R→Prop)(hP:FixedField P)(n:Nat):
 P (@OfNat.ofNat R n (Semiring.ofNat n)):=by
 induction n with
 | zero=>exact fixed_zero P hP
 | succ n ih=>
   rw [Semiring.ofNat_succ]
   exact fixed_add P hP _ _ ih hP.one

theorem cube_parts_fixed (P:R→Prop)(hP:FixedField P)(r a b c:R)
 (hr:P r)(ha:P a)(hb:P b)(hc:P c):
 P (cubA r a b c) ∧ P (cubB r a b c) ∧ P (cubC r a b c):=by
 have h3:P (3:R):=fixed_ofNat P hP 3
 have h6:P (6:R):=fixed_ofNat P hP 6
 constructor
 · unfold cubA
   repeat apply fixed_add P hP
   all_goals repeat (first | apply hP.mul | apply fixed_pow P hP)
   all_goals first | assumption | exact fixed_pow P hP a ha 2 | exact fixed_pow P hP a ha 3 | exact fixed_pow P hP b hb 2 | exact fixed_pow P hP b hb 3 | exact fixed_pow P hP c hc 2 | exact fixed_pow P hP c hc 3 | exact fixed_pow P hP r hr 2
 constructor
 · unfold cubB
   repeat apply fixed_add P hP
   all_goals repeat (first | apply hP.mul | apply fixed_pow P hP)
   all_goals first | assumption | exact fixed_pow P hP a ha 2 | exact fixed_pow P hP a ha 3 | exact fixed_pow P hP b hb 2 | exact fixed_pow P hP b hb 3 | exact fixed_pow P hP c hc 2 | exact fixed_pow P hP c hc 3 | exact fixed_pow P hP r hr 2
 · unfold cubC
   repeat apply fixed_add P hP
   all_goals repeat (first | apply hP.mul | apply fixed_pow P hP)
   all_goals first | assumption | exact fixed_pow P hP a ha 2 | exact fixed_pow P hP a ha 3 | exact fixed_pow P hP b hb 2 | exact fixed_pow P hP b hb 3 | exact fixed_pow P hP c hc 2 | exact fixed_pow P hP c hc 3 | exact fixed_pow P hP r hr 2

theorem cube_roots (ζ q:R)(hz:ζ^2+ζ+1=0)(hq:q^3=1):
 q=1∨q=ζ∨q=ζ^2:=by
 have hz3:ζ^3=1:=by grind
 have H:(q-1)*(q-ζ)*(q-ζ^2)=0:=by grind
 by_cases h0:q-1=0
 · exact Or.inl (by grind)
 by_cases h1:q-ζ=0
 · exact Or.inr (Or.inl (by grind))
 have H1:=mul_cancel_zero (q-1) ((q-ζ)*(q-ζ^2)) h0 (by
   calc
    _=(q-1)*(q-ζ)*(q-ζ^2):=by grind
    _=0:=H)
 have H2:=mul_cancel_zero _ _ h1 H1
 exact Or.inr (Or.inr (by grind))

theorem cube_root_distinct (ζ:R)(hz:ζ^2+ζ+1=0)(hn:ζ≠1):
 ζ^2≠1∧ζ^2≠ζ:=by
 have hz3:ζ^3=1:=by grind
 constructor
 · intro hh
   apply hn
   grind
 · intro hh
   apply hn
   grind

/-- Cubes in a genuine cubic extension descend as a cube multiplied by
exactly one of 1,r,r². Uses explicit polynomial rotation by ζ. -/
theorem cube_descend (P:R→Prop)(hP:FixedField P)(x r ζ s y:R)
 (hr:P r)(hx:x^3=r)(hn:∀ z,P z→z^3≠r)
 (hζ:P ζ)(hz:ζ^2+ζ+1=0)(hz1:ζ≠1)
 (hs:P s)(hs0:s≠0)
 (hy:Span3 P x y)(h:y^3=s):
 ∃ d:R, P d ∧ ∃ k:Fin 3,d^3*r^k.val=s:=by
 obtain ⟨a,b,c,ha,hb,hc,hy⟩:=hy
 have hy0:y≠0:=by
   intro hh
   rw [hh] at h
   apply hs0
   grind
 have hparts:=cube_parts_fixed P hP r a b c hr ha hb hc
 have hcub:E3 x (cubA r a b c) (cubB r a b c) (cubC r a b c)=E3 x s 0 0:=by
   rw [← cubeE3 x r a b c hx,← hy,h]
   unfold E3
   grind
 have hABC:=coeff_unique P hP x r hr hx hn _ _ _ s 0 0 hparts.1 hparts.2.1 hparts.2.2 hs (fixed_zero P hP) (fixed_zero P hP) hcub
 have hz3:ζ^3=1:=by grind
 have hx':(ζ*x)^3=r:=by rw [CommSemiring.mul_pow,hz3,hx]; grind
 let y':=E3 (ζ*x) a b c
 have hrot:(y')^3=s:=by
   dsimp [y']
   rw [cubeE3 _ r a b c hx',hABC.1,hABC.2.1,hABC.2.2]
   unfold E3
   grind
 let q:=y'*y⁻¹
 have hiy:=Field.mul_inv_cancel hy0
 have hqrel:q*y=y':=by
   dsimp [q]
   calc
    _=y'*(y*y⁻¹):=by grind
    _=_:=by rw [hiy];grind
 have hq:q^3=1:=by
   have H:=congrArg (fun v:R=>v^3) hqrel
   rw [CommSemiring.mul_pow,h,hrot] at H
   have hd:s*(q^3-1)=0:=by grind
   have H0:=mul_cancel_zero _ _ hs0 hd
   grind
 have hqP:P q:=by
   rcases cube_roots ζ q hz hq with H|H|H
   · rw [H]; exact hP.one
   · rwa [H]
   · rw [H];exact fixed_pow P hP ζ hζ 2
 have hh:E3 x a (b*ζ) (c*ζ^2)=E3 x (q*a) (q*b) (q*c):=by
   rw [hy] at hqrel
   dsimp [y'] at hqrel
   unfold E3 at *
   grind
 have heq:=coeff_unique P hP x r hr hx hn _ _ _ _ _ _ ha (hP.mul _ _ hb hζ)
   (hP.mul _ _ hc (fixed_pow P hP ζ hζ 2)) (hP.mul _ _ hqP ha) (hP.mul _ _ hqP hb) (hP.mul _ _ hqP hc) hh
 have hdist:=cube_root_distinct ζ hz hz1
 rcases cube_roots ζ q hz hq with H|H|H
 · have hb0:b=0:=by
     have H0:=heq.2.1
     rw [H] at H0
     have hd:ζ-1≠0:=by intro he; apply hz1; grind
     have H1:(ζ-1)*b=0:=by grind
     exact mul_cancel_zero _ _ hd H1
   have hc0:c=0:=by
     have H0:=heq.2.2
     rw [H] at H0
     have hd:ζ^2-1≠0:=by intro he; apply hdist.1;grind
     have H1:(ζ^2-1)*c=0:=by grind
     exact mul_cancel_zero _ _ hd H1
   refine ⟨a,ha,0,?_⟩
   rw [hy,hb0,hc0] at h
   unfold E3 at h
   change a^3*r^0=s
   grind
 · have ha0:a=0:=by
     have H0:=heq.1
     rw [H] at H0
     have hd:1-ζ≠0:=by intro he;apply hz1;grind
     have H1:(1-ζ)*a=0:=by grind
     exact mul_cancel_zero _ _ hd H1
   have hc0:c=0:=by
     have H0:=heq.2.2
     rw [H] at H0
     have hd:ζ^2-ζ≠0:=by intro he;apply hdist.2;grind
     have H1:(ζ^2-ζ)*c=0:=by grind
     exact mul_cancel_zero _ _ hd H1
   refine ⟨b,hb,1,?_⟩
   rw [hy,ha0,hc0] at h
   unfold E3 at h
   change b^3*r^1=s
   grind
 · have ha0:a=0:=by
     have H0:=heq.1
     rw [H] at H0
     have hd:1-ζ^2≠0:=by intro he;apply hdist.1;grind
     have H1:(1-ζ^2)*a=0:=by grind
     exact mul_cancel_zero _ _ hd H1
   have hb0:b=0:=by
     have H0:=heq.2.1
     rw [H] at H0
     have hd:ζ-ζ^2≠0:=by intro he;apply hdist.2;grind
     have H1:(ζ-ζ^2)*b=0:=by grind
     exact mul_cancel_zero _ _ hd H1
   refine ⟨c,hc,2,?_⟩
   rw [hy,ha0,hb0] at h
   unfold E3 at h
   change c^3*r^2=s
   grind







end RR1296D3CubeDescentCore

namespace RR1296D3TowerNoClassCore
open Lean.Grind RR1296D3EigenCore RR1296D3FiveCharacterCore RR1296D3IntegralInjectionCore
open RR1296D3CubicStepCore RR1296D3CubeDescentCore RR1296D3FiveRadicalCore
variable {R:Type}[Field R]

def NoClass (P:R→Prop)(r:Fin 5→R)(k:Nat):Prop :=
 ∀ e:Fin 5→Fin 3,(∀ j,j.val<k→e j=0)→∀ y:R,P y→y^3=m5 r e→∀ j,e j=0

def setDigit (e:Fin 5→Fin 3)(k:Fin 5)(d:Fin 3):Fin 5→Fin 3 :=
 fun j=>if j=k then d else e j
def singleDigit (k:Fin 5)(d:Fin 3):Fin 5→Fin 3 := setDigit (fun _=>0) k d

theorem single_product (r:Fin 5→R)(k:Fin 5)(d:Fin 3):
 m5 r (singleDigit k d)=r k^d.val:=by
 have hk:k=0∨k=1∨k=2∨k=3∨k=4:=by have H:=k.isLt; omega
 rcases hk with h|h|h|h|h <;> subst k
 all_goals
   simp (config:={decide:=true}) [m5,p5,digits,singleDigit,setDigit,Semiring.pow_zero]
   grind

theorem set_product (r:Fin 5→R)(e:Fin 5→Fin 3)(k:Fin 5)(d:Fin 3)(he:e k=0):
 m5 r (setDigit e k d)=m5 r e*r k^d.val:=by
 have h : digits (setDigit e k d)=fun j=>digits e j+digits (singleDigit k d) j:=by
   funext j
   by_cases h:j=k
   · subst j
     simp [digits,setDigit,singleDigit,he]
   · simp [digits,setDigit,singleDigit,h]
 unfold m5
 rw [h,p5_add]
 change p5 r (digits e)*m5 r (singleDigit k d)=_
 rw [single_product]

theorem no_cube_next (P:R→Prop)(r:Fin 5→R)(k:Fin 5)(h:NoClass P r k.val):
 ∀ z,P z→z^3≠r k:=by
 intro z hz H
 let e:=singleDigit k 1
 have he:∀ j:Fin 5,j.val<k.val→e j=0:=by
   intro j hj
   have Hn:j≠k:=by intro he;subst j;omega
   simp [e,singleDigit,setDigit,Hn]
 have hh:z^3=m5 r e:=by
   rw [H];unfold e;rw [single_product]
   change r k=r k^1
   grind
 have H0:=h e he z hz hh k
 change (if k=k then (1:Fin 3) else 0)=0 at H0
 simp at H0

theorem noClass_extend (P:R→Prop)(hP:FixedField P)(r:Fin 5→R)(k:Fin 5)
 (hr:∀ j,r j≠0)(hpr:∀ j,P (r j))(x:R)(hx:x^3=r k)
 (ζ:R)(hζ:P ζ)(hz:ζ^2+ζ+1=0)(hz1:ζ≠1)
 (h:NoClass P r k.val):NoClass (Span3 P x) r (k.val+1):=by
 intro e he y hy hycube
 have hne:m5 r e≠0:=p5_nonzero r (digits e) hr
 have hp5 : P (m5 r e):=by
   unfold m5 p5
   repeat apply hP.mul
   all_goals apply fixed_pow P hP; exact hpr _
 obtain ⟨b,hb,d,hd⟩:=cube_descend P hP x (r k) ζ (m5 r e) y (hpr k) hx
   (no_cube_next P r k h) hζ hz hz1 hp5 hne hy hycube
 have hek:e k=0:=he k (by omega)
 have hprev:∀ j:Fin 5,j.val<k.val→e j=0:=fun j hj=>he j (by omega)
 have hdcase:d=0∨d=1∨d=2:=by have h:=d.isLt;omega
 rcases hdcase with hd0|hd1|hd2
 · subst d
   change b^3*r k^0=m5 r e at hd
   have hh:b^3=m5 r e:=by grind
   exact h e hprev b hb hh
 · subst d
   let e':=setDigit e k 2
   have hpre:∀ j:Fin 5,j.val<k.val→e' j=0:=by
     intro j hj
     have hn:j≠k:=by intro he;subst j;omega
     simpa [e',setDigit,hn] using hprev j hj
   change b^3*r k^1=m5 r e at hd
   have H:(b*r k)^3=m5 r e':=by
     unfold e'
     rw [set_product r e k 2 hek]
     change (b*r k)^3=m5 r e*r k^2
     grind
   have F:=h e' hpre _ (hP.mul _ _ hb (hpr k)) H k
   change (if k=k then (2:Fin 3) else e k)=0 at F
   simp at F
 · subst d
   let e':=setDigit e k 1
   have hpre:∀ j:Fin 5,j.val<k.val→e' j=0:=by
     intro j hj
     have hn:j≠k:=by intro he;subst j;omega
     simpa [e',setDigit,hn] using hprev j hj
   change b^3*r k^2=m5 r e at hd
   have H:(b*r k)^3=m5 r e':=by
     unfold e'
     rw [set_product r e k 1 hek]
     change (b*r k)^3=m5 r e*r k^1
     grind
   have F:=h e' hpre _ (hP.mul _ _ hb (hpr k)) H k
   change (if k=k then (1:Fin 3) else e k)=0 at F
   simp at F





end RR1296D3TowerNoClassCore

namespace RR1296D3ActualFiveTower
open Lean.Grind RR1296D3EigenCore RR1296D3FiveCharacterCore RR1296D3IntegralInjectionCore
open RR1296D3CubicStepCore RR1296D3CubeDescentCore RR1296D3FiveRadicalCore RR1296D3TowerNoClassCore
variable {R:Type}[Field R]

def towerPred (P:R→Prop)(a:Fin 5→R):Nat→R→Prop
 |0=>P
 |n+1=>if h:n<5 then Span3 (towerPred P a n) (a ⟨n,h⟩) else towerPred P a n

theorem tower_step (P:R→Prop)(a:Fin 5→R)(n:Nat)(hn:n<5):
 towerPred P a (n+1)=Span3 (towerPred P a n) (a ⟨n,hn⟩):=by
 simp only [towerPred,dif_pos hn]

structure TowerData (P:R→Prop)(a r:Fin 5→R)(n:Nat):Prop where
 field:FixedField (towerPred P a n)
 base:∀ x,P x→towerPred P a n x
 noClass:NoClass (towerPred P a n) r n

theorem tower_data (P:R→Prop)(hP:FixedField P)(a r:Fin 5→R)
 (hr:∀ j,r j≠0)(hpr:∀ j,P (r j))(ha:∀ j,(a j)^3=r j)
 (ζ:R)(hζ:P ζ)(hz:ζ^2+ζ+1=0)(hz1:ζ≠1)
 (hind:NoClass P r 0)(n:Nat)(hn:n≤5):TowerData P a r n:=by
 induction n with
 | zero=>exact ⟨hP,fun _ H=>H,hind⟩
 | succ n ih=>
   have hn5:n<5:=by omega
   let k:Fin 5:=⟨n,hn5⟩
   have d:=ih (by omega)
   have hpr':∀ j,towerPred P a n (r j):=fun j=>d.base _ (hpr j)
   have hz':towerPred P a n ζ:=d.base _ hζ
   have hnc:∀ y,towerPred P a n y→y^3≠r k:=no_cube_next _ r k d.noClass
   have hf:=span3_is_field _ d.field (a k) (r k) (hpr' k) (ha k) hnc
   have hnc':NoClass (Span3 (towerPred P a n) (a k)) r (n+1):=
     noClass_extend _ d.field r k hr hpr' (a k) (ha k) ζ hz' hz hz1 d.noClass
   constructor
   · rw [tower_step P a n hn5]
     exact hf
   · intro y hy
     rw [tower_step P a n hn5]
     exact span3_of_base _ d.field _ _ (d.base y hy)
   · rw [tower_step P a n hn5]
     exact hnc'



end RR1296D3ActualFiveTower

namespace RR1296D3TowerListCore
open Lean.Grind RR1296D3EigenCore RR1296D3FiveCharacterCore RR1296D3IntegralInjectionCore
open RR1296D3CubicStepCore RR1296D3FiveRadicalCore RR1296D3TowerNoClassCore RR1296D3ActualFiveTower
variable {R:Type}[Field R]
def prefixList : Nat→List (Fin 5→Fin 3)
 |0=>[fun _=>0]
 |n+1=>if h:n<5 then
   let k:Fin 5:=⟨n,h⟩
   let l:=prefixList n
   l.map (fun e=>setDigit e k 0)++l.map (fun e=>setDigit e k 1)++l.map (fun e=>setDigit e k 2)
   else prefixList n

theorem prefix_step (n:Nat)(hn:n<5):
 prefixList (n+1)=
 (prefixList n).map (fun e=>setDigit e ⟨n,hn⟩ 0)++
 (prefixList n).map (fun e=>setDigit e ⟨n,hn⟩ 1)++
 (prefixList n).map (fun e=>setDigit e ⟨n,hn⟩ 2):=by
 simp only [prefixList,dif_pos hn]

theorem prefix_support (n:Nat)(hn:n≤5)(e:Fin 5→Fin 3)(he:e∈prefixList n):
 ∀ j:Fin 5,n≤j.val→e j=0:=by
 induction n generalizing e with
 | zero =>
   have H:e=(fun _=>0):=by simpa [prefixList] using he
   subst e
   intro j hj;rfl
 | succ n ih =>
   have hn5:n<5:=by omega
   rw [prefix_step n hn5] at he
   have aux (d:Fin 3)(h:e∈(prefixList n).map (fun e=>setDigit e ⟨n,hn5⟩ d)):
     ∀ j:Fin 5,n+1≤j.val→e j=0:=by
     obtain ⟨f,hf,hh⟩:=List.mem_map.mp h
     intro j hj
     have hne:j≠(⟨n,hn5⟩:Fin 5):=by
       intro H
       have H1:=congrArg Fin.val H
       change j.val=n at H1
       omega
     rw [←hh]
     simp only [setDigit,hne,if_neg]
     exact ih (by omega) f hf j (by omega)
   rcases List.mem_append.mp he with h|h
   · rcases List.mem_append.mp h with h0|h1
     · exact aux 0 h0
     · exact aux 1 h1
   · exact aux 2 h

theorem rel_append (v c:(Fin 5→Fin 3)→R)(l m:List (Fin 5→Fin 3)):
 rel v c (l++m)=rel v c l+rel v c m:=by
 induction l with
 |nil=>simp only [List.nil_append,rel];grind
 |cons a l ih=>simp only [List.cons_append,rel,ih];grind

theorem rel_group (a:Fin 5→R)(c:(Fin 5→Fin 3)→R)(k:Fin 5)(d:Fin 3)
 (l:List (Fin 5→Fin 3))(h:∀ e∈l,e k=0):
 rel (m5 a) c (l.map (fun e=>setDigit e k d)) =
 rel (m5 a) (fun e=>c (setDigit e k d)) l * a k^d.val := by
 induction l with
 |nil=>simp only [List.map_nil,rel];grind
 |cons e l ih=>
   have H:=set_product a e k d (h e (by simp))
   have H1:=ih (fun f hf=>h f (by simp [hf]))
   simp only [List.map_cons,rel,H,H1]
   grind

theorem rel_prefix_step (a:Fin 5→R)(c:(Fin 5→Fin 3)→R)(n:Nat)(hn:n<5):
 rel (m5 a) c (prefixList (n+1))=
 E3 (a ⟨n,hn⟩)
   (rel (m5 a) (fun e=>c (setDigit e ⟨n,hn⟩ 0)) (prefixList n))
   (rel (m5 a) (fun e=>c (setDigit e ⟨n,hn⟩ 1)) (prefixList n))
   (rel (m5 a) (fun e=>c (setDigit e ⟨n,hn⟩ 2)) (prefixList n)):=by
 let k:Fin 5:=⟨n,hn⟩
 have h:∀ e∈prefixList n,e k=0:=fun e he=>prefix_support n (by omega) e he k (by change n≤n;omega)
 rw [prefix_step n hn,rel_append,rel_append]
 rw [rel_group a c k 0 _ h,rel_group a c k 1 _ h,rel_group a c k 2 _ h]
 unfold E3
 change _*a k^0+_*a k^1+_*a k^2=_ 
 grind

theorem m5_zero (a:Fin 5→R):m5 a (fun _=>0)=1:=by
 unfold m5 p5 digits
 have h:(0:Fin 3).val=0:=rfl
 simp only [h,Semiring.pow_zero]
 grind

theorem prefix_independent (P:R→Prop)(hP:FixedField P)(a r:Fin 5→R)
 (hr:∀ j,r j≠0)(hpr:∀ j,P (r j))(ha:∀ j,(a j)^3=r j)
 (ζ:R)(hζ:P ζ)(hz:ζ^2+ζ+1=0)(hz1:ζ≠1)
 (hind:NoClass P r 0)(n:Nat)(hn:n≤5)(c:(Fin 5→Fin 3)→R)(hc:∀ e,P (c e)):
 towerPred P a n (rel (m5 a) c (prefixList n)) ∧
 (rel (m5 a) c (prefixList n)=0→∀ e∈prefixList n,c e=0):=by
 induction n generalizing c with
 |zero=>
   have H:rel (m5 a) c (prefixList 0)=c (fun _=>0):=by
     simp only [prefixList,rel,m5_zero]
     grind
   rw [H]
   constructor
   · exact hc _
   · intro h e he
     have H1:e=(fun _=>0):=by simpa [prefixList] using he
     simpa [H1] using h
 |succ n ih=>
   have hn5:n<5:=by omega
   let k:Fin 5:=⟨n,hn5⟩
   let p:=towerPred P a n
   let d:=tower_data P hP a r hr hpr ha ζ hζ hz hz1 hind n (by omega)
   have H0:=ih (by omega) (fun e=>c (setDigit e k 0)) (fun e=>hc _)
   have H1:=ih (by omega) (fun e=>c (setDigit e k 1)) (fun e=>hc _)
   have H2:=ih (by omega) (fun e=>c (setDigit e k 2)) (fun e=>hc _)
   let v0:=rel (m5 a) (fun e=>c (setDigit e k 0)) (prefixList n)
   let v1:=rel (m5 a) (fun e=>c (setDigit e k 1)) (prefixList n)
   let v2:=rel (m5 a) (fun e=>c (setDigit e k 2)) (prefixList n)
   have hs:rel (m5 a) c (prefixList (n+1))=E3 (a k) v0 v1 v2:=rel_prefix_step a c n hn5
   constructor
   · rw [tower_step P a n hn5,hs]
     exact ⟨v0,v1,v2,H0.1,H1.1,H2.1,rfl⟩
   · intro hh e he
     rw [hs] at hh
     have hnc:∀ y,p y→y^3≠r k:=no_cube_next p r k d.noClass
     have H:=relation_unique p d.field (a k) (r k) (d.base _ (hpr k)) (ha k) hnc v0 v1 v2 H0.1 H1.1 H2.1 hh
     rw [prefix_step n hn5] at he
     rcases List.mem_append.mp he with h|h
     · rcases List.mem_append.mp h with h0|h1
       · obtain ⟨f,hf,heq⟩:=List.mem_map.mp h0
         rw [←heq]
         exact H0.2 H.1 f hf
       · obtain ⟨f,hf,heq⟩:=List.mem_map.mp h1
         rw [←heq]
         exact H1.2 H.2.1 f hf
     · obtain ⟨f,hf,heq⟩:=List.mem_map.mp h
       rw [←heq]
       exact H2.2 H.2.2 f hf








end RR1296D3TowerListCore

namespace RR1296D3TernaryCoordinates
def encode (e:Fin 5→Fin 3) : Fin 243 :=
 ⟨(e 0).val+3*(e 1).val+9*(e 2).val+27*(e 3).val+81*(e 4).val, by
   have h0:=(e 0).isLt
   have h1:=(e 1).isLt
   have h2:=(e 2).isLt
   have h3:=(e 3).isLt
   have h4:=(e 4).isLt
   omega⟩
def decode (n:Fin 243) (j:Fin 5) : Fin 3 :=
 ⟨(n.val / 3^j.val)%3, Nat.mod_lt _ (by decide)⟩
theorem decode_encode (e:Fin 5→Fin 3) : decode (encode e)=e := by
 funext j
 have hj : j=0∨j=1∨j=2∨j=3∨j=4 := by
   have h:=j.isLt
   omega
 rcases hj with h|h|h|h|h <;> subst j <;> apply Fin.ext
 all_goals
   have h0:=(e 0).isLt
   have h1:=(e 1).isLt
   have h2:=(e 2).isLt
   have h3:=(e 3).isLt
   have h4:=(e 4).isLt
   simp only [decode,encode]
 · change ((e 0).val+3*(e 1).val+9*(e 2).val+27*(e 3).val+81*(e 4).val)/1%3=(e 0).val
   omega
 · change ((e 0).val+3*(e 1).val+9*(e 2).val+27*(e 3).val+81*(e 4).val)/3%3=(e 1).val
   omega
 · change ((e 0).val+3*(e 1).val+9*(e 2).val+27*(e 3).val+81*(e 4).val)/9%3=(e 2).val
   omega
 · change ((e 0).val+3*(e 1).val+9*(e 2).val+27*(e 3).val+81*(e 4).val)/27%3=(e 3).val
   omega
 · change ((e 0).val+3*(e 1).val+9*(e 2).val+27*(e 3).val+81*(e 4).val)/81%3=(e 4).val
   omega
theorem encode_decode (n:Fin 243) : encode (decode n)=n := by
 apply Fin.ext
 have hn:=n.isLt
 simp only [encode,decode]
 change n.val/1%3+3*(n.val/3%3)+9*(n.val/9%3)+27*(n.val/27%3)+81*(n.val/81%3)=n.val
 omega
def exponentList : List (Fin 5→Fin 3) := (List.finRange 243).map decode
theorem exponentList_complete (e : Fin 5→Fin 3) : e∈exponentList := by
 apply List.mem_map.mpr
 exact ⟨encode e,List.mem_finRange _,decode_encode e⟩
theorem exponentList_nodup : exponentList.Nodup := by
 apply List.nodup_iff_pairwise_ne.mpr
 apply List.pairwise_map.mpr
 apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange 243))
 intro a b hne heq
 apply hne
 have H := congrArg encode heq
 rwa [encode_decode,encode_decode] at H




end RR1296D3TernaryCoordinates

namespace RR1296D3IntegralInjectionCore
open Lean.Grind RR1296D3FiveCharacterCore
variable {R:Type}[Field R]
theorem fixed_int (P:R→Prop)(hP:FixedField P) (n:Int) : P (ci n) := by
 have h0 : P (0:R) := by
   have H := hP.sub 1 1 hP.one hP.one
   have he : (1:R)-1=0 := by grind
   rwa [he] at H
 have hh (k:Nat) : P (ci (Int.ofNat k)) := by
   induction k with
   | zero =>
     have H : ci (Int.ofNat 0)=(0:R) := Ring.intCast_zero
     rwa [H]
   | succ k ih =>
     have H : ci (Int.ofNat (k+1))=ci (Int.ofNat k)+(1:R) := by
       change ci (Int.ofNat k+1)=_
       calc
        ci (Int.ofNat k+1) = ci (Int.ofNat k)+ci (1:Int) := Ring.intCast_add _ _
        _ = _ := by have h1 : ci (1:Int)=(1:R) := Ring.intCast_ofNat 1; rw [h1]
     rw [H]
     exact fixed_add P hP _ _ ih hP.one
 cases n with
 | ofNat k => exact hh k
 | negSucc k =>
   have hneg : (ci (Int.negSucc k):R) = 0-ci (Int.ofNat (k+1)) := by
     change ci (-(Int.ofNat (k+1)))=_
     calc
      ci (-(Int.ofNat (k+1))) = -(ci (Int.ofNat (k+1)):R) := Ring.intCast_neg _
      _ = _ := by grind
   rw [hneg]
   exact hP.sub _ _ h0 (hh (k+1))

def coeff (im:R) (c d:(Fin 5→Fin 3)→Int) (e:Fin 5→Fin 3) : R :=
 ci (c e)+im*ci (d e)

end RR1296D3IntegralInjectionCore

namespace RR1296D3NormalEvalCore
open Lean.Grind RR1296D3EigenCore RR1296D3FiveRadicalCore RR1296D3FiveCharacterCore
open RR1296D3IntegralInjectionCore RR1296D3TernaryCoordinates
variable {R:Type}[Field R]
theorem coeff_sub (im:R)(c d c' d':(Fin 5→Fin 3)→Int)(e:Fin 5→Fin 3):
 coeff im (fun j=>c j-c' j) (fun j=>d j-d' j) e =
 coeff im c d e - coeff im c' d' e := by
 have h1 : (ci (c e-c' e):R)=ci (c e)-ci (c' e) := Ring.intCast_sub _ _
 have h2 : (ci (d e-d' e):R)=ci (d e)-ci (d' e) := Ring.intCast_sub _ _
 unfold coeff
 change ci (c e-c' e)+im*ci (d e-d' e)=_
 rw [h1,h2]
 grind
theorem rel_sub {I:Type} (v c d:I→R)(l:List I):
 rel v (fun j=>c j-d j) l=rel v c l-rel v d l := by
 induction l with
 | nil => simp only [rel]; grind
 | cons i l ih =>
   simp only [rel,ih]
   grind
theorem rel_congr {I:Type} (v c d:I→R)(l:List I)(h:∀ i∈l,c i=d i):
 rel v c l=rel v d l := by
 induction l with
 | nil => rfl
 | cons i l ih =>
   have hi := h i (by simp)
   have ht := ih (fun j hj=>h j (by simp [hj]))
   simp only [rel,hi,ht]

abbrev Normal := (Fin 5→Fin 3)→Int×Int
def evalNormal (im:R)(a:Fin 5→R)(c:Normal):R :=
 rel (m5 a) (coeff im (fun e=>(c e).1) (fun e=>(c e).2)) exponentList
def subNormal (c d:Normal):Normal := fun e=>((c e).1-(d e).1,(c e).2-(d e).2)
theorem eval_sub (im:R)(a:Fin 5→R)(c d:Normal):
 evalNormal im a (subNormal c d)=evalNormal im a c-evalNormal im a d := by
 unfold evalNormal
 rw [← rel_sub]
 apply rel_congr
 intro e he
 exact coeff_sub im (fun e=>(c e).1) (fun e=>(c e).2) (fun e=>(d e).1) (fun e=>(d e).2) e

end RR1296D3NormalEvalCore

namespace RR1296D3TowerNormalBridge
open Lean.Grind RR1296D3EigenCore RR1296D3FiveCharacterCore RR1296D3IntegralInjectionCore
open RR1296D3FiveRadicalCore RR1296D3TowerNoClassCore RR1296D3TowerListCore
open RR1296D3TernaryCoordinates RR1296D3NormalEvalCore
variable {R:Type}[Field R]

-- Literal finite index-order identity, not a numerical algebra sample.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem prefix_encoded : (prefixList 5).map encode=List.finRange 243:=by
 decide

theorem prefix_exact : prefixList 5=exponentList:=by
 have H:=congrArg (List.map decode) prefix_encoded
 rw [List.map_map] at H
 have heq: decode ∘ encode = id:=by
   funext e
   exact decode_encode e
 rw [heq,List.map_id] at H
 exact H

theorem monomials_independent_by_tower (P:R→Prop)(hP:FixedField P)(a r:Fin 5→R)
 (hr:∀ j,r j≠0)(hpr:∀ j,P (r j))(ha:∀ j,(a j)^3=r j)
 (ζ:R)(hζ:P ζ)(hz:ζ^2+ζ+1=0)(hz1:ζ≠1)(hind:NoClass P r 0)
 (c:(Fin 5→Fin 3)→R)(hc:∀ e,P (c e))
 (H:rel (m5 a) c exponentList=0):
 ∀ e,c e=0:=by
 have hh:=prefix_independent P hP a r hr hpr ha ζ hζ hz hz1 hind 5 (by decide) c hc
 rw [prefix_exact] at hh
 exact fun e=>hh.2 H e (exponentList_complete e)

/-- The previous normal-coordinate ring is injectively evaluated into
the given ambient field by the new elementary cubic tower proof.
No Galois or splitting-field theorem here. -/
theorem normal_eval_injective_tower (P:R→Prop)(hP:FixedField P)(a r:Fin 5→R)
 (hr:∀ j,r j≠0)(hpr:∀ j,P (r j))(ha:∀ j,(a j)^3=r j)
 (ζ im:R)(hζ:P ζ)(hz:ζ^2+ζ+1=0)(hz1:ζ≠1)(hind:NoClass P r 0)
 (hiP:P im)(hi : ∀ v w:Int,ci v+im*ci w=0→v=0∧w=0):
 Function.Injective (evalNormal im a):=by
 intro c d he
 have hs:=eval_sub im a c d
 rw [he] at hs
 have H:evalNormal im a (subNormal c d)=0:=by grind
 let coeffs:=coeff im (fun e=>((subNormal c d) e).1) (fun e=>((subNormal c d) e).2)
 have hp:∀ e,P (coeffs e):=by
   intro e
   unfold coeffs coeff
   exact fixed_add P hP _ _ (fixed_int P hP _) (hP.mul _ _ hiP (fixed_int P hP _))
 have h0:=monomials_independent_by_tower P hP a r hr hpr ha ζ hζ hz hz1 hind coeffs hp H
 funext e
 have h1:=hi _ _ (h0 e)
 apply Prod.ext
 · have H1:=h1.1
   change (c e).1-(d e).1=0 at H1
   omega
 · have H2:=h1.2
   change (c e).2-(d e).2=0 at H2
   omega




end RR1296D3TowerNormalBridge

namespace RR1296D3ActualGridInjection
open Lean.Grind RR1296D3IntegralInjectionCore RR1296D3NormalEvalCore RR1296D3TowerNoClassCore
open RR1296D3TowerNormalBridge RR1296D3ActualBiquadratic RR1296D3FractionCore RR1296D3YGridCore
variable {R:Type}[Field R]

/-- The exact 486-coordinate evalNormal is injective on the *actual*
integer Y grid in every characteristic-zero ambient field containing
the indicated roots. No Galois fixed-field, no abstract cube-class
independence, no AdjoinRoot basis, and no arbitrary-prime premise. -/
theorem actual_grid_normal_injective
 (t:Nat→Int)(i ζ:R)(a:Fin 5→R)
 (hcast:Function.Injective (ci (R:=R)))
 (hi:i^2=(-1:R))(hz:ζ^2+ζ+1=0)
 (ha:∀ j,(a j)^3=ci (rad t j.val)):
 Function.Injective (evalNormal i a):=by
 let P:=Biquad i ζ
 let r:Fin 5→R:=fun j=>ci (rad t j.val)
 have H:=biquad_setup hcast i ζ hi hz
 have hr:∀ j,r j≠0:=fun j=>ci_nonzero hcast _ (every_rad_nonzero t j.val j.isLt)
 have hpr:∀ j,P (r j):=fun j=>H.2.2.2 _
 have hind:NoClass P r 0:=by
   intro e _ x hx he
   exact biquad_actual_no_class hcast i ζ hi hz t e x hx he
 have hz1:ζ≠1:=by
   intro h1
   rw [h1] at hz
   have H0:(3:R)=0:=by grind
   rw [←ci_three] at H0
   exact ci_nonzero hcast 3 (by decide) H0
 exact normal_eval_injective_tower P H.1 a r hr hpr ha ζ i H.2.2.1 hz hz1 hind H.2.1
   (imaginary_coords hcast i hi)


end RR1296D3ActualGridInjection


namespace RR1296D3EigenCore
open Lean.Grind
variable {R I : Type} [Field R]
theorem rel_zero (v c : I → R) (l : List I)
    (hc : ∀ i ∈ l, c i=0) : rel v c l=0 := by
 induction l with
 | nil => rfl
 | cons a l ih =>
   have h1 := hc a (by simp)
   have h2 := ih (fun i hi=>hc i (by simp [hi]))
   simp only [rel,h1,h2]
   grind

end RR1296D3EigenCore
namespace RR1296D3RawMonomialCore
open Lean.Grind RR1296D3EigenCore RR1296D3FiveRadicalCore RR1296D3IntegralInjectionCore
open RR1296D3TernaryCoordinates RR1296D3NormalEvalCore
variable {R:Type} [Field R]

/-- Integer power product in the exact order (u, A0, A1, A2, A3). -/
def pInt (r:Fin 5→Int)(e:Fin 5→Nat):Int :=
 (r 0)^e 0*(r 1)^e 1*(r 2)^e 2*(r 3)^e 3*(r 4)^e 4
theorem cast_pInt (r:Fin 5→Int)(e:Fin 5→Nat):
 (ci (pInt r e):R)=p5 (fun j=>ci (r j)) e := by
 have hm (x y:Int) : (ci (x*y):R)=ci x*ci y := Ring.intCast_mul x y
 have hp (x:Int)(n:Nat) : (ci (x^n):R)=(ci x)^n := Ring.intCast_pow x n
 unfold pInt p5
 rw [hm,hm,hm,hm,hp,hp,hp,hp,hp]

def residueE (e:Fin 5→Nat) : Fin 5→Fin 3 := fun j=>⟨e j%3,Nat.mod_lt _ (by decide)⟩
def quotientE (e:Fin 5→Nat) : Fin 5→Nat := fun j=>e j/3

theorem power_reduce (a b:R)(h:a^3=b)(n:Nat):
 a^n=a^(n%3)*b^(n/3) := by
 have he : n=n%3+3*(n/3) := (Nat.mod_add_div n 3).symm
 calc
  a^n = a^(n%3+3*(n/3)) := congrArg (fun k:Nat=>a^k) he
  _ = a^(n%3)*a^(3*(n/3)) := Semiring.pow_add _ _ _
  _ = _ := by
    have H (k:Nat):a^(3*k)=b^k := by
      induction k with
      | zero => simp only [Nat.mul_zero,Semiring.pow_zero]
      | succ k ih =>
        rw [Nat.mul_succ,Semiring.pow_add,h,ih,show k+1=k+1 from rfl,Semiring.pow_add]
        grind
    rw [H]

theorem p5_reduce (a:Fin 5→R)(r:Fin 5→Int)(h:∀ j,(a j)^3=ci (r j))(e:Fin 5→Nat):
 p5 a e = m5 a (residueE e) * ci (pInt r (quotientE e)) := by
 rw [cast_pInt]
 unfold m5 p5 digits residueE quotientE
 have H0:=power_reduce (a 0) (ci (r 0)) (h 0) (e 0)
 have H1:=power_reduce (a 1) (ci (r 1)) (h 1) (e 1)
 have H2:=power_reduce (a 2) (ci (r 2)) (h 2) (e 2)
 have H3:=power_reduce (a 3) (ci (r 3)) (h 3) (e 3)
 have H4:=power_reduce (a 4) (ci (r 4)) (h 4) (e 4)
 simp only [H0,H1,H2,H3,H4]
 grind

def imagSign (n:Nat):Int := if n%4<2 then 1 else -1
theorem imag_reduce (i:R)(hi:i^2=(-1:R))(n:Nat):
 i^n = ci (imagSign n) * (if n%2=0 then 1 else i) := by
 have hi4 : i^4=(1:R) := by grind
 have hpow (k:Nat):i^(4*k)=1 := by
   induction k with
   | zero => simp only [Nat.mul_zero,Semiring.pow_zero]
   | succ k ih =>
     rw [Nat.mul_succ,Semiring.pow_add,hi4,ih]; grind
 have hn:n=n%4+4*(n/4):=(Nat.mod_add_div n 4).symm
 have hred : i^n=i^(n%4) := by
   calc
    _ = i^(n%4+4*(n/4)) := congrArg (fun k:Nat=>i^k) hn
    _ = i^(n%4)*i^(4*(n/4)) := Semiring.pow_add _ _ _
    _ = _ := by rw [hpow]; grind
 rw [hred]
 have hr : n%4=0∨n%4=1∨n%4=2∨n%4=3 := by
   have H:=Nat.mod_lt n (by decide : 0<4)
   omega
 have hc1 : (ci (1:Int):R)=1 := Ring.intCast_ofNat 1
 have hcn : (ci (-1:Int):R)=(-1:R) := by
   calc
    _ = -(ci (1:Int):R) := Ring.intCast_neg 1
    _ = _ := by rw [hc1]
 rcases hr with h|h|h|h
 · have hm:n%2=0:=by omega
   simp only [imagSign,h,hm,if_pos, hc1]
   grind
 · have hm:n%2≠0:=by omega
   simp only [imagSign,h,hm,if_neg,hc1]
   grind
 · have hm:n%2=0:=by omega
   simp only [imagSign,h,hm,if_pos,hcn]
   grind
 · have hm:n%2≠0:=by omega
   simp only [imagSign,h,hm,if_neg,hcn]
   grind

structure Raw where
 c:Int
 ipow:Nat
 exp:Fin 5→Nat
def rawEval (i:R)(a:Fin 5→R)(m:Raw):R :=
 ci m.c*i^m.ipow*p5 a m.exp
def rawScale (r:Fin 5→Int)(m:Raw):Int :=
 m.c*imagSign m.ipow*pInt r (quotientE m.exp)
def rawPair (r:Fin 5→Int)(m:Raw):Int×Int :=
 if m.ipow%2=0 then (rawScale r m,0) else (0,rawScale r m)
def pairEval (i:R)(c:Int×Int):R := ci c.1+i*ci c.2

theorem raw_reduce (i:R)(a:Fin 5→R)(r:Fin 5→Int)
 (hi:i^2=(-1:R))(ha:∀ j,(a j)^3=ci (r j))(m:Raw):
 rawEval i a m=pairEval i (rawPair r m)*m5 a (residueE m.exp) := by
 unfold rawEval rawPair
 rw [imag_reduce i hi,p5_reduce a r ha]
 have hm (x y:Int) : (ci (x*y):R)=ci x*ci y := Ring.intCast_mul x y
 have h0 : (ci (0:Int):R)=0 := Ring.intCast_zero
 by_cases h:m.ipow%2=0
 · simp only [h,if_pos,pairEval,Prod.fst,Prod.snd,h0,rawScale,hm]
   grind
 · simp only [h,if_neg,pairEval,Prod.fst,Prod.snd,h0,rawScale,hm]
   grind





end RR1296D3RawMonomialCore

namespace RR1296D3RawListCore
open Lean.Grind RR1296D3EigenCore RR1296D3FiveRadicalCore RR1296D3IntegralInjectionCore
open RR1296D3TernaryCoordinates RR1296D3NormalEvalCore RR1296D3RawMonomialCore
variable {R:Type} [Field R]
def zeroNormal : Normal := fun _=>(0,0)
def addNormal (c d:Normal):Normal:=fun e=>((c e).1+(d e).1,(c e).2+(d e).2)
def single (e:Fin 5→Fin 3)(ab:Int×Int):Normal :=
 fun j=>if encode j=encode e then ab else (0,0)
theorem encode_inj : Function.Injective encode := by
 intro a b h
 have H:=congrArg decode h
 rwa [decode_encode,decode_encode] at H
theorem single_eq (e:Fin 5→Fin 3)(ab:Int×Int) : single e ab e=ab := by
 simp [single]
theorem single_ne (e j:Fin 5→Fin 3)(ab:Int×Int)(hne:j≠e):single e ab j=(0,0) := by
 have H:encode j≠encode e:=fun h=>hne (encode_inj h)
 simp [single,H]
theorem eval_zero (i:R)(a:Fin 5→R):evalNormal i a zeroNormal=0 := by
 unfold evalNormal
 apply rel_zero
 intro e he
 have hz:(ci (0:Int):R)=0:=Ring.intCast_zero
 change ci (0:Int)+i*ci (0:Int)=0
 rw [hz]
 grind
theorem rel_add {I:Type}(v c d:I→R)(l:List I):
 rel v (fun e=>c e+d e) l=rel v c l+rel v d l := by
 induction l with
 | nil => simp only [rel]; grind
 | cons a l ih => simp only [rel,ih]; grind
theorem coeff_add (i:R)(c d:Normal)(e:Fin 5→Fin 3):
 coeff i (fun j=>(addNormal c d j).1) (fun j=>(addNormal c d j).2) e =
 coeff i (fun j=>(c j).1) (fun j=>(c j).2) e +
 coeff i (fun j=>(d j).1) (fun j=>(d j).2) e := by
 have hm (x y:Int):(ci (x+y):R)=ci x+ci y:=Ring.intCast_add x y
 simp only [coeff,addNormal,hm]
 grind
theorem eval_add (i:R)(a:Fin 5→R)(c d:Normal):
 evalNormal i a (addNormal c d)=evalNormal i a c+evalNormal i a d := by
 unfold evalNormal
 rw [← rel_add]
 apply rel_congr
 intro e he
 exact coeff_add i c d e

theorem rel_single_absent (i:R)(a:Fin 5→R)(e:Fin 5→Fin 3)(ab:Int×Int)(l:List (Fin 5→Fin 3))
 (habs:e∉l) :
 rel (m5 a) (coeff i (fun j=>(single e ab j).1) (fun j=>(single e ab j).2)) l=0 := by
 apply rel_zero
 intro j hj
 have hje:j≠e:=by intro h; subst j; exact habs hj
 have hz:(ci (0:Int):R)=0:=Ring.intCast_zero
 have H:=single_ne e j ab hje
 change ci ((single e ab j).1)+i*ci ((single e ab j).2)=0
 rw [H,hz]
 grind

theorem rel_single_present (i:R)(a:Fin 5→R)(e:Fin 5→Fin 3)(ab:Int×Int)(l:List (Fin 5→Fin 3))
 (hl:l.Nodup)(he:e∈l) :
 rel (m5 a) (coeff i (fun j=>(single e ab j).1) (fun j=>(single e ab j).2)) l=
 pairEval i ab*m5 a e := by
 induction l with
 | nil => simp at he
 | cons j l ih =>
   have hnd:=List.nodup_cons.mp hl
   rcases List.mem_cons.mp he with hj|ht
   · subst j
     have ht:=rel_single_absent i a e ab l hnd.1
     simp only [rel,ht,coeff,single_eq,pairEval]
     grind
   · have hje:j≠e:=by intro h; subst j; exact hnd.1 ht
     have h0:(ci (0:Int):R)=0:=Ring.intCast_zero
     have H:=single_ne e j ab hje
     have tail:=ih hnd.2 ht
     simp only [rel,tail,coeff,H,h0]
     grind
theorem eval_single (i:R)(a:Fin 5→R)(e:Fin 5→Fin 3)(ab:Int×Int):
 evalNormal i a (single e ab)=pairEval i ab*m5 a e :=
 rel_single_present i a e ab exponentList exponentList_nodup (exponentList_complete e)

def rawListEval (i:R)(a:Fin 5→R):List Raw→R
 | []=>0
 | m::l=>rawEval i a m+rawListEval i a l
def normalize (r:Fin 5→Int):List Raw→Normal
 | []=>zeroNormal
 | m::l=>addNormal (single (residueE m.exp) (rawPair r m)) (normalize r l)

/-- Integer normal-form coefficients are literally the same for complex
and residue evaluation; no computational enumeration of determinants. -/
theorem normalize_eval (i:R)(a:Fin 5→R)(r:Fin 5→Int)
 (hi:i^2=(-1:R))(ha:∀ j,(a j)^3=ci (r j))(l:List Raw):
 rawListEval i a l=evalNormal i a (normalize r l) := by
 induction l with
 | nil => exact (eval_zero i a).symm
 | cons m l ih =>
   simp only [rawListEval,normalize,eval_add,eval_single,← ih]
   rw [raw_reduce i a r hi ha]

theorem raw_zero_transport {K:Type}[Field K]
 (i:R)(j:K)(a:Fin 5→R)(b:Fin 5→K)(r:Fin 5→Int)
 (hi:i^2=(-1:R))(hj:j^2=(-1:K))
 (ha:∀ k,(a k)^3=ci (r k))(hb:∀ k,(b k)^3=ci (r k))
 (hinj:Function.Injective (evalNormal i a)) (l:List Raw)
 (hz:rawListEval i a l=0):rawListEval j b l=0 := by
 have h:=normalize_eval i a r hi ha l
 rw [hz] at h
 have H:=hinj (h.symm.trans (eval_zero i a).symm)
 rw [normalize_eval j b r hj hb l,H,eval_zero]











end RR1296D3RawListCore

namespace RR1296D3ExprCore
open Lean.Grind RR1296D3FiveRadicalCore RR1296D3IntegralInjectionCore RR1296D3NormalEvalCore
open RR1296D3RawMonomialCore RR1296D3RawListCore
variable {R:Type} [Field R]
def rawMul (m n:Raw):Raw := ⟨m.c*n.c,m.ipow+n.ipow,fun j=>m.exp j+n.exp j⟩
def rawNeg (m:Raw):Raw := ⟨-m.c,m.ipow,m.exp⟩
theorem eval_raw_mul (i:R)(a:Fin 5→R)(m n:Raw):
 rawEval i a (rawMul m n)=rawEval i a m*rawEval i a n := by
 have hm (x y:Int):(ci (x*y):R)=ci x*ci y:=Ring.intCast_mul x y
 simp only [rawEval,rawMul,hm,Semiring.pow_add,p5_add]
 grind
theorem eval_raw_neg (i:R)(a:Fin 5→R)(m:Raw):
 rawEval i a (rawNeg m)= -rawEval i a m := by
 have hn (x:Int):(ci (-x):R)=-(ci x):=Ring.intCast_neg x
 simp only [rawEval,rawNeg,hn]
 grind
theorem eval_append (i:R)(a:Fin 5→R)(l m:List Raw):
 rawListEval i a (l++m)=rawListEval i a l+rawListEval i a m := by
 induction l with
 | nil => simp only [List.nil_append,rawListEval]; grind
 | cons b l ih => simp only [List.cons_append,rawListEval,ih]; grind
theorem eval_map_neg (i:R)(a:Fin 5→R)(l:List Raw):
 rawListEval i a (l.map rawNeg)= -rawListEval i a l := by
 induction l with
 | nil => simp only [List.map_nil,rawListEval]; grind
 | cons m l ih => simp only [List.map_cons,rawListEval,eval_raw_neg,ih]; grind
theorem eval_map_mul (i:R)(a:Fin 5→R)(n:Raw)(l:List Raw):
 rawListEval i a (l.map (rawMul n))=rawEval i a n*rawListEval i a l := by
 induction l with
 | nil => simp only [List.map_nil,rawListEval]; grind
 | cons m l ih => simp only [List.map_cons,rawListEval,eval_raw_mul,ih]; grind
def multiply : List Raw→List Raw→List Raw
 | [],_=>[]
 | m::l,n=>(n.map (rawMul m))++multiply l n
theorem eval_multiply (i:R)(a:Fin 5→R)(l m:List Raw):
 rawListEval i a (multiply l m)=rawListEval i a l*rawListEval i a m := by
 induction l with
 | nil => simp only [multiply,rawListEval]; grind
 | cons n l ih => simp only [multiply,eval_append,eval_map_mul,ih,rawListEval]; grind

inductive Expr where
 | atom:Raw→Expr
 | add:Expr→Expr→Expr
 | neg:Expr→Expr
 | mul:Expr→Expr→Expr
def evalExpr (i:R)(a:Fin 5→R):Expr→R
 | .atom m=>rawEval i a m
 | .add p q=>evalExpr i a p+evalExpr i a q
 | .neg p=> -evalExpr i a p
 | .mul p q=>evalExpr i a p*evalExpr i a q
def compileExpr:Expr→List Raw
 | .atom m=>[m]
 | .add p q=>compileExpr p++compileExpr q
 | .neg p=>(compileExpr p).map rawNeg
 | .mul p q=>multiply (compileExpr p) (compileExpr q)
theorem compile_eval (i:R)(a:Fin 5→R)(e:Expr):
 rawListEval i a (compileExpr e)=evalExpr i a e := by
 induction e with
 | atom m=>simp only [compileExpr,rawListEval,evalExpr]; grind
 | add p q hp hq=>simp only [compileExpr,eval_append,hp,hq,evalExpr]
 | neg p hp=>simp only [compileExpr,eval_map_neg,hp,evalExpr]
 | mul p q hp hq=>simp only [compileExpr,eval_multiply,hp,hq,evalExpr]
def const (n:Int):Expr:=.atom ⟨n,0,fun _=>0⟩
def imag : Expr := .atom ⟨1,1,fun _=>0⟩
def gen (j:Fin 5):Expr := .atom ⟨1,0,fun k=>if k=j then 1 else 0⟩
def power (x:Expr):Nat→Expr
 | 0=>const 1
 | n+1=>.mul (power x n) x
theorem eval_const (i:R)(a:Fin 5→R)(n:Int):evalExpr i a (const n)=ci n := by
 simp only [evalExpr,const,rawEval,p5,Semiring.pow_zero]; grind
theorem eval_imag (i:R)(a:Fin 5→R):evalExpr i a imag=i := by
 have h1:(ci (1:Int):R)=1:=Ring.intCast_ofNat 1
 simp only [evalExpr,imag,rawEval,p5,Semiring.pow_zero,h1]
 grind
theorem eval_gen (i:R)(a:Fin 5→R)(j:Fin 5):evalExpr i a (gen j)=a j := by
 have h1:(ci (1:Int):R)=1:=Ring.intCast_ofNat 1
 have hj:j=0∨j=1∨j=2∨j=3∨j=4:=by have h:=j.isLt; omega
 rcases hj with h|h|h|h|h <;> subst j
 all_goals simp only [evalExpr,gen,rawEval,p5,h1,Semiring.pow_zero]
 all_goals
   try simp (config:={decide:=true})
   grind
theorem eval_power (i:R)(a:Fin 5→R)(e:Expr)(n:Nat):
 evalExpr i a (power e n)=(evalExpr i a e)^n := by
 induction n with
 | zero =>
   rw [power,eval_const,Semiring.pow_zero]
   exact Ring.intCast_ofNat 1
 | succ n ih =>
   simp only [power,evalExpr,ih]
   rw [show n+1=n+1 from rfl,Semiring.pow_add]
   grind

/-- Any expression formed by integral arithmetic in precisely the six
source generators transports nonvanishing from the residue field. -/
theorem expr_nonzero_transport {K:Type}[Field K]
 (i:R)(j:K)(a:Fin 5→R)(b:Fin 5→K)(r:Fin 5→Int)
 (hi:i^2=(-1:R))(hj:j^2=(-1:K))
 (ha:∀ k,(a k)^3=ci (r k))(hb:∀ k,(b k)^3=ci (r k))
 (hinj:Function.Injective (evalNormal i a)) (e:Expr)
 (hn:evalExpr j b e≠0):evalExpr i a e≠0 := by
 intro hz
 apply hn
 have h:=raw_zero_transport i j a b r hi hj ha hb hinj (compileExpr e) ((compile_eval i a e).trans hz)
 rw [compile_eval] at h
 exact h












end RR1296D3ExprCore

namespace RR1296D3NormalOperations
open Lean.Grind RR1296D3EigenCore RR1296D3IntegralInjectionCore RR1296D3FiveRadicalCore
open RR1296D3NormalEvalCore RR1296D3RawMonomialCore RR1296D3RawListCore RR1296D3TernaryCoordinates RR1296D3ExprCore
variable {R:Type} [Field R]
def expandOn (c:Normal):List (Fin 5→Fin 3)→List Raw
 | []=>[]
 | e::l=>⟨(c e).1,0,digits e⟩::⟨(c e).2,1,digits e⟩::expandOn c l
def expand (c:Normal):List Raw:=expandOn c exponentList
theorem expandOn_eval (i:R)(a:Fin 5→R)(c:Normal)(l:List (Fin 5→Fin 3)):
 rawListEval i a (expandOn c l) =
 rel (m5 a) (coeff i (fun e=>(c e).1) (fun e=>(c e).2)) l := by
 induction l with
 | nil=>rfl
 | cons e l ih =>
   simp only [expandOn,rawListEval,rawEval,ih,rel,coeff,Semiring.pow_zero,m5]
   grind
theorem expand_eval (i:R)(a:Fin 5→R)(c:Normal):
 rawListEval i a (expand c)=evalNormal i a c :=
 expandOn_eval i a c exponentList

def mulNormal (r:Fin 5→Int)(c d:Normal):Normal :=
 normalize r (multiply (expand c) (expand d))
def negNormal (c:Normal):Normal:=fun e=>(-(c e).1,-(c e).2)
def intNormal (n:Int):Normal:=single (fun _=>0) (n,0)
def imagNormal : Normal:=single (fun _=>0) (0,1)
def radicalNormal (j:Fin 5):Normal:=
 single (fun k=>if k=j then 1 else 0) (1,0)
theorem eval_mul (i:R)(a:Fin 5→R)(r:Fin 5→Int)
 (hi:i^2=(-1:R))(ha:∀ j,(a j)^3=ci (r j))(c d:Normal):
 evalNormal i a (mulNormal r c d)=evalNormal i a c*evalNormal i a d := by
 unfold mulNormal
 rw [← normalize_eval i a r hi ha,eval_multiply,expand_eval,expand_eval]
theorem eval_neg (i:R)(a:Fin 5→R)(c:Normal):
 evalNormal i a (negNormal c)= -evalNormal i a c := by
 have h0:(ci (0:Int):R)=0:=Ring.intCast_zero
 have hz : negNormal c=subNormal zeroNormal c:=by
   funext e
   simp [negNormal,subNormal,zeroNormal]
 rw [hz,eval_sub,eval_zero]
 grind
theorem eval_int (i:R)(a:Fin 5→R)(n:Int):
 evalNormal i a (intNormal n)=ci n := by
 unfold intNormal
 rw [eval_single]
 have hz:(ci (0:Int):R)=0:=Ring.intCast_zero
 simp only [pairEval,hz,m5,digits,p5]
 have h0:(0:Fin 3).val=0:=rfl
 rw [h0]
 simp only [Semiring.pow_zero]
 grind
theorem eval_imag_normal (i:R)(a:Fin 5→R):evalNormal i a imagNormal=i := by
 unfold imagNormal
 rw [eval_single]
 have hz:(ci (0:Int):R)=0:=Ring.intCast_zero
 have ho:(ci (1:Int):R)=1:=Ring.intCast_ofNat 1
 simp only [pairEval,hz,ho,m5,digits,p5]
 have h0:(0:Fin 3).val=0:=rfl
 rw [h0]
 simp only [Semiring.pow_zero]
 grind
theorem eval_radical (i:R)(a:Fin 5→R)(j:Fin 5):evalNormal i a (radicalNormal j)=a j := by
 unfold radicalNormal
 rw [eval_single]
 have hz:(ci (0:Int):R)=0:=Ring.intCast_zero
 have ho:(ci (1:Int):R)=1:=Ring.intCast_ofNat 1
 have hj:j=0∨j=1∨j=2∨j=3∨j=4:=by have h:=j.isLt;omega
 rcases hj with h|h|h|h|h <;> subst j
 all_goals simp only [pairEval,hz,ho,m5,digits,p5]
 all_goals
   try simp (config:={decide:=true})
   grind







end RR1296D3NormalOperations

namespace RR1296D3ActualRing
open Lean.Grind RR1296D3IntegralInjectionCore RR1296D3NormalEvalCore
open RR1296D3RawListCore RR1296D3NormalOperations
variable {R:Type} [Field R]
def npowNormal (r:Fin 5→Int)(a:Normal):Nat→Normal
 | 0=>intNormal 1
 | n+1=>mulNormal r (npowNormal r a n) a
theorem int_zero_normal : intNormal 0=zeroNormal := by
 funext e
 simp [intNormal,single,zeroNormal]

/-- Ring operations independent of complex choices, proved by one
injective evaluation. The commuting residue evaluation is separately
proved by the same exact monomial normalization. -/
def normalCommRing (r:Fin 5→Int)(i:R)(a:Fin 5→R)
 (hi:i^2=(-1:R))(ha:∀ j,(a j)^3=ci (r j))
 (hinj:Function.Injective (evalNormal i a)) : CommRing Normal where
 toAdd := ⟨addNormal⟩
 toMul := ⟨mulNormal r⟩
 natCast := ⟨fun n=>intNormal (Int.ofNat n)⟩
 ofNat := fun n=>⟨intNormal (Int.ofNat n)⟩
 nsmul := ⟨fun n c=>mulNormal r (intNormal (Int.ofNat n)) c⟩
 npow := ⟨npowNormal r⟩
 add_zero := by
   intro c
   apply hinj
   change evalNormal i a (addNormal c (intNormal 0))=evalNormal i a c
   rw [int_zero_normal,eval_add,eval_zero]
   grind
 add_comm := by
   intro c d
   apply hinj
   change evalNormal i a (addNormal c d)=evalNormal i a (addNormal d c)
   rw [eval_add,eval_add]
   grind
 add_assoc := by
   intro c d e
   apply hinj
   change evalNormal i a (addNormal (addNormal c d) e)=evalNormal i a (addNormal c (addNormal d e))
   simp only [eval_add]
   grind
 mul_assoc := by
   intro c d e
   apply hinj
   change evalNormal i a (mulNormal r (mulNormal r c d) e)=evalNormal i a (mulNormal r c (mulNormal r d e))
   simp only [eval_mul i a r hi ha]
   grind
 mul_one := by
   intro c
   apply hinj
   change evalNormal i a (mulNormal r c (intNormal 1))=evalNormal i a c
   rw [eval_mul i a r hi ha,eval_int]
   have h1 : (ci (1:Int):R)=1:=Ring.intCast_ofNat 1
   rw [h1]
   grind
 one_mul := by
   intro c
   apply hinj
   change evalNormal i a (mulNormal r (intNormal 1) c)=evalNormal i a c
   rw [eval_mul i a r hi ha,eval_int]
   have h1 : (ci (1:Int):R)=1:=Ring.intCast_ofNat 1
   rw [h1]
   grind
 left_distrib := by
   intro c d e
   apply hinj
   change evalNormal i a (mulNormal r c (addNormal d e))=evalNormal i a (addNormal (mulNormal r c d) (mulNormal r c e))
   simp only [eval_mul i a r hi ha,eval_add]
   grind
 right_distrib := by
   intro c d e
   apply hinj
   change evalNormal i a (mulNormal r (addNormal c d) e)=evalNormal i a (addNormal (mulNormal r c e) (mulNormal r d e))
   simp only [eval_mul i a r hi ha,eval_add]
   grind
 zero_mul := by
   intro c
   apply hinj
   change evalNormal i a (mulNormal r (intNormal 0) c)=evalNormal i a (intNormal 0)
   rw [int_zero_normal,eval_mul i a r hi ha,eval_zero]
   grind
 mul_zero := by
   intro c
   apply hinj
   change evalNormal i a (mulNormal r c (intNormal 0))=evalNormal i a (intNormal 0)
   rw [int_zero_normal,eval_mul i a r hi ha,eval_zero]
   grind
 pow_zero := by intro a; rfl
 pow_succ := by intro a n; rfl
 ofNat_succ := by
   intro n
   apply hinj
   change evalNormal i a (intNormal (Int.ofNat (n+1)))=evalNormal i a (addNormal (intNormal (Int.ofNat n)) (intNormal 1))
   rw [eval_add,eval_int,eval_int,eval_int]
   change (ci (Int.ofNat n+1):R)=ci (Int.ofNat n)+ci (1:Int)
   exact Ring.intCast_add _ _
 ofNat_eq_natCast := by intros; rfl
 nsmul_eq_natCast_mul := by intros; rfl
 toNeg := ⟨negNormal⟩
 toSub := ⟨subNormal⟩
 intCast := ⟨intNormal⟩
 zsmul := ⟨fun n c=>mulNormal r (intNormal n) c⟩
 neg_add_cancel := by
   intro c
   apply hinj
   change evalNormal i a (addNormal (negNormal c) c)=evalNormal i a (intNormal 0)
   rw [eval_add,eval_neg,int_zero_normal,eval_zero]
   grind
 sub_eq_add_neg := by
   intro c d
   apply hinj
   change evalNormal i a (subNormal c d)=evalNormal i a (addNormal c (negNormal d))
   rw [eval_sub,eval_add,eval_neg]
   grind
 neg_zsmul := by
   intro n c
   apply hinj
   change evalNormal i a (mulNormal r (intNormal (-n)) c)=evalNormal i a (negNormal (mulNormal r (intNormal n) c))
   simp only [eval_mul i a r hi ha,eval_int,eval_neg]
   have hn:(ci (-n):R)=-(ci n):=Ring.intCast_neg n
   rw [hn]
   grind
 zsmul_natCast_eq_nsmul := by intros; rfl
 intCast_ofNat := by intros; rfl
 intCast_neg := by
   intro n
   apply hinj
   change evalNormal i a (intNormal (-n))=evalNormal i a (negNormal (intNormal n))
   rw [eval_int,eval_neg,eval_int]
   exact Ring.intCast_neg n
 mul_comm := by
   intro c d
   apply hinj
   change evalNormal i a (mulNormal r c d)=evalNormal i a (mulNormal r d c)
   simp only [eval_mul i a r hi ha]
   grind



end RR1296D3ActualRing

namespace RR1296D3SameRingMaps
open Lean.Grind RR1296D3NormalEvalCore RR1296D3NormalOperations
open RR1296D3RawListCore RR1296D3ActualRing RR1296D3IntegralInjectionCore

structure CoreHom (S K:Type)[CommRing S][CommRing K] where
 f:S→K
 map0:f 0=0
 map1:f 1=1
 mapAdd:∀ x y,f (x+y)=f x+f y
 mapMul:∀ x y,f (x*y)=f x*f y
 mapNeg:∀ x,f (-x)= -(f x)
 mapInt:∀ n:Int, f (@IntCast.intCast S Ring.intCast n)=@IntCast.intCast K Ring.intCast n

variable {R K:Type}[Field R][Field K]

/-- The same concrete polynomial coordinate ring maps into *both*
fields; only the first evaluation needs to be injective. -/
def evalCoreHom
 (r:Fin 5→Int)(i:R)(a:Fin 5→R)
 (hi:i^2=(-1:R))(ha:∀ j,(a j)^3=ci (r j))
 (hinj:Function.Injective (evalNormal i a))
 (j:K)(b:Fin 5→K)(hj:j^2=(-1:K))(hb:∀ k,(b k)^3=ci (r k)) :
 @CoreHom Normal K (normalCommRing r i a hi ha hinj) (inferInstance:CommRing K) := by
 letI : CommRing Normal := normalCommRing r i a hi ha hinj
 refine ⟨evalNormal j b,?_,?_,?_,?_,?_,?_⟩
 · change evalNormal j b (intNormal 0)=0
   rw [int_zero_normal,eval_zero]
 · change evalNormal j b (intNormal 1)=1
   rw [eval_int]
   exact Ring.intCast_ofNat 1
 · intro x y
   change evalNormal j b (addNormal x y)=_
   exact eval_add j b x y
 · intro x y
   change evalNormal j b (mulNormal r x y)=_
   exact eval_mul j b r hj hb x y
 · intro x
   change evalNormal j b (negNormal x)=_
   exact eval_neg j b x
 · intro n
   change evalNormal j b (intNormal n)=_
   exact eval_int j b n

theorem same_maps
 (r:Fin 5→Int)(i:R)(a:Fin 5→R)
 (hi:i^2=(-1:R))(ha:∀ j,(a j)^3=ci (r j))
 (hinj:Function.Injective (evalNormal i a))
 (j:K)(b:Fin 5→K)(hj:j^2=(-1:K))(hb:∀ k,(b k)^3=ci (r k)) :
 letI : CommRing Normal := normalCommRing r i a hi ha hinj
 ∃ f:CoreHom Normal R,∃ g:CoreHom Normal K,
 Function.Injective f.f ∧ f.f imagNormal=i ∧ g.f imagNormal=j ∧
 (∀ k,f.f (radicalNormal k)=a k) ∧ (∀ k,g.f (radicalNormal k)=b k) := by
 letI : CommRing Normal := normalCommRing r i a hi ha hinj
 refine ⟨evalCoreHom r i a hi ha hinj i a hi ha,evalCoreHom r i a hi ha hinj j b hj hb,?_,?_,?_,?_,?_⟩
 · exact hinj
 · exact eval_imag_normal i a
 · exact eval_imag_normal j b
 · exact fun k=>eval_radical i a k
 · exact fun k=>eval_radical j b k


end RR1296D3SameRingMaps

namespace RR1296D3GridSameRing
open Lean.Grind RR1296D3IntegralInjectionCore RR1296D3NormalEvalCore RR1296D3SameRingMaps
open RR1296D3YGridCore
variable {K R G:Type}[Field K][Field R]

def rGrid (t:Nat→Int)(j:Fin 5):Int := rad t j.val
def residueInt (j:Nat):Int :=
 match j with
 |0=>42704
 |1=>34722
 |2=>37144
 |3=>32094
 |4=>32783
 |_=>0
def residue (j:Fin 5):K := ci (residueInt j.val)

theorem ci_congr (hchar:(ci (100049:Int):K)=0)(a b:Int)
 (h:a%100049=b%100049): (ci a:K)=ci b := by
 have hd: (100049:Int)∣a-b :=
   Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
 obtain ⟨c,hc⟩:=hd
 have H:a=b+100049*c:=by omega
 have H1 : (ci (b+100049*c):K)=ci b+ci (100049*c) := Ring.intCast_add _ _
 have H2 : (ci (100049*c):K)=ci (100049:Int)*ci c := Ring.intCast_mul _ _
 rw [H,H1,H2,hchar]
 grind

theorem seed_cube_mod (j:Nat)(hj:j<5):
 (residueInt j)^3%100049=rad zeroInput j%100049 := by
 have H:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
 rcases H with H|H|H|H|H <;> subst j <;> decide

theorem actual_residue_cube (hchar:(ci (100049:Int):K)=0)(t:Nat→Int)(j:Fin 5):
 (residue j:K)^3=ci (rGrid t j) := by
 have hmod := (seed_cube_mod j.val j.isLt).trans (rad_sample t j.val j.isLt).symm
 have h := ci_congr hchar _ _ hmod
 have hp : (ci ((residueInt j.val)^3):K)=(ci (residueInt j.val))^3 := Ring.intCast_pow _ _
 rw [hp] at h
 exact h
theorem actual_residue_i (hchar:(ci (100049:Int):K)=0):
 (ci (17682:Int):K)^2=(-1:K) := by
 have hh: (17682:Int)^2%100049=(-1:Int)%100049:=by decide
 have H := ci_congr hchar _ _ hh
 have hp:(ci ((17682:Int)^2):K)=(ci (17682:Int))^2:=Ring.intCast_pow _ _
 have hn:(ci (-1:Int):K)=(-1:K):=by
   calc
    _ = -(ci (1:Int):K) := Ring.intCast_neg 1
    _ = _ := by have h1:(ci (1:Int):K)=1:=Ring.intCast_ofNat 1;rw [h1]
 rw [hp,hn] at H
 exact H

/-- Actual arbitrary integer-grid radicands and original C residue
generators. Construction of the first evaluation uses the explicit
normal-form injectivity result, not an asserted integral tower basis. -/
theorem actual_grid_same_maps
 (t:Nat→Int)(i:R)(a:Fin 5→R)
 (hi:i^2=(-1:R))(ha:∀ j,(a j)^3=ci (rGrid t j))
 (hinj:Function.Injective (evalNormal i a))
 (hchar:(ci (100049:Int):K)=0) :
 letI : CommRing Normal := RR1296D3ActualRing.normalCommRing (rGrid t) i a hi ha hinj
 ∃ f:CoreHom Normal R,∃ g:CoreHom Normal K,
 Function.Injective f.f ∧ f.f RR1296D3NormalOperations.imagNormal=i ∧
 g.f RR1296D3NormalOperations.imagNormal=ci (17682:Int) ∧
 (∀ k,f.f (RR1296D3NormalOperations.radicalNormal k)=a k) ∧
 (∀ k,g.f (RR1296D3NormalOperations.radicalNormal k)=residue k) := by
 exact same_maps (rGrid t) i a hi ha hinj _ residue (actual_residue_i hchar) (actual_residue_cube hchar t)





end RR1296D3GridSameRing




namespace RR1296D3GridMapsNoGalois
open Lean.Grind
open RR1296D3IntegralInjectionCore RR1296D3NormalEvalCore RR1296D3NormalOperations
open RR1296D3GridSameRing RR1296D3SameRingMaps RR1296D3YGridCore
variable {R K:Type}[Field R][Field K]

/-- Two maps from the identical actual 486-coordinate ring, with all
generators needed by the characteristic-zero chart lift. -/
theorem actual_grid_maps_without_galois
 (t:Nat→Int)(i ζ:R)(a:Fin 5→R)
 (hcast:Function.Injective (ci (R:=R)))
 (hi:i^2=(-1:R))(hz:ζ^2+ζ+1=0)
 (ha:∀ j,(a j)^3=ci (rGrid t j))
 (hchar:(ci (100049:Int):K)=0) :
 ∃ hinj : Function.Injective (evalNormal i a),
 letI : CommRing Normal := RR1296D3ActualRing.normalCommRing (rGrid t) i a hi ha hinj
 ∃ f:CoreHom Normal R,∃ g:CoreHom Normal K,
 Function.Injective f.f ∧ f.f imagNormal=i ∧ g.f imagNormal=ci (17682:Int) ∧
 (∀ k,f.f (radicalNormal k)=a k) ∧ (∀ k,g.f (radicalNormal k)=residue k) ∧
 (∀ j:Nat,f.f (intNormal (y t j))=ci (y t j)) ∧
 (∀ j:Nat,g.f (intNormal (y t j))=ci (seed j)) := by
 have H := RR1296D3ActualGridInjection.actual_grid_normal_injective t i ζ a hcast hi hz ha
 refine ⟨H,?_⟩
 letI : CommRing Normal := RR1296D3ActualRing.normalCommRing (rGrid t) i a hi ha H
 obtain ⟨f,g,hf,hfi,hgi,hfa,hga⟩ := actual_grid_same_maps t i a hi ha H hchar
 refine ⟨f,g,hf,hfi,hgi,hfa,hga,?_,?_⟩
 · intro j
   exact f.mapInt (y t j)
 · intro j
   exact (g.mapInt (y t j)).trans (ci_congr hchar _ _ (y_sample t j))

#print axioms actual_grid_maps_without_galois
end RR1296D3GridMapsNoGalois
