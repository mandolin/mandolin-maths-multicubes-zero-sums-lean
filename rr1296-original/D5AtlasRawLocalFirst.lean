import D5AtlasRawLocalScale
import D5AtlasRawInitialActual
import D5RayBoxPrecision
namespace D5AtlasRawLocalFirst
open D5AtlasRawAxes D5RayMove D5AtlasRawInitialActual D5AtlasRawLocalScale D5RayFirstAllLocal
variable {K:Type*}[Field K]
theorem first_scale (P:Fin 5→K)(s a b:K):
    rawFirst (fun i=>s*P i) a b=fun i=>s^2*rawFirst P a b i:=by
  funext i
  fin_cases i <;> simp [rawFirst,D5RayFirstGCDBox.Yscaled] <;> ring
theorem second_scale (P:Fin 5→K)(s a k:K):
    secondW (fun i=>s*P i) a k=fun i=>s*secondW P a (s*k) i:=by
  funext i
  fin_cases i <;> simp [secondW] <;> ring
theorem second_center_scale (P:Fin 5→K)(s a k:K):
    secondW P (s*a) (s*k)=fun i=>s^2*secondW P a k i:=by
  funext i
  fin_cases i <;> simp [secondW] <;> ring

variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
local notation "bar" => PadicInt.toZMod (p:=p)
theorem pair_scale (x y:ZP)(hx:x≠0):
    ∃ g U V:ZP,(g:KP)≠0 ∧ x=g*U ∧ y=g*V ∧ (IsUnit U∨IsUnit V):=by
  let P:Fin 2→KP:=![(x:KP),(y:KP)]
  obtain ⟨g,hg,Q,⟨j,hj⟩,H⟩:=local_scale P ⟨0,by simpa [P] using hx⟩
  have hgj:g=P j:=by rw [H j,hj,PadicInt.coe_one,mul_one]
  have hgint:‖g‖≤1:=by
    rw [hgj]
    fin_cases j
    · exact x.property
    · exact y.property
  let g':ZP:=⟨g,hgint⟩
  refine ⟨g',Q 0,Q 1,hg,?_,?_,?_⟩
  · apply Subtype.coe_injective;exact H 0
  · apply Subtype.coe_injective;exact H 1
  · fin_cases j
    · left;have HJ:Q 0=1:=hj;rw [HJ];exact isUnit_one
    · right;have HJ:Q 1=1:=hj;rw [HJ];exact isUnit_one

/-- Arbitrary nonzero-scale actual local raw input, NOT a globally
    normalized replacement. The same raw Q from the selected center lies
    on a Good projective representative. -/
theorem first_local_raw (P:Fin 5→KP)
    (hC:cube P=0)(hu:P 0+P 1≠0)(hv:P 2+P 3≠0)
    (hK:(P 0+P 1)*(P 0-P 1)^2+(P 2+P 3)*(P 2-P 3)^2≠0)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0):
    ∃ a b:ZP,∃ n:ℕ,∀ a' b':ZP,
      PadicInt.toZModPow n a'=PadicInt.toZModPow n a→
      PadicInt.toZModPow n b'=PadicInt.toZModPow n b→
      ∃ s:KP,s≠0∧∃ Q:Fin 5→ZP,D5RayFirstAxisRoute.Good (fun i=>bar (Q i))∧
        ∀ i,rawFirst P (a':KP) (b':KP) i=s*(Q i:KP):=by
  have hP:∃ i,P i≠0:=by
    by_cases h:P 0=0
    · exact ⟨1,by intro H;exact hu (by rw [h,H,add_zero])⟩
    · exact ⟨0,h⟩
  obtain ⟨g,hg,T,⟨j,hj⟩,HT⟩:=local_scale P hP
  let x:=T 0;let y:=T 1;let w:=T 2;let l:=T 3;let z:=T 4
  have H0:P 0=g*(x:KP):=HT 0
  have H1:P 1=g*(y:KP):=HT 1
  have H2:P 2=g*(w:KP):=HT 2
  have H3:P 3=g*(l:KP):=HT 3
  have H4:P 4=g*(z:KP):=HT 4
  have HC:g^3*((x:KP)^3+(y:KP)^3+(w:KP)^3+(l:KP)^3+(z:KP)^3)=0:=by
    unfold cube at hC
    rw [H0,H1,H2,H3,H4] at hC
    linear_combination hC
  have hc:x^3+y^3+w^3+l^3+z^3=0:=by
    have E:((x:KP)^3+(y:KP)^3+(w:KP)^3+(l:KP)^3+(z:KP)^3)=0:=(mul_eq_zero.mp HC).resolve_left (pow_ne_zero _ hg)
    apply Subtype.coe_injective
    simpa only [PadicInt.coe_add,PadicInt.coe_pow,PadicInt.coe_zero] using E
  have Huu:(x:KP)+(y:KP)≠0:=by
    intro E;apply hu;rw [H0,H1,←mul_add,E,mul_zero]
  have Hvv:(w:KP)+(l:KP)≠0:=by
    intro E;apply hv;rw [H2,H3,←mul_add,E,mul_zero]
  have HK:((x:KP)+(y:KP))*((x:KP)-(y:KP))^2+((w:KP)+(l:KP))*((w:KP)-(l:KP))^2≠0:=by
    intro E;apply hK;rw [H0,H1,H2,H3,←mul_add,←mul_sub,←mul_add,←mul_sub]
    linear_combination g^3*E
  have HU:x+y≠0:=by
    intro E;apply Huu;have H:=congrArg (fun t:ZP=>(t:KP)) E;simpa only [PadicInt.coe_add,PadicInt.coe_zero] using H
  obtain ⟨d,U,V,hd,HE1,HE2,hUV⟩:=pair_scale (x+y) (w+l) HU
  have HP:bar x≠0∨bar y≠0∨bar w≠0∨bar l≠0∨bar z≠0:=by
    fin_cases j
    · left;change bar (T 0)≠0;have HJ:T 0=1:=hj;rw [HJ,map_one];exact one_ne_zero
    · right;left;change bar (T 1)≠0;have HJ:T 1=1:=hj;rw [HJ,map_one];exact one_ne_zero
    · right;right;left;change bar (T 2)≠0;have HJ:T 2=1:=hj;rw [HJ,map_one];exact one_ne_zero
    · right;right;right;left;change bar (T 3)≠0;have HJ:T 3=1:=hj;rw [HJ,map_one];exact one_ne_zero
    · right;right;right;right;change bar (T 4)≠0;have HJ:T 4=1:=hj;rw [HJ,map_one];exact one_ne_zero
  obtain ⟨a,b,n,H⟩:=D5RayBoxPrecision.first_prepared_open x y w l z
    (all_first_S x y w l z U V d HE1 HE2 hd Huu Hvv hUV hc HP HK h2 h3)
  refine ⟨a,b,n,?_⟩
  intro a' b' ha hb
  obtain ⟨s,hs,Q,hQ,HQ⟩:=H a' b' ha hb
  refine ⟨g^2*s,mul_ne_zero (pow_ne_zero _ hg) hs,Q,hQ,?_⟩
  intro i
  rw [show P=(fun i=>g*(T i:KP)) from funext HT,first_scale]
  have E:rawFirst (fun i=>(T i:KP)) (a':KP) (b':KP) i=firstQ (x:KP) (y:KP) (w:KP) (l:KP) (z:KP) (a':KP) (b':KP) i:=rfl
  change g^2*rawFirst (fun i=>(T i:KP)) (a':KP) (b':KP) i=g^2*s*(Q i:KP)
  rw [E,HQ i]
  ring
#print axioms first_scale
#print axioms second_scale
#print axioms second_center_scale
#print axioms pair_scale
#print axioms first_local_raw
end D5AtlasRawLocalFirst


