import D5RayFirstAxisRoute
import D5RayFirstGCDActual
namespace D5RayFirstAllLocal
open D5RayMove D5RayFirstAxisRoute D5RayFirstGCDBox D5RayFirstGCDActual D5RayFirstPadicFull D5PadicSplitUnits
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]
local notation "bar" => PadicInt.toZMod (p:=p)

/-- Local witness exactly normalized by a single nonzero scalar;
    all five coordinates integral, and original first-prepare Good
    predicate at the same residue field. -/
def FirstPrepared (x y w l z:ZP):Prop:=
  ∃ a b:ZP,∃ s:KP,s≠0 ∧ ∃ P:Fin 5→ZP,
    Good (fun i=>bar (P i)) ∧
    ∀ i,firstQ (x:KP) (y:KP) (w:KP) (l:KP) (z:KP) (a:KP) (b:KP) i=s*(P i:KP)

theorem axis_left_actual (x y w l z:ZP)
    (hu:(x:KP)+(y:KP)≠0)(h:Good (left (bar x) (bar y) (bar w) (bar l) (bar z))):
    FirstPrepared x y w l z:=by
  let P:Fin 5→ZP:=![y,x,w,l,z]
  refine ⟨1,0,(x:KP)+(y:KP),hu,P,?_,?_⟩
  · have E:(fun i=>bar (P i))=left (bar x) (bar y) (bar w) (bar l) (bar z):=by
      funext i;fin_cases i <;> rfl
    rw [E];exact h
  · intro i
    fin_cases i <;> simp [P,firstQ,firstD,firstJ] <;> ring

theorem axis_right_actual (x y w l z:ZP)
    (hv:(w:KP)+(l:KP)≠0)(h:Good (right (bar x) (bar y) (bar w) (bar l) (bar z))):
    FirstPrepared x y w l z:=by
  let P:Fin 5→ZP:=![x,y,l,w,z]
  refine ⟨0,1,(w:KP)+(l:KP),hv,P,?_,?_⟩
  · have E:(fun i=>bar (P i))=right (bar x) (bar y) (bar w) (bar l) (bar z):=by
      funext i;fin_cases i <;> rfl
    rw [E];exact h
  · intro i
    fin_cases i <;> simp [P,firstQ,firstD,firstJ] <;> ring

theorem simple_center_actual (x y w l z:ZP)
    (h:Good (firstQ (bar x) (bar y) (bar w) (bar l) (bar z) 1 1)):
    FirstPrepared x y w l z:=by
  let P:=Yscaled (x+y) (w+l) x y w l z 1 1
  refine ⟨1,1,1,one_ne_zero,P,?_,?_⟩
  · have E:=map_scaled bar (x+y) (w+l) x y w l z 1 1
    simp only [map_add,map_one] at E
    change (fun i=>bar (P i))=firstQ (bar x) (bar y) (bar w) (bar l) (bar z) 1 1 at E
    rw [E];exact h
  · intro i
    have E:=map_scaled (PadicInt.Coe.ringHom (p:=p)) (x+y) (w+l) x y w l z 1 1
    simp only [map_add,map_one] at E
    have H:=congrFun E i
    change (P i:KP)=firstQ (x:KP) (y:KP) (w:KP) (l:KP) (z:KP) 1 1 i at H
    simpa only [PadicInt.coe_one,one_mul] using H.symm

theorem both_units_good (P:Fin 5→ZP)(h0:IsUnit (P 0+P 2))(h1:IsUnit (P 1+P 3)):
    Good (fun i=>bar (P i)):=by
  apply both_cross_good
  · have H:=isUnit_iff_ne_zero.mp (h0.map bar)
    rw [map_add] at H
    exact H
  · have H:=isUnit_iff_ne_zero.mp (h1.map bar)
    rw [map_add] at H
    exact H

/-- Exhaustive actual first-ray S-box from the same primitive target.
    The normalized pair U,V are the actual coprime gcd extraction,
    so one of them is a unit. Covers all char≥5. -/
theorem all_first_S (x y w l z U V g:ZP)
    (hu:x+y=g*U)(hv:w+l=g*V)(hg:(g:KP)≠0)
    (hun:(x:KP)+(y:KP)≠0)(hvn:(w:KP)+(l:KP)≠0)
    (hUV:IsUnit U∨IsUnit V)
    (hC:x^3+y^3+w^3+l^3+z^3=0)
    (hprim:bar x≠0∨bar y≠0∨bar w≠0∨bar l≠0∨bar z≠0)
    (hK:((x:KP)+(y:KP))*((x:KP)-(y:KP))^2+((w:KP)+(l:KP))*((w:KP)-(l:KP))^2≠0)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0):
    FirstPrepared x y w l z:=by
  have HC:=congrArg bar hC
  simp only [map_pow,map_add,map_zero] at HC
  rcases axis_or_special (bar x) (bar y) (bar w) (bar l) (bar z) HC h2 h3 with H|H|H|H
  · exact axis_left_actual x y w l z hun H
  · exact axis_right_actual x y w l z hvn H
  · exact simple_center_actual x y w l z H
  · obtain ⟨hxl,hyw,hz⟩:=H
    have hxl':bar (x+l)=0:=by rw [map_add];exact hxl
    have hyw':bar (y+w)=0:=by rw [map_add];exact hyw
    by_cases hs:bar U+bar V=0
    · have hU:IsUnit U:=by
        rcases hUV with H|H
        · exact H
        · apply unit_of_residue_ne_zero
          intro E
          rw [E,zero_add] at hs
          exact (isUnit_iff_ne_zero.mp (H.map bar)) hs
      have hV:IsUnit V:=by
        apply unit_of_residue_ne_zero
        intro E
        rw [E,add_zero] at hs
        exact (isUnit_iff_ne_zero.mp (hU.map bar)) hs
      have hpq:bar (x-y)=bar (w-l):=by rw [map_sub,map_sub];linear_combination hxl-hyw
      obtain ⟨a,b,s,t,hsU,htU,hDn,hB,hA,P,hP⟩:=first_split_box_full x y w l z U V g hU hV hg hu hv hs hpq h2 hK
      let D:=firstD (x:KP) (y:KP) (w:KP) (l:KP) (a:KP) (b:KP)
      let Y:=firstQ (x:KP) (y:KP) (w:KP) (l:KP) (z:KP) (a:KP) (b:KP)
      have HB:P 0+P 2=s:=by
        apply Subtype.coe_injective
        change (P 0:KP)+(P 2:KP)=(s:KP)
        rw [←hP 0,←hP 2,←add_div]
        exact hB
      have HA:P 1+P 3=t:=by
        apply Subtype.coe_injective
        change (P 1:KP)+(P 3:KP)=(t:KP)
        rw [←hP 1,←hP 3,←add_div]
        exact hA
      refine ⟨a,b,D,hDn,P,both_units_good P (HB ▸ hsU) (HA ▸ htU),?_⟩
      intro i
      have HE:= (div_eq_iff hDn).1 (hP i)
      simpa [mul_comm] using HE
    · obtain ⟨P,hP0,hP1,hP⟩:=gcd_box x y w l z U V g hg hu hv hxl' hyw' hz hs hprim h2
      refine ⟨1,1,(g:KP),hg,P,both_units_good P hP0 hP1,?_⟩
      exact hP
#print axioms axis_left_actual
#print axioms axis_right_actual
#print axioms simple_center_actual
#print axioms both_units_good
#print axioms all_first_S
end D5RayFirstAllLocal
