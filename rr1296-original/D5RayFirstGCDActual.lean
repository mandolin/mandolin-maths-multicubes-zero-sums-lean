import D5RayFirstPadicFull
import D5RayFirstGCDBox
namespace D5RayFirstGCDActual
open D5RayFirstGCDBox D5RayMove D5PadicSplitUnits
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

theorem map_scaled {R S:Type*}[CommRing R][CommRing S](f:R→+*S)(U V x y w l z a b:R):
    (fun i=>f (Yscaled U V x y w l z a b i))=Yscaled (f U) (f V) (f x) (f y) (f w) (f l) (f z) (f a) (f b):=by
  funext i
  fin_cases i <;> simp [Yscaled,map_add,map_sub,map_mul,map_pow]

/-- Actual old gcd factor g, normalized U+V unit. The true integral
    output Y/g has both crossed sums units at the same prime. -/
theorem gcd_box (x y w l z U V g:ZP)
    (hg:(g:KP)≠0)(hu:x+y=g*U)(hv:w+l=g*V)
    (hxl:PadicInt.toZMod (x+l)=0)(hyw:PadicInt.toZMod (y+w)=0)(hz:PadicInt.toZMod z=0)
    (hs:PadicInt.toZMod U+PadicInt.toZMod V≠0)
    (hprim:PadicInt.toZMod x≠0∨PadicInt.toZMod y≠0∨PadicInt.toZMod w≠0∨PadicInt.toZMod l≠0∨PadicInt.toZMod z≠0)
    (h2:(2:ZMod p)≠0):
    ∃ P:Fin 5→ZP,IsUnit (P 0+P 2) ∧ IsUnit (P 1+P 3) ∧
      ∀ i,firstQ (x:KP) (y:KP) (w:KP) (l:KP) (z:KP) 1 1 i=(g:KP)*(P i:KP):=by
  let bar:ZP→+*ZMod p:=PadicInt.toZMod
  have hS:bar (x+y+w+l)=0:=by
    rw [show x+y+w+l=(x+l)+(y+w) by ring,map_add,hxl,hyw,zero_add]
  have hG:bar g=0:=by
    have E:bar g*(bar U+bar V)=0:=by
      rw [←map_add,←map_mul,show g*(U+V)=(x+y)+(w+l) by rw [mul_add,←hu,←hv],←add_assoc]
      exact hS
    exact (mul_eq_zero.mp E).resolve_right hs
  have hU:bar x+bar y=0:=by rw [←map_add,hu,map_mul,hG,zero_mul]
  have hV:bar w+bar l=0:=by rw [←map_add,hv,map_mul,hG,zero_mul]
  have hxl':bar x+bar l=0:=by rw [←map_add,hxl]
  have hyw':bar y+bar w=0:=by rw [←map_add,hyw]
  obtain ⟨hP,hP0⟩:=residual_pattern (bar x) (bar y) (bar w) (bar l) (bar z) hU hV hxl' hyw' hz hprim h2
  let P:=Yscaled U V x y w l z 1 1
  have Hbar:(fun i=>bar (P i))=Yscaled (bar U) (bar V) (bar x) (bar y) (bar w) (bar l) (bar z) 1 1:=by
    have E:=map_scaled bar U V x y w l z 1 1
    simpa only [P,map_one] using E
  obtain ⟨_,_,HB,HA⟩:=scaled_residual (bar U) (bar V) (bar x) (bar y) (bar w) (bar l) (bar z) hxl' hyw' hs hP0
  have HB':bar (P 0+P 2)≠0:=by
    rw [map_add]
    have E0:=congrFun Hbar 0
    have E2:=congrFun Hbar 2
    rw [E0,E2]
    exact HB
  have HA':bar (P 1+P 3)≠0:=by
    rw [map_add]
    have E1:=congrFun Hbar 1
    have E3:=congrFun Hbar 3
    rw [E1,E3]
    exact HA
  refine ⟨P,unit_of_residue_ne_zero _ HB',unit_of_residue_ne_zero _ HA',?_⟩
  intro i
  have hu':(x:KP)+(y:KP)=(g:KP)*(U:KP):=by
    have H:=congrArg (PadicInt.Coe.ringHom (p:=p)) hu
    simp only [map_add,map_mul] at H
    exact H
  have hv':(w:KP)+(l:KP)=(g:KP)*(V:KP):=by
    have H:=congrArg (PadicInt.Coe.ringHom (p:=p)) hv
    simp only [map_add,map_mul] at H
    exact H
  have H:=congrFun (common_factor (g:KP) (U:KP) (V:KP) (x:KP) (y:KP) (w:KP) (l:KP) (z:KP) 1 1 hu' hv') i
  have EP:=congrFun (map_scaled (PadicInt.Coe.ringHom (p:=p)) U V x y w l z 1 1) i
  simp only [map_one] at EP
  change _=(g:KP)*(PadicInt.Coe.ringHom (P i))
  rw [show PadicInt.Coe.ringHom (P i)=Yscaled (U:KP) (V:KP) (x:KP) (y:KP) (w:KP) (l:KP) (z:KP) 1 1 i from EP]
  exact H
#print axioms map_scaled
#print axioms gcd_box
end D5RayFirstGCDActual
