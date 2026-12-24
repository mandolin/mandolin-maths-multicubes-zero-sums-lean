import D5RayFirstPadicBox
namespace D5RayFirstPadicActual
open D5RayFirstPadicBox D5RayFirstSplitBox D5RayMove D5IntegralTransfer D5PadicSplitUnits
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

theorem lambda_choice (q:ZP):∃ L:ZP,IsUnit L∧L≠q:=by
  by_cases h:(1:ZP)=q
  · refine ⟨-1,isUnit_one.neg,?_⟩
    intro E
    have H:(-1:ZP)=1:=E.trans h.symm
    have H':(-1:KP)=1:=by exact_mod_cast H
    norm_num at H'
  · exact ⟨1,isUnit_one,h⟩

/-- The actual difficult first-ray box: all five coordinates fixed,
    same weighted pair sums, delta lifted from the normalized U,V,
    and the chosen local integral center. D≠0 and the two crossed
    sums are actual units after exact division by D. -/
theorem first_split_box (x y w l z U V g:ZP)
    (hU:IsUnit U)(hV:IsUnit V)(hg:(g:KP)≠0)
    (hu:x+y=g*U)(hv:w+l=g*V)
    (hUV:PadicInt.toZMod U+PadicInt.toZMod V=0)
    (hpq:PadicInt.toZMod (x-y)=PadicInt.toZMod (w-l))
    (h2:(2:ZMod p)≠0)
    (hK:((x:KP)+(y:KP))*((x:KP)-(y:KP))^2+((w:KP)+(l:KP))*((w:KP)-(l:KP))^2≠0):
    ∃ a b s t:ZP,IsUnit s∧IsUnit t ∧
      let Y:=firstQ (x:KP) (y:KP) (w:KP) (l:KP) (z:KP) (a:KP) (b:KP)
      let D:=firstD (x:KP) (y:KP) (w:KP) (l:KP) (a:KP) (b:KP)
      D≠0 ∧ (Y 0+Y 2)/D=(s:KP) ∧ (Y 1+Y 3)/D=(t:KP):=by
  obtain ⟨δ,hδ,hδ2,hδ0⟩:=delta_actual U V hU hUV h2
  let P:ZP:=x-y
  let Q:ZP:=w-l
  let k:ZP:=P^2-δ^2*Q^2
  have hk:PadicInt.toZMod k=0:=by
    change PadicInt.toZMod (P^2-δ^2*Q^2)=0
    rw [map_sub,map_mul,map_pow,map_pow,map_pow,hδ0,one_pow,one_mul,hpq,sub_self]
  obtain ⟨L,hL,hLneq⟩:=lambda_choice (P+δ*Q)
  obtain ⟨p',q',hp',hq',hpsum,hpqe⟩:=difference_integral δ L k hδ hδ0 hL hk h2
  have hU0:(U:KP)≠0:=isUnit_iff_ne_zero.mp (hU.map (PadicInt.Coe.ringHom (p:=p)))
  have hV0:(V:KP)≠0:=isUnit_iff_ne_zero.mp (hV.map (PadicInt.Coe.ringHom (p:=p)))
  have hδn:(δ:KP)≠0:=isUnit_iff_ne_zero.mp (hδ.map (PadicInt.Coe.ringHom (p:=p)))
  have hLn:(L:KP)≠0:=isUnit_iff_ne_zero.mp (hL.map (PadicInt.Coe.ringHom (p:=p)))
  have Hux:(x:KP)+(y:KP)=(g:KP)*(U:KP):=by
    have E:=congrArg (PadicInt.Coe.ringHom (p:=p)) hu
    simp only [map_add,map_mul] at E
    exact E
  have Hvx:(w:KP)+(l:KP)=(g:KP)*(V:KP):=by
    have E:=congrArg (PadicInt.Coe.ringHom (p:=p)) hv
    simp only [map_add,map_mul] at E
    exact E
  have hun:(x:KP)+(y:KP)≠0:=by rw [Hux];exact mul_ne_zero hg hU0
  have hvn:(w:KP)+(l:KP)≠0:=by rw [Hvx];exact mul_ne_zero hg hV0
  have hδ2':(δ:KP)^2= -((w:KP)+(l:KP))/((x:KP)+(y:KP)):=by rw [hδ2,Hux,Hvx];field_simp
  have hk':(k:KP)=(P:KP)^2-(δ:KP)^2*(Q:KP)^2:=by
    change PadicInt.Coe.ringHom k=_
    unfold k
    rw [map_sub,map_mul,map_pow,map_pow,map_pow]
    rfl
  obtain ⟨hWeight,hNew⟩:=weighted_new_differences ((x:KP)+(y:KP)) ((w:KP)+(l:KP)) (P:KP) (Q:KP)
    (δ:KP) (L:KP) hun hδn hLn (by norm_num) hδ2'
  rw [←hk',←hp',←hq'] at hWeight hNew
  have hDiff:(p':KP)≠(P:KP)∨(q':KP)≠(Q:KP):=by
    by_contra! H
    rw [H.1,H.2] at hNew
    apply hLneq
    apply Subtype.coe_injective
    push_cast
    exact hNew.symm
  obtain ⟨hD,hDn⟩:=center_from_differences ((x:KP)+(y:KP)) ((w:KP)+(l:KP)) (P:KP) (Q:KP)
    (p':KP) (q':KP) hun hvn (by norm_num) hK hDiff hWeight
  let a:=P-p'
  let b:=Q-q'
  have hDa:firstD (x:KP) (y:KP) (w:KP) (l:KP) ((x:KP)-(y:KP)-(p':KP)) ((w:KP)-(l:KP)-(q':KP))≠0:=hDn
  have hDJ:firstD (x:KP) (y:KP) (w:KP) (l:KP) ((x:KP)-(y:KP)-(p':KP)) ((w:KP)-(l:KP)-(q':KP))=
      2*firstJ (x:KP) (y:KP) (w:KP) (l:KP) ((x:KP)-(y:KP)-(p':KP)) ((w:KP)-(l:KP)-(q':KP)):=hD
  obtain ⟨_,_,hs0,ht0⟩:=actual_normalized_differences (x:KP) (y:KP) (w:KP) (l:KP) (z:KP) (p':KP) (q':KP) (by norm_num) hDa hDJ
  have h2U:IsUnit (2:ZP):=unit_of_residue_ne_zero _ (by simpa only [map_ofNat] using h2)
  let s:=divUnit (x+y+w+l+(p'+q')) 2 h2U
  let t:=divUnit (x+y+w+l-(p'+q')) 2 h2U
  have hsum:PadicInt.toZMod (x+y+w+l)=0:=by
    rw [show x+y+w+l=(x+y)+(w+l) by ring,hu,hv,map_add,map_mul,map_mul]
    linear_combination PadicInt.toZMod g*hUV
  have hsU:IsUnit s:=by
    apply unit_of_residue_ne_zero
    change PadicInt.toZMod s≠0
    unfold s
    rw [map_divUnit,map_add,hsum,map_add,hpsum,zero_add,map_ofNat]
    exact div_ne_zero (isUnit_iff_ne_zero.mp (hL.map _)) h2
  have htU:IsUnit t:=by
    apply unit_of_residue_ne_zero
    change PadicInt.toZMod t≠0
    unfold t
    rw [map_divUnit,map_sub,hsum,map_add,hpsum,zero_sub,map_ofNat]
    exact div_ne_zero (neg_ne_zero.mpr (isUnit_iff_ne_zero.mp (hL.map _))) h2
  have hs':(s:KP)=((x:KP)+(y:KP)+(w:KP)+(l:KP)+((p':KP)+(q':KP)))/2:=by
    change PadicInt.Coe.ringHom s=_
    unfold s
    rw [map_divUnit]
    simp only [map_add,map_ofNat]
    rfl
  have ht':(t:KP)=((x:KP)+(y:KP)+(w:KP)+(l:KP)-((p':KP)+(q':KP)))/2:=by
    change PadicInt.Coe.ringHom t=_
    unfold t
    rw [map_divUnit]
    simp only [map_add,map_sub,map_ofNat]
    rfl
  refine ⟨a,b,s,t,hsU,htU,?_⟩
  change _∧_∧_
  exact ⟨hDa,hs0.trans hs'.symm,ht0.trans ht'.symm⟩
#print axioms lambda_choice
#print axioms first_split_box
end D5RayFirstPadicActual
