import RR1296D4B2ActualModPTopAdjugate
import RR1296D4B2ActualPrincipalModN
namespace RR1296D4B2ActualOrderReduction
open Polynomial RR1296D4B2ActualIdealIndex RR1296D4B2ActualPrimeIdealProduct RR1296D4B2ActualPrincipalModN RR1296D4B2ActualModPTopAdjugate
noncomputable def reducedPoly (f : ℤ[X]) (p : ℕ) : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
noncomputable def reduceOrder (f : ℤ[X]) (p : ℕ) : AdjoinRoot f→+*AdjoinRoot (reducedPoly f p) :=
  AdjoinRoot.map (Int.castRingHom (ZMod p)) f (reducedPoly f p) (dvd_refl _)
@[simp] theorem reduceOrder_root (f : ℤ[X]) (p : ℕ) : reduceOrder f p (AdjoinRoot.root f)=AdjoinRoot.root (reducedPoly f p) := by exact AdjoinRoot.map_root _ _ _ _
@[simp] theorem reduceOrder_of (f : ℤ[X]) (p : ℕ) (x : ℤ) : reduceOrder f p (AdjoinRoot.of f x)=AdjoinRoot.of (reducedPoly f p) (x:ZMod p) := by simp [reduceOrder]
theorem reducedPoly_root_from_modulus (f : ℤ[X]) (n p : ℕ) (t : ℤ) (hpn : p∣n) (h : (n:ℤ)∣f.eval t) :
    (reducedPoly f p).eval (t:ZMod p)=0 := by
  have E : (p:ℤ)∣f.eval t := (Int.natCast_dvd_natCast.mpr hpn).trans h
  have H := (CharP.intCast_eq_zero_iff (ZMod p) p (f.eval t)).mpr E
  simpa [reducedPoly] using H
@[simp] theorem actualEval_root (f : (ZMod p)[X]) [Fact p.Prime] (t : ZMod p) (ht : f.eval t=0) :
    actualEval f t ht (AdjoinRoot.root f)=t := by simp [actualEval]
@[simp] theorem actualEval_of (f : (ZMod p)[X]) [Fact p.Prime] (t : ZMod p) (ht : f.eval t=0) (x : ZMod p) :
    actualEval f t ht (AdjoinRoot.of f x)=x := by simp [actualEval]
theorem actual_reduced_alpha_conditions (f : ℤ[X]) (n p : ℕ) [Fact p.Prime] (t : ℤ) (hpn : p∣n)
    (hroot : (n:ℤ)∣f.eval t) (a : AdjoinRoot f)
    (hsum : Ideal.span ({a}:Set (AdjoinRoot f))⊔Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))=sourceIdeal f n t) :
    let r := reduceOrder f p
    let fbar := reducedPoly f p
    let ev := actualEval fbar (t:ZMod p) (reducedPoly_root_from_modulus f n p t hpn hroot)
    ev (r a)=0 ∧ r a∣AdjoinRoot.root fbar-AdjoinRoot.of fbar (t:ZMod p) := by
  let r := reduceOrder f p
  let fbar := reducedPoly f p
  let ev := actualEval fbar (t:ZMod p) (reducedPoly_root_from_modulus f n p t hpn hroot)
  have Hn : r (AdjoinRoot.of f (n:ℤ))=0 := by
    rw [reduceOrder_of,Int.cast_natCast,(ZMod.natCast_eq_zero_iff n p).mpr hpn,map_zero]
  have ha : a∈sourceIdeal f n t := by rw [←hsum]; exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  obtain ⟨u,v,huv⟩ := Ideal.mem_span_pair.mp ha
  have E := congrArg r huv
  rw [map_add,map_mul,map_mul,Hn,mul_zero,zero_add] at E
  have E0 : ev (r a)=0 := by
    rw [←E,map_mul,map_sub,reduceOrder_root,reduceOrder_of,map_sub]
    change ev (r v)*(ev (AdjoinRoot.root fbar)-ev (AdjoinRoot.of fbar (t:ZMod p)))=0
    dsimp [ev]
    rw [actualEval_root,actualEval_of,sub_self,mul_zero]
  have hx := sourceIdeal_contains_root_difference f n t
  rw [←hsum] at hx
  obtain ⟨u1,hu1,v1,hv1,hx1⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp hu1
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp hv1
  rw [hc,hd] at hx1
  have Ex := congrArg r hx1
  rw [map_add,map_mul,map_mul,Hn,zero_mul,add_zero,map_sub,reduceOrder_root,reduceOrder_of] at Ex
  exact ⟨E0,⟨r c,Ex.symm⟩⟩
#print axioms actual_reduced_alpha_conditions
end RR1296D4B2ActualOrderReduction

