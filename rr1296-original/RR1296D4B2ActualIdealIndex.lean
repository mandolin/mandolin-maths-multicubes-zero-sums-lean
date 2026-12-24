import RR1296D4B2ActualInverseIdeal
import Mathlib.RingTheory.Ideal.Quotient.Operations
namespace RR1296D4B2ActualIdealIndex
open Polynomial RR1296D4B2ActualInverseIdeal
noncomputable def sourceIdeal (f : ℤ[X]) (n : ℕ) (t : ℤ) : Ideal (AdjoinRoot f) :=
  Ideal.span ({AdjoinRoot.of f (n:ℤ),AdjoinRoot.root f-AdjoinRoot.of f t}:Set (AdjoinRoot f))
theorem actual_root_eval_mod (f : ℤ[X]) (n : ℕ) (t : ℤ) (h : (n:ℤ)∣f.eval t) :
    f.eval₂ (Int.castRingHom (ZMod n)) (t:ZMod n)=0 := by
  change f.eval₂ (Int.castRingHom (ZMod n)) ((Int.castRingHom (ZMod n)) t)=0
  rw [eval₂_at_apply]
  exact (CharP.intCast_eq_zero_iff (ZMod n) n (f.eval t)).mpr h
noncomputable def actualSourceEval (f : ℤ[X]) (n : ℕ) (t : ℤ) (h : (n:ℤ)∣f.eval t) : AdjoinRoot f→+*ZMod n :=
  AdjoinRoot.lift (Int.castRingHom (ZMod n)) (t:ZMod n) (actual_root_eval_mod f n t h)
theorem source_eval_mk (f : ℤ[X]) (n : ℕ) (t : ℤ) (h : (n:ℤ)∣f.eval t) (g : ℤ[X]) :
    actualSourceEval f n t h (AdjoinRoot.mk f g)=((g.eval t:ℤ):ZMod n) := by
  rw [actualSourceEval,AdjoinRoot.lift_mk]
  exact eval₂_at_apply (Int.castRingHom (ZMod n)) t
theorem source_eval_of (f : ℤ[X]) (n : ℕ) (t : ℤ) (h : (n:ℤ)∣f.eval t) (a : ℤ) :
    actualSourceEval f n t h (AdjoinRoot.of f a)=(a:ZMod n) := by
  rw [←AdjoinRoot.mk_C,source_eval_mk,eval_C]
theorem source_eval_root (f : ℤ[X]) (n : ℕ) (t : ℤ) (h : (n:ℤ)∣f.eval t) :
    actualSourceEval f n t h (AdjoinRoot.root f)=(t:ZMod n) := by rw [←AdjoinRoot.mk_X,source_eval_mk,eval_X]
theorem source_eval_kernel (f : ℤ[X]) (n : ℕ) (t : ℤ) (h : (n:ℤ)∣f.eval t) :
    RingHom.ker (actualSourceEval f n t h)=sourceIdeal f n t := by
  apply le_antisymm
  · intro a ha
    obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective (g:=f) a
    have hm : ((g.eval t:ℤ):ZMod n)=0 := by rw [←source_eval_mk f n t h g]; exact ha
    obtain ⟨c,hc⟩ := (CharP.intCast_eq_zero_iff (ZMod n) n (g.eval t)).mp hm
    have E := modByMonic_add_div g (X-C t)
    rw [modByMonic_X_sub_C_eq_C_eval,hc] at E
    have H := congrArg (AdjoinRoot.mk f) E
    simp only [map_add,map_mul,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at H
    unfold sourceIdeal
    apply Ideal.mem_span_pair.mpr
    refine ⟨AdjoinRoot.of f c,AdjoinRoot.mk f (g /ₘ (X-C t)),?_⟩
    linear_combination H
  · unfold sourceIdeal
    apply Ideal.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl
    · change actualSourceEval f n t h (AdjoinRoot.of f (n:ℤ))=0
      rw [source_eval_of,Int.cast_natCast,ZMod.natCast_self]
    · change actualSourceEval f n t h (AdjoinRoot.root f-AdjoinRoot.of f t)=0
      rw [map_sub,source_eval_root,source_eval_of,sub_self]
theorem source_eval_surjective (f : ℤ[X]) (n : ℕ) (hn : 0<n) (t : ℤ) (h : (n:ℤ)∣f.eval t) :
    Function.Surjective (actualSourceEval f n t h) := by
  letI : NeZero n := ⟨hn.ne'⟩
  intro z
  use AdjoinRoot.of f (z.val:ℤ)
  simp [source_eval_of]
noncomputable def actualSourceIdealQuotientEquiv (f : ℤ[X]) (n : ℕ) (hn : 0<n) (t : ℤ) (h : (n:ℤ)∣f.eval t) :
    (AdjoinRoot f ⧸ sourceIdeal f n t) ≃+* ZMod n := by
  rw [←source_eval_kernel f n t h]
  exact RingHom.quotientKerEquivOfSurjective (source_eval_surjective f n hn t h)
theorem actual_source_ideal_index (f : ℤ[X]) (n : ℕ) (hn : 0<n) (t : ℤ) (h : (n:ℤ)∣f.eval t) :
    Nat.card (AdjoinRoot f ⧸ sourceIdeal f n t)=n := by
  rw [Nat.card_congr (actualSourceIdealQuotientEquiv f n hn t h).toEquiv,Nat.card_zmod]
#print axioms source_eval_kernel
#print axioms actual_source_ideal_index
end RR1296D4B2ActualIdealIndex


