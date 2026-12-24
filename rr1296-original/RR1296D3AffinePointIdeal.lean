import Mathlib.RingTheory.AdjoinRoot
namespace RR1296D3AffinePointIdeal
open Polynomial
universe u
variable {K : Type u} [Field K]
variable (p : Polynomial (Polynomial K))
noncomputable def pointConst : K →+* AdjoinRoot p := (AdjoinRoot.of p).comp Polynomial.C
noncomputable def pointS : AdjoinRoot p := AdjoinRoot.of p X
noncomputable def pointZ : AdjoinRoot p := AdjoinRoot.root p
noncomputable def pointEval (a c : K) (h : p.eval₂ (evalRingHom a) c = 0) : AdjoinRoot p →+* K :=
  AdjoinRoot.lift (evalRingHom a) c h
noncomputable def pointIdeal (a c : K) : Ideal (AdjoinRoot p) :=
  Ideal.span {pointS p - pointConst p a, pointZ p - pointConst p c}
theorem eval_const (a c : K) (h : p.eval₂ (evalRingHom a) c = 0) (k : K) :
    pointEval p a c h (pointConst p k) = k := by
  simp [pointEval,pointConst,AdjoinRoot.lift_of]
theorem eval_s (a c : K) (h : p.eval₂ (evalRingHom a) c = 0) :
    pointEval p a c h (pointS p) = a := by
  simp [pointEval,pointS,AdjoinRoot.lift_of]
theorem eval_z (a c : K) (h : p.eval₂ (evalRingHom a) c = 0) :
    pointEval p a c h (pointZ p) = c := by
  simp [pointEval,pointZ,AdjoinRoot.lift_root]
theorem pointIdeal_eq_ker (a c : K) (h : p.eval₂ (evalRingHom a) c = 0) :
    pointIdeal p a c = RingHom.ker (pointEval p a c h) := by
  let I := pointIdeal p a c
  let q := Ideal.Quotient.mk I
  let ev := pointEval p a c h
  let C0 := pointConst p
  have hs : q (pointS p) = q (C0 a) := by
    apply sub_eq_zero.mp
    rw [←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp [C0])
  have hz : q (pointZ p) = q (C0 c) := by
    apply sub_eq_zero.mp
    rw [←map_sub,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp [C0])
  have eq : q = (q.comp C0).comp ev := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro k
        change q (C0 k) = q (C0 (ev (C0 k)))
        rw [eval_const]
      · change q (pointS p) = q (C0 (ev (pointS p)))
        rw [eval_s]
        exact hs
    · change q (pointZ p) = q (C0 (ev (pointZ p)))
      rw [eval_z]
      exact hz
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · simp [RingHom.mem_ker, map_sub, eval_s,eval_const]
    · simp [RingHom.mem_ker, map_sub, eval_z,eval_const]
  · intro x hx
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change q x = 0
    have he : ev x = 0 := hx
    have H := congrArg (fun f : AdjoinRoot p →+* AdjoinRoot p ⧸ I => f x) eq
    change q x = q (C0 (ev x)) at H
    rw [H,he,map_zero,map_zero]
#print axioms pointIdeal_eq_ker
end RR1296D3AffinePointIdeal
