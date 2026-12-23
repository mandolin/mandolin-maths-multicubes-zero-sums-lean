import D5CubicQuadProper
import Mathlib.Tactic.Linarith
namespace D5TargetSupport
open scoped BigOperators
open D5NoPlaneDimension D5CubicQuadProper

theorem int_two_cubes_opposite (a b:Int)(h:a^3+b^3=0):a+b=0 := by
  have H:(a+b)*(a^2-a*b+b^2)=0 := by
    calc
      _ = a^3+b^3 := by ring
      _ = 0 := h
  rcases mul_eq_zero.mp H with H|H
  · exact H
  · have ha2:a^2=0:=by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg (a-b)]
    have hb2:b^2=0:=by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg (a-b)]
    have ha:a=0:=by by_contra hn; exact (pow_ne_zero 2 hn) ha2
    have hb:b=0:=by by_contra hn; exact (pow_ne_zero 2 hn) hb2
    simp [ha,hb]

theorem int_three_active (P:Fin 5→Int)
    (hP:∃i,P i≠0)(hC:∑i,P i^3=0)
    (hopp:∀i j,i≠j→P i≠0→P j≠0→P i+P j≠0):
    ∃i j k:Fin 5,i≠j∧i≠k∧j≠k∧P i≠0∧P j≠0∧P k≠0 := by
  classical
  let S:Finset (Fin 5):=Finset.univ.filter (fun i=>P i≠0)
  have hmem:∀i,i∈S↔P i≠0 := by intro i; simp [S]
  have hsum:∑i∈S,P i^3=0 := by
    rw [←hC]
    simp only [S,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h:P i=0 <;> simp [h]
  have hpos : 0<S.card := by
    obtain ⟨i,hi⟩:=hP
    exact Finset.card_pos.mpr ⟨i,(hmem i).mpr hi⟩
  by_cases hbig:2<S.card
  · obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩:=Finset.two_lt_card_iff.mp hbig
    exact ⟨i,j,k,hij,hik,hjk,(hmem i).mp hi,(hmem j).mp hj,(hmem k).mp hk⟩
  · have H:S.card=1∨S.card=2:=by omega
    rcases H with H|H
    · obtain ⟨i,hi⟩:=Finset.card_eq_one.mp H
      have hni:P i≠0:=(hmem i).mp (by rw [hi]; simp)
      rw [hi,Finset.sum_singleton] at hsum
      exact False.elim ((pow_ne_zero 3 hni) hsum)
    · obtain ⟨i,j,hij,hs⟩:=Finset.card_eq_two.mp H
      have hni:P i≠0:=(hmem i).mp (by rw [hs]; simp)
      have hnj:P j≠0:=(hmem j).mp (by rw [hs]; simp)
      rw [hs,Finset.sum_pair hij] at hsum
      exact False.elim (hopp i j hij hni hnj (int_two_cubes_opposite _ _ hsum))

variable {K:Type*} [Field K] [CharZero K]
def castTarget (P:Fin 5→Int):V K := fun i=>(P i:K)
theorem cast_three_active (P:Fin 5→Int)
    (hP:∃i,P i≠0)(hC:∑i,P i^3=0)
    (hopp:∀i j,i≠j→P i≠0→P j≠0→P i+P j≠0):
    ∃i j k:Fin 5,i≠j∧i≠k∧j≠k∧castTarget (K:=K) P i≠0∧castTarget (K:=K) P j≠0∧castTarget (K:=K) P k≠0 := by
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩:=int_three_active P hP hC hopp
  exact ⟨i,j,k,hij,hik,hjk,by simpa [castTarget] using hi,by simpa [castTarget] using hj,by simpa [castTarget] using hk⟩

variable [Infinite K] [IsAlgClosed K]
theorem actual_int_target_two_bad_intersections (P:Fin 5→Int)
    (hP:∃i,P i≠0)(hC:∑i,P i^3=0)
    (hopp:∀i j,i≠j→P i≠0→P j≠0→P i+P j≠0):
    (∃A:V K,T (castTarget P) (castTarget P) A=0 ∧ C A=0 ∧ T (castTarget P) A A≠0) ∧
    (∃A:V K,A 0+A 1=0 ∧ C A=0 ∧ T (castTarget P) A A≠0) := by
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩:=cast_three_active (K:=K) P hP hC hopp
  have h2:(2:K)≠0:=by norm_num
  have h6:(6:K)≠0:=by norm_num
  exact ⟨actual_q0_d0_proper (castTarget P) i j k hij hik hjk hi hj hk h2 h6,
    actual_a1a2_d0_proper (castTarget P) i j k hij hik hjk hi hj hk h2 h6⟩

#print axioms int_two_cubes_opposite
#print axioms int_three_active
#print axioms cast_three_active
#print axioms actual_int_target_two_bad_intersections
end D5TargetSupport
