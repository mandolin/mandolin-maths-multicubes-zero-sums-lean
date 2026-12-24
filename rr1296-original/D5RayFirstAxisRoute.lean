import D5RayFirstGCDBox
namespace D5RayFirstAxisRoute
open D5RayMove D5RayFirstBadAxis
variable {K:Type*}[Field K]

def Good (Q:Fin 5→K):Prop:=
  Q 0+Q 2≠0 ∧ (Q 1+Q 3≠0 ∨ Q 0-Q 2≠0 ∨ (Q 1+Q 4)*(Q 4+Q 3)≠0)
def left (x y w l z:K):Fin 5→K:=![y,x,w,l,z]
def right (x y w l z:K):Fin 5→K:=![x,y,l,w,z]

theorem both_cross_good (Q:Fin 5→K)(hb:Q 0+Q 2≠0)(ha:Q 1+Q 3≠0):Good Q:=⟨hb,Or.inl ha⟩

theorem axis_left (x y w l z:K)(hB:y+w≠0)(hC:x^3+y^3+w^3+l^3+z^3=0)
    (h2:(2:K)≠0)(h3:(3:K)≠0):
    Good (left x y w l z) ∨ Good (firstQ x y w l z 1 1):=by
  by_cases h:Good (left x y w l z)
  · exact Or.inl h
  · right
    have H:¬(x+l≠0∨y-w≠0∨(x+z)*(z+l)≠0):=by intro E;exact h ⟨hB,E⟩
    push_neg at H
    obtain ⟨hw,hl,hz⟩:=first_axis_failure_left x y w l z H.1 H.2.1 H.2.2
    rw [hw] at hB
    rw [hw,hl] at hC ⊢
    have ht:y≠0:=by intro E;rw [E,add_zero] at hB;exact hB rfl
    have HC:2*y^3+z^3=0:=by linear_combination hC
    obtain ⟨hu,hv⟩:=bad_axis_units x y z ht h2 h3 hz HC
    obtain ⟨E1,E2⟩:=left_bad_pattern x y z 1 1
    apply both_cross_good
    · rw [E1]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ht) hu) (pow_ne_zero _ one_ne_zero)
    · rw [E2]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ht) hv) (pow_ne_zero _ one_ne_zero)

theorem axis_right (x y w l z:K)(hB:x+l≠0)(hC:x^3+y^3+w^3+l^3+z^3=0)
    (h2:(2:K)≠0)(h3:(3:K)≠0):
    Good (right x y w l z) ∨ Good (firstQ x y w l z 1 1):=by
  by_cases h:Good (right x y w l z)
  · exact Or.inl h
  · right
    have H:¬(y+w≠0∨x-l≠0∨(y+z)*(z+w)≠0):=by intro E;exact h ⟨hB,E⟩
    push_neg at H
    obtain ⟨hl,hw,hz⟩:=first_axis_failure_right x y w l z H.1 H.2.1 H.2.2
    rw [hl] at hB
    rw [hl,hw] at hC ⊢
    have ht:x≠0:=by intro E;rw [E,add_zero] at hB;exact hB rfl
    have HC:2*x^3+z^3=0:=by linear_combination hC
    obtain ⟨hu,hv⟩:=bad_axis_units y x z ht h2 h3 hz HC
    obtain ⟨E1,E2⟩:=right_bad_pattern y x z 1 1
    apply both_cross_good
    · rw [E1]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ht) hv) (pow_ne_zero _ one_ne_zero)
    · rw [E2]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ht) (by simpa [add_comm] using hu)) (pow_ne_zero _ one_ne_zero)

theorem axis_or_special (x y w l z:K)(hC:x^3+y^3+w^3+l^3+z^3=0)
    (h2:(2:K)≠0)(h3:(3:K)≠0):
    Good (left x y w l z) ∨ Good (right x y w l z) ∨ Good (firstQ x y w l z 1 1) ∨
    (x+l=0 ∧ y+w=0 ∧ z=0):=by
  by_cases hB:y+w=0
  · by_cases hA:x+l=0
    · right;right;right
      have H:x= -l:=eq_neg_of_add_eq_zero_left hA
      have J:y= -w:=eq_neg_of_add_eq_zero_left hB
      rw [H,J,neg_pow,neg_pow] at hC
      have Hz:z^3=0:=by linear_combination hC
      exact ⟨hA,hB,by by_contra h;exact pow_ne_zero 3 h Hz⟩
    · rcases axis_right x y w l z hA hC h2 h3 with H|H
      · exact Or.inr (Or.inl H)
      · exact Or.inr (Or.inr (Or.inl H))
  · rcases axis_left x y w l z hB hC h2 h3 with H|H
    · exact Or.inl H
    · exact Or.inr (Or.inr (Or.inl H))
#print axioms axis_left
#print axioms axis_right
#print axioms axis_or_special
end D5RayFirstAxisRoute
