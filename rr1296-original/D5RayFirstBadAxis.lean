import D5RayFirstSplitBox
namespace D5RayFirstBadAxis
open D5RayMove
variable {K:Type*}[Field K]

/-- If the chosen axis produces the bad projection pattern, cubic
    equation with char≠2,3 excludes r=±t. -/
theorem bad_axis_units (r t z:K)(ht:t≠0)(h2:(2:K)≠0)(h3:(3:K)≠0)
    (hz:z=r∨z= -r)(hC:2*t^3+z^3=0):
    r+t≠0 ∧ t-r≠0:=by
  have H:(z=t∨z= -t)→False:=by
    rintro (hz'|hz')
    · rw [hz'] at hC
      have E:3*t^3=0:=by linear_combination hC
      exact mul_ne_zero h3 (pow_ne_zero _ ht) E
    · rw [hz'] at hC
      have E:t^3=0:=by linear_combination hC
      exact pow_ne_zero _ ht E
  constructor
  · intro E
    have hr:r= -t:=eq_neg_of_add_eq_zero_left E
    rw [hr] at hz
    exact H (by rcases hz with HH|HH;exact Or.inr HH;exact Or.inl (by simpa using HH))
  · intro E
    have hr:r=t:=(sub_eq_zero.mp E).symm
    rw [hr] at hz
    exact H hz

/-- Recovery from the bad first-axis pattern using both unit center
    coordinates. Both cross sums are the stated nonzero monomials. -/
theorem left_bad_pattern (r t z a b:K):
    let Q:=firstQ r t t (-r) z a b
    Q 0+Q 2=2*t*(r+t)*a^2 ∧ Q 1+Q 3=2*t*(t-r)*b^2:=by
  simp [firstQ,firstD,firstJ]
  constructor <;> ring

theorem right_bad_pattern (r t z a b:K):
    let Q:=firstQ t r (-r) t z a b
    Q 0+Q 2=2*t*(t-r)*b^2 ∧ Q 1+Q 3=2*t*(t+r)*a^2:=by
  simp [firstQ,firstD,firstJ]
  constructor <;> ring

/-- Bad after the left swap means the exact pre-swap tuple,
    not just an abstract isomorphism type. -/
theorem first_axis_failure_left (x y w l z:K)
    (hA:x+l=0)(hP:y-w=0)(hF:(x+z)*(z+l)=0):
    w=y ∧ l= -x ∧ (z=x∨z= -x):=by
  have hw:w=y:=(sub_eq_zero.mp hP).symm
  have hl:l= -x:=eq_neg_of_add_eq_zero_right hA
  rw [hl] at hF
  refine ⟨hw,hl,?_⟩
  rcases mul_eq_zero.mp hF with H|H
  · exact Or.inr (eq_neg_of_add_eq_zero_right H)
  · exact Or.inl (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using H))

theorem first_axis_failure_right (x y w l z:K)
    (hA:y+w=0)(hP:x-l=0)(hF:(y+z)*(z+w)=0):
    l=x ∧ w= -y ∧ (z=y∨z= -y):=by
  exact first_axis_failure_left y x l w z hA hP hF
#print axioms bad_axis_units
#print axioms left_bad_pattern
#print axioms right_bad_pattern
#print axioms first_axis_failure_left
#print axioms first_axis_failure_right
end D5RayFirstBadAxis
