
import RR1296D3QuarticJets
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

namespace RR1296D3Separable
open RR1296D3Bridge RR1296D3Quartic Polynomial
private def d {K : Type*} [Field K] (u t : K) : K :=
  t^4+(u+u^2)*t^3+(2+u+u^2/2)*t^2+(1+u+u^2/2)*t+u^2/2
private def dd {K : Type*} [Field K] (u t : K) : K :=
  4*t^3+3*(u+u^2)*t^2+2*(2+u+u^2/2)*t+(1+u+u^2/2)

private theorem bezout {K : Type*} [Field K] [CharZero K] (u t : K)
    (hu : u^3=2) (hd : d u t=0) (he : dd u t=0) : False := by
  have H : (554342 : K) = 0 := by
    unfold d at hd
    unfold dd at he
    linear_combination -(1706720*u^2*t^2 + 2364744*u^2*t + 2104292*u^2 + 1689760*u*t^2 + 2803344*u*t + 2059476*u + 2827904*t^2 + 3680976*t + 3313992) * hd + (426680*u^2*t^3 + 873540*u^2*t^2 + 1135004*u^2*t + 509526*u^2 + 422440*u*t^3 + 1090920*u*t^2 + 1287840*u*t + 700174*u + 706976*t^3 + 1344804*t^2 + 1810728*t + 894592) * he - (-426680*u*t^5 - 170804*u*t^4 + 351868*u*t^3 + 12474*u*t^2 - 1157490*u*t - 797383*u - 849120*t^5 - 550508*t^4 + 262648*t^3 + 860622*t^2 - 1037552*t - 170125) * hu
  norm_num at H

private theorem actual_evals {K : Type*} [Field K] (u a : K) (g : Nat) :
    let m : K := if g=6 then 1 else -1
    (quarticD u g).eval a = d u (m*a) ∧
    (quarticD u g).derivative.eval a = m * dd u (m*a) := by
  by_cases h : g=6 <;> constructor <;>
    simp [quarticD,d,dd,h,Polynomial.derivative_add,Polynomial.derivative_mul,
      Polynomial.derivative_C,Polynomial.derivative_pow,Polynomial.derivative_neg] <;> ring

theorem quartic_roots_nodup {K : Type*} [Field K] [CharZero K] (u : K) (g : Nat)
    (hu : u^3=2) : (quarticD u g).roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra h
  have hlt : 1 < (quarticD u g).rootMultiplicity a := by
    rw [← (quarticD u g).count_roots]
    omega
  obtain ⟨ha,hda⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot
    (actual_quartic_monic_degree u g).1.ne_zero).mp hlt
  let m : K := if g=6 then 1 else -1
  have hm : m ≠ 0 := by by_cases h' : g=6 <;> simp [m,h']
  obtain ⟨hD,hDD⟩ := actual_evals u a g
  exact bezout u (m*a) hu (hD.symm.trans ha)
    ((mul_eq_zero.mp (hDD.symm.trans hda)).resolve_left hm)

theorem quartic_splits_nodup {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (u : K) (g : Nat) (hu : u^3=2) :
    (quarticD u g).Splits ∧ (quarticD u g).roots.Nodup :=
  ⟨IsAlgClosed.splits _,quartic_roots_nodup u g hu⟩
end RR1296D3Separable
#print axioms RR1296D3Separable.quartic_roots_nodup
#print axioms RR1296D3Separable.quartic_splits_nodup

