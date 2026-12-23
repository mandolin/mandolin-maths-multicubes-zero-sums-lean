import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin

open Polynomial
namespace GammaFixedActualG2
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def sourceP : K[X] := C 128 * X^6 - C 8192

def sourceNorm (P A B D : K[X]) : K[X] :=
  A^3 + P*(B^3 + P*D^3) - C 3*P*A*B*D

theorem P_degree : (sourceP : K[X]).natDegree ≤ 6 := by
  unfold sourceP
  have h1 : (C (128:K) * X^6).natDegree ≤ 6 := by
    simpa using (natDegree_mul_le_of_le (show (C (128:K)).natDegree ≤ 0 by simp)
      (show (X^6 : K[X]).natDegree ≤ 6 by simp))
  have h2 : (C (8192:K)).natDegree ≤ 6 := by simp
  simpa using natDegree_sub_le_of_le h1 h2

theorem reflect_sub' (p q : K[X]) (n : ℕ) : (p-q).reflect n=p.reflect n-q.reflect n := by
  ext i
  simp only [coeff_reflect,coeff_sub]

theorem reflectP : (sourceP : K[X]).reflect 6 = C 128-C 8192*X^6 := by
  rw [sourceP,reflect_sub',reflect_C_mul_X_pow,reflect_C,revAt_le (by decide)]
  simp

theorem reflected_norm (n : ℕ) (hn : 4≤n) (A B D : K[X])
    (ha : A.natDegree≤n) (hb : B.natDegree≤n-2) (hd : D.natDegree≤n-4) :
    (sourceNorm sourceP A B D).reflect (3*n) =
      sourceNorm ((sourceP : K[X]).reflect 6) (A.reflect n) (B.reflect (n-2)) (D.reflect (n-4)) := by
  have pdeg : (sourceP : K[X]).natDegree ≤ 6 := P_degree
  have h6 : 6+3*(n-4)=3*(n-2) := by omega
  have hb3 := Polynomial.natDegree_pow_le_of_le 3 hb
  have hd3 := Polynomial.natDegree_pow_le_of_le 3 hd
  have hpd : (sourceP*D^3).natDegree≤3*(n-2) := by
    rw [← h6]
    exact Polynomial.natDegree_mul_le_of_le pdeg hd3
  have hbpd : (B^3 + sourceP*D^3).natDegree≤3*(n-2) := by
    simpa using Polynomial.natDegree_add_le_of_le (p:=B^3) (q:=sourceP*D^3) hb3 hpd
  have hh : ((C (3:K))*sourceP*A*B*D).natDegree ≤ (((0+6)+n)+(n-2))+(n-4) :=
    Polynomial.natDegree_mul_le_of_le
     (Polynomial.natDegree_mul_le_of_le
       (Polynomial.natDegree_mul_le_of_le
         (Polynomial.natDegree_mul_le_of_le (by simp) pdeg) ha) hb) hd
  have rp (p : K[X]) (d : ℕ) (hp : p.natDegree≤d) :
      (p^3).reflect (3*d) = (p.reflect d)^3 := by
    have hdg := Polynomial.natDegree_mul_le_of_le hp hp
    rw [show 3*d=d+d+d by omega,pow_succ,pow_two,reflect_mul _ _ hdg hp,
      reflect_mul _ _ hp hp]
    ring
  unfold sourceNorm
  rw [reflect_sub',reflect_add,rp A n ha]
  rw [show (3*n)=6+3*(n-2) by omega, reflect_mul _ _ pdeg hbpd,reflect_add,
    rp B (n-2) hb]
  have hj : (sourceP*D^3).reflect (3*(n-2)) =
      (sourceP : K[X]).reflect 6*(D.reflect (n-4))^3 := by
    rw [← h6,reflect_mul _ _ pdeg hd3,rp D (n-4) hd]
  rw [hj]
  have hk : (C (3:K)*sourceP*A*B*D).reflect (6+3*(n-2)) =
      C 3*(sourceP : K[X]).reflect 6*A.reflect n*B.reflect (n-2)*D.reflect (n-4) := by
    rw [show 6+3*(n-2)=(((0+6)+n)+(n-2))+(n-4) by omega]
    rw [reflect_mul _ _ (Polynomial.natDegree_mul_le_of_le
      (Polynomial.natDegree_mul_le_of_le
        (Polynomial.natDegree_mul_le_of_le (by simp) pdeg) ha) hb) hd,
      reflect_mul _ _ (Polynomial.natDegree_mul_le_of_le
        (Polynomial.natDegree_mul_le_of_le (by simp) pdeg) ha) hb,
      reflect_mul _ _ (Polynomial.natDegree_mul_le_of_le (by simp) pdeg) ha,
      reflect_mul _ _ (show (C (3:K)).natDegree≤0 by simp) pdeg,reflect_C]
    simp
  rw [hk]

theorem norm_branch_factor (P A B D Z : K[X]) :
    sourceNorm P A B D =
      (A+Z*B+Z^2*D)*(A^2+(Z*B)^2+(Z^2*D)^2-A*(Z*B)-A*(Z^2*D)-(Z*B)*(Z^2*D)) +
      (P-Z^3)*(B^3+(P+Z^3)*D^3-C 3*A*B*D) := by
  unfold sourceNorm
  rw [map_ofNat]
  ring

theorem high_G2_actual
    (n : ℕ) (hn : 4≤n) (A B D : K[X]) (u : K) (hu : u^3=2)
    (ha : A.natDegree≤n) (hb : B.natDegree≤n-2) (hd : D.natDegree≤n-4)
    (hrows : ∀ i < 3, (A.reflect n).coeff i +
      (4*u)*(B.reflect (n-2)).coeff i + (4*u)^2*(D.reflect (n-4)).coeff i =0) :
    (sourceNorm sourceP A B D).natDegree≤3*n-3 := by
  let Z : K[X] := C (4*u)
  let N := sourceNorm sourceP A B D
  have hz : Z^3 = C (128:K) := by
    change (C (4*u))^3 = C (128:K)
    rw [← map_pow,mul_pow,hu]
    norm_num
  have hf : X^3 ∣ A.reflect n + Z*B.reflect (n-2) + Z^2*D.reflect (n-4) := by
    apply (Polynomial.X_pow_dvd_iff).2
    intro i hi
    change (A.reflect n + C (4*u)*B.reflect (n-2) + C (4*u)^2*D.reflect (n-4)).coeff i = 0
    rw [← map_pow]
    simpa only [coeff_add,coeff_C_mul] using hrows i hi
  have hP : (X:K[X])^3 ∣ (sourceP : K[X]).reflect 6 - Z^3 := by
    rw [reflectP,hz]
    use -C (8192:K)*X^3
    ring
  have hbnd : (X:K[X])^3 ∣ N.reflect (3*n) := by
    change (X:K[X])^3 ∣ (sourceNorm sourceP A B D).reflect (3*n)
    rw [reflected_norm n hn A B D ha hb hd, norm_branch_factor _ _ _ _ Z]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_left hP _)
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases hib : i≤3*n
  · have hi' : 3*n-i < 3 := by omega
    have hN := (Polynomial.X_pow_dvd_iff).1 hbnd _ hi'
    rw [Polynomial.coeff_reflect,Polynomial.revAt_le (by omega : 3*n-i≤3*n),show 3*n-(3*n-i)=i by omega] at hN
    exact hN
  · have hP : (sourceP : K[X]).natDegree≤6 := P_degree
    have hb3 := Polynomial.natDegree_pow_le_of_le 3 hb
    have hd3 := Polynomial.natDegree_pow_le_of_le 3 hd
    have h1 := Polynomial.natDegree_mul_le_of_le hP hd3
    have h2 : (B^3 + sourceP*D^3).natDegree≤3*(n-2) := by
      have hh : 6+3*(n-4)=3*(n-2) := by omega
      have h1' : (sourceP*D^3 : K[X]).natDegree≤3*(n-2) := by rw [←hh]; exact h1
      simpa using Polynomial.natDegree_add_le_of_le hb3 h1'
    have h3 := Polynomial.natDegree_mul_le_of_le hP h2
    have h4 := Polynomial.natDegree_mul_le_of_le
      (Polynomial.natDegree_mul_le_of_le
        (Polynomial.natDegree_mul_le_of_le
          (Polynomial.natDegree_mul_le_of_le (show (C (3:K)).natDegree≤0 by simp) hP) ha) hb) hd
    have h5 : (A^3+sourceP*(B^3+sourceP*D^3)).natDegree≤3*n := by
      have h3' : (sourceP*(B^3+sourceP*D^3) : K[X]).natDegree≤3*n := by
        convert h3 using 1 <;> omega
      simpa using Polynomial.natDegree_add_le_of_le (Polynomial.natDegree_pow_le_of_le 3 ha) h3'
    have h4' : (C (3:K)*sourceP*A*B*D).natDegree≤3*n := by convert h4 using 1 <;> omega
    have hdeg : N.natDegree≤3*n := by
      simpa [N,sourceNorm] using Polynomial.natDegree_sub_le_of_le h5 h4'
    change N.coeff i=0
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)


def oldIntegralRow (n j : ℕ) (u : K) (x y z : K) : K :=
  (2:K)^(n-j)*x +
    (2:K)^(n-j-2)*32*(u/2)*y +
    (2:K)^(n-j-4)*32^2*(u/2)^2*z

theorem oldIntegralRow_exact (n j : ℕ) (h : j+4≤n) (u x y z : K) :
    oldIntegralRow n j u x y z =
      (2:K)^(n-j)*(x+(4*u)*y+(4*u)^2*z) := by
  have h1 : n-j=(n-j-2)+2 := by omega
  have h2 : n-j=(n-j-4)+4 := by omega
  unfold oldIntegralRow
  have q1 : (2:K)^(n-j-2)*32*(u/2)=(2:K)^(n-j)*(4*u) := by
    nth_rewrite 2 [h1]
    rw [pow_add]
    ring
  have q2 : (2:K)^(n-j-4)*32^2*(u/2)^2=(2:K)^(n-j)*(4*u)^2 := by
    nth_rewrite 2 [h2]
    rw [pow_add]
    ring
  rw [q1,q2]
  ring

theorem high_G2_from_old_kernel_rows
    (n : ℕ) (hn : 6≤n) (A B D : K[X]) (u : K) (hu : u^3=2)
    (ha : A.natDegree≤n) (hb : B.natDegree≤n-2) (hd : D.natDegree≤n-4)
    (hOld : ∀ i < 3, oldIntegralRow n i u
      ((A.reflect n).coeff i) ((B.reflect (n-2)).coeff i) ((D.reflect (n-4)).coeff i)=0) :
    (sourceNorm sourceP A B D).natDegree≤3*n-3 := by
  apply high_G2_actual n (by omega) A B D u hu ha hb hd
  intro i hi
  have h := hOld i hi
  rw [oldIntegralRow_exact n i (by omega)] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))

#print axioms GammaFixedActualG2.high_G2_from_old_kernel_rows

#print axioms GammaFixedActualG2.high_G2_actual
end
end GammaFixedActualG2


open Polynomial
namespace GammaFixedRamifiedActual
noncomputable section
variable {R : Type*} [CommRing R]

def cubicNorm (P A B Cc : R[X]) : R[X] := A^3 + P*(B^3+P*Cc^3) - Polynomial.C 3*P*A*B*Cc

theorem ramified_first {P A B Cc D : R[X]} (hP : D ∣ P) (hA : D ∣ A) :
    D ∣ cubicNorm P A B Cc := by
  obtain ⟨p,rfl⟩ := hP
  obtain ⟨a,rfl⟩ := hA
  use D^2*a^3+p*(B^3+D*p*Cc^3)-Polynomial.C 3*D*p*a*B*Cc
  unfold cubicNorm
  ring

theorem ramified_second {P A B Cc D : R[X]} (hP : D ∣ P)
    (hA : D ∣ A) (hB : D ∣ B) :
    D^2 ∣ cubicNorm P A B Cc := by
  obtain ⟨p,rfl⟩ := hP
  obtain ⟨a,rfl⟩ := hA
  obtain ⟨b,rfl⟩ := hB
  use D*a^3+D^2*p*b^3+p^2*Cc^3-Polynomial.C 3*D*p*a*b*Cc
  unfold cubicNorm
  ring

theorem ramified_g5_g6_g9 (P A B Cc D : R[X]) (m : ℕ) (hm : m≤2)
    (hP : D ∣ P) (hA : 1≤m → D ∣ A) (hB : 2≤m → D ∣ B) :
    D^m ∣ cubicNorm P A B Cc := by
  have hx : m=0 ∨ m=1 ∨ m=2 := by omega
  rcases hx with rfl|rfl|rfl
  · simp
  · simpa using ramified_first (B:=B) (Cc:=Cc) hP (hA (by decide))
  · exact ramified_second (Cc:=Cc) hP (hA (by decide)) (hB (by decide))

def integralP : R[X] := Polynomial.C 128 * X^6 - Polynomial.C 8192
def g5 : R[X] := X + Polynomial.C 2
def g6 : R[X] := X^2 + Polynomial.C 2*X + Polynomial.C 4
def g9 : R[X] := X - Polynomial.C 2

theorem integralP_ramified : (g5 : R[X]) ∣ integralP ∧
    (g6 : R[X]) ∣ integralP ∧ (g9 : R[X]) ∣ integralP := by
  have h : (integralP : R[X]) =
      Polynomial.C 128 * ((g5:R[X])*g6*g9*(X^2-Polynomial.C 2*X+Polynomial.C 4)) := by
    simp only [integralP,g5,g6,g9,map_ofNat]
    ring
  rw [h]
  constructor
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  constructor
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
#print axioms GammaFixedRamifiedActual.ramified_g5_g6_g9
#print axioms GammaFixedRamifiedActual.integralP_ramified
end
end GammaFixedRamifiedActual

namespace GammaFixedActualG2
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem coarse_source_norm (n : ℕ) (hn : 4≤n) (A B D : K[X])
    (ha : A.natDegree≤n) (hb : B.natDegree≤n-2) (hd : D.natDegree≤n-4) :
    (sourceNorm sourceP A B D).natDegree≤3*n := by
  have hP : (sourceP : K[X]).natDegree≤6 := P_degree
  have hb3 := Polynomial.natDegree_pow_le_of_le 3 hb
  have hd3 := Polynomial.natDegree_pow_le_of_le 3 hd
  have h1 := Polynomial.natDegree_mul_le_of_le hP hd3
  have h2 : (B^3 + sourceP*D^3).natDegree≤3*(n-2) := by
    have hh : 6+3*(n-4)=3*(n-2) := by omega
    have h1' : (sourceP*D^3 : K[X]).natDegree≤3*(n-2) := by rw [←hh]; exact h1
    simpa using Polynomial.natDegree_add_le_of_le hb3 h1'
  have h3 := Polynomial.natDegree_mul_le_of_le hP h2
  have h4 := Polynomial.natDegree_mul_le_of_le
    (Polynomial.natDegree_mul_le_of_le
      (Polynomial.natDegree_mul_le_of_le
        (Polynomial.natDegree_mul_le_of_le (show (C (3:K)).natDegree≤0 by simp) hP) ha) hb) hd
  have h5 : (A^3+sourceP*(B^3+sourceP*D^3)).natDegree≤3*n := by
    have h3' : (sourceP*(B^3+sourceP*D^3) : K[X]).natDegree≤3*n := by
      convert h3 using 1 <;> omega
    simpa using Polynomial.natDegree_add_le_of_le (Polynomial.natDegree_pow_le_of_le 3 ha) h3'
  have h4' : (C (3:K)*sourceP*A*B*D).natDegree≤3*n := by convert h4 using 1 <;> omega
  simpa [sourceNorm] using Polynomial.natDegree_sub_le_of_le h5 h4'

theorem actual_fixed_G1 (A B D : K[X]) (u : K) (hu : u^3=2)
    (hOld : X^3 ∣ A + C (-16*u)*B + C (-16*u)^2*D) :
    X^3 ∣ sourceNorm sourceP A B D := by
  let Z : K[X] := C (-16*u)
  have hz : Z^3 = C (-8192:K) := by
    change (C (-16*u))^3 = C (-8192:K)
    rw [← map_pow,mul_pow,hu]
    norm_num
  have hp : (X:K[X])^3 ∣ sourceP-Z^3 := by
    rw [hz,sourceP]
    use C (128:K)*X^3
    simp only [map_neg,map_ofNat]
    ring
  rw [norm_branch_factor _ _ _ _ Z]
  exact dvd_add (dvd_mul_of_dvd_left hOld _) (dvd_mul_of_dvd_left hp _)

theorem actual_fixed_high_cutoff (n b1 degH : ℕ) (hn : 6≤n) (h1 : b1≤1)
    (hcut : degH+27=3*n-3*b1)
    (A B D : K[X]) (u : K) (hu : u^3=2)
    (ha : A.natDegree≤n) (hb : B.natDegree≤n-2) (hd : D.natDegree≤n-4)
    (hOld : b1=1 → ∀ i < 3, oldIntegralRow n i u
      ((A.reflect n).coeff i) ((B.reflect (n-2)).coeff i) ((D.reflect (n-4)).coeff i)=0)
    (i : ℕ) (hi : degH+28≤i) :
    (sourceNorm sourceP A B D).coeff i=0 := by
  have hcases : b1=0 ∨ b1=1 := by omega
  rcases hcases with rfl | rfl
  · have h := coarse_source_norm n (by omega) A B D ha hb hd
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · have h := high_G2_from_old_kernel_rows n hn A B D u hu ha hb hd (hOld rfl)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

def trim {R : Type*} [CommRing R] (N : R[X]) (top : ℕ) : R[X] :=
  ∑ i ∈ Finset.range top, Polynomial.monomial i (N.coeff i)

theorem trim_coeff {R : Type*} [CommRing R] (N : R[X]) (top i : ℕ) :
    (trim N top).coeff i = if i < top then N.coeff i else 0 := by
    rw [trim,Polynomial.finsetSum_coeff]
    classical
    by_cases hi : i < top
    · rw [if_pos hi,Finset.sum_eq_single i]
      · simp
      · intro j hj hne; simp [Polynomial.coeff_monomial,hne]
      · intro hn; exact (hn (Finset.mem_range.mpr hi)).elim
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro j hj
      have hne : j ≠ i := fun h => hi (h ▸ Finset.mem_range.mp hj)
      simp [Polynomial.coeff_monomial,hne]

theorem actual_low_remainder_pull {R : Type*} [CommRing R]
    (lo : R→+*K) (N H : R[X]) (top : ℕ) (hm : H.Monic)
    (hcut : ∀ i≥top, (map lo N).coeff i=0)
    (hH : map lo H ∣ map lo N) :
    map lo ((trim N top) %ₘ H) = 0 := by
  have htr : map lo (trim N top)=map lo N := by
    ext i
    rw [Polynomial.coeff_map,trim_coeff]
    by_cases hi : i < top
    · simp [hi,Polynomial.coeff_map]
    · rw [if_neg hi, map_zero, hcut _ (by omega)]
  rw [Polynomial.map_modByMonic _ hm,htr]
  exact (Polynomial.modByMonic_eq_zero_iff_dvd (hm.map lo)).2 hH
#print axioms GammaFixedActualG2.actual_fixed_G1
#print axioms GammaFixedActualG2.actual_fixed_high_cutoff
#print axioms GammaFixedActualG2.actual_low_remainder_pull
end
end GammaFixedActualG2


open Matrix
namespace GammaFixedActualKernel
variable {K : Type*} [Field K] {r f : Type*} [Fintype r] [DecidableEq r]
    [Fintype f] [DecidableEq f]

def fixedColumns (U : Matrix r f K) : Matrix (r ⊕ f) f K :=
  fun j k => Sum.elim (fun i => -(U i k)) (fun i => if i=k then 1 else 0) j

def fixedReorderedRREF (U : Matrix r f K) : Matrix r (r ⊕ f) K :=
  fun i j => Sum.elim (fun k => if i=k then 1 else 0) (fun k => U i k) j

theorem fixedColumns_kernel (U : Matrix r f K) :
    fixedReorderedRREF U * fixedColumns U=0 := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, fixedReorderedRREF, fixedColumns,
    Sum.elim_inl,Sum.elim_inr,ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero, Matrix.zero_apply]
  classical
  rw [Finset.sum_ite_eq,Finset.sum_ite_eq']
  simp

def rowScale {α β : Type*} [DecidableEq α] (A : Matrix α β K) (i : α) (u : K) : Matrix α β K :=
  fun j k => if j=i then u*A j k else A j k

def rowAdd {α β : Type*} [DecidableEq α] (A : Matrix α β K) (i j : α) (u : K) : Matrix α β K :=
  fun a k => if a=i then A a k + u*A j k else A a k

theorem rowScale_kernel_iff {α β γ : Type*} [DecidableEq α] [Fintype β]
    (A : Matrix α β K) (B : Matrix β γ K) (i : α) (u : K) (hu : u ≠ 0) :
    rowScale A i u * B = 0 ↔ A*B=0 := by
  have h (j : α) (k : γ) :
      (rowScale A i u * B) j k = if j=i then u*(A*B) j k else (A*B) j k := by
    by_cases hj : j=i
    · simp only [Matrix.mul_apply,rowScale,hj,if_true,Finset.mul_sum,mul_assoc]
    · simp [Matrix.mul_apply,rowScale,hj]
  constructor
  · intro hz
    ext j k
    have hh := congrFun (congrFun hz j) k
    rw [h, Matrix.zero_apply] at hh
    by_cases hj : j=i
    · subst j
      simp only [if_true] at hh
      exact (mul_eq_zero.mp hh).resolve_left hu
    · simpa only [hj,if_false,Matrix.zero_apply] using hh
  · intro hz
    ext j k
    simp [h,hz]

theorem rowAdd_kernel_iff {α β γ : Type*} [DecidableEq α] [Fintype β]
    (A : Matrix α β K) (B : Matrix β γ K) (i j : α) (u : K) (hi : i ≠ j) :
    rowAdd A i j u * B = 0 ↔ A*B=0 := by
  have h (a : α) (k : γ) :
      (rowAdd A i j u * B) a k = if a=i then (A*B) a k + u*(A*B) j k else (A*B) a k := by
    by_cases ha : a=i
    · simp only [Matrix.mul_apply,rowAdd,ha,if_true,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
    · simp [Matrix.mul_apply,rowAdd,ha]
  constructor
  · intro hz
    ext a k
    have hh := congrFun (congrFun hz a) k
    rw [h, Matrix.zero_apply] at hh
    have hj := congrFun (congrFun hz j) k
    rw [h,if_neg (Ne.symm hi),Matrix.zero_apply] at hj
    by_cases ha : a=i
    · simpa [ha,hj] using hh
    · simpa [ha] using hh
  · intro hz
    ext a k
    simp [h,hz]
#print axioms GammaFixedActualKernel.fixedColumns_kernel
#print axioms GammaFixedActualKernel.rowScale_kernel_iff
#print axioms GammaFixedActualKernel.rowAdd_kernel_iff
end GammaFixedActualKernel
