import Lean

/- Standalone rational descent arithmetic adapter. This module formalizes the
constructive six-multiple step and selection interface; actual Picard group,
isogeny, rational group size, and 1296 labels are separate geometric inputs. -/
namespace RR1296D3SixDescentCore

structure AdditiveData (G : Type) where
  zero : G
  add : G → G → G
  diff : G → G → G
  smul : Nat → G → G
  add_zero : ∀ x, add x zero = x
  add_diff : ∀ c t, add t (diff c t) = c
  diff_self : ∀ x, diff x x = zero
  smul_one : ∀ x, smul 1 x = x
  smul_zero : ∀ n, smul n zero = zero
  smul_add : ∀ a b x, smul (a+b) x = add (smul a x) (smul b x)
  smul_mul : ∀ a b x, smul a (smul b x) = smul (a*b) x
  smul_diff : ∀ a x y, smul a (diff x y) = diff (smul a x) (smul a y)

def primaryExponent (m : Nat) : Nat := (m*m)*(m*m)
def inverseSix (M : Nat) : Nat := 5*(M/6)+1

theorem q_residue_to_m (q : Nat) (hq : q % 36 = 5) :
    ((q+1)/6) % 6 = 1 := by omega

theorem primaryExponent_mod (m : Nat) (hm : m % 6 = 1) :
    primaryExponent m % 6 = 1 := by
  have h2 : (m*m) % 6 = 1 := by
    rw [Nat.mul_mod, hm] <;> decide
  unfold primaryExponent
  rw [Nat.mul_mod, h2] <;> decide

theorem inverseSix_identity (M : Nat) (hm : M % 6 = 1) :
    6 * inverseSix M = 1 + M*5 := by
  unfold inverseSix
  omega

theorem kill_diff_of_match {G : Type} (A : AdditiveData G) (M : Nat)
    (c t : G) (hmatch : A.smul M c = A.smul M t) :
    A.smul M (A.diff c t) = A.zero := by
  rw [A.smul_diff, hmatch, A.diff_self]

theorem six_inverse_on_killed {G : Type} (A : AdditiveData G) (M : Nat)
    (hm : M % 6 = 1) (x : G) (hk : A.smul M x = A.zero) :
    A.smul 6 (A.smul (inverseSix M) x) = x := by
  rw [A.smul_mul, inverseSix_identity M hm, A.smul_add, A.smul_one]
  rw [Nat.mul_comm M 5, ← A.smul_mul, hk, A.smul_zero, A.add_zero]

theorem rational_preimage {G B : Type} (A : AdditiveData G)
    (psi : B → G) (d : G → B) (hcomp : ∀ x, psi (d x) = A.smul 6 x)
    (M : Nat) (hm : M % 6 = 1) (c t : G)
    (hmatch : A.smul M c = A.smul M t) :
    A.add t (psi (d (A.smul (inverseSix M) (A.diff c t)))) = c := by
  rw [hcomp, six_inverse_on_killed A M hm (A.diff c t)
    (kill_diff_of_match A M c t hmatch), A.add_diff]

theorem selected_label_preimage {G B L : Type} (A : AdditiveData G)
    (psi : B → G) (d : G → B) (tau : L → G)
    (hcomp : ∀ x, psi (d x) = A.smul 6 x)
    (q : Nat) (hq : q % 36 = 5)
    (hlabels : ∀ c : G, ∃ l : L,
       A.smul (primaryExponent ((q+1)/6)) c =
       A.smul (primaryExponent ((q+1)/6)) (tau l)) :
    ∀ c : G, ∃ l : L, ∃ r : B, A.add (tau l) (psi r) = c := by
  intro c
  let M := primaryExponent ((q+1)/6)
  have hm : M % 6 = 1 := primaryExponent_mod _ (q_residue_to_m q hq)
  obtain ⟨l, hl⟩ := hlabels c
  refine ⟨l, d (A.smul (inverseSix M) (A.diff c (tau l))), ?_⟩
  exact rational_preimage A psi d hcomp M hm c (tau l) hl

/-- The matching label is obtained constructively from [M]c, since M≡1 (mod6).
This reduces the required finite group inputs to an annihilator and an exact
surjection of the actual labels onto the six-torsion subgroup. -/
theorem smul_eq_self_of_six_killed {G : Type} (A : AdditiveData G)
    (M : Nat) (hm : M % 6 = 1) (x : G) (hk : A.smul 6 x = A.zero) :
    A.smul M x = x := by
  have hM : M = 1 + (M/6)*6 := by omega
  conv => lhs; rw [hM]
  rw [A.smul_add, A.smul_one, ← A.smul_mul, hk, A.smul_zero, A.add_zero]

theorem labels_match_of_six_torsion {G L : Type} (A : AdditiveData G)
    (tau : L → G) (M : Nat) (hm : M % 6 = 1)
    (hann : ∀ c, A.smul (6*M) c = A.zero)
    (htau : ∀ x, A.smul 6 x = A.zero → ∃ l, tau l = x) :
    ∀ c, ∃ l, A.smul M c = A.smul M (tau l) := by
  intro c
  have hk : A.smul 6 (A.smul M c) = A.zero := by
    rw [A.smul_mul, hann]
  obtain ⟨l, hl⟩ := htau (A.smul M c) hk
  refine ⟨l, ?_⟩
  rw [hl, smul_eq_self_of_six_killed A M hm _ hk]

theorem rational_preimage_from_torsion_labels {G B L : Type} (A : AdditiveData G)
    (psi : B → G) (d : G → B) (tau : L → G)
    (hcomp : ∀ x, psi (d x) = A.smul 6 x)
    (q : Nat) (hq : q % 36 = 5)
    (hann : ∀ c, A.smul (6 * primaryExponent ((q+1)/6)) c = A.zero)
    (htau : ∀ x, A.smul 6 x = A.zero → ∃ l, tau l = x) :
    ∀ c : G, ∃ l : L, ∃ r : B, A.add (tau l) (psi r) = c := by
  apply selected_label_preimage A psi d tau hcomp q hq
  exact labels_match_of_six_torsion A tau _ (primaryExponent_mod _ (q_residue_to_m q hq)) hann htau

#print axioms q_residue_to_m
#print axioms primaryExponent_mod
#print axioms inverseSix_identity
#print axioms kill_diff_of_match
#print axioms six_inverse_on_killed
#print axioms rational_preimage
#print axioms selected_label_preimage
#print axioms smul_eq_self_of_six_killed
#print axioms labels_match_of_six_torsion
#print axioms rational_preimage_from_torsion_labels
end RR1296D3SixDescentCore
