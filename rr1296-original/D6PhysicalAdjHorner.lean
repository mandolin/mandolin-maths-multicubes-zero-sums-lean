import D6ActualUpper
set_option linter.all false
open Polynomial Matrix Triple61Mathlib GammaQuotientAdjCommute
namespace D6PhysicalAdjHorner
variable {K V : Type*} [CommRing K] [Nontrivial K] [Fintype V] [DecidableEq V]
noncomputable def physical (M : Matrix V V K) (y : V→K) (k : Nat) : Nat→V→K
  | 0 => y
  | l+1 => M*ᵥ physical M y (k+1) l + M.charpoly.coeff (k+1)•y
theorem physical_matrix (M : Matrix V V K) (y : V→K) (k l : Nat) :
    physical M y k l = (M^l+adjHorner M k l)*ᵥy := by
  induction l generalizing k with
  | zero => simp [physical,adjHorner]
  | succ l ih =>
    rw [physical,ih,Matrix.mulVec_mulVec]
    have hs := commute_with_horner M M rfl (k+1) l
    rw [adjHorner,pow_succ',mul_add,hs,Matrix.add_mulVec]
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
    abel
theorem physical_raw_adjugate (M : Matrix V V K) (y : V→K) (hn : 0<Fintype.card V) :
    (-1:K)^(Fintype.card V-1) • physical M y 0 (Fintype.card V-1) =
      M.adjugate *ᵥ y := by
  let l := Fintype.card V-1
  have hlen : Fintype.card V=l+1 := by dsimp [l]; omega
  have hcoef : M.charpoly.coeff (l+1)=1 := by
    rw [←hlen,←Matrix.charpoly_natDegree_eq_dim M]
    exact M.charpoly_monic.leadingCoeff
  have hsum : M^l+adjHorner M 0 l=adjHorner M 0 (Fintype.card V) := by
    rw [adjHorner_sum,adjHorner_sum,hlen,Finset.sum_range_succ,Nat.zero_add,hcoef,one_smul,add_comm]
  have ha := adjPoly_zero_horner M
  rw [adjPoly_zero_is_adj_neg,←neg_one_smul K M,Matrix.adjugate_smul] at ha
  have hh : ((-1:K)^l)^2=1 := by rw [←pow_mul,mul_comm,pow_mul]; simp
  change (-1:K)^l • physical M y 0 l=_
  rw [physical_matrix,hsum,←ha,←Matrix.smul_mulVec,smul_smul,←pow_two,hh,one_smul]
#print axioms physical_matrix
#print axioms physical_raw_adjugate
end D6PhysicalAdjHorner

