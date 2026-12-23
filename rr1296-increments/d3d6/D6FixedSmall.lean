
import D6FixedG78
import D6FixedOlder13419
namespace GammaActualSmallMasterFibres
open Polynomial AdjoinRoot GammaIntegralJetRows
variable {L : Type*} [Field L] [CharZero L] {ι : Type*} [Fintype ι]
def legacyWeight (ab : ι→ℕ×ℕ) (c : ι→L) (j : ι) := c j*((2:L)^(ab j).1*32^(ab j).2)
theorem packed_eval_linear (ab : ι→ℕ×ℕ) (c : ι→L) (b : ℕ) (x : L) :
    (pack ab c b).eval x=∑ j, if (ab j).2=b then c j*x^(ab j).1 else 0 := by
  unfold pack
  rw [eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [ *]
theorem qInvTwo (r : L) (s : L) (h : r=2*s) (n : ℕ) : r^n=2^n*s^n := by rw [h,mul_pow]
theorem legacy_branch_point_fixed (ab : ι→ℕ×ℕ) (c : ι→L) (b : ℕ) (x sx : L)
    (hx : x=2*sx)
    (h : ∑j, (if (ab j).2=b then legacyWeight ab c j*sx^(ab j).1 else 0)=0) :
    X-C x ∣ pack ab c b := by
  rw [dvd_iff_isRoot,IsRoot,packed_eval_linear]
  have key : (∑j, (if (ab j).2=b then legacyWeight ab c j*sx^(ab j).1 else 0)) =
      32^b*(∑j, (if (ab j).2=b then c j*x^(ab j).1 else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold legacyWeight
    split
    · rename_i hj
      rw [hj,qInvTwo x sx hx]
      ring
    · rename_i hj
      simp [hj]
  have unit : (32:L)^b≠0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.mp (key.symm.trans h)).resolve_left unit

theorem actual_ramified_endpoint_rows (ab : ι→ℕ×ℕ) (c : ι→L) (b : ℕ)
    (hm : ∑j, (if (ab j).2=b then legacyWeight ab c j*(-1:L)^(ab j).1 else 0)=0)
    (hp : ∑j, (if (ab j).2=b then legacyWeight ab c j else 0)=0) :
    (X+2:L[X])∣pack ab c b ∧ (X-2:L[X])∣pack ab c b := by
  constructor
  · have H := legacy_branch_point_fixed ab c b (-2) (-1) (by norm_num) hm
    simpa only [map_neg,map_ofNat,sub_neg_eq_add] using H
  · have H := legacy_branch_point_fixed ab c b (2) 1 (by norm_num) (by simpa only [one_pow,mul_one] using hp)
    simpa only [map_ofNat] using H

noncomputable def g6 : L[X] := X^2+2*X+4
noncomputable def smallS : AdjoinRoot (g6 : L[X]) :=
  AdjoinRoot.of g6 ((2:L)⁻¹)*root g6
theorem smallS_times : (root (g6:L[X]))=2*smallS := by
  unfold smallS
  rw [←mul_assoc,←map_ofNat (AdjoinRoot.of g6) 2,←map_mul,mul_inv_cancel₀ (by norm_num : (2:L)≠0),map_one,one_mul]
theorem smallS_quad : (smallS : AdjoinRoot (g6:L[X]))^2+smallS+1=0 := by
  have h : mk g6 (g6:L[X])=0 := mk_self
  change mk g6 (X^2+2*X+4:L[X])=0 at h
  simp only [map_add,map_mul,map_pow,map_ofNat,mk_X] at h
  rw [smallS_times] at h
  let g : AdjoinRoot (g6:L[X]) := AdjoinRoot.of g6 ((4:L)⁻¹)
  have H : 4*g=1 := by
    unfold g
    rw [←map_ofNat (AdjoinRoot.of g6) 4,←map_mul,mul_inv_cancel₀ (by norm_num : (4:L)≠0),map_one]
  linear_combination g*h-((smallS : AdjoinRoot (g6:L[X]))^2+smallS+1)*H

def ramA (a : ℕ) : L := if a%3=0 then 1 else if a%3=1 then 0 else -1
def ramB (a : ℕ) : L := if a%3=0 then 0 else if a%3=1 then 1 else -1
theorem actual_ramified_basis (a : ℕ) :
    (smallS : AdjoinRoot (g6:L[X]))^a =
      AdjoinRoot.of g6 (ramA a)+AdjoinRoot.of g6 (ramB a)*smallS := by
  have hc : (smallS : AdjoinRoot (g6:L[X]))^3=1 := by
    have h := smallS_quad (L:=L)
    linear_combination ((smallS : AdjoinRoot (g6:L[X]))-1)*h
  have hh := Nat.mod_add_div a 3
  nth_rewrite 1 [←hh]
  rw [pow_add,pow_mul,hc,one_pow,mul_one]
  have H : a%3<3 := Nat.mod_lt _ (by decide)
  interval_cases e : a%3 <;> simp [e,ramA,ramB] <;> (linear_combination (smallS_quad (L:=L)))

theorem actual_ramified_g6_rows (ab : ι→ℕ×ℕ) (c : ι→L) (b : ℕ)
    (hA : ∑j, (if (ab j).2=b then legacyWeight ab c j*ramA (ab j).1 else 0)=0)
    (hB : ∑j, (if (ab j).2=b then legacyWeight ab c j*ramB (ab j).1 else 0)=0) :
    g6∣pack ab c b := by
  have hmap (r : ℕ→L) (h : ∑j, (if (ab j).2=b then legacyWeight ab c j*r (ab j).1 else 0)=0) :
      ∑j, (if (ab j).2=b then AdjoinRoot.of g6 (legacyWeight ab c j)*AdjoinRoot.of g6 (r (ab j).1) else 0)=0 := by
    have hh := congrArg (AdjoinRoot.of (g6:L[X])) h
    simp only [map_sum,map_zero] at hh
    rw [←hh]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [ *]
  rw [←mk_eq_zero]
  let φ := AdjoinRoot.mk (g6:L[X])
  have H : (32:AdjoinRoot (g6:L[X]))^b * φ (pack ab c b)=0 := by
    unfold pack
    rw [map_sum,Finset.mul_sum]
    have hh :
       (∑ j, (32:AdjoinRoot (g6:L[X]))^b*φ (if (ab j).2=b then C (c j)*X^(ab j).1 else 0)) =
       (∑j, (if (ab j).2=b then AdjoinRoot.of g6 (legacyWeight ab c j)*AdjoinRoot.of g6 (ramA (ab j).1) else 0))+
       (∑j, (if (ab j).2=b then AdjoinRoot.of g6 (legacyWeight ab c j)*AdjoinRoot.of g6 (ramB (ab j).1) else 0))*smallS := by
      rw [Finset.sum_mul,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split
      · rename_i hr
        simp only [hr,if_true,φ,map_mul,map_pow,map_ofNat,mk_C,mk_X,smallS_times,mul_pow,actual_ramified_basis,legacyWeight]
        ring
      · rename_i hr
        simp [hr,φ]
    rw [hh,hmap ramA hA,hmap ramB hB,zero_mul,zero_add]
  let w : AdjoinRoot (g6:L[X]) := AdjoinRoot.of g6 ((32:L)⁻¹)
  have hw : w * (32:AdjoinRoot (g6:L[X]))=1 := by
    unfold w
    rw [←map_ofNat (AdjoinRoot.of g6) 32,←map_mul,inv_mul_cancel₀ (by norm_num : (32:L)≠0), map_one]
  have hh : w^b*((32:AdjoinRoot (g6:L[X]))^b*φ (pack ab c b))=0 := by rw [H,mul_zero]
  rw [←mul_assoc,←mul_pow,hw,one_pow,one_mul] at hh
  exact hh

#print axioms GammaActualSmallMasterFibres.actual_ramified_endpoint_rows
#print axioms GammaActualSmallMasterFibres.actual_ramified_g6_rows

theorem actual_G1_master_rows (u : L) (ab : ι→ℕ×ℕ) (c : ι→L) (hb : ∀k,(ab k).2≤2)
    (h : ∀j<3,(∑k, if (ab k).1=j then legacyWeight ab c k*(-u/2)^(ab k).2 else 0)=0) :
    (X:L[X])^3∣pack ab c 0+C (-16*u)*pack ab c 1+(C (-16*u))^2*pack ab c 2 := by
  have heq : pack ab c 0+C (-16*u)*pack ab c 1+C (-16*u)^2*pack ab c 2 =
      ∑k,C (c k*((-16:L)*u)^(ab k).2)*X^(ab k).1 := by
    have H := actual_eval_pack ab c (C (-16*u)) hb
    simpa only [oldValue,mul_assoc,mul_comm,mul_left_comm, map_mul,map_pow] using H
  rw [heq,X_pow_dvd_iff]
  intro j hj
  rw [finsetSum_coeff]
  have h0 :
    (∑ k, (C (c k * ((-16:L)*u)^(ab k).2)*X^(ab k).1).coeff j)*(2:L)^j =
      ∑k, if (ab k).1=j then legacyWeight ab c k*(-u/2)^(ab k).2 else 0 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff_C_mul,coeff_X_pow]
    split
    · rename_i hh
      have hh' : (ab k).1=j := by omega
      rw [if_pos hh',mul_one,legacyWeight,hh']
      have hu : (-16:L)*u=32*(-u/2) := by ring
      rw [hu,mul_pow]
      ring
    · rename_i hh
      have hh' : (ab k).1≠j := by omega
      simp [hh',hh]
  exact (mul_eq_zero.mp (h0.trans (h j hj))).resolve_right (pow_ne_zero _ (by norm_num))
#print axioms GammaActualSmallMasterFibres.actual_G1_master_rows
end GammaActualSmallMasterFibres
