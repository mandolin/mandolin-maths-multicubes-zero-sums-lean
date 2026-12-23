
import D6FixedOlder13419
import D6FixedG34
import D6FixedG78
import D6FixedH
namespace GammaActualFixedStartJoined
open Polynomial
variable {L : Type*} [Field L] [CharZero L]
noncomputable def actualH (u i : L) (k1 k3 k4 k5 k6 k7 k8 k9 : ℕ) : L[X] :=
  (X:L[X])^(3*k1)*GammaFixedSupportCoprime.midB^k3*(GammaFixedSupportCoprime.g4 i)^(2*k4)*
  GammaFixedSupportCoprime.g5^k5*GammaFixedSupportCoprime.g6^k6*(GammaFixedSupportCoprime.D (C u))^k7*
  (GammaFixedSupportCoprime.Dr (C u))^k8*GammaFixedSupportCoprime.g9^k9

theorem actual_local_fixed_H (u i : L) (hu : u^3=2) (hi : i^2= -1)
    (A B Q : L[X]) (f1 f3 f4 f7 f8 : Bool) (k5 k6 k9 : ℕ)
    (h5 : k5≤2) (h6 : k6≤2) (h9 : k9≤2)
    (g1 : f1=true → (X:L[X])^3∣ A+C (-16*u)*B+C (-16*u)^2*Q)
    (g34 : GammaFixedSupportCoprime.midB^(if f3 then 1 else 0)*
      (GammaFixedSupportCoprime.g4 i)^(if f4 then 2 else 0) ∣
      GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP A B Q)
    (g5a : 1≤k5 → GammaFixedSupportCoprime.g5 ∣ A)
    (g5b : 2≤k5 → GammaFixedSupportCoprime.g5 ∣ B)
    (g6a : 1≤k6 → GammaFixedSupportCoprime.g6 ∣ A)
    (g6b : 2≤k6 → GammaFixedSupportCoprime.g6 ∣ B)
    (g9a : 1≤k9 → GammaFixedSupportCoprime.g9 ∣ A)
    (g9b : 2≤k9 → GammaFixedSupportCoprime.g9 ∣ B)
    (g7 : f7=true → (GammaActualG7G8.D (C u))^2 ∣ GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP A B Q)
    (g8 : f8=true → (GammaActualG7G8.reflectX (GammaActualG7G8.D (C u)))^2 ∣
      GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP A B Q) :
    actualH u i (if f1 then 1 else 0) (if f3 then 1 else 0) (if f4 then 1 else 0)
      k5 k6 (if f7 then 2 else 0) (if f8 then 2 else 0) k9 ∣
      GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP A B Q := by
  let N := GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP A B Q
  have H1 : (X:L[X])^(3*(if f1 then 1 else 0))∣N := by
    cases f1
    · simp
    · simpa only [if_true,mul_one,N] using GammaFixedActualG2.actual_fixed_G1 A B Q u hu (g1 rfl)
  have H34 : GammaFixedSupportCoprime.midB^(if f3 then 1 else 0)*
      (GammaFixedSupportCoprime.g4 i)^(2*(if f4 then 1 else 0))∣N := by
    cases f4 <;> simpa only [if_false,if_true,Bool.false_eq_true,mul_zero,mul_one] using g34
  have Heq : N = GammaFixedRamifiedActual.cubicNorm (GammaFixedRamifiedActual.integralP : L[X]) A B Q := rfl
  obtain ⟨hP5,hP6,hP9⟩ := GammaFixedRamifiedActual.integralP_ramified (R:=L)
  have H5 : (GammaFixedSupportCoprime.g5:L[X])^k5∣N := by
    rw [Heq]
    exact GammaFixedRamifiedActual.ramified_g5_g6_g9 _ A B Q _ k5 h5 hP5 g5a g5b
  have H6 : (GammaFixedSupportCoprime.g6:L[X])^k6∣N := by
    rw [Heq]
    exact GammaFixedRamifiedActual.ramified_g5_g6_g9 _ A B Q _ k6 h6 hP6 g6a g6b
  have H9 : (GammaFixedSupportCoprime.g9:L[X])^k9∣N := by
    rw [Heq]
    exact GammaFixedRamifiedActual.ramified_g5_g6_g9 _ A B Q _ k9 h9 hP9 g9a g9b
  have H7 : (GammaFixedSupportCoprime.D (C u))^(if f7 then 2 else 0)∣N := by
    cases f7
    · simp
    · exact g7 rfl
  have H8 : (GammaFixedSupportCoprime.Dr (C u))^(if f8 then 2 else 0)∣N := by
    cases f8
    · simp
    · rw [GammaFixedSupportCoprime.Dr_actual]
      exact g8 rfl
  exact GammaFixedSupportCoprime.actual_fixed_H_assembled u i hu hi N _ _ _ _ _ _ _ _ H1 H34 H5 H6 H7 H8 H9

theorem source_trim_map_eq {R : Type*} [CommRing R] (lo : R→+*L) (N : R[X]) (top : ℕ)
    (h : ∀i≥top,(map lo N).coeff i=0) : map lo (GammaFixedActualG2.trim N top)=map lo N := by
  ext i
  rw [coeff_map,GammaFixedActualG2.trim_coeff]
  split
  · simp only [coeff_map]
  · rw [map_zero,h _ (by omega)]

theorem actual_fixed_start_low {R : Type*} [CommRing R]
    (lo : R→+*L) (N H : R[X]) (hm : H.Monic) (A B Q : L[X]) (u : L) (hu : u^3=2)
    (n b1 degH : ℕ) (hn : 6≤n) (hb1 : b1≤1) (hcut : degH+27=3*n-3*b1)
    (ha : A.natDegree≤n) (hb : B.natDegree≤n-2) (hq : Q.natDegree≤n-4)
    (hInf : b1=1 → ∀ i<3, GammaFixedActualG2.oldIntegralRow n i u
      ((A.reflect n).coeff i) ((B.reflect (n-2)).coeff i) ((Q.reflect (n-4)).coeff i)=0)
    (hN : map lo N=GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP A B Q)
    (hH : map lo H ∣ GammaFixedActualG2.sourceNorm GammaFixedActualG2.sourceP A B Q) :
    map lo ((GammaFixedActualG2.trim N (degH+28))%ₘ H)=0 ∧
    map lo (N-GammaFixedActualG2.trim N (degH+28))=0 := by
  have Hcut (j : ℕ) (hj : degH + 28 ≤ j) : (map lo N).coeff j = 0 := by
    rw [hN]
    exact GammaFixedActualG2.actual_fixed_high_cutoff n b1 degH hn hb1 hcut A B Q u hu ha hb hq hInf j hj
  exact ⟨GammaFixedActualG2.actual_low_remainder_pull lo N H (degH+28) hm Hcut (by rwa [hN]),
    by rw [Polynomial.map_sub,source_trim_map_eq lo N _ Hcut,sub_self]⟩

theorem actual_fixed_start_eval {R : Type*} [CommRing R]
    (ev : R→+*L) (q : L) (N H EL EH : R[X]) (top : ℕ)
    (hlef : map ev ((GammaFixedActualG2.trim N top)%ₘ H)=C q*map ev EL)
    (hhig : map ev (N-GammaFixedActualG2.trim N top)=C q*map ev EH) :
    map ev N=map ev H*map ev ((GammaFixedActualG2.trim N top)/ₘ H)+C q*(map ev EL+map ev EH) := by
  have h := congrArg (Polynomial.map ev) (modByMonic_add_div (GammaFixedActualG2.trim N top) H)
  rw [Polynomial.map_add,Polynomial.map_mul,hlef] at h
  rw [Polynomial.map_sub,←h] at hhig
  linear_combination hhig

#print axioms GammaActualFixedStartJoined.actual_local_fixed_H
#print axioms GammaActualFixedStartJoined.actual_fixed_start_low
#print axioms GammaActualFixedStartJoined.actual_fixed_start_eval

def labelD (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) : ℕ :=
    3*b0+3*b1+6*b2+6*b3+b4+2*b5+4*b6+4*b7
def labelh (d : ℕ) : ℕ := (11+d)/3
def labell (d : ℕ) : ℕ := 3*labelh d-9-d
theorem actual_label_cutoff_arithmetic (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) :
    let d := labelD b0 b1 b2 b3 b4 b5 b6 b7
    let n := labelh d+6
    let l := labell d
    let dH := 3*b0+6*b2+6*b3+b4+2*b5+4*b6+4*b7+l
    n≥6 ∧ 0≤l ∧ l≤2 ∧ dH+27=3*n-3*b1 := by
  simp only [labelD,labelh,labell]
  omega
#print axioms GammaActualFixedStartJoined.actual_label_cutoff_arithmetic
end GammaActualFixedStartJoined
