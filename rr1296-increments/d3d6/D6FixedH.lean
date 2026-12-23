import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Lemmas

namespace GammaFixedSupportCoprime
open Polynomial
variable {K : Type*} [CommRing K]
noncomputable def D (u : K[X]) : K[X] := (((8*u^2))*X^0) + (((4*u^2)+(8*u^1)+(8*u^0))*X^1) + (((2*u^2)+(4*u^1)+(8*u^0))*X^2) + (((2*u^2)+(2*u^1))*X^3) + (((1*u^0))*X^4)
noncomputable def reflectX : K[X]→+*K[X] := compRingHom (-X)
@[simp] theorem refC (u : K) : reflectX (C u)=C u := C_comp
@[simp] theorem refX : reflectX (X:K[X])=-X := X_comp
noncomputable def Dr (u : K[X]) : K[X] :=
(1*u^0*X^4) + (-2*u^2*X^3) + (-2*u^1*X^3) + (2*u^2*X^2) + (4*u^1*X^2) + (8*u^0*X^2) + (-4*u^2*X^1) + (-8*u^1*X^1) + (-8*u^0*X^1) + (8*u^2*X^0)
noncomputable def G : K[X] := X*(X^12-4096)
theorem Dr_actual (u : K) : Dr (C u) = reflectX (D (C u)) := by
  unfold D Dr
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,map_neg,refC,refX]
  ring
theorem refG : reflectX (G:K[X])= -G := by
  unfold G
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_neg,refX]
  ring
noncomputable def pairV (u : K[X]) : K[X] := (-87*u^2*X^3) + (104*u^1*X^3) + (-78*u^0*X^3) + (-52*u^2*X^2) + (504*u^1*X^2) + (-68*u^0*X^2) + (-492*u^2*X^1) + (524*u^1*X^1) + (-1168*u^0*X^1) + (1240*u^1*X^0)
noncomputable def pairH (u : K[X]) : K[X] := (87*u^2*X^3) + (-104*u^1*X^3) + (78*u^0*X^3) + (-52*u^2*X^2) + (504*u^1*X^2) + (-68*u^0*X^2) + (492*u^2*X^1) + (-524*u^1*X^1) + (1168*u^0*X^1) + (1240*u^1*X^0)
set_option maxHeartbeats 1000000 in
theorem pairCertificate (u : K[X]) (hu : u^3=2) :
    pairV u*D u+pairH u*Dr u=39680 := by
  unfold pairV pairH D Dr
  linear_combination ((-348*u^1*X^6) + (68*u^0*X^6) + (-2872*u^1*X^4) + (1168*u^0*X^4) + (-4768*u^1*X^2) + (9344*u^0*X^2) + (19840*u^0*X^0))*hu
noncomputable def otherV (u : K[X]) : K[X] := (-4691*u^2*X^12) + (-8713*u^1*X^12) + (-5464*u^0*X^12) + (4204*u^2*X^11) + (8192*u^1*X^11) + (11156*u^0*X^11) + (-11380*u^2*X^10) + (-11620*u^1*X^10) + (-4520*u^0*X^10) + (4536*u^2*X^9) + (18728*u^1*X^9) + (28224*u^0*X^9) + (-47424*u^2*X^8) + (-31392*u^1*X^8) + (-2016*u^0*X^8) + (12000*u^2*X^7) + (65760*u^1*X^7) + (158400*u^0*X^7) + (-202176*u^2*X^6) + (-145728*u^1*X^6) + (-52224*u^0*X^6) + (132864*u^2*X^5) + (279552*u^1*X^5) + (491776*u^0*X^5) + (-477440*u^2*X^4) + (-462080*u^1*X^4) + (-514560*u^0*X^4) + (513536*u^2*X^3) + (1212928*u^1*X^3) + (1409024*u^0*X^3) + (-3395584*u^2*X^2) + (-1206272*u^1*X^2) + (-3086336*u^0*X^2) + (2447360*u^2*X^1) + (11868160*u^1*X^1) + (9154560*u^0*X^1) + (25722880*u^1*X^0)
noncomputable def otherH (u : K[X]) : K[X] := (4691*u^2*X^3) + (8713*u^1*X^3) + (5464*u^0*X^3) + (24150*u^2*X^2) + (21500*u^1*X^2) + (42460*u^0*X^2) + (55992*u^2*X^1) + (82816*u^1*X^1) + (71028*u^0*X^1) + (68120*u^2*X^0) + (59800*u^1*X^0) + (96600*u^0*X^0)
set_option maxHeartbeats 1000000 in
theorem otherCertificate (u : K[X]) (hu : u^3=2) :
    otherV u*D u+otherH u*G=411566080 := by
  unfold otherV otherH D G
  linear_combination ((-9382*u^1*X^15) + (-26808*u^0*X^15) + (-974*u^1*X^14) + (-11398*u^0*X^14) + (-33116*u^1*X^13) + (-85180*u^0*X^13) + (-34400*u^1*X^12) + (-25536*u^0*X^12) + (-97664*u^1*X^11) + (-174016*u^0*X^11) + (-143744*u^1*X^10) + (-78720*u^0*X^10) + (-533760*u^1*X^9) + (-871424*u^0*X^9) + (-470016*u^1*X^8) + (-167424*u^0*X^8) + (-1401856*u^1*X^7) + (-2462720*u^0*X^7) + (-1013760*u^1*X^6) + (1634304*u^0*X^6) + (-6610944*u^1*X^5) + (-8155136*u^0*X^5) + (-3661824*u^1*X^4) + (17899520*u^0*X^4) + (-4579328*u^1*X^3) + (62685184*u^0*X^3) + (-17375232*u^1*X^2) + (108847104*u^0*X^2) + (19578880*u^1*X^1) + (197836800*u^0*X^1) + (205783040*u^0*X^0))*hu
variable {L : Type*} [Field L] [CharZero L]
theorem coprime_of_num (D E V J : L[X]) (a : L) (ha : a≠0)
    (h : V*D+J*E=C a) : IsCoprime D E := by
  refine ⟨C a⁻¹*V,C a⁻¹*J,?_⟩
  have hc : C a⁻¹ * C a = (1:L[X]) := by rw [←map_mul,inv_mul_cancel₀ ha,map_one]
  linear_combination C a⁻¹*h + hc

theorem actual_pair_coprime (u : L) (hu : u^3=2) :
    IsCoprime (D (C u)) (Dr (C u)) := by
  have hh : (C u)^3=2 := by simpa only [map_pow,map_ofNat] using congrArg (C:L→+*L[X]) hu
  exact coprime_of_num _ _ _ _ 39680 (by norm_num) (by simpa only [map_ofNat] using pairCertificate (C u) hh)

theorem actual_other_coprime (u : L) (hu : u^3=2) :
    IsCoprime (D (C u)) G := by
  have hh : (C u)^3=2 := by simpa only [map_pow,map_ofNat] using congrArg (C:L→+*L[X]) hu
  exact coprime_of_num _ _ _ _ 411566080 (by norm_num)
    (by simpa only [map_ofNat] using otherCertificate (C u) hh)

theorem actual_reflected_other_coprime (u : L) (hu : u^3=2) :
    IsCoprime (Dr (C u)) G := by
  obtain ⟨a,b,h⟩ := (actual_other_coprime u hu).map (reflectX:L[X]→+*L[X])
  rw [←Dr_actual,refG] at h
  exact ⟨a,-b,by linear_combination h⟩

#print axioms GammaFixedSupportCoprime.actual_pair_coprime
#print axioms GammaFixedSupportCoprime.actual_other_coprime
#print axioms GammaFixedSupportCoprime.actual_reflected_other_coprime

noncomputable def midB : L[X] := X^6+64
noncomputable def midC : L[X] := X^6-64
theorem G_factored : (G : L[X])=X*(midB*midC) := by unfold G midB midC;ring
theorem X_midB_coprime : IsCoprime (X:L[X]) midB := by
  have hc : C ((64:L)⁻¹)*(64:L[X])=1 := by
    rw [←map_ofNat (C:L→+* L[X]) 64,←map_mul,inv_mul_cancel₀ (by norm_num : (64:L)≠0),map_one]
  refine ⟨-C ((64:L)⁻¹)*X^5,C ((64:L)⁻¹),?_⟩
  unfold midB
  linear_combination hc

theorem X_midC_coprime : IsCoprime (X:L[X]) midC := by
  have hc : C ((64:L)⁻¹)*(64:L[X])=1 := by
    rw [←map_ofNat (C:L→+* L[X]) 64,←map_mul,inv_mul_cancel₀ (by norm_num : (64:L)≠0),map_one]
  refine ⟨C ((64:L)⁻¹)*X^5,-C ((64:L)⁻¹),?_⟩
  unfold midC
  linear_combination hc

theorem mids_coprime : IsCoprime (midB:L[X]) midC := by
  have hc : C ((128:L)⁻¹)*(128:L[X])=1 := by
    rw [←map_ofNat (C:L→+* L[X]) 128,←map_mul,inv_mul_cancel₀ (by norm_num : (128:L)≠0),map_one]
  refine ⟨C ((128:L)⁻¹),-C ((128:L)⁻¹),?_⟩
  unfold midB midC
  linear_combination hc

theorem coprime_left_dvd {a b c : L[X]} (h : IsCoprime a b) (hc : c∣a) : IsCoprime c b := by
  obtain ⟨d,rfl⟩ := hc
  exact h.of_mul_left_left
theorem coprime_right_dvd {a b c : L[X]} (h : IsCoprime a b) (hc : c∣b) : IsCoprime a c :=
  (coprime_left_dvd h.symm hc).symm

theorem actual_fixed_H_grouped (u : L) (hu : u^3=2) (N B Cc : L[X])
    (k kB kC k7 k8 : ℕ)
    (hB : B ∣ (midB:L[X])^kB)
    (hC : Cc ∣ (midC:L[X])^kC)
    (h1N : (X:L[X])^k ∣ N) (hBN : B∣N) (hCN : Cc∣N)
    (h7N : (D (C u))^k7∣N) (h8N : (Dr (C u))^k8∣N) :
    ((X:L[X])^k*(B*Cc))*((D (C u))^k7*(Dr (C u))^k8)∣N := by
  let d := D (C u)
  let e := Dr (C u)
  have hBC : IsCoprime B Cc :=
    coprime_right_dvd (coprime_left_dvd ((mids_coprime.pow_left (m:=kB)).pow_right (n:=kC)) hB) hC
  have h1BC : IsCoprime ((X:L[X])^k) (B*Cc) :=
    (coprime_right_dvd ((X_midB_coprime.pow_left (m:=k)).pow_right (n:=kB)) hB).mul_right
    (coprime_right_dvd ((X_midC_coprime.pow_left (m:=k)).pow_right (n:=kC)) hC)
  have hde : IsCoprime d e := actual_pair_coprime u hu
  have hd : IsCoprime d ((X:L[X])*(midB*midC)) := by rw [←G_factored]; exact actual_other_coprime u hu
  have he : IsCoprime e ((X:L[X])*(midB*midC)) := by rw [←G_factored]; exact actual_reflected_other_coprime u hu
  have hpow {z : L[X]} (h : IsCoprime z ((X:L[X])*(midB*midC))) (r : ℕ) :
    IsCoprime (z^r) ((X:L[X])^k*(B*Cc)) :=
      ((h.of_mul_right_left.pow_left (m:=r)).pow_right (n:=k)).mul_right
       ((coprime_right_dvd ((h.of_mul_right_right.of_mul_right_left.pow_left (m:=r)).pow_right (n:=kB)) hB).mul_right
        (coprime_right_dvd ((h.of_mul_right_right.of_mul_right_right.pow_left (m:=r)).pow_right (n:=kC)) hC))
  exact (((hpow hd k7).mul_left (hpow he k8)).symm).mul_dvd
    (h1BC.mul_dvd h1N (hBC.mul_dvd hBN hCN))
    (((hde.pow_left (m:=k7)).pow_right (n:=k8)).mul_dvd h7N h8N)

#print axioms GammaFixedSupportCoprime.actual_fixed_H_grouped

noncomputable def g5 : L[X] := X+2
noncomputable def g6 : L[X] := X^2+2*X+4
noncomputable def g9 : L[X] := X-2
noncomputable def g4 (i : L) : L[X] := X^3+C (8*i)
theorem actual_g4_dvd_midB (i : L) (hi : i^2= -1) : g4 i ∣ midB := by
  refine ⟨g4 (-i),?_⟩
  have h := congrArg (C:L→+*L[X]) hi
  simp only [map_pow,map_neg,map_one] at h
  unfold g4 midB
  simp only [map_mul,map_neg,map_ofNat]
  linear_combination 64*h

theorem actual_groupB_dvd_power (i : L) (hi : i^2= -1) (k3 k4 : ℕ) :
    midB^k3*(g4 i)^k4 ∣ midB^(k3+k4) := by
  rw [pow_add]
  exact mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd (actual_g4_dvd_midB i hi) _)

theorem actual_g56_coprime : IsCoprime (g5:L[X]) g6 := by
  refine ⟨-C ((4:L)⁻¹)*X, C ((4:L)⁻¹),?_⟩
  have h : C ((4:L)⁻¹)*(4:L[X])=1 := by
    rw [←map_ofNat (C:L→+* L[X]) 4,←map_mul,inv_mul_cancel₀ (by norm_num : (4:L)≠0),map_one]
  unfold g5 g6
  linear_combination h

theorem actual_g56_g9_coprime : IsCoprime ((g5:L[X])*g6) g9 := by
  refine ⟨C ((48:L)⁻¹),-C ((48:L)⁻¹)*(X^2+6*X+20),?_⟩
  have h : C ((48:L)⁻¹)*(48:L[X])=1 := by
    rw [←map_ofNat (C:L→+* L[X]) 48,←map_mul,inv_mul_cancel₀ (by norm_num : (48:L)≠0),map_one]
  unfold g5 g6 g9
  linear_combination h

theorem actual_g569_support : (g5:L[X])*g6*g9 ∣ midC := by
  refine ⟨X^2-2*X+4,?_⟩
  unfold g5 g6 g9 midC
  ring

theorem actual_groupC_dvd_power (k5 k6 k9 r : ℕ)
    (h5 : k5≤r) (h6 : k6≤r) (h9 : k9≤r) :
    (g5:L[X])^k5*g6^k6*g9^k9 ∣ midC^r := by
  refine dvd_trans (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ h5) (pow_dvd_pow _ h6)) (pow_dvd_pow _ h9)) ?_
  simp only [←mul_pow]
  exact pow_dvd_pow_of_dvd actual_g569_support _

theorem actual_ramified_group (N : L[X]) (k5 k6 k9 : ℕ)
    (h5 : (g5:L[X])^k5∣N) (h6 : (g6:L[X])^k6∣N) (h9 : (g9:L[X])^k9∣N) :
    (g5:L[X])^k5*g6^k6*g9^k9∣N := by
  have h56 := ((actual_g56_coprime (L:=L)).pow_left (m:=k5)).pow_right (n:=k6)
  have h59 := ((actual_g56_g9_coprime (L:=L)).of_mul_left_left.pow_left (m:=k5)).pow_right (n:=k9)
  have h69 := ((actual_g56_g9_coprime (L:=L)).of_mul_left_right.pow_left (m:=k6)).pow_right (n:=k9)
  exact (h59.mul_left h69).mul_dvd (h56.mul_dvd h5 h6) h9

theorem actual_fixed_H_assembled (u i : L) (hu : u^3=2) (hi : i^2= -1)
    (N : L[X]) (k1 k3 k4 k5 k6 k7 k8 k9 : ℕ)
    (h1 : (X:L[X])^(3*k1)∣N)
    (h34 : midB^k3*(g4 i)^(2*k4)∣N)
    (h5 : (g5:L[X])^k5∣N) (h6 : (g6:L[X])^k6∣N)
    (h7 : (D (C u))^k7∣N) (h8 : (Dr (C u))^k8∣N)
    (h9 : (g9:L[X])^k9∣N) :
    (X:L[X])^(3*k1)*midB^k3*(g4 i)^(2*k4)*g5^k5*g6^k6*(D (C u))^k7*(Dr (C u))^k8*g9^k9∣N := by
  have hr5 : k5 ≤ k5+k6+k9 := by omega
  have hr6 : k6 ≤ k5+k6+k9 := by omega
  have hr9 : k9 ≤ k5+k6+k9 := by omega
  have h := actual_fixed_H_grouped u hu N _ _ (3*k1) (k3+2*k4) (k5+k6+k9) k7 k8
    (actual_groupB_dvd_power i hi k3 (2*k4))
    (actual_groupC_dvd_power k5 k6 k9 _ hr5 hr6 hr9)
    h1 h34 (actual_ramified_group N k5 k6 k9 h5 h6 h9) h7 h8
  convert h using 1
  ac_rfl

#print axioms GammaFixedSupportCoprime.actual_fixed_H_assembled
end GammaFixedSupportCoprime
