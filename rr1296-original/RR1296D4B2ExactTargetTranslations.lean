import RR1296D4B2ActualTopRowExact
namespace RR1296D4B2ExactTargetTranslations
open Polynomial RR1296D4B2ActualTopRowExact RR1296D4B2ActualIntegerTopUnit RR1296D4B2ActualIdealIndex
theorem exact_integer_HSZ_translations (n : ℕ) (hn : 0<n) (H S Z H0 S0 Z0 t y : ℤ)
    (hcop : IsCoprime (n:ℤ) H0)
    (hS : (S:ZMod n)=(H:ZMod n)*(1+18*(t:ZMod n)))
    (hZ : (Z:ZMod n)=3*(H:ZMod n)^2*(y:ZMod n))
    (hS0 : (S0:ZMod n)=(H0:ZMod n)*(1+18*(t:ZMod n)))
    (hZ0 : (Z0:ZMod n)=3*(H0:ZMod n)^2*(y:ZMod n)) :
    ∃ a jh js jz : ℤ, H=a*H0+(n:ℤ)*jh ∧ S=a*S0+(n:ℤ)*js ∧ Z=a^2*Z0+(n:ℤ)*jz := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hU : IsUnit (H0:ZMod n) := (ZMod.coe_int_isUnit_iff_isCoprime H0 n).mpr hcop
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hU
  let aZ : ZMod n := (H:ZMod n)*b
  let a : ℤ := (aZ.val:ℤ)
  have ha : (a:ZMod n)=aZ := by simp [a]
  have haH : (a:ZMod n)*(H0:ZMod n)=(H:ZMod n) := by rw [ha]; unfold aZ; rw [mul_assoc,mul_comm b _,hb,mul_one]
  have hS1 : (a:ZMod n)*(S0:ZMod n)=(S:ZMod n) := by rw [hS0,←mul_assoc,haH,←hS]
  have hZ1 : (a:ZMod n)^2*(Z0:ZMod n)=(Z:ZMod n) := by
    rw [hZ0,hZ,←haH]; ring
  have hH0 : (n:ℤ)∣H-a*H0 := by
    apply (CharP.intCast_eq_zero_iff (ZMod n) n _).mp
    push_cast
    rw [haH,sub_self]
  have hS00 : (n:ℤ)∣S-a*S0 := by
    apply (CharP.intCast_eq_zero_iff (ZMod n) n _).mp
    push_cast
    rw [hS1,sub_self]
  have hZ00 : (n:ℤ)∣Z-a^2*Z0 := by
    apply (CharP.intCast_eq_zero_iff (ZMod n) n _).mp
    push_cast
    rw [hZ1,sub_self]
  obtain ⟨jh,eh⟩ := hH0
  obtain ⟨js,es⟩ := hS00
  obtain ⟨jz,ez⟩ := hZ00
  exact ⟨a,jh,js,jz,by linear_combination eh,by linear_combination es,by linear_combination ez⟩
theorem actual_top_row_original_exact (f : ℤ[X]) (hf : f.Monic) (hd : f.natDegree=33) (alpha : AdjoinRoot f)
    (n : ℕ) (hn : 0<n) (t y H S Z : ℤ) (hroot : (n:ℤ)∣f.eval t) (g : ℤ[X]) (hg : ((g.eval t:ℤ):ZMod n)=(y:ZMod n))
    (hnorm : (n:ℤ)∣Algebra.norm ℤ alpha)
    (hsum : Ideal.span ({alpha}:Set (AdjoinRoot f))⊔Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))=sourceIdeal f n t)
    (hS : (S:ZMod n)=(H:ZMod n)*(1+18*(t:ZMod n))) (hZ : (Z:ZMod n)=3*(H:ZMod n)^2*(y:ZMod n)) :
    let H0 := actualTopH f hf hd alpha
    let S0 := actualThetaInt f hf hd alpha (1+18*AdjoinRoot.root f)
    let Z0 := 3*H0*actualThetaInt f hf hd alpha (AdjoinRoot.mk f g)
    ∃ a jh js jz : ℤ, H=a*H0+(n:ℤ)*jh ∧ S=a*S0+(n:ℤ)*js ∧ Z=a^2*Z0+(n:ℤ)*jz := by
  obtain ⟨hc,hS0,hZ0⟩ := actual_top_row_original_HSZ_modn f hf hd alpha n hn t y hroot g hg hnorm hsum
  exact exact_integer_HSZ_translations n hn H S Z _ _ _ t y hc hS hZ hS0 hZ0
#print axioms actual_top_row_original_exact
end RR1296D4B2ExactTargetTranslations
