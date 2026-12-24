import RR1296D4B2ActualPiPrincipalRow
import RR1296D4B2ActualRawWitnessCompleteStart
namespace RR1296D4B2ActualRawPrincipalStartup
open AtlasEmbed AtlasIntegralBasis RR1296D4B2ActualPiOrderBasis RR1296D4B2ActualPiOrderMul RR1296D4B2ActualPiPrincipalRow RR1296D4B2ActualScalarEll RR1296D4B2ActualRawWitnessCompleteStart RR1296D4B2ActualRaw137FourBlocks Module Matrix
variable {O:Type*}[CommRing O]
lemma actual_raw_start_lower_eval (v:Fin 137→ℤ)(r:ℕ)[NeZero r](B:Basis (Fin 6) ℤ O)(p:O)(hB:∀i,B i=p^i.val)(hp:p^6+2*p^3+2=0)
 (hr:rInt v=(r:ℤ))(hg:gammaInt v=1)(ev:O→+*ZMod r)
 (hker:∀z,ev z=0→∃y,z=piEval p (newX v)*y)(hZ:ev (piEval p (zInt v))=0):∃l:ℤ,rhoInt v=(r:ℤ)*l := by
 have H:piEval p (barInt v)*piEval p (newX v)=(r:O) := by
  rw [mul_comm];change piEval p (newX v)*piEval p ((newMat (newX v)).adjugate *ᵥ AtlasSix.one6)=_
  rw [actual_pi_bar_product p hp];change ((rInt v:ℤ):O)=_;rw [hr,Int.cast_natCast]
 have h1:rho (piEval p (barInt v)) (integerPhi B (newPhi v)) 1=1 := by
  change integerPhi B (newPhi v) (piEval p (barInt v)*1)=1
  rw [mul_one,actual_pi_phi_row B p hB];exact hg
 have h:=actual_rho_kernel_factor r (piEval p (newX v)) (piEval p (barInt v)) (integerPhi B (newPhi v)) H ev hker h1 (piEval p (zInt v))
 have hread:=source_rho_read B p hB hp (newPhi v) (newX v) (zInt v)
 change rho (piEval p (barInt v)) (integerPhi B (newPhi v)) (piEval p (zInt v))=rhoInt v at hread
 rw [hread,hZ,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
 exact h
#print axioms actual_raw_start_lower_eval
end RR1296D4B2ActualRawPrincipalStartup

