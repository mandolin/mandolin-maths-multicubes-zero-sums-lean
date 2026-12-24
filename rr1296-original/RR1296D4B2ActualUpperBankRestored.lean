import RR1296D4B2ActualSourceObsMap
namespace RR1296D4B2ActualUpperBankRestored
open Polynomial D6Tag1ActualCRT D6FormalActualPorts RR1296D4B2ActualUpperBankReverse RR1296D4B2ActualUpperBankPolynomial RR1296D4B2ActualSourceObsMap GammaActualUpperCRT
variable {K:Type*}[Field K]
lemma exact_upper_bank_restore (φ:ℤ→+*K)(raw d:Fin 364→ℤ)(q:ℤ)(D Y g a Tg Ta:ℤ[X])
 (hD:D.Monic)(hD9:D.natDegree=9)(hg:g.Monic)(hg11:g.natDegree=11)(ha:a.natDegree<33)(hTg:Tg.natDegree<9)(hTa:Ta.natDegree<9)(hd:d 274=1)
 (hgR:g+(Y-g)%ₘ D+C q*Tg=g)(haR:a-a%ₘ D+C q*Ta=a):
 let w:=patchUpper raw g a Tg Ta
 upperG φ w d q (D.map φ) (Y.map φ)=g.map φ ∧
 upperCorr φ w d (D.map φ) (Y.map φ)=Tg.map φ ∧
 bankPoly φ d (alphaBank w)-(bankPoly φ d (alphaBank w))%ₘ(D.map φ)+C (φ q)*bankPoly φ d (alphaTailBank w)=a.map φ ∧
 (bankPoly φ d (alphaTailBank w))%ₘ(D.map φ)=Ta.map φ :=by
 dsimp only
 have Hg:=patch_bank_g φ raw d g a Tg Ta hg hg11
 have Hgt:=patch_bank_gt φ raw d g a Tg Ta hTg
 have Ha:=patch_bank_a φ raw d g a Tg Ta ha
 have Hat:=patch_bank_at φ raw d g a Tg Ta hTa
 have Hr:=patch_bank_rho φ raw d g a Tg Ta hd
 have He:value φ d (etaBank (patchUpper raw g a Tg Ta))=0:=by rw [eta_274_value,patchUpper_275,map_zero,neg_zero,zero_div]
 have Hgm:=congrArg (Polynomial.map φ) hgR
 simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_modByMonic φ hD,Polynomial.map_sub] at Hgm
 have Ham:=congrArg (Polynomial.map φ) haR
 simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,map_modByMonic φ hD,Polynomial.map_sub] at Ham
 refine ⟨?_,?_,?_,?_⟩
 · unfold upperG;rw [Hg,Hgt,Hr];simpa [add_assoc] using Hgm
 · unfold upperCorr;rw [Hg,Hgt,He,C_0,zero_mul,zero_add]
 · rw [Ha,Hat];exact Ham
 · rw [Hat,←map_modByMonic φ hD]
   congr 1
   apply (modByMonic_eq_self_iff hD).mpr
   have H:Ta.natDegree<D.natDegree:=by omega
   rw [degree_eq_natDegree hD.ne_zero]; exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr H)
#print axioms exact_upper_bank_restore
end RR1296D4B2ActualUpperBankRestored


