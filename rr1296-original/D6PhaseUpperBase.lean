import D6GenericLabelYE
import D6Tag1PhysicalChartUpperClear
set_option linter.all false
namespace AtlasD6PhaseUpper
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore D6PhysicalActualELiteral D6LiteralTapes
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port (Fin 364) A
def phaseXBank (negate:Bool):Fin 2→PT:=![phasePort negate,pConst 18]
theorem phaseXPoly (φ:A→+*K)(d:Fin 364→A)(negate:Bool):
 bankPoly φ d (phaseXBank negate)=C (intPhase negate:K)+C 18*X:=by
  simp [bankPoly,polyOf,phaseXBank,Fin.sum_univ_succ,value_const,phasePort,map_ofNat] <;> ring
def phaseFbank (d:Fin 364→A)(negate:Bool)(a:Fin 12→PT)(k:Fin 34):PT:=
 pAdd d (cbBank d a k) (pNeg (bankTape (peTape negate) k.val))
set_option maxHeartbeats 500000 in
theorem phaseF_value (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(negate:Bool)(a:Fin 12→PT)(k:Fin 34):
 value φ d (phaseFbank d negate a k)=((bankPoly φ d a)^3-GammaActualUpperPE.Pe (intPhase negate:K)).coeff k.val:=by
 unfold phaseFbank cbBank
 rw [value_add φ d _ _ hd,value_neg,bankTape_coeff φ d,mulTape_coeff φ d hd]
 have hp:bankPoly φ d (peTape negate)=GammaActualUpperPE.Pe (intPhase negate:K):=by
   change pol φ d (peTape negate)=_
   rw [peTape_value φ d negate]
   simp [GammaActualUpperPE.Pe,GammaActualLowerTerminal.Pe,map_pow,map_mul,C_ofNat]
 rw [hp]
 change (bankPoly φ d a*bankPoly φ d (sqBank d a)).coeff k.val+ - (GammaActualUpperPE.Pe (intPhase negate:K)).coeff k.val=_
 rw [sqBank_eval_poly φ d hd,←pow_succ',coeff_sub,sub_eq_add_neg]
theorem phaseF_poly (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(negate:Bool)(g:Fin 12→PT):
 bankPoly φ d (phaseFbank d negate g)=(bankPoly φ d g)^3-GammaActualUpperPE.Pe (intPhase negate:K):=by
 have hc : ((bankPoly φ d g)^3).natDegree≤33 :=
   natDegree_pow_le.trans (Nat.mul_le_mul_left 3 (bank_poly_deg φ d g))
 have hf := natDegree_sub_le_of_le hc ((Pe_deg_cap (intPhase negate:K)).trans (by decide : 6≤33))
 exact bankPoly_eq_of_coeffs _ _ _ _ (hf.trans_lt (by decide)) (phaseF_value φ d hd negate g)
theorem phaseF_monic (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(negate:Bool)(D:Fin 10→PT)(Y:Fin 9→PT)
 (hD:(bankPoly φ d D).Monic)(hD9:(bankPoly φ d D).natDegree=9):
 IsMonicOfDegree (bankPoly φ d (phaseFbank d negate (physicalG12 d raw q D Y))) 33:=by
 rw [phaseF_poly φ d hd,realG12_poly φ d raw hd q D Y hD hD9]
 exact actual_f_monic_bank _ (actual_g_monic_bank φ raw d q _ _ hD hD9) _
#print axioms phaseXPoly
#print axioms phaseF_monic
end AtlasD6PhaseUpper