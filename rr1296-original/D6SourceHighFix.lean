import D6SourceExactAudit
set_option linter.all false
namespace AtlasD6SourceExactAudit
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port (Fin 364) A
def sourceG12 (d raw:Fin 364→A)(q:A)(D:Fin 10→PA)(Y:Fin 9→PA)(k:Fin 12):PA:=
 if k.val<9 then tag1GTape d raw q D Y k.val else g0Bank raw k
def sourceV33 (d raw:Fin 364→A)(q:A)(D:Fin 10→PA)(k:Fin 33):PA:=
 if k.val<9 then tag1VTape d raw q D k.val else alphaBank raw k
lemma sourceG12_top (d raw:Fin 364→A)(q:A)(D:Fin 10→PA)(Y:Fin 9→PA)(k:Fin 12)(hk:9≤k.val):
 sourceG12 d raw q D Y k=g0Bank raw k:=by simp [sourceG12,Nat.not_lt.mpr hk]
lemma sourceV33_top (d raw:Fin 364→A)(q:A)(D:Fin 10→PA)(k:Fin 33)(hk:9≤k.val):
 sourceV33 d raw q D k=alphaBank raw k:=by simp [sourceV33,Nat.not_lt.mpr hk]
theorem sourceG12_value (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(D:Fin 10→PA)(Y:Fin 9→PA)
 (hD:(bankPoly φ d D).Monic)(hD9:(bankPoly φ d D).natDegree=9)(k:Fin 12):
 value φ d (sourceG12 d raw q D Y k)=
 (upperG φ raw d q (bankPoly φ d D) (bankPoly φ d Y)).coeff k.val:=by
 by_cases hk:k.val<9
 · simp only [sourceG12,hk,if_true]
   exact (actual_g_W_tapes φ d raw hd q D Y hD hD9 k.val).1
 · rw [sourceG12_top _ _ _ _ _ _ (Nat.not_lt.mp hk)]
   have hr:(((bankPoly φ d Y)-(bankPoly φ d (g0Bank raw)))%ₘ(bankPoly φ d D)).coeff k.val=0:=by
     apply coeff_eq_zero_of_degree_lt
     exact (degree_modByMonic_lt _ hD).trans_le (by rw [degree_eq_natDegree hD.ne_zero,hD9];exact_mod_cast Nat.not_lt.mp hk)
   have ht:(bankPoly φ d (gTailBank raw)).coeff k.val=0:=by
     apply coeff_eq_zero_of_natDegree_lt
     exact (bank_poly_deg φ d (gTailBank raw)).trans_lt (by omega)
   unfold upperG
   simp only [coeff_add,coeff_C_mul,hr,ht,mul_zero,add_zero]
   simpa only [bankTape,dif_pos k.isLt] using bankTape_coeff φ d (g0Bank raw) k.val
theorem sourceV33_value (φ:A→+*K)(d raw:Fin 364→A)(hd:∀i,φ (d i)≠0)(q:A)(D:Fin 10→PA)
 (hD:(bankPoly φ d D).Monic)(hD9:(bankPoly φ d D).natDegree=9)(k:Fin 33):
 value φ d (sourceV33 d raw q D k)=
 (bankPoly φ d (alphaBank raw)-(bankPoly φ d (alphaBank raw))%ₘ(bankPoly φ d D)+C (φ q)*bankPoly φ d (alphaTailBank raw)).coeff k.val:=by
 by_cases hk:k.val<9
 · simp only [sourceV33,hk,if_true]
   have h:=bankTape_coeff φ d (physicalV33 d raw q D) k.val
   rw [realV33_poly φ d raw hd q D hD hD9] at h
   simpa only [bankTape,dif_pos k.isLt,physicalV33] using h
 · rw [sourceV33_top _ _ _ _ _ (Nat.not_lt.mp hk)]
   have hr:((bankPoly φ d (alphaBank raw))%ₘ(bankPoly φ d D)).coeff k.val=0:=by
     apply coeff_eq_zero_of_degree_lt
     exact (degree_modByMonic_lt _ hD).trans_le (by rw [degree_eq_natDegree hD.ne_zero,hD9];exact_mod_cast Nat.not_lt.mp hk)
   have ht:(bankPoly φ d (alphaTailBank raw)).coeff k.val=0:=by
     apply coeff_eq_zero_of_natDegree_lt
     exact (bank_poly_deg φ d (alphaTailBank raw)).trans_lt (by omega)
   simp only [coeff_add,coeff_sub,coeff_C_mul,hr,ht,mul_zero,add_zero,sub_zero]
   simpa only [bankTape,dif_pos k.isLt] using bankTape_coeff φ d (alphaBank raw) k.val
#print axioms sourceG12_value
#print axioms sourceV33_value
end AtlasD6SourceExactAudit