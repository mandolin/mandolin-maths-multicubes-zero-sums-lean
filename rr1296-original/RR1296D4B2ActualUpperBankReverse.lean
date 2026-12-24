import D6Tag1UpperSameBank
import RR1296D4B2ActualNineRootRemainder
set_option maxRecDepth 2048
namespace RR1296D4B2ActualUpperBankReverse
open Polynomial D6Tag1ActualCRT D6FormalActualPorts D6LiteralTapes
noncomputable def patchUpper (raw:Fin 364→ℤ)(g a Tg Ta:ℤ[X])(k:Fin 364):ℤ:=
 if k.val<263 then raw k else if k.val<274 then g.coeff (k.val-263) else if k.val=274 then 1 else if k.val=275 then 0
 else if k.val<285 then Tg.coeff (k.val-276) else if k.val<318 then a.coeff (k.val-285)
 else if k.val<327 then Ta.coeff (k.val-318) else if k.val<360 then if k.val=359 then 1 else 0 else raw k
lemma patchUpper_low (raw:Fin 364→ℤ)(g a Tg Ta:ℤ[X])(k:Fin 364)(hk:k.val<263):patchUpper raw g a Tg Ta k=raw k:=by simp [patchUpper,hk]
lemma patchUpper_274 (raw:Fin 364→ℤ)(g a Tg Ta:ℤ[X]):patchUpper raw g a Tg Ta 274=1:=by simp [patchUpper]
lemma patchUpper_275 (raw:Fin 364→ℤ)(g a Tg Ta:ℤ[X]):patchUpper raw g a Tg Ta 275=0:=by simp [patchUpper]
lemma patchUpper_g (raw:Fin 364→ℤ)(g a Tg Ta:ℤ[X])(k:Fin 11):patchUpper raw g a Tg Ta ⟨263+k.val,by omega⟩=g.coeff k.val:=by
 unfold patchUpper;simp only [Fin.val_mk,dif_neg,if_neg (by omega:¬263+k.val<263),if_pos (by omega:263+k.val<274)];simp
lemma patchUpper_gt (raw:Fin 364→ℤ)(g a Tg Ta:ℤ[X])(k:Fin 9):patchUpper raw g a Tg Ta ⟨276+k.val,by omega⟩=Tg.coeff k.val:=by
 unfold patchUpper;simp only [Fin.val_mk,if_neg (by omega:¬276+k.val<263),if_neg (by omega:¬276+k.val<274),if_neg (by omega:276+k.val≠274),if_neg (by omega:276+k.val≠275),if_pos (by omega:276+k.val<285)];simp
lemma patchUpper_a (raw:Fin 364→ℤ)(g a Tg Ta:ℤ[X])(k:Fin 33):patchUpper raw g a Tg Ta ⟨285+k.val,by omega⟩=a.coeff k.val:=by
 unfold patchUpper;simp only [Fin.val_mk,if_neg (by omega:¬285+k.val<263),if_neg (by omega:¬285+k.val<274),if_neg (by omega:285+k.val≠274),if_neg (by omega:285+k.val≠275),if_neg (by omega:¬285+k.val<285),if_pos (by omega:285+k.val<318)];simp
lemma patchUpper_at (raw:Fin 364→ℤ)(g a Tg Ta:ℤ[X])(k:Fin 9):patchUpper raw g a Tg Ta ⟨318+k.val,by omega⟩=Ta.coeff k.val:=by
 unfold patchUpper;simp only [Fin.val_mk,if_neg (by omega:¬318+k.val<263),if_neg (by omega:¬318+k.val<274),if_neg (by omega:318+k.val≠274),if_neg (by omega:318+k.val≠275),if_neg (by omega:¬318+k.val<285),if_neg (by omega:¬318+k.val<318),if_pos (by omega:318+k.val<327)];simp
lemma patchUpper_phi (raw:Fin 364→ℤ)(g a Tg Ta:ℤ[X])(k:Fin 33):patchUpper raw g a Tg Ta ⟨327+k.val,by omega⟩=if k.val=32 then 1 else 0:=by
 unfold patchUpper;simp only [Fin.val_mk,if_neg (by omega:¬327+k.val<263),if_neg (by omega:¬327+k.val<274),if_neg (by omega:327+k.val≠274),if_neg (by omega:327+k.val≠275),if_neg (by omega:¬327+k.val<285),if_neg (by omega:¬327+k.val<318),if_neg (by omega:¬327+k.val<327),if_pos (by omega:327+k.val<360)];split_ifs <;> omega
#print axioms patchUpper_phi
end RR1296D4B2ActualUpperBankReverse

