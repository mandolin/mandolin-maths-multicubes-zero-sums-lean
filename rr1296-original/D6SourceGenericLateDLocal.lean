import D6SourceTapeLocal
import D6SourceGeneralLateScaled
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6PrimitiveLocality AtlasD6FoldHLocality D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6PhysicalComp36 D6PhysicalProjectionCenters
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
lemma leadTape_local {S:Fin 364→Prop}{G:(Fin 364→A)→Fin 10→PT}(hG:TapeLocal S G):Local S (fun d=>lead215 (G d)):=mul_local (const_local S 6) (hG 9)
lemma lowerLead_local {S:Fin 364→Prop}(raw:Fin 364→A)(h215:S 215){G:(Fin 364→A)→Fin 10→PT}(hG:TapeLocal S G):
 Local S (fun d=>(lowerLeadInv d raw (lead215 (G d))).1) ∧ Local S (fun d=>(lowerLeadInv d raw (lead215 (G d))).2):=inverse_local 215 h215 _ _ _ (leadTape_local hG)
lemma h215_local {S:Fin 364→Prop}(raw:Fin 364→A)(h215:S 215){G:(Fin 364→A)→Fin 10→PT}(hG:TapeLocal S G):Local S (fun d=>h215Tape d raw (G d)):=mul_local (lowerLead_local raw h215 hG).1 (hG 9)
lemma tau215_local {S:Fin 364→Prop}(raw:Fin 364→A)(h215:S 215){G:(Fin 364→A)→Fin 10→PT}(hG:TapeLocal S G):Local S (fun d=>tau215 d raw (G d)):=(lowerLead_local raw h215 hG).2
lemma pair217_local {S:Fin 364→Prop}(raw:Fin 364→A)(q:A)(h215:S 215)(h217:S 217){G:(Fin 364→A)→Fin 10→PT}(hG:TapeLocal S G)(k:Fin 9):
 Local S (fun d=>(pair217 d raw q (G d) k).1) ∧ Local S (fun d=>(pair217 d raw q (G d) k).2):=
 center_local 217 h217 _ _ _ _ _ (mul_local (hG _) (mul_local (const_local S 6) (lowerLead_local raw h215 hG).1))
lemma D0Tape_local {S:Fin 364→Prop}(raw:Fin 364→A)(q:A)(h215:S 215)(h217:S 217){G:(Fin 364→A)→Fin 10→PT}(hG:TapeLocal S G):
 TapeLocal S (fun d=>D0Tape d raw q (G d)):=by
 intro k
 unfold D0Tape monic9Tape
 by_cases hk:k.val<9
 · simp only [hk,dif_pos];exact (pair217_local raw q h215 h217 hG _).1
 · simp only [hk,dif_neg];exact const_local S 1
lemma zeta217_local {S:Fin 364→Prop}(raw:Fin 364→A)(q:A)(h215:S 215)(h217:S 217){G:(Fin 364→A)→Fin 10→PT}(hG:TapeLocal S G):
 TapeLocal S (fun d=>zeta217Tape d raw q (G d)):=by
 intro k
 unfold zeta217Tape
 by_cases hk:k.val<9
 · simp only [hk,dif_pos];exact (pair217_local raw q h215 h217 hG _).2
 · simp only [hk,dif_neg];exact neg_local (tau215_local raw h215 hG)
lemma htTape_local {S:Fin 364→Prop}{e:(Fin 364→A)→PT}(he:Local S e):TapeLocal S (fun d=>htTape (e d)):=by
 intro k;fin_cases k
 · exact mul_local (const_local S 2) he
 · exact const_local S 36
lemma cpStep_local {S:Fin 364→Prop}{e v:(Fin 364→A)→PT}{n:Nat}{a:(Fin 364→A)→Fin n→PT}(he:Local S e)(hv:Local S v)(ha:TapeLocal S a):
 TapeLocal S (fun d=>cpStep d (e d) (v d) (a d)):=by
 intro k
 unfold cpStep
 dsimp only
 split
 · exact add_local (mulTape_local _ _ ha (htTape_local he) k.val) hv
 · exact mulTape_local _ _ ha (htTape_local he) k.val
theorem cpTape_local {S:Fin 364→Prop}{e:(Fin 364→A)→PT}(he:Local S e)(n:Nat){a:(Fin 364→A)→Fin (n+1)→PT}(ha:TapeLocal S a):
 TapeLocal S (fun d=>cpTape d (e d) n (a d)):=by
 induction n with
 | zero=>exact ha
 | succ n ih=>exact cpStep_local he (ha 0) (ih (fun k=>ha k.succ))
lemma rescaleD_local {S:Fin 364→Prop}{e h:(Fin 364→A)→PT}{D:(Fin 364→A)→Fin 10→PT}(he:Local S e)(hh:Local S h)(hd:TapeLocal S D):
 TapeLocal S (fun d=>rescaleD d (e d) (h d) (D d)):=fun k=>mul_local (pow_local hh 18) (cpTape_local he 9 hd _)
lemma rescaleZ_local {S:Fin 364→Prop}{e h:(Fin 364→A)→PT}{Z:(Fin 364→A)→Fin 9→PT}(he:Local S e)(hh:Local S h)(hz:TapeLocal S Z):
 TapeLocal S (fun d=>rescaleZ d (e d) (h d) (Z d)):=fun k=>mul_local (mul_local (const_local S 81) (pow_local hh 5)) (cpTape_local he 8 hz k)
theorem lateDD_local {S:Fin 364→Prop}(raw:Fin 364→A)(q:A)(h215:S 215)(h217:S 217)(h241:S 241){G:(Fin 364→A)→Fin 10→PT}(hG:TapeLocal S G)(p:Bool):
 TapeLocal S (fun d=>lateDD d raw q (G d) p):=by
 have hD:=D0Tape_local raw q h215 h217 hG
 have hs:=rescaleD_local (const_local S (D6PhysicalActualELiteral.intPhase p:A)) (h215_local raw h215 hG) hD
 intro k
 unfold lateDD monic9Tape
 by_cases hk:k.val<9
 · simp only [hk,dif_pos];exact (center_local 241 h241 _ _ _ _ _ (hs _)).1
 · simp only [hk,dif_neg];exact const_local S 1
#print axioms cpTape_local
#print axioms lateDD_local
end AtlasD6SourceCell