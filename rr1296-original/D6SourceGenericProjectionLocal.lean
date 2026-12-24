import D6SourceGenericLateDLocal
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6PrimitiveLocality AtlasD6FoldHLocality AtlasD6SupportLocality D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6PhysicalComp36 D6PhysicalProjectionCenters D6PhysicalProjectionZ D6LiteralAdjMV
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
lemma projectionR_local {S:Fin 364→Prop}{r:Nat}{a:(Fin 364→A)→Fin (r+4)→PT}{b:(Fin 364→A)→Fin (r+2)→PT}{c:(Fin 364→A)→Fin r→PT}(ha:TapeLocal S a)(hb:TapeLocal S b)(hc:TapeLocal S c):
 TapeLocal S (fun d=>projectionRGeneral d r (a d) (b d) (c d)):=fun k=>add_local (mulTape_local _ _ hb hb k.val) (neg_local (mulTape_local _ _ ha hc k.val))
lemma projectionB_local {S:Fin 364→Prop}{r:Nat}{a:(Fin 364→A)→Fin (r+4)→PT}{b:(Fin 364→A)→Fin (r+2)→PT}{c:(Fin 364→A)→Fin r→PT}(ha:TapeLocal S a)(hb:TapeLocal S b)(hc:TapeLocal S c):
 TapeLocal S (fun d=>projectionBGeneral d r (a d) (b d) (c d)):=fun k=>add_local (mulTape_local _ _ (tapeP_local S) (tapeMk_local hc hc) k.val) (neg_local (mulTape_local _ _ ha hb k.val))
lemma projectInv_local {S:Fin 364→Prop}{m:Nat}(raw:Fin 364→A)(h228:S 228){D:(Fin 364→A)→Nat→PT}{R:(Fin 364→A)→Fin m→PT}(hd:∀j,Local S (fun d=>D d j))(hr:TapeLocal S R):
 TapeLocal S (fun d=>projectInvTape d raw (D d) (List.ofFn (R d))) ∧ Local S (fun d=>(physInv d 228 (actualSupportD d 8 (D d) (List.ofFn (R d))).1 (raw 228) (raw 229)).2):=by
 have hdet:=support_det_local 8 D R hd hr
 have hbar:=support_adj_local 8 D R hd hr
 have hi:=inverse_local 228 h228 (raw 228) (raw 229) _ hdet
 exact ⟨fun k=>mul_local hi.1 (hbar k),hi.2⟩
lemma Z0General_local {S:Fin 364→Prop}{r m:Nat}(raw:Fin 364→A)(h228:S 228){D:(Fin 364→A)→Nat→PT}{R:(Fin 364→A)→Fin m→PT}{a:(Fin 364→A)→Fin (r+4)→PT}{b:(Fin 364→A)→Fin (r+2)→PT}{c:(Fin 364→A)→Fin r→PT}(hd:∀j,Local S (fun d=>D d j))(hr:TapeLocal S R)(ha:TapeLocal S a)(hb:TapeLocal S b)(hc:TapeLocal S c):
 TapeLocal S (fun d=>Z0General d raw (D d) (List.ofFn (R d)) r (a d) (b d) (c d)):=by
 unfold Z0General
 exact initial_local 9 _ _ hd (tapeMk_local (projectionB_local ha hb hc) (projectInv_local raw h228 hd hr).1)
lemma centerZ_local {S:Fin 364→Prop}(raw:Fin 364→A)(q:A)(h230:S 230){Z:(Fin 364→A)→Fin 9→PT}(hz:TapeLocal S Z)(k:Fin 9):
 Local S (fun d=>(centerZ d raw q k (Z d k)).1) ∧ Local S (fun d=>(centerZ d raw q k (Z d k)).2):=center_local 230 h230 _ _ _ _ _ (hz k)
theorem lateZGeneral_local {S:Fin 364→Prop}{r:Nat}(raw:Fin 364→A)(q:A)(h215:S 215)(h217:S 217)(h228:S 228)(h230:S 230){G:(Fin 364→A)→Fin 10→PT}{a:(Fin 364→A)→Fin (r+4)→PT}{b:(Fin 364→A)→Fin (r+2)→PT}{c:(Fin 364→A)→Fin r→PT}(hG:TapeLocal S G)(ha:TapeLocal S a)(hb:TapeLocal S b)(hc:TapeLocal S c):
 TapeLocal S (fun d=>lateZGeneral d raw q (G d) r (a d) (b d) (c d)):=by
 have hd:=padded_local _ (D0Tape_local raw q h215 h217 hG)
 have hr:=projectionR_local ha hb hc
 exact fun k=>(centerZ_local raw q h230 (Z0General_local raw h228 hd hr ha hb hc) k).1
theorem lateYGeneral_local {S:Fin 364→Prop}{r:Nat}(raw:Fin 364→A)(q:A)(h215:S 215)(h217:S 217)(h228:S 228)(h230:S 230)(h252:S 252){G:(Fin 364→A)→Fin 10→PT}{a:(Fin 364→A)→Fin (r+4)→PT}{b:(Fin 364→A)→Fin (r+2)→PT}{c:(Fin 364→A)→Fin r→PT}(hG:TapeLocal S G)(ha:TapeLocal S a)(hb:TapeLocal S b)(hc:TapeLocal S c)(p:Bool):
 TapeLocal S (fun d=>lateYGeneral d raw q (G d) p r (a d) (b d) (c d)):=by
 have hz:=lateZGeneral_local raw q h215 h217 h228 h230 hG ha hb hc
 have hy:=rescaleZ_local (const_local S (intPhase p:A)) (h215_local raw h215 hG) hz
 exact fun k=>(center_local 252 h252 _ _ _ _ _ (hy k)).1
#print axioms lateZGeneral_local
#print axioms lateYGeneral_local
end AtlasD6SourceCell