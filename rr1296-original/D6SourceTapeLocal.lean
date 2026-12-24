import D6SourceAdjLocal
import D6SourceGeneralFibreStep
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FoldHLocality AtlasD6PrimitiveLocality D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration D6LiteralTapes D6PhysicalQuotient D6ActualMovingTwo
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
abbrev TapeLocal (S:Fin 364→Prop){n:Nat}(a:(Fin 364→A)→Fin n→PT):Prop:=∀k,Local S (fun d=>a d k)
lemma tapeMk_local {S:Fin 364→Prop}{n m:Nat}{a:(Fin 364→A)→Fin n→PT}{b:(Fin 364→A)→Fin m→PT}(ha:TapeLocal S a)(hb:TapeLocal S b):TapeLocal S (fun d=>mt d (a d) (b d)):=fun k=>mulTape_local _ _ ha hb k.val
lemma tapeAdd_local {S:Fin 364→Prop}{n m:Nat}{a:(Fin 364→A)→Fin n→PT}{b:(Fin 364→A)→Fin m→PT}(ha:TapeLocal S a)(hb:TapeLocal S b):TapeLocal S (fun d=>addT d (a d) (b d)):=fun k=>add_local (padded_local _ ha k.val) (padded_local _ hb k.val)
lemma tapeNeg_local {S:Fin 364→Prop}{n:Nat}{a:(Fin 364→A)→Fin n→PT}(ha:TapeLocal S a):TapeLocal S (fun d=>negT (a d)):=fun k=>neg_local (ha k)
lemma tapeSc_local {S:Fin 364→Prop}{n:Nat}{a:(Fin 364→A)→Fin n→PT}{f:(Fin 364→A)→PT}(hf:Local S f)(ha:TapeLocal S a):TapeLocal S (fun d=>sc (f d) (a d)):=fun k=>mul_local hf (ha k)
lemma tapeCube_local {S:Fin 364→Prop}{n:Nat}{a:(Fin 364→A)→Fin n→PT}(ha:TapeLocal S a):TapeLocal S (fun d=>cubeT d (a d)):=tapeMk_local ha (tapeMk_local ha ha)
lemma tapeP_local (S:Fin 364→Prop):TapeLocal S (n:=7) (fun (_:Fin 364→A)=>D6ActualMovingTwo.poleP (A:=A)):=by
 intro k
 fin_cases k <;> exact const_local S _
lemma onAdj_local {S:Fin 364→Prop}{l m n:Nat}{a:(Fin 364→A)→Fin l→PT}{b:(Fin 364→A)→Fin m→PT}{c:(Fin 364→A)→Fin n→PT}(ha:TapeLocal S a)(hb:TapeLocal S b)(hc:TapeLocal S c):TapeLocal S (fun d=>onAdj d (a d) (b d) (c d)):=by
 unfold onAdj
 exact tapeAdd_local (tapeAdd_local (tapeAdd_local (tapeAdd_local (tapeAdd_local (tapeMk_local ha ha) (tapeMk_local hb hb)) (tapeMk_local hc hc)) (tapeNeg_local (tapeMk_local ha hb))) (tapeNeg_local (tapeMk_local ha hc))) (tapeNeg_local (tapeMk_local hb hc))
lemma onErrGeneral_local {S:Fin 364→Prop}{la lb lc n:Nat}{a:(Fin 364→A)→Fin la→PT}{b:(Fin 364→A)→Fin lb→PT}{c:(Fin 364→A)→Fin lc→PT}{z:(Fin 364→A)→Fin n→PT}(ha:TapeLocal S a)(hb:TapeLocal S b)(hc:TapeLocal S c)(hz:TapeLocal S z):TapeLocal S (fun d=>onErrGeneral d (a d) (b d) (c d) (z d)):=by
 unfold onErrGeneral
 exact tapeAdd_local (tapeAdd_local (tapeCube_local hb) (tapeMk_local (tapeAdd_local (tapeCube_local hz) (tapeP_local S)) (tapeCube_local hc))) (tapeNeg_local (tapeSc_local (const_local S 3) (tapeMk_local (tapeMk_local ha hb) hc)))
theorem onFiberGeneral_local {S:Fin 364→Prop}{n la lb lc:Nat}{a:(Fin 364→A)→Fin la→PT}{b:(Fin 364→A)→Fin lb→PT}{c:(Fin 364→A)→Fin lc→PT}{u z v:(Fin 364→A)→Fin n→PT}{D:(Fin 364→A)→Fin (n+1)→PT}(ha:TapeLocal S a)(hb:TapeLocal S b)(hc:TapeLocal S c)(hu:TapeLocal S u)(hz:TapeLocal S z)(hv:TapeLocal S v)(hd:TapeLocal S D):
 TapeLocal S (fun d=>onFiberGeneral d (a d) (b d) (c d) (u d) (z d) (v d) (D d)):=by
 unfold onFiberGeneral
 exact initial_local n _ _ (padded_local _ hd)
   (tapeAdd_local (tapeMk_local hu (onAdj_local ha (tapeMk_local hb hz) (tapeMk_local hc (tapeMk_local hz hz)))) (tapeNeg_local (tapeMk_local hv (onErrGeneral_local ha hb hc hz))))
theorem removeE_local {S:Fin 364→Prop}{n l m:Nat}{D:(Fin 364→A)→Nat→PT}{G:(Fin 364→A)→Fin l→PT}{err:(Fin 364→A)→Fin m→PT}{target inv:(Fin 364→A)→Fin n→PT}{e:(Fin 364→A)→PT}(hD:∀k,Local S (fun d=>D d k))(hG:TapeLocal S G)(herr:TapeLocal S err)(ht:TapeLocal S target)(hi:TapeLocal S inv)(he:Local S e):
 TapeLocal S (fun d=>removeE d (D d) (G d) (err d) (target d) (inv d) (e d)):=by
 unfold removeE
 exact initial_local n _ _ hD (tapeAdd_local (tapeMk_local hi (tapeAdd_local ht (tapeNeg_local herr))) (tapeNeg_local (tapeSc_local he hG)))
theorem stageStep_local {S:Fin 364→Prop}{n h l m:Nat}{st:(Fin 364→A)→Stage A h l m}{D:(Fin 364→A)→Fin (n+1)→PT}{t inv:(Fin 364→A)→Fin n→PT}{e:(Fin 364→A)→PT}(hh:TapeLocal S (fun d=>(st d).H))(hg:TapeLocal S (fun d=>(st d).G))(he:TapeLocal S (fun d=>(st d).err))(hd:TapeLocal S D)(ht:TapeLocal S t)(hi:TapeLocal S inv)(hE:Local S e):
 let o:=fun d=>stageStep d (st d) (D d) (t d) (inv d) (e d)
 TapeLocal S (fun d=>(o d).H) ∧ TapeLocal S (fun d=>(o d).G) ∧ TapeLocal S (fun d=>(o d).err):=by
 dsimp only [stageStep]
 refine ⟨tapeMk_local hh hd,?_,?_⟩
 · intro k
   exact dv_local n (l-n) _ _ (padded_local _ hd) (padded_local _ hg) (n+k.val)
 · exact tapeAdd_local he (tapeMk_local hh (removeE_local (padded_local _ hd) hg he ht hi hE))
#print axioms onFiberGeneral_local
#print axioms stageStep_local
end AtlasD6SourceCell