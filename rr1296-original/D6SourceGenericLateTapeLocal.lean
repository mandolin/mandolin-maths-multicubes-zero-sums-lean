import D6SourceGenericProjectionLocal
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6PrimitiveLocality AtlasD6FoldHLocality AtlasD6SupportLocality D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6PhysicalComp36 D6PhysicalProjectionCenters D6PhysicalProjectionZ D6LiteralAdjMV D6PhysicalQuotient
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
lemma scalarCubeErr_local {S:Fin 364→Prop}{x y q:(Fin 364→A)→PT}(hx:Local S x)(hy:Local S y)(hq:Local S q):
 Local S (fun d=>sourceScalarCubeErr d (x d) (y d) (q d)):=by
 exact mul_local hy (add_local (add_local (mul_local (mul_local (const_local S 3) hx) hx) (mul_local (mul_local (mul_local (const_local S 3) hq) hx) hy)) (mul_local (mul_local (mul_local hq hq) hy) hy))
lemma cubeErr9_local {S:Fin 364→Prop}{z v:(Fin 364→A)→Fin 9→PT}(q:A)(hz:TapeLocal S z)(hv:TapeLocal S v):TapeLocal S (fun d=>cubeErr9 d q (z d) (v d)):=by
 exact tapeMk_local hv (tapeAdd_local (tapeAdd_local (tapeSc_local (const_local S 3) (tapeMk_local hz hz)) (tapeSc_local (mul_local (const_local S 3) (const_local S q)) (tapeMk_local hz hv))) (tapeSc_local (mul_local (const_local S q) (const_local S q)) (tapeMk_local hv hv)))
lemma E0Tape_local {S:Fin 364→Prop}{l m:Nat}{D:(Fin 364→A)→Nat→PT}{H:(Fin 364→A)→Fin l→PT}{G zeta:(Fin 364→A)→Fin 10→PT}{err:(Fin 364→A)→Fin m→PT}{t ell:(Fin 364→A)→PT}(hD:∀k,Local S (fun d=>D d k))(hH:TapeLocal S H)(hG:TapeLocal S G)(hz:TapeLocal S zeta)(he:TapeLocal S err)(ht:Local S t)(hl:Local S ell):TapeLocal S (fun d=>E0Tape d (D d) (H d) (G d) (zeta d) (err d) (t d) (ell d)):=by
 exact initial_local 9 _ _ hD (tapeAdd_local he (tapeNeg_local (tapeMk_local hH (tapeAdd_local (tapeSc_local ht hG) (tapeSc_local hl hz)))))
lemma EZGeneral_local {S:Fin 364→Prop}{lb lc:Nat}{D:(Fin 364→A)→Nat→PT}{b:(Fin 364→A)→Fin lb→PT}{c:(Fin 364→A)→Fin lc→PT}{E0 Z0 de inv:(Fin 364→A)→Fin 9→PT}{ei:(Fin 364→A)→PT}(q:A)(hD:∀k,Local S (fun d=>D d k))(hb:TapeLocal S b)(hc:TapeLocal S c)(hE:TapeLocal S E0)(hZ:TapeLocal S Z0)(hd:TapeLocal S de)(hi:TapeLocal S inv)(he:Local S ei):
 TapeLocal S (fun d=>EZGeneral d q (D d) (b d) (c d) (E0 d) (Z0 d) (de d) (inv d) (ei d)):=by
 have hβ:=tapeAdd_local (tapeMk_local (tapeP_local S) (tapeCube_local hc)) (tapeNeg_local (tapeCube_local hb))
 have hu:=tapeMk_local (tapeMk_local (tapeCube_local hi) hβ) hE
 have hv:=tapeSc_local (scalarCubeErr_local (const_local S 1) he (const_local S q)) (tapeP_local S)
 exact initial_local 9 _ _ hD (tapeAdd_local (tapeAdd_local hu hv) (cubeErr9_local q hZ hd))
theorem stageEZGeneral_local {S:Fin 364→Prop}{r l m:Nat}(raw:Fin 364→A)(q:A)(h215:S 215)(h217:S 217)(h228:S 228)(h230:S 230){G:(Fin 364→A)→Fin 10→PT}{a:(Fin 364→A)→Fin (r+4)→PT}{b:(Fin 364→A)→Fin (r+2)→PT}{c:(Fin 364→A)→Fin r→PT}{H:(Fin 364→A)→Fin l→PT}{err:(Fin 364→A)→Fin m→PT}(hG:TapeLocal S G)(ha:TapeLocal S a)(hb:TapeLocal S b)(hc:TapeLocal S c)(hh:TapeLocal S H)(he:TapeLocal S err):
 TapeLocal S (fun d=>stageEZGeneral d raw q (G d) r (a d) (b d) (c d) (H d) (err d)):=by
 have hD:=padded_local _ (D0Tape_local raw q h215 h217 hG)
 have hR:=projectionR_local ha hb hc
 have hi:=projectInv_local raw h228 hD hR
 have hz:=Z0General_local raw h228 hD hR ha hb hc
 have hd:=fun k=>(centerZ_local raw q h230 hz k).2
 have hE:=E0Tape_local hD hh hG (zeta217_local raw q h215 h217 hG) he (tau215_local raw h215 hG) (hG 9)
 exact EZGeneral_local q hD hb hc hE hz hd hi.1 hi.2
lemma jTape_local {S:Fin 364→Prop}{t:(Fin 364→A)→PT}(q:A)(ht:Local S t)(n:Nat):Local S (fun d=>jTape d q (t d) n):=by
 unfold jTape
 apply mul_local ht
 exact fold_map_local (List.range n) _ (fun k=>pow_local (add_local (const_local S 1) (mul_local (const_local S q) ht)) k) _ (const_local S 0)
lemma peTape_local (S:Fin 364→Prop)(p:Bool):TapeLocal S (fun (_:Fin 364→A)=>peTape p):=by intro k;fin_cases k <;> exact const_local S _
lemma num9_local {S:Fin 364→Prop}{z:(Fin 364→A)→Fin 9→PT}{P:(Fin 364→A)→Fin 7→PT}(hz:TapeLocal S z)(hp:TapeLocal S P):TapeLocal S (fun d=>num9 d (z d) (P d)):=tapeAdd_local (tapeCube_local hz) (tapeNeg_local hp)
lemma quotTape_local {S:Fin 364→Prop}{n l:Nat}{D:(Fin 364→A)→Nat→PT}{G:(Fin 364→A)→Fin l→PT}(hD:∀k,Local S (fun d=>D d k))(hG:TapeLocal S G):
 TapeLocal S (fun d=>quotTape d (n:=n) (D d) (G d)):=fun k=>dv_local n (l-n) _ _ hD (padded_local _ hG) (n+k.val)
lemma EfinalTape_local {S:Fin 364→Prop}{Df DD:(Fin 364→A)→Nat→PT}{Z E dx dy:(Fin 364→A)→Fin 9→PT}{P:(Fin 364→A)→Fin 7→PT}(q:A)(hf:∀k,Local S (fun d=>Df d k))(hd:∀k,Local S (fun d=>DD d k))(hz:TapeLocal S Z)(he:TapeLocal S E)(hx:TapeLocal S dx)(hy:TapeLocal S dy)(hp:TapeLocal S P):TapeLocal S (fun d=>EfinalTape d q (Df d) (DD d) (Z d) (E d) (dx d) (dy d) (P d)):=by
 have hr:=quotTape_local (n:=9) hf (num9_local hz hp)
 exact initial_local 9 _ _ hd (tapeAdd_local (tapeAdd_local he (cubeErr9_local q hz hy)) (tapeNeg_local (tapeMk_local hx hr)))
lemma EfTape_local {S:Fin 364→Prop}{D0 Df:(Fin 364→A)→Nat→PT}{D:(Fin 364→A)→Fin 10→PT}{Z E:(Fin 364→A)→Fin 9→PT}{ep h j18 j5:(Fin 364→A)→PT}{P:(Fin 364→A)→Fin 7→PT}(q:A)(h0:∀k,Local S (fun d=>D0 d k))(hf:∀k,Local S (fun d=>Df d k))(hd:TapeLocal S D)(hz:TapeLocal S Z)(he:TapeLocal S E)(hp:Local S ep)(hh:Local S h)(h18:Local S j18)(h5:Local S j5)(hP:TapeLocal S P):
 TapeLocal S (fun d=>EfTape d q (D0 d) (Df d) (D d) (Z d) (E d) (ep d) (h d) (j18 d) (j5 d) (P d)):=by
 have hr:=quotTape_local (n:=9) h0 (num9_local hz (tapeP_local S))
 have hrx:=cpTape_local hp 15 hr
 have hex:=cpTape_local hp 8 he
 have hs:=mul_local (const_local S 81) (pow_local hh 5)
 have hdx:TapeLocal S (fun d=>rawDXL d (ep d) (D d)):=fun k=>cpTape_local hp 9 hd _
 exact initial_local 9 _ _ hf (tapeAdd_local (tapeSc_local (pow_local hs 3) (tapeAdd_local hex (tapeNeg_local (tapeSc_local h18 (tapeMk_local hdx hrx))))) (tapeSc_local (scalarCubeErr_local (const_local S 1) h5 (const_local S q)) hP))
#print axioms stageEZGeneral_local
#print axioms EfinalTape_local
#print axioms EfTape_local
end AtlasD6SourceCell