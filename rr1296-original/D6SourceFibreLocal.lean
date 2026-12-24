import D6SourceTapeLocal
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6SupportLocality AtlasD6PrimitiveLocality D6FormalActualPorts D6PhysicalActualELiteral D6Tag1PhysicalOrchestration D6LiteralTapes D6LiteralAdjMV
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
theorem supportInv_local {S:Fin 364→Prop}{n l:Nat}(raw:Fin 364→A)(j:Fin 4)(hj:S (supportRead j)){D:(Fin 364→A)→Fin (n+2)→PT}{H:(Fin 364→A)→Fin l→PT}(hd:TapeLocal S D)(hh:TapeLocal S H):
 TapeLocal S (fun d=>supportInv d raw j (D d) (H d)) ∧ Local S (fun d=>supportE d raw j (D d) (H d)):=by
 have hdet:=support_det_local n (fun d=>padded (List.ofFn (D d))) H (padded_local _ hd) hh
 have hbar:=support_adj_local n (fun d=>padded (List.ofFn (D d))) H (padded_local _ hd) hh
 have hinv:=inverse_local (supportRead j) hj (raw (supportRead j)) (raw (supportReadNext j)) _ hdet
 refine ⟨fun k=>?_,?_⟩
 · exact mul_local (hbar k) hinv.1
 · exact hinv.2
theorem physicalFibreGeneral_local {S:Fin 364→Prop}{n h l m la lb lc:Nat}(raw:Fin 364→A)(j:Fin 4)(hj:S (supportRead j)){st:(Fin 364→A)→Stage A h l m}{a:(Fin 364→A)→Fin la→PT}{b:(Fin 364→A)→Fin lb→PT}{c:(Fin 364→A)→Fin lc→PT}{f:(Fin 364→A)→RawFibre A n}
 (hh:TapeLocal S (fun d=>(st d).H))(hg:TapeLocal S (fun d=>(st d).G))(he:TapeLocal S (fun d=>(st d).err))(ha:TapeLocal S a)(hb:TapeLocal S b)(hc:TapeLocal S c)
 (hd:TapeLocal S (fun d=>(f d).D))(hu:TapeLocal S (fun d=>(f d).u))(hz:TapeLocal S (fun d=>(f d).z))(hv:TapeLocal S (fun d=>(f d).v)):
 let o:=fun d=>physicalFibreGeneral d raw j (st d) (a d) (b d) (c d) (f d)
 TapeLocal S (fun d=>(o d).H) ∧ TapeLocal S (fun d=>(o d).G) ∧ TapeLocal S (fun d=>(o d).err):=by
 obtain ⟨hi,hE⟩:=supportInv_local raw j hj hd hh
 have ht:=onFiberGeneral_local ha hb hc hu hz hv hd
 exact stageStep_local hh hg he hd ht hi hE
#print axioms physicalFibreGeneral_local
end AtlasD6SourceCell