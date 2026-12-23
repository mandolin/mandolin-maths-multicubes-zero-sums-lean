import D6CleanSupportBankMap
namespace AtlasD6PolySupportFull
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6PolyBankLow AtlasD6PolyPoints364 AtlasD6PolyEmbed364 AtlasD6ActualLowerSession AtlasD6ActualStartupSession AtlasD6AllSupportRoots AtlasD6FirstSupportRoot
open D6FormalActualPorts D6LiteralAdjMV
noncomputable section
local notation "PT" => Port (Fin 364) PP
lemma evalSup1 (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v) (supP 1 d)=support v 1 (ev v∘d) := by
 change portMap (ev v) (actualSupportD d 2 (padded (List.ofFn (dPX d 1))) (List.ofFn (h1P d))).1=_
 rw [support_map,List.map_ofFn,evalH1P]
 have h:portMap (ev v)∘padded (List.ofFn (dPX d 1))=padded (List.ofFn (D1 v (ev v∘d))) := by
   funext k;rw [Function.comp_apply,padded_map,List.map_ofFn,evalDX];rfl
 rw [h];rfl
lemma evalSup2 (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v) (supP 2 d)=support v 2 (ev v∘d) := by
 change portMap (ev v) (actualSupportD d 5 (padded (List.ofFn (dPX d 2))) (List.ofFn (h2P d))).1=_
 rw [support_map,List.map_ofFn,evalH2P]
 have h:portMap (ev v)∘padded (List.ofFn (dPX d 2))=padded (List.ofFn (D2 v (ev v∘d))) := by
   funext k;rw [Function.comp_apply,padded_map,List.map_ofFn,evalDX];rfl
 rw [h];rfl
lemma evalSup3 (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v) (supP 3 d)=support v 3 (ev v∘d) := by
 change portMap (ev v) (actualSupportD d 5 (padded (List.ofFn (dPX d 3))) (List.ofFn (h3P d))).1=_
 rw [support_map,List.map_ofFn,evalH3P]
 have h:portMap (ev v)∘padded (List.ofFn (dPX d 3))=padded (List.ofFn (D3 v (ev v∘d))) := by
   funext k;rw [Function.comp_apply,padded_map,List.map_ofFn,evalDX];rfl
 rw [h];rfl
lemma evalSup (v:Fin 364→ℤ)(d:Fin 364→PP)(j:Fin 4):portMap (ev v) (supP j d)=support v j (ev v∘d) := by
 fin_cases j
 · exact evalSup0 v d
 · exact evalSup1 v d
 · exact evalSup2 v d
 · exact evalSup3 v d
def allSupportP (base:Fin 364→PP)(i:Fin 364):PP :=
 if i=207 then rawP 207*(supP 0 (dbankP base)).num+rawP 208*pQ364 else
 if i=209 then rawP 209*(supP 1 (dbankP base)).num+rawP 210*pQ364 else
 if i=211 then rawP 211*(supP 2 (dbankP base)).num+rawP 212*pQ364 else
 if i=213 then rawP 213*(supP 3 (dbankP base)).num+rawP 214*pQ364 else base i
theorem evalAllSupport (v:Fin 364→ℤ)(base:Fin 364→PP):ev v∘allSupportP base=baseAllSupport (ev v∘base) v := by
 have hs (j:Fin 4):ev v (supP j (dbankP base)).num=(support v j (dbank (ev v∘base) v)).num:=by
   have h:=congrArg Port.num (evalSup v (dbankP base) j)
   rw [evalDbank] at h
   exact h
 have hr:∀i,ev v (rawP i)=rawQ v i:=congrFun (evalRaw v)
 funext i
 simp only [Function.comp_apply,allSupportP,baseAllSupport]
 split_ifs <;> simp [hs,hr,evalq]
#print axioms evalAllSupport
end
end AtlasD6PolySupportFull