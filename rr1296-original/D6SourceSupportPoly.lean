import D6SourceStagePoly
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6H0Map AtlasD6SupportBankMap AtlasD6PolyBankLow AtlasD6PolyPoints364 AtlasD6PolyEmbed364 AtlasD6ActualStartupValues AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6FirstSupportRoot AtlasD6AllSupportRoots
open D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalH0Exact D6ActualVmat D6PhysicalActualELiteral D6LiteralAdjMV
noncomputable section
local notation "PT" => Port (Fin 364) PP
def sourceH1P (d:Fin 364→PP):Fin 10→PT:=removeH d (sourceH0P d) (dPX d 0)
def sourceH2P (d:Fin 364→PP):Fin 13→PT:=removeH d (sourceH1P d) (dPX d 1)
def sourceH3P (d:Fin 364→PP):Fin 19→PT:=removeH d (sourceH2P d) (dPX d 2)
lemma evalSourceH1P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘sourceH1P d=sourceH1v v (ev v∘d) := by
 funext k
 change portMap (ev v) (removeH d (sourceH0P d) (dPX d 0) k)=_
 have H:=removeH_map (n:=3) (ev v) d (sourceH0P d) (dPX d 0) k
 have HD:(portMap (ev v)∘dPX d 0:Fin 4→Port (Fin 364) ℚ)=D0 v (ev v∘d):=evalDX v d 0
 rw [evalSourceH0P,HD] at H
 exact H
lemma evalSourceH2P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘sourceH2P d=sourceH2v v (ev v∘d) := by
 funext k
 change portMap (ev v) (removeH d (sourceH1P d) (dPX d 1) k)=_
 have H:=removeH_map (n:=3) (ev v) d (sourceH1P d) (dPX d 1) k
 have HD:(portMap (ev v)∘dPX d 1:Fin 4→Port (Fin 364) ℚ)=D1 v (ev v∘d):=evalDX v d 1
 rw [evalSourceH1P,HD] at H
 exact H
lemma evalSourceH3P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘sourceH3P d=sourceH3v v (ev v∘d) := by
 funext k
 change portMap (ev v) (removeH d (sourceH2P d) (dPX d 2) k)=_
 have H:=removeH_map (n:=6) (ev v) d (sourceH2P d) (dPX d 2) k
 have HD:(portMap (ev v)∘dPX d 2:Fin 7→Port (Fin 364) ℚ)=D2 v (ev v∘d):=evalDX v d 2
 rw [evalSourceH2P,HD] at H
 exact H
def sourceSupP (j:Fin 4)(d:Fin 364→PP):PT :=
 ![(actualSupportD d 2 (padded (List.ofFn (dPX d 0))) (List.ofFn (sourceH0P d))).1,
   (actualSupportD d 2 (padded (List.ofFn (dPX d 1))) (List.ofFn (sourceH1P d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dPX d 2))) (List.ofFn (sourceH2P d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dPX d 3))) (List.ofFn (sourceH3P d))).1] j
lemma evalSourceSup0 (v:Fin 364→ℤ)(d:Fin 364→PP):
 portMap (ev v) (sourceSupP 0 d)=sourceSupport v 0 (ev v∘d) := by
 change portMap (ev v) (actualSupportD d 2 (padded (List.ofFn (dPX d 0))) (List.ofFn (sourceH0P d))).1=_
 rw [support_map,List.map_ofFn,evalSourceH0P]
 have h:portMap (ev v)∘padded (List.ofFn (dPX d 0))=padded (List.ofFn (D0 v (ev v∘d))) := by
   funext k;rw [Function.comp_apply,padded_map,List.map_ofFn,evalDX];rfl
 rw [h];rfl

lemma evalSourceSup1 (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v) (sourceSupP 1 d)=sourceSupport v 1 (ev v∘d) := by
 change portMap (ev v) (actualSupportD d 2 (padded (List.ofFn (dPX d 1))) (List.ofFn (sourceH1P d))).1=_
 rw [support_map,List.map_ofFn,evalSourceH1P]
 have h:portMap (ev v)∘padded (List.ofFn (dPX d 1))=padded (List.ofFn (D1 v (ev v∘d))) := by
   funext k;rw [Function.comp_apply,padded_map,List.map_ofFn,evalDX];rfl
 rw [h];rfl
lemma evalSourceSup2 (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v) (sourceSupP 2 d)=sourceSupport v 2 (ev v∘d) := by
 change portMap (ev v) (actualSupportD d 5 (padded (List.ofFn (dPX d 2))) (List.ofFn (sourceH2P d))).1=_
 rw [support_map,List.map_ofFn,evalSourceH2P]
 have h:portMap (ev v)∘padded (List.ofFn (dPX d 2))=padded (List.ofFn (D2 v (ev v∘d))) := by
   funext k;rw [Function.comp_apply,padded_map,List.map_ofFn,evalDX];rfl
 rw [h];rfl
lemma evalSourceSup3 (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v) (sourceSupP 3 d)=sourceSupport v 3 (ev v∘d) := by
 change portMap (ev v) (actualSupportD d 5 (padded (List.ofFn (dPX d 3))) (List.ofFn (sourceH3P d))).1=_
 rw [support_map,List.map_ofFn,evalSourceH3P]
 have h:portMap (ev v)∘padded (List.ofFn (dPX d 3))=padded (List.ofFn (D3 v (ev v∘d))) := by
   funext k;rw [Function.comp_apply,padded_map,List.map_ofFn,evalDX];rfl
 rw [h];rfl
lemma evalSourceSup (v:Fin 364→ℤ)(d:Fin 364→PP)(j:Fin 4):portMap (ev v) (sourceSupP j d)=sourceSupport v j (ev v∘d) := by
 fin_cases j
 · exact evalSourceSup0 v d
 · exact evalSourceSup1 v d
 · exact evalSourceSup2 v d
 · exact evalSourceSup3 v d
def sourceAllSupportP (base:Fin 364→PP)(i:Fin 364):PP :=
 if i=207 then rawP 207*(sourceSupP 0 (dbankP base)).num+rawP 208*pQ364 else
 if i=209 then rawP 209*(sourceSupP 1 (dbankP base)).num+rawP 210*pQ364 else
 if i=211 then rawP 211*(sourceSupP 2 (dbankP base)).num+rawP 212*pQ364 else
 if i=213 then rawP 213*(sourceSupP 3 (dbankP base)).num+rawP 214*pQ364 else base i
theorem evalSourceAllSupport (v:Fin 364→ℤ)(base:Fin 364→PP):ev v∘sourceAllSupportP base=sourceBaseAllSupport (ev v∘base) v := by
 have hs (j:Fin 4):ev v (sourceSupP j (dbankP base)).num=(sourceSupport v j (dbank (ev v∘base) v)).num:=by
   have h:=congrArg Port.num (evalSourceSup v (dbankP base) j)
   rw [evalDbank] at h
   exact h
 have hr:∀i,ev v (rawP i)=rawQ v i:=congrFun (evalRaw v)
 funext i
 simp only [Function.comp_apply,sourceAllSupportP,sourceBaseAllSupport]
 split_ifs <;> simp [hs,hr,evalq]

#print axioms evalSourceAllSupport
end
end AtlasD6SourceCell
