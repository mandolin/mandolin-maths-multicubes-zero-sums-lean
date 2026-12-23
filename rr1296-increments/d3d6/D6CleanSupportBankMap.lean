import D6CleanH0Map
namespace AtlasD6SupportBankMap
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6H0Map AtlasD6PolyBankLow AtlasD6PolyPoints364 AtlasD6PolyEmbed364 AtlasD6ActualStartupValues AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6FirstSupportRoot AtlasD6AllSupportRoots
open D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalH0Exact D6ActualVmat D6PhysicalActualELiteral D6LiteralAdjMV
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
lemma mulTape_map (f:A→+*B)(d:Fin 364→A){n m:Nat}(a:Fin n→Port (Fin 364) A)(b:Fin m→Port (Fin 364) A)(k:Nat):
 portMap f (mulTape d a b k)=mulTape (f∘d) (portMap f∘a) (portMap f∘b) k := by
 unfold mulTape terms
 rw [fold_map,const_map,map_zero]
 congr 1
 simp [List.map_flatten,List.map_ofFn,Function.comp_def,apply_ite,mul_map,const_map]
lemma removeH_map (f:A→+*B)(d:Fin 364→A){h n:Nat}(H:Fin h→Port (Fin 364) A)(D:Fin (n+1)→Port (Fin 364) A)(k:Fin (h+(n+1)-1)):
 portMap f (removeH d H D k)=removeH (f∘d) (portMap f∘H) (portMap f∘D) k :=
 mulTape_map f d H D k.val
noncomputable section
local notation "PT" => Port (Fin 364) PP
def dPX (d:Fin 364→PP)(j:Fin 4)(k:Fin (width j+1)):PT:=fourStageD d rawP pQ364 pointsP j k
lemma points_map (v:Fin 364→ℤ):portFourMap (ev v) pointsP=P v := by
 cases p:P v
 -- establish 4 lane function equalities without unfolding points
 have h:=evalPoints v
 cases h with
 | intro hx hh =>
   cases hh with
   | intro hy hz =>
     have hx':portMap (ev v)∘pointsP.x=(P v).x:=funext hx
     have hy':portMap (ev v)∘pointsP.y=(P v).y:=funext hy
     have hz':portMap (ev v)∘pointsP.z=(P v).z:=funext hz.1
     have he':portMap (ev v)∘pointsP.E=(P v).E:=funext hz.2
     rw [p] at hx' hy' hz' he'
     unfold portFourMap
     rw [hx',hy',hz',he']
lemma evalDX (v:Fin 364→ℤ)(d:Fin 364→PP)(j:Fin 4):
 portMap (ev v)∘dPX d j=fourStageD (ev v∘d) (rawQ v) (q v) (P v) j := by
 funext k
 simp only [Function.comp_apply,dPX,fourD_map,evalRaw,evalq,points_map]
def h0P (d:Fin 364→PP):Fin 7→PT :=
 actualH0 d (actual_u_from_lower d rawP pQ364 pB364 pBU364) pQ364
lemma evalH0P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘h0P d=H0 v (ev v∘d) := by
 funext k
 simp only [Function.comp_apply,h0P,H0,H0_map,startup_u_map,evalRaw,evalq,evalb,evalbu]
def h1P (d:Fin 364→PP):Fin 10→PT:=removeH d (h0P d) (dPX d 0)
def h2P (d:Fin 364→PP):Fin 13→PT:=removeH d (h1P d) (dPX d 1)
def h3P (d:Fin 364→PP):Fin 19→PT:=removeH d (h2P d) (dPX d 2)
lemma evalH1P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘h1P d=H1 v (ev v∘d) := by
 funext k
 change portMap (ev v) (removeH d (h0P d) (dPX d 0) k)=_
 have H:=removeH_map (n:=3) (ev v) d (h0P d) (dPX d 0) k
 have HD:(portMap (ev v)∘dPX d 0:Fin 4→Port (Fin 364) ℚ)=D0 v (ev v∘d):=evalDX v d 0
 rw [evalH0P,HD] at H
 exact H
lemma evalH2P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘h2P d=H2 v (ev v∘d) := by
 funext k
 change portMap (ev v) (removeH d (h1P d) (dPX d 1) k)=_
 have H:=removeH_map (n:=3) (ev v) d (h1P d) (dPX d 1) k
 have HD:(portMap (ev v)∘dPX d 1:Fin 4→Port (Fin 364) ℚ)=D1 v (ev v∘d):=evalDX v d 1
 rw [evalH1P,HD] at H
 exact H
lemma evalH3P (v:Fin 364→ℤ)(d:Fin 364→PP):portMap (ev v)∘h3P d=H3 v (ev v∘d) := by
 funext k
 change portMap (ev v) (removeH d (h2P d) (dPX d 2) k)=_
 have H:=removeH_map (n:=6) (ev v) d (h2P d) (dPX d 2) k
 have HD:(portMap (ev v)∘dPX d 2:Fin 7→Port (Fin 364) ℚ)=D2 v (ev v∘d):=evalDX v d 2
 rw [evalH2P,HD] at H
 exact H
def supP (j:Fin 4)(d:Fin 364→PP):PT :=
 ![(actualSupportD d 2 (padded (List.ofFn (dPX d 0))) (List.ofFn (h0P d))).1,
   (actualSupportD d 2 (padded (List.ofFn (dPX d 1))) (List.ofFn (h1P d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dPX d 2))) (List.ofFn (h2P d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dPX d 3))) (List.ofFn (h3P d))).1] j
lemma evalSup0 (v:Fin 364→ℤ)(d:Fin 364→PP):
 portMap (ev v) (supP 0 d)=support v 0 (ev v∘d) := by
 change portMap (ev v) (actualSupportD d 2 (padded (List.ofFn (dPX d 0))) (List.ofFn (h0P d))).1=_
 rw [support_map,List.map_ofFn,evalH0P]
 have h:portMap (ev v)∘padded (List.ofFn (dPX d 0))=padded (List.ofFn (D0 v (ev v∘d))) := by
   funext k;rw [Function.comp_apply,padded_map,List.map_ofFn,evalDX];rfl
 rw [h];rfl
#print axioms evalH3P
#print axioms evalSup0
end
end AtlasD6SupportBankMap