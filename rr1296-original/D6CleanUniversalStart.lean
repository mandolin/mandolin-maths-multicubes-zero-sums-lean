import D6CleanActualIntegerPoints
namespace AtlasD6UniversalStart
open AtlasD6PortMap AtlasD6PortOpsMap AtlasD6FourMap AtlasD6H0Map AtlasD6PolyBankLow AtlasD6SupportBankMap AtlasD6G4Map AtlasD6FourCoeffMap AtlasD6LiftMap AtlasD6StartupErrorPorts AtlasD6ActualStartupLift AtlasD6ActualLowerBank
open D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalH0Exact D6ActualVmat D6PhysicalActualELiteral D6LiteralAdjMV D6PhysicalQuotient
structure Start (A:Type*) where
 raw:Fin 364→A
 q:A
 b:A
 bU:A
 bI:A
 eU:A
 eI:A
 pts:FourLowerPorts A
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
def mapStart (f:A→+*B)(s:Start A):Start B :=
 ⟨f∘s.raw,f s.q,f s.b,f s.bU,f s.bI,f s.eU,f s.eI,portFourMap f s.pts⟩
variable (s:Start A)
noncomputable section
def b137 (base:Fin 364→A)(i:Fin 364):A:=if i=137 then s.raw 137*s.b+s.raw 138*s.q else if i=139 then s.raw 139+s.raw 140*s.q else base i
def b181 (base:Fin 364→A)(i:Fin 364):A:=if i=181 then s.raw 181+s.raw 182*s.q else base i
def dbank (base:Fin 364→A):Fin 364→A:=lower (b181 s (b137 s base)) s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num)
lemma map_b137 (f:A→+*B)(base:Fin 364→A):f∘b137 s base=b137 (mapStart f s) (f∘base):=by funext i;unfold b137 mapStart Function.comp;split_ifs <;> simp [*]
lemma map_b181 (f:A→+*B)(base:Fin 364→A):f∘b181 s base=b181 (mapStart f s) (f∘base):=by funext i;unfold b181 mapStart Function.comp;split_ifs <;> simp [*]
lemma map_dbank (f:A→+*B)(base:Fin 364→A):f∘dbank s base=dbank (mapStart f s) (f∘base):=by
 unfold dbank
 rw [lower_map,map_b181,map_b137]
 rfl
def dX (d:Fin 364→A)(j:Fin 4)(k:Fin (width j+1)):PA:=fourStageD d s.raw s.q s.pts j k
def h0 (d:Fin 364→A):Fin 7→PA:=actualH0 d (actual_u_from_lower d s.raw s.q s.b s.bU) s.q
def h1 (d:Fin 364→A):Fin 10→PA:=removeH d (h0 s d) (dX s d 0)
def h2 (d:Fin 364→A):Fin 13→PA:=removeH d (h1 s d) (dX s d 1)
def h3 (d:Fin 364→A):Fin 19→PA:=removeH d (h2 s d) (dX s d 2)
lemma map_dX (f:A→+*B)(d:Fin 364→A)(j:Fin 4):
 portMap f∘dX s d j=dX (mapStart f s) (f∘d) j:=by funext k;exact fourD_map f d s.raw s.q s.pts j k
lemma map_h0 (f:A→+*B)(d:Fin 364→A):portMap f∘h0 s d=h0 (mapStart f s) (f∘d):=by
 funext k
 simp only [Function.comp_apply,h0,H0_map,startup_u_map,mapStart]
lemma map_h1 (f:A→+*B)(d:Fin 364→A):portMap f∘h1 s d=h1 (mapStart f s) (f∘d):=by
 funext k
 unfold h1
 change portMap f (removeH d (h0 s d) (dX s d 0) k)=_
 have H:=removeH_map (n:=3) f d (h0 s d) (dX s d 0) k
 have HD:(portMap f∘dX s d 0:Fin 4→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 0:=map_dX s f d 0
 rw [map_h0,HD] at H
 exact H
lemma map_h2 (f:A→+*B)(d:Fin 364→A):portMap f∘h2 s d=h2 (mapStart f s) (f∘d):=by
 funext k
 unfold h2
 change portMap f (removeH d (h1 s d) (dX s d 1) k)=_
 have H:=removeH_map (n:=3) f d (h1 s d) (dX s d 1) k
 have HD:(portMap f∘dX s d 1:Fin 4→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 1:=map_dX s f d 1
 rw [map_h1,HD] at H
 exact H
lemma map_h3 (f:A→+*B)(d:Fin 364→A):portMap f∘h3 s d=h3 (mapStart f s) (f∘d):=by
 funext k
 unfold h3
 change portMap f (removeH d (h2 s d) (dX s d 2) k)=_
 have H:=removeH_map (n:=6) f d (h2 s d) (dX s d 2) k
 have HD:(portMap f∘dX s d 2:Fin 7→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 2:=map_dX s f d 2
 rw [map_h2,HD] at H
 exact H
lemma map_pad (f:A→+*B)(d:Fin 364→A)(j:Fin 4):
 portMap f∘padded (List.ofFn (dX s d j))=padded (List.ofFn (dX (mapStart f s) (f∘d) j)):=by
 funext k
 rw [Function.comp_apply,padded_map,List.map_ofFn,map_dX]
def sup (j:Fin 4)(d:Fin 364→A):PA:=
 ![(actualSupportD d 2 (padded (List.ofFn (dX s d 0))) (List.ofFn (h0 s d))).1,
   (actualSupportD d 2 (padded (List.ofFn (dX s d 1))) (List.ofFn (h1 s d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dX s d 2))) (List.ofFn (h2 s d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dX s d 3))) (List.ofFn (h3 s d))).1] j
lemma map_sup (f:A→+*B)(d:Fin 364→A)(j:Fin 4):
 portMap f (sup s j d)=sup (mapStart f s) j (f∘d):=by
 fin_cases j
 · change portMap f (actualSupportD d 2 (padded (List.ofFn (dX s d 0))) (List.ofFn (h0 s d))).1=_
   rw [support_map,List.map_ofFn,map_pad,map_h0]
   rfl
 · change portMap f (actualSupportD d 2 (padded (List.ofFn (dX s d 1))) (List.ofFn (h1 s d))).1=_
   rw [support_map,List.map_ofFn,map_pad,map_h1]
   rfl
 · change portMap f (actualSupportD d 5 (padded (List.ofFn (dX s d 2))) (List.ofFn (h2 s d))).1=_
   rw [support_map,List.map_ofFn,map_pad,map_h2]
   rfl
 · change portMap f (actualSupportD d 5 (padded (List.ofFn (dX s d 3))) (List.ofFn (h3 s d))).1=_
   rw [support_map,List.map_ofFn,map_pad,map_h3]
   rfl
def allSupport (base:Fin 364→A)(i:Fin 364):A:=
 if i=207 then s.raw 207*(sup s 0 (dbank s base)).num+s.raw 208*s.q else
 if i=209 then s.raw 209*(sup s 1 (dbank s base)).num+s.raw 210*s.q else
 if i=211 then s.raw 211*(sup s 2 (dbank s base)).num+s.raw 212*s.q else
 if i=213 then s.raw 213*(sup s 3 (dbank s base)).num+s.raw 214*s.q else base i
lemma map_allSupport (f:A→+*B)(base:Fin 364→A):f∘allSupport s base=allSupport (mapStart f s) (f∘base):=by
 have hs (j:Fin 4):f (sup s j (dbank s base)).num=(sup (mapStart f s) j (dbank (mapStart f s) (f∘base))).num:=by
  have h:=congrArg Port.num (map_sup s f (dbank s base) j)
  rw [map_dbank] at h
  exact h
 funext i
 unfold allSupport Function.comp
 split_ifs <;> simp [*,hs,mapStart] <;> rfl
def dpFull (base:Fin 364→A):Fin 364→A:=dbank s (allSupport s base)
lemma map_dpFull (f:A→+*B)(base:Fin 364→A):f∘dpFull s base=dpFull (mapStart f s) (f∘base):=by
 unfold dpFull; rw [map_dbank,map_allSupport]
#print axioms map_dpFull
end
end AtlasD6UniversalStart
