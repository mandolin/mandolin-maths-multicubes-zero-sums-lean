import D6LabelRootSupport
import D6AllLabelGuard
set_option linter.all false
namespace AtlasD6LabelRootBank
open AtlasD6LabelRootSupport AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6FourMap AtlasD6FourZMap AtlasD6LabelMaps AtlasD6LabelHNMaps AtlasD6GenericLabelHN AtlasD6GenericLabelBasis AtlasD6GenericLabelABC AtlasD6GenericLabelPacks AtlasD6GenericActualStart AtlasD6GenericLabelDV AtlasD6GenericLabelProjection AtlasD6G4Map AtlasD6FullBankMap
open D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts D6PhysicalActualELiteral D6LiteralAdjMV D6PhysicalQuotient D6ActualVmat GammaActualAllFixedNat
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
noncomputable section
variable (x:Tag)(C:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(s:Start A)
def lAA (d:Fin 364→A):Fin 24→PA:=label_aa x.n C d s.raw s.q (dX s d) (fourStageZ d s.raw s.q s.pts) (lu s d) (li s d)
lemma lAA_map (f:A→+*B)(d:Fin 364→A):portMap f∘lAA x C s d=lAA x C (mapStart f s) (f∘d):=by
 unfold lAA
 rw [label_aa_map,lu_map,li_map]
 have hD:(fun j=>portMap f∘dX s d j)=dX (mapStart f s) (f∘d):=funext (map_dX s f d)
 have hZ:(fun j=>portMap f∘fourStageZ d s.raw s.q s.pts j)=fourStageZ (f∘d) (f∘s.raw) (f s.q) (portFourMap f s.pts):=by funext j k;exact fourZ_map f d s.raw s.q s.pts j k
 rw [hD,hZ]
 rfl
def lG0 (d:Fin 364→A):Fin 28→PA:=
 (labelStartupLift d (lu s d) (li s d) (pConst s.q) (leu s d) (lei s d) x.dH (3*flag x.b1)
  (labelH x d (lu s d) (li s d) (pConst s.q) (leu s d) (lei s d))
  (labelN (labAB x.n) C d (lu s d) (li s d) (pConst s.q) (leu s d) (lei s d) (lAA x C s d))).1
lemma lG0_map (f:A→+*B)(d:Fin 364→A):portMap f∘lG0 x C s d=lG0 x C (mapStart f s) (f∘d):=by
 unfold lG0
 rw [labelLift_Gmap,labelH_map,labelN_map,lu_map,li_map,const_map,eu_mapL,ei_mapL,lAA_map]
 rfl
def lG1 (d:Fin 364→A):Fin 25→PA:=quotTape d (n:=3) (padded (List.ofFn (dX s d 0))) (lG0 x C s d)
def lG2 (d:Fin 364→A):Fin 22→PA:=quotTape d (n:=3) (padded (List.ofFn (dX s d 1))) (lG1 x C s d)
def lG3 (d:Fin 364→A):Fin 16→PA:=quotTape d (n:=6) (padded (List.ofFn (dX s d 2))) (lG2 x C s d)
def lG4 (d:Fin 364→A):Fin 10→PA:=quotTape d (n:=6) (padded (List.ofFn (dX s d 3))) (lG3 x C s d)
lemma lG1_map (f:A→+*B)(d:Fin 364→A):portMap f∘lG1 x C s d=lG1 x C (mapStart f s) (f∘d):=by
 funext k;change portMap f (lG1 x C s d k)=_
 unfold lG1
 rw [quot_map,map_pad,lG0_map]
lemma lG2_map (f:A→+*B)(d:Fin 364→A):portMap f∘lG2 x C s d=lG2 x C (mapStart f s) (f∘d):=by
 funext k;change portMap f (lG2 x C s d k)=_
 unfold lG2
 rw [quot_map,map_pad,lG1_map]
lemma lG3_map (f:A→+*B)(d:Fin 364→A):portMap f∘lG3 x C s d=lG3 x C (mapStart f s) (f∘d):=by
 funext k;change portMap f (lG3 x C s d k)=_
 unfold lG3
 rw [quot_map,map_pad,lG2_map]
lemma lG4_map (f:A→+*B)(d:Fin 364→A):portMap f∘lG4 x C s d=lG4 x C (mapStart f s) (f∘d):=by
 funext k;change portMap f (lG4 x C s d k)=_
 unfold lG4
 rw [quot_map,map_pad,lG3_map]
def lroot215 (base:Fin 364→A)(j:Fin 364):A:=
 if j=215 then s.raw 215*(lead215 (lG4 x C s (ldp x s base))).num+s.raw 216*s.q else base j
lemma lroot215_map (f:A→+*B)(base:Fin 364→A):f∘lroot215 x C s base=lroot215 x C (mapStart f s) (f∘base):=by
 have h:=congrArg Port.num (lead215_map f (lG4 x C s (ldp x s base)))
 rw [lG4_map,ldp_map] at h
 change f (lead215 (lG4 x C s (ldp x s base))).num=_ at h
 funext j
 unfold lroot215 Function.comp
 split_ifs <;> simp [*,h,mapStart] <;> rfl
def lA (d:Fin 364→A):Fin (x.n+1)→PA:=label_A_pack x.n C d (lu s d) (li s d) (lAA x C s d)
def lB (d:Fin 364→A):Fin (x.n-1)→PA:=label_B_pack x.n C d (lu s d) (li s d) (lAA x C s d)
def lC (d:Fin 364→A):Fin (x.n-3)→PA:=label_C_pack x.n C d (lu s d) (li s d) (lAA x C s d)
lemma lA_map (f:A→+*B)(d:Fin 364→A):portMap f∘lA x C s d=lA x C (mapStart f s) (f∘d):=by
 funext j;change portMap f (lA x C s d j)=_
 unfold lA label_A_pack
 rw [labelRead_map,lu_map,li_map,lAA_map]
lemma lB_map (f:A→+*B)(d:Fin 364→A):portMap f∘lB x C s d=lB x C (mapStart f s) (f∘d):=by
 funext j;change portMap f (lB x C s d j)=_
 unfold lB label_B_pack
 rw [labelRead_map,lu_map,li_map,lAA_map]
lemma lC_map (f:A→+*B)(d:Fin 364→A):portMap f∘lC x C s d=lC x C (mapStart f s) (f∘d):=by
 funext j;change portMap f (lC x C s d j)=_
 unfold lC label_C_pack
 rw [labelRead_map,lu_map,li_map,lAA_map]
lemma labelR_map (n:Nat)(f:A→+*B)(d:Fin 364→A)(a:Fin (n+1)→PA)(b:Fin (n-1)→PA)(c:Fin (n-3)→PA):
 portMap f∘label_R n d a b c=label_R n (f∘d) (portMap f∘a) (portMap f∘b) (portMap f∘c):=by
 funext j;change portMap f (label_R n d a b c j)=_
 unfold label_R
 rw [add_map,neg_map,mulTape_map,mulTape_map]
def lproj (d:Fin 364→A):PA:=(actualSupportD d 8 (padded (List.ofFn (D0Tape d s.raw s.q (lG4 x C s d)))) (List.ofFn (label_R x.n d (lA x C s d) (lB x C s d) (lC x C s d)))).1
lemma lproj_map (f:A→+*B)(d:Fin 364→A):portMap f (lproj x C s d)=lproj x C (mapStart f s) (f∘d):=by
 unfold lproj
 rw [support_map,List.map_ofFn,labelR_map,lA_map,lB_map,lC_map]
 have hd:portMap f∘D0Tape d s.raw s.q (lG4 x C s d)=D0Tape (f∘d) (mapStart f s).raw (mapStart f s).q (lG4 x C (mapStart f s) (f∘d)):=by
   rw [D0Tape_map,lG4_map];rfl
 have hp:portMap f∘padded (List.ofFn (D0Tape d s.raw s.q (lG4 x C s d)))=padded (List.ofFn (D0Tape (f∘d) (mapStart f s).raw (mapStart f s).q (lG4 x C (mapStart f s) (f∘d)))):=by
   funext j;rw [Function.comp_apply,padded_map,List.map_ofFn,hd]
 rw [hp]
def lroot228 (base:Fin 364→A)(j:Fin 364):A:=
 if j=228 then s.raw 228*(lproj x C s (ldp x s base)).num+s.raw 229*s.q else base j
lemma lroot228_map (f:A→+*B)(base:Fin 364→A):f∘lroot228 x C s base=lroot228 x C (mapStart f s) (f∘base):=by
 have h:=congrArg Port.num (lproj_map x C s f (ldp x s base))
 rw [ldp_map] at h
 change f (lproj x C s (ldp x s base)).num=_ at h
 funext j
 unfold lroot228 Function.comp
 split_ifs <;> simp [*,h,mapStart] <;> rfl
def lbank:Fin 364→A:=ldp x s (lroot228 x C s (lroot215 x C s (late s (fun _=>1))))
theorem lbank_map (f:A→+*B):f∘lbank x C s=lbank x C (mapStart f s):=by
 unfold lbank
 rw [ldp_map,lroot228_map,lroot215_map,map_late]
 have h:f∘(fun _:Fin 364=>(1:A))=(fun _:Fin 364=>(1:B)):=funext (fun _=>map_one f)
 rw [h]
#print axioms lG4_map
#print axioms lproj_map
#print axioms lbank_map
end
end AtlasD6LabelRootBank