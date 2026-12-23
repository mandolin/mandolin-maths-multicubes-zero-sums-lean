import D6LabelDegree
import D6LabelHNMaps
import D6CleanUniversalBank
set_option linter.all false
namespace AtlasD6LabelRootSupport
open AtlasD6G4Map AtlasD6H0Map AtlasD6PolyBankLow AtlasD6StartupErrorPorts AtlasD6UniversalStart AtlasD6PortMap AtlasD6PortOpsMap AtlasD6SupportBankMap AtlasD6LiftMap AtlasD6KxMap AtlasD6LabelHNMaps AtlasD6GenericLabelHN
open D6Tag1PhysicalOrchestration D6PhysicalH0Exact D6ActualVmat D6PhysicalQuotient D6FormalActualPorts D6LiteralTapes D6Tag1ActualUpperPorts D6PhysicalActualELiteral D6LiteralAdjMV D6Tag1FixedDV GammaActualAllFixedNat
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B]
local notation "PA" => Port (Fin 364) A
noncomputable section
variable (x:Tag)(s:Start A)
def lu (d:Fin 364→A):PA:=actual_u_from_lower d s.raw s.q s.b s.bU
def li (d:Fin 364→A):PA:=actual_i_from_lower d s.raw s.q s.b s.bI
def leu (d:Fin 364→A):PA:=euPort d s.raw s.q s.b s.bU s.eU
def lei (d:Fin 364→A):PA:=eiPort d s.raw s.q s.b s.bI s.eI
def lh0 (d:Fin 364→A):Fin (x.dH+1)→PA:=
 fun j=>kxVal d (lu s d) (li s d) (pConst s.q) (labelH x d (lu s d) (li s d) (pConst s.q) (leu s d) (lei s d) j.val)
def lh1 (d:Fin 364→A):=removeH d (lh0 x s d) (dX s d 0)
def lh2 (d:Fin 364→A):=removeH d (lh1 x s d) (dX s d 1)
def lh3 (d:Fin 364→A):=removeH d (lh2 x s d) (dX s d 2)
lemma lu_map (f:A→+*B)(d:Fin 364→A):portMap f (lu s d)=lu (mapStart f s) (f∘d):=by simp only [lu,startup_u_map,mapStart]
lemma li_map (f:A→+*B)(d:Fin 364→A):portMap f (li s d)=li (mapStart f s) (f∘d):=by simp only [li,startup_i_map,mapStart]
lemma eu_mapL (f:A→+*B)(d:Fin 364→A):portMap f (leu s d)=leu (mapStart f s) (f∘d):=by simp only [leu,eu_map,mapStart]
lemma ei_mapL (f:A→+*B)(d:Fin 364→A):portMap f (lei s d)=lei (mapStart f s) (f∘d):=by simp only [lei,ei_map,mapStart]
lemma lh0_map (f:A→+*B)(d:Fin 364→A):portMap f∘lh0 x s d=lh0 x (mapStart f s) (f∘d):=by
 funext j
 change portMap f (kxVal d (lu s d) (li s d) (pConst s.q) (labelH x d (lu s d) (li s d) (pConst s.q) (leu s d) (lei s d) j.val))=_
 rw [kxval_map,lu_map,li_map,const_map]
 have h:=congrFun (labelH_map x f d (lu s d) (li s d) (pConst s.q) (leu s d) (lei s d)) j.val
 simp only [Function.comp_apply,lu_map,li_map,const_map,eu_mapL,ei_mapL] at h
 rw [h]
 rfl
lemma lh1_map (f:A→+*B)(d:Fin 364→A):portMap f∘lh1 x s d=lh1 x (mapStart f s) (f∘d):=by
 funext k
 have H:=removeH_map (n:=3) f d (lh0 x s d) (dX s d 0) k
 have HD:(portMap f∘dX s d 0:Fin 4→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 0:=map_dX s f d 0
 rw [lh0_map,HD] at H
 exact H
lemma lh2_map (f:A→+*B)(d:Fin 364→A):portMap f∘lh2 x s d=lh2 x (mapStart f s) (f∘d):=by
 funext k
 have H:=removeH_map (n:=3) f d (lh1 x s d) (dX s d 1) k
 have HD:(portMap f∘dX s d 1:Fin 4→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 1:=map_dX s f d 1
 rw [lh1_map,HD] at H
 exact H
lemma lh3_map (f:A→+*B)(d:Fin 364→A):portMap f∘lh3 x s d=lh3 x (mapStart f s) (f∘d):=by
 funext k
 have H:=removeH_map (n:=6) f d (lh2 x s d) (dX s d 2) k
 have HD:(portMap f∘dX s d 2:Fin 7→Port (Fin 364) B)=dX (mapStart f s) (f∘d) 2:=map_dX s f d 2
 rw [lh2_map,HD] at H
 exact H
def lsupport (j:Fin 4)(d:Fin 364→A):PA:=
 ![(actualSupportD d 2 (padded (List.ofFn (dX s d 0))) (List.ofFn (lh0 x s d))).1,
   (actualSupportD d 2 (padded (List.ofFn (dX s d 1))) (List.ofFn (lh1 x s d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dX s d 2))) (List.ofFn (lh2 x s d))).1,
   (actualSupportD d 5 (padded (List.ofFn (dX s d 3))) (List.ofFn (lh3 x s d))).1] j
lemma lsupport_map (f:A→+*B)(d:Fin 364→A)(j:Fin 4):portMap f (lsupport x s j d)=lsupport x (mapStart f s) j (f∘d):=by
 fin_cases j
 · change portMap f (actualSupportD d 2 (padded (List.ofFn (dX s d 0))) (List.ofFn (lh0 x s d))).1=_
   rw [support_map,List.map_ofFn,map_pad,lh0_map];rfl
 · change portMap f (actualSupportD d 2 (padded (List.ofFn (dX s d 1))) (List.ofFn (lh1 x s d))).1=_
   rw [support_map,List.map_ofFn,map_pad,lh1_map];rfl
 · change portMap f (actualSupportD d 5 (padded (List.ofFn (dX s d 2))) (List.ofFn (lh2 x s d))).1=_
   rw [support_map,List.map_ofFn,map_pad,lh2_map];rfl
 · change portMap f (actualSupportD d 5 (padded (List.ofFn (dX s d 3))) (List.ofFn (lh3 x s d))).1=_
   rw [support_map,List.map_ofFn,map_pad,lh3_map];rfl
def lsupportBank (base:Fin 364→A)(j:Fin 364):A:=
 if j=207 then s.raw 207*(lsupport x s 0 (dbank s base)).num+s.raw 208*s.q else
 if j=209 then s.raw 209*(lsupport x s 1 (dbank s base)).num+s.raw 210*s.q else
 if j=211 then s.raw 211*(lsupport x s 2 (dbank s base)).num+s.raw 212*s.q else
 if j=213 then s.raw 213*(lsupport x s 3 (dbank s base)).num+s.raw 214*s.q else base j
theorem lsupportBank_map (f:A→+*B)(base:Fin 364→A):f∘lsupportBank x s base=lsupportBank x (mapStart f s) (f∘base):=by
 have hs (j:Fin 4):f (lsupport x s j (dbank s base)).num=(lsupport x (mapStart f s) j (dbank (mapStart f s) (f∘base))).num:=by
   have h:=congrArg Port.num (lsupport_map x s f (dbank s base) j)
   rw [map_dbank] at h
   exact h
 funext j
 unfold lsupportBank Function.comp
 split_ifs <;> simp [*,hs,mapStart] <;> rfl
def ldp (base:Fin 364→A):Fin 364→A:=dbank s (lsupportBank x s base)
theorem ldp_map (f:A→+*B)(base:Fin 364→A):f∘ldp x s base=ldp x (mapStart f s) (f∘base):=by
 unfold ldp
 rw [map_dbank,lsupportBank_map]
#print axioms lsupport_map
#print axioms ldp_map
end
end AtlasD6LabelRootSupport