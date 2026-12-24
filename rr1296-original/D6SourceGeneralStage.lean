import D6SourceGeneralNormLength
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortMap D6FormalActualPorts
variable {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][DecidableEq A][DecidableEq B]
local notation "C0" => Cell (Fin 364) A
local notation "PA" => Port (Fin 364) A
local notation "KP" => SourceKx (Fin 364) A
def sourceGeneralHcoeff (exp:Fin 9→Nat)(d:Fin 364→A)(u i q eu ei:C0)(j:Nat):KP:=
 (atOrZero (sourceHGeneral d u i q eu ei exp) j).asKx
def sourceGeneralNcoeff (r:Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PA)(j:Nat):KP:=
 (atOrZero (sourceNormGeneral r T d u i q eu ei a) j).asKx
def sourceGeneralDV (m r:Nat)(exp:Fin 9→Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PA)(j:Nat):KP:=
 sourceKxDV d u i q eu ei (sourceGeneralHcoeff exp d u i q eu ei) (sourceGeneralNcoeff r T d u i q eu ei a) m 28 j
def sourceGeneralStartupH (m:Nat)(exp:Fin 9→Nat)(d:Fin 364→A)(u i q eu ei:C0)(j:Fin (m+1)):PA:=
 readKxPort d u i q (sourceGeneralHcoeff exp d u i q eu ei j.val)
def sourceGeneralStartupG (m r:Nat)(exp:Fin 9→Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PA)(j:Fin 28):PA:=
 readKxPort d u i q (sourceGeneralDV m r exp T d u i q eu ei a (m+j.val))
def sourceGeneralStartupE (m r:Nat)(exp:Fin 9→Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PA)(j:Fin (3*r+10)):PA:=
 if j.val<m then toPort (sourceGeneralDV m r exp T d u i q eu ei a j.val).e else
 if j.val<m+28 then pConst 0 else toPort (sourceGeneralNcoeff r T d u i q eu ei a j.val).e
def sourceGeneralStage (m r:Nat)(exp:Fin 9→Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PA):D6Tag1PhysicalOrchestration.Stage A (m+1) 28 (3*r+10):=
 ⟨sourceGeneralStartupH m exp d u i q eu ei,sourceGeneralStartupG m r exp T d u i q eu ei a,sourceGeneralStartupE m r exp T d u i q eu ei a⟩
theorem sourceHGeneral_grounded (S:Subring A)(exp:Fin 9→Nat)(d:Fin 364→A)(u i q eu ei:C0):AllGrounded S (sourceHGeneral d u i q eu ei exp):=by
 unfold sourceHGeneral
 apply sourceHFold_grounded
 intro x hx; simp at hx; subst x; exact cubKx_grounded S _ _ _
attribute [local irreducible] sourceHGeneral sourceNormGeneral
lemma sourceGeneralHcoeff_grounded (S:Subring A)(exp:Fin 9→Nat)(d:Fin 364→A)(u i q eu ei:C0)(j:Nat):
 GroundedKx S (sourceGeneralHcoeff exp d u i q eu ei j):=by
 unfold sourceGeneralHcoeff
 exact asKx_grounded S _ (atOrZero_grounded S _ (sourceHGeneral_grounded S exp d u i q eu ei) j)
lemma sourceGeneralNcoeff_grounded (S:Subring A)(r:Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PA)(j:Nat):
 GroundedKx S (sourceGeneralNcoeff r T d u i q eu ei a j):=by
 unfold sourceGeneralNcoeff
 exact asKx_grounded S _ (atOrZero_grounded S _ (sourceNormGeneral_grounded S r T d u i q eu ei a) j)
lemma sourceGeneralDV_grounded (S:Subring A)(m r:Nat)(exp:Fin 9→Nat)(T:LabelBasis r)(d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PA)(j:Nat):
 GroundedKx S (sourceGeneralDV m r exp T d u i q eu ei a j):=
 sourceDV_grounded S d u i q eu ei _ _ (sourceGeneralHcoeff_grounded S exp d u i q eu ei) (sourceGeneralNcoeff_grounded S r T d u i q eu ei a) m 28 j
theorem sourceGeneralStage_tag1 (d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PA):
 sourceGeneralStage 6 8 tag1Exp D6Tag1ActualBasis.B d u i q eu ei a=sourceStartupStage d u i q eu ei a:=by
 have h:sourceGeneralHcoeff tag1Exp d u i q eu ei=sourceHcoeff d u i q eu ei:=by
   funext j
   unfold sourceGeneralHcoeff sourceHcoeff
   rw [sourceHGeneral_tag1]
 have n:sourceGeneralNcoeff 8 D6Tag1ActualBasis.B d u i q eu ei a=sourceNcoeff d u i q eu ei a:=by
   funext j
   unfold sourceGeneralNcoeff sourceNcoeff
   rw [sourceNormGeneral_tag1]
 have dvh:sourceGeneralDV 6 8 tag1Exp D6Tag1ActualBasis.B d u i q eu ei a=sourceStartupDV d u i q eu ei a:=by
   unfold sourceGeneralDV sourceStartupDV
   rw [h,n]
 have hH:sourceGeneralStartupH 6 tag1Exp d u i q eu ei=sourceStartupH d u i q eu ei:=by
   funext j
   unfold sourceGeneralStartupH sourceStartupH
   rw [h]
 have hG:sourceGeneralStartupG 6 8 tag1Exp D6Tag1ActualBasis.B d u i q eu ei a=sourceStartupG d u i q eu ei a:=by
   funext j
   unfold sourceGeneralStartupG sourceStartupG
   rw [dvh]
 have hE:sourceGeneralStartupE 6 8 tag1Exp D6Tag1ActualBasis.B d u i q eu ei a=sourceStartupE d u i q eu ei a:=by
   funext j
   unfold sourceGeneralStartupE sourceStartupE D6Tag1ActualUpperPorts.literalStartupErr34 D6Tag1ActualUpperPorts.bankTape
   by_cases hj:j.val<6
   · simp only [hj,if_true,dif_pos,dvh]
   · have h:j.val<6+28:=j.isLt
     simp [hj,h]
 unfold sourceGeneralStage sourceStartupStage
 rw [hH,hG,hE]
#print axioms sourceGeneralStage_tag1
end AtlasD6SourceCell
