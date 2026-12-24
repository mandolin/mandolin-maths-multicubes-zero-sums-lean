import D6SourceMixedActualAllRaw
import D6SourceZeroEarlyActualBankDummy
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6ActualNeutral AtlasD6FinalNormalMap AtlasD6Tag1Ungarded
open GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff GammaActualFixedStartJoined D6FormalActualPorts RR1296D4B2GeneralLabelBasisColumns
noncomputable section
def gamma364Raw (zero:Bool)(v:Fin 364→ℤ):MultiRaw 1→ℤ:=
 Sum.elim (fun p=>let j:=p.2; if j.val<263 ∧ (zero=false ∨ j.val<137 ∨ 143≤j.val) then v j else neutral j)
 (fun k=>v ⟨263+k.val,by have:=k.isLt;omega⟩)
def actualGamma364 (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)(v:Fin 364→ℤ):ℤ×ℤ×ℤ×ℤ×ℤ:=
 mixedOutActualZ (fun _=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>0) (gamma364Raw zero v)
theorem gamma364Raw_active (z:Bool)(v:Fin 364→ℤ)(j:Fin 364)(h:j.val<263 ∧ (z=false ∨ j.val<137 ∨ 143≤j.val)):
 localRawRead (gamma364Raw z v) 0 j=v j:=by simp [gamma364Raw,localRawRead,h]
theorem gamma364Raw_skip (v:Fin 364→ℤ)(j:Fin 364)(h:137≤j.val ∧ j.val<143):
 localRawRead (gamma364Raw true v) 0 j=neutral j:=by
 simp [gamma364Raw,localRawRead,show ¬j.val<137 by omega,show ¬143≤j.val by omega]
theorem gamma364Raw_upper (z:Bool)(v:Fin 364→ℤ)(k:Fin 101):
 gamma364Raw z v (Sum.inr k)=v ⟨263+k.val,by have:=k.isLt;omega⟩:=rfl
theorem actualGamma364_valid {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (zero:Bool)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
 (basis:zero=false→∀a b:K,(a=U∨a=U*W∨a=U*W^2)→(b=I∨b= -I)→∀k,OldRows a b x (generalAB (labelRank x)) (fun j=>fixedEval a b (generalBasis (labelRank x) T) j k))
 (v:Fin 364→ℤ):defect (actualGamma364 zero x T L v)=0:=by
 unfold actualGamma364
 apply (mixedOutActualZ_integer_and_valid φ U I W hu hi hw hw' (0:Fin 1) (fun _=>zero) (fun _=>x) (fun _=>T) (fun _=>L) false (fun _=>false) (fun _=>0) ?_ (gamma364Raw zero v)).2
 intro i r hq hd hz a b ha hb
 exact general_oldRows_from_basis_columns x T a b
  (value φ (ldActual x T L r)∘labelAA (labelStartQ r) x T L (ldActual x T L r)) (basis hz a b ha hb)
#print axioms gamma364Raw_skip
#print axioms actualGamma364_valid
end
end AtlasD6SourceMultiCRT
