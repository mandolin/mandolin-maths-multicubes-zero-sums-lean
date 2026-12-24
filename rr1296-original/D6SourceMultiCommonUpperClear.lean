import D6SourceMultiCommonUpperIdentity
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial D6FormalActualPorts D6Tag1ActualCRT D6Tag1InputBridge
variable {I A K:Type*}[Fintype I][DecidableEq I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port I A
def multiReadUnaltered (p:PA):GammaActualRawAST.Port I A:=⟨p.num,p.den⟩
theorem adopt_multiReadUnaltered (p:PA):adopt (multiReadUnaltered p)=p:=rfl
attribute [local irreducible] actualCommonUpper actualNormalize GammaActualRawAST.clearData
theorem actualCommonUpper_clear (eps:A){m:Nat}(i0:Fin m)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (φ:A→+*K)(hi:Function.Injective φ)(d:I→A)(rawPhi:Fin 33→A)(hd:∀j,φ (d j)≠0)
 (q:Fin m→A)(j:Fin m→I)(η ξ:Fin m→A)(D:Fin m→Fin 10→PA)(Y E:Fin m→Fin 9→PA)
 (raw:Fin 11→A)(tail:Fin 9→PA)(P:Fin 7→PA)(α0:Fin m→Fin 33→PA)(aTail:Fin m→Fin 9→PA)(rawNorm:Fin 4→A)
 (hp:crtTapePoly φ d P=GammaActualUpperPE.Pe (φ eps))
 (hr:∀i,d (j i)=η i*qOut q i+ξ i*q i)
 (hm:∀i,(crtTapePoly φ d (D i)).Monic)(hn:∀i,(crtTapePoly φ d (D i)).natDegree=9)
 (hy:∀i,((crtTapePoly φ d (Y i))^3-crtTapePoly φ d P)%ₘcrtTapePoly φ d (D i)=C (φ (q i))*crtTapePoly φ d (E i))
 (heps:(φ eps)^6=1):
 let o:=actualCommonUpper eps sg wt φ d rawPhi hd q j η ξ D Y E raw tail P α0 aTail hp
 let v:=actualNormalize rawNorm (GammaActualRawAST.clearData d (fun i=>multiReadUnaltered (o.N i)) wt
    (multiReadUnaltered o.H) (multiReadUnaltered o.S) (multiReadUnaltered o.Z) (multiReadUnaltered o.E))
 v.1=(∏i,(o.N i).num^wt i) ∧ 4*v.2.2.2.1^3-v.2.2.1^6+v.2.1^6=v.1*v.2.2.2.2:=by
 let o:=actualCommonUpper eps sg wt φ d rawPhi hd q j η ξ D Y E raw tail P α0 aTail hp
 apply actualAggregateNormalize φ hi d rawNorm hd (fun i=>multiReadUnaltered (o.N i)) wt (multiReadUnaltered o.H) (multiReadUnaltered o.S) (multiReadUnaltered o.Z) (multiReadUnaltered o.E)
 simp only [adopt_multiReadUnaltered]
 exact actualCommonUpper_identity eps i0 sg wt φ d rawPhi hd q j η ξ D Y E raw tail P α0 aTail hp hr hm hn hy heps
#print axioms actualCommonUpper_clear
end AtlasD6SourceMultiCRT
