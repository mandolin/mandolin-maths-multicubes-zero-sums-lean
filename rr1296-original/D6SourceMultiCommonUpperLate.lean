import D6SourceMultiCommonUpperClear
import D6GammaTag1Late
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial D6FormalActualPorts D6Tag1ActualCRT D6Tag1InputBridge AtlasD6GammaLinkFinal AtlasD6GammaRawFirst AtlasD6GammaTag1Late
variable {I K:Type*}[Fintype I][DecidableEq I][Field K][CharZero K]
local notation "PA" => Port I ℤ
theorem actualCommonUpper_late (eps:ℤ){m:Nat}(i0:Fin m)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (φ:ℤ→+*K)(hi:Function.Injective φ)(d:I→ℤ)(rawPhi:Fin 33→ℤ)(hd:∀j,φ (d j)≠0)
 (q:Fin m→ℤ)(j:Fin m→I)(η ξ:Fin m→ℤ)(D:Fin m→Fin 10→PA)(Y E:Fin m→Fin 9→PA)
 (raw:Fin 11→ℤ)(tail:Fin 9→PA)(P:Fin 7→PA)(α0:Fin m→Fin 33→PA)(aTail:Fin m→Fin 9→PA)(rawNorm:Fin 4→ℤ)
 (hp:crtTapePoly φ d P=GammaActualUpperPE.Pe (φ eps))
 (hr:∀i,d (j i)=η i*qOut q i+ξ i*q i)
 (hm:∀i,(crtTapePoly φ d (D i)).Monic)(hn:∀i,(crtTapePoly φ d (D i)).natDegree=9)
 (hy:∀i,((crtTapePoly φ d (Y i))^3-crtTapePoly φ d P)%ₘcrtTapePoly φ d (D i)=C (φ (q i))*crtTapePoly φ d (E i))
 (heps:(φ eps)^6=1)(p:Fin 19→ℤ):
 let o:=actualCommonUpper eps sg wt φ d rawPhi hd q j η ξ D Y E raw tail P α0 aTail hp
 let v:=actualNormalize rawNorm (GammaActualRawAST.clearData d (fun i=>multiReadUnaltered (o.N i)) wt
    (multiReadUnaltered o.H) (multiReadUnaltered o.S) (multiReadUnaltered o.Z) (multiReadUnaltered o.E))
 sumCube (late19 v p)=0:=by
 have h:=(actualCommonUpper_clear eps i0 sg wt φ hi d rawPhi hd q j η ξ D Y E raw tail P α0 aTail rawNorm hp hr hm hn hy heps).2
 unfold late19
 apply gamma_link_int
 simpa [one_mul,mul_comm] using h
#print axioms actualCommonUpper_late
end AtlasD6SourceMultiCRT
