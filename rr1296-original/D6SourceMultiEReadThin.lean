import D6SourceMultiActualUpperTape
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port I A
theorem genericE_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(H K3 K6 scale:PT):
 value φ d (pMul (pSub d (pMul (pMul (pConst 108) (sourcePow H 3)) K3) K6) scale)=
 (108*(value φ d H)^3*value φ d K3-value φ d K6)*value φ d scale:=by
 simp only [value_mul,value_pSub φ d hd,sourcePow_value,value_const,map_ofNat]
theorem actualUpperE_read (eps:A)(φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0){m:Nat}(q:Fin m→PT)(sg:Fin m→Bool)(wt:Fin m→Nat)
 (D:Fin 10→PT)(Ef e:Fin 9→PT)(hD:(crtTapePoly φ d D).Monic)(hD9:(crtTapePoly φ d D).natDegree=9)
 (f:Fin 34→PT)(hf:(crtTapePoly φ d f).Monic)(hn:(crtTapePoly φ d f).natDegree=33)
 (α:AdjoinRoot (crtTapePoly φ d f))(M:Matrix (Fin (crtTapePoly φ d f).natDegree) (Fin (crtTapePoly φ d f).natDegree) PT)
 (p:Fin (crtTapePoly φ d f).natDegree→PT)(g:Fin 12→PT)(hM:M.map (value φ d)=alphaMatrix (crtTapePoly φ d f) hf α):
 let F:=crtTapePoly φ d f
 let o:=multiHsw eps d hn M p g
 let K3:=genericRawK d f hn M p g 2
 let K6:=genericRawK d f hn M p (multiXBank eps) 5
 let E:=pMul (pSub d (pMul (pMul (pConst 108) (sourcePow o.1 3)) K3) K6) (actualMultiScale q sg wt)
 value φ d E=(108*(obs F hf α (value φ d∘p) 1)^3*powerdiff F hf α (value φ d∘p) (mk F (crtTapePoly φ d g)) 2-
  powerdiff F hf α (value φ d∘p) (mk F (C (φ eps)+C 18*X)) 5)*(∏i,(value φ d (q i)^9*(if sg i then (-1:K) else 1))^wt i):=by
 dsimp only
 have hh:=multiHsw_reads eps φ d hd _ hf hn α M p g hM
 have hk3:=genericRawK_value φ d hd D Ef e hD hD9 f hf hn α M p hM g (by decide:11<33) 2
 have hk6:=genericRawK_value φ d hd D Ef e hD hD9 f hf hn α M p hM (multiXBank eps) (by decide:1<33) 5
 rw [multiXPoly φ d eps] at hk6
 rw [genericE_read φ d hd,hh.1,hk3,hk6,actualMultiScale_read]
#print axioms actualUpperE_read
end AtlasD6SourceMultiCRT
