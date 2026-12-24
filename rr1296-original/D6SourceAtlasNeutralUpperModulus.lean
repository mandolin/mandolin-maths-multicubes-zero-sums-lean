import D6SourceAtlasNeutralSlotDet
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualCRT
open AtlasD6FinalNormalMap
variable {I K:Type*}[Fintype I][DecidableEq I][Field K][CharZero K]
local notation "PA" => Port I ℚ
theorem actualMultiOut_n1 (d:I→ℚ)(raw:Fin 4→ℚ)(o:ActualMultiPhysical I ℚ 1)
 (h:(o.N 0).num=1):
 (actualMultiOut d raw (fun _=>1) o).1=1:=by
 simp [actualMultiOut,actualNormalize,GammaActualRawAST.clearData,multiReadUnaltered,h]
theorem commonUpper_neutral_modulus (φ:ℚ→+*K)(eps:ℚ)(d:I→ℚ)(hd:∀i,d i=1)
 (rawPhi:Fin 33→ℚ)(q:Fin 1→ℚ)(hq:q 0=1)(j:Fin 1→I)(η ξ:Fin 1→ℚ)
 (D:Fin 1→Fin 10→PA)(Y E:Fin 1→Fin 9→PA)
 (raw:Fin 11→ℚ)(tail:Fin 9→PA)(P:Fin 7→PA)
 (α0:Fin 1→Fin 33→PA)(aTail:Fin 1→Fin 9→PA)(rawNorm:Fin 4→ℚ)
 (hp:crtTapePoly φ d P=GammaActualUpperPE.Pe (φ eps))
 (hr:∀i,d (j i)=η i*qOut q i+ξ i*q i)
 (hm:∀i,(crtTapePoly φ d (D i)).Monic)(hn:∀i,(crtTapePoly φ d (D i)).natDegree=9)
 (hy:∀i,((crtTapePoly φ d (Y i))^3-crtTapePoly φ d P)%ₘcrtTapePoly φ d (D i)=C (φ (q i))*crtTapePoly φ d (E i))
 (hα0:crtTapePoly φ d (α0 0)=1)(hTail:crtTapePoly φ d (aTail 0)=1):
 let o:=actualCommonUpperDirect eps (fun _=>false) (fun _=>1) d rawPhi q j η ξ D Y E raw tail P α0 aTail
 (actualMultiOut d rawNorm (fun _=>1) o).1=1:=by
 dsimp only
 let G:=actualCommonG d q j η ξ D Y (crtG0 raw) tail
 let W:=actualCommonW d q j η ξ D Y (crtG0 raw) tail
 let F:=sourceF d G P
 let Ef:=fun i=>sourceEf d (q i) (D i) (Y i) (W i) (E i)
 let α:=fun i=>sourceAlpha d (q i) (D i) (α0 i) (aTail i)
 have hd':∀i,φ (d i)≠0:=by intro i;rw [hd,map_one];exact one_ne_zero
 have hf:=sourceF_monic φ d hd' q j η ξ D Y raw tail P (φ eps) hp
 have hEf:=sourceMultiF_rem φ d hd' q j η ξ hr D Y E (crtG0 raw) tail P hm hn 0 (hy 0)
 change crtTapePoly φ d F%ₘcrtTapePoly φ d (D 0)=C (φ (q 0))*crtTapePoly φ d (Ef 0) at hEf
 rw [hq,map_one,C_1,one_mul] at hEf
 have hα:crtTapePoly φ d (α 0)=1:=by
   unfold α
   rw [sourceAlpha_read φ d hd' _ _ _ _ (hm 0) (hn 0),hα0,hTail,hq,map_one,C_1,one_mul]
   have he:(1:K[X])%ₘcrtTapePoly φ d (D 0)=1:=by
     apply (modByMonic_eq_self_iff (hm 0)).2
     rw [degree_eq_natDegree (hm 0).ne_zero,hn 0]
     simp
   rw [he,sub_self,zero_add]
 have hN:=actual_generic_slot_neutral_num φ d hd (D 0) F (Ef 0) (α 0) (aTail 0) (hm 0) (hn 0) hf.monic hf.natDegree_eq hEf hα hTail
 apply actualMultiOut_n1
 change (pMul (genericSignPort false) (genericPhysicalSlotN d (D 0) F (Ef 0) (α 0) (aTail 0))).num=1
 simp [genericSignPort,pMul,pConst,hN]
#print axioms commonUpper_neutral_modulus
end AtlasD6SourceMultiCRT
