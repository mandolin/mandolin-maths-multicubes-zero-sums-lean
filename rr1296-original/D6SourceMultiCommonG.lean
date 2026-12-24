import D6SourceMultiSharedInv
import D6CleanPortOpsMap
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6MultiUpper D6FormalActualPorts D6LiteralTapes D6LiteralAdjMV Polynomial AdjoinRoot
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port I A
noncomputable def crtTapePoly (φ:A→+*K)(d:I→A){n:Nat}(t:Fin n→PA):K[X]:=polyOf (value φ d∘t)
def crtG0 (raw:Fin 11→A)(j:Fin 12):PA:=if h:j.val<11 then pConst (raw ⟨j.val,h⟩) else pConst 1
def crtTotalQ {m:Nat}(q:Fin m→A):A:=∏i,q i
def crtQij {m:Nat}(q:Fin m→A)(i j:Fin m):A:=∏k∈(Finset.univ.erase j).erase i,q k
def crtSum {m:Nat}(d:I→A)(p:Fin m→PA):PA:=(List.ofFn p).foldl (pAdd d) (pConst 0)
lemma crtSum_read (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0){m:Nat}(p:Fin m→PA):
 value φ d (crtSum d p)=∑i,value φ d (p i):=by
 rw [crtSum,fold_left_value φ d hd,value_const,map_zero,zero_add,List.map_ofFn,List.sum_ofFn]
 rfl
def sourceCommonG (d:I→A){m:Nat}(q:Fin m→A)(h:Fin m→PA)(c:Fin m→Fin 9→PA)(g0:Fin 12→PA)(tail:Fin 9→PA)(j:Fin 12):PA:=
 if hj:j.val<9 then pAdd d (g0 j) (pAdd d (crtSum d (fun i=>pMul (c i ⟨j.val,hj⟩) (pMul (h i) (pConst (qOut q i))))) (pMul (tail ⟨j.val,hj⟩) (pConst (crtTotalQ q)))) else g0 j
theorem sourceCommonG_read (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0){m:Nat}(q:Fin m→A)(h:Fin m→PA)(c:Fin m→Fin 9→PA)(g0:Fin 12→PA)(tail:Fin 9→PA):
 crtTapePoly φ d (sourceCommonG d q h c g0 tail)=commonG (φ∘q) (value φ d∘h) (fun i=>crtTapePoly φ d (c i)) (crtTapePoly φ d g0) (crtTapePoly φ d tail):=by
 ext j
 unfold crtTapePoly commonG Qi
 simp only [finsetSum_coeff,polyOf_coeff,coeff_add,coeff_sum,coeff_mul_C,coeff_C_mul,Function.comp_apply]
 rcases lt_or_ge j 9 with hj|hj
 · have hj':j<12:=by omega
   simp only [hj,hj',dif_pos,sourceCommonG,value_add φ d _ _ hd,crtSum_read φ d hd,value_mul,value_const,map_prod,crtTotalQ,qOut]
   simp [add_assoc,mul_assoc,mul_comm,mul_left_comm]
 · have h0:¬j<9:=by omega
   by_cases h12:j<12
   · simp [h0,h12,sourceCommonG]
   · simp [h0,h12]
#print axioms sourceCommonG_read
end AtlasD6SourceMultiCRT