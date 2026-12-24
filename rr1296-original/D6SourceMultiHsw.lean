import D6SourceMultiRawK
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PT" => Port I A
def multiXBank (eps:A):Fin 2→PT:=![pConst eps,pConst 18]
theorem multiXPoly (φ:A→+*K)(d:I→A)(eps:A):
 crtTapePoly φ d (multiXBank eps)=C (φ eps)+C 18*X:=by
 simp [crtTapePoly,D6LiteralTapes.polyOf,multiXBank,Fin.sum_univ_succ,value_const,map_ofNat] <;> ring
noncomputable def multiHsw (eps:A)(d:I→A){n:Nat}(hn:n=33)(M:Matrix (Fin n) (Fin n) PT)(p:Fin n→PT)(g:Fin 12→PT):PT×PT×PT:=
 let v:=upperAdjRow d M p
 (v ⟨0,by omega⟩,sourceDot d v (genericShortReadTape (multiXBank eps) n),sourceDot d v (genericShortReadTape g n))
theorem multiHsw_reads (eps:A)(φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)
 (f:K[X])(hf:f.Monic)(hn:f.natDegree=33)(α:AdjoinRoot f)
 (M:Matrix (Fin f.natDegree) (Fin f.natDegree) PT)(p:Fin f.natDegree→PT)(g:Fin 12→PT)
 (hM:M.map (value φ d)=alphaMatrix f hf α):
 let v:=multiHsw eps d hn M p g
 value φ d v.1=obs f hf α (value φ d∘p) 1 ∧
 value φ d v.2.1=obs f hf α (value φ d∘p) (mk f (C (φ eps)+C 18*X)) ∧
 value φ d v.2.2=obs f hf α (value φ d∘p) (mk f (crtTapePoly φ d g)):=by
 refine ⟨actual_H_from_v0 φ d hd f hf (by omega) α M p ⟨0,by omega⟩ hM (true_repr_one f hf hn),?_,?_⟩
 · have h:=genericDirectShortRead φ d hd f hf hn α M p hM (multiXBank eps) (by decide:1<33)
   rw [multiXPoly φ d eps] at h
   exact h
 · exact genericDirectShortRead φ d hd f hf hn α M p hM g (by decide:11<33)
#print axioms multiHsw_reads
end AtlasD6SourceMultiCRT