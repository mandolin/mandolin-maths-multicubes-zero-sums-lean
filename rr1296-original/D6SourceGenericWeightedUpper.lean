import D6SourceGenericUpperIdentity
import D6SourceGeneralLabelLowerPhase
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6SourceExactAudit AtlasD6Tag1Ungarded AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6ActualFinalPoly AtlasD6WeightedUpper AtlasD6PhaseUpper AtlasD6UpperPhysicalMap AtlasD6ActualIntOutput
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6PhysicalActualELiteral GammaActualAllFixedNat
noncomputable section
def outWeightedDirect {A:Type*}[CommRing A](d raw:Fin 364→A)(P:PhysicalUpper A)(w:Nat):A×A×A×A×A:=
 outDirect d raw ⟨pPow P.N w,P.H,P.S,P.Z,P.E⟩
lemma outWeightedDirect_eq {A:Type*}[CommRing A][Nontrivial A](d raw:Fin 364→A)(P:PhysicalUpper A)(w:Nat):
 outWeightedDirect d raw P w=tag1Normal raw (weightedClear d (readUnaltered P.N) (readUnaltered P.H) (readUnaltered P.S) (readUnaltered P.Z) (readUnaltered P.E) w):=by
 rw [weightedClear_eq]
 rfl
lemma outWeightedDirect_map {A B:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B](f:A→+*B)(d raw:Fin 364→A)(P:PhysicalUpper A)(w:Nat):
 tupleMap f (outWeightedDirect d raw P w)=outWeightedDirect (f∘d) (f∘raw) (upperMap f P) w:=by
 unfold outWeightedDirect
 rw [outDirect_map]
 unfold upperMap
 have h:=AtlasD6PortMap.pow_map f P.N w
 change outDirect (f∘d) (f∘raw) ⟨portMap f (pPow P.N w),portMap f P.H,portMap f P.S,portMap f P.Z,portMap f P.E⟩=_
 rw [h]
attribute [local irreducible] bankPoly sourcePhysicalSameChartUpper sourceUpperDirect tag1Clear tag1Normal
theorem genericWeightedUpper_guarded {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(d raw:Fin 364→ℚ)(q:ℚ)(negate sg:Bool)(k:Nat)(D:Fin 10→Port (Fin 364) ℚ)(Y E:Fin 9→Port (Fin 364) ℚ)
 (hd:∀j,φ (d j)≠0)(h274:d 274=ctrEta raw+ctrXi raw*q)
 (hD:(bankPoly φ d D).Monic)(hD9:(bankPoly φ d D).natDegree=9)
 (hY:((bankPoly φ d Y)^3-GammaActualUpperPE.Pe (intPhase negate:K))%ₘ(bankPoly φ d D)=C (φ q)*bankPoly φ d E):
 defect (outWeightedDirect d raw (sourceUpperDirect negate sg k d raw q D Y E) (k+1))=0:=by
 let P:=sourcePhysicalSameChartUpper negate sg k φ d raw hd q D Y E hD hD9
 have he:(intPhase negate:K)^6=1:=by cases negate <;> norm_num [intPhase]
 have hs:(if sg then (-1:K) else 1)^2=1:=by cases sg <;> norm_num
 have hb:=weighted_certified_same_bank_upper (if sg then (-1:K) else 1) k hs φ d raw hd q (intPhase negate:K) he (bankPoly φ d D) (bankPoly φ d Y) (bankPoly φ d E) hD hD9 h274 hY
 have hr:=sourcePhysicalSameChartUpper_reads negate sg k φ d raw hd q D Y E hD hD9
 have hh:4*(readPhysicalUpper φ d P).Z^3-(readPhysicalUpper φ d P).S^6+(readPhysicalUpper φ d P).H^6=(readPhysicalUpper φ d P).N^(k+1)*(readPhysicalUpper φ d P).E:=by
   dsimp only [P]
   rw [hr]
   exact hb
 have hq':defect (outWeightedDirect d raw P (k+1))=0:=by
   rw [outWeightedDirect_eq]
   exact sub_eq_zero.mpr (weightedClearNormal φ (RingHom.injective φ) d raw hd (readUnaltered P.N) (readUnaltered P.H) (readUnaltered P.S) (readUnaltered P.Z) (readUnaltered P.E) (k+1) hh).2
 have hP:P=sourceUpperDirect negate sg k d raw q D Y E:=sourceUpper_same negate sg k φ d raw hd q D Y E hD hD9
 rw [hP] at hq'
 exact hq'
#print axioms outWeightedDirect_eq
#print axioms outWeightedDirect_map
#print axioms genericWeightedUpper_guarded
end
end AtlasD6SourceCell