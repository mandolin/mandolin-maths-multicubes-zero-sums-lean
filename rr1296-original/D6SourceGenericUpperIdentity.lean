import D6SourceUnguarded
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6SourceExactAudit AtlasD6Tag1Ungarded AtlasD6PortMap AtlasD6FinalNormalMap AtlasD6ActualFinalPoly AtlasD6WeightedUpper AtlasD6PhaseUpper
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6PhysicalActualELiteral GammaActualAllFixedNat
noncomputable section
attribute [local irreducible] bankPoly sourcePhysicalSameChartUpper sourceUpperDirect tag1Clear tag1Normal
theorem genericUpper_guarded_from_lower {K:Type*}[Field K][CharZero K](φ:ℚ→+*K)(d raw:Fin 364→ℚ)(q:ℚ)(D:Fin 10→Port (Fin 364) ℚ)(Y E:Fin 9→Port (Fin 364) ℚ)
 (hd:∀j,φ (d j)≠0)
 (h274:d 274=ctrEta raw+ctrXi raw*q)
 (hD:(bankPoly φ d D).Monic)(hD9:(bankPoly φ d D).natDegree=9)
 (hY:((bankPoly φ d Y)^3-GammaActualUpperPE.Pe (1:K))%ₘ(bankPoly φ d D)=C (φ q)*bankPoly φ d E):
 defect (outDirect d raw (sourceUpperDirect false false 0 d raw q D Y E))=0:=by
 let P:=sourcePhysicalSameChartUpper false false 0 φ d raw hd q D Y E hD hD9
 have hb:=weighted_certified_same_bank_upper (1:K) 0 (by simp) φ d raw hd q (1:K) (by simp) (bankPoly φ d D) (bankPoly φ d Y) (bankPoly φ d E) hD hD9 h274 hY
 have hr:=sourcePhysicalSameChartUpper_reads false false 0 φ d raw hd q D Y E hD hD9
 have hh:4*(readPhysicalUpper φ d P).Z^3-(readPhysicalUpper φ d P).S^6+(readPhysicalUpper φ d P).H^6=(readPhysicalUpper φ d P).N*(readPhysicalUpper φ d P).E:=by
   dsimp only [P]
   rw [hr]
   simpa [intPhase] using hb
 have hq':4*(outDirect d raw P).2.2.2.1^3-(outDirect d raw P).2.2.1^6+(outDirect d raw P).2.1^6=(outDirect d raw P).1*(outDirect d raw P).2.2.2.2:=(sameTag1ClearNormal φ (RingHom.injective φ) d raw hd (readUnaltered P.N) (readUnaltered P.H) (readUnaltered P.S) (readUnaltered P.Z) (readUnaltered P.E) hh).2
 have hP:P=sourceUpperDirect false false 0 d raw q D Y E:=sourceUpper_same false false 0 φ d raw hd q D Y E hD hD9
 rw [hP] at hq'
 unfold defect
 exact sub_eq_zero.mpr hq'
#print axioms genericUpper_guarded_from_lower
end
end AtlasD6SourceCell