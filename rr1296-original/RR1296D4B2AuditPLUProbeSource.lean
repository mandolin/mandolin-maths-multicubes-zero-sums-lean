import RR1296D4B2AuditPLUProbeTrace
import RR1296D4B2ActualLabelB0KernelSource
namespace RR1296D4B2AuditPLUProbeSource
open Matrix Multicubes RR1296D4B2AuditFourArithmetic RR1296D4B2AuditSourceLift RR1296D4B2AuditPLUTail RR1296D4B2AuditPLUActualStep RR1296D4B2AuditPLUTrace RR1296D4B2ActualLabelFrozenRawMatrix RR1296D4B2ActualRawPivotGood RR1296D4B2FullPhysicalSplit RR1296D4B2OldRowsFromCKernel RR1296D4B2ActualRawSourceScan RR1296D4B2ActualPivotFieldReduction RR1296D4B2ActualLabelBasisScale RR1296D4B2ActualLabelB0KernelSource
open RR1296D4B2AuditPLUProbeStep RR1296D4B2AuditPLUProbeTrace
variable {f n:Nat}
lemma factor_initial (C:Fin n→Prop)(L U:Nat→Nat→Four)(F:RawM (f:=f) (n:=n))(P:Equiv.Perm (Fin f))
 (hFact:∀r:Fin f,∀c:Fin n,C c→liftRaw (F (P r) c)=tailExp L U r.val c.val 0 f):
 TailEqProbe C L U F P.symm 0:=by
 intro r hr c hc
 have H:=hFact (P.symm r) c hc
 simpa using H
theorem actual_plu_source_scan (b:RRLabel)(C:Fin (rankWidth b)→Prop)(L U:Nat→Nat→Four)(P:Equiv.Perm (Fin (nfix b)))
 (ord:Fin (nfix b)→Fin (nfix b))(piv done:List (Fin (rankWidth b)))
 (hPlan:PLUPlan L U P.symm ord piv done)(hL:LowerUnit L (nfix b))
 (hDone:∀j∈done,C j)
 (hF:∀r:Fin (nfix b),∀c:Fin (rankWidth b),C c→liftRaw (frozenRawMatrix b (P r) c)=tailExp L U r.val c.val 0 (nfix b)):
 ∃R,FirstSourceScan (frozenRawMatrix b) R piv done ∧ SourceScan (frozenRawMatrix b) R piv done:=by
 obtain ⟨R,hS,hT,hG⟩:=plu_plan_probe_first_source C L U (frozenRawMatrix b) P.symm ord piv done hPlan hL (frozenRawMatrix_good b)
  (factor_initial C L U (frozenRawMatrix b) P hF) hDone
 exact ⟨R,hS,first_source_to_scan _ _ _ _ hS⟩
variable {K:Type*}[Field K][CharZero K]
theorem actual_plu_source_T_oldRows (u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Fin 4→K)
 (b:RRLabel)(C:Fin (rankWidth b)→Prop)(L U:Nat→Nat→Four)(P:Equiv.Perm (Fin (nfix b)))
 (ord:Fin (nfix b)→Fin (nfix b))(piv done:List (Fin (rankWidth b)))
 (hPlan:PLUPlan L U P.symm ord piv done)(hL:LowerUnit L (nfix b))
 (hDone:∀j∈done,C j)
 (hF:∀r:Fin (nfix b),∀c:Fin (rankWidth b),C c→liftRaw (frozenRawMatrix b (P r) c)=tailExp L U r.val c.val 0 (nfix b))
 (hFull:piv.length=nfix b)(S:Fin (nfix b)⊕Fin 24≃Fin (rankWidth b))
 (hs:∀k:Fin (nfix b),S (.inl k)=piv[k.val]'(by omega)):
 ∃R,FirstSourceScan (frozenRawMatrix b) R piv done ∧
 (∀c:Fin 24,GammaActualAllFixedNat.OldRows u i (RR1296D4B2ActualGeneralLabelShape.tagOfLabel b)
  (AtlasD6SourceCell.generalAB (AtlasD6SourceCell.labelRank (RR1296D4B2ActualGeneralLabelShape.tagOfLabel b)))
  (fun j=>GammaActualFixedBasis.fixedEval u i
   (AtlasD6SourceCell.generalBasis (AtlasD6SourceCell.labelRank (RR1296D4B2ActualGeneralLabelShape.tagOfLabel b))
    (sourceLabelBasis b (sourceRawBasis S R))) j c)):=by
 obtain ⟨R,hFirst,hS⟩:=actual_plu_source_scan b C L U P ord piv done hPlan hL hDone hF
 refine ⟨R,hFirst,?_⟩
 apply source_frozen_B0_oldRows u i hu hi x y b
 exact sourceRawBasis_kernel u i hu hi S (frozenRawMatrix b) R piv done hS (frozenRawMatrix_good b) hFull hs
#print axioms factor_initial
#print axioms actual_plu_source_scan
#print axioms actual_plu_source_T_oldRows
end RR1296D4B2AuditPLUProbeSource


