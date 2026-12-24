import RR1296D4B2AuditPackedLabelInterface
import RR1296D4B2AuditFinitePlanInterface
namespace RR1296D4B2AuditUnifiedPackedReceipt
open Multicubes RR1296D4B2AuditPackedLabelInterface RR1296D4B2AuditFinitePlanInterface RR1296D4B2AuditRadixUnpack RR1296D4B2AuditPLUPlanIndices RR1296D4B2AuditPLUPlanCertificate RR1296D4B2AuditPLUTrace RR1296D4B2AuditSourceLift RR1296D4B2ActualLabelFrozenRawMatrix RR1296D4B2ActualRawSourceScan RR1296D4B2ActualLabelBasisScale RR1296D4B2ActualGeneralLabelShape RR1296D4B2FullPhysicalSplit RR1296D4B2OldRowsFromCKernel
structure PackedLabelData (b:RRLabel) where
 A : Nat→Fin 6→Nat
 C : Nat→Fin 6→Nat
 P : Fin (nfix b)→Fin (nfix b)
 O : Nat→Fin (nfix b)→Fin (nfix b)
 J : Nat→Nat
 K : Nat→Nat
 Q : Fin (rankWidth b)→Fin (rankWidth b)
 Qi : Fin (rankWidth b)→Fin (rankWidth b)
 keep : Fin 24→Nat
def splitCore (b:RRLabel)(hwidth:nfix b+24=rankWidth b):Fin (nfix b)⊕Fin 24≃Fin (rankWidth b):=
 finSumFinEquiv.trans (finCongr hwidth)
def FullChecks (b:RRLabel)(B p:Nat)(hf:0<nfix b)(hn:0<rankWidth b)(hwidth:nfix b+24=rankWidth b)
 (d:PackedLabelData b):Prop:=
 (∀r:Fin (nfix b),d.O 0 (d.P r)=r)∧
 (∀r:Fin (nfix b),d.P (d.O 0 r)=r)∧
 FinitePlanChecks hf (pLf B d.A) (pUf B (nfix b) d.C) d.J d.K d.O (rankWidth b)∧
 FiniteLowerChecks (pLf B d.A) (nfix b)∧
 PackedChecks b B p d.A d.C d.P∧
 (∀c:Fin (rankWidth b),d.Qi (d.Q c)=c)∧
 (∀c:Fin (rankWidth b),d.Q (d.Qi c)=c)∧
 (∀k:Fin (nfix b),d.Q (splitCore b hwidth (.inl k))=colAt (rankWidth b) hn (d.J k.val))∧
 (∀k:Fin 24,(d.Q (splitCore b hwidth (.inr k))).val=d.keep k)∧
 (∀a c:Fin 24,a.val<c.val→d.keep a<d.keep c)
instance fullDecidable (b:RRLabel)(B p:Nat)(hf:0<nfix b)(hn:0<rankWidth b)(hwidth:nfix b+24=rankWidth b)(d:PackedLabelData b):
 Decidable (FullChecks b B p hf hn hwidth d):=by unfold FullChecks;infer_instance
variable {K:Type*}[Field K][CharZero K]
theorem unified_packed_T (u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Fin 4→K)
 (b:RRLabel)(B p:Nat)(hf:0<nfix b)(hn:0<rankWidth b)(hwidth:nfix b+24=rankWidth b)
 (d:PackedLabelData b)(hB:0<B)(hb:nfix b*nfix b*p*p<B)
 (h:FullChecks b B p hf hn hwidth d):
 ∃ S:Fin (nfix b)⊕Fin 24≃Fin (rankWidth b), ∃ R,
  FirstSourceScan (frozenRawMatrix b) R (pivotCols (rankWidth b) hn d.J (nfix b)) (doneCols (rankWidth b) hn (nextCol d.J (nfix b))) ∧
  (∀j:Fin 24,(S (.inr j)).val=d.keep j) ∧
  (∀a c:Fin 24,a.val<c.val→(S (.inr a)).val<(S (.inr c)).val) ∧
  (∀c:Fin 24,GammaActualAllFixedNat.OldRows u i (tagOfLabel b)
   (AtlasD6SourceCell.generalAB (AtlasD6SourceCell.labelRank (tagOfLabel b)))
   (fun j=>GammaActualFixedBasis.fixedEval u i
    (AtlasD6SourceCell.generalBasis (AtlasD6SourceCell.labelRank (tagOfLabel b))
     (sourceLabelBasis b (sourceRawBasis S R))) j c)):=by
 rcases h with ⟨pl,pr,hplan,hl,hcheck,ql,qr,sleft,sright,sorted⟩
 let P:Equiv.Perm (Fin (nfix b)):=⟨d.P,d.O 0,pl,pr⟩
 let Q:Equiv.Perm (Fin (rankWidth b)):=⟨d.Q,d.Qi,ql,qr⟩
 let S:Fin (nfix b)⊕Fin 24≃Fin (rankWidth b):=(splitCore b hwidth).trans Q
 have hS (k:Fin (nfix b)):S (.inl k)=(pivotCols (rankWidth b) hn d.J (nfix b))[k.val]'(by simp):=by
  change d.Q (splitCore b hwidth (.inl k))=_
  rw [sleft];simp [pivotCols]
 obtain ⟨R,hscan,hRows⟩:=packed_source_T b B p d.A d.C u i hu hi x y P hf hB hb hcheck (d.O (nfix b))
   (pivotCols (rankWidth b) hn d.J (nfix b)) (doneCols (rankWidth b) hn (nextCol d.J (nfix b)))
   (finite_plan hf hn _ _ d.J d.K d.O hplan) (finite_lower _ hl) (by simp) S hS
 refine ⟨S,R,hscan,?_,?_,hRows⟩
 · intro j;exact sright j
 · intro a c hlt;change (d.Q (splitCore b hwidth (.inr a))).val<(d.Q (splitCore b hwidth (.inr c))).val
   simpa only [sright] using sorted a c hlt
#print axioms unified_packed_T
end RR1296D4B2AuditUnifiedPackedReceipt



