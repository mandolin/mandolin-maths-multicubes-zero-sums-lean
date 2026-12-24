import RR1296D4B2AuditRadixUnpack
import RR1296D4B2AuditMasterCache
import RR1296D4B2AuditPLUProbeSource
namespace RR1296D4B2AuditPackedProbeInterface
open Multicubes RR1296D4B2AuditRadixUnpack RR1296D4B2AuditRadixFour RR1296D4B2AuditPLUIntegerDot RR1296D4B2AuditMasterCache RR1296D4B2AuditComputableMatrix RR1296D4B2AuditSourceLift RR1296D4B2ActualLabelFrozenRawMatrix RR1296D4B2AuditPLUTail RR1296D4B2AuditPLUProbeSource RR1296D4B2AuditPLUTrace RR1296D4B2AuditPLUActualStep RR1296D4B2ActualRawSourceScan RR1296D4B2ActualLabelBasisScale RR1296D4B2ActualGeneralLabelShape RR1296D4B2FullPhysicalSplit RR1296D4B2OldRowsFromCKernel
variable (b:RRLabel)(B p:Nat)(A C:Nat→Fin 6→Nat)(m:Nat)
def PackedProbeChecks (P:Fin (nfix b)→Fin (nfix b)):Prop:=
 (∀ r:Fin (nfix b),∀ j:Fin 6,A r.val j<B^(nfix b)) ∧
 (∀ c:Fin (rankWidth b),c.val<m→∀ j:Fin 6,C c.val j<B^(nfix b)) ∧
 (∀ r k:Fin (nfix b),∀ j:Fin 6,leftN B (A r.val) k.val j≤p) ∧
 (∀ c:Fin (rankWidth b),c.val<m→∀ k:Fin (nfix b),∀ j:Fin 6,rightN B (nfix b) (C c.val) k.val j≤p) ∧
 (∀ r:Fin (nfix b),∀ c:Fin (rankWidth b),c.val<m→ipResidue (encode (cachedMatrix b (P r) c))=ipResidue (radixChannels B (nfix b) (A r.val) (C c.val)))
instance packedChecksDecidable (P:Fin (nfix b)→Fin (nfix b)):Decidable (PackedProbeChecks b B p A C m P):=by
 unfold PackedProbeChecks
 infer_instance
lemma packed_factor_actual (P:Equiv.Perm (Fin (nfix b)))(hf:0<nfix b)(hB:0<B)(hb:nfix b*nfix b*p*p<B)
 (h:PackedProbeChecks b B p A C m P)(r:Fin (nfix b))(c:Fin (rankWidth b))(hc:c.val<m):
 liftRaw (frozenRawMatrix b (P r) c)=tailExp (pLf B A) (pUf B (nfix b) C) r.val c.val 0 (nfix b):=by
 rcases h with ⟨hA,hC,hAl,hCu,hcheck⟩
 have H:=packed_only_cell B (nfix b) p A C r.val c.val (cachedMatrix b (P r) c) hf hB hb (hA r) (hC c hc)
   (fun k hk j=>hAl r ⟨k,hk⟩ j) (fun k hk j=>hCu c hc ⟨k,hk⟩ j) (hcheck r c hc)
 rw [cachedMatrix_eq,fastSample_eq] at H
 exact H
theorem packed_source_scan (P:Equiv.Perm (Fin (nfix b)))(hf:0<nfix b)(hB:0<B)(hb:nfix b*nfix b*p*p<B)
 (h:PackedProbeChecks b B p A C m P)
 (ord:Fin (nfix b)→Fin (nfix b))(piv done:List (Fin (rankWidth b)))
 (hDone:∀j∈done,j.val<m)
 (hPlan:PLUPlan (pLf B A) (pUf B (nfix b) C) P.symm ord piv done)
 (hL:LowerUnit (pLf B A) (nfix b)):
 ∃R,FirstSourceScan (frozenRawMatrix b) R piv done ∧ SourceScan (frozenRawMatrix b) R piv done:=
 actual_plu_source_scan b (fun c=>c.val<m) (pLf B A) (pUf B (nfix b) C) P ord piv done hPlan hL hDone (packed_factor_actual b B p A C m P hf hB hb h)
variable {K:Type*}[Field K][CharZero K]
theorem packed_source_T (u i:K)(hu:u^3=2)(hi:i^2= -1)(x y:Fin 4→K)
 (P:Equiv.Perm (Fin (nfix b)))(hf:0<nfix b)(hB:0<B)(hb:nfix b*nfix b*p*p<B)
 (h:PackedProbeChecks b B p A C m P)
 (ord:Fin (nfix b)→Fin (nfix b))(piv done:List (Fin (rankWidth b)))
 (hDone:∀j∈done,j.val<m)
 (hPlan:PLUPlan (pLf B A) (pUf B (nfix b) C) P.symm ord piv done)
 (hL:LowerUnit (pLf B A) (nfix b))(hFull:piv.length=nfix b)(S:Fin (nfix b)⊕Fin 24≃Fin (rankWidth b))
 (hs:∀k:Fin (nfix b),S (.inl k)=piv[k.val]'(by omega)):
 ∃R,FirstSourceScan (frozenRawMatrix b) R piv done ∧
 (∀c:Fin 24,GammaActualAllFixedNat.OldRows u i (tagOfLabel b)
  (AtlasD6SourceCell.generalAB (AtlasD6SourceCell.labelRank (tagOfLabel b)))
  (fun j=>GammaActualFixedBasis.fixedEval u i
   (AtlasD6SourceCell.generalBasis (AtlasD6SourceCell.labelRank (tagOfLabel b))
    (sourceLabelBasis b (sourceRawBasis S R))) j c)):=
 actual_plu_source_T_oldRows u i hu hi x y b (fun c=>c.val<m) (pLf B A) (pUf B (nfix b) C) P ord piv done hPlan hL hDone
  (packed_factor_actual b B p A C m P hf hB hb h) hFull S hs
#print axioms packed_factor_actual
#print axioms packed_source_scan
#print axioms packed_source_T
end RR1296D4B2AuditPackedProbeInterface



