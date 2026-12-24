import RR1296D4B2ActualPivotFourTrace
import RR1296D4B2ActualPivotFieldReduction
import RR1296D4B2ActualGaussianTraceBasis
import RR1296D4B2ActualLCMScale
namespace RR1296D4B2ActualRawSourceScan
open Matrix RR1296D4B2MasterRawSixEval RR1296D4B2MasterRawWeier RR1296D4B2MasterModSample RR1296D4B2SourceLocalRatInv
open RR1296D4B2ActualFixedRawAdj RR1296D4B2ActualPivotReduction RR1296D4B2ActualRawPivotGood RR1296D4B2ActualPivotScalarReduction RR1296D4B2ActualPivotFourTrace RR1296D4B2ActualPivotFieldReduction
open RR1296D4B2ActualGaussianTrace RR1296D4B2ActualGaussianScanner RR1296D4B2ActualGaussianTraceBasis RR1296D4B2FixedGaussianBasisKernel RR1296D4B2ActualLCMScale
variable {f n:Nat}
set_option maxHeartbeats 2000000
inductive SourceScan (F:RawM (f:=f) (n:=n)):RawM (f:=f) (n:=n)→List (Fin n)→List (Fin n)→Prop where
 | nil : SourceScan F F [] []
 | skip {R piv done}(h:SourceScan F R piv done)(j:Fin n)(fresh:j∉done)
     (hz:∀r:Fin f,piv.length≤r.val→modRaw (R r j)=0):
     SourceScan F R piv (done++[j])
 | pivot {R piv done}(h:SourceScan F R piv done)(hlen:piv.length<f)(k:Fin f)(hk:piv.length≤k.val)
     (j:Fin n)(hf:fourGood (R k j))(fresh:j∉done)(hp:j∉piv):
     SourceScan F (rawPivot R ⟨piv.length,hlen⟩ k j) (piv++[j]) (done++[j])
lemma sourceScan_certificate (F R:RawM (f:=f) (n:=n))(piv done:List (Fin n))(h:SourceScan F R piv done)
 (hF:∀r c,goodRaw (F r c)):
 (∀r c,goodRaw (R r c)) ∧ Scan (scalarM F) (scalarM R) piv done:=by
 induction h with
 | nil=>exact ⟨hF,Scan.nil⟩
 | skip h j fresh hz ih=>
   exact ⟨ih.1,Scan.skip ih.2 j fresh hz⟩
 | pivot h hlen k hk j hf fresh hp ih=>
   refine ⟨source_four_pivot_good _ _ _ _ ih.1 hf,?_⟩
   rw [actual_source_pivot_scalar _ _ _ _ ih.1 hf]
   exact Scan.pivot ih.2 hlen k hk j (fourGood_scalar _ hf) fresh hp
variable {K:Type*}[Field K][CharZero K]
lemma sourceScan_field_trace (u i:K)(hu:u^3=2)(hi:i^2= -1)
 (F R:RawM (f:=f) (n:=n))(piv done:List (Fin n))(h:SourceScan F R piv done)
 (hF:∀r c,goodRaw (F r c)):
 Trace (fieldM u i F) (fieldM u i R) piv:=by
 induction h with
 | nil=>exact Trace.nil
 | skip h j fresh hz ih=>exact ih
 | @pivot R piv done h hlen k hk j hf fresh hp ih=>
   have hg:goodRaw (R k j):=(sourceScan_certificate F R piv done h hF).1 k j
   have hmod:modRat (sourceN (R k j))≠0:=by
    rw [sourceNorm_reduce _ hg]
    exact fourGood_norm _ hf
   have hN:sourceN (R k j)≠0:=by intro hz;rw [hz,modRat_zero] at hmod;exact hmod rfl
   rw [actual_source_pivot_field u i hu hi _ _ _ _ hN]
   exact Trace.next ih hlen k hk j (sourcePivotField_nonzero u i hu hi _ hN) hp
noncomputable def sourceRawBasis (S:Fin f⊕Fin 24≃Fin n)(R:RawM (f:=f) (n:=n)):Fin n→Fin 24→Raw:=
 fun j c=>(S.symm j).elim (fun k=> -R k (S (.inr c))) (fun k=>ratRaw (if k=c then 1 else 0))
lemma sourceRawBasis_field (u i:K)(S:Fin f⊕Fin 24≃Fin n)(R:RawM (f:=f) (n:=n))(j:Fin n)(c:Fin 24):
 emb u i (sourceRawBasis S R j c)=generatedBasis S (fieldM u i R) j c:=by
 unfold sourceRawBasis generatedBasis
 cases e:S.symm j with
 | inl k=>simp [e,fieldM,emb_neg]
 | inr k=>by_cases h:k=c <;> simp [e,h,emb_rat]
noncomputable def sourceRawBasisMatrix (u i:K)(S:Fin f⊕Fin 24≃Fin n)(R:RawM (f:=f) (n:=n)):Matrix (Fin n) (Fin 24) K:=
 fun j c=>emb u i (sourceRawBasis S R j c)
lemma sourceRawBasis_kernel (u i:K)(hu:u^3=2)(hi:i^2= -1)(S:Fin f⊕Fin 24≃Fin n)
 (F R:RawM (f:=f) (n:=n))(piv done:List (Fin n))(h:SourceScan F R piv done)
 (hF:∀r c,goodRaw (F r c))(hlen:piv.length=f)
 (hs:∀k:Fin f,S (.inl k)=piv[k.val]'(by omega)):
 fieldM u i F*sourceRawBasisMatrix u i S R=0:=by
 have H:sourceRawBasisMatrix u i S R=generatedBasis S (fieldM u i R):=by
  ext j c;exact sourceRawBasis_field u i S R j c
 rw [H]
 exact trace_basis S _ _ piv (sourceScan_field_trace u i hu hi F R piv done h hF) hlen hs
#print axioms sourceScan_certificate
#print axioms sourceScan_field_trace
#print axioms sourceRawBasis_kernel
end RR1296D4B2ActualRawSourceScan


