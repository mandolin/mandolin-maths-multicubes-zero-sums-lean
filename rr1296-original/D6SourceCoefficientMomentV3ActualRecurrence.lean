import D6SourceCoefficientMomentConvolutionCache
set_option linter.all false
namespace D6RationalStartupAST
open D6ActualJbase AtlasD6GenericStart
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
theorem momAt_third_ring (r:B)(f:Fact B)(i:Nat):
 momAt r f (i+3)=f.c*momAt r f (i+2)-r*f.B*momAt r f (i+1)+r*f.a*momAt r f i:=by
 simp only [momAt_seq,momSeq]
 rfl
theorem extraV3_ring (f:P→+*B)(e:Vector (B×B) 82)(j:Fin 4)(n:Fin 81):
 extraFromBanks e (fun t=>momentBankFn (rAST f) (fAST f t)) (shAt j 3) n =
 (fAST f j).c*extraFromBanks e (fun t=>momentBankFn (rAST f) (fAST f t)) (shAt j 2) n -
 (rAST f)*(fAST f j).B*extraFromBanks e (fun t=>momentBankFn (rAST f) (fAST f t)) (shAt j 1) n +
 (rAST f)*(fAST f j).a*extraFromBanks e (fun t=>momentBankFn (rAST f) (fAST f t)) (shAt j 0) n:=by
 unfold extraFromBanks
 simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 rw [←shiftMomentProd_eq _ j 3 i.val,←shiftMomentProd_eq _ j 2 i.val,
     ←shiftMomentProd_eq _ j 1 i.val,←shiftMomentProd_eq _ j 0 i.val]
 simp only [shiftMomentProd,momentBankFn_eq,momAt_third_ring,Nat.add_zero]
 ring
def v3FromW (f:P→+*B)(w:MomentW B)(j:Fin 4)(n:Fin 81):B:=
 let ff:=fAST f j
 ff.c*w.w2 j n-rAST f*ff.B*w.w1 j n+rAST f*ff.a*w.w0 n
variable [DecidableEq B]
theorem v3FromSharedW_eq (f:P→+*B)(e:Vector (B×B) 82)(j:Fin 4):
 v3FromW f (sharedW e (fun t=>momentBankFn (rAST f) (fAST f t))) j=
 extraFromBanks e (fun t=>momentBankFn (rAST f) (fAST f t)) (shAt j 3):=by
 funext n
 unfold v3FromW
 dsimp only
 rw [sharedW2_eq,sharedW1_eq,sharedW0_eq _ _ j,extraV3_ring]
#print axioms momAt_third_ring
#print axioms extraV3_ring
#print axioms v3FromSharedW_eq
end
end D6RationalStartupAST
