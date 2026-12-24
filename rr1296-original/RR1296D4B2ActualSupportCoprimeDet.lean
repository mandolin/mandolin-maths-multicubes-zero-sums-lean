import RR1296D4B2ActualSourceUpperReverse
import D6Tag1ColsSupportBridge
namespace RR1296D4B2ActualSupportCoprimeDet
open Polynomial Matrix Module D6FormalActualPorts D6LiteralAdjMV
variable {K:Type*}[Field K]
noncomputable def bmat (D H:K[X])(hD:D.Monic):Matrix (Fin D.natDegree) (Fin D.natDegree) K:=
 LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hD) (AdjoinRoot.powerBasisAux' hD) (Algebra.lmul K (AdjoinRoot D) (AdjoinRoot.mk D H))
lemma bmat_coeff (D H:K[X])(hD:D.Monic)(i j:Fin D.natDegree):bmat D H hD i j=((H*X^j.val)%ₘD).coeff i.val:=by
 rw [bmat,LinearMap.toMatrix_apply,AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
 change (AdjoinRoot.modByMonicHom hD (AdjoinRoot.mk D H*(AdjoinRoot.powerBasisAux' hD) j)).coeff i.val=_
 rw [show (AdjoinRoot.powerBasisAux' hD) j=(AdjoinRoot.root D)^j.val from (AdjoinRoot.powerBasis' hD).basis_eq_pow j,←AdjoinRoot.mk_X,←map_pow,←map_mul,AdjoinRoot.modByMonicHom_mk]
lemma bmat_det_ne_zero (D H:K[X])(hD:D.Monic)(hc:IsCoprime H D):(bmat D H hD).det≠0:=by
 obtain ⟨a,b,hab⟩:=hc
 letI:=hD.free_adjoinRoot
 letI:=hD.finite_adjoinRoot
 have hprod:AdjoinRoot.mk D H*AdjoinRoot.mk D a=1:=by
  have T:=congrArg (AdjoinRoot.mk D) hab
  rw [map_add,map_mul,map_mul,AdjoinRoot.mk_self, mul_zero,add_zero,map_one] at T
  rw [mul_comm]; exact T
 have hnorm:=congrArg (Algebra.norm K) hprod
 rw [map_mul,map_one] at hnorm
 have hh:Algebra.norm K (AdjoinRoot.mk D H)≠0:=by intro h;rw [h,zero_mul] at hnorm;exact zero_ne_one hnorm
 have E:Algebra.norm K (AdjoinRoot.mk D H)=(bmat D H hD).det:=by
  rw [Algebra.norm_apply,←LinearMap.det_toMatrix (AdjoinRoot.powerBasisAux' hD)];rfl
 rw [E] at hh;exact hh
lemma support_coeff_det_ne_zero (n:ℕ)(D H:K[X])(hD:D.Monic)(hd:D.natDegree=n+1)(hc:IsCoprime H D):
 Matrix.det (Matrix.of (fun i j:Fin (n+1)=>((H*X^j.val)%ₘD).coeff i.val))≠0:=by
 let e:=finCongr hd
 have E:Matrix.of (fun i j:Fin (n+1)=>((H*X^j.val)%ₘD).coeff i.val)=Matrix.reindex e e (bmat D H hD):=by
  ext i j;rw [Matrix.reindex_apply,Matrix.submatrix_apply,bmat_coeff];rfl
 rw [E,det_reindex_self];exact bmat_det_ne_zero D H hD hc
#print axioms support_coeff_det_ne_zero
end RR1296D4B2ActualSupportCoprimeDet


