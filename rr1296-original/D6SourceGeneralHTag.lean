import D6SourceGeneralHActual
import D6SourceGeneralNormActual
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial GammaActualAllFixedNat GammaActualIntegralFixedHandoff
variable {K:Type*}[Field K][CharZero K]
def tagExp (x:Tag):Fin 9→Nat:=![flag x.b0,flag x.b1,flag x.b2,flag x.b3,x.b4,x.b5,x.b6,x.b7,x.l]
lemma scaledD_eq (u i:K): GammaActualG7G8.D (C u)=scaledBlockPoly u i 6:=by
 change GammaActualG7G8.D (C u)=X^4+C (2*u+2*u^2)*X^3+C (8+4*u+2*u^2)*X^2+C (8+8*u+4*u^2)*X+C (8*u^2)
 unfold GammaActualG7G8.D
 simp only [pow_zero,pow_one,mul_one,C_add,C_mul,C_pow,map_ofNat]
 ring
lemma scaledD_reflect (u i:K):GammaActualG7G8.reflectX (GammaActualG7G8.D (C u))=scaledBlockPoly u i 7:=by
 change GammaActualG7G8.reflectX (GammaActualG7G8.D (C u))=X^4-C (2*u+2*u^2)*X^3+C (8+4*u+2*u^2)*X^2-C (8+8*u+4*u^2)*X+C (8*u^2)
 unfold GammaActualG7G8.D
 simp only [map_add,map_mul,map_pow,map_ofNat,map_one,GammaActualG7G8.reflectX_C,GammaActualG7G8.reflectX_X,pow_zero,pow_one,mul_one,C_add,C_mul,C_pow]
 ring
lemma scaled_pow_prod (u i:K)(a b c d e f g h j:Nat):
 scaledH u i ![a,b,c,d,e,f,g,h,j] =
 (scaledBlockPoly u i 0)^a * (scaledBlockPoly u i 2)^c * (scaledBlockPoly u i 3)^d * (scaledBlockPoly u i 4)^e * (scaledBlockPoly u i 5)^f * (scaledBlockPoly u i 6)^g * (scaledBlockPoly u i 7)^h * (scaledBlockPoly u i 8)^j:=by
 unfold scaledH
 have H:(List.finRange 9)=[0,1,2,3,4,5,6,7,8]:=by decide
 rw [H]
 change (scaledBlockPoly u i 0)^a * ((scaledBlockPoly u i 1)^b * ((scaledBlockPoly u i 2)^c * ((scaledBlockPoly u i 3)^d * ((scaledBlockPoly u i 4)^e * ((scaledBlockPoly u i 5)^f * ((scaledBlockPoly u i 6)^g * ((scaledBlockPoly u i 7)^h * ((scaledBlockPoly u i 8)^j * 1)))))))) = _
 have h1:scaledBlockPoly u i 1=1:=rfl
 rw [h1,one_pow,one_mul,mul_one]
 ac_rfl
theorem scaledH_tag (x:Tag)(u i:K):scaledH u i (tagExp x)=prodH x u i:=by
 unfold tagExp
 rw [scaled_pow_prod,←scaledD_eq u i,←scaledD_reflect u i]
 unfold prodH
 have h0:scaledBlockPoly u i 0=X^3:=rfl
 have h2:scaledBlockPoly u i 2=GammaFixedSupportCoprime.midB:=by change X^6+C 64=X^6+64; simp only [map_ofNat]
 have h3:scaledBlockPoly u i 3=X^6+C (16*i)*X^3-64:=by change X^6+C (16*i)*X^3-C 64=_;simp only [map_ofNat]
 have h4:scaledBlockPoly u i 4=GammaFixedSupportCoprime.g5:=by change X+C 2=X+2;simp only [map_ofNat]
 have h5:scaledBlockPoly u i 5=GammaFixedSupportCoprime.g6:=by change X^2+C 2*X+C 4=X^2+2*X+4;simp only [map_ofNat]
 have h8:scaledBlockPoly u i 8=GammaFixedSupportCoprime.g9:=by change X-C 2=X-2;simp only [map_ofNat]
 rw [h0,h2,h3,h4,h5,h8]
#print axioms scaledH_tag
end AtlasD6SourceCell
