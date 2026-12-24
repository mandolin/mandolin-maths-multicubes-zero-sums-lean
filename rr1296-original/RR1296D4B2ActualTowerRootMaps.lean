import RR1296D4B2ActualRootIntegerEval
import RR1296D4B2ActualTowerAbsoluteNorm
namespace RR1296D4B2ActualTowerRootMaps
open AtlasD6CubicFirst AtlasD6OrderBridge AtlasD6TowerRecursion AtlasSixBridge AtlasD6BaseNorm D6ActualJbase Polynomial AdjoinRoot
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Tensor AtlasD6PhysicalRead
variable {B K:Type*}[CommRing B][CommRing K]
noncomputable def quadRootMap (d:B)(f:B→+*K)(t:K)(ht:t^2=f d):Quad B d→+*K where
  toFun x:=f x.re+t*f x.im
  map_one':=by change f 1+t*f 0=1;simp
  map_zero':=by simp
  map_add' x y:=by simp;ring
  map_mul' x y:=by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_add,map_mul,map_zero,zero_mul,add_zero]
    linear_combination -(f x.im*f y.im)*ht
lemma quadRootMap_apply (d:B)(f:B→+*K)(t:K)(ht:t^2=f d)(x:Quad B d):quadRootMap d f t ht x=f x.re+t*f x.im := rfl
lemma quadRootMap_C (d:B)(f:B→+*K)(t:K)(ht:t^2=f d)(x:B):quadRootMap d f t ht (CMap d x)=f x := by simp [quadRootMap_apply,CMap]
variable {S:Type*}[CommRing S]
lemma quadRootMap_extend {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(g:B→+*K)(t:K)(ht:t^2=g (f (d k)))(A:Fin (2^(k+1))→S):
 quadRootMap (f (d k)) g t ht ((extendTape h).read A)=g (h.read (D6Tag1DnormActual.lower k A))+t*g (h.read (D6Tag1DnormActual.upper k A)) := rfl
variable {F:Type*}[Field F][CharZero F]
lemma cubic_eval_root (u:F)(hu:u^3=2): (cubicMod (K:=ℚ)).eval₂ (algebraMap ℚ F) u=0 := by simp [cubicMod,hu]
noncomputable def cubicRootMap (u:F)(hu:u^3=2):Cb0→+*F := AdjoinRoot.lift (algebraMap ℚ F) u (cubic_eval_root u hu)
lemma cubicRootMap_root (u:F)(hu:u^3=2):cubicRootMap u hu (root (cubicMod (K:=ℚ)))=u := by unfold cubicRootMap;rw [AdjoinRoot.lift_root]
lemma cubicRootMap_of (u:F)(hu:u^3=2)(a:ℚ):cubicRootMap u hu (of _ a)=algebraMap ℚ F a := by unfold cubicRootMap;rw [AdjoinRoot.lift_of]
lemma cubicRootMap_encode (u:F)(hu:u^3=2)(a:Cub ℚ):cubicRootMap u hu (cubEncode a)=algebraMap ℚ F a.c0+u*algebraMap ℚ F a.c1+u^2*algebraMap ℚ F a.c2 := by
 rw [cubEncode_formula];simp [map_add,map_mul,map_pow,cubicRootMap_root,cubicRootMap_of]
noncomputable def baseRootMap (u i:F)(hu:u^3=2)(hi:i^2= -1):Base→+*F := quadRootMap (-1:Cb0) (cubicRootMap u hu) i (by rw [map_neg,map_one,hi])
lemma baseRootMap_enc (u i:F)(hu:u^3=2)(hi:i^2= -1)(x:Fin 6→ℚ):baseRootMap u i hu hi (fBase (enc x))=evalWork (algebraMap ℚ F) u i hu hi (enc x) := by
 rw [fBase_enc,evalWork_enc]
 change cubicRootMap u hu (cubEncode (realCub x))+i*cubicRootMap u hu (cubEncode (imagCub x))=_
 rw [cubicRootMap_encode,cubicRootMap_encode]
 simp [realCub,imagCub,pack6,Six.map,eval6,eval3]
lemma baseRootMap_evalWork (u i:F)(hu:u^3=2)(hi:i^2= -1)(x:W):baseRootMap u i hu hi (fBase x)=evalWork (algebraMap ℚ F) u i hu hi x := by rw [←enc_decode x,baseRootMap_enc]
#print axioms quadRootMap
#print axioms quadRootMap_extend
#print axioms baseRootMap_evalWork
end RR1296D4B2ActualTowerRootMaps

