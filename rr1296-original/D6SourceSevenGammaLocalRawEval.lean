import D6SourceSevenGammaLocalPhysicalEval
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial AtlasD6SevenInterface
noncomputable local instance sgLocalRawCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
theorem correctedFace_eval_n {R:Type*}[CommRing R](lam n alter:R)(idx:Fin 7)(row:Fin 8→R[X])(j:Fin 7):
 (correctedFace lam n alter idx row j).eval n=rowFaces (fun k=>(row k).eval n) j:=by
 classical
 unfold correctedFace
 rw [eval_sub]
 change evalRingHom n (rowFaces row j)-(if j=idx then C (lam^8*alter)*(C n-X) else 0).eval n=_
 rw [map_rowFaces]
 by_cases h:j=idx <;> simp [h]
theorem gammaActualSeed_eval_n {R:Type*}[CommRing R](lam S H Z n Q v0 a b e h:R)(sh:Fin 8→R[X])(j:Fin 5):
 (gammaActualSeedCoeff lam S H Z n Q v0 a b e h sh j).eval n=faceSeedRow (fun i=>(gammaWeightedRow lam S H Z v0 a b e h sh i).eval n) j:=by
 unfold gammaActualSeedCoeff
 change evalRingHom n (seedFace _ _ _ _ _ _ _ _ _ _ _ _ _ j)=_
 rw [map_seedFace]
 unfold faceSeedRow faceSeed seedFace
 simp [gammaWeightedD4,faceD,faceL,faceP,faceF0,faceG0,coe_evalRingHom,map_mul,map_sub,map_add,map_neg,map_pow,map_ofNat]
noncomputable def sgLocalFs (tag:Fin 16)(pos:Bool)(i:Fin 7):Fin 7→SevenGammaR[X]:=
 let row:=sgLocalRow8 tag pos i
 if i=0 then correctedFace (sgLocalMask i) (sgMods i) sgBAlter 4 row
 else if i=2 then correctedFace (sgLocalMask i) (sgMods i) sgVAlter 1 row
 else rowFaces row
noncomputable def sgLocalWraw (tag:Fin 16)(pos:Bool)(i:Fin 7):Fin 5→SevenGammaR[X]:=
 if i=6 then sgGammaLocalSeed (sgLocalShift8 tag pos i)
 else rowSeedWithFaces (sgLocalRow8 tag pos i) (sgLocalFs tag pos i)
noncomputable def sgLocalWstrip (tag:Fin 16)(pos:Bool)(i:Fin 7):Fin 5→SevenGammaR[X]:=
 rowSeedWithFaces (sgLocalRow8 tag pos i) (fun j=>(sgLocalFs tag pos i j).divX)
noncomputable def sgLocalA (tag:Fin 16):Fin 5→SevenGammaR[X]:=fun j=>C (sgA0 tag j)
noncomputable def sgLocalRawTriple (tag:Fin 16)(pos:Bool)(i:Fin 7):Fin 5→SevenGammaR[X]:=
 secTriple (sgLocalA tag) (sgLocalL1 tag pos i) (sgLocalL2 tag pos i) (sgLocalWraw tag pos i)
theorem sgLocalFs_at_modulus (tag:Fin 16)(pos:Bool)(i:Fin 7)(j:Fin 7):
 (sgLocalFs tag pos i j).eval (sgMods i)=rowFaces (sgCommon8 (sgRows tag pos) sgNoise) j:=by
 have he:(fun j=>(sgLocalRow8 tag pos i j).eval (sgMods i))=sgCommon8 (sgRows tag pos) sgNoise:=funext (sgLocalRow8_at_modulus tag pos i)
 unfold sgLocalFs
 by_cases h0:i=0
 · rw [if_pos h0,correctedFace_eval_n,he]
 · rw [if_neg h0]
   by_cases h2:i=2
   · rw [if_pos h2,correctedFace_eval_n,he]
   · rw [if_neg h2]
     change evalRingHom (sgMods i) (rowFaces (sgLocalRow8 tag pos i) j)=_
     rw [map_rowFaces]; simp only [coe_evalRingHom]; rw [he]
theorem sgLocalWraw_at_modulus (tag:Fin 16)(pos:Bool)(i:Fin 7):
 eval5 (sgMods i) (sgLocalWraw tag pos i)=faceSeedRow (sgCommon8 (sgRows tag pos) sgNoise):=by
 have hrow:(fun j=>(sgLocalRow8 tag pos i j).eval (sgMods i))=sgCommon8 (sgRows tag pos) sgNoise:=funext (sgLocalRow8_at_modulus tag pos i)
 have hfs:(fun j=>(sgLocalFs tag pos i j).eval (sgMods i))=rowFaces (sgCommon8 (sgRows tag pos) sgNoise):=funext (sgLocalFs_at_modulus tag pos i)
 unfold sgLocalWraw
 by_cases h6:i=6
 · subst i
   rw [if_pos rfl]
   have hn:sgMods 6=sgN:=rfl
   rw [hn]
   funext j
   unfold eval5 sgGammaLocalSeed
   rw [gammaActualSeed_eval_n]
   have he:sgLocalRow8 tag pos 6=gammaWeightedRow sgLamGamma sgS sgH sgZ (sgTail 93) (sgTail 94) (sgTail 95) (sgTail 96) (sgTail 97) (sgLocalShift8 tag pos 6):=by
     simp [sgLocalRow8,sgLocalMask_Gamma]
   rw [←he,←hn,hrow]
 · rw [if_neg h6]
   funext j
   change evalRingHom (sgMods i) (rowSeedWithFaces (sgLocalRow8 tag pos i) (sgLocalFs tag pos i) j)=_
   rw [map_rowSeedWithFaces]; simp only [coe_evalRingHom]; rw [hrow,hfs,rowSeedWithFaces_actual]
theorem sgLocalA_at_modulus (tag:Fin 16)(i:Fin 7):
 eval5 (sgMods i) (sgLocalA tag)=sgA0 tag:=by funext j;simp [eval5,sgLocalA]
theorem sgLocalRaw_at_modulus (tag:Fin 16)(pos:Bool)(i:Fin 7):
 eval5 (sgMods i) (sgLocalRawTriple tag pos i)=sgRaw5 tag pos:=by
 unfold sgLocalRawTriple sgRaw5 secTriple
 rw [eval5_sec,eval5_sec,eval5_sec,sgLocalA_at_modulus,sgLocalL1_at_modulus,sgLocalL2_at_modulus,sgLocalWraw_at_modulus]
#print axioms correctedFace_eval_n
#print axioms gammaActualSeed_eval_n
#print axioms sgLocalFs_at_modulus
#print axioms sgLocalWraw_at_modulus
#print axioms sgLocalRaw_at_modulus
end AtlasD6SevenActual


