import RR1296D4B2ActualTowerRootMaps
namespace RR1296D4B2ActualTowerFourRead
open RR1296D4B2ActualTowerRootMaps RR1296D4B2ActualRootEvaluationAdj AtlasD6CubicFirst AtlasD6OrderBridge AtlasD6TowerRecursion AtlasSixBridge D6Tag1DnormActual
variable {F:Type*}[Field F][CharZero F]
noncomputable abbrev f1 (d:Nat→W) := (CMap (fBase (d 0))).comp fBase
noncomputable abbrev f2 (d:Nat→W) := (CMap (f1 d (d 1))).comp (f1 d)
noncomputable abbrev f3 (d:Nat→W) := (CMap (f2 d (d 2))).comp (f2 d)
noncomputable abbrev f4 (d:Nat→W) := (CMap (f3 d (d 3))).comp (f3 d)
noncomputable def g1 (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k)) :=
 quadRootMap (fBase (d 0)) (baseRootMap u i hu hi) (t 0) (by rw [baseRootMap_evalWork];exact ht 0)
lemma g1_f (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))(x:W):
 g1 d u i hu hi t ht (f1 d x)=evalWork (algebraMap ℚ F) u i hu hi x := by
 unfold g1 f1
 rw [RingHom.comp_apply,quadRootMap_C,baseRootMap_evalWork]
noncomputable def g2 (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k)) :=
 quadRootMap (f1 d (d 1)) (g1 d u i hu hi t ht) (t 1) (by rw [g1_f];exact ht 1)
lemma g2_f (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))(x:W):
 g2 d u i hu hi t ht (f2 d x)=evalWork (algebraMap ℚ F) u i hu hi x := by
 exact (quadRootMap_C _ _ _ _ _).trans (g1_f d u i hu hi t ht x)
noncomputable def g3 (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k)) :=
 quadRootMap (f2 d (d 2)) (g2 d u i hu hi t ht) (t 2) (by rw [g2_f];exact ht 2)
lemma g3_f (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))(x:W):
 g3 d u i hu hi t ht (f3 d x)=evalWork (algebraMap ℚ F) u i hu hi x := by
 exact (quadRootMap_C _ _ _ _ _).trans (g2_f d u i hu hi t ht x)
noncomputable def g4 (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k)) :=
 quadRootMap (f3 d (d 3)) (g3 d u i hu hi t ht) (t 3) (by rw [g3_f];exact ht 3)
lemma g4_f (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))(x:W):
 g4 d u i hu hi t ht (f4 d x)=evalWork (algebraMap ℚ F) u i hu hi x := by
 exact (quadRootMap_C _ _ _ _ _).trans (g3_f d u i hu hi t ht x)
lemma g1_read (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))(X:Fin 2→W):
 g1 d u i hu hi t ht ((extendTape (baseTape d fBase)).read X)=(rootEval t ht 1).read X := by
 unfold g1
 rw [quadRootMap_extend,rootEval_succ]
 simp [baseTape,rootEval,baseRootMap_evalWork]
lemma g2_read (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))(X:Fin 4→W):
 g2 d u i hu hi t ht ((extendTape (extendTape (baseTape d fBase))).read X)=(rootEval t ht 2).read X := by
 unfold g2
 rw [quadRootMap_extend,rootEval_succ]
 rw [g1_read,g1_read]
lemma g3_read (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))(X:Fin 8→W):
 g3 d u i hu hi t ht ((extendTape (extendTape (extendTape (baseTape d fBase)))).read X)=(rootEval t ht 3).read X := by
 unfold g3
 rw [quadRootMap_extend,rootEval_succ]
 rw [g2_read,g2_read]
lemma g4_read (d:Nat→W)(u i:F)(hu:u^3=2)(hi:i^2= -1)(t:Nat→F)(ht:∀k,t k^2=evalWork (algebraMap ℚ F) u i hu hi (d k))(X:Fin 16→W):
 g4 d u i hu hi t ht ((packFour d fBase).read X)=(rootEval t ht 4).read X := by
 unfold g4 packFour
 rw [quadRootMap_extend,rootEval_succ]
 rw [g3_read,g3_read]
#print axioms g4_f
#print axioms g4_read
end RR1296D4B2ActualTowerFourRead


