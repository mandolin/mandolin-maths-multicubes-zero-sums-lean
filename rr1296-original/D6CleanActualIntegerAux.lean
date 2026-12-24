import D6CleanActualIntegerStartup
namespace AtlasD6ActualIntegerAux
open AtlasD6ActualIntegerStartup AtlasD6ActualIntegerSpectral AtlasD6ActualSpectrumPair AtlasCofSpectral AtlasD6PhysicalAux AtlasD6Aux AtlasD6PolyTape AtlasEmbed AtlasRaw137 D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum
def iF (raw:Fin 137→ℤ)(r:ℤ)(j:Fin 4):Fact ℤ:=valFactor r (factorK j) (blockOf raw j)
lemma intF (raw:Fin 137→ℤ)(r:ℤ)(j:Fin 4):
 mapFact (Int.castRingHom ℚ) (iF raw r j)=rawF raw (r:ℚ) j := by
 unfold rawF iF
 rw [valFactor_cast]
 rfl
lemma extra_int (raw:Fin 137→ℤ)(r:ℤ)(sh:Fin 4→Nat)(n:Fin 81):
 ∃ z:ℤ,(z:ℚ)=physicalExtraShift (r:ℚ) (rawF raw (r:ℚ)) sh n.val:=by
 choose e he using fun i:Fin 82=>srcE_int raw r i
 refine ⟨∑ i:Fin (n.val+1),((-1:ℤ)^i.val*∏ j:Fin 4,momAt r (iF raw r j) (i.val+sh j))* e ⟨n.val-i.val,by omega⟩,?_⟩
 unfold physicalExtraShift
 rw [Int.cast_sum]
 apply Finset.sum_congr rfl
 intro i _
 simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_prod]
 rw [he,srcE_old_exact]
 congr 2
 apply Finset.prod_congr rfl
 intro j _
 change (Int.castRingHom ℚ) (momAt r (iF raw r j) (i.val+sh j))=_
 rw [actual_momAt_map,intF]
 rfl
lemma v2_int (raw:Fin 137→ℤ)(r:ℤ)(j:Fin 4)(i:Fin 81):∃ z:ℤ,(z:ℚ)=V2Array raw (r:ℚ) j i:=by
 rw [V2Array_exact]
 exact extra_int raw r (shAt j 2) i
lemma v3_int (raw:Fin 137→ℤ)(r:ℤ)(j:Fin 4)(i:Fin 81):∃ z:ℤ,(z:ℚ)=V3Array raw (r:ℚ) j i:=by
 rw [V3Array_exact]
 exact extra_int raw r (shAt j 3) i
lemma srem_int (a b c d:Fin 81→ℚ)(e:Fin 82→ℚ)(i:Nat)
 (ha:∀j,∃ x:ℤ,(x:ℚ)=a j)(hb:∀j,∃ x:ℤ,(x:ℚ)=b j)
 (hc:∀j,∃ x:ℤ,(x:ℚ)=c j)(hd:∀j,∃ x:ℤ,(x:ℚ)=d j)
 (he:∀j,∃ x:ℤ,(x:ℚ)=e j):
 ∃ z:ℤ,(z:ℚ)=sremReg a b c d e i:=by
 choose A hA using ha
 choose B hB using hb
 choose C hC using hc
 choose D hD using hd
 choose E hE using he
 refine ⟨sremReg A B C D E i,?_⟩
 change (Int.castRingHom ℚ) (sremReg A B C D E i)=_
 rw [sremMap]
 have hA':(Int.castRingHom ℚ) ∘ A = a:=funext hA
 have hB':(Int.castRingHom ℚ) ∘ B = b:=funext hB
 have hC':(Int.castRingHom ℚ) ∘ C = c:=funext hC
 have hD':(Int.castRingHom ℚ) ∘ D = d:=funext hD
 have hE':(Int.castRingHom ℚ) ∘ E = e:=funext hE
 rw [hA',hB',hC',hD',hE']
lemma s1_int (raw:Fin 137→ℤ)(r:ℤ)(j:Fin 4)(i:Fin 80):∃ z:ℤ,(z:ℚ)=S1Array raw (r:ℚ) j i:=by
 unfold S1Array
 exact srem_int _ _ _ _ _ _ (srcW_int _ _ _) (srcW_int _ _ _) (srcW_int _ _ _) (v2_int _ _ _) (srcE_int _ _)
lemma s2_int (raw:Fin 137→ℤ)(r:ℤ)(j:Fin 4)(i:Fin 80):∃ z:ℤ,(z:ℚ)=S2Array raw (r:ℚ) j i:=by
 unfold S2Array
 exact srem_int _ _ _ _ _ _ (srcW_int _ _ _) (v2_int _ _ _) (srcW_int _ _ _) (v3_int _ _ _) (srcE_int _ _)
lemma cW2 (v:Fin 137→ℤ)(j:Fin 4):Centered (w2 v j):=by
 apply centered_tape
 unfold w2
 apply T_int
 rw [r_exact]
 exact v2_int _ _ _
lemma cW3 (v:Fin 137→ℤ)(j:Fin 4):Centered (w3 v j):=by
 apply centered_tape
 unfold w3
 apply T_int
 rw [r_exact]
 exact v3_int _ _ _
lemma cE1 (v:Fin 137→ℤ)(j:Fin 4):Centered (e1 v j):=by
 apply centered_tape
 unfold e1
 apply T_int
 rw [r_exact]
 exact s1_int _ _ _
lemma cE2 (v:Fin 137→ℤ)(j:Fin 4):Centered (e2 v j):=by
 apply centered_tape
 unfold e2
 apply T_int
 rw [r_exact]
 exact s2_int _ _ _
#print axioms cW2
#print axioms cW3
#print axioms cE1
#print axioms cE2
end AtlasD6ActualIntegerAux
