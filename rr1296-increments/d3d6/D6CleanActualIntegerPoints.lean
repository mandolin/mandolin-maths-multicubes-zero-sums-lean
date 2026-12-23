import D6CleanActualIntegerTau
namespace AtlasD6ActualIntegerPoints
open AtlasD6ActualIntegerTau AtlasD6ActualIntegerStartup AtlasD6ActualIntegerAux AtlasD6ActualIntegerNu AtlasD6ActualSixNu AtlasD6ActualSpectrumPair AtlasD6PhysicalPairLaw AtlasD6ActualCofWitness AtlasD6ActualLowerSession AtlasSixBridge AtlasEmbed AtlasRaw137 AtlasJbaseWrap
open D6Tag1ActualUpperPorts D6Tag1CofactorPoint GammaActualRawAST.Cof137
lemma cof_mu (v:Fin 137→ℤ)(j:Fin 4):IsInt (16*(cofs v).mu j):=cNu v _ (ctt v j _ (cW1 v j))
lemma cof_sig (v:Fin 137→ℤ)(j:Fin 4):IsInt (16*(cofs v).sig j):=cNu v _ (ctt v j _ (cW0 v))
lemma cof_lam (v:Fin 137→ℤ)(j:Fin 4):IsInt (16*(cofs v).lam j):=cNu v _ (cW1 v j)
lemma cof_b (v:Fin 137→ℤ)(j:Fin 4):IsInt (16*(cofs v).b j):=cNu v _ (cW0 v)
lemma cof_Q (v:Fin 137→ℤ)(j:Fin 4)(i:Fin 6):IsInt (256*(cofs v).Q j i):=by
 have w0:=cW0 v
 have w1:=cW1 v j
 have t0:=ctt v j _ w0
 have t1:=ctt v j _ w1
 fin_cases i
 · exact cQ v _ _ _ _ _ t1 t1 w1 (css v j _ w1) cZero
 · exact cQ v _ _ _ _ _ t1 t0 w1 (css v j _ w0) cZero
 · exact cQ v _ _ _ _ _ t0 t0 w0 (css v j _ w0) cZero
 · exact cQ v _ _ _ _ _ w1 t1 w0 (ctt v j _ (cW2 v j)) (ctt v j _ (cE1 v j))
 · exact cQ v _ _ _ _ _ w1 (ctt v j _ (cW2 v j)) w0 (ctt v j _ (cW3 v j)) (ctt v j _ (cE2 v j))
 · exact cQ v _ _ _ _ _ w1 t0 w0 t1 cZero
lemma r_int (v:Fin 137→ℤ):IsInt (cofs v).R:=by
 refine ⟨rInt v,?_⟩
 exact r_exact v
lemma ofInt (x:ℤ):IsInt (x:ℚ):=⟨x,rfl⟩
lemma ipow {x:ℚ}(h:IsInt x)(n:Nat):IsInt (x^n):=by obtain ⟨a,rfl⟩:=h;exact ⟨a^n,by simp⟩
lemma ineg {x:ℚ}(h:IsInt x):IsInt (-x):=by obtain ⟨a,rfl⟩:=h;exact ⟨-a,by simp⟩
lemma block_actual (v:Fin 137→ℤ)(j:Fin 4):
 AtlasD6PolyPoints364.mapBlock (Int.castRingHom ℚ) (GammaActualRawAST.Cof137.readBlock v j)=GammaActualRawAST.Cof137.readBlock (fun k=>(v k:ℚ)) j :=
 AtlasD6PolyPoints364.block_map _ v j
lemma block_entries (v:Fin 137→ℤ)(j:Fin 4):
 let B:=GammaActualRawAST.Cof137.readBlock (fun k=>(v k:ℚ)) j
 IsInt B.t ∧ IsInt B.n ∧ IsInt B.P ∧ IsInt B.Y ∧ IsInt B.Z ∧ IsInt B.L ∧ IsInt B.N := by
  rw [←block_actual]
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩
lemma fact_entries (v:Fin 137→ℤ)(j:Fin 4):
 let B:=GammaActualRawAST.Cof137.readBlock (fun k=>(v k:ℚ)) j
 let F:=valFactor (cofs v).R (factorK j) B
 IsInt F.c ∧ IsInt F.B ∧ IsInt F.a ∧ IsInt F.d := by
 dsimp only
 rw [←block_actual]
 have hr:rInt v=(rInt v:ℤ):=rfl
 have hRq:(cofs v).R=(rInt v:ℚ):=r_exact v
 rw [hRq]
 have hF:=AtlasCofSpectral.valFactor_cast (rInt v) (factorK j) (GammaActualRawAST.Cof137.readBlock v j)
 simp only [show AtlasD6PolyPoints364.mapBlock (Int.castRingHom ℚ) (GammaActualRawAST.Cof137.readBlock v j)=AtlasCofSpectral.blockCast (GammaActualRawAST.Cof137.readBlock v j) from rfl,hF]
 exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩
lemma cof_points (v:Fin 137→ℤ)(j:Fin 4):
 let P:=cofactorFourPorts (fun k=>(v k:ℚ)) (cofs v)
 IsInt (P.x j).num ∧ IsInt (P.y j).num ∧ IsInt (P.z j).num ∧ IsInt (P.E j).num := by
 let B:=GammaActualRawAST.Cof137.readBlock (fun k=>(v k:ℚ)) j
 let R:=(cofs v).R
 let F:=valFactor R (factorK j) B
 obtain ⟨ht,hn,hP,hY,hZ,hL,hN⟩:=block_entries v j
 obtain ⟨hc,hBj,ha,hd⟩:=fact_entries v j
 have hr:=r_int v
 have hm:=cof_mu v j
 have hs:=cof_sig v j
 have hl:=cof_lam v j
 have hb:=cof_b v j
 have hk:IsInt (factorK j:ℚ):=ofInt _
 have h3:IsInt (3:ℚ):=ofInt 3
 let aa:ℚ:=(R*B.P)^3+(factorK j:ℚ)*(R*B.Z)^3
 let ab:ℚ:= -3*F.d*R*R*(B.P*B.P*B.L+(factorK j:ℚ)*B.Z*B.Z*B.N)
 let ac:ℚ:=3*F.d*F.d*R*(B.P*B.L*B.L+(factorK j:ℚ)*B.Z*B.N*B.N)
 let ad:ℚ:= -F.d^3*(B.L^3+(factorK j:ℚ)*B.N^3)
 have haa:IsInt aa:=(ipow (hr.mul hP) 3).add (hk.mul (ipow (hr.mul hZ) 3))
 have hab:IsInt ab:=((((ineg h3).mul hd).mul hr).mul hr).mul (((hP.mul hP).mul hL).add (((hk.mul hZ).mul hZ).mul hN))
 have hac:IsInt ac:=(((h3.mul hd).mul hd).mul hr).mul (((hP.mul hL).mul hL).add (((hk.mul hZ).mul hN).mul hN))
 have had:IsInt ad:=(ineg (ipow hd 3)).mul ((ipow hL 3).add (hk.mul (ipow hN 3)))
 refine ⟨?_,?_,?_,?_⟩
 · change IsInt (16*(R*B.P*(cofs v).mu j-F.d*B.L*(cofs v).sig j))
   have H:=((hr.mul hP).mul hm).sub ((hd.mul hL).mul hs)
   convert H using 1 <;> ring
 · change IsInt (16*(B.Y*(cofs v).lam j))
   have H:=hY.mul hl
   convert H using 1 <;> ring
 · change IsInt (16*(R*B.Z*(cofs v).mu j-F.d*B.N*(cofs v).sig j))
   have H:=((hr.mul hZ).mul hm).sub ((hd.mul hN).mul hs)
   convert H using 1 <;> ring
 · change IsInt (4096*wrapEc aa ab ac ad F.d F.c R F.B ((cofs v).mu j) ((cofs v).sig j) ((cofs v).lam j) ((cofs v).b j) ((cofs v).Q j 0) ((cofs v).Q j 1) ((cofs v).Q j 2) ((cofs v).Q j 3) ((cofs v).Q j 4) ((cofs v).Q j 5))
   exact wrapEc_int _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ haa hab hac had hd hc hr hBj hm hs hl hb (cof_Q v j 0) (cof_Q v j 1) (cof_Q v j 2) (cof_Q v j 3) (cof_Q v j 4) (cof_Q v j 5)
#print axioms cof_Q
#print axioms cof_points
end AtlasD6ActualIntegerPoints
