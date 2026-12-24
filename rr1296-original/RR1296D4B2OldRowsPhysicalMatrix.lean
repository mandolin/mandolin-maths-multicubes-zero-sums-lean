import RR1296D4B2GenericOldRowsLinear
namespace RR1296D4B2OldRowsPhysicalMatrix
open Matrix Polynomial GammaActualAllFixedNat GammaActualSmallMasterFibres
open GammaActualQuarticChartFixed
variable {K ι:Type*}[Field K][CharZero K][Fintype ι]
set_option maxHeartbeats 1500000
inductive FixedRow (u:K)(x:Tag) where
 | g1 : x.b0=true → Fin 3 → FixedRow u x
 | g2 : x.b1=true → Fin 3 → FixedRow u x
 | g3 : x.b2=true → Fin 3 → Fin 2 → FixedRow u x
 | g4 : x.b3=true → Fin 3 → Fin 2 → FixedRow u x
 | g5 : Fin x.b4 → FixedRow u x
 | g6a : Fin x.b5 → FixedRow u x
 | g6b : Fin x.b5 → FixedRow u x
 | g7v : 1≤x.b6 → Fin (oldD (masterQuarticD u false)).natDegree → FixedRow u x
 | g7t : 2≤x.b6 → Fin (oldD (masterQuarticD u false)).natDegree → FixedRow u x
 | g8v : 1≤x.b7 → Fin (oldD (masterQuarticD u true)).natDegree → FixedRow u x
 | g8t : 2≤x.b7 → Fin (oldD (masterQuarticD u true)).natDegree → FixedRow u x
 | g9 : Fin x.l → FixedRow u x
noncomputable def oldEntry (u i:K)(x:Tag)(ab:ι→Nat×Nat)(r:FixedRow u x)(j:ι):K:=
 match r with
 | .g1 _ k=>if (ab j).1=k.val then (-u/2)^(ab j).2 else 0
 | .g2 _ k=>if 23-((ab j).1+(23-x.n))-2*(ab j).2=k.val then (u/2)^(ab j).2 else 0
 | .g3 _ t b=>GammaActualTwoPulledBack.Source.masterEntry
      (GammaActualTwoPulledBack.Source.oldPair (GammaActualTwoPulledBack.Source.a0 u i)) ab t b j
 | .g4 _ t b=>GammaActualTwoPulledBack.Source.masterEntry
      (GammaActualTwoPulledBack.pairPoly (GammaActualTwoPulledBack.Source.a0 u i)) ab t b j
 | .g5 b=>if (ab j).2=b.val then (-1:K)^(ab j).1 else 0
 | .g6a b=>if (ab j).2=b.val then ramA (ab j).1 else 0
 | .g6b b=>if (ab j).2=b.val then ramB (ab j).1 else 0
 | .g7v _ k=>masterQuarticValues u false ab k j
 | .g7t _ k=>masterQuarticTangents u false ab k j
 | .g8v _ k=>masterQuarticValues u true ab k j
 | .g8t _ k=>masterQuarticTangents u true ab k j
 | .g9 b=>if (ab j).2=b.val then 1 else 0
noncomputable def physicalFixed (u i:K)(x:Tag)(ab:ι→Nat×Nat):Matrix (FixedRow u x) ι K:=
 fun r j=>oldEntry u i x ab r j*((2:K)^(ab j).1*32^(ab j).2)
lemma physicalFixed_kernel_rows (u i:K)(x:Tag)(ab:ι→Nat×Nat)(c:ι→K)
 (hs:x.n≤23)(hb4:x.b4≤2)(hb5:x.b5≤2)(hb6:x.b6≤2)(hb7:x.b7≤2)
 (hp:∀j,(ab j).2≤2)(ho:∀j,(ab j).1+2*(ab j).2≤x.n)
 (h:(physicalFixed u i x ab)*ᵥc=0):OldRows u i x ab c:=by
 have E(r:FixedRow u x):∑j,legacyWeight ab c j*oldEntry u i x ab r j=0:=by
  have H:=congrFun h r
  change (∑j,oldEntry u i x ab r j*((2:K)^(ab j).1*32^(ab j).2)*c j)=0 at H
  rw [←H]
  apply Finset.sum_congr rfl;intro j _
  unfold legacyWeight;ring
 refine ⟨hs,hb4,hb5,hb6,hb7,hp,ho,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro b k hk
   simpa [oldEntry,mul_ite] using E (.g1 b ⟨k,hk⟩)
 · intro b k hk
   simpa [oldEntry,mul_ite] using E (.g2 b ⟨k,hk⟩)
 · intro b t k
   simpa only [oldEntry,mul_comm] using E (.g3 b t k)
 · intro b t k
   simpa only [oldEntry,mul_comm] using E (.g4 b t k)
 · intro b hb
   simpa [oldEntry,mul_ite] using E (.g5 ⟨b,hb⟩)
 · intro b hb
   simpa [oldEntry,mul_ite] using E (.g6a ⟨b,hb⟩)
 · intro b hb
   simpa [oldEntry,mul_ite] using E (.g6b ⟨b,hb⟩)
 · intro b k; simpa only [oldEntry] using E (.g7v b k)
 · intro b k; simpa only [oldEntry] using E (.g7t b k)
 · intro b k; simpa only [oldEntry] using E (.g8v b k)
 · intro b k; simpa only [oldEntry] using E (.g8t b k)
 · intro b hb;simpa [oldEntry,mul_ite] using E (.g9 ⟨b,hb⟩)
#print axioms physicalFixed_kernel_rows
end RR1296D4B2OldRowsPhysicalMatrix
