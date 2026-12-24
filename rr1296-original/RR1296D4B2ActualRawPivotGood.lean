import RR1296D4B2ActualPivotReduction
namespace RR1296D4B2ActualRawPivotGood
open RR1296D4B2SourceLocalRat RR1296D4B2MasterModSample RR1296D4B2MasterRawSixEval RR1296D4B2MasterFastRawMul RR1296D4B2ActualFixedRawAdj RR1296D4B2ActualPivotReduction
set_option maxHeartbeats 1500000
def goodRaw (a:Raw):Prop:=∀k,good (a k)
lemma goodRaw_mul (a b:Raw)(ha:goodRaw a)(hb:goodRaw b):goodRaw (fastMul a b):=by
 intro k
 let A:Fin 6→localSubring:=fun j=>⟨a j,ha j⟩
 let B:Fin 6→localSubring:=fun j=>⟨b j,hb j⟩
 have E:((gm6 A B k:localSubring):ℚ)=gm6 a b k:=by simpa [A,B] using map_gm6 localSubring.subtype A B k
 change good (gm6 a b k)
 rw [←E]
 exact (gm6 A B k).property
lemma goodRaw_sub (a b:Raw)(ha:goodRaw a)(hb:goodRaw b):goodRaw (a-b):=by
 intro k
 change good (a k-b k)
 rw [sub_eq_add_neg]
 exact good_add (a k) (-(b k)) (ha k) (good_neg _ (hb k))
def sourceInv (a:Raw):Raw:=fun k=>sourceAdj a k/sourceN a
lemma sourceInv_good (a:Raw)(ha:goodRaw a)
 (hN:RR1296D4B2PivotAuditNormFactors.srcN (fun k=>modRat (a k))≠0):
 goodRaw (sourceInv a):=by
 intro k
 exact actual_four_pivot_inverse_p_good a ha hN k
variable {f n:Nat}
def RawM := Fin f→Fin n→Raw
def rawSwap (M:RawM (f:=f) (n:=n))(t k:Fin f):RawM (f:=f) (n:=n):=fun r j=>M ((Equiv.swap t k) r) j
def rawScale (M:RawM (f:=f) (n:=n))(t:Fin f)(j:Fin n):RawM (f:=f) (n:=n):=
 fun r c=>if r=t then fastMul (M r c) (sourceInv (M t j)) else M r c
def rawClear (M:RawM (f:=f) (n:=n))(t:Fin f)(j:Fin n):RawM (f:=f) (n:=n):=
 fun r c=>if r=t then M r c else M r c-fastMul (M r j) (M t c)
def rawPivot (M:RawM (f:=f) (n:=n))(t k:Fin f)(j:Fin n):RawM (f:=f) (n:=n):=
 rawClear (rawScale (rawSwap M t k) t j) t j
lemma source_actual_pivot_good (M:RawM (f:=f) (n:=n))(t k:Fin f)(j:Fin n)
 (hM:∀r c,goodRaw (M r c))
 (hN:RR1296D4B2PivotAuditNormFactors.srcN (fun z=>modRat (M k j z))≠0):
 ∀r c,goodRaw (rawPivot M t k j r c):=by
 let A:=rawSwap M t k
 let B:=rawScale A t j
 have hA:∀r c,goodRaw (A r c):=by intro r c;exact hM ((Equiv.swap t k) r) c
 have hP:A t j=M k j:=by simp [A,rawSwap]
 have hInv:goodRaw (sourceInv (A t j)):=by rw [hP];exact sourceInv_good _ (hM k j) hN
 have hB:∀r c,goodRaw (B r c):=by
  intro r c
  by_cases hr:r=t
  · simpa only [B,rawScale,if_pos hr] using goodRaw_mul _ _ (hA r c) hInv
  · simpa only [B,rawScale,if_neg hr] using hA r c
 intro r c
 change goodRaw (rawClear B t j r c)
 by_cases hr:r=t
 · simpa only [rawClear,if_pos hr] using hB r c
 · simpa only [rawClear,if_neg hr] using goodRaw_sub _ _ (hB r c) (goodRaw_mul _ _ (hB r j) (hB t c))
#print axioms goodRaw_mul
#print axioms source_actual_pivot_good
end RR1296D4B2ActualRawPivotGood

