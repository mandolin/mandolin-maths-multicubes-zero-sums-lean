import D6SourceMultiActualRawCursorPad
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6ActualNeutral
def laneLiveAt {m:Nat}(live:Fin m→Bool)(i:Nat):Nat :=
 if h:i<m then if live ⟨i,h⟩ then 1 else 0 else 0
def livePrefix {m:Nat}(live:Fin m→Bool)(i:Nat):Nat:=
 ∑ k ∈ Finset.range i,laneLiveAt live k
def mixedPrefix {m:Nat}(live:Fin m→Bool)(i:Nat):Nat:=120*i+6*livePrefix live i
def mixedSize {m:Nat}(live:Fin m→Bool):Nat:=137*m+mixedPrefix live m+57+44*m+19
lemma mixedPrefix_succ {m:Nat}(live:Fin m→Bool)(i:Fin m):
 mixedPrefix live (i.val+1)=mixedPrefix live i.val+(if live i then 126 else 120):=by
 unfold mixedPrefix livePrefix
 rw [Finset.sum_range_succ]
 simp only [laneLiveAt,dif_pos i.isLt,Fin.eta]
 cases h:live i <;> simp [h] <;> omega
lemma mixedPrefix_mono {m:Nat}(live:Fin m→Bool):Monotone (mixedPrefix live):=by
 intro a b hab
 unfold mixedPrefix livePrefix
 have h:∑ k∈Finset.range a,laneLiveAt live k ≤ ∑ k∈Finset.range b,laneLiveAt live k:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun _ _ _=>Nat.zero_le _)
 omega
theorem mixedSize_count {m:Nat}(live:Fin m→Bool):mixedSize live=301*m+76+6*livePrefix live m:=by
 unfold mixedSize mixedPrefix
 omega
def mixedLowerReadNat {m:Nat}(live:Fin m→Bool)(i:Fin m)(j:Fin 364):Option Nat:=
 if j.val<137 then some (137*i.val+j.val)
 else if j.val<143 then
   if live i then some (137*m+mixedPrefix live i.val+j.val-137) else none
 else if j.val<263 then
   some (137*m+mixedPrefix live i.val+(if live i then 6 else 0)+j.val-143)
 else none
theorem mixedLowerRead_bound {m:Nat}(live:Fin m→Bool)(i:Fin m)(j:Fin 364)(k:Nat)(h:mixedLowerReadNat live i j=some k):k<mixedSize live:=by
 have hs:=mixedPrefix_succ live i
 have hm:=mixedPrefix_mono live (show i.val+1≤m by omega)
 unfold mixedLowerReadNat at h
 split at h
 · simp only [Option.some.injEq] at h
   unfold mixedSize
   omega
 · split at h
   · split at h
     · simp only [Option.some.injEq] at h
       unfold mixedSize
       omega
     · contradiction
   · split at h
     · simp only [Option.some.injEq] at h
       unfold mixedSize
       cases hL:live i <;> simp [hL] at h hs <;> omega
     · contradiction
def mixedRawPad {m:Nat}(live:Fin m→Bool)(r:Fin (mixedSize live)→ℤ):MultiRaw m→ℤ:=
 Sum.elim (fun p=>match h:mixedLowerReadNat live p.1 p.2 with
   | none=>neutral p.2
   | some k=>r ⟨k,mixedLowerRead_bound live p.1 p.2 k h⟩)
   (fun k=>r ⟨137*m+mixedPrefix live m+k.val,by unfold mixedSize;omega⟩)
def mixedLateRaw {m:Nat}(live:Fin m→Bool)(r:Fin (mixedSize live)→ℤ)(k:Fin 19):ℤ:=
 r ⟨137*m+mixedPrefix live m+57+44*m+k.val,by unfold mixedSize;omega⟩
theorem mixedRawPad_active {m:Nat}(live:Fin m→Bool)(r:Fin (mixedSize live)→ℤ)(i:Fin m)(j:Fin 364)(k:Nat)(h:mixedLowerReadNat live i j=some k):
 localRawRead (mixedRawPad live r) i j=r ⟨k,mixedLowerRead_bound live i j k h⟩:=by
  simp only [localRawRead,mixedRawPad,Sum.elim_inl]
  split
  · simp_all
  · rename_i l hl
    have e:l=k:=Option.some.inj (hl.symm.trans h)
    subst l
    rfl
theorem mixedRawPad_dummy {m:Nat}(live:Fin m→Bool)(r:Fin (mixedSize live)→ℤ)(i:Fin m)(j:Fin 364)(h:mixedLowerReadNat live i j=none):
 localRawRead (mixedRawPad live r) i j=neutral j:=by simp only [localRawRead,mixedRawPad,Sum.elim_inl];split <;> first | rfl | simp_all | congr 1;omega
theorem mixedLateRaw_last {m:Nat}(live:Fin m→Bool)(r:Fin (mixedSize live)→ℤ):mixedLateRaw live r 18=r ⟨mixedSize live-1,by unfold mixedSize;omega⟩:=by
 unfold mixedLateRaw
 congr 1 <;> unfold mixedSize <;> omega
#print axioms mixedSize_count
#print axioms mixedLowerRead_bound
#print axioms mixedRawPad_active
#print axioms mixedLateRaw_last
end AtlasD6SourceMultiCRT