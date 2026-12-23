import D6CleanQBase
namespace AtlasD6PackedRead
open AtlasD6TowerRecursion AtlasD6NeutralNorm D6Tag1DnormActual D6ActualJbase
variable {S B:Type*}[CommRing S][CommRing B]
lemma read_zero {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f): h.read 0=0 := by
 have ha:=h.read_add 0 0
 simp only [zero_add] at ha
 exact (add_left_cancel (show h.read 0 + 0 = h.read 0 + h.read 0 by simpa only [add_zero] using ha)).symm
lemma read_sum {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f){ι:Type*}(s:Finset ι)(X:ι→Fin (2^k)→S):
 h.read (∑ i∈s,X i)=∑ i∈s,h.read (X i) := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [read_zero h]
 | insert a s ha ih => simp only [Finset.sum_insert ha,h.read_add,ih]
lemma unit_base (d:Nat→S)(f:S→+*B): (baseTape d f).read (unity 0)=1 := by
 simp [baseTape,unity]
lemma unit_extend {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(hu:h.read (unity k)=1):
 (extendTape h).read (unity (k+1))=1 := by
 apply QuadraticAlgebra.ext
 · change h.read (lower k (unity (k+1)))=1
   rw [lower_unity,hu]
 · change h.read (upper k (unity (k+1)))=0
   rw [upper_unity,read_zero]
noncomputable def unit_four (d:Nat→S)(f:S→+*B) :=
 unit_extend (extendTape (extendTape (extendTape (baseTape d f))))
 (unit_extend (extendTape (extendTape (baseTape d f)))
  (unit_extend (extendTape (baseTape d f)) (unit_extend (baseTape d f) (unit_base d f))))
#print axioms read_zero
#print axioms read_sum
#print axioms unit_four
end AtlasD6PackedRead


namespace AtlasD6PhysicalTapeEncoded
open AtlasSixBridge AtlasD6PolyQ D6Tag1DnormActual AtlasRaw137
abbrev W := AtlasSixBridge.W
lemma dmask_scalar (raw:Fin 137→ℤ)(m:Fin 16):
 scalar (srcDs raw (exactStart raw).r m.val)=maskPrefix (normInputs raw).2.1 4 m.val := by
 unfold srcDs
 rw [dif_pos m.isLt]
 change scalar (rawDs raw (exactStart raw).r m)=maskPrefix (fun i=>scalar ((rawT raw i)^2+(exactStart raw).r*rawN raw i)) 4 m.val
 rw [scalar_mask,ds_mask]
lemma encode_dmul (raw:Fin 137→ℤ)(X Y:Fin 16→Fin 6→ℚ):
 (fun m=>enc (AtlasXorPower.dmul AtlasSix.mul (srcDs raw (exactStart raw).r) X Y m)) =
 mulAt (normInputs raw).2.1 4 (fun m=>enc (X m)) (fun m=>enc (Y m)) := by
 funext m
 let ds:=srcDs raw (exactStart raw).r
 have H:AtlasXorPower.dmul AtlasSix.mul ds X Y m=∑ i:Fin 16,∑ j:Fin 16,
   if i.val^^^j.val=m.val then ds (i.val&&&j.val) • AtlasSix.mul (X i) (Y j) else 0 := by
   funext k
   simp only [AtlasXorPower.dmul,Finset.sum_apply]
   apply Finset.sum_congr rfl;intro i _
   apply Finset.sum_congr rfl;intro j _
   split_ifs <;> simp
 change enc (AtlasXorPower.dmul AtlasSix.mul ds X Y m)=_
 rw [H,enc_sum]
 simp_rw [enc_sum]
 unfold mulAt
 apply Finset.sum_congr rfl;intro i _
 apply Finset.sum_congr rfl;intro j _
 have hE:(xorMask 4 i j=m) ↔ i.val^^^j.val=m.val := by rw [Fin.ext_iff];rfl
 unfold mulK
 by_cases h:i.val^^^j.val=m.val
 · simp only [h,if_true,hE.mpr h,enc_smul,enc_mul]
   rw [show scalar (ds (i.val&&&j.val))=maskPrefix (normInputs raw).2.1 4 (i.val&&&j.val) from dmask_scalar raw (andMask 4 i j)]
   ring
 · have hh:¬xorMask 4 i j=m:=fun e=>h (hE.mp e)
   simp [h,hh,enc_zero]
#print axioms encode_dmul
end AtlasD6PhysicalTapeEncoded
