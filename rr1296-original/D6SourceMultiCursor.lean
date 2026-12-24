import D6SourceGeneralLabelWeightedGamma
set_option linter.all false
namespace AtlasD6SourceMultiCursor
def slotSize (fixed:Bool):Nat:=if fixed then 126 else 120
def lowerSize (same:Bool):Nat:=if same then 47 else 137
def slotsTotal (tags:List Bool):Nat:=(tags.map slotSize).sum
def multiPrefix (same:Bool)(tags:List Bool):Nat:=lowerSize same*tags.length+slotsTotal tags
def upperSize (m:Nat):Nat:=57+44*m
def totalRaw (same:Bool)(tags:List Bool):Nat:=multiPrefix same tags+upperSize tags.length
def slotStart (same:Bool)(tags:List Bool)(i:Nat):Nat:=lowerSize same*tags.length+slotsTotal (tags.take i)
def g0Start (same:Bool)(tags:List Bool):Nat:=multiPrefix same tags
def invStart (same:Bool)(tags:List Bool)(i:Nat):Nat:=g0Start same tags+11+2*i
def gTailStart (same:Bool)(tags:List Bool):Nat:=g0Start same tags+11+2*tags.length
def alphaStart (same:Bool)(tags:List Bool)(i:Nat):Nat:=gTailStart same tags+9+42*i
def phiStart (same:Bool)(tags:List Bool):Nat:=gTailStart same tags+9+42*tags.length
def normStart (same:Bool)(tags:List Bool):Nat:=phiStart same tags+33
theorem cursor_end (same:Bool)(tags:List Bool):normStart same tags+4=totalRaw same tags:=by
 unfold normStart phiStart gTailStart g0Start totalRaw upperSize;omega
theorem inverse_slot_disjoint (same:Bool)(tags:List Bool)(i:Nat)(hi:i<tags.length):
 invStart same tags i+2≤gTailStart same tags:=by unfold invStart gTailStart;omega
theorem alpha_slot_disjoint (same:Bool)(tags:List Bool)(i:Nat)(hi:i<tags.length):
 alphaStart same tags i+42≤phiStart same tags:=by unfold alphaStart phiStart;omega
theorem fixedCount (tags:List Bool):
 slotsTotal tags=120*tags.length+6*(tags.count true):=by
 induction tags with
 | nil=>rfl
 | cons t ts ih=>cases t <;> simp [slotsTotal,slotSize,List.count_cons] at ih ⊢ <;> omega
theorem actual_eight_count (tags:List Bool)(h:tags.length=8):totalRaw false tags=2465+6*(tags.count true):=by
 unfold totalRaw multiPrefix upperSize lowerSize
 rw [fixedCount,h]; norm_num;omega
theorem actual_single_nonzero:totalRaw false [true]=364:=by decide
theorem actual_single_zero:totalRaw false [false]=358:=by decide
theorem actual_single_same_zero:totalRaw true [false]=268:=by decide
-- All nonzero slots: a 263-coordinate local lower source includes its 137-residue input.
def fixedLowerRead {m:Nat}(i:Fin m)(j:Fin 263):Fin (137*m+126*m+57+44*m):=
 ⟨if j.val<137 then 137*i.val+j.val else 137*m+126*i.val+(j.val-137),by
  have hi:=i.isLt;have hj:=j.isLt;split_ifs <;> omega⟩
theorem fixedLowerRead_injective {m:Nat}(i:Fin m):Function.Injective (fixedLowerRead i):=by
 intro a b h
 have he:=congrArg Fin.val h
 simp only [fixedLowerRead] at he
 have hi:=i.isLt;have ha:=a.isLt;have hb:=b.isLt
 apply Fin.ext
 split_ifs at he <;> omega
theorem fixedLowerRead_disjoint {m:Nat}(i k:Fin m)(h:i≠k)(a b:Fin 263):
 fixedLowerRead i a≠fixedLowerRead k b:=by
 intro he
 have e:=congrArg Fin.val he
 simp only [fixedLowerRead] at e
 have hi:=i.isLt;have hk:=k.isLt;have ha:=a.isLt;have hb:=b.isLt
 have hn:i.val≠k.val:=fun en=>h (Fin.ext en)
 split_ifs at e <;> omega
#print axioms cursor_end
#print axioms actual_eight_count
#print axioms fixedLowerRead_disjoint
end AtlasD6SourceMultiCursor