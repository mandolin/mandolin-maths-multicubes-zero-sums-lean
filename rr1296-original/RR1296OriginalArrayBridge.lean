import RR1296OriginalArrayExtract
import RR1296PortableCodec
import RR1296PortableProjectionCore
namespace RR1296OriginalArrayBridge
open RR1296OriginalArrayExtract RR1296Portable RR1296PortableCodec
set_option maxRecDepth 100000

def oldArray (g : Nat) : Array (Array (Array Nat)) :=
  if g=0 then cache0 else
  if g=1 then cache1 else
  if g=2 then cache2 else
  if g=3 then cache3 else
  if g=4 then cache4 else
  if g=5 then cache5 else
  if g=6 then cache6 else
  if g=7 then cache7 else cache8

theorem groupArray_eq (g : Nat) : oldArray g = RR1296PortableMother.groupData g := by
  simp only [oldArray, RR1296PortableMother.groupData, literal_group0, literal_group1,
    literal_group2, literal_group3, literal_group4, literal_group5, literal_group6,
    literal_group7, literal_group8]

def oldLiteralPack (g h j : Nat) : Pack :=
  let a := oldArray g
  let lane := fun k : Nat => (((a[h % groupPeriod g]?.getD #[])[j]?.getD #[])[k]?.getD 0 : Int)
  ⟨lane 0, lane 1, lane 2, lane 3, lane 4, lane 5⟩

theorem mother_lookup (g h j : Nat) :
    residue (oldLiteralPack g h j) = motherPack g h j := by
  unfold oldLiteralPack motherPack
  rw [groupArray_eq]

theorem matrix_lookup (k r c : Nat) :
    residue (oldLiteralPack (desc k r).1 (desc k r).2
      (masterIndex k (desc k r).1 c)) = matrixPack k r c := by
  unfold matrixPack
  exact mother_lookup _ _ _

-- This is a true native generic equality, not the imported old Four structure.
-- Supply the six-lane scalar codec of ZMod 100049 to instantiate the result.
def oldNative (C : ScalarCodec R) (g h j : Nat) : Six R :=
  unpack C (oldLiteralPack g h j)

theorem pack_native (C : ScalarCodec R) (g h j : Nat) :
    pack C (oldNative C g h j) = motherPack g h j := by
  unfold oldNative
  rw [pack_unpack, mother_lookup]

theorem packed_matrix_binding (C : ScalarCodec R) (k r c : Nat) :
    pack C (oldNative C (desc k r).1 (desc k r).2
      (masterIndex k (desc k r).1 c)) = matrixPack k r c := by
  rw [pack_native]
  rfl

#print axioms groupArray_eq
#print axioms mother_lookup
#print axioms matrix_lookup
#print axioms pack_native
#print axioms packed_matrix_binding
end RR1296OriginalArrayBridge
