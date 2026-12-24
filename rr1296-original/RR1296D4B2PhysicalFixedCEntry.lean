import RR1296D4B2OldRowsCNonQuartic
import RR1296D4B2OldQuarticRowsExact
namespace RR1296D4B2PhysicalFixedCEntry
open Matrix Polynomial GammaActualAllFixedNat RR1296D4B2OldRowsPhysicalMatrix RR1296D4B2OldRowsCNonQuartic RR1296D4B2OldQuarticRowsExact Multicubes
variable {K ι:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1200000
def descriptor {u:K}{x:Tag}(r:FixedRow u x):Nat×Nat:=
 match r with
 | .g1 _ k=>(0,k.val)
 | .g2 _ k=>(1,k.val)
 | .g3 _ t b=>(2,2*t.val+b.val)
 | .g4 _ t b=>(3,2*t.val+b.val)
 | .g5 b=>(4,b.val)
 | .g6a b=>(5,2*b.val)
 | .g6b b=>(5,2*b.val+1)
 | .g7v _ k=>(6,k.val)
 | .g7t _ k=>(6,4+k.val)
 | .g8v _ k=>(7,k.val)
 | .g8t _ k=>(7,4+k.val)
 | .g9 b=>(8,b.val)
lemma descriptor_lt9 {u:K}{x:Tag}(r:FixedRow u x):(descriptor r).1<9:=by cases r <;> simp [descriptor]
lemma oldEntry_C_all (u i:K)(x:Tag)(ab:ι→Nat×Nat)(r:FixedRow u x)(j:ι)(hs:x.n≤23):
 oldEntry u i x ab r j=rrChartFixedEntry u i x.n ⟨(descriptor r).1,descriptor_lt9 r⟩ (descriptor r).2 (ab j).1 (ab j).2:=by
 obtain ⟨A,B,E,F,G,H⟩:=old_simple_entry_C u i x ab j hs
 obtain ⟨C,D⟩:=old_weier_entry_C u i x ab j
 cases r with
 | g1 h k=>exact A h k
 | g2 h k=>exact B h k
 | g3 h t b=>exact C h t b
 | g4 h t b=>exact D h t b
 | g5 b=>exact E b
 | g6a b=>exact F b
 | g6b b=>exact G b
 | g7v h k=>exact (quartic_C_entry u i x false ab j k).1
 | g7t h k=>exact (quartic_C_entry u i x false ab j k).2
 | g8v h k=>exact (quartic_C_entry u i x true ab j k).1
 | g8t h k=>exact (quartic_C_entry u i x true ab j k).2
 | g9 b=>exact H b
lemma physicalFixed_C_entry (u i:K)(x:Tag)(ab:ι→Nat×Nat)(r:FixedRow u x)(j:ι)(hs:x.n≤23)
 (xx yy:Fin 4→K):
 physicalFixed u i x ab r j=rrChartEntry u i xx yy x.n (descriptor r) (ab j)*((2:K)^(ab j).1*32^(ab j).2):=by
 unfold physicalFixed rrChartEntry
 rw [dif_pos (descriptor_lt9 r),oldEntry_C_all u i x ab r j hs]
#print axioms oldEntry_C_all
#print axioms physicalFixed_C_entry
end RR1296D4B2PhysicalFixedCEntry

