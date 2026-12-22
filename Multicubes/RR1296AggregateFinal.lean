import Multicubes.RR1296AggregateGroup01
import Multicubes.RR1296AggregateGroup02
import Multicubes.RR1296AggregateGroup03
import Multicubes.RR1296AggregateGroup04
import Multicubes.RR1296AggregateGroup05
import Multicubes.RR1296AggregateGroup06
import Multicubes.RR1296AggregateGroup07
import Multicubes.RR1296AggregateGroup08
import Multicubes.RR1296AggregateGroup09
import Multicubes.RR1296AggregateGroup10
import Multicubes.RR1296AggregateGroup11
import Multicubes.RR1296AggregateGroup12
import Multicubes.RR1296AggregateGroup13
import Multicubes.RR1296AggregateGroup14
import Multicubes.RR1296AggregateGroup15
import Multicubes.RR1296AggregateGroup16
import Multicubes.RR1296AggregateGroup17
import Multicubes.RR1296AggregateGroup18
import Multicubes.RR1296AggregateGroup19
import Multicubes.RR1296AggregateGroup20
import Multicubes.RR1296AggregateGroup21
import Multicubes.RR1296AggregateGroup22
import Multicubes.RR1296AggregateGroup23
import Multicubes.RR1296AggregateGroup24
import Multicubes.RR1296AggregateGroup25
import Multicubes.RR1296AggregateGroup26
import Multicubes.RR1296AggregateGroup27
import Multicubes.RR1296AggregateGroup28
import Multicubes.RR1296AggregateGroup29
import Multicubes.RR1296AggregateGroup30
import Multicubes.RR1296AggregateGroup31
import Multicubes.RR1296AggregateGroup32
import Multicubes.RR1296AggregateGroup33
import Multicubes.RR1296AggregateGroup34
import Multicubes.RR1296AggregateGroup35
import Multicubes.RR1296AggregateGroup36
import Multicubes.RR1296AggregateGroup37
import Multicubes.RR1296AggregateGroup38
import Multicubes.RR1296AggregateGroup39
import Multicubes.RR1296AggregateGroup40
import Multicubes.RR1296AggregateGroup41
import Multicubes.RR1296AggregateGroup42
import Multicubes.RR1296AggregateGroup43
import Multicubes.RR1296AggregateGroup44
import Multicubes.RR1296AggregateGroup45
import Multicubes.RR1296AggregateGroup46
import Multicubes.RR1296AggregateGroup47
import Multicubes.RR1296AggregateGroup48
import Multicubes.RR1296AggregateGroup49
import Multicubes.RR1296AggregateGroup50
import Multicubes.RR1296AggregateGroup51
import Multicubes.RR1296AggregateGroup52
import Multicubes.RR1296AggregateGroup53
namespace Multicubes
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rrAllPivotBlocks (q : Fin 54) (r : Fin 24) :
    rrHasSamplePivot (rrIndexedLabel ⟨q.val * 24 + r.val, by have hq := q.isLt; have hr := r.isLt; omega⟩) := by
  fin_cases q
  · simpa only [Fin.val_mk, zero_mul, zero_add] using rrFirst24Indexed r
  · exact rrAggGroup01 r
  · exact rrAggGroup02 r
  · exact rrAggGroup03 r
  · exact rrAggGroup04 r
  · exact rrAggGroup05 r
  · exact rrAggGroup06 r
  · exact rrAggGroup07 r
  · exact rrAggGroup08 r
  · exact rrAggGroup09 r
  · exact rrAggGroup10 r
  · exact rrAggGroup11 r
  · exact rrAggGroup12 r
  · exact rrAggGroup13 r
  · exact rrAggGroup14 r
  · exact rrAggGroup15 r
  · exact rrAggGroup16 r
  · exact rrAggGroup17 r
  · exact rrAggGroup18 r
  · exact rrAggGroup19 r
  · exact rrAggGroup20 r
  · exact rrAggGroup21 r
  · exact rrAggGroup22 r
  · exact rrAggGroup23 r
  · exact rrAggGroup24 r
  · exact rrAggGroup25 r
  · exact rrAggGroup26 r
  · exact rrAggGroup27 r
  · exact rrAggGroup28 r
  · exact rrAggGroup29 r
  · exact rrAggGroup30 r
  · exact rrAggGroup31 r
  · exact rrAggGroup32 r
  · exact rrAggGroup33 r
  · exact rrAggGroup34 r
  · exact rrAggGroup35 r
  · exact rrAggGroup36 r
  · exact rrAggGroup37 r
  · exact rrAggGroup38 r
  · exact rrAggGroup39 r
  · exact rrAggGroup40 r
  · exact rrAggGroup41 r
  · exact rrAggGroup42 r
  · exact rrAggGroup43 r
  · exact rrAggGroup44 r
  · exact rrAggGroup45 r
  · exact rrAggGroup46 r
  · exact rrAggGroup47 r
  · exact rrAggGroup48 r
  · exact rrAggGroup49 r
  · exact rrAggGroup50 r
  · exact rrAggGroup51 r
  · exact rrAggGroup52 r
  · exact rrAggGroup53 r
theorem rrAllIndexedPivots (k : Fin 1296) : rrHasSamplePivot (rrIndexedLabel k) := by
  let q : Fin 54 := ⟨k.val / 24, by have h := k.isLt; omega⟩
  let r : Fin 24 := ⟨k.val % 24, Nat.mod_lt _ (by decide)⟩
  have hk : k = ⟨q.val * 24 + r.val, by have hq := q.isLt; have hr := r.isLt; omega⟩ := by
    apply Fin.ext; dsimp [q, r]; omega
  rw [hk]
  exact rrAllPivotBlocks q r
theorem rrAllSamplePivots : ∀ b : RRLabel, rrHasSamplePivot b :=
  rrAllLabels_of_indexed _ rrAllIndexedPivots
#print axioms rrAllSamplePivots
end Multicubes
