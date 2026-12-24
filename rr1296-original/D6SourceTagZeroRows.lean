import D6SourceGeneralLabelBasis383
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6SourceCell GammaActualAllFixedNat GammaActualKxLane GammaActualFixedBasis GammaActualIntegralFixedHandoff
def zeroTag : Tag := ⟨false,false,false,false,0,0,0,0⟩
theorem zeroTag_rank : labelRank zeroTag = 6 := by decide
theorem zeroTag_n : zeroTag.n=9 := by decide
theorem zeroTag_dH : zeroTag.dH=0 := by decide
theorem zeroTag_exp : tagExp zeroTag=fun _=>0 := by decide
def zeroBasis : LabelBasis (labelRank zeroTag) := fun j k l=>if j.val=k.val ∧ l.val=0 then 1 else 0
theorem zeroTag_basis_oldRows {K:Type*}[Field K][CharZero K](u i:K)(T:LabelBasis (labelRank zeroTag))(z:Fin ((labelRank zeroTag+4)+(labelRank zeroTag+2)+labelRank zeroTag)→K): OldRows u i zeroTag (generalAB (labelRank zeroTag)) z := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  case G9 =>
    intro b h
    have hz:zeroTag.l=0:=by decide
    omega
  all_goals intro h <;> try (cases h)
  all_goals simp [zeroTag,Tag.l,GammaActualAllFixedNat.Tag.d,GammaActualAllFixedNat.flag] at *
#print axioms zeroTag_basis_oldRows
end AtlasD6SourceLabel