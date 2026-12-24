import RR1296D4B2ActualLowerBankAllNeutral
import RR1296D4B2ActualStartSourceLaws
import RR1296D4B2ActualProjectedKernelRawReverse
import RR1296D4B2ActualStartupRawLocality
namespace RR1296D4B2ActualStartDbankNeutral
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualProjective AtlasD6UniversalStart AtlasD6ActualLowerBank RR1296D4B2ActualStartupRawLocality RR1296D4B2ActualLowerBankAllNeutral RR1296D4B2ActualFixedBaseNeutral
set_option maxHeartbeats 1000000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
lemma actual_start_dbank_neutral (s:Start ℤ)(raw:Fin 364→ℤ)(hp:∀k,k.val<175 → raw k=s.raw k)
 (h137:s.raw 137*s.b+s.raw 138*s.q=1)(h139:s.raw 139+s.raw 140*s.q=1)
 (h181:raw 181+raw 182*s.q=1)
 (hLower:lower one s.raw s.q (fun j=>(s.pts.x j).num) (fun j=>(s.pts.y j).num) (fun j=>(s.pts.z j).num)=one):
 dbank {s with raw:=raw} one=one:=by
 have B137:b137 {s with raw:=raw} one=one:=by
  funext k;unfold b137;dsimp only
  split_ifs with h h'
  · rw [hp 137 (by decide),hp 138 (by decide)];exact h137
  · rw [hp 139 (by decide),hp 140 (by decide)];exact h139
  · rfl
 have B181:b181 {s with raw:=raw} one=one:=by
  funext k;unfold b181;dsimp only;split_ifs;exact h181;rfl
 unfold dbank
 rw [B137,B181]
 dsimp only
 rw [lower_bank_agree one s.raw raw s.q _ _ _ hp,hLower]
lemma actual_start_dbank_early_roots (s:Start ℤ)(hB:dbank s one=one):
 s.raw 137*s.b+s.raw 138*s.q=1 ∧ s.raw 139+s.raw 140*s.q=1 ∧ s.raw 181+s.raw 182*s.q=1:=by
 have H137:=congrFun hB 137
 have H139:=congrFun hB 139
 have H181:=congrFun hB 181
 simp [dbank,lower,early,b137,b181] at H137 H139 H181
 exact ⟨H137,H139,H181⟩
#print axioms actual_start_dbank_neutral
#print axioms actual_start_dbank_early_roots
end RR1296D4B2ActualStartDbankNeutral
