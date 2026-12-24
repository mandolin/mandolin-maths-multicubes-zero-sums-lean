import D6WeightedLateSingle
set_option linter.all false
namespace AtlasD6SourceExactAudit
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PA" => Port (Fin 364) A
lemma pGammaG_rho_den_lower (d:Fin 364→A)(D Y g0 tail:Nat→PA)(ρ q:PA)(n k:Nat)(j:Fin 364):
 ρ.den j ≤(pGammaG d D Y g0 tail ρ q n k).den j:=by
 unfold pGammaG pAdd pMul
 simp only
 omega
theorem source_top_g0_den_mismatch (d raw:Fin 364→A)(q:A)(D:Fin 10→PA)(Y:Fin 9→PA):
 (g0Bank raw (11:Fin 12)).den 274=0 ∧ 1 ≤(tag1GTape d raw q D Y 11).den 274:=by
 constructor
 · rfl
 · have h:=pGammaG_rho_den_lower d (bankTape D) (bankTape Y) (bankTape (g0Bank raw)) (bankTape (gTailBank raw)) (rhoBank raw) (pConst q) 3 11 274
   exact h
theorem source_top_port_ne (d raw:Fin 364→A)(q:A)(D:Fin 10→PA)(Y:Fin 9→PA):
 tag1GTape d raw q D Y 11≠g0Bank raw (11:Fin 12):=by
 intro h
 have qh:=source_top_g0_den_mismatch d raw q D Y
 rw [h,qh.1] at qh
 omega
#print axioms source_top_g0_den_mismatch
#print axioms source_top_port_ne
end AtlasD6SourceExactAudit