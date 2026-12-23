import D6CleanFourDLocality
namespace AtlasD6InitialHLocality
open AtlasD6PortLocality AtlasD6PrimitiveLocality AtlasD6FourDLocality D6FormalActualPorts D6PhysicalH0Exact D6Tag1KxLiteralTrace
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
theorem u_local (raw:Fin 364→A)(q b bU:A):Local Early (fun d=>actual_u_from_lower d raw q b bU) := by
 exact (center_local 139 (by change 139<207;decide) q (raw 139) (raw 140) (raw 141)
 (fun d=>pMul (fixedLead137 d raw q b).1 (pConst bU))
 (mul_local (inverse_local 137 (by change 137<207;decide) (raw 137) (raw 138) (fun _=>pConst b) (const_local Early b)).1 (const_local Early bU))).1
lemma lowPort_local {S:Fin 364→Prop}(u:(Fin 364→A)→PT)(hu:Local S u)(a:Cub):
 Local S (fun d=>lowPort d (u d) a) := by
 refine ⟨?_,?_⟩
 · intro d i hi
   simp [lowPort,exponent,(hu.1 d) i hi]
 · intro d e h
   dsimp only
   rw [hu.2 d e h]
   unfold lowPort lowNumerator
   dsimp only
   have hb:∀ i,¬S i→exponent (u e) a.denLow i=0:=by intro i hi;simp [exponent,hu.1 e i hi]
   simp_rw [flat_agree h _ _ hb]
lemma errZero_local {S:Fin 364→Prop}(u:(Fin 364→A)→PT)(hu:Local S u)(n:Nat):
 Local S (fun d=>errZero (u d) n) := by
 refine ⟨?_,fun d e h=>congrArg (fun u=>errZero u n) (hu.2 d e h)⟩
 intro d i hi; simp [errZero,exponent,hu.1 d i hi]
theorem H0_local (raw:Fin 364→A)(q b bU:A)(k:Fin 7):
 Local Early (fun d=>actualH0 d (actual_u_from_lower d raw q b bU) q k) := by
 unfold actualH0 physicalVal
 exact add_local (lowPort_local _ (u_local raw q b bU) _)
   (mul_local (const_local Early q) (errZero_local _ (u_local raw q b bU) _))
#print axioms H0_local
end AtlasD6InitialHLocality