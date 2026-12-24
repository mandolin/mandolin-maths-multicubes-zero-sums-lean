import D6CleanActualLiftLocality
namespace AtlasD6ActualG4Locality
open AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FourDLocality AtlasD6ActualLiftLocality AtlasD6AllSupportRoots AtlasD6FirstSupportRoot AtlasD6ActualStartupValues AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6ActualLowerProduct AtlasD6ActualInitialResidual AtlasD6ActualFourFold AtlasD6ActualLateSimpleRoots AtlasD6ActualStartupLift AtlasD6StartupErrorPorts
open D6FormalActualPorts D6PhysicalH0Exact D6PhysicalQuotient D6Tag1PhysicalOrchestration D6Tag1ActualUpperPorts D6ActualVmat D6PhysicalActualELiteral
local notation "PT" => Port (Fin 364) ℚ
noncomputable def G0 (v:Fin 364→ℤ)(d:Fin 364→ℚ):Fin 28→PT :=
 let u:=actual_u_from_lower d (rawQ v) (q v) (b (v137 v)) (bU (v137 v))
 let i:=actual_i_from_lower d (rawQ v) (q v) (b (v137 v)) (bI (v137 v))
 (lift d u i (pConst (q v))
 (euPort d (rawQ v) (q v) (b (v137 v)) (bU (v137 v)) (eU (v137 v)))
 (eiPort d (rawQ v) (q v) (b (v137 v)) (bI (v137 v)) (eI (v137 v)))
 (realFourCoeffs d (rawQ v) (q v) (P v) u i).aa).1
noncomputable def G1 (v:Fin 364→ℤ)(d:Fin 364→ℚ):Fin 25→PT:=quotTape d (n:=3) (padded (List.ofFn (D0 v d))) (G0 v d)
noncomputable def G2 (v:Fin 364→ℤ)(d:Fin 364→ℚ):Fin 22→PT:=quotTape d (n:=3) (padded (List.ofFn (D1 v d))) (G1 v d)
noncomputable def G3 (v:Fin 364→ℤ)(d:Fin 364→ℚ):Fin 16→PT:=quotTape d (n:=6) (padded (List.ofFn (D2 v d))) (G2 v d)
noncomputable def G4 (v:Fin 364→ℤ)(d:Fin 364→ℚ):Fin 10→PT:=quotTape d (n:=6) (padded (List.ofFn (D3 v d))) (G3 v d)
lemma quot_local {n l:Nat}(D:(Fin 364→ℚ)→Nat→PT)(G:(Fin 364→ℚ)→Fin l→PT)
 (hD:∀k,Local Early (fun d=>D d k))(hG:∀k,Local Early (fun d=>G d k))(k:Fin (l-n)):
 Local Early (fun d=>quotTape d (n:=n) (D d) (G d) k) :=
 dv_local n (l-n) D _ hD (padded_local G hG) (n+k.val)
lemma G0_local (v:Fin 364→ℤ)(k:Fin 28):Local Early (fun d=>G0 v d k) :=
 actual_startupG_local _ _ _ _ _ _ _ _ (fun j=>by rw [px v j];exact den_const _ _)
  (fun j=>by rw [py v j];exact den_const _ _) (fun j=>by rw [pz v j];exact den_const _ _) k
lemma G1_local (v:Fin 364→ℤ)(k:Fin 25):Local Early (fun d=>G1 v d k) :=
 quot_local (n:=3) _ _ (padded_local _ (D_local v 0)) (G0_local v) k
lemma G2_local (v:Fin 364→ℤ)(k:Fin 22):Local Early (fun d=>G2 v d k) :=
 quot_local (n:=3) _ _ (padded_local _ (D_local v 1)) (G1_local v) k
lemma G3_local (v:Fin 364→ℤ)(k:Fin 16):Local Early (fun d=>G3 v d k) :=
 quot_local (n:=6) _ _ (padded_local _ (D_local v 2)) (G2_local v) k
theorem G4_local (v:Fin 364→ℤ)(k:Fin 10):Local Early (fun d=>G4 v d k) :=
 quot_local (n:=6) _ _ (padded_local _ (D_local v 3)) (G3_local v) k
theorem step_G {A:Type*}[CommRing A][Nontrivial A](d raw:Fin 364→A)(j:Fin 4){n h l m:Nat}
 (st:Stage A h l m)(a:Fin 12→Port (Fin 364) A)(b:Fin 10→Port (Fin 364) A)(c:Fin 8→Port (Fin 364) A)(f:RawFibre A n):
 (physicalFibreStep d raw j st a b c f).G=quotTape d (n:=n+1) (padded (List.ofFn f.D)) st.G := rfl
lemma S0G (base:Fin 364→ℚ)(v:Fin 364→ℤ):(S0 base v).G=G0 v (d base v) := rfl
lemma S1G (base:Fin 364→ℚ)(v:Fin 364→ℤ):(S1 base v).G=G1 v (d base v) := by
 unfold S1
 rw [step_G,S0G]
 rfl
lemma S2G (base:Fin 364→ℚ)(v:Fin 364→ℤ):(S2 base v).G=G2 v (d base v) := by
 unfold S2
 rw [step_G,S1G]
 rfl
lemma S3G (base:Fin 364→ℚ)(v:Fin 364→ℤ):(S3 base v).G=G3 v (d base v) := by
 unfold S3
 rw [step_G,S2G]
 rfl
lemma S4G (base:Fin 364→ℚ)(v:Fin 364→ℤ):(S4 base v).G=G4 v (d base v) := by
 unfold S4
 rw [step_G,S3G]
 rfl
#print axioms G4_local
#print axioms S4G
end AtlasD6ActualG4Locality