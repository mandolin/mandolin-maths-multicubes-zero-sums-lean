import D6SourceNLocal
import D6CleanActualG4Locality
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FourDLocality AtlasD6ActualLiftLocality AtlasD6ActualG4Locality AtlasD6AllSupportRoots AtlasD6FirstSupportRoot AtlasD6ActualStartupValues AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6ActualLowerProduct AtlasD6ActualInitialResidual AtlasD6ActualStartupLift AtlasD6StartupErrorPorts AtlasD6InitialHLocality
open D6FormalActualPorts D6PhysicalH0Exact D6PhysicalQuotient D6Tag1PhysicalOrchestration D6Tag1ActualUpperPorts D6ActualVmat D6PhysicalActualELiteral D6ActualProjectedTagOne
local notation "PT" => Port (Fin 364) ℚ
noncomputable def sourceG0v (v:Fin 364→ℤ)(d:Fin 364→ℚ):Fin 28→PT:=
 let u:=actual_u_from_lower d (rawQ v) (q v) (b (v137 v)) (bU (v137 v))
 let i:=actual_i_from_lower d (rawQ v) (q v) (b (v137 v)) (bI (v137 v))
 sourceStartupG d (.localized u) (.localized i) (.plain (q v))
 (.localized (euPort d (rawQ v) (q v) (b (v137 v)) (bU (v137 v)) (eU (v137 v))))
 (.localized (eiPort d (rawQ v) (q v) (b (v137 v)) (bI (v137 v)) (eI (v137 v))))
 (realFourCoeffs d (rawQ v) (q v) (P v) u i).aa
lemma sourceG0v_local (v:Fin 364→ℤ)(k:Fin 28):Local Early (fun d=>sourceG0v v d k):=by
 have hu:=u_local (rawQ v) (q v) (b (v137 v)) (bU (v137 v))
 have hi:=AtlasD6SourceCell.i_local (rawQ v) (q v) (b (v137 v)) (bI (v137 v))
 have ha:=actual_fourAA_local (rawQ v) (q v) (P v) _ _ (fun j=>by rw [px v j];exact den_const _ _) (fun j=>by rw [py v j];exact den_const _ _) (fun j=>by rw [pz v j];exact den_const _ _) hu hi
 unfold sourceG0v
 exact sourceStartupG_local (port_to_localCell hu) (port_to_localCell hi) (localCell_plain Early _)
   (port_to_localCell (euPort_local _ _ _ _ _)) (port_to_localCell (eiPort_local _ _ _ _ _)) ha k
noncomputable def sourceG1v (v:Fin 364→ℤ)(d:Fin 364→ℚ):Fin 25→PT:=quotTape d (n:=3) (padded (List.ofFn (D0 v d))) (sourceG0v v d)
noncomputable def sourceG2v (v:Fin 364→ℤ)(d:Fin 364→ℚ):Fin 22→PT:=quotTape d (n:=3) (padded (List.ofFn (D1 v d))) (sourceG1v v d)
noncomputable def sourceG3v (v:Fin 364→ℤ)(d:Fin 364→ℚ):Fin 16→PT:=quotTape d (n:=6) (padded (List.ofFn (D2 v d))) (sourceG2v v d)
noncomputable def sourceG4v (v:Fin 364→ℤ)(d:Fin 364→ℚ):Fin 10→PT:=quotTape d (n:=6) (padded (List.ofFn (D3 v d))) (sourceG3v v d)
lemma sourceG1v_local (v:Fin 364→ℤ)(k:Fin 25):Local Early (fun d=>sourceG1v v d k):=
 quot_local (n:=3) _ _ (padded_local _ (D_local v 0)) (sourceG0v_local v) k
lemma sourceG2v_local (v:Fin 364→ℤ)(k:Fin 22):Local Early (fun d=>sourceG2v v d k):=
 quot_local (n:=3) _ _ (padded_local _ (D_local v 1)) (sourceG1v_local v) k
lemma sourceG3v_local (v:Fin 364→ℤ)(k:Fin 16):Local Early (fun d=>sourceG3v v d k):=
 quot_local (n:=6) _ _ (padded_local _ (D_local v 2)) (sourceG2v_local v) k
theorem sourceG4v_local (v:Fin 364→ℤ)(k:Fin 10):Local Early (fun d=>sourceG4v v d k):=
 quot_local (n:=6) _ _ (padded_local _ (D_local v 3)) (sourceG3v_local v) k
#print axioms sourceG4v_local
end AtlasD6SourceCell
