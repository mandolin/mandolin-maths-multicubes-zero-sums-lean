import D6SourceHLocal
import D6CleanAllSupportRoots
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FourDLocality AtlasD6PrimitiveLocality AtlasD6FoldHLocality AtlasD6FirstSupportRoot AtlasD6AllSupportRoots AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6ActualInitialResidual AtlasD6ActualFibreInputs AtlasD6ActualLowerBank AtlasD6ActualLowerProduct AtlasD6ActualStartupValues AtlasD6StartupErrorPorts
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6PhysicalH0Exact D6LiteralAdjMV D6ActualVmat D6ActualProjectedTagOne
local notation "PT" => Port (Fin 364) ℚ
noncomputable def sourceH0v (v:Fin 364→ℤ)(d:Fin 364→ℚ)(k:Fin 7):PT:=
 sourceStartupH d (.localized (actual_u_from_lower d (rawQ v) (q v) (b (v137 v)) (bU (v137 v)))) (.localized (actual_i_from_lower d (rawQ v) (q v) (b (v137 v)) (bI (v137 v)))) (.plain (q v))
 (.localized (euPort d (rawQ v) (q v) (b (v137 v)) (bU (v137 v)) (eU (v137 v))))
 (.localized (eiPort d (rawQ v) (q v) (b (v137 v)) (bI (v137 v)) (eI (v137 v)))) k
noncomputable def sourceH1v (v:Fin 364→ℤ)(d:Fin 364→ℚ)(k:Fin 10):PT:=removeH d (sourceH0v v d) (D0 v d) k
noncomputable def sourceH2v (v:Fin 364→ℤ)(d:Fin 364→ℚ)(k:Fin 13):PT:=removeH d (sourceH1v v d) (D1 v d) k
noncomputable def sourceH3v (v:Fin 364→ℤ)(d:Fin 364→ℚ)(k:Fin 19):PT:=removeH d (sourceH2v v d) (D2 v d) k
lemma sourceH1v_local (v:Fin 364→ℤ)(h0:∀k,Local Early (fun d=>sourceH0v v d k))(k:Fin 10):Local Early (fun d=>sourceH1v v d k):=
 removeH_local (sourceH0v v) (D0 v) h0 (D_local v 0) k
lemma sourceH2v_local (v:Fin 364→ℤ)(h0:∀k,Local Early (fun d=>sourceH0v v d k))(k:Fin 13):Local Early (fun d=>sourceH2v v d k):=
 removeH_local (sourceH1v v) (D1 v) (sourceH1v_local v h0) (D_local v 1) k
lemma sourceH3v_local (v:Fin 364→ℤ)(h0:∀k,Local Early (fun d=>sourceH0v v d k))(k:Fin 19):Local Early (fun d=>sourceH3v v d k):=
 removeH_local (sourceH2v v) (D2 v) (sourceH2v_local v h0) (D_local v 2) k
noncomputable def sourceSupport0 (v:Fin 364→ℤ)(d:Fin 364→ℚ):PT:=
 (actualSupportD d 2 (padded (List.ofFn (D0 v d))) (List.ofFn (sourceH0v v d))).1
noncomputable def sourceSupport1 (v:Fin 364→ℤ)(d:Fin 364→ℚ):PT:=
 (actualSupportD d 2 (padded (List.ofFn (D1 v d))) (List.ofFn (sourceH1v v d))).1
noncomputable def sourceSupport2 (v:Fin 364→ℤ)(d:Fin 364→ℚ):PT:=
 (actualSupportD d 5 (padded (List.ofFn (D2 v d))) (List.ofFn (sourceH2v v d))).1
noncomputable def sourceSupport3 (v:Fin 364→ℤ)(d:Fin 364→ℚ):PT:=
 (actualSupportD d 5 (padded (List.ofFn (D3 v d))) (List.ofFn (sourceH3v v d))).1
noncomputable def sourceSupport (v:Fin 364→ℤ)(j:Fin 4)(d:Fin 364→ℚ):PT:=
 ![sourceSupport0 v d,sourceSupport1 v d,sourceSupport2 v d,sourceSupport3 v d] j
theorem sourceSupport_local (v:Fin 364→ℤ)(h0:∀k,Local Early (fun d=>sourceH0v v d k))(j:Fin 4):Local Early (sourceSupport v j):=by
 fin_cases j
 · exact support_det_local 2 (fun d k=>padded (List.ofFn (D0 v d)) k) (sourceH0v v) (padded_local (D0 v) (D_local v 0)) h0
 · exact support_det_local 2 (fun d k=>padded (List.ofFn (D1 v d)) k) (sourceH1v v) (padded_local (D1 v) (D_local v 1)) (sourceH1v_local v h0)
 · exact support_det_local 5 (fun d k=>padded (List.ofFn (D2 v d)) k) (sourceH2v v) (padded_local (D2 v) (D_local v 2)) (sourceH2v_local v h0)
 · exact support_det_local 5 (fun d k=>padded (List.ofFn (D3 v d)) k) (sourceH3v v) (padded_local (D3 v) (D_local v 3)) (sourceH3v_local v h0)
noncomputable def sourceBaseAllSupport (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ :=
 fun i=>if i=207 then rawQ v 207*(sourceSupport v 0 (dbank base v)).num+rawQ v 208*q v else
 if i=209 then rawQ v 209*(sourceSupport v 1 (dbank base v)).num+rawQ v 210*q v else
 if i=211 then rawQ v 211*(sourceSupport v 2 (dbank base v)).num+rawQ v 212*q v else
 if i=213 then rawQ v 213*(sourceSupport v 3 (dbank base v)).num+rawQ v 214*q v else base i
lemma sourceBaseAll_early (base:Fin 364→ℚ)(v:Fin 364→ℤ):Agree Early (sourceBaseAllSupport base v) base := by
 intro i hi
 unfold sourceBaseAllSupport
 split_ifs with h0 h1 h2 h3
 · subst i; exfalso;exact Nat.lt_irrefl 207 hi
 · subst i; exfalso; exact (by decide:¬(209:Nat)<207) hi
 · subst i; exfalso; exact (by decide:¬(211:Nat)<207) hi
 · subst i; exfalso; exact (by decide:¬(213:Nat)<207) hi
 · rfl
theorem sourceAllSupport_roots (base:Fin 364→ℚ)(v:Fin 364→ℤ)(h0:∀k,Local Early (fun d=>sourceH0v v d k))(j:Fin 4):
 dbank (sourceBaseAllSupport base v) v (supportRead j)=rawQ v (supportRead j)*(sourceSupport v j (dbank (sourceBaseAllSupport base v) v)).num+rawQ v (supportReadNext j)*q v := by
 have he:=dbank_agree _ _ v (sourceBaseAll_early base v)
 rw [(sourceSupport_local v h0 j).2 _ _ he]
 fin_cases j <;> simp [dbank,bank181,bank,lower,early,base181,base137,sourceBaseAllSupport,supportRead,supportReadNext]
#print axioms sourceAllSupport_roots
end AtlasD6SourceCell
