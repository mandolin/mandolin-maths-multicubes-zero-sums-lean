import D6CleanFoldHLocality
namespace AtlasD6AllSupportRoots
open AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FourDLocality AtlasD6FirstSupportRoot AtlasD6FoldHLocality AtlasD6ActualStartupSession AtlasD6ActualLowerSession AtlasD6ActualInitialResidual AtlasD6ActualFibreInputs AtlasD6ActualLowerBank AtlasD6ActualLowerProduct
open D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1PhysicalOrchestration D6LiteralAdjMV D6ActualVmat D6ActualProjectedTagOne
local notation "PT" => Port (Fin 364) ℚ
noncomputable def D1 (v:Fin 364→ℤ)(d:Fin 364→ℚ)(k:Fin 4):PT:=fourStageD d (rawQ v) (q v) (P v) 1 k
noncomputable def D2 (v:Fin 364→ℤ)(d:Fin 364→ℚ)(k:Fin 7):PT:=fourStageD d (rawQ v) (q v) (P v) 2 k
noncomputable def D3 (v:Fin 364→ℤ)(d:Fin 364→ℚ)(k:Fin 7):PT:=fourStageD d (rawQ v) (q v) (P v) 3 k
noncomputable def H1 (v:Fin 364→ℤ)(d:Fin 364→ℚ)(k:Fin 10):PT:=removeH d (H0 v d) (D0 v d) k
noncomputable def H2 (v:Fin 364→ℤ)(d:Fin 364→ℚ)(k:Fin 13):PT:=removeH d (H1 v d) (D1 v d) k
noncomputable def H3 (v:Fin 364→ℤ)(d:Fin 364→ℚ)(k:Fin 19):PT:=removeH d (H2 v d) (D2 v d) k
lemma D_local (v:Fin 364→ℤ)(j:Fin 4)(k:Fin (width j+1)):
 Local Early (fun d=>fourStageD d (rawQ v) (q v) (P v) j k) :=
 fourD_local _ _ _ (fun j=>by rw [py v j]; exact den_const _ _) (fun j=>by rw [pz v j];exact den_const _ _) j k
lemma H1_local (v:Fin 364→ℤ)(k:Fin 10):Local Early (fun d=>H1 v d k) :=
 removeH_local (H0 v) (D0 v) (AtlasD6InitialHLocality.H0_local _ _ _ _) (D_local v 0) k
lemma H2_local (v:Fin 364→ℤ)(k:Fin 13):Local Early (fun d=>H2 v d k) :=
 removeH_local (H1 v) (D1 v) (H1_local v) (D_local v 1) k
lemma H3_local (v:Fin 364→ℤ)(k:Fin 19):Local Early (fun d=>H3 v d k) :=
 removeH_local (H2 v) (D2 v) (H2_local v) (D_local v 2) k
noncomputable def support1 (v:Fin 364→ℤ)(d:Fin 364→ℚ):PT :=
 (actualSupportD d 2 (padded (List.ofFn (D1 v d))) (List.ofFn (H1 v d))).1
noncomputable def support2 (v:Fin 364→ℤ)(d:Fin 364→ℚ):PT :=
 (actualSupportD d 5 (padded (List.ofFn (D2 v d))) (List.ofFn (H2 v d))).1
noncomputable def support3 (v:Fin 364→ℤ)(d:Fin 364→ℚ):PT :=
 (actualSupportD d 5 (padded (List.ofFn (D3 v d))) (List.ofFn (H3 v d))).1
theorem support1_local (v:Fin 364→ℤ):Local Early (support1 v):=
 support_det_local 2 (fun d k=>padded (List.ofFn (D1 v d)) k) (H1 v) (padded_local (D1 v) (D_local v 1)) (H1_local v)
theorem support2_local (v:Fin 364→ℤ):Local Early (support2 v):=
 support_det_local 5 (fun d k=>padded (List.ofFn (D2 v d)) k) (H2 v) (padded_local (D2 v) (D_local v 2)) (H2_local v)
theorem support3_local (v:Fin 364→ℤ):Local Early (support3 v):=
 support_det_local 5 (fun d k=>padded (List.ofFn (D3 v d)) k) (H3 v) (padded_local (D3 v) (D_local v 3)) (H3_local v)
noncomputable def support (v:Fin 364→ℤ)(j:Fin 4)(d:Fin 364→ℚ):PT :=
 ![support0 v d,support1 v d,support2 v d,support3 v d] j
theorem support_local (v:Fin 364→ℤ)(j:Fin 4):Local Early (support v j) := by
 fin_cases j
 · exact support0_local v
 · exact support1_local v
 · exact support2_local v
 · exact support3_local v
noncomputable def baseAllSupport (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ :=
 fun i=>if i=207 then rawQ v 207*(support v 0 (dbank base v)).num+rawQ v 208*q v else
 if i=209 then rawQ v 209*(support v 1 (dbank base v)).num+rawQ v 210*q v else
 if i=211 then rawQ v 211*(support v 2 (dbank base v)).num+rawQ v 212*q v else
 if i=213 then rawQ v 213*(support v 3 (dbank base v)).num+rawQ v 214*q v else base i
lemma baseAll_early (base:Fin 364→ℚ)(v:Fin 364→ℤ):Agree Early (baseAllSupport base v) base := by
 intro i hi
 unfold baseAllSupport
 split_ifs with h0 h1 h2 h3
 · subst i; exfalso;exact Nat.lt_irrefl 207 hi
 · subst i; exfalso; exact (by decide:¬(209:Nat)<207) hi
 · subst i; exfalso; exact (by decide:¬(211:Nat)<207) hi
 · subst i; exfalso; exact (by decide:¬(213:Nat)<207) hi
 · rfl
theorem all_support_roots (base:Fin 364→ℚ)(v:Fin 364→ℤ)(j:Fin 4):
 dbank (baseAllSupport base v) v (supportRead j)=rawQ v (supportRead j)*(support v j (dbank (baseAllSupport base v) v)).num+rawQ v (supportReadNext j)*q v := by
 have he:=dbank_agree _ _ v (baseAll_early base v)
 rw [(support_local v j).2 _ _ he]
 fin_cases j <;> simp [dbank,bank181,bank,lower,early,base181,base137,baseAllSupport,supportRead,supportReadNext]
#print axioms all_support_roots
end AtlasD6AllSupportRoots