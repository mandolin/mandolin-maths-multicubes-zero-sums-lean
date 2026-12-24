import D6CleanInitialHLocality
namespace AtlasD6FirstSupportRoot
open AtlasD6PortLocality AtlasD6SupportLocality AtlasD6FourDLocality AtlasD6InitialHLocality AtlasD6ActualLowerSession AtlasD6ActualStartupSession AtlasD6ActualInitialResidual AtlasD6ActualFibreInputs AtlasD6ActualLowerProduct AtlasD6ActualLowerBank AtlasD6ActualStartupValues
open D6FormalActualPorts D6Tag1ActualUpperPorts D6PhysicalH0Exact D6LiteralAdjMV D6ActualVmat D6ActualProjectedTagOne D6Tag1ActualProjective
lemma early_agree {A:Type*}[CommRing A](base base' raw:Fin 364→A)(q:A)(z:Fin 4→A)(h:Agree Early base base'):
 Agree Early (early base raw q z) (early base' raw q z) := by
 intro i hi
 unfold early
 split_ifs <;> first | rfl | exact h i hi
lemma pn_agree {A:Type*}[CommRing A](d e raw:Fin 364→A)(q x:A)(j:Fin 4)(isy:Bool)(h:Agree Early d e):
 pn d raw q x j isy=pn e raw q x j isy := by
 have hi:Early (iRead j):=by change 143+6*j.val<207;have :=j.isLt;omega
 unfold pn
 rw [h _ hi]
lemma a171_agree {A:Type*}[CommRing A](d e raw:Fin 364→A)(q y:A)(h:Agree Early d e):
 a171 d raw q y=a171 e raw q y := by
 unfold a171
 rw [pn_agree _ _ _ _ _ _ _ h,h (cRead 3) (by change 163<207;decide),h (iRead 3) (by change 161<207;decide)]
lemma lower_agree {A:Type*}[CommRing A](base base' raw:Fin 364→A)(q:A)(x y z:Fin 4→A)(h:Agree Early base base'):
 Agree Early (lower base raw q x y z) (lower base' raw q x y z) := by
 have he:=early_agree base base' raw q z h
 intro i hi
 unfold lower
 dsimp only
 split_ifs
 · rw [pn_agree _ _ _ _ _ _ _ he]
 · rw [pn_agree _ _ _ _ _ _ _ he]
 · exact a171_agree _ _ _ _ _ he
 · rw [a171_agree _ _ _ _ _ he,he (cRead 3) (by change 163<207;decide),he (iRead 3) (by change 161<207;decide)]
 · exact he i hi
lemma base181_agree (base base':Fin 364→ℚ)(v:Fin 364→ℤ)(h:Agree Early base base'):
 Agree Early (base181 base v) (base181 base' v) := by
 intro i hi
 unfold base181
 split_ifs <;> first | rfl | exact h i hi
lemma base137_agree (base base':Fin 364→ℚ)(v:Fin 364→ℤ)(h:Agree Early base base'):
 Agree Early (base137 base v) (base137 base' v) := by
 intro i hi
 unfold base137
 split_ifs <;> first | rfl | exact h i hi
lemma dbank_agree (base base':Fin 364→ℚ)(v:Fin 364→ℤ)(h:Agree Early base base'):
 Agree Early (dbank base v) (dbank base' v) := by
 unfold dbank bank181 bank
 exact lower_agree (base181 (base137 base v) v) (base181 (base137 base' v) v) (rawQ v) (q v)
  (fun j=>((P v).x j).num) (fun j=>((P v).y j).num) (fun j=>((P v).z j).num) (base181_agree _ _ _ (base137_agree _ _ _ h))
noncomputable def D0 (v:Fin 364→ℤ)(d:Fin 364→ℚ)(k:Fin 4) := fourStageD d (rawQ v) (q v) (P v) 0 k
noncomputable def H0 (v:Fin 364→ℤ)(d:Fin 364→ℚ)(k:Fin 7) := actualH0 d (actual_u_from_lower d (rawQ v) (q v) (b (v137 v)) (bU (v137 v))) (q v) k
noncomputable def support0 (v:Fin 364→ℤ)(d:Fin 364→ℚ) :=
 (actualSupportD d 2 (padded (List.ofFn (D0 v d))) (List.ofFn (H0 v d))).1
theorem support0_local (v:Fin 364→ℤ):Local Early (support0 v) :=
 support_det_local 2 (fun d k=>padded (List.ofFn (D0 v d)) k) (H0 v)
 (padded_local (D0 v) (fun k=>fourD_local (rawQ v) (q v) (P v) (fun j=>by rw [py v j]; exact den_const _ _) (fun j=>by rw [pz v j];exact den_const _ _) 0 k))
 (H0_local (rawQ v) (q v) (b (v137 v)) (bU (v137 v)))
noncomputable def base207 (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ :=
 fun i=>if i=207 then rawQ v 207*(support0 v (dbank base v)).num+rawQ v 208*q v else base i
lemma base207_early (base:Fin 364→ℚ)(v:Fin 364→ℤ):Agree Early (base207 base v) base := by
 intro i hi
 unfold base207
 have h:i≠207:=by intro e;subst i;exact (Nat.lt_irrefl 207) hi
 simp [h]
theorem root207 (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 dbank (base207 base v) v 207=rawQ v 207*(support0 v (dbank (base207 base v) v)).num+rawQ v 208*q v := by
 have he:=dbank_agree _ _ v (base207_early base v)
 rw [(support0_local v).2 _ _ he]
 simp [dbank,bank181,bank,lower,early,base181,base137,base207]
#print axioms root207
end AtlasD6FirstSupportRoot