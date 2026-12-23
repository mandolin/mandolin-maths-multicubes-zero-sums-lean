import D6CleanActualRoot215
namespace AtlasD6ActualRoot228
open AtlasD6PortLocality AtlasD6FourDLocality AtlasD6ActualG4Locality AtlasD6Root215 AtlasD6ActualFourFold AtlasD6AllSupportRoots AtlasD6FirstSupportRoot AtlasD6ActualStartupSession AtlasD6ActualLowerProduct AtlasD6ActualLowerSession AtlasD6ActualLowerBank AtlasD6ActualStartupValues AtlasD6ActualLateSimpleRoots AtlasD6SupportLocality AtlasD6FoldHLocality AtlasD6PrimitiveLocality AtlasD6FourCoeffLocality AtlasD6InitialHLocality AtlasD6ActualLiftLocality
open D6FormalActualPorts D6PhysicalActualELiteral D6LiteralTapes D6LiteralAdjMV D6PhysicalH0Exact D6Tag1ActualUpperPorts
local notation "PT" => Port (Fin 364) ℚ
def Before228 (i:Fin 364):Prop:=Early i ∨ i=215 ∨ i=217
lemma widen {f:(Fin 364→ℚ)→PT}(h:Local Early f):Local Before228 f :=
 ⟨fun d i hi=>h.1 d i (fun e=>hi (.inl e)),fun d e he=>h.2 d e (fun i hi=>he i (.inl hi))⟩
noncomputable def AA (v:Fin 364→ℤ)(d:Fin 364→ℚ) :=
 realFourCoeffs d (rawQ v) (q v) (P v)
 (actual_u_from_lower d (rawQ v) (q v) (b (v137 v)) (bU (v137 v)))
 (actual_i_from_lower d (rawQ v) (q v) (b (v137 v)) (bI (v137 v)))
lemma AA_local (v:Fin 364→ℤ):
 (∀k,Local Early (fun d=>(AA v d).a k)) ∧
 (∀k,Local Early (fun d=>(AA v d).b k)) ∧
 (∀k,Local Early (fun d=>(AA v d).c k)) :=
 actual_fourABC_local _ _ _ _ _
 (fun j=>by rw [px v j];exact den_const _ _)
 (fun j=>by rw [py v j];exact den_const _ _)
 (fun j=>by rw [pz v j];exact den_const _ _) (u_local _ _ _ _) (i_local _ _ _ _)
lemma D0_local (v:Fin 364→ℤ)(k:Fin 10):
 Local Before228 (fun d=>D0Tape d (rawQ v) (q v) (G4 v d) k) := by
 have hv:Local Before228 (fun d=>(lowerLeadInv d (rawQ v) (lead v d)).1):=
   (inverse_local 215 (Or.inr (Or.inl rfl):Before228 215) (rawQ v 215) (rawQ v 216) _ (widen (lead_local v))).1
 have ha:=mul_local (const_local Before228 6) hv
 unfold D0Tape monic9Tape
 split
 · exact (center_local 217 (Or.inr (Or.inr rfl):Before228 217) (q v) (rawQ v 217) (rawQ v 218) _
      _ (mul_local (widen (G4_local v _)) ha)).1
 · exact const_local Before228 1
lemma projection_local (v:Fin 364→ℤ)(k:Fin 19):
 Local Before228 (fun d=>projectionR d (AA v d).a (AA v d).b (AA v d).c k) :=
 widen (add_local (mulTape_local _ _ (AA_local v).2.1 (AA_local v).2.1 k.val)
   (neg_local (mulTape_local _ _ (AA_local v).1 (AA_local v).2.2 k.val)))
noncomputable def proj (v:Fin 364→ℤ)(d:Fin 364→ℚ):PT :=
 (actualSupportD d 8 (padded (List.ofFn (D0Tape d (rawQ v) (q v) (G4 v d))))
   (List.ofFn (projectionR d (AA v d).a (AA v d).b (AA v d).c))).1
lemma proj_local (v:Fin 364→ℤ):Local Before228 (proj v) :=
 support_det_local 8 _ _ (padded_local _ (D0_local v)) (projection_local v)
noncomputable def base228 (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ :=
 fun i=>if i=228 then rawQ v 228*(proj v (d base v)).num+rawQ v 229*q v else base i
lemma base228_early (base:Fin 364→ℚ)(v:Fin 364→ℤ):Agree Early (base228 base v) base := by
 intro i hi;unfold base228
 split_ifs with h
 · subst i;exfalso;exact (by decide:¬(228:Nat)<207) hi
 · rfl
lemma d228_agree (base:Fin 364→ℚ)(v:Fin 364→ℤ):Agree Before228 (d (base228 base v) v) (d base v) := by
 intro i hi
 rcases hi with h|h|h
 · exact d_early_agree _ _ v (base228_early base v) i h
 · subst i;simp [d,B,dbank,bank181,AtlasD6ActualLowerSession.bank,lower,early,base181,base137,baseAllSupport,base228]
 · subst i;simp [d,B,dbank,bank181,AtlasD6ActualLowerSession.bank,lower,early,base181,base137,baseAllSupport,base228]
lemma AA_eq (base:Fin 364→ℚ)(v:Fin 364→ℤ): A0 base v=AA v (d base v) := rfl
theorem root228 (base:Fin 364→ℚ)(v:Fin 364→ℤ):
 let B:=base228 base v
 d B v 228=rawQ v 228*(actualSupportD (d B v) 8 (padded (List.ofFn (D0Tape (d B v) (rawQ v) (q v) (S4 B v).G))) (List.ofFn (projectionR (d B v) (A0 B v).a (A0 B v).b (A0 B v).c))).1.num+rawQ v 229*q v := by
 dsimp only
 rw [S4G,AA_eq]
 change d (base228 base v) v 228=rawQ v 228*(proj v (d (base228 base v) v)).num+rawQ v 229*q v
 rw [(proj_local v).2 _ _ (d228_agree base v)]
 simp [d,B,dbank,bank181,AtlasD6ActualLowerSession.bank,lower,early,base181,base137,baseAllSupport,base228]
#print axioms root228
end AtlasD6ActualRoot228