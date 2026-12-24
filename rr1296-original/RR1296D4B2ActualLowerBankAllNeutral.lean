import RR1296D4B2ActualFixedBaseNeutral
namespace RR1296D4B2ActualLowerBankAllNeutral
open D6Tag1ActualProjective D6FormalActualPorts AtlasD6ActualLowerBank AtlasD6ActualEarlyRoots RR1296D4B2ActualFixedBaseNeutral RR1296D4B2ActualProjectiveNeutralAssembly D6Tag1ActualUpperPorts D6PhysicalH0Exact
lemma fixedBank_neutral (raw:Fin 364→ℤ)(q b:ℤ)(h137:fixedBank (fun _=>1) raw q b 137=1)(h139:fixedBank (fun _=>1) raw q b 139=1):∀k,fixedBank (fun _=>1) raw q b k=1:=by
 intro k;by_cases h:k=137
 · simpa [h] using h137
 · by_cases h2:k=139
   · simpa [h2] using h139
   · simp [fixedBank,h,h2]
lemma lowerBank_neutral (raw:Fin 364→ℤ)(q:ℤ)(x y z:Fin 4→ℤ)
 (hi:∀j,lower (fun _=>1) raw q x y z (iRead j)=1)(hc:∀j,lower (fun _=>1) raw q x y z (cRead j)=1)
 (h167:lower (fun _=>1) raw q x y z 167=1)(h169:lower (fun _=>1) raw q x y z 169=1)(h171:lower (fun _=>1) raw q x y z 171=1)(h173:lower (fun _=>1) raw q x y z 173=1):∀k,lower (fun _=>1) raw q x y z k=1:=by
 intro k
 by_cases h1:k=143
 · subst k;exact hi 0
 by_cases h2:k=145
 · subst k;exact hc 0
 by_cases h3:k=149
 · subst k;exact hi 1
 by_cases h4:k=151
 · subst k;exact hc 1
 by_cases h5:k=155
 · subst k;exact hi 2
 by_cases h6:k=157
 · subst k;exact hc 2
 by_cases h7:k=161
 · subst k;exact hi 3
 by_cases h8:k=163
 · subst k;exact hc 3
 by_cases h9:k=167
 · subst k;exact h167
 by_cases h10:k=169
 · subst k;exact h169
 by_cases h11:k=171
 · subst k;exact h171
 by_cases h12:k=173
 · subst k;exact h173
 simp [lower,early,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
lemma actual_fixed_projective_joint (raw:Fin 364→ℤ)(q:ℕ)[Fact q.Prime](b bu bi u i:ℤ)
 (hb:(b:ZMod q)≠0)(hu:(u:ZMod q)*(b:ZMod q)=(bu:ZMod q))(hi:(i:ZMod q)*(b:ZMod q)=(bi:ZMod q))
 (x y z X Y e:Fin 4→ℤ)(hz:∀j,(((band j:ℤ)*z j:ℤ):ZMod q)≠0)
 (hX:∀j,(X j:ZMod q)*(((band j:ℤ)*z j:ℤ):ZMod q)=(x j:ZMod q))
 (hY:∀j,(Y j:ZMod q)*(((band j:ℤ)*z j:ℤ):ZMod q)=(y j:ZMod q))
 (hy1:(Y 1:ZMod q)≠0)(hx2:(X 2:ZMod q)≠0)(hy3p:((Y 3+2:ℤ):ZMod q)≠0)(hy3m:((Y 3-2:ℤ):ZMod q)≠0):
 ∃ w:Fin 364→ℤ,(∀k,k.val<137→w k=raw k) ∧
 (∀k,fixedBank (fun _=>1) w (q:ℤ) b k=1) ∧ (∀k,lower (fun _=>1) w (q:ℤ) x y z k=1) ∧
 (actual_u_from_lower (fun _=>1) w (q:ℤ) b bu).num=u ∧ (actual_i_from_lower (fun _=>1) w (q:ℤ) b bi).num=i ∧
 ∀j:Fin 4,(projective (fun _=>1) w (q:ℤ) j (pConst (x j)) (pConst (y j)) (pConst (z j)) (pConst (e j))).1.num=X j ∧
 (projective (fun _=>1) w (q:ℤ) j (pConst (x j)) (pConst (y j)) (pConst (z j)) (pConst (e j))).2.1.num=Y j:=by
 obtain ⟨v,hv,h137,h139,hu0,hi0⟩:=actual_fixed_base_neutral raw (fun _=>1) q b bu bi u i hb hu hi
 have hf:=fixedBank_neutral v (q:ℤ) b h137 h139
 have Hf:fixedBank (fun _=>1) v (q:ℤ) b=fun _=>1:=funext hf
 rw [Hf] at hu0 hi0
 obtain ⟨w,hw,Hp,h167,h169,h171,h173⟩:=actual_projective_neutral_assembly v q x y z X Y e hz hX hY hy1 hx2 hy3p hy3m
 have hl:=lowerBank_neutral w (q:ℤ) x y z (fun j=>(Hp j).1) (fun j=>(Hp j).2.1) h167 h169 h171 h173
 have Hl:lower (fun _=>1) w (q:ℤ) x y z=fun _=>1:=funext hl
 have HW:∀k:Fin 364,k.val<143→w k=v k:=hw
 have H137:fixedBank (fun _=>1) w (q:ℤ) b 137=1:=by simp [fixedBank,HW 137 (by decide),HW 138 (by decide)];simpa [fixedBank] using h137
 have H139:fixedBank (fun _=>1) w (q:ℤ) b 139=1:=by simp [fixedBank,HW 139 (by decide),HW 140 (by decide)];simpa [fixedBank] using h139
 refine ⟨w,fun k hk=>(hw k (by omega)).trans (hv k hk),fixedBank_neutral w (q:ℤ) b H137 H139,hl,?_,?_,?_⟩
 · simpa [actual_u_from_lower,fixedCenterU,fixedLead137,HW 137 (by decide),HW 138 (by decide),HW 139 (by decide),HW 140 (by decide),HW 141 (by decide)] using hu0
 · simpa [actual_i_from_lower,fixedCenterI,fixedLead137,HW 137 (by decide),HW 138 (by decide),HW 139 (by decide),HW 140 (by decide),HW 142 (by decide)] using hi0
 · intro j;have H:=Hp j;rw [Hl] at H;exact ⟨H.2.2.1,H.2.2.2⟩
#print axioms actual_fixed_projective_joint
end RR1296D4B2ActualLowerBankAllNeutral
