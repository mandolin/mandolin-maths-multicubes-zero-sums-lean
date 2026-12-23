import D6LabelRootLocal
set_option linter.all false
namespace AtlasD6LabelRootSame
open AtlasD6FourDLocality AtlasD6PortLocality AtlasD6FirstSupportRoot AtlasD6ActualRoot228 AtlasD6LabelRootLocal AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6ActualLowerBank
open AtlasD6LabelRootSupport AtlasD6LabelRootBank AtlasD6GenericLabelPacks
open GammaActualAllFixedNat D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualUpperPorts
noncomputable section
variable (x:Tag)(C:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(s:Start ℚ)
variable (hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))
lemma support_early (base:Fin 364→ℚ):Agree Early (lsupportBank x s base) base:=by
 intro i hi
 change i.val<207 at hi
 unfold lsupportBank
 split_ifs <;> first | rfl | (subst i; exfalso; omega)
lemma dbank_agreeL (base base':Fin 364→ℚ)(h:Agree Early base base'):Agree Early (dbank s base) (dbank s base'):=by
 have h1:Agree Early (b137 s base) (b137 s base'):=by intro j hj;unfold b137;split_ifs <;> first | rfl | exact h j hj
 have h2:Agree Early (b181 s (b137 s base)) (b181 s (b137 s base')):=by intro j hj;unfold b181;split_ifs <;> first | rfl | exact h1 j hj
 unfold dbank
 exact lower_agree _ _ _ _ _ _ _ h2
lemma ldp_early (base base':Fin 364→ℚ)(h:Agree Early base base'):Agree Early (ldp x s base) (ldp x s base'):=by
 unfold ldp
 apply dbank_agreeL
 intro i hi
 exact (support_early x s base i hi).trans ((h i hi).trans (support_early x s base' i hi).symm)
lemma lroot215_early (base:Fin 364→ℚ):Agree Early (lroot215 x C s base) base:=by
 intro i hi;change i.val<207 at hi;unfold lroot215;split_ifs <;> first | rfl | (subst i;exfalso;omega)
lemma lroot228_early (base:Fin 364→ℚ):Agree Early (lroot228 x C s base) base:=by
 intro i hi;change i.val<207 at hi;unfold lroot228;split_ifs <;> first | rfl | (subst i;exfalso;omega)
lemma ldp_support_early (base:Fin 364→ℚ):Agree Early (ldp x s base) (dbank s base):=
 dbank_agreeL s _ _ (support_early x s base)
include hY hZ in
lemma ldp_at_support (base:Fin 364→ℚ)(k:Fin 4):
 ldp x s base (supportRead k)=s.raw (supportRead k)*(lsupport x s k (ldp x s base)).num+s.raw (supportReadNext k)*s.q:=by
 rw [(lsupport_local x s hY hZ k).2 _ _ (ldp_support_early x s base)]
 fin_cases k <;> simp [ldp,dbank,b181,b137,lsupportBank,lower,early,supportRead,supportReadNext]
lemma ldp_late_same (base:Fin 364→ℚ)(j:Fin 364)(hj:j.val≥215):
 ldp x s base j=base j:=by
 have h (k:Fin 364)(hk:k.val<215):j≠k:=by intro e; subst j; omega
 simp only [ldp,dbank,lower,early,b181,b137,lsupportBank,
   if_neg (h 167 (by decide)),if_neg (h 169 (by decide)),if_neg (h 171 (by decide)),if_neg (h 173 (by decide)),
   if_neg (h 143 (by decide)),if_neg (h 145 (by decide)),if_neg (h 149 (by decide)),if_neg (h 151 (by decide)),
   if_neg (h 155 (by decide)),if_neg (h 157 (by decide)),if_neg (h 161 (by decide)),if_neg (h 163 (by decide)),
   if_neg (h 181 (by decide)),if_neg (h 137 (by decide)),if_neg (h 139 (by decide)),
   if_neg (h 207 (by decide)),if_neg (h 209 (by decide)),if_neg (h 211 (by decide)),if_neg (h 213 (by decide))]
lemma lroot228_before (base:Fin 364→ℚ):Agree Before228 (ldp x s (lroot228 x C s base)) (ldp x s base):=by
 intro j hj
 rcases hj with he|hl|hl
 · exact ldp_early x s _ _ (lroot228_early x C s base) j he
 · subst j;rw [ldp_late_same x s _ _ (by decide),ldp_late_same x s _ _ (by decide)]
   simp [lroot228]
 · subst j;rw [ldp_late_same x s _ _ (by decide),ldp_late_same x s _ _ (by decide)]
   simp [lroot228]
include hX hY hZ
theorem lbank_root228:
 lbank x C s 228=s.raw 228*(lproj x C s (lbank x C s)).num+s.raw 229*s.q:=by
 let base:=lroot215 x C s (late s (fun _=>1))
 change ldp x s (lroot228 x C s base) 228=s.raw 228*(lproj x C s (ldp x s (lroot228 x C s base))).num+s.raw 229*s.q
 rw [(lproj_local x C s hX hY hZ).2 _ _ (lroot228_before x C s base)]
 rw [ldp_late_same x s _ _ (by decide)]
 simp [lroot228]
theorem lbank_root215:
 lbank x C s 215=s.raw 215*(lead215 (lG4 x C s (lbank x C s))).num+s.raw 216*s.q:=by
 let base:=late s (fun _=>1)
 let b1:=lroot215 x C s base
 let b2:=lroot228 x C s b1
 have h:Agree Early (ldp x s b2) (ldp x s base):=
  ldp_early x s _ _ (fun j hj=>(lroot228_early x C s b1 j hj).trans (lroot215_early x C s base j hj))
 change ldp x s b2 215=s.raw 215*(lead215 (lG4 x C s (ldp x s b2))).num+s.raw 216*s.q
 have he:lead215 (lG4 x C s (ldp x s b2))=lead215 (lG4 x C s (ldp x s base)):=(llead_local x C s hX hY hZ).2 _ _ h
 rw [he]
 rw [ldp_late_same x s _ _ (by decide)]
 simp [b2,b1,lroot228,lroot215]
#print axioms ldp_at_support
#print axioms lbank_root215
#print axioms lbank_root228
end
end AtlasD6LabelRootSame