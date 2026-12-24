import D6SourceGeneralLabelProjectionLocal
import D6LabelRootSame
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6FourDLocality AtlasD6PortLocality AtlasD6FirstSupportRoot AtlasD6ActualRoot228 AtlasD6LabelRootLocal AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6ActualLowerBank
open AtlasD6SourceCell AtlasD6LabelRootSupport AtlasD6LabelRootBank AtlasD6GenericLabelPacks
open GammaActualAllFixedNat D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualUpperPorts
noncomputable section
variable (s:Start ℚ)(x:Tag)(T:LabelBasis (labelRank x))(L:ColumnLayout)
variable (hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))
lemma support_early (base:Fin 364→ℚ):Agree Early (labelAllSupport s x T L base) base:=by
 intro i hi
 change i.val<207 at hi
 unfold labelAllSupport
 split_ifs <;> first | rfl | (subst i; exfalso; omega)
lemma dbank_agreeL (base base':Fin 364→ℚ)(h:Agree Early base base'):Agree Early (dbank s base) (dbank s base'):=by
 have h1:Agree Early (b137 s base) (b137 s base'):=by intro j hj;unfold b137;split_ifs <;> first | rfl | exact h j hj
 have h2:Agree Early (b181 s (b137 s base)) (b181 s (b137 s base')):=by intro j hj;unfold b181;split_ifs <;> first | rfl | exact h1 j hj
 unfold dbank
 exact lower_agree _ _ _ _ _ _ _ h2
lemma ldp_early (base base':Fin 364→ℚ)(h:Agree Early base base'):Agree Early (labelDpFull s x T L base) (labelDpFull s x T L base'):=by
 unfold labelDpFull
 apply dbank_agreeL
 intro i hi
 exact (support_early s x T L base i hi).trans ((h i hi).trans (support_early s x T L base' i hi).symm)
lemma lroot215_early (base:Fin 364→ℚ):Agree Early (labelRoot215 s x T L base) base:=by
 intro i hi;change i.val<207 at hi;unfold labelRoot215;split_ifs <;> first | rfl | (subst i;exfalso;omega)
lemma lroot228_early (base:Fin 364→ℚ):Agree Early (labelRoot228 s x T L base) base:=by
 intro i hi;change i.val<207 at hi;unfold labelRoot228;split_ifs <;> first | rfl | (subst i;exfalso;omega)
lemma ldp_support_early (base:Fin 364→ℚ):Agree Early (labelDpFull s x T L base) (dbank s base):=
 dbank_agreeL s _ _ (support_early s x T L base)
include hY hZ in
lemma ldp_at_support (base:Fin 364→ℚ)(k:Fin 4):
 labelDpFull s x T L base (supportRead k)=s.raw (supportRead k)*(labelSup s x T L k (labelDpFull s x T L base)).num+s.raw (supportReadNext k)*s.q:=by
 rw [(labelSup_local s x T L hY hZ k).2 _ _ (ldp_support_early s x T L base)]
 fin_cases k <;> simp [labelDpFull,dbank,b181,b137,labelAllSupport,lower,early,supportRead,supportReadNext]
lemma ldp_late_same (base:Fin 364→ℚ)(j:Fin 364)(hj:j.val≥215):
 labelDpFull s x T L base j=base j:=by
 have h (k:Fin 364)(hk:k.val<215):j≠k:=by intro e; subst j; omega
 simp only [labelDpFull,dbank,lower,early,b181,b137,labelAllSupport,
   if_neg (h 167 (by decide)),if_neg (h 169 (by decide)),if_neg (h 171 (by decide)),if_neg (h 173 (by decide)),
   if_neg (h 143 (by decide)),if_neg (h 145 (by decide)),if_neg (h 149 (by decide)),if_neg (h 151 (by decide)),
   if_neg (h 155 (by decide)),if_neg (h 157 (by decide)),if_neg (h 161 (by decide)),if_neg (h 163 (by decide)),
   if_neg (h 181 (by decide)),if_neg (h 137 (by decide)),if_neg (h 139 (by decide)),
   if_neg (h 207 (by decide)),if_neg (h 209 (by decide)),if_neg (h 211 (by decide)),if_neg (h 213 (by decide))]
lemma lroot228_before (base:Fin 364→ℚ):Agree Before228 (labelDpFull s x T L (labelRoot228 s x T L base)) (labelDpFull s x T L base):=by
 intro j hj
 rcases hj with he|hl|hl
 · exact ldp_early s x T L _ _ (lroot228_early s x T L base) j he
 · subst j;rw [ldp_late_same s x T L _ _ (by decide),ldp_late_same s x T L _ _ (by decide)]
   simp [labelRoot228]
 · subst j;rw [ldp_late_same s x T L _ _ (by decide),ldp_late_same s x T L _ _ (by decide)]
   simp [labelRoot228]
include hX hY hZ
theorem lbank_root228:
 labelBank s x T L 228=s.raw 228*(labelProj s x T L (labelBank s x T L)).num+s.raw 229*s.q:=by
 let base:=labelRoot215 s x T L (late s (fun _=>1))
 change labelDpFull s x T L (labelRoot228 s x T L base) 228=s.raw 228*(labelProj s x T L (labelDpFull s x T L (labelRoot228 s x T L base))).num+s.raw 229*s.q
 rw [(labelProj_local s x T L hX hY hZ).2 _ _ (lroot228_before s x T L base)]
 rw [ldp_late_same s x T L _ _ (by decide)]
 simp [labelRoot228]
theorem lbank_root215:
 labelBank s x T L 215=s.raw 215*(lead215 (labelG4 s x T L (labelBank s x T L))).num+s.raw 216*s.q:=by
 let base:=late s (fun _=>1)
 let b1:=labelRoot215 s x T L base
 let b2:=labelRoot228 s x T L b1
 have h:Agree Early (labelDpFull s x T L b2) (labelDpFull s x T L base):=
  ldp_early s x T L _ _ (fun j hj=>(lroot228_early s x T L b1 j hj).trans (lroot215_early s x T L base j hj))
 change labelDpFull s x T L b2 215=s.raw 215*(lead215 (labelG4 s x T L (labelDpFull s x T L b2))).num+s.raw 216*s.q
 have he:lead215 (labelG4 s x T L (labelDpFull s x T L b2))=lead215 (labelG4 s x T L (labelDpFull s x T L base)):=(labelLead_local s x T L hX hY hZ).2 _ _ h
 rw [he]
 rw [ldp_late_same s x T L _ _ (by decide)]
 simp [b2,b1,labelRoot228,labelRoot215]
#print axioms ldp_at_support
#print axioms lbank_root215
#print axioms lbank_root228
end
end AtlasD6SourceLabel