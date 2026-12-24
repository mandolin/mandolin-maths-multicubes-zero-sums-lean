import D6SourceZeroTagProjectionLocal
import D6SourceGeneralLabelBankSame
import D6LabelRootSame
set_option linter.all false
namespace AtlasD6SourceLabel
open AtlasD6FourDLocality AtlasD6PortLocality AtlasD6FirstSupportRoot AtlasD6ActualRoot228 AtlasD6LabelRootLocal AtlasD6UniversalStart AtlasD6UniversalBank AtlasD6ActualLowerBank
open AtlasD6SourceCell AtlasD6LabelRootSupport AtlasD6LabelRootBank AtlasD6GenericLabelPacks
open GammaActualAllFixedNat D6FormalActualPorts D6PhysicalActualELiteral D6Tag1ActualUpperPorts
noncomputable section
variable (s:Start ℚ)
variable (hX:∀j,DenSupport Early (s.pts.x j))(hY:∀j,DenSupport Early (s.pts.y j))(hZ:∀j,DenSupport Early (s.pts.z j))
lemma zeroSupport_early (base:Fin 364→ℚ):Agree Early (zeroAllSupport s base) base:=by
 intro i hi
 change i.val<207 at hi
 unfold zeroAllSupport
 split_ifs <;> first | rfl | (subst i; exfalso; omega)
lemma zdp_early (base base':Fin 364→ℚ)(h:Agree Early base base'):Agree Early (zeroDpFull s base) (zeroDpFull s base'):=by
 unfold zeroDpFull
 apply dbank_agreeL
 intro i hi
 exact (zeroSupport_early s base i hi).trans ((h i hi).trans (zeroSupport_early s base' i hi).symm)
lemma zroot215_early (base:Fin 364→ℚ):Agree Early (zeroRoot215 s base) base:=by
 intro i hi;change i.val<207 at hi;unfold zeroRoot215;split_ifs <;> first | rfl | (subst i;exfalso;omega)
lemma zroot228_early (base:Fin 364→ℚ):Agree Early (zeroRoot228 s base) base:=by
 intro i hi;change i.val<207 at hi;unfold zeroRoot228;split_ifs <;> first | rfl | (subst i;exfalso;omega)
lemma zdp_zeroSupport_early (base:Fin 364→ℚ):Agree Early (zeroDpFull s base) (dbank s base):=
 dbank_agreeL s _ _ (zeroSupport_early s base)
include hY hZ in
lemma zdp_at_support (base:Fin 364→ℚ)(k:Fin 4):
 zeroDpFull s base (supportRead k)=s.raw (supportRead k)*(zeroSup s k (zeroDpFull s base)).num+s.raw (supportReadNext k)*s.q:=by
 rw [(zeroSup_local s hY hZ k).2 _ _ (zdp_zeroSupport_early s base)]
 fin_cases k <;> simp [zeroDpFull,dbank,b181,b137,zeroAllSupport,lower,early,supportRead,supportReadNext]
lemma zdp_late_same (base:Fin 364→ℚ)(j:Fin 364)(hj:j.val≥215):
 zeroDpFull s base j=base j:=by
 have h (k:Fin 364)(hk:k.val<215):j≠k:=by intro e; subst j; omega
 simp only [zeroDpFull,dbank,lower,early,b181,b137,zeroAllSupport,
   if_neg (h 167 (by decide)),if_neg (h 169 (by decide)),if_neg (h 171 (by decide)),if_neg (h 173 (by decide)),
   if_neg (h 143 (by decide)),if_neg (h 145 (by decide)),if_neg (h 149 (by decide)),if_neg (h 151 (by decide)),
   if_neg (h 155 (by decide)),if_neg (h 157 (by decide)),if_neg (h 161 (by decide)),if_neg (h 163 (by decide)),
   if_neg (h 181 (by decide)),if_neg (h 137 (by decide)),if_neg (h 139 (by decide)),
   if_neg (h 207 (by decide)),if_neg (h 209 (by decide)),if_neg (h 211 (by decide)),if_neg (h 213 (by decide))]
lemma zroot228_before (base:Fin 364→ℚ):Agree Before228 (zeroDpFull s (zeroRoot228 s base)) (zeroDpFull s base):=by
 intro j hj
 rcases hj with he|hl|hl
 · exact zdp_early s _ _ (zroot228_early s base) j he
 · subst j;rw [zdp_late_same s _ _ (by decide),zdp_late_same s _ _ (by decide)]
   simp [zeroRoot228]
 · subst j;rw [zdp_late_same s _ _ (by decide),zdp_late_same s _ _ (by decide)]
   simp [zeroRoot228]
include hX hY hZ
theorem zbank_root228:
 zeroBank s 228=s.raw 228*(zeroProj s (zeroBank s)).num+s.raw 229*s.q:=by
 let base:=zeroRoot215 s (late s (fun _=>1))
 change zeroDpFull s (zeroRoot228 s base) 228=s.raw 228*(zeroProj s (zeroDpFull s (zeroRoot228 s base))).num+s.raw 229*s.q
 rw [(zeroProj_local s hX hY hZ).2 _ _ (zroot228_before s base)]
 rw [zdp_late_same s _ _ (by decide)]
 simp [zeroRoot228]
theorem zbank_root215:
 zeroBank s 215=s.raw 215*(lead215 (zeroG4 s (zeroBank s))).num+s.raw 216*s.q:=by
 let base:=late s (fun _=>1)
 let b1:=zeroRoot215 s base
 let b2:=zeroRoot228 s b1
 have h:Agree Early (zeroDpFull s b2) (zeroDpFull s base):=
  zdp_early s _ _ (fun j hj=>(zroot228_early s b1 j hj).trans (zroot215_early s base j hj))
 change zeroDpFull s b2 215=s.raw 215*(lead215 (zeroG4 s (zeroDpFull s b2))).num+s.raw 216*s.q
 have he:lead215 (zeroG4 s (zeroDpFull s b2))=lead215 (zeroG4 s (zeroDpFull s base)):=(zeroLead_local s hX hY hZ).2 _ _ h
 rw [he]
 rw [zdp_late_same s _ _ (by decide)]
 simp [b2,b1,zeroRoot228,zeroRoot215]
#print axioms zdp_at_support
#print axioms zbank_root215
#print axioms zbank_root228
end
end AtlasD6SourceLabel
