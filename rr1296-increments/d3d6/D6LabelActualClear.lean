import D6LabelFoldActual
set_option linter.all false
namespace AtlasD6LabelActualClear
open Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6PhysicalActualELiteral D6LiteralAdjMV D6LiteralTapes
open AtlasD6PhaseUpper AtlasD6GenericLabelProjection AtlasD6GenericLabelZEZ AtlasD6GenericLabelYE AtlasD6LabelResidual AtlasD6LabelActualStage AtlasD6LabelRootSupport AtlasD6LabelRootBank AtlasD6LabelRootSame AtlasD6LabelFoldActual AtlasD6UniversalStart AtlasD6GenericLabelPacks AtlasD6GenericLabelBasis AtlasD6GenericActualStart AtlasD6GenericLabelClear
open GammaActualAllFixedNat GammaActualFixedBasis GammaActualIntegralFixedHandoff AtlasD6ActualIntegerAllInputs AtlasD6ActualLowerSession AtlasD6LabelDegree
variable {K:Type*}[Field K][CharZero K]
noncomputable section
variable (x:Tag)(B:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(v:Fin 364→ℤ)
local notation "s" => Qstart v
local notation "d" => ld x B v
lemma simpleRoots:
 d 217=(Qstart v).raw 217+(Qstart v).raw 218*(Qstart v).q ∧ d 230=(Qstart v).raw 230+(Qstart v).raw 231*(Qstart v).q ∧
 d 241=(Qstart v).raw 241+(Qstart v).raw 242*(Qstart v).q ∧ d 252=(Qstart v).raw 252+(Qstart v).raw 253*(Qstart v).q ∧ d 274=ctrEta (Qstart v).raw+ctrXi (Qstart v).raw*(Qstart v).q:=by
 unfold ld lbank
 rw [ldp_late_same x s _ 217 (by decide),ldp_late_same x s _ 230 (by decide),ldp_late_same x s _ 241 (by decide),ldp_late_same x s _ 252 (by decide),ldp_late_same x s _ 274 (by decide)]
 simp [lroot228,lroot215,AtlasD6UniversalBank.late]
theorem conditional_clear (φ:ℚ→+*K)(hd:∀j,φ (d j)≠0)(negate:Bool)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (hOld:∀ a b:K,(a=U ∨ a=U*W ∨ a=U*W^2)→(b=I ∨ b= -I)→
 OldRows a b x (labAB x.n) (fixedStart a b (basisData B) (value φ d∘lAA x B s d))) :
 let raw := (Qstart v).raw
 let q := (Qstart v).q
 let st := lS4 x B s d
 let G := st.G
 let D := lateDD d raw q G negate
 let Y := label_lateY x.n d raw q G negate (lA x B s d) (lB x B s d) (lC x B s d)
 let E := label_lateE x.n d raw q G negate (lA x B s d) (lB x B s d) (lC x B s d) st.H st.err
 let hD := late_divisor_specs φ d raw q G negate D (by simp [D])
 let P := phasePhysicalSameChartUpper negate φ d raw hd q D Y E hD.1 hD.2.1
 let o := tag1Normal raw (tag1Clear d (readUnaltered P.N) (readUnaltered P.H) (readUnaltered P.S) (readUnaltered P.Z) (readUnaltered P.E))
 o.1=P.N.num ∧ 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2 := by
 have hr:=residual4 x B v φ hd U I W hu hi hw hw' hOld
 have h215:=lbank_root215 x B s (hX v) (hY v) (hZ v)
 have h228:=lbank_root228 x B s (hX v) (hY v) (hZ v)
 have hS:=simpleRoots x B v
 have hn:9≤x.n:=(physical_tail_length x).1
 have hG:=lS4G x B s d
 have r215:d 215=(Qstart v).raw 215*(lead215 (lS4 x B s d).G).num+(Qstart v).raw 216*(Qstart v).q:=by rw [hG];exact h215
 have r228:d 228=(Qstart v).raw 228*(actualSupportD d 8 (padded (List.ofFn (D0Tape d (Qstart v).raw (Qstart v).q (lS4 x B s d).G))) (List.ofFn (AtlasD6GenericLabelProjection.label_R x.n d (lA x B s d) (lB x B s d) (lC x B s d)))).1.num+(Qstart v).raw 229*(Qstart v).q:=by rw [hG];exact h228
 exact label_clear_from_fold_residual x.n hn φ (RingHom.injective φ) d (Qstart v).raw hd (Qstart v).q (lS4 x B s d).G negate _ _ _ r215 hS.1 r228 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2 (lS4 x B s d).H (lS4 x B s d).err hr
#print axioms conditional_clear
end
end AtlasD6LabelActualClear