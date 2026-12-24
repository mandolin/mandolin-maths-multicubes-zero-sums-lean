import D6LabelFullOutput
import D6WeightedLabelDirect
import D6LabelRealGuard
set_option linter.all false
namespace AtlasD6LabelGuardRemoved
open Polynomial D6PhysicalActualELiteral D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6Tag1PhysicalOrchestration
open AtlasD6WeightedLabelDirect AtlasD6LabelActualClear AtlasD6LabelFoldActual AtlasD6LabelRootSame AtlasD6LabelDegree AtlasD6ActualLowerSession AtlasD6LabelFullOutput AtlasD6WeightedLabelActualClear AtlasD6WeightedOutput AtlasD6WeightedUpper AtlasD6LabelActualStage AtlasD6LabelRootBank AtlasD6LabelRootSupport AtlasD6LabelResidual AtlasD6UniversalStart AtlasD6PolyEmbed364 AtlasD6ActualIntegerAllInputs AtlasD6ActualIntOutput AtlasD6FinalNormalMap AtlasD6LabelRealGuard AtlasD6ExactStartAdapter AtlasD6GenericActualStart AtlasD6GenericLabelBasis AtlasD6GenericLabelPacks AtlasD6GenericLabelYE GammaActualAllFixedNat GammaActualFixedBasis GammaActualIntegralFixedHandoff
variable {K:Type*}[Field K][CharZero K]
noncomputable section
variable (x:Tag)(B:Fin (msize x.n)→Fin 24→Fin 6→ℤ)(negate sg:Bool)(k:Nat)
def rel {R:Type*}[CommRing R](o:R×R×R×R×R):R:=
 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6-o.1*o.2.2.2.2
lemma rel_map {R S:Type*}[CommRing R][CommRing S](f:R→+*S)(o:R×R×R×R×R):
 f (rel o)=rel (tupleMap f o):=by simp [rel,tupleMap,map_ofNat]
attribute [local irreducible] weightDirect weightOutDirect lG4 lbank label_lateY label_lateE lateDD
set_option maxRecDepth 2048 in
lemma conditional_output_rel (φ:ℚ→+*K)(v:Fin 364→ℤ)(hd:∀j,φ (ld x B v j)≠0)
 (U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (hOld:∀ a b:K,(a=U ∨ a=U*W ∨ a=U*W^2)→(b=I ∨ b= -I)→
 OldRows a b x (labAB x.n) (fixedStart a b (basisData B) (value φ (ld x B v)∘lAA x B (Qstart v) (ld x B v)))):
 rel (lOut x B (Qstart v) negate sg k)=0:=by
 let d:=ld x B v
 let s:=Qstart v
 let st:=lS4 x B s d
 let G:=lG4 x B s d
 have hr:=residual4 x B v φ hd U I W hu hi hw hw' hOld
 have h215:=lbank_root215 x B s (hX v) (hY v) (hZ v)
 have h228:=lbank_root228 x B s (hX v) (hY v) (hZ v)
 have hS:=simpleRoots x B v
 have hn:9≤x.n:=(physical_tail_length x).1
 have hr' : GammaActualActiveFloor.norm3 GammaActualLowerTerminal.P (pol φ d (lA x B s d)) (pol φ d (lB x B s d)) (pol φ d (lC x B s d))=
      pol φ d st.H*pol φ d G+C (φ s.q)*pol φ d st.err:=by
   have hg : st.G=G:=lS4G x B s d
   rw [←hg]
   exact hr
 have h:=weighted_label_direct_from_fold sg k x.n hn φ (RingHom.injective φ) d s.raw hd s.q G negate (lA x B s d) (lB x B s d) (lC x B s d) h215 hS.1 h228 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2 st.H st.err hr'
 have ho:lOut x B s negate sg k=weightOutDirect d s.raw (weightDirect negate sg k d s.raw s.q
   (lateDD d s.raw s.q G negate)
   (label_lateY x.n d s.raw s.q G negate (lA x B s d) (lB x B s d) (lC x B s d))
   (label_lateE x.n d s.raw s.q G negate (lA x B s d) (lB x B s d) (lC x B s d) st.H st.err)) (k+1):=by
   unfold lOut lD lY lE d ld s st G
   rfl
 rw [show lOut x B (Qstart v) negate sg k=_ from ho,rel]
 exact sub_eq_zero.mpr h.2
theorem polynomial_identity_of_OldRows (φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (hOld:∀ v:Fin 364→ℤ, (∀j,ld x B v j≠0)→∀ a b:K,(a=U ∨ a=U*W ∨ a=U*W^2)→(b=I ∨ b= -I)→
 OldRows a b x (labAB x.n) (fixedStart a b (basisData B) (value φ (ld x B v)∘lAA x B (Qstart v) (ld x B v)))):
 rel (lOut x B Pstart negate sg k)=0:=by
 apply actual_label_specialize x B
 intro v hv
 rw [rel_map,lOut_map,evalStart]
 exact conditional_output_rel x B negate sg k φ v (fun j h=>hv j ((RingHom.injective φ) (h.trans (map_zero φ).symm))) U I W hu hi hw hw' (hOld v hv)
theorem all_integer_output_of_OldRows (φ:ℚ→+*K)(U I W:K)(hu:U^3=2)(hi:I^2= -1)(hw:W^3=1)(hw':W≠1)
 (hOld:∀ v:Fin 364→ℤ, (∀j,ld x B v j≠0)→∀ a b:K,(a=U ∨ a=U*W ∨ a=U*W^2)→(b=I ∨ b= -I)→
 OldRows a b x (labAB x.n) (fixedStart a b (basisData B) (value φ (ld x B v)∘lAA x B (Qstart v) (ld x B v))))
 (v:Fin 364→ℤ):
 ∃ o:ℤ×ℤ×ℤ×ℤ×ℤ,tupleMap castQ o=lOut x B (Qstart v) negate sg k ∧ rel o=0:=by
 obtain ⟨s,hs⟩:=realStartInt v
 refine ⟨lOut x B s negate sg k,?_,?_⟩
 · rw [lOut_map,hs]
 · have hc : Function.Injective castQ := Int.cast_injective
   apply hc
   rw [map_zero,rel_map,lOut_map,hs]
   have hp:=congrArg (ev v) (polynomial_identity_of_OldRows x B negate sg k φ U I W hu hi hw hw' hOld)
   rw [map_zero,rel_map,lOut_map,evalStart] at hp
   exact hp
#print axioms polynomial_identity_of_OldRows
#print axioms all_integer_output_of_OldRows
end
end AtlasD6LabelGuardRemoved