import D6SourceCoefficientSelectorQuotient
import D6SourceCoefficientGammaFromStartupLine
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial MvPolynomial AtlasD6PolyEmbed364 AtlasD6UniversalStart AtlasD6PortMap AtlasD6CoefficientActual AtlasD6SourceLabel
noncomputable section
abbrev selectorPolyQ (t:EvalTree):Polynomial ℚ:=t.poly.map (Int.castRingHom ℚ)
theorem selectorPolyQ_monic (t:EvalTree):(selectorPolyQ t).Monic:=t.poly_monic.map _
theorem selectorPolyQ_natDegree (t:EvalTree):(selectorPolyQ t).natDegree=t.points.length:=by
 rw [selectorPolyQ,Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective),t.poly_natDegree]
theorem selectorPolyQ_ne_one (t:EvalTree):selectorPolyQ t≠1:=by
 intro h
 have hh:=selectorPolyQ_natDegree t
 rw [h,Polynomial.natDegree_one] at hh
 have hp:=t.points_nonempty
 omega
theorem selectorPolyQ_degree_ne_zero (t:EvalTree):(selectorPolyQ t).degree≠0:=by
 rw [Polynomial.degree_eq_natDegree (selectorPolyQ_monic t).ne_zero,selectorPolyQ_natDegree]
 exact_mod_cast Nat.ne_of_gt t.points_nonempty
instance selectorPolyQ_nontrivial (t:EvalTree):Nontrivial (AdjoinRoot (selectorPolyQ t)):=
 AdjoinRoot.nontrivial _ (selectorPolyQ_degree_ne_zero t)
def quotientCastQ (t:EvalTree):AdjoinRoot t.poly→+*AdjoinRoot (selectorPolyQ t):=
 AdjoinRoot.map (Int.castRingHom ℚ) t.poly (selectorPolyQ t) (dvd_refl _)
def quotientRepQ (t:EvalTree)(a:AdjoinRoot (selectorPolyQ t)):Polynomial ℚ:=
 AdjoinRoot.modByMonicHom (selectorPolyQ_monic t) a
theorem quotientRepQ_mk (t:EvalTree)(p:Polynomial ℚ):
 quotientRepQ t (AdjoinRoot.mk (selectorPolyQ t) p)=p%ₘselectorPolyQ t:=
 AdjoinRoot.modByMonicHom_mk (selectorPolyQ_monic t) p
theorem quotientRepQ_exact (t:EvalTree)(a:AdjoinRoot (selectorPolyQ t)):
 AdjoinRoot.mk (selectorPolyQ t) (quotientRepQ t a)=a:=
 AdjoinRoot.mk_leftInverse (selectorPolyQ_monic t) a
theorem quotientRepQ_degree (t:EvalTree)(a:AdjoinRoot (selectorPolyQ t)):
 (quotientRepQ t a).natDegree<t.points.length:=by
 induction a using AdjoinRoot.induction_on with
 | ih p=>rw [quotientRepQ_mk,←selectorPolyQ_natDegree t];exact Polynomial.natDegree_modByMonic_lt _ (selectorPolyQ_monic t) (selectorPolyQ_ne_one t)
theorem quotientCastQ_mk (t:EvalTree)(p:Polynomial ℤ):
 quotientCastQ t (AdjoinRoot.mk t.poly p)=AdjoinRoot.mk (selectorPolyQ t) (p.map (Int.castRingHom ℚ)):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>simp [Polynomial.map_add,map_add,hp,hq]
 | monomial n a=>
   rw [←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]
   simp only [map_mul,map_pow]
   simp [quotientCastQ,AdjoinRoot.map_root]
theorem quotientRep_cast (t:EvalTree)(a:AdjoinRoot t.poly):
 quotientRepQ t (quotientCastQ t a)=Polynomial.map (Int.castRingHom ℚ) (quotientRep t a):=by
 induction a using AdjoinRoot.induction_on with
 | ih p=>rw [quotientCastQ_mk,quotientRepQ_mk,quotientRep_mk,Polynomial.map_modByMonic _ t.poly_monic]
theorem quotientCastQ_injective (t:EvalTree):Function.Injective (quotientCastQ t):=by
 intro a b h
 have hr:=congrArg (quotientRepQ t) h
 rw [quotientRep_cast,quotientRep_cast] at hr
 have hrep:=Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hr
 simpa only [quotientRep_exact] using congrArg (AdjoinRoot.mk t.poly) hrep
#print axioms selectorPolyQ_natDegree
#print axioms quotientRepQ_degree
#print axioms quotientCastQ_mk
#print axioms quotientRep_cast
#print axioms quotientCastQ_injective
end
end AtlasD6SourceMultiCRT






