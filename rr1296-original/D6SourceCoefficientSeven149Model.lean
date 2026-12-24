import D6SourceCoefficientSevenInterfaceMap
import D6SourceCoefficientAtlasPack490
set_option linter.all false
namespace AtlasD6SevenActual
open AtlasD6SevenInterface AtlasD6SourceMultiCRT
noncomputable local instance sgCoeffCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
noncomputable section
def sgCoeffAssign (H S Z:AtlasPI490)(tail:Fin 149→AtlasPI490):Fin 3⊕Fin 149→AtlasPI490:=
 Sum.elim (![H,S,Z]) tail
def sgCoeffBase (H S Z:AtlasPI490)(tail:Fin 149→AtlasPI490):MvPolynomial (Fin 3⊕Fin 149) ℤ→+*AtlasPI490:=
 MvPolynomial.eval₂Hom MvPolynomial.C (sgCoeffAssign H S Z tail)
theorem sgCoeffBase_relation (n H S Z Q:AtlasPI490)(tail:Fin 149→AtlasPI490)(hq:4*Z^3-S^6+H^6=n*Q):
 n*Q=sgCoeffBase H S Z tail (gammaP (Fin 149) ℤ):=by
 rw [←hq]
 unfold gammaP
 rw [map_add,map_sub,map_mul,map_ofNat,map_pow,map_pow,map_pow]
 simp [sgCoeffBase,sgCoeffAssign]
def sgCoeffEval (n H S Z Q:AtlasPI490)(tail:Fin 149→AtlasPI490)(hq:4*Z^3-S^6+H^6=n*Q):SevenGammaR→+*AtlasPI490:=
 interfaceEval (gammaP (Fin 149) ℤ) (sgCoeffBase H S Z tail) n Q (sgCoeffBase_relation n H S Z Q tail hq)
theorem sgCoeffAssign_eval (v:Fin 490→ℤ)(H S Z:AtlasPI490)(tail:Fin 149→AtlasPI490):
 MvPolynomial.eval v∘sgCoeffAssign H S Z tail=sgIntAssign (MvPolynomial.eval v H) (MvPolynomial.eval v S) (MvPolynomial.eval v Z) (MvPolynomial.eval v∘tail):=by
 funext i
 cases i with
 | inl i=>fin_cases i <;> simp [Function.comp_def,sgCoeffAssign,sgIntAssign]
 | inr i=>rfl
theorem sgCoeffBase_eval (v:Fin 490→ℤ)(H S Z:AtlasPI490)(tail:Fin 149→AtlasPI490):
 (MvPolynomial.eval v).comp (sgCoeffBase H S Z tail)=
 MvPolynomial.eval (sgIntAssign (MvPolynomial.eval v H) (MvPolynomial.eval v S) (MvPolynomial.eval v Z) (MvPolynomial.eval v∘tail)):=by
 ext j
 · simp [sgCoeffBase]
 · simpa [sgCoeffBase] using congrFun (sgCoeffAssign_eval v H S Z tail) j
theorem sgInterface_congr (f g:MvPolynomial (Fin 3⊕Fin 149) ℤ→+*ℤ)(hf:f=g)(n q:ℤ)
 (h:n*q=f (gammaP (Fin 149) ℤ))(h':n*q=g (gammaP (Fin 149) ℤ)):
 interfaceEval (gammaP (Fin 149) ℤ) f n q h=interfaceEval (gammaP (Fin 149) ℤ) g n q h':=by
 subst g;rfl
theorem sgCoeffEval_comp (n H S Z Q:AtlasPI490)(tail:Fin 149→AtlasPI490)(hq:4*Z^3-S^6+H^6=n*Q)(v:Fin 490→ℤ)
 (hv:4*(MvPolynomial.eval v Z)^3-(MvPolynomial.eval v S)^6+(MvPolynomial.eval v H)^6=MvPolynomial.eval v n*MvPolynomial.eval v Q):
 (MvPolynomial.eval v).comp (sgCoeffEval n H S Z Q tail hq)=
 sgIntEval (MvPolynomial.eval v n) (MvPolynomial.eval v H) (MvPolynomial.eval v S) (MvPolynomial.eval v Z) (MvPolynomial.eval v Q) (MvPolynomial.eval v∘tail) hv:=by
 unfold sgCoeffEval sgIntEval
 have h':MvPolynomial.eval v n*MvPolynomial.eval v Q=((MvPolynomial.eval v).comp (sgCoeffBase H S Z tail)) (gammaP (Fin 149) ℤ):=by
   rw [←map_mul,sgCoeffBase_relation n H S Z Q tail hq]
   rfl
 rw [interfaceEval_comp_map _ _ _ _ _ _ h']
 exact sgInterface_congr _ _ (sgCoeffBase_eval v H S Z tail) _ _ _ _
theorem sgCoeffEval_out (n H S Z Q:AtlasPI490)(tail:Fin 149→AtlasPI490)(hq:4*Z^3-S^6+H^6=n*Q)(tag:Fin 16)(pos:Bool):
 ∃out:Fin 5→AtlasPI490,cube out=0 ∧
 ∀v:Fin 490→ℤ,∀hv:4*(MvPolynomial.eval v Z)^3-(MvPolynomial.eval v S)^6+(MvPolynomial.eval v H)^6=MvPolynomial.eval v n*MvPolynomial.eval v Q,
 MvPolynomial.eval v∘out=sgActualSeven149 (MvPolynomial.eval v n) (MvPolynomial.eval v H) (MvPolynomial.eval v S) (MvPolynomial.eval v Z) (MvPolynomial.eval v Q) (MvPolynomial.eval v∘tail) hv tag pos:=by
 obtain ⟨a,ha,hk⟩:=sgActualFinal_exists tag pos
 let F:=sgCoeffEval n H S Z Q tail hq
 refine ⟨F∘a,?_,?_⟩
 · have h:=congrArg F ha
   simpa only [cube,map_sum,map_pow,map_zero,Function.comp_apply] using h
 · intro v hv
   let G:=sgIntEval (MvPolynomial.eval v n) (MvPolynomial.eval v H) (MvPolynomial.eval v S) (MvPolynomial.eval v Z) (MvPolynomial.eval v Q) (MvPolynomial.eval v∘tail) hv
   have he:(MvPolynomial.eval v).comp F=G:=sgCoeffEval_comp n H S Z Q tail hq v hv
   funext j
   change ((MvPolynomial.eval v).comp F) (a j)=sgActualIntOut G tag pos j
   rw [he]
   apply mul_left_cancel₀ (show (sevenK:ℤ)≠0 by norm_num [sevenK])
   rw [sgActualIntOut_exact]
   have h:=congrArg G (hk j)
   simpa only [map_mul,sgEval_K] using h
#print axioms sgCoeffEval_comp
#print axioms sgCoeffEval_out
end
end AtlasD6SevenActual


