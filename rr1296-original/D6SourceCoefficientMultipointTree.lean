import D6SourceCoefficientPaddedStartupLine
namespace AtlasD6SourceMultiCRT
open Polynomial
inductive EvalTree where
 | leaf : ℤ→EvalTree
 | node : EvalTree→EvalTree→EvalTree
def EvalTree.points : EvalTree→List ℤ
 | .leaf e=>[e]
 | .node a b=>a.points++b.points
noncomputable def EvalTree.poly : EvalTree→Polynomial ℤ
 | .leaf e=>X-C e
 | .node a b=>a.poly*b.poly
theorem EvalTree.poly_monic (t:EvalTree):t.poly.Monic:=by
 induction t with
 | leaf e=>exact monic_X_sub_C e
 | node a b ha hb=>exact ha.mul hb
theorem EvalTree.poly_eval_zero (t:EvalTree)(e:ℤ)(h:e∈t.points):t.poly.eval e=0:=by
 induction t with
 | leaf v=>
   have he:e=v:=by simpa [EvalTree.points] using h
   subst e
   simp [EvalTree.poly]
 | node a b ha hb=>
   simp only [EvalTree.points,List.mem_append] at h
   rcases h with h|h
   · simp [EvalTree.poly,ha h]
   · simp [EvalTree.poly,hb h]
theorem eval_modByMonic_root (p q:Polynomial ℤ)(e:ℤ)(h:q.eval e=0):
 (p %ₘ q).eval e=p.eval e:=by
 have hh:=congrArg (Polynomial.eval e) (modByMonic_add_div p q)
 simpa [eval_add,eval_mul,h] using hh
noncomputable section
def EvalTree.run (p:Polynomial ℤ):EvalTree→List ℤ
 | .leaf e=>[p.eval e]
 | .node a b=>let r:=p %ₘ (a.poly*b.poly);a.run r++b.run r
theorem EvalTree.run_exact (p:Polynomial ℤ)(t:EvalTree):
 t.run p=t.points.map (Polynomial.eval · p):=by
 induction t generalizing p with
 | leaf e=>rfl
 | node a b ha hb=>
   simp only [EvalTree.run,EvalTree.points,List.map_append,ha,hb]
   congr 1
   · apply List.map_congr_left
     intro e he
     exact eval_modByMonic_root p (a.poly*b.poly) e (by simp [a.poly_eval_zero e he])
   · apply List.map_congr_left
     intro e he
     exact eval_modByMonic_root p (a.poly*b.poly) e (by simp [b.poly_eval_zero e he])
theorem selectorLine_run (v:Fin 364→ℤ)(p:LocalPI)(t:EvalTree):
 t.run (lineSubst v p)=t.points.map (fun e=>MvPolynomial.eval (D6AtlasNeutralActual.splice atlasBase v e) p):=by
 rw [EvalTree.run_exact]
 apply List.map_congr_left
 intro e _
 exact lineSubst_eval_poly v e p
theorem actualPaddedLine_run (zero:Bool)(v:Fin 364→ℤ)(p:LocalPI)(t:EvalTree):
 t.run (paddedLineSubst zero v p)=t.points.map (fun e=>MvPolynomial.eval
   (localRawRead (gamma364Raw zero (D6AtlasNeutralActual.splice atlasBase v e)) 0) p):=by
 rw [EvalTree.run_exact]
 apply List.map_congr_left
 intro e _
 exact DFunLike.congr_fun (paddedLineSubst_eval zero v e) p
#print axioms actualPaddedLine_run
#print axioms EvalTree.poly_monic
#print axioms EvalTree.poly_eval_zero
#print axioms eval_modByMonic_root
#print axioms EvalTree.run_exact
#print axioms selectorLine_run
end
end AtlasD6SourceMultiCRT



