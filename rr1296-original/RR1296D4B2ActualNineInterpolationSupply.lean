import RR1296D4B2ActualGeometryAffineTargets
import Mathlib.LinearAlgebra.Lagrange
namespace RR1296D4B2ActualNineInterpolationSupply
open Polynomial
noncomputable def nineD {K:Type*}[Field K](x:Fin 9→K):K[X]:=Lagrange.nodal Finset.univ x
noncomputable def nineZ {K:Type*}[Field K](x z:Fin 9→K):K[X]:=Lagrange.interpolate Finset.univ x z
lemma actual_nine_interpolation {K:Type*}[Field K](x z:Fin 9→K)(hx:Function.Injective x):
 (nineD x).Monic ∧ (nineD x).natDegree=9 ∧
 (nineZ x z).degree<(nineD x).degree ∧ (nineZ x z).natDegree<9 ∧
 (∀i,(nineD x).eval (x i)=0) ∧ (∀i,(nineZ x z).eval (x i)=z i):=by
 have hm:(nineD x).Monic:=Lagrange.nodal_monic
 have hn:(nineD x).natDegree=9:=by unfold nineD;rw [Lagrange.natDegree_nodal];simp
 have Hdeg:(nineD x).degree=9:=by rw [degree_eq_natDegree hm.ne_zero,hn];rfl
 have hZ:(nineZ x z).degree<(9:WithBot ℕ):=by
  unfold nineZ
  have H:=Lagrange.degree_interpolate_lt (s:=Finset.univ) z hx.injOn
  simpa using H
 refine ⟨hm,hn,by rw [Hdeg];exact hZ,?_,?_,?_⟩
 · by_cases H:nineZ x z=0
   · rw [H,natDegree_zero];decide
   · rw [degree_eq_natDegree H] at hZ;exact_mod_cast hZ
 · intro i;exact Lagrange.eval_nodal_at_node (Finset.mem_univ i)
 · intro i;exact Lagrange.eval_interpolate_at_node z hx.injOn (Finset.mem_univ i)
#print axioms actual_nine_interpolation
end RR1296D4B2ActualNineInterpolationSupply
