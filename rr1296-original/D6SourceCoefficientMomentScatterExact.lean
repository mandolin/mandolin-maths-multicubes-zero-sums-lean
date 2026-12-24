import D6SourceCoefficientMomentSharedTaps
import D6SourceCoefficientSremScatterConvolution
set_option linter.all false
namespace D6RationalStartupAST
open Polynomial
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B][DecidableEq B]
theorem sparseConv81_scatter_eq (e:Vector (B×B) 82)(m:Fin 81→B)(n:Fin 81):
 sparseConv81 e m n=D6SharedReciprocal.scatterCoeff m (bankE e) n.val:=by
 rw [sparseConv81_eq,D6SharedReciprocal.scatterCoeff_poly,D6SharedReciprocal.coeff_mul_fin]
 unfold denseConv81
 apply Finset.sum_congr rfl
 intro i _
 rw [ofFn_coeff_eq_val_of_lt _ (by omega),ofFn_coeff_eq_val_of_lt _ (by omega)]
 rfl
#print axioms sparseConv81_scatter_eq
end
end D6RationalStartupAST
