import D6SourceSevenUnit3GenericCoeff
import D6SourceSevenUnit2Stability
set_option linter.all false
namespace AtlasD6SevenActual
variable {R T:Type*}[CommRing R][CommRing T][IsDomain T][CharP T 3]
theorem unit3Row_weighted (lam S V z r u D:R):
 u2Weighted lam (unit3row S V z r u D)=unit3row S V z r (lam*u) (lam*D):=by
 funext j
 fin_cases j <;> simp [u2Weighted,unit2Weights,unit3row] <;> ring
theorem unit3Actual_weighted_seed_dvd5 (f:R→+*T)(ker:∀x,f x=0↔(3:R)∣x)
 (lam S V z r u D:R)(sh:Fin 8→R)(hv:f (V*(lam*D))≠0)(k:Fin 5):
 (3:R)^5∣faceSeedRow (fun j=>u2Weighted lam (unit3row S V z r u D) j+9*sh j) k:=by
 rw [unit3Row_weighted]
 let row:=unit3row S V z r (lam*u) (lam*D)
 let m3:=m3Perturb (row 0) (row 1) (row 6) (row 7) (unit3M3 S V r (lam*u) (lam*D)) (sh 0) (sh 1) (sh 6) (sh 7)
 exact unit3_gate_generic_coeff f ker S V z r (lam*u) (lam*D) row (fun j=>row j+9*sh j) m3 rfl sh (fun _=>rfl) rfl hv k
def unit3ActualD (S V r:R):R:=2*unit3A S V*unit3W V r*V*(S*V)
theorem unit3Actual_weighted_dvd5_source (f:R→+*T)(ker:∀x,f x=0↔(3:R)∣x)
 (lam S V z r u:R)(sh:Fin 8→R)(hv:f (V*(lam*unit3ActualD S V r))≠0)(k:Fin 5):
 (3:R)^5∣faceSeedRow (fun j=>u2Weighted lam (unit3row S V z r u (unit3ActualD S V r)) j+9*sh j) k:=
 unit3Actual_weighted_seed_dvd5 f ker lam S V z r u _ sh hv k
#print axioms unit3Row_weighted
#print axioms unit3Actual_weighted_dvd5_source
end AtlasD6SevenActual
