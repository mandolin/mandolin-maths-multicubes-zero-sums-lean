import D6SourceCoefficientSremActualMemoBank
set_option linter.all false
namespace D6RationalStartupAST
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Spectrum AtlasD6ActualSpectrumPair AtlasCofSpectral D6ActualJbase
variable {R:Type*}[CommRing R]
structure FourProducts (R:Type*) where
 all:R
 except:Fin 4→R
def fourProducts (a:Fin 4→R):FourProducts R:=
 let p01:=a 0*a 1
 let p23:=a 2*a 3
 ⟨p01*p23,![a 1*p23,a 0*p23,a 3*p01,a 2*p01]⟩
theorem fourProducts_all (a:Fin 4→R):(fourProducts a).all=∏ t:Fin 4,a t:=by
 simp [fourProducts,Fin.prod_univ_succ]
 ring
theorem fourProducts_replace (a:Fin 4→R)(j:Fin 4)(b:R):
 (fourProducts a).except j*b=∏ t:Fin 4,if t=j then b else a t:=by
 fin_cases j <;> simp [fourProducts,Fin.prod_univ_succ] <;> ring
def allMomentProd (mom:Fin 4→Nat→R)(i:Nat):R:=
 (fourProducts (fun j=>mom j i)).all
def shiftMomentProd (mom:Fin 4→Nat→R)(j:Fin 4)(s i:Nat):R:=
 (fourProducts (fun t=>mom t i)).except j * mom j (i+s)
theorem allMomentProd_eq (mom:Fin 4→Nat→R)(j:Fin 4)(i:Nat):
 allMomentProd mom i=∏ t:Fin 4,mom t (i+shAt j 0 t):=by
 unfold allMomentProd
 rw [fourProducts_all]
 apply Finset.prod_congr rfl
 intro t _
 simp [shAt]
theorem shiftMomentProd_eq (mom:Fin 4→Nat→R)(j:Fin 4)(s i:Nat):
 shiftMomentProd mom j s i=∏ t:Fin 4,mom t (i+shAt j s t):=by
 unfold shiftMomentProd
 rw [fourProducts_replace]
 apply Finset.prod_congr rfl
 intro t _
 by_cases h:t=j
 · subst t;simp [shAt]
 · simp [shAt,h]
#print axioms fourProducts_replace
#print axioms shiftMomentProd_eq
end D6RationalStartupAST


