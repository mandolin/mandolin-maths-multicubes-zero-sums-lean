import D5Hilbert90Cubic
namespace D5CubicNormMap
open D5NormCoeffExact D5NormDivisibility D5CubicAdjActual D5QuadraticCubicNorm D5GeneralCubicRepr
open Polynomial
variable {R:Type*}[CommRing R][Nontrivial R]

/-- Canonical cubic representative, unique in the original quotient. -/
noncomputable def read (d:R)(x:AdjoinRoot (cubicP d)):Fin 3→R:=
  let ex:=cubic_repr d x
  let a:=Classical.choose ex
  let exb:=Classical.choose_spec ex
  let b:=Classical.choose exb
  let exc:=Classical.choose_spec exb
  let c:=Classical.choose exc
  ![a,b,c]

theorem read_spec (d:R)(x:AdjoinRoot (cubicP d)):
    x=AdjoinRoot.mk (cubicP d) (quad (read d x 0) (read d x 1) (read d x 2)):=by
  unfold read
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (cubic_repr d x)))

theorem read_mk (d r a e:R):
    read d (AdjoinRoot.mk (cubicP d) (quad r a e))= ![r,a,e]:=by
  let x:=AdjoinRoot.mk (cubicP d) (quad r a e)
  have H:=read_spec d x
  obtain ⟨h0,h1,h2⟩:=mk_quad_inj d r a e _ _ _ H
  ext j
  fin_cases j
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm

/-- Actual multiplicative regular cubic norm on the quotient itself,
    not merely on formal coefficient triples. -/
noncomputable def normMap (d:R):AdjoinRoot (cubicP d)→*R where
  toFun x:=N d (read d x 0) (read d x 1) (read d x 2)
  map_one':=by
    have H:AdjoinRoot.mk (cubicP d) (quad 1 0 0)=1:=by simp [quad]
    rw [←H,read_mk]
    simp [N]
  map_mul' x y:=by
    obtain ⟨r,a,e,hr⟩:=cubic_repr d x
    obtain ⟨s,b,t,hs⟩:=cubic_repr d y
    change x=AdjoinRoot.mk (cubicP d) (quad r a e) at hr
    change y=AdjoinRoot.mk (cubicP d) (quad s b t) at hs
    rw [hr,hs,quad_mul,read_mk,read_mk,read_mk]
    exact (N_mul d r a e s b t).symm

theorem normMap_quad (d r a e:R):
    normMap d (AdjoinRoot.mk (cubicP d) (quad r a e))=N d r a e:=by
  change N d (read d _ 0) (read d _ 1) (read d _ 2)=_
  rw [read_mk]
  rfl

theorem normMap_of (d x:R):
    normMap d (AdjoinRoot.of (cubicP d) x)=x^3:=by
  have H:AdjoinRoot.of (cubicP d) x=AdjoinRoot.mk (cubicP d) (quad x 0 0):=by simp [quad]
  rw [H,normMap_quad]
  simp [N]

#print axioms read_spec
#print axioms read_mk
#print axioms normMap_quad
#print axioms normMap_of
end D5CubicNormMap
