import D5CayleyEval
import D5CayleyNorm
namespace D5CayleyActual
open Polynomial D5CayleyDegree D5NormCoeffExact D5CubicAdjActual D5CayleyNorm
variable {R:Type*}[CommRing R][Nontrivial R]

noncomputable def mkTri (d:R)(v:Tri R):AdjoinRoot (cubicP d):=AdjoinRoot.mk (cubicP d) (quad v.r v.a v.e)
theorem mk_add (d:R)(v w:Tri R):mkTri d (add v w)=mkTri d v+mkTri d w:=by
  unfold mkTri add quad
  simp only [map_add,map_mul,map_pow]
  ring
theorem mk_sub (d:R)(v w:Tri R):mkTri d (sub v w)=mkTri d v-mkTri d w:=by
  unfold mkTri sub quad
  simp only [_root_.map_sub,_root_.map_add,_root_.map_mul,map_pow]
  ring
theorem mk_scale (d k:R)(v:Tri R):mkTri d (scale k v)=AdjoinRoot.of (cubicP d) k*mkTri d v:=by
  unfold mkTri scale quad
  simp only [map_mul,map_add,map_pow,AdjoinRoot.mk_C]
  ring
theorem mk_mul (d:R)(v w:Tri R):mkTri d (mul d v w)=mkTri d v*mkTri d w:=(quad_mul _ _ _ _ _ _ _).symm
theorem mk_one (d:R):mkTri d (one:Tri R)=1:=by simp [mkTri,one,quad]
theorem mk_adj (d:R)(v:Tri R):mkTri d v*mkTri d (adj d v)=AdjoinRoot.of (cubicP d) (D5CayleyDegree.norm d v):=
  quad_adj _ _ _ _

/-- The actual unit bad certificate supplies one actual transformed
    pair in the original cubic quotient. Delta is a true scalar unit,
    and the exact original norm is unchanged. -/
theorem bad_unit_works (d A:R)(r s L:Tri R)(hbad:IsUnit (bad d A r s L)):
    ∃ r' s':Tri R,IsUnit (delta r' s') ∧
      (mkTri d r')^2+AdjoinRoot.of (cubicP d) A*(mkTri d s')^2=
      (mkTri d r)^2+AdjoinRoot.of (cubicP d) A*(mkTri d s)^2:=by
  let D:=Dpoly d A L
  let RR:=Rnum d A r s L
  let SS:=Snum d A r s L
  let nd:=D5CayleyDegree.norm d D
  let v:=mul d RR (adj d D)
  let w:=mul d SS (adj d D)
  change IsUnit (nd*delta v w) at hbad
  have hnd:IsUnit nd:=isUnit_of_mul_isUnit_left hbad
  have hdel:IsUnit (delta v w):=isUnit_of_mul_isUnit_right hbad
  let inv:=(hnd.unit⁻¹:Rˣ)
  let r':=scale (inv:R) v
  let s':=scale (inv:R) w
  have Hdel:delta r' s'=(inv:R)^2*delta v w:=by unfold r' s' delta scale;ring
  have HDlt:IsUnit (delta r' s'):=by rw [Hdel];exact ((Units.isUnit inv).pow 2).mul hdel
  have Hinv:(inv:R)*nd=1:=by
    calc
      _=(inv:R)*(hnd.unit:R):=congrArg (fun x:R=>(inv:R)*x) hnd.unit_spec.symm
      _=1:=Units.inv_mul _
  have HD:mkTri d D=1+AdjoinRoot.of (cubicP d) A*(mkTri d L)^2:=by
    unfold D Dpoly
    rw [mk_add,mk_one,mk_scale,mk_mul,pow_two]
  have HR:mkTri d RR=(1-AdjoinRoot.of (cubicP d) A*(mkTri d L)^2)*mkTri d r-
      2*AdjoinRoot.of (cubicP d) A*mkTri d L*mkTri d s:=by
    unfold RR Rnum
    rw [mk_sub,mk_mul,mk_sub,mk_one,mk_scale,mk_mul,mk_scale,mk_mul,_root_.map_mul,map_ofNat,pow_two]
    ring
  have HS:mkTri d SS=(1-AdjoinRoot.of (cubicP d) A*(mkTri d L)^2)*mkTri d s+
      2*mkTri d L*mkTri d r:=by
    unfold SS Snum
    rw [mk_add,mk_mul,mk_sub,mk_one,mk_scale,mk_mul,mk_scale,mk_mul,map_ofNat,pow_two]
    ring
  have HR':mkTri d D*mkTri d r'=mkTri d RR:=by
    unfold r' v
    rw [mk_scale,mk_mul]
    calc
      _=AdjoinRoot.of (cubicP d) (inv:R)*(mkTri d RR)*(mkTri d D*mkTri d (adj d D)):=by ring
      _=mkTri d RR:=by
        rw [mk_adj]
        have HI:AdjoinRoot.of (cubicP d) (inv:R)*AdjoinRoot.of (cubicP d) nd=1:=by rw [←map_mul,Hinv,map_one]
        calc
          _=mkTri d RR*(AdjoinRoot.of (cubicP d) (inv:R)*AdjoinRoot.of (cubicP d) nd):=by ring
          _=_:=by rw [HI,mul_one]
  have HS':mkTri d D*mkTri d s'=mkTri d SS:=by
    unfold s' w
    rw [mk_scale,mk_mul]
    calc
      _=AdjoinRoot.of (cubicP d) (inv:R)*(mkTri d SS)*(mkTri d D*mkTri d (adj d D)):=by ring
      _=mkTri d SS:=by
        rw [mk_adj]
        have HI:AdjoinRoot.of (cubicP d) (inv:R)*AdjoinRoot.of (cubicP d) nd=1:=by rw [←map_mul,Hinv,map_one]
        calc
          _=mkTri d SS*(AdjoinRoot.of (cubicP d) (inv:R)*AdjoinRoot.of (cubicP d) nd):=by ring
          _=_:=by rw [HI,mul_one]
  have Hu:IsUnit (mkTri d D):=quad_unit _ _ _ _ hnd
  refine ⟨r',s',HDlt,?_⟩
  apply (Hu.pow 2).mul_left_cancel
  calc
    _=(mkTri d D*mkTri d r')^2+AdjoinRoot.of (cubicP d) A*(mkTri d D*mkTri d s')^2:=by ring
    _=_:=by rw [HR',HS',HR,HS,HD,cayley_pair_identity]

#print axioms mk_add
#print axioms mk_sub
#print axioms mk_scale
#print axioms mk_mul
#print axioms mk_adj
#print axioms bad_unit_works
end D5CayleyActual
