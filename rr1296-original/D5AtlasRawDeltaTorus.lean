import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
namespace D5AtlasRawDeltaTorus
variable {K:Type*}[Field K]
def M (x y:Fin 3→K):K:=x 0*x 1*x 2*y 0*y 1*y 2
def Wp (x y:Fin 3→K):Fin 3→K:=![x 0*y 1*y 2,x 1*y 0*y 2,x 2*y 0*y 1]
def Wm (x y:Fin 3→K):Fin 3→K:=![y 0*x 1*x 2,y 1*x 0*x 2,y 2*x 0*x 1]
/-- Stronger than exponent-rank dominance: every nonzero target
    tuple (m,w1+,w2+,w3+) over ANY field has exact explicit torus
    preimage, no algebraic closure/root extraction needed. Constants
    of original delta expression may be absorbed in nonzero targets. -/
theorem torus_cover (m a b c:K)(hm:m≠0)(ha:a≠0)(hb:b≠0)(hc:c≠0):
    ∃ x y:Fin 3→K,(∀ i,x i≠0∧y i≠0)∧M x y=m∧Wp x y=![a,b,c]:=by
  let t:=a*b*c/m
  have ht:t≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hm
  refine ⟨![a,b/t,c/t],![t,1,1],?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [ha,hb,hc,ht,div_ne_zero]
  · simp [M,t]
    field_simp
  · funext i
    fin_cases i <;> simp [Wp,t,ht] <;> field_simp
theorem paired_product (x y:Fin 3→K)(i:Fin 3):Wp x y i*Wm x y i=M x y:=by
  fin_cases i <;> simp [Wp,Wm,M] <;> ring
/-- Exact one-zero boundary supports: when x1=0 only w1− survives
    on the minus branch; on plus branch other two values free. -/
theorem boundary (x1 x2 y0 y1 y2:K):
    let x:Fin 3→K:=![0,x1,x2]
    let y:Fin 3→K:=![y0,y1,y2]
    M x y=0∧Wp x y=![0,x1*y0*y2,x2*y0*y1]∧Wm x y=![y0*x1*x2,0,0]:=by
  simp [M,Wp,Wm]
/-- Nonconstant plus values give nonzero determinant with the
    surviving minus value and the constant interpolation row. -/
theorem boundary_det (a b c:K)(ha:a≠0)(hbc:b≠c):
    (a*(b-c))≠0:=mul_ne_zero ha (sub_ne_zero.mpr hbc)
/-- Each fibre is a two-dimensional torus: fixed y1,y2 freely
    determine y0 and all x values. -/
theorem fibre_inverse (x y:Fin 3→K)(h:∀ i,x i≠0∧y i≠0):
    y 0=(Wp x y 0*Wp x y 1*Wp x y 2)/(M x y*y 1*y 2) ∧
    x 0=Wp x y 0/(y 1*y 2) ∧ x 1=Wp x y 1/(y 0*y 2) ∧ x 2=Wp x y 2/(y 0*y 1):=by
  have hx0: x 0≠0:=(h 0).1
  have hx1: x 1≠0:=(h 1).1
  have hx2: x 2≠0:=(h 2).1
  have hy0: y 0≠0:=(h 0).2
  have hy1: y 1≠0:=(h 1).2
  have hy2: y 2≠0:=(h 2).2
  simp [Wp,M]
  refine ⟨?_,?_,?_,?_⟩ <;> (field_simp <;> ring)
#print axioms fibre_inverse
#print axioms torus_cover
#print axioms paired_product
#print axioms boundary
#print axioms boundary_det
end D5AtlasRawDeltaTorus

