import D5NormTowerMap
import D5LocalNormGroups
import Mathlib.GroupTheory.QuotientGroup.Defs
namespace D5ActualNormGroups
open QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5NormCoeffExact
open D5CubicNormMap D5NormTowerMap

variable {K:Type*}[Field K]
noncomputable def normGroup {R:Type*}[CommRing R](A:R):Subgroup Rˣ:=
  MonoidHom.range (Units.map (QuadraticAlgebra.norm : QuadraticAlgebra R (-A) 0→*R))

noncomputable def resU (d:K):Kˣ→*(B d)ˣ:=Units.map (AdjoinRoot.of (cubicP d)).toMonoidHom
noncomputable def normU (d:K):(B d)ˣ→*Kˣ:=Units.map (normMap d)

theorem res_norm (d A:K):
    normGroup A≤(normGroup (AdjoinRoot.of (cubicP d) A)).comap (resU d):=by
  intro u hu
  obtain ⟨v,hv⟩:=hu
  refine ⟨Units.map (scalar d A).toMonoidHom v,?_⟩
  apply Units.ext
  have H:=congrArg (fun z:Kˣ=>(z:K)) hv
  change QuadraticAlgebra.norm (scalar d A (v:Q A))=AdjoinRoot.of (cubicP d) (u:K)
  change QuadraticAlgebra.norm (v:Q A)=(u:K) at H
  rw [←H]
  simp only [QuadraticAlgebra.norm_def,scalar,MonoidHom.coe_mk,OneHom.coe_mk,RingHom.coe_mk,
    zero_mul,add_zero,neg_mul,sub_neg_eq_add,map_add,map_mul,map_neg,map_zero]

theorem norm_preserves (d A:K):
    normGroup (AdjoinRoot.of (cubicP d) A)≤(normGroup A).comap (normU d):=by
  intro u hu
  obtain ⟨v,hv⟩:=hu
  refine ⟨Units.map (sixNorm d A) v,?_⟩
  apply Units.ext
  have H:=congrArg (fun z:(B d)ˣ=>(z:B d)) hv
  change QuadraticAlgebra.norm (v:Six d A)=(u:B d) at H
  change QuadraticAlgebra.norm (sixNorm d A (v:Six d A))=normMap d (u:B d)
  rw [←H,actual_norm_tower]

theorem norm_res_cube (d:K)(u:Kˣ):normU d (resU d u)=u^3:=by
  apply Units.ext
  change normMap d (AdjoinRoot.of (cubicP d) (u:K))=(u:K)^3
  exact normMap_of d _

#print axioms res_norm
#print axioms norm_preserves
#print axioms norm_res_cube
end D5ActualNormGroups

