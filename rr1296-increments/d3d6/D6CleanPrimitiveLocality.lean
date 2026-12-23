import D6CleanSupportLocality
namespace AtlasD6PrimitiveLocality
open AtlasD6PortLocality D6FormalActualPorts D6Tag1ActualProjective
variable {I A:Type*}[Fintype I][DecidableEq I][CommRing A]
lemma unit_local {S:I→Prop}(j:I)(hj:S j):Local S (fun (_:I→A)=>unitPort (A:=A) j) := by
 refine ⟨?_,fun _ _ _=>rfl⟩
 intro d i hi
 have h:i≠j:=fun e=>hi (e ▸ hj)
 simp [unitPort,h]
lemma mon_local {S:I→Prop}{f:(I→A)→Port I A}(hf:Local S f)(a:A):
 Local S (fun d=>pConst (a*m d (f d).den)) := by
 refine ⟨fun _=>den_const _ _,?_⟩
 intro d e h
 dsimp only
 rw [hf.2 d e h]
 rw [m_agree h _ (hf.1 e)]
lemma inverse_local {S:I→Prop}(j:I)(hj:S j)(η ξ:A)(f:(I→A)→Port I A)(hf:Local S f):
 Local S (fun d=>(physInv d j (f d) η ξ).1) ∧ Local S (fun d=>(physInv d j (f d) η ξ).2) :=
 ⟨mul_local (unit_local j hj) (mon_local hf η),mul_local (unit_local j hj) (const_local _ (-ξ))⟩
lemma center_local {S:I→Prop}(j:I)(hj:S j)(q η ξ v:A)(f:(I→A)→Port I A)(hf:Local S f):
 Local S (fun d=>(physCenter d j (f d) q η ξ v).1) ∧ Local S (fun d=>(physCenter d j (f d) q η ξ v).2) :=
 ⟨mul_local (unit_local j hj) (add_local (mul_local (const_local _ η) hf) (const_local _ (q*v))),
 mul_local (unit_local j hj) (add_local (const_local _ v) (neg_local (mul_local (const_local _ ξ) hf)))⟩
#print axioms inverse_local
#print axioms center_local
end AtlasD6PrimitiveLocality