import D6ActualJbaseTower
set_option linter.all false
namespace D6ActualJbase
variable {K : Type*} [CommRing K]
def sources {δ : K} (u w v v2 v3 e1 e2 : Quad K δ) : Fin 6 → JState (Quad K δ)
  | ⟨0,_⟩ => ⟨u,⟨0,1⟩*v,⟨0,1⟩*v,v,QuadraticAlgebra.C δ*v,0⟩
  | ⟨1,_⟩ => ⟨u,⟨0,1⟩*v,⟨0,1⟩*w,v,QuadraticAlgebra.C δ*w,0⟩
  | ⟨2,_⟩ => ⟨u,⟨0,1⟩*w,⟨0,1⟩*w,w,QuadraticAlgebra.C δ*w,0⟩
  | ⟨3,_⟩ => ⟨u,v,⟨0,1⟩*v,w,⟨0,1⟩*v2,⟨0,1⟩*e1⟩
  | ⟨4,_⟩ => ⟨u,v,⟨0,1⟩*v2,w,⟨0,1⟩*v3,⟨0,1⟩*e2⟩
  | _ => ⟨u,v,⟨0,1⟩*w,w,⟨0,1⟩*v,0⟩
theorem actual_extra_q_relations {δ : K} (u w v v2 v3 e1 e2 : Quad K δ)
    (h1 : v*v-w*v2=u*e1) (h2 : v*v2-w*v3=u*e2) :
    ∀ i, relation (sources u w v v2 v3 e1 e2 i) := by
  intro i
  let T : Quad K δ := ⟨0,1⟩
  have hT : T*T=QuadraticAlgebra.C δ := by ext <;> simp [T]
  have h00 (a b : Quad K δ) : (T*a)*(T*b)=a*(QuadraticAlgebra.C δ*b) := by
    calc
      _ = T*T*a*b := by ring
      _ = _ := by rw [hT]; ring
  have hp (a b c d e : Quad K δ) (h : a*b-c*d=u*e) :
    a*(T*b)-c*(T*d)=u*(T*e) := by
    calc
      _ = T*(a*b-c*d) := by ring
      _ = _ := by rw [h]; ring
  fin_cases i
  · change T*v*(T*v)-v*(QuadraticAlgebra.C δ*v)=u*0
    rw [h00,sub_self,mul_zero]
  · change T*v*(T*w)-v*(QuadraticAlgebra.C δ*w)=u*0
    rw [h00,sub_self,mul_zero]
  · change T*w*(T*w)-w*(QuadraticAlgebra.C δ*w)=u*0
    rw [h00,sub_self,mul_zero]
  · exact hp _ _ _ _ _ h1
  · exact hp _ _ _ _ _ h2
  · change v*(T*w)-w*(T*v)=u*0
    ring
theorem actual_extra_shift {δ : K} (r c B A : K) (w v v2 : Quad K δ) :
    (⟨0,1⟩ : Quad K δ)*(QuadraticAlgebra.C c*v2-QuadraticAlgebra.C (r*B)*v+QuadraticAlgebra.C (r*A)*w)
    = QuadraticAlgebra.C c*(⟨0,1⟩*v2)-QuadraticAlgebra.C (r*B)*(⟨0,1⟩*v)+QuadraticAlgebra.C (r*A)*(⟨0,1⟩*w) := by
  ring
#print axioms actual_extra_q_relations
#print axioms actual_extra_shift
end D6ActualJbase

