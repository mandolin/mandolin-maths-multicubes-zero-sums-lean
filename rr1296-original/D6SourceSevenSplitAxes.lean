import D6SourceSevenSecContact
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
theorem sec_axis_02 (W:Fin 5→R):
 sec ![1,0,-1,0,0] W=fun j=>(W 0+W 2)*(![W 2,W 1,W 0,W 3,W 4]:Fin 5→R) j:=by
 funext j
 fin_cases j <;> simp [sec,secR,secQ,Fin.sum_univ_succ] <;> ring
theorem sec_axis_01 (W:Fin 5→R):
 sec ![1,-1,0,0,0] W=fun j=>(W 0+W 1)*(![W 1,W 0,W 2,W 3,W 4]:Fin 5→R) j:=by
 funext j
 fin_cases j <;> simp [sec,secR,secQ,Fin.sum_univ_succ] <;> ring
theorem sec_scale_right (A W:Fin 5→R)(s:R):
 sec A (fun j=>s*W j)=fun j=>s^2*sec A W j:=by
 funext j
 unfold sec secR secQ
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 ring
theorem split_slot1_axis (a b s:R):
 sec ![1,0,-1,0,0] (fun j=>s*(![b,-a,a,-b,0]:Fin 5→R) j)=
 fun j=>s^2*(a+b)*(![a,-a,b,-b,0]:Fin 5→R) j:=by
 rw [sec_scale_right,sec_axis_02]
 funext j
 fin_cases j <;> simp <;> ring
theorem split_slot0_axis (A:Fin 5→R)(s:R):
 sec ![1,-1,0,0,0] (sec ![1,0,-1,0,0] (fun j=>s*(![A 2,A 0,A 1,A 3,A 4]:Fin 5→R) j))=
 fun j=>s^4*(A 2+A 1)^2*(A 1+A 0)*A j:=by
 rw [sec_scale_right,sec_axis_02]
 funext j
 fin_cases j <;> simp [sec,secR,secQ,Fin.sum_univ_succ] <;> ring
#print axioms split_slot1_axis
#print axioms split_slot0_axis
end AtlasD6SevenActual

