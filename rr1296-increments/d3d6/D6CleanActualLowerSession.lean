import D6CleanActualLowerBank
namespace AtlasD6ActualLowerSession
open AtlasD6ActualLowerBank AtlasD6ActualCofWitness AtlasD6ActualPointNorm D6Tag1ActualUpperPorts D6FormalActualPorts
noncomputable def v137 (v:Fin 364→ℤ):Fin 137→ℤ:=fun i=>v ⟨i.val,by omega⟩
noncomputable def rawQ (v:Fin 364→ℤ):Fin 364→ℚ:=fun i=>(v i:ℚ)
noncomputable def P (v:Fin 364→ℤ):FourLowerPorts ℚ:=raw364CofactorPoints (rawQ v) (cofs (v137 v))
noncomputable def q (v:Fin 364→ℤ):ℚ:=(cofs (v137 v)).q
lemma px (v:Fin 364→ℤ)(j:Fin 4):(P v).x j=pConst ((P v).x j).num:=by rfl
lemma py (v:Fin 364→ℤ)(j:Fin 4):(P v).y j=pConst ((P v).y j).num:=by rfl
lemma pz (v:Fin 364→ℤ)(j:Fin 4):(P v).z j=pConst ((P v).z j).num:=by rfl
lemma pe (v:Fin 364→ℤ)(j:Fin 4):(P v).E j=pConst ((P v).E j).num:=by rfl
noncomputable def bank (base:Fin 364→ℚ)(v:Fin 364→ℤ):Fin 364→ℚ :=
 lower base (rawQ v) (q v) (fun j=>((P v).x j).num) (fun j=>((P v).y j).num) (fun j=>((P v).z j).num)
theorem actual_session (base:Fin 364→ℚ)(v:Fin 364→ℤ):FourLowerSession (RingHom.id ℚ) (bank base v) (rawQ v) (q v) (P v) := by
 have hi:=lower_i base (rawQ v) (q v) (fun j=>((P v).x j).num) (fun j=>((P v).y j).num) (fun j=>((P v).z j).num)
 have hc:=lower_c base (rawQ v) (q v) (fun j=>((P v).x j).num) (fun j=>((P v).y j).num) (fun j=>((P v).z j).num)
 have hl:=lower_late base (rawQ v) (q v) (fun j=>((P v).x j).num) (fun j=>((P v).y j).num) (fun j=>((P v).z j).num) (fun j=>((P v).E j).num)
 refine ⟨?_,hc,?_,?_,?_,?_,?_⟩
 · intro j
   exact (hi j).trans (congrArg (fun z=>rawQ v (D6Tag1ActualProjective.iRead j)*(D6Tag1ActualProjective.zInput j z).num+rawQ v (D6Tag1ActualProjective.iNext j)*q v) (pz v j).symm)
 · intro j; exact actual_raw364_point_norm v (RingHom.id ℚ) (bank base v) j
 · exact hl.1
 · exact hl.2.1
 · exact hl.2.2.1
 · exact hl.2.2.2
#print axioms actual_session
end AtlasD6ActualLowerSession