import D6SourceSupportRoots
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6PrimitiveLocality AtlasD6FourDLocality AtlasD6InitialHLocality AtlasD6ActualLowerSession AtlasD6ActualStartupValues AtlasD6StartupErrorPorts D6FormalActualPorts D6PhysicalH0Exact D6Tag1ActualUpperPorts
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
lemma fixedLead_local (raw:Fin 364→A)(q b:A):
 Local Early (fun d=>(fixedLead137 d raw q b).1) ∧ Local Early (fun d=>(fixedLead137 d raw q b).2):=
 inverse_local 137 (by change 137<207;decide) (raw 137) (raw 138) (fun _=>pConst b) (const_local Early b)
lemma i_local (raw:Fin 364→A)(q b bI:A):Local Early (fun d=>actual_i_from_lower d raw q b bI):=
 (center_local 139 (by change 139<207;decide) q (raw 139) (raw 140) (raw 142)
 (fun d=>pMul (fixedLead137 d raw q b).1 (pConst bI))
 (mul_local (fixedLead_local raw q b).1 (const_local Early bI))).1
lemma euPort_local (raw:Fin 364→A)(q b bU eU:A):Local Early (fun d=>euPort d raw q b bU eU):=by
 let a:=fun d=>(fixedLead137 d raw q b).1
 let t:=fun d=>(fixedLead137 d raw q b).2
 let U:=fun d=>pMul (a d) (pConst bU)
 let du:=fun d=>(physCenter d 139 (U d) q (raw 139) (raw 140) (raw 141)).2
 let qt:=fun d=>pMul (pConst q) (t d)
 let qdu:=fun d=>pMul (pConst q) (du d)
 have ha:Local Early a:=(fixedLead_local raw q b).1
 have ht:Local Early t:=(fixedLead_local raw q b).2
 have hU:Local Early U:=mul_local ha (const_local Early bU)
 have hdu:Local Early du:=(center_local 139 (by change 139<207;decide) q (raw 139) (raw 140) (raw 141) U hU).2
 have hqt:Local Early qt:=mul_local (const_local Early q) ht
 have hqdu:Local Early qdu:=mul_local (const_local Early q) hdu
 exact add_local (add_local (mul_local (pow_local ha 3) (const_local Early eU))
   (mul_local (mul_local (const_local Early 2) ht) (add_local (const_local Early 3) (mul_local hqt (add_local (const_local Early 3) hqt)))))
   (mul_local hdu (add_local (mul_local (const_local Early 3) (pow_local hU 2)) (mul_local hqdu (add_local (mul_local (const_local Early 3) hU) hqdu))))
lemma eiPort_local (raw:Fin 364→A)(q b bI eI:A):Local Early (fun d=>eiPort d raw q b bI eI):=by
 let a:=fun d=>(fixedLead137 d raw q b).1
 let t:=fun d=>(fixedLead137 d raw q b).2
 let U:=fun d=>pMul (a d) (pConst bI)
 let du:=fun d=>(physCenter d 139 (U d) q (raw 139) (raw 140) (raw 142)).2
 let qt:=fun d=>pMul (pConst q) (t d)
 let qdu:=fun d=>pMul (pConst q) (du d)
 have ha:Local Early a:=(fixedLead_local raw q b).1
 have ht:Local Early t:=(fixedLead_local raw q b).2
 have hU:Local Early U:=mul_local ha (const_local Early bI)
 have hdu:Local Early du:=(center_local 139 (by change 139<207;decide) q (raw 139) (raw 140) (raw 142) U hU).2
 have hqt:Local Early qt:=mul_local (const_local Early q) ht
 have hqdu:Local Early qdu:=mul_local (const_local Early q) hdu
 exact add_local (add_local (mul_local (pow_local ha 2) (const_local Early eI))
   (neg_local (mul_local ht (add_local (const_local Early 2) hqt))))
   (mul_local hdu (add_local (mul_local (const_local Early 2) hU) hqdu))
theorem sourceH0v_local (v:Fin 364→ℤ)(k:Fin 7):Local Early (fun d=>sourceH0v v d k):=by
 unfold sourceH0v
 exact sourceStartupH_local (port_to_localCell (u_local _ _ _ _)) (port_to_localCell (i_local _ _ _ _))
   (localCell_plain Early _) (port_to_localCell (euPort_local _ _ _ _ _)) (port_to_localCell (eiPort_local _ _ _ _ _)) k
theorem sourceAllSupport_roots_actual (base:Fin 364→ℚ)(v:Fin 364→ℤ)(j:Fin 4):
 AtlasD6ActualStartupSession.dbank (sourceBaseAllSupport base v) v (supportRead j)=rawQ v (supportRead j)*(sourceSupport v j (AtlasD6ActualStartupSession.dbank (sourceBaseAllSupport base v) v)).num+rawQ v (supportReadNext j)*q v:=
 sourceAllSupport_roots base v (sourceH0v_local v) j
#print axioms sourceAllSupport_roots_actual
end AtlasD6SourceCell
