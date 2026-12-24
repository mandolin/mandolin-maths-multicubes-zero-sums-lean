import D6SourceSevenSplitLocalPhysical
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R][IsDomain R][CharZero R]
theorem splitActualFaceD_formula (c V X Y B ell r:R):
 let d:=splitActualD4 c V
 let J:=splitJ0 d ell
 let G:=splitG0 c V X Y
 splitActualFaceD c V X Y B ell r=48*V*(c*V)^3*(G*r)^2*splitR0 d ell V B*J*ell:=by
 dsimp only
 exact splitRow_D c V _ _ _ _ ell r
theorem splitSourceScalar_nonzero (W:Fin 5→R)(lam c rho ell r:R)
 (hlam:lam≠0)(hc:c≠0)(hrho:rho≠0)(hell:ell≠0)(hr:r≠0)
 (hV:sourceV W rho≠0)(hG:splitG0 c (sourceV W rho) (sourceX W rho) (sourceY W rho)≠0)
 (hJ:splitJ0 (splitActualD4 c (sourceV W rho)) ell≠0)
 (hR:splitR0 (splitActualD4 c (sourceV W rho)) ell (sourceV W rho) (sourceB W rho)≠0):
 splitSourceScalar W lam c rho ell r≠0:=by
 unfold splitSourceScalar
 dsimp only
 unfold splitCoreB splitCoreM
 rw [splitActualFaceD_formula]
 simp [mul_ne_zero_iff,hlam,hc,hrho,hell,hr,hV,hG,hJ,hR]
theorem split1_sourceV_ne (a b rho:R)(hrho:rho≠0)(hs:a+b≠0):sourceV (split1W a b) rho≠0:=by
 have h:sourceV (split1W a b) rho= -(rho*(a+b)):=by simp [sourceV,split1W];ring
 rw [h,neg_ne_zero]
 exact mul_ne_zero hrho hs
theorem split1_sourceG_ne (a b rho:R)(hrho:rho≠0)(hs:a+b≠0)(hd:b-a≠0):
 splitG0 1 (sourceV (split1W a b) rho) (sourceX (split1W a b) rho) (sourceY (split1W a b) rho)≠0:=by
 have h:splitG0 1 (sourceV (split1W a b) rho) (sourceX (split1W a b) rho) (sourceY (split1W a b) rho)=128*(sourceV (split1W a b) rho)^2*rho*(b-a):=by
   simp [splitG0,sourceV,sourceX,sourceY,split1W]
   ring
 rw [h]
 exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (split1_sourceV_ne a b rho hrho hs))) hrho) hd
theorem split1_source_contact_nonzero (a b rho lam ell r:R)
 (hrho:rho≠0)(hlam:lam≠0)(hell:ell≠0)(hr:r≠0)(hs:a+b≠0)(hd:b-a≠0):
 lam*(splitSourceScalar (split1W a b) lam 1 rho ell r)^2*(a+b)≠0:=by
 have hv:=split1_sourceV_ne a b rho hrho hs
 have hg:=split1_sourceG_ne a b rho hrho hs hd
 have hD:splitActualD4 1 (sourceV (split1W a b) rho)=0:=by unfold splitActualD4;ring
 have hJ:splitJ0 (splitActualD4 1 (sourceV (split1W a b) rho)) ell≠0:=by rw [hD];norm_num [splitJ0]
 have hR:splitR0 (splitActualD4 1 (sourceV (split1W a b) rho)) ell (sourceV (split1W a b) rho) (sourceB (split1W a b) rho)≠0:=by
   rw [hD]
   unfold splitR0
   simp [mul_ne_zero_iff,hv]
 have hss:=splitSourceScalar_nonzero (split1W a b) lam 1 rho ell r hlam one_ne_zero hrho hell hr hv hg hJ hR
 exact mul_ne_zero (mul_ne_zero hlam (pow_ne_zero _ hss)) hs
#print axioms splitActualFaceD_formula
#print axioms splitSourceScalar_nonzero
#print axioms split1_source_contact_nonzero
end AtlasD6SevenActual
