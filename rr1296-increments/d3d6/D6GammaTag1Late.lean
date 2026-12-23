import D6GammaLinkFinal
import D6CleanTag1IntegerAllInputs
namespace AtlasD6GammaTag1Late
open AtlasD6GammaLinkFinal AtlasD6GammaRawFirst AtlasD6ActualIntegerAllInputs AtlasD6ActualFinalPoly AtlasD6FinalNormalMap AtlasD6PortMap AtlasD6ActualIntOutput
noncomputable section
def outZ (v:Fin 364→ℤ):ℤ×ℤ×ℤ×ℤ×ℤ:=
 let o:=outQ v
 (o.1.num,o.2.1.num,o.2.2.1.num,o.2.2.2.1.num,o.2.2.2.2.num)
def late19 (o:ℤ×ℤ×ℤ×ℤ×ℤ)(p:Fin 19→ℤ):Fin 5→ℤ:=
 actualFinal o.2.2.1 o.2.1 o.2.2.2.1 1 o.1 o.2.2.2.2 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) (p 10) (p 11) 1 (fun i=>p ⟨i.val+12,by omega⟩)
theorem tag1_late_all (v:Fin 364→ℤ)(p:Fin 19→ℤ):
 sumCube (late19 (outZ v) p)=0:=by
 obtain ⟨o,ho,hr⟩:=tag1_actual_integer_complete v
 have he:outZ v=o:=by
  unfold outZ
  rw [←ho]
  simp [tupleMap,castQ]
 rw [he]
 unfold late19
 apply gamma_link_int
 simpa [one_mul,mul_comm o.1 o.2.2.2.2] using hr
def actual383 (r:Fin 383→ℤ):Fin 5→ℤ:=late19 (outZ (fun i=>r ⟨i.val,by omega⟩)) (fun i=>r ⟨i.val+364,by omega⟩)
theorem tag1_actual383_all (r:Fin 383→ℤ):sumCube (actual383 r)=0:=tag1_late_all _ _
#print axioms tag1_actual383_all
end
end AtlasD6GammaTag1Late