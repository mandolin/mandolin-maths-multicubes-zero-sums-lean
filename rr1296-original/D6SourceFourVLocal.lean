import D6CleanFourZLocality
import D6SourceTapeLocal
set_option linter.all false
namespace AtlasD6SourceCell
open AtlasD6PortLocality AtlasD6PrimitiveLocality AtlasD6FourDLocality AtlasD6FourZLocality AtlasD6SupportLocality D6FormalActualPorts D6Tag1ActualProjective D6Tag1ActualUpperPorts D6PhysicalMovingInputs D6ActualMovingRest D6ActualMovingTwo D6PhysicalActualELiteral D6LiteralTapes D6Tag1PhysicalOrchestration
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
lemma pErr_local {S:Fin 364→Prop}{x w q:(Fin 364→A)→PT}(hx:Local S x)(hw:Local S w)(hq:Local S q):Local S (fun d=>pErr d (x d) (w d) (q d)):=by
 unfold pErr
 exact add_local (add_local (mul_local (mul_local (const_local S 3) (pow_local hx 2)) hw) (mul_local (mul_local (mul_local (const_local S 3) hq) hx) (pow_local hw 2))) (mul_local (pow_local hq 2) (pow_local hw 3))
lemma simple_local {S:Fin 364→Prop}(a:PT)(ha:DenSupport S a):Local S (fun _=>a):=⟨fun _=>ha,fun _ _ _=>rfl⟩
lemma projInv_both_local (raw:Fin 364→A)(j:Fin 4)(Z:PT)(hZ:DenSupport Early Z):
 Local Early (fun d=>(projInv d raw j Z).1) ∧ Local Early (fun d=>(projInv d raw j Z).2):=by
 have h:Early (iRead j):=by change 143+6*j.val<207;have:=j.isLt;omega
 exact inverse_local _ h _ _ _ (mul_local (const_local Early (band j:A)) (simple_local Z hZ))
lemma projectXY_both_local (raw:Fin 364→A)(q:A)(j:Fin 4)(Z T:PT)(hZ:DenSupport Early Z)(hT:DenSupport Early T)(isy:Bool):
 Local Early (fun d=>(projectXY d raw q j Z T isy).1) ∧ Local Early (fun d=>(projectXY d raw q j Z T isy).2):=by
 have h:Early (cRead j):=by change 145+6*j.val<207;have:=j.isLt;omega
 exact center_local _ h _ _ _ _ _ (mul_local (projInv_both_local raw j Z hZ).1 (simple_local T hT))
theorem projectiveE_local (raw:Fin 364→A)(q:A)(j:Fin 4)(X Y Z E:PT)(hx:DenSupport Early X)(hy:DenSupport Early Y)(hz:DenSupport Early Z)(he:DenSupport Early E):
 Local Early (fun d=>(projective d raw q j X Y Z E).2.2):=by
 obtain ⟨ha,hb⟩:=projInv_both_local raw j Z hz
 have hZ:=mul_local (const_local Early (band j:A)) (simple_local Z hz)
 obtain ⟨hX,hXe⟩:=projectXY_both_local raw q j Z X hz hx false
 obtain ⟨hY,hYe⟩:=projectXY_both_local raw q j Z Y hz hy true
 have hX0:=mul_local ha (simple_local X hx)
 have hY0:=mul_local ha (simple_local Y hy)
 have hq:=const_local Early q
 have h0:=mul_local (mul_local (const_local Early (band j:A)) (pow_local ha 3)) (simple_local E he)
 have h1:=mul_local (const_local Early (band j:A)) (pErr_local hX0 hXe hq)
 have h2:=mul_local (const_local Early (phase j:A)) (pErr_local (mul_local ha hZ) (neg_local hb) hq)
 have h3:=add_local (mul_local hYe (add_local hY0 hY)) (neg_local (mul_local hb (pow_local hY0 2)))
 exact add_local (add_local (add_local h0 h1) h2) (neg_local h3)
#print axioms projectiveE_local
end AtlasD6SourceCell