import D5GenericLeftInverseCore
import D5GenericSourceCore
namespace D5GenericSourceLeftCore
open D5GenericFixedCore D5GenericSourceCore D5GenericLeftInverseCore
def leftSource (T:Table)(H:Checked T)(F:Fin T.M→Fin T.N→Fin 6→Rat)(r c:Fin T.M)(h:Fin 6):Rat :=
 (List.finRange T.M).foldl (fun a j=>a+(List.finRange 6).foldl
   (fun b i=>b+(List.finRange 6).foldl (fun z v=>
    z+(if lane i.val v.val=h.val then sourceInv T r.val j.val i.val*F j (pivFin T H c) v*(fac i.val v.val:Rat) else 0)) 0) 0) 0
theorem left_of_binding (T:Table)(H:Checked T)(J:∀r<T.M,checkLeftRow T r=true)
 (F:Fin T.M→Fin T.N→Fin 6→Rat)(hF:∀r j i,F r j i=rawFin T r j i)
 (r c:Fin T.M)(h:Fin 6):leftSource T H F r c h=(if r=c ∧ h.val=0 then 1 else 0) := by
 rw [source_eq T F hF]
 exact left_fin T H J r c h
#print axioms left_of_binding
end D5GenericSourceLeftCore
