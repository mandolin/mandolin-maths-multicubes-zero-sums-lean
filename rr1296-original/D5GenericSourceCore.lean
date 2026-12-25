import D5GenericFixedCore
namespace D5GenericSourceCore
open D5GenericFixedCore
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
-- Source functions have their natural original-index Fin domains.
def rawFin (T:Table)(r:Fin T.M)(j:Fin T.N)(i:Fin 6):Rat := raw T r.val j.val i.val
theorem source_eq (T:Table)(F:Fin T.M→Fin T.N→Fin 6→Rat)
 (hF:∀r j i,F r j i=rawFin T r j i):F=rawFin T := by
 funext r j i
 exact hF r j i
def kernelSource (T:Table)(F:Fin T.M→Fin T.N→Fin 6→Rat)
 (r:Fin T.M)(c:Fin 24)(h:Fin 6):Rat :=
 (List.finRange T.N).foldl (fun a j=>a+(List.finRange 6).foldl
   (fun b i=>b+(List.finRange 6).foldl (fun z v=>
     z+(if lane i.val v.val=h.val then F r j i*basis T j.val c.val v.val*(fac i.val v.val:Rat) else 0)) 0) 0) 0
theorem kernel_of_binding (T:Table)(H:Checked T)(F:Fin T.M→Fin T.N→Fin 6→Rat)
 (hF:∀r j i,F r j i=rawFin T r j i)(r:Fin T.M)(c:Fin 24)(h:Fin 6):
 kernelSource T F r c h=0 := by
 rw [source_eq T F hF]
 exact kernel_fin T H r c h

def pivFin (T:Table)(H:Checked T)(j:Fin T.M):Fin T.N :=
 ⟨T.piv j.val,pbound T H j.val j.isLt⟩
def inverseSource (T:Table)(H:Checked T)(F:Fin T.M→Fin T.N→Fin 6→Rat)
 (r c:Fin T.M)(h:Fin 6):Rat :=
 (List.finRange T.M).foldl (fun a j=>a+(List.finRange 6).foldl
   (fun b i=>b+(List.finRange 6).foldl (fun z v=>
     z+(if lane i.val v.val=h.val then F r (pivFin T H j) i*sourceInv T j.val c.val v.val*(fac i.val v.val:Rat) else 0)) 0) 0) 0
theorem inverse_of_binding (T:Table)(H:Checked T)(F:Fin T.M→Fin T.N→Fin 6→Rat)
 (hF:∀r j i,F r j i=rawFin T r j i)(r c:Fin T.M)(h:Fin 6):
 inverseSource T H F r c h=(if r=c ∧ h.val=0 then 1 else 0) := by
 rw [source_eq T F hF]
 exact inverse_fin T H r c h
def mappedRatio (T:Table)(W:Nat→Nat)(j c h:Nat):Rat := basis T j c h/(W j:Rat)
def mappedLCM (T:Table)(W:Nat→Nat)(c:Nat):Nat :=
 (List.range T.N).foldl (fun a j=>(List.range 6).foldl
 (fun b h=>Nat.lcm b (mappedRatio T W j c h).den) a) 1
theorem lcm_binding (T:Table)(H:Checked T)(W:Nat→Nat)(hW:∀j<T.N,W j=T.w j)
 (c:Nat)(hc:c<24):mappedLCM T W c=T.L c := by
 unfold mappedLCM
 rw [D5FixedCoreBridge.foldl_lcm_two_congr (List.range T.N) (List.range 6)
 (fun j h=>(mappedRatio T W j c h).den) (fun j h=>(ratio T j c h).den) 1]
 · exact full_lcm T H c hc
 · intro j hj h hh
   unfold mappedRatio ratio
   rw [hW j (List.mem_range.mp hj)]
theorem T_binding (T:Table)(H:Checked T)(W:Nat→Nat)(hW:∀j<T.N,W j=T.w j)
 (j c h:Nat)(hj:j<T.N)(hc:c<24):
 (mappedRatio T W j c h*(mappedLCM T W c:Rat)).num=T.t j c h := by
 unfold mappedRatio
 rw [hW j hj,lcm_binding T H W hW c hc,←full_lcm T H c hc]
 exact sourceT T H j c h hj hc
#print axioms source_eq
#print axioms kernel_of_binding
#print axioms inverse_of_binding
#print axioms lcm_binding
#print axioms T_binding
end D5GenericSourceCore
