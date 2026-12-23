import D6CleanPackedPower
namespace AtlasD6PackedWeighted
open AtlasD6PackedPower AtlasD6PackedRead AtlasD6TowerRecursion AtlasD6PhysicalRead AtlasSixBridge AtlasRaw137 D6ActualJbase D6Tag1DnormActual AtlasD6CubicFirst
variable {B:Type*}[CommRing B]
theorem read_weighted (raw:Fin 137→ℤ)(X:Fin 16→Fin 6→ℚ)(c:ℚ)(n:Nat)(co:Fin (n+1)→ℚ)
 (f:AtlasSixBridge.W→+*B)(h:TapeHom (normInputs raw).2.1 4 f)(hu:h.read (AtlasD6NeutralNorm.unity 4)=1):
 h.read (fun i=>enc (weightedTape (srcDs raw (exactStart raw).r) X c n co i)) =
 ∑ j:Fin (n+1),((f.comp scalarHom) (co j))*((h.read (fun i=>enc (X i)))^j.val)*((f.comp scalarHom) c)^(n-j.val) := by
 let xp:=fun j:Fin (n+1)=>fun i:Fin 16=>enc (AtlasXorPower.powerTape AtlasSix.mul (srcDs raw (exactStart raw).r) X j.val i)
 let ys:=fun j:Fin (n+1)=> (scalar (co j*c^(n-j.val))) • xp j
 have hv: (fun i=>enc (weightedTape (srcDs raw (exactStart raw).r) X c n co i)) = ∑ j:Fin (n+1),ys j := by
   funext i
   rw [weightedTape,enc_sum,Finset.sum_apply]
   apply Finset.sum_congr rfl
   intro j _
   rw [enc_smul]
   rfl
 refine (congrArg h.read hv).trans ?_
 rw [read_sum]
 apply Finset.sum_congr rfl
 intro j _
 have hp:=read_power raw X j.val f h hu
 change h.read ((scalar (co j*c^(n-j.val))) • xp j)=_
 rw [h.read_smul,show h.read (xp j)=_ from hp]
 change (f.comp scalarHom) (co j*c^(n-j.val))*_ = _
 rw [map_mul,map_pow]
 ring
#print axioms read_weighted
end AtlasD6PackedWeighted
