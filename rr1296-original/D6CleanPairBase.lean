import D6CleanNuSameTower
import D6CleanJbaseRecursion
namespace AtlasD6PackedPair
open D6ActualJbase Polynomial AdjoinRoot
variable {K : Type*} [CommRing K] [Nontrivial K]
theorem cubDecode_mul_local (p q : AdjoinRoot (cubicMod (K:=K))) :
    cubDecode (p*q)=cmul (cubDecode p) (cubDecode q) := by
  rw [←cubDecode_encode (cmul (cubDecode p) (cubDecode q)),cubEncode_mul,
    cubEncode_decode,cubEncode_decode]
theorem reduced_Q_law
 (d:JState (AdjoinRoot (cubicMod (K:=K)))) (H:relation d)
 (r q:K)(hq:cnorm (cubDecode d.U)=r*q):
 cNu (cubDecode d.U) (cubDecode d.X)*cNu (cubDecode d.U) (cubDecode d.Y)-
 cNu (cubDecode d.U) (cubDecode d.Z)*cNu (cubDecode d.U) (cubDecode d.W)=
 q*(r*cJbase (cubDecode d.U) (cubDecode d.X) (cubDecode d.Y) (cubDecode d.Z) (cubDecode d.W) (cubDecode d.E)) := by
  change d.X*d.Y-d.Z*d.W=d.U*d.E at H
  have h0 := congrArg (fun t=>(cubDecode t).c0) H
  have h1 := congrArg (fun t=>(cubDecode t).c1) H
  have h2 := congrArg (fun t=>(cubDecode t).c2) H
  have hsub0 (a b : AdjoinRoot (cubicMod (K:=K))) : (cubDecode (a-b)).c0=
    (cubDecode a).c0-(cubDecode b).c0 := by simp [cubDecode,map_sub,coeff_sub]
  have hsub1 (a b : AdjoinRoot (cubicMod (K:=K))) : (cubDecode (a-b)).c1=
    (cubDecode a).c1-(cubDecode b).c1 := by simp [cubDecode,map_sub,coeff_sub]
  have hsub2 (a b : AdjoinRoot (cubicMod (K:=K))) : (cubDecode (a-b)).c2=
    (cubDecode a).c2-(cubDecode b).c2 := by simp [cubDecode,map_sub,coeff_sub]
  change (cubDecode (d.X*d.Y-d.Z*d.W)).c0=(cubDecode (d.U*d.E)).c0 at h0
  change (cubDecode (d.X*d.Y-d.Z*d.W)).c1=(cubDecode (d.U*d.E)).c1 at h1
  change (cubDecode (d.X*d.Y-d.Z*d.W)).c2=(cubDecode (d.U*d.E)).c2 at h2
  rw [hsub0, cubDecode_mul_local,cubDecode_mul_local,cubDecode_mul_local] at h0
  rw [hsub1, cubDecode_mul_local,cubDecode_mul_local,cubDecode_mul_local] at h1
  rw [hsub2, cubDecode_mul_local,cubDecode_mul_local,cubDecode_mul_local] at h2
  exact actual_Q_no_div r q _ _ _ _ _ _ hq h0 h1 h2
#print axioms reduced_Q_law
end AtlasD6PackedPair


namespace AtlasD6QEnd
open AtlasD6QBase AtlasD6CubicFirst AtlasD6TowerRecursion AtlasSixBridge AtlasEmbed AtlasJbaseWrap D6Tag1DnormActual D6ActualJbase
theorem baseQEq (d:Nat→W)(P:D6Tag1DnormActual.JState W 0):
 AtlasJbaseFinal.finalRaw (decode (P.U 0)) (decode (P.E 0)) (decode (P.X 0)) (decode (P.Y 0)) (decode (P.Z 0)) (decode (P.W 0)) =
 cRead (D6ActualJbase.reduce (stateRead (baseTape d fBase) P)) := by
 have h:=bottomQ_eq (decode (P.U 0)) (decode (P.E 0)) (decode (P.X 0)) (decode (P.Y 0)) (decode (P.Z 0)) (decode (P.W 0))
 simp only [enc_decode] at h
 exact h
noncomputable def actualJbase_tower (v:Fin 137→ℤ)(P:D6Tag1DnormActual.JState W 4) :=
 (baseQEq (normInputs (embed v)).2.1 (jIter (normInputs (embed v)).2.1 4 P)).trans
 (congrArg (fun s=>cRead (D6ActualJbase.reduce s)) (read_jIter4 (normInputs (embed v)).2.1 fBase P))
#print axioms baseQEq
#print axioms actualJbase_tower
end AtlasD6QEnd
