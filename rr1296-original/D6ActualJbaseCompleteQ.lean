import D6ActualJbaseCubRing
set_option linter.all false

namespace D6ActualJbase
open Polynomial AdjoinRoot
variable {K : Type*} [CommRing K] [Nontrivial K]
theorem cubDecode_mul (p q : AdjoinRoot (cubicMod (K:=K))) :
    cubDecode (p*q)=cmul (cubDecode p) (cubDecode q) := by
  rw [←cubDecode_encode (cmul (cubDecode p) (cubDecode q)),cubEncode_mul,
    cubEncode_decode,cubEncode_decode]
theorem physical_cubic_Q_from_tower {δ0 δ1 δ2 δ3 : AdjoinRoot (cubicMod (K:=K))}
    (s : JState (T4 (AdjoinRoot (cubicMod (K:=K))) δ0 δ1 δ2 δ3)) (hr : relation s)
    (r q : K) (hq : cnorm (cubDecode (reduceFive s).U)=r*q) :
    let d:=reduceFive s
    let N:=cubDecode d.U
    let X:=cubDecode d.X
    let Y:=cubDecode d.Y
    let Z:=cubDecode d.Z
    let W:=cubDecode d.W
    let E:=cubDecode d.E
    cNu N X*cNu N Y-cNu N Z*cNu N W=q*(r*cJbase N X Y Z W E) := by
  let d := reduceFive s
  have H := actual_five_level_relation s hr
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
  rw [hsub0, cubDecode_mul,cubDecode_mul,cubDecode_mul] at h0
  rw [hsub1, cubDecode_mul,cubDecode_mul,cubDecode_mul] at h1
  rw [hsub2, cubDecode_mul,cubDecode_mul,cubDecode_mul] at h2
  exact actual_Q_no_div r q _ _ _ _ _ _ hq h0 h1 h2
#print axioms physical_cubic_Q_from_tower
end D6ActualJbase

