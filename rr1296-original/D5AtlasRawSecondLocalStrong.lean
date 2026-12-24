import D5AtlasRawSecondOutside
import D5AtlasRawSecondBox
namespace D5AtlasRawSecondLocalStrong
open D5AtlasRawAxes D5AtlasRawSecondAxes D5AtlasRawSecondOutside D5AtlasRawSecondBox
open D5RayMove D5RayOldB D5RaySecondResidue D5RayToOrdered
variable {p:ℕ}[Fact p.Prime]
local notation "K" => ZMod p

def BoxGood (Q:Fin 5→K)(a k:K):Prop:=
    let W:=secondW Q a k
    let D:=a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2
    D≠0∧V W≠0∧RawSecondAt Q a k

theorem axis_early (Q:Fin 5→K)(hB:Q 0+Q 2≠0)(hA:Q 1+Q 3≠0)
    (hXYZ:X (swap13 Q)≠0∨Y (swap13 Q)≠0∨Z (swap13 Q)≠0):
    BoxGood Q 1 0:=by
  have HD:(1:K)^2+(Q 1+Q 4)*(Q 0+Q 2)*0^2≠0:=by simp
  have HV:V (secondW Q 1 0)≠0:=by rw [second_axis];simpa [V,swap13] using hA
  have HU:U (secondW Q 1 0)≠0:=by rw [second_axis];simpa [U,swap13,add_comm] using hB
  have E:RawSecondAt Q 1 0:=⟨fun h=>(HD h).elim,fun h=>(HV h).elim,Or.inl ⟨HU,HV⟩,
    fun _ _=>by rw [second_axis];exact hXYZ⟩
  exact ⟨HD,HV,E⟩

theorem axis_B (Q:Fin 5→K)(hB:Q 0+Q 2=0)(hA:Q 1+Q 3≠0)
    (hSq:RaySquare (-4/3:K) (Q 4/(Q 1+Q 3))):
    BoxGood Q 1 0:=by
  have HD:(1:K)^2+(Q 1+Q 4)*(Q 0+Q 2)*0^2≠0:=by simp
  obtain ⟨hU,hV,hZ⟩:=old_B_ratio Q 1 0 hB hA one_ne_zero
  have E:RawSecondAt Q 1 0:=⟨fun h=>(HD h).elim,fun h=>(hV h).elim,
    Or.inr (Or.inl ⟨hU,hV,by rw [hZ];exact hSq⟩),fun H _=>(H hU).elim⟩
  exact ⟨HD,hV,E⟩

theorem general_box (Q:Fin 5→K)(hcard:6<Fintype.card K)
    (hB:Q 0+Q 2≠0)(h2:(2:K)≠0)(hA:Q 1+Q 3≠0∨Q 0-Q 2≠0)
    (hC:Q 0^3+Q 1^3+Q 2^3+Q 3^3+Q 4^3=0):
    ∃ a:K,BoxGood Q a 1:=by
  obtain ⟨a,hD,hV,hYZ⟩:=second_box Q hcard hB h2 hA hC
  have HD:a^2+(Q 1+Q 4)*(Q 0+Q 2)*1^2≠0:=by simpa using hD
  have HU:U (secondW Q a 1)≠0:=by
    change secondW Q a 1 0+secondW Q a 1 2≠0
    rw [(second_actual_UV Q a 1).1]
    exact mul_ne_zero hB HD
  exact ⟨a,HD,hV,fun H=>(HD H).elim,fun H=>(hV H).elim,Or.inl ⟨HU,hV⟩,fun _ _=>Or.inr hYZ⟩
#print axioms axis_early
#print axioms axis_B
#print axioms general_box
end D5AtlasRawSecondLocalStrong

