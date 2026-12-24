import D5AtlasRawSecondAxes
import D5AtlasRawSecondOriginalForm
import D5RaySecondResidue
namespace D5AtlasRawSecondOutside
open D5AtlasRawAxes D5AtlasRawSecondAxes D5RayMove D5RaySecondResidue D5RayToOrdered D5RayOldB
variable {p:ℕ}[Fact p.Prime]
local notation "K" => ZMod p

def RawSecondAt (Q:Fin 5→K)(a k:K):Prop:=
    let W:=secondW Q a k
    let B:=Q 0+Q 2
    let D:=a^2+(Q 1+Q 4)*B*k^2
    (D=0→B≠0∧V W≠0∧a≠0∧k≠0∧((Q 0-Q 2)*a+(Q 1+Q 4)*(Q 1-Q 4)*k)≠0)∧
    (V W=0→B≠0∧D≠0)∧
    SecondAt W∧
    (U W≠0→V W≠0→X W≠0∨Y W≠0∨Z W≠0)

theorem outside_second (Q:Fin 5→K)(a k:K)
    (hB:Q 0+Q 2≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0)
    (hp:a≠0∨k≠0)(h3:(3:K)≠0)(h4:(4:K)≠0)
    (hExtra:Q 1+Q 4-Q 3≠0)
    (hSq:V (secondW Q a k)=0→RaySquare (-4/3:K) ((Q 1+Q 4+Q 3)/(Q 0+Q 2))):
    RawSecondAt Q a k:=by
  let D:=a^2+(Q 1+Q 4)*(Q 0+Q 2)*k^2
  let W:=secondW Q a k
  have hD:D=0→V W≠0∧a≠0∧k≠0∧((Q 0-Q 2)*a+(Q 1+Q 4)*(Q 1-Q 4)*k)≠0:=by
    intro H
    obtain ⟨_,hV,_⟩:=D_zero_ratio Q a k hB hv hK hp H
    obtain ⟨ha,hk,hJ⟩:=D5ActualLocalRay.second_pivot_units (Q 0+Q 2) (Q 1+Q 4) (Q 0-Q 2) (Q 1-Q 4) a k hB hv hK hp H
    exact ⟨hV,ha,hk,hJ⟩
  refine ⟨fun H=>⟨hB,hD H⟩,fun H=>⟨hB,fun HD=>(hD HD).1 H⟩,second_outside_residue Q a k hB hv hK hp h3 h4 hSq,?_⟩
  intro HU HV
  have H:U W=(Q 0+Q 2)*D:=(second_actual_UV Q a k).1
  have HD:D≠0:=fun E=>HU (by rw [H,E,mul_zero])
  have E:=extra_guard Q a k (isUnit_iff_ne_zero.mpr HD) hExtra
  exact Or.inr E
#print axioms outside_second
end D5AtlasRawSecondOutside

