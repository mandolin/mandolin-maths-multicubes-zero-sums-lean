import D5AtlasRawCenterGuards
import D5AtlasRawLocalAvoidBox
namespace D5AtlasRawPickCenterBox
open D5AtlasRawAxes D5AtlasRawCenterGuards D5AtlasRawLocalAvoidBox D5RayMove
open MvPolynomial
variable {K:Type*}[Field K][CharZero K]

theorem first_unpack (P:Fin 5→K)(a b:K)(H:firstG P a b≠0):
    let Q:=rawFirst P a b
    rawD P a b≠0∧Q 4≠0∧Q 0+Q 2≠0∧Q 1+Q 3≠0∧Q 1+Q 4≠0∧
      (Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0∧Q 1+Q 4-Q 3≠0:=by
  simp only [firstG,mid,mul_ne_zero_iff] at H
  dsimp
  tauto

theorem second_unpack (Q:Fin 5→K)(a k:K)(hB:Q 0+Q 2≠0)(H:secondG Q a k≠0):
    let W:=secondW Q a k
    D2 Q a k≠0∧U W≠0∧V W≠0∧Z W≠0∧U W+V W≠0∧
      (U W)^3+(V W)^3+4*(Z W)^3≠0:=by
  simp only [secondG,last,mul_ne_zero_iff] at H
  have hD:D2 Q a k≠0:=by tauto
  have hU:U (secondW Q a k)≠0:=by
    change secondW Q a k 0+secondW Q a k 2≠0
    rw [(second_actual_UV Q a k).1]
    exact mul_ne_zero hB hD
  dsimp
  tauto

theorem first_eval (P:Fin 5→K)(a b:K):MvPolynomial.eval ![a,b] (firstGP P)=firstG P a b:=by
  rw [firstGP,firstG_map (MvPolynomial.eval ![a,b])]
  simp
theorem second_eval (Q:Fin 5→K)(a k:K):MvPolynomial.eval ![a,k] (secondGP Q)=secondG Q a k:=by
  rw [secondGP,secondG_map (MvPolynomial.eval ![a,k])]
  simp

variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
local notation "red" => PadicInt.toZModPow (p:=p)

/-- Both actual raw centers can be chosen in their already-prescribed
    joint p^n boxes and simultaneously satisfy ALL char0 guards.
    Q is formed from that very first integer center before choosing
    the second, never independently chosen. -/
theorem pick_two_in_box (P:Fin 5→KP)(a b a2 k2:ZP)(n:ℕ)
    (hu:P 0+P 1≠0)(hv:P 2+P 3≠0)(hs:(P 0+P 1)+(P 2+P 3)≠0)
    (hK:(P 0+P 1)*(P 0-P 1)^2+(P 2+P 3)*(P 2-P 3)^2≠0)(hz:P 4≠0):
    ∃ a' b' a2' k2':ZP,
      red n a'=red n a∧red n b'=red n b∧red n a2'=red n a2∧red n k2'=red n k2∧
      firstG P (a':KP) (b':KP)≠0∧
      secondG (rawFirst P (a':KP) (b':KP)) (a2':KP) (k2':KP)≠0:=by
  obtain ⟨q,hq,hF⟩:=in_padic_box (firstGP P) (first_nonzero P hu hv hs hK hz) ![a,b] n
  let a':ZP:=q 0
  let b':ZP:=q 1
  have EQ:(fun i=>(q i:KP))= ![(a':KP),(b':KP)]:=by funext i;fin_cases i <;> rfl
  rw [EQ,first_eval] at hF
  let Q:=rawFirst P (a':KP) (b':KP)
  obtain ⟨hD,hZ,hB,hA,hV,hK',hX⟩:=first_unpack P (a':KP) (b':KP) hF
  obtain ⟨w,hw,hS⟩:=in_padic_box (secondGP Q) (second_nonzero Q hB hA hV hK' hZ) ![a2,k2] n
  let a2':ZP:=w 0
  let k2':ZP:=w 1
  have EW:(fun i=>(w i:KP))= ![(a2':KP),(k2':KP)]:=by funext i;fin_cases i <;> rfl
  rw [EW,second_eval] at hS
  exact ⟨a',b',a2',k2',hq 0,hq 1,hw 0,hw 1,hF,hS⟩
#print axioms first_unpack
#print axioms second_unpack
#print axioms pick_two_in_box
end D5AtlasRawPickCenterBox

