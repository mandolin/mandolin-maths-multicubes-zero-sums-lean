import D5AtlasRawPickCenterBox
import D5AtlasRawNormReady
namespace D5AtlasRawHdGuard
open D5AtlasRawAxes D5AtlasRawCenterGuards D5AtlasRawPickCenterBox D5AtlasRawLocalAvoidBox D5RayMove D5RaySecondAvoid
open MvPolynomial
variable {R:Type*}[CommRing R]
def hdG (Q:Fin 5→R)(a k:R):R:=
  let W:=secondW Q a k
  (U W)^3+(V W)^3
def strongG (Q:Fin 5→R)(a k:R):R:=secondG Q a k*hdG Q a k
theorem hd_map {T:Type*}[CommRing T](f:R→+*T)(Q:Fin 5→R)(a k:R):
    f (hdG Q a k)=hdG (fun i=>f (Q i)) (f a) (f k):=by
  simp only [hdG,U,V,map_add,map_pow,congrFun (D5RaySecondGlobalWitness.second_map f Q a k)]
theorem strong_map {T:Type*}[CommRing T](f:R→+*T)(Q:Fin 5→R)(a k:R):
    f (strongG Q a k)=strongG (fun i=>f (Q i)) (f a) (f k):=by
  rw [strongG,map_mul,secondG_map,hd_map];rfl
noncomputable def hdP (Q:Fin 5→R):MvPolynomial (Fin 2) R:=hdG (fun i=>C (Q i)) (MvPolynomial.X 0) (MvPolynomial.X 1)
noncomputable def strongP (Q:Fin 5→R):MvPolynomial (Fin 2) R:=secondGP Q*hdP Q
variable {K:Type*}[Field K][CharZero K]
/-- Over Qp, U+V≠0 does NOT imply U³+V³≠0. The actual
    Hd polynomial is nonzero via the same D2'=0 geometric slope:
    U=0, V≠0, so Hd=V³. -/
theorem hd_nonzero (Q:Fin 5→K)
    (hB:Q 0+Q 2≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0):
    hdP Q≠0:=by
  let L:=AlgebraicClosure K
  let f:K→+*L:=algebraMap K L
  let q:Fin 5→L:=fun i=>f (Q i)
  have hB':q 0+q 2≠0:=by change f (Q 0)+f (Q 2)≠0;rw [←map_add];exact (map_ne_zero f).2 hB
  have hv':q 1+q 4≠0:=by change f (Q 1)+f (Q 4)≠0;rw [←map_add];exact (map_ne_zero f).2 hv
  have hK':(q 0+q 2)*(q 0-q 2)^2+(q 1+q 4)*(q 1-q 4)^2≠0:=by
    dsimp [q]
    rw [←map_add,←map_sub,←map_pow,←map_mul,←map_add,←map_sub,←map_pow,←map_mul,←map_add]
    exact (map_ne_zero f).2 hK
  let v:L:=(q 1+q 4)*(q 0+q 2)
  have hvB:v≠0:=mul_ne_zero hv' hB'
  obtain ⟨d,hd⟩:=IsAlgClosed.exists_pow_nat_eq (-(1:L)/v) (n:=2) (by decide)
  have hD:(1:L)^2+v*d^2=0:=by rw [one_pow,hd,mul_comm v,div_mul_cancel₀ _ hvB];ring
  obtain ⟨hU,hV,_⟩:=D5RayOldB.D_zero_ratio q 1 d hB' hv' hK' (Or.inl one_ne_zero) hD
  have H:hdG q 1 d≠0:=by unfold hdG;dsimp only;rw [show U (secondW q 1 d)=0 from hU,zero_pow (by decide:3≠0),zero_add];exact pow_ne_zero _ hV
  intro E
  have HH:=hd_map (eval₂Hom f ![1,d]) (fun i=>C (Q i)) (MvPolynomial.X 0) (MvPolynomial.X 1)
  change (eval₂Hom f ![1,d]) (hdP Q)=_ at HH
  rw [E,map_zero] at HH
  exact H (by simpa [q] using HH.symm)
theorem strong_nonzero (Q:Fin 5→K)
    (hB:Q 0+Q 2≠0)(hA:Q 1+Q 3≠0)(hv:Q 1+Q 4≠0)
    (hK:(Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0)(hz:Q 4≠0):
    strongP Q≠0:=mul_ne_zero (second_nonzero Q hB hA hv hK hz) (hd_nonzero Q hB hv hK)
theorem strong_eval (Q:Fin 5→K)(a k:K):MvPolynomial.eval ![a,k] (strongP Q)=strongG Q a k:=by
  rw [strongP,map_mul,second_eval,hdP,hd_map (MvPolynomial.eval ![a,k])]
  simp [strongG]
theorem d_from_strong (Q:Fin 5→K)(a k:K)(H:strongG Q a k≠0):D5AtlasRawNormReady.dRaw (secondW Q a k)≠0:=by
  have hHd:hdG Q a k≠0:= (mul_ne_zero_iff.mp H).2
  exact div_ne_zero (neg_ne_zero.mpr hHd) (by norm_num)
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
local notation "red" => PadicInt.toZModPow (p:=p)
/-- Strengthened second choice inside the exact same original box;
    earlier true first selection is retained. -/
theorem pick_two_strong (P:Fin 5→KP)(a b a2 k2:ZP)(n:ℕ)
    (hu:P 0+P 1≠0)(hv:P 2+P 3≠0)(hs:(P 0+P 1)+(P 2+P 3)≠0)
    (hK:(P 0+P 1)*(P 0-P 1)^2+(P 2+P 3)*(P 2-P 3)^2≠0)(hz:P 4≠0):
    ∃ a' b' a2' k2':ZP,
      red n a'=red n a∧red n b'=red n b∧red n a2'=red n a2∧red n k2'=red n k2∧
      firstG P (a':KP) (b':KP)≠0∧
      strongG (rawFirst P (a':KP) (b':KP)) (a2':KP) (k2':KP)≠0:=by
  obtain ⟨a',b',aa,kk,ha,hb,haa,hkk,hF,_⟩:=pick_two_in_box P a b a2 k2 n hu hv hs hK hz
  let Q:=rawFirst P (a':KP) (b':KP)
  obtain ⟨_,hZ,hB,hA,hV,hK',_⟩:=first_unpack P (a':KP) (b':KP) hF
  obtain ⟨w,hw,hS⟩:=in_padic_box (strongP Q) (strong_nonzero Q hB hA hV hK' hZ) ![a2,k2] n
  let a2':ZP:=w 0
  let k2':ZP:=w 1
  have EW:(fun i=>(w i:KP))= ![(a2':KP),(k2':KP)]:=by funext i;fin_cases i <;> rfl
  rw [EW,strong_eval] at hS
  exact ⟨a',b',a2',k2',ha,hb,hw 0,hw 1,hF,hS⟩
#print axioms hd_nonzero
#print axioms strong_nonzero
#print axioms d_from_strong
#print axioms pick_two_strong
end D5AtlasRawHdGuard


