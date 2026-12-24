import D5SameTargetNonunit
namespace D5LocalPhaseFamily
open Polynomial QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5PhasePolynomial
open D5PhaseReplay D5PhaseBaseChange D5OuterLocalBridge D5OuterLocalUUnits D5ActualGuard
open D5PhaseSyncNorms D5ActualCommonScale D5SameTargetLocal D5SameTargetNonunit
open D5BetaBaseChange D5FinalOuterPhase D5PhaseVectorReplay D5PhaseSync

/-- The actual original eight integral coefficients, even at small
    primes. A single chosen local phase uses these fixed coordinates. -/
noncomputable def vAt (p:PrimePlace)(U V:ℚ)(x:Fin 8→ℤ_[p.val]):Tri ((U*V:ℚ):LF p):=
  inputTri ((U*V:ℚ):LF p)
    (![ (V:LF p)*(x 0:LF p),(V:LF p)*(x 1:LF p),(V:LF p)*(x 2:LF p),x 3,x 4,x 5]:Fin 6→LF p)

noncomputable def lAt (p:PrimePlace)(U V:ℚ)(x:Fin 8→ℤ_[p.val]):Q ((U*V:ℚ):LF p):=⟨x 6,x 7⟩

noncomputable def deltaAt (p:PrimePlace)(x:Fin 8→ℤ_[p.val]):ℤ_[p.val]:=x 2*x 4-x 5*x 1

/-- The exact two local norms relative to the globally fixed target.
    At small p nonzero Delta and unit in Q_p of lambda suffice at
    this stage; residue-unit conditions at the remaining primes are
    attached separately to their actual PhaseWitness. -/
def PhaseAt (p:PrimePlace)(d U V c Z X Y:ℚ)(x:Fin 8→ℤ_[p.val]):Prop:=
  let A:ℚ:=U*V
  let L:=lAt p U V x
  let W:=localTarget p d A (vAt p U V x)
  let H0:=localEta p A ((QuadraticAlgebra.C (c*V):Q A)*⟨V*Y,X⟩)
  IsUnit L ∧ deltaAt p x≠0 ∧
  W*star W=(scalar (d:LF p) (A:LF p) L*star (scalar (d:LF p) (A:LF p) L))*beta (d:LF p) (A:LF p) ((c*V:ℚ):LF p) (Z:LF p) ∧
  sixNorm (d:LF p) (A:LF p) W=(L*star L)*L*H0

theorem phaseAt_of_witness (p:PrimePlace)(d U V c Z X Y:ℚ)
    (q:CommonUV p d U V c Z X Y)(r a e g b s T H m:ℤ_[p.val])
    (h:PhaseWitness q.d0 q.U0 q.V0 q.c0 q.Z0 q.X0 q.Y0 r a e g b s T H m):
    PhaseAt p d U V c Z X Y ![r,a,e,g,b,s,T,H]:=by
  obtain ⟨hL,hm,hD,hW,hN⟩:=common_witness_outer p d U V c Z X Y q r a e g b s T H m h
  refine ⟨hL,?_,hW,hN⟩
  intro hd
  change e*b-s*a=0 at hd
  exact hD (by rw [hd,map_zero])

theorem global_conic_Hnorm (U V c Z X Y d:ℚ)
    (hC:V*Y^2+U*X^2=c*(Z^3-d)):
    QuadraticAlgebra.norm (⟨V*Y,X⟩:Q (U*V))=(c*V)*(Z^3-d):=by
  rw [QuadraticAlgebra.norm_def]
  simp only [zero_mul,add_zero]
  linear_combination V*hC

/-- Same-target end-to-end integral local phase family: inputs are
    selected genuine eight-coefficient local witnesses of the ONE
    global data; exact original output and all selected local
    neighborhoods follow. No distinct per-place Hasse seed, H0,
    eta0 or copied global phase assumptions. -/
theorem actual_outer_from_local_family (ps:List PrimePlace)(hn:ps.Nodup)
    (d U V c Z X Y:ℚ)(hd:d≠0)(hU:U≠0)(hV:V≠0)(hc:c≠0)(hZ:Z^3-d≠0)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (w:Tri (U*V))
    (hBase:mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))=
      beta d (U*V) (c*V) Z)
    (x:∀ p:PrimePlace,Fin 8→ℤ_[p.val])
    (hAt:∀ p,p∈ps→PhaseAt p d U V c Z X Y (x p))
    (ε:PrimePlace→ℝ)(hε:∀ p,0<ε p):
    ∃ eta:Q (U*V),IsUnit eta ∧ ∃ R:ℕ,0<R ∧ ∃ δ:Fin 6→ℤ,
      IsUnit (mkSix d (U*V) (fun i=>(δ i:ℚ))) ∧
      (∀ p,p∉ps→Padic.valuation (R:LF p)=0) ∧
      ∃ W:Tri (U*V),∃ l:Q (U*V),
        globalVec d (U*V) (R:ℚ) w eta δ=targetVec (U*V) W l ∧
        (∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,
          dist (fun i=>((targetVec (U*V) W l i:ℚ):LF p))
            (fun i=>((u:ℤ_[p.val]):LF p)*targetVec ((U*V:ℚ):LF p) (vAt p U V (x p)) (lAt p U V (x p)) i)<ε p) ∧
        (mkSix d (U*V) (triCoords (U*V) W))*star (mkSix d (U*V) (triCoords (U*V) W))=
          (scalar d (U*V) l*star (scalar d (U*V) l))*
          (mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))) ∧
        sixNorm d (U*V) (mkSix d (U*V) (triCoords (U*V) W))=(l*star l)*l*(QuadraticAlgebra.C (c*V)*⟨V*Y,X⟩):=by
  let H:Q (U*V):=⟨V*Y,X⟩
  have hH:QuadraticAlgebra.norm H=(c*V)*(Z^3-d):=global_conic_Hnorm U V c Z X Y d hC
  refine actual_outer_phase ps hn d (U*V) (c*V) Z hd (mul_ne_zero hU hV) (mul_ne_zero hc hV) hZ H hH w hBase
    (fun p=>vAt p U V (x p)) (fun p=>lAt p U V (x p)) ?_ ?_ ?_ ε hε
  · intro p hp
    exact (hAt p hp).1
  · intro p hp
    rw [local_seed_beta p d (U*V) (c*V) Z w hBase]
    exact (hAt p hp).2.2.1
  · intro p hp
    exact (hAt p hp).2.2.2

#print axioms phaseAt_of_witness
#print axioms actual_outer_from_local_family
end D5LocalPhaseFamily
