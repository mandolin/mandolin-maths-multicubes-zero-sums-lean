import D5OuterPrecisionRecover
namespace D5OuterResidueFamily
open QuadraticAlgebra D5SixNormBridge D5SixNormLaws D5PhasePolynomial D5PhaseReplay
open D5ActualGuard D5OuterLocalBridge D5ActualCommonScale D5LocalPhaseFamily
open D5PhaseVectorReplay D5PhaseSync D5OuterPrecisionRecover

/-- Same actual normalized global vector has exact ORIGINAL f,g,T,H
    residues at all selected places, at individually prescribed full
    prime powers, after accounting for division by V. The global
    original norm equations are simultaneously exact. -/
theorem actual_outer_residue_family (ps:List PrimePlace)(hn:ps.Nodup)
    (d U V c Z X Y:ℚ)(hd:d≠0)(hU:U≠0)(hV:V≠0)(hc:c≠0)(hZ:Z^3-d≠0)
    (hC:V*Y^2+U*X^2=c*(Z^3-d))
    (w:Tri (U*V))
    (hBase:mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))=
      beta d (U*V) (c*V) Z)
    (x:∀ p:PrimePlace,Fin 8→ℤ_[p.val])
    (hAt:∀ p,p∈ps→PhaseAt p d U V c Z X Y (x p))
    (n:PrimePlace→ℕ):
    ∃ eta:Q (U*V),IsUnit eta ∧ ∃ R:ℕ,0<R ∧ ∃ δ:Fin 6→ℤ,
      IsUnit (mkSix d (U*V) (fun i=>(δ i:ℚ))) ∧
      (∀ p,p∉ps→Padic.valuation (R:LF p)=0) ∧
      ∃ W:Tri (U*V),∃ l:Q (U*V),
        globalVec d (U*V) (R:ℚ) w eta δ=targetVec (U*V) W l ∧
        (∀ p,p∈ps→∃ u:ℤ_[p.val]ˣ,∃ y:Fin 8→ℤ_[p.val],∀ i,
          (y i:LF p)=((decodeQ V (targetVec (U*V) W l) i:ℚ):LF p) ∧
          PadicInt.toZModPow (n p) (y i)=PadicInt.toZModPow (n p) ((u:ℤ_[p.val])*x p i)) ∧
        (mkSix d (U*V) (triCoords (U*V) W))*star (mkSix d (U*V) (triCoords (U*V) W))=
          (scalar d (U*V) l*star (scalar d (U*V) l))*
          (mkSix d (U*V) (triCoords (U*V) w)*star (mkSix d (U*V) (triCoords (U*V) w))) ∧
        sixNorm d (U*V) (mkSix d (U*V) (triCoords (U*V) W))=(l*star l)*l*(QuadraticAlgebra.C (c*V)*⟨V*Y,X⟩):=by
  obtain ⟨eta,he,R,hR,δ,hδ,hOut,W,l,heq,hNear,hW,hN⟩:=
    actual_outer_from_local_family ps hn d U V c Z X Y hd hU hV hc hZ hC w hBase x hAt
      (fun p=>precision p V (n p)) (fun p=>precision_pos p V hV (n p))
  refine ⟨eta,he,R,hR,δ,hδ,hOut,W,l,heq,?_,hW,hN⟩
  intro p hp
  obtain ⟨u,hu⟩:=hNear p hp
  rw [encoded_target] at hu
  obtain ⟨y,hy⟩:=decode_precision p V hV (n p) (x p) u (fun i=>((targetVec (U*V) W l i:ℚ):LF p)) hu
  refine ⟨u,y,?_⟩
  intro i
  obtain ⟨hy1,hy2⟩:=hy i
  rw [decode_base_change] at hy1
  exact ⟨hy1,hy2⟩

/-- Every homogeneous phase guard is preserved, with the right
    common multiplier squared. This includes exact prime powers. -/
theorem homogeneous_guards {R S:Type*}[CommRing R][CommRing S]
    (f:R→+*S)(A u:R)(x y:Fin 8→R)(h:∀ i,f (y i)=f (u*x i)):
    f (y 2*y 4-y 5*y 1)=(f u)^2*f (x 2*x 4-x 5*x 1) ∧
    f ((y 6)^2+A*(y 7)^2)=(f u)^2*f ((x 6)^2+A*(x 7)^2):=by
  constructor
  · simp only [map_sub,map_mul,h];ring
  · simp only [map_pow,map_add,map_mul,h];ring

theorem homogeneous_template {R S:Type*}[CommRing R][CommRing S]
    (f:R→+*S)(u:R)(x y:Fin 8→R)(k0 k1 k2:R)
    (h:∀ i,f (y i)=f (u*x i))
    (h0:f (x 0)=f (x 6)*f k0)(h1:f (x 1)=f (x 6)*f k1)(h2:f (x 2)=f (x 6)*f k2):
    f (y 0)=f (y 6)*f k0 ∧ f (y 1)=f (y 6)*f k1 ∧ f (y 2)=f (y 6)*f k2:=by
  constructor
  · simp only [h,map_mul,h0];ring
  · constructor
    · simp only [h,map_mul,h1];ring
    · simp only [h,map_mul,h2];ring

#print axioms actual_outer_residue_family
#print axioms homogeneous_guards
#print axioms homogeneous_template
end D5OuterResidueFamily
