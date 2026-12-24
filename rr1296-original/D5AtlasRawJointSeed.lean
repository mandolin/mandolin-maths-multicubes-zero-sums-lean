import D5AtlasRawLocalTwo
namespace D5AtlasRawJointSeed
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawLocalTwo D5RaySecondResidue
variable {R:Type*}[CommRing R]
theorem sec_map {T:Type*}[CommRing T](f:R→+*T)(A P:Fin 5→R):
    (fun i=>f (secant A P i))=secant (fun i=>f (A i)) (fun i=>f (P i)):=by
  funext i
  simp [secant,map_sub,map_mul,polar_map]
def seedTwo (P:Fin 5→R)(c r w a b a2 k2:R):Fin 5→R:=
    rawTwo (secant (Araw c r w) P) a b a2 k2
theorem seed_two_map {T:Type*}[CommRing T](f:R→+*T)(P:Fin 5→R)(c r w a b a2 k2:R):
    (fun i=>f (seedTwo P c r w a b a2 k2 i))=
      seedTwo (fun i=>f (P i)) (f c) (f r) (f w) (f a) (f b) (f a2) (f k2):=by
  unfold seedTwo
  rw [raw_two_map,sec_map,A_map]
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
local notation "bar" => PadicInt.toZMod (p:=p)
noncomputable abbrev redPow (n:ℕ):ZP→+*ZMod (p^n):=PadicInt.toZModPow n
/-- Given one actual raw seed choice c,r,w with characteristic-zero
    guards, there is one JOINT neighbourhood in all five target
    coordinates and all seven local integral center inputs.
    No global normalization is performed. -/
theorem full_local_box (P:Fin 5→ZP)(c r w:ZP)
    (hC:cube (fun i=>(P i:KP))=0)
    (hGuard:let P0:=secant (Araw (c:KP) (r:KP) (w:KP)) (fun i=>(P i:KP))
      P0 0+P0 1≠0∧P0 2+P0 3≠0∧
      (P0 0+P0 1)*(P0 0-P0 1)^2+(P0 2+P0 3)*(P0 2-P0 3)^2≠0)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(h5:4<Fintype.card (ZMod p)):
    ∃ a b a2 k2:ZP,∃ n:ℕ,∃ t:KP,t≠0∧∃ W:Fin 5→ZP,SecondAt (fun i=>bar (W i))∧
      ∀ (P':Fin 5→ZP)(c' r' w' a' b' a2' k2':ZP),
        (∀ i,(PadicInt.toZModPow n) (P' i)=(PadicInt.toZModPow n) (P i))→
        (PadicInt.toZModPow n) c'=(PadicInt.toZModPow n) c→(PadicInt.toZModPow n) r'=(PadicInt.toZModPow n) r→(PadicInt.toZModPow n) w'=(PadicInt.toZModPow n) w→
        (PadicInt.toZModPow n) a'=(PadicInt.toZModPow n) a→(PadicInt.toZModPow n) b'=(PadicInt.toZModPow n) b→(PadicInt.toZModPow n) a2'=(PadicInt.toZModPow n) a2→(PadicInt.toZModPow n) k2'=(PadicInt.toZModPow n) k2→
        ∃ W':Fin 5→ZP,(∀ i,bar (W' i)=bar (W i))∧
          ∀ i,((seedTwo P' c' r' w' a' b' a2' k2' i:ZP):KP)=t*(W' i:KP):=by
  let P0:=secant (Araw c r w) P
  have EQ:(fun i=>(P0 i:KP))=
      secant (Araw (c:KP) (r:KP) (w:KP)) (fun i=>(P i:KP)):=by
    have H:=sec_map (PadicInt.Coe.ringHom (p:=p)) (Araw c r w) P
    rw [A_map] at H
    exact H
  have hC0:cube (fun i=>(P0 i:KP))=0:=by rw [EQ];exact seed_secant_cubic _ _ _ _ hC
  have HG:(P0 0:KP)+(P0 1:KP)≠0∧(P0 2:KP)+(P0 3:KP)≠0∧
      ((P0 0:KP)+(P0 1:KP))*((P0 0:KP)-(P0 1:KP))^2+
      ((P0 2:KP)+(P0 3:KP))*((P0 2:KP)-(P0 3:KP))^2≠0:=by
    rw [←EQ] at hGuard
    dsimp only at hGuard
    exact hGuard
  obtain ⟨a,b,a2,k2,n,t,ht,W,hW,H⟩:=joint_raw_two_box P0 hC0 HG.1 HG.2.1 HG.2.2 h2 h3 h5
  refine ⟨a,b,a2,k2,n,t,ht,W,hW,?_⟩
  intro P' c' r' w' a' b' a2' k2' HP hc hr hw ha hb ha2 hk2
  let Q0:=secant (Araw c' r' w') P'
  have EQ0:(fun i=>(PadicInt.toZModPow n) (Q0 i))=(fun i=>(PadicInt.toZModPow n) (P0 i)):=by
    have H1:=sec_map ((PadicInt.toZModPow n)) (Araw c' r' w') P'
    have H2:=sec_map ((PadicInt.toZModPow n)) (Araw c r w) P
    rw [A_map,hc,hr,hw,funext HP] at H1
    rw [A_map] at H2
    exact H1.trans H2.symm
  exact H Q0 a' b' a2' k2' (congrFun EQ0) ha hb ha2 hk2
#print axioms sec_map
#print axioms seed_two_map
#print axioms full_local_box
end D5AtlasRawJointSeed




