import D5AtlasRawLocalSecond
namespace D5AtlasRawLocalTwo
open D5AtlasRawAxes D5AtlasRawInitialActual D5RayMove D5AtlasRawLocalFirst D5AtlasRawLocalSecond D5RaySecondGlobalWitness D5RaySecondResidue D5RayBoxPrecision
variable {R:Type*}[CommRing R]
def rawTwo (P:Fin 5→R)(a b a2 k2:R):Fin 5→R:=secondW (rawFirst P a b) a2 k2
theorem raw_two_map {T:Type*}[CommRing T](f:R→+*T)(P:Fin 5→R)(a b a2 k2:R):
    (fun i=>f (rawTwo P a b a2 k2 i))=
      rawTwo (fun i=>f (P i)) (f a) (f b) (f a2) (f k2):=by
  unfold rawTwo
  rw [second_map,raw_first_map]
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
local notation "bar" => PadicInt.toZMod (p:=p)
/-- The local actual raw two-center construction on one and the same
    original P0. All five target coordinates and ALL four centers have
    one joint congruence neighbourhood preserving the exact W scalar
    and the same residual normalized result. -/
theorem joint_raw_two_box (P:Fin 5→ZP)
    (hC:cube (fun i=>(P i:KP))=0)
    (hu:(P 0:KP)+(P 1:KP)≠0)(hv:(P 2:KP)+(P 3:KP)≠0)
    (hK:((P 0:KP)+(P 1:KP))*((P 0:KP)-(P 1:KP))^2+
      ((P 2:KP)+(P 3:KP))*((P 2:KP)-(P 3:KP))^2≠0)
    (h2:(2:ZMod p)≠0)(h3:(3:ZMod p)≠0)(h5:4<Fintype.card (ZMod p)):
    ∃ a b a2 k2:ZP,∃ n:ℕ,∃ t:KP,t≠0∧∃ W:Fin 5→ZP,SecondAt (fun i=>bar (W i))∧
      ∀ (P':Fin 5→ZP)(a' b' a2' k2':ZP),
        (∀ i,PadicInt.toZModPow n (P' i)=PadicInt.toZModPow n (P i))→
        PadicInt.toZModPow n a'=PadicInt.toZModPow n a→
        PadicInt.toZModPow n b'=PadicInt.toZModPow n b→
        PadicInt.toZModPow n a2'=PadicInt.toZModPow n a2→
        PadicInt.toZModPow n k2'=PadicInt.toZModPow n k2→
        ∃ W':Fin 5→ZP, (∀ i,bar (W' i)=bar (W i))∧
          ∀ i,((rawTwo P' a' b' a2' k2' i:ZP):KP)=t*(W' i:KP):=by
  classical
  obtain ⟨a,b,n,H⟩:=first_local_raw (fun i=>(P i:KP)) hC hu hv hK h2 h3
  obtain ⟨s,hs,Q,hQ,HS⟩:=H a b rfl rfl
  let Qraw:=rawFirst P a b
  have EQ(i:Fin 5):(Qraw i:KP)=s*(Q i:KP):=by
    have E:=congrFun (raw_first_map (PadicInt.Coe.ringHom (p:=p)) P a b) i
    change (Qraw i:KP)=rawFirst (fun i=>(P i:KP)) (a:KP) (b:KP) i at E
    exact E.trans (HS i)
  obtain ⟨a2,k2,n2,H2⟩:=raw_scaled_second Qraw Q s hs hQ EQ h5
  obtain ⟨t,ht,W,hW,HW⟩:=H2 a2 k2 rfl rfl
  obtain ⟨N,hN⟩:=PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr ht)
  refine ⟨a,b,a2,k2,N,t,ht,W,hW,?_⟩
  intro P' a' b' a2' k2' HP Ha Hb Ha2 Hk2
  let T:=rawTwo P a b a2 k2
  let T':=rawTwo P' a' b' a2' k2'
  have HC(i:Fin 5):PadicInt.toZModPow N (T' i)=PadicInt.toZModPow N (T i):=by
    have E:=raw_two_map (PadicInt.toZModPow N) P' a' b' a2' k2'
    have E0:=raw_two_map (PadicInt.toZModPow N) P a b a2 k2
    rw [show (fun i=>PadicInt.toZModPow N (P' i))=(fun i=>PadicInt.toZModPow N (P i)) from funext HP,
      Ha,Hb,Ha2,Hk2] at E
    exact congrFun (E.trans E0.symm) i
  have HT(i:Fin 5):(T i:KP)=t*(W i:KP):=HW i
  choose W' HW' hW' using fun i=>normalize_perturb t ht (T i) (T' i) (W i) (HT i) N hN (HC i)
  exact ⟨W',hW',HW'⟩
#print axioms raw_two_map
#print axioms joint_raw_two_box
end D5AtlasRawLocalTwo

