import D5AtlasRawSameTarget
namespace D5AtlasRawFirstOfSeed
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawFirstD0 D5AtlasRawSameTarget D5RaySelectionInterface
theorem first_of_seed (law:FiveRaySelectionLaw)(P:Fin 5→ℤ)(c r w:ℤ)(S0:Finset ℕ)
    (es1:ℕ→ℕ)(ars1 brs1:ℕ→ℤ)
    (hC:cube P=0)(hD0:d0 P c r w≠0)
    (hS0:∀ p∈S0,p.Prime)(hLarge:∀ p:ℕ,p.Prime→p∉S0→1009<p)
    (hGuard:let P0:=sec P c r w
      P0 0+P0 1≠0∧P0 2+P0 3≠0∧P0 0+P0 1+P0 2+P0 3≠0∧P0 1+P0 2≠0∧
      (P0 0+P0 1)*(P0 0-P0 1)^2+(P0 2+P0 3)*(P0 2-P0 3)^2≠0)
    (hSeed:∀ p:ℕ,∀ hp:p.Prime,p∉S0→p∣(d0 P c r w).natAbs→
      letI:Fact p.Prime:=⟨hp⟩
      ((polar P (Araw c r w):ℤ):ZMod p)≠0∧(c:ZMod p)≠0∧(r:ZMod p)≠0∧
      Araw (c:ZMod p) (r:ZMod p) (w:ZMod p) 0+Araw (c:ZMod p) (r:ZMod p) (w:ZMod p) 1≠0)
    (hInitial:∀ p:ℕ,∀ hp:p.Prime,p∉S0→¬p∣(d0 P c r w).natAbs→
      letI:Fact p.Prime:=⟨hp⟩
      let P0:=sec P c r w
      let x:ZMod p:=P0 0
      let y:ZMod p:=P0 1
      let w0:ZMod p:=P0 2
      let l:ZMod p:=P0 3
      (x+y≠0∨w0+l≠0)∧
      ((x+y)*(y+w0)≠0∨(x+y)*(x-y)+(w0+l)*(w0-l)≠0∨(w0+l)*(x+l)≠0)∧
      ((x+y)*(x-y)≠0∨(w0+l)*(w0-l)≠0)):
    Nonempty (D5AtlasRawFirstPrepare.Prepared (sec P c r w) (d0 P c r w) S0
      (exactExp (d0 P c r w)) es1 ars1 brs1):=by
  let P0:=sec P c r w
  obtain ⟨hu,hv,hs,hyw,hK⟩:=hGuard
  have hAxis (p:ℕ)(hp:p.Prime)(h0:p∉S0)(hd:p∣(d0 P c r w).natAbs):
      letI:Fact p.Prime:=⟨hp⟩
      let q:Fin 5→ZMod p:=fun i=>(P0 i:ZMod p)
      rawD q 1 0≠0∧rawFirst q 1 0 0+rawFirst q 1 0 2≠0∧rawFirst q 1 0 1+rawFirst q 1 0 3≠0:=by
    letI:Fact p.Prime:=⟨hp⟩
    let f:ℤ→+*ZMod p:=Int.castRingHom _
    let q:Fin 5→ZMod p:=fun i=>(P0 i:ZMod p)
    have HD:(d0 P c r w:ZMod p)=0:=(cast_dvd _).mp hd
    have HP:∀ i,q i= -f (polar P (Araw c r w))*Araw (f c) (f r) (f w) i:=d0_axis_map f P c r w HD
    obtain ⟨hq,hc,hr,hA⟩:=hSeed p hp h0 hd
    have h12:(12:ZMod p)≠0:=by
      intro E
      have H:p∣12:=(ZMod.natCast_eq_zero_iff 12 p).1 (by exact_mod_cast E)
      have HH:=Nat.le_of_dvd (by decide:0<12) H
      have :=hLarge p hp h0
      omega
    obtain ⟨hD,hB,hA'⟩:=d0_first_units_from_initial q (f (polar P (Araw c r w))) (f c) (f r) (f w)
      HP (isUnit_iff_ne_zero.mpr hq) (isUnit_iff_ne_zero.mpr hA) (isUnit_iff_ne_zero.mpr hc) (isUnit_iff_ne_zero.mpr hr) (isUnit_iff_ne_zero.mpr h12)
    exact ⟨isUnit_iff_ne_zero.mp hD,isUnit_iff_ne_zero.mp hB,isUnit_iff_ne_zero.mp hA'⟩
  exact D5AtlasRawFirstPrepare.prepare law P0 (d0 P c r w) S0 (exactExp (d0 P c r w)) es1 ars1 brs1 hS0 hLarge
    (seed_secant_cubic P c r w hC) hD0 hu hv hs hyw hK (exactExp_pos _ hD0) hAxis hInitial
#print axioms first_of_seed
end D5AtlasRawFirstOfSeed

