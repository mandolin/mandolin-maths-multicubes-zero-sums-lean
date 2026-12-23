
import D6ActualLowerJoined
import D6ActualUpper
namespace GammaActualLowerUpperAssembly
open Polynomial AdjoinRoot GammaActualActiveFloor GammaActualLowerPortalJoined
open GammaActualUpperJoined GammaActualUpperFinalChain GammaActualUpperCRT
open GammaUpperProductionCore
variable {K : Type*} [CommRing K] [Nontrivial K]
structure Chart (K : Type*) [CommRing K] where
  A : K[X]
  B : K[X]
  Cc : K[X]
  start : State K
  active : List (Active K)
  cfg : Controls K
noncomputable def Chart.out (a : Chart K) :=
  activeFold GammaActualLowerTerminal.P a.A a.B a.Cc a.active a.start
noncomputable def Chart.D (a : Chart K) := DD a.out a.cfg
noncomputable def Chart.y (a : Chart K) := Y a.A a.B a.Cc a.out a.cfg
noncomputable def Chart.E (a : Chart K) := Eout a.A a.B a.Cc a.out a.cfg
def Chart.ok (a : Chart K) : Prop :=
  norm3 GammaActualLowerTerminal.P a.A a.B a.Cc = a.start.H*a.start.G+C a.cfg.q*a.start.err ∧
  legal GammaActualLowerTerminal.P a.A a.B a.Cc a.cfg.q a.start a.active ∧
  a.cfg.a*a.cfg.ell=1+a.cfg.q*a.cfg.t ∧
  6*a.cfg.h=1+a.cfg.q*a.cfg.tau ∧
  a.cfg.eps^6=1 ∧
  (a.cfg.inv*(a.B^2-a.A*a.Cc))%ₘ actualD0 a.out a.cfg =
    (1+C a.cfg.q*a.cfg.ei)%ₘ actualD0 a.out a.cfg ∧
  (actualD0 a.out a.cfg).Monic ∧ (Df a.out a.cfg).Monic ∧ a.D.Monic
theorem actual_Pe_eq (eps : K) :
    GammaActualLowerTerminal.Pe eps=GammaActualUpperPE.Pe eps := by
  simp only [GammaActualLowerTerminal.Pe,GammaActualUpperPE.Pe,map_pow,map_mul,map_ofNat]
theorem Chart.lower_exact (a : Chart K) (h : a.ok) :
    (a.y^3-GammaActualUpperPE.Pe a.cfg.eps)%ₘ a.D=C a.cfg.q*a.E := by
  obtain ⟨h0,hL,ha,hh,he,hi,h0m,h1m,h2m⟩ := h
  rw [←actual_Pe_eq]
  exact actual_full_lower_portal a.A a.B a.Cc a.start a.active a.cfg h0 hL ha hh he hi h0m h1m h2m

theorem actual_Gamma_lower_upper {ι : Type*} [Fintype ι]
    (charts : ι→Chart K) (hcharts : ∀i,(charts i).ok)
    (g : K[X]) (eps : K) (heps : eps^6=1) (hSync : ∀i,(charts i).cfg.eps=eps)
    (W p tail : ι→K[X]) (sg : ι→K) (wt : ι→ℕ)
    (hDd : ∀i,(charts i).D.natDegree=9)
    (hf : (g^3-GammaActualUpperPE.Pe eps).Monic)
    (hfd : (g^3-GammaActualUpperPE.Pe eps).natDegree=33)
    (hv0 : ∀i,(p i-p i %ₘ (charts i).D+C (charts i).cfg.q*tail i).natDegree<33)
    (hG : ∀i,mk (charts i).D g=mk (charts i).D (charts i).y+of (charts i).D (charts i).cfg.q*mk (charts i).D (W i))
    (hs : ∀i,sg i*sg i=1)
    (phi : Fin ((g^3-GammaActualUpperPE.Pe eps).natDegree)→K) :
    let f := g^3-GammaActualUpperPE.Pe eps
    let v0 := fun i => p i-p i%ₘ (charts i).D+C (charts i).cfg.q*tail i
    let e0 := fun i => tail i %ₘ (charts i).D
    let Ef := fun i => ((charts i).E+cubeHigh (charts i).y (W i) (C (charts i).cfg.q))%ₘ (charts i).D
    let α := ∏ i,(mk f (v0 i))^wt i
    let B := ∏ i,(((charts i).cfg.q)^9*sg i)^wt i
    let n := ∏ i,(sg i*slotDet (charts i).D f (Ef i) (v0 i) (e0 i))^wt i
    let x := mk f (C eps+C 18*X)
    let G := mk f g
    let H := obs f hf α phi 1
    let S := obs f hf α phi x
    let Wg := obs f hf α phi G
    let K3 := powerdiff f hf α phi G 2
    let K6 := powerdiff f hf α phi x 5
    4*(3*H*Wg)^3-S^6+H^6=n*((108*H^3*K3-K6)*B) := by
  dsimp only
  exact actual_upper_from_lower_portal g eps heps (fun i=>(charts i).D) (fun i=>(charts i).y) (fun i=>(charts i).E)
    W p tail (fun i=>(charts i).cfg.q) sg wt (fun i=> (hcharts i).2.2.2.2.2.2.2.2)
    hDd hf hfd hv0 (fun i=>by simpa only [hSync i] using (charts i).lower_exact (hcharts i)) hG hs phi
#print axioms GammaActualLowerUpperAssembly.actual_Gamma_lower_upper
end GammaActualLowerUpperAssembly