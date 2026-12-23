import D6WeightedUpperRead
set_option linter.all false
namespace AtlasD6WeightedUpper
open Polynomial AdjoinRoot D6FormalActualPorts D6LiteralTapes D6PhysicalActualELiteral
open D6Tag1ProjectionClosure D6Tag1ActualCRT
open GammaActualUpperJoined GammaActualUpperFinalChain GammaActualUpperCRT GammaUpperProductionCore
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
noncomputable def weightedSameBankUpper (sg : K) (k : Nat) (φ : A→+*K) (d raw : Fin 364→A) (q : A)
    (eps : K) (D Y e : K[X]) (hD : D.Monic) (hD9 : D.natDegree=9) : ActualUpperResult K :=
  let g := upperG φ raw d q D Y
  let f := g^3-GammaActualUpperPE.Pe eps
  let hfd := actual_f_monic_bank g (actual_g_monic_bank φ raw d q D Y hD hD9) eps
  let hfm := hfd.monic
  let W := upperCorr φ raw d D Y
  let P := bankPoly φ d (alphaBank raw)
  let T := bankPoly φ d (alphaTailBank raw)
  let v0 := P-P%ₘ D+C (φ q)*T
  let e0 := T%ₘ D
  let Ef := (e+cubeHigh Y W (C (φ q)))%ₘ D
  let α := (mk f v0)^(k+1)
  let N := sg * slotDet D f Ef v0 e0
  let x := mk f (C eps+C 18*X)
  let G := mk f g
  let u : Fin f.natDegree→K := fun j=>value φ d (phiBank raw (Fin.cast hfd.natDegree_eq j))
  let H := obs f hfm α u 1
  let S := obs f hfm α u x
  let Wg := obs f hfm α u G
  let K3 := powerdiff f hfm α u G 2
  let K6 := powerdiff f hfm α u x 5
  ⟨N,H,S,3*H*Wg,(108*H^3*K3-K6)*((φ q)^9*sg)^(k+1)⟩
set_option maxHeartbeats 900000 in
theorem weighted_certified_same_bank_upper (sg : K) (k : Nat) (hs : sg^2=1) (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (eps : K) (he : eps^6=1) (D Y e : K[X]) (hD : D.Monic) (hD9 : D.natDegree=9)
    (h274 : d 274=ctrEta raw+ctrXi raw*q)
    (hY : (Y^3-GammaActualUpperPE.Pe eps)%ₘ D=C (φ q)*e) :
    let o := weightedSameBankUpper sg k φ d raw q eps D Y e hD hD9
    4*o.Z^3-o.S^6+o.H^6=o.N^(k+1)*o.E := by
  let g := upperG φ raw d q D Y
  let f := g^3-GammaActualUpperPE.Pe eps
  let hfd := actual_f_monic_bank g (actual_g_monic_bank φ raw d q D Y hD hD9) eps
  let W := upperCorr φ raw d D Y
  let P := bankPoly φ d (alphaBank raw)
  let T := bankPoly φ d (alphaTailBank raw)
  let u : Fin f.natDegree→K := fun j=>value φ d (phiBank raw (Fin.cast hfd.natDegree_eq j))
  have hG := upperG_hG φ raw d q D Y (hd 274) h274
  have I := actual_upper_from_lower_portal (ι:=Fin 1) g eps he
    (fun _=>D) (fun _=>Y) (fun _=>e) (fun _=>W) (fun _=>P) (fun _=>T)
    (fun _=>φ q) (fun _=>sg) (fun _=>k+1) (fun _=>hD) (fun _=>hD9) hfd.monic hfd.natDegree_eq
    (fun _=>alphaV0_degree φ d raw q D hD hD9) (fun _=>hY) (fun _=>hG) (fun _=>by simpa only [pow_two] using hs) u
  dsimp only at I
  simpa only [weightedSameBankUpper,Fin.prod_univ_one,one_pow,mul_one,one_mul,pow_one,g,W,P,T,u] using I
#print axioms weighted_certified_same_bank_upper
end AtlasD6WeightedUpper