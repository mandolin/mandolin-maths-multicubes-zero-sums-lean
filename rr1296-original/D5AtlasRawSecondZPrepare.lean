import D5AtlasRawSecondPrepare
import D5AtlasRawSecondZGuard
namespace D5AtlasRawSecondZPrepare
open D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawFirstPrepare D5AtlasRawEarlyReady
open D5AtlasRawFirstSelected D5AtlasRawSecondOutside D5AtlasRawSecondLocalStrong D5AtlasRawSecondBoxesInt
open D5AtlasRawSecondGlobal D5AtlasRawSecondPrepare D5AtlasRawSecondZGuard D5RaySecondGuardSelect D5RaySecondSelectedOutside D5RaySelectionInterface
open D5RayMove D5RaySecondAvoid
/-- Build one second raw center from actual first-selected Q's
    same-target local interfaces, early axis, char0 guards and
    prescribed small-prime boxes. Explicit deep ray law. -/
theorem prepareZ (law:FiveRaySelectionLaw)(Q:Fin 5→ℤ)(early:ℤ)(S0 S1:Finset ℕ)
    (e0 es:ℕ→ℕ)(ars krs:ℕ→ℤ)
    (hS0:∀ p∈S0,p.Prime)(hLarge:∀ p:ℕ,p.Prime→p∉S0→1009<p)
    (hC:cube Q=0)(hE:early≠0)
    (hGuard:Q 0+Q 2≠0∧Q 1+Q 3≠0∧Q 1+Q 4≠0∧
      (Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0∧Q 1+Q 4-Q 3≠0)
    (hZQ:Q 4≠0)
    (he0:∀ p:ℕ,p.Prime→p∣early.natAbs→1≤e0 p)
    (hAxis:∀ p:ℕ,∀ hp:p.Prime,p∉S0→p∣early.natAbs→
      letI:Fact p.Prime:=⟨hp⟩
      let q:Fin 5→ZMod p:=fun i=>(Q i:ZMod p)
      q 0+q 2≠0∧q 1+q 3≠0∧(X (swap13 q)≠0∨Y (swap13 q)≠0∨Z (swap13 q)≠0))
    (hB:∀ p:ℕ,∀ hp:p.Prime,p∉S0→
      letI:Fact p.Prime:=⟨hp⟩
      let q:Fin 5→ZMod p:=fun i=>(Q i:ZMod p)
      q 0+q 2=0→q 1+q 3≠0∧D5RayToOrdered.RaySquare (-4/3:ZMod p) (q 4/(q 1+q 3)))
    (hA:∀ p:ℕ,∀ hp:p.Prime,p∉S0→
      letI:Fact p.Prime:=⟨hp⟩
      let q:Fin 5→ZMod p:=fun i=>(Q i:ZMod p)
      q 0+q 2≠0→q 1+q 3≠0∨q 0-q 2≠0):
    ∃ out:Prepared Q early S0 S1 e0 es ars krs,Z (secondW Q out.a out.k)≠0:=by
  obtain ⟨hBQ,hAQ,hv,hK,hExtra⟩:=hGuard
  obtain ⟨e,ar,kr,hS,hEarly,hBbox,hbox⟩:=second_boxes Q early S0 e0 es ars krs he0 hLarge hC hAxis hB hA
  let R:Fin 5→ℚ:=fun i=>(Q i:ℚ)
  have hB':R 0+R 2≠0:=by dsimp [R];exact_mod_cast hBQ
  have hA':R 1+R 3≠0:=by dsimp [R];exact_mod_cast hAQ
  have hv':R 1+R 4≠0:=by dsimp [R];exact_mod_cast hv
  have hK':(R 0+R 2)*(R 0-R 2)^2+(R 1+R 4)*(R 1-R 4)^2≠0:=by dsimp [R];exact_mod_cast hK
  have hZQ':R 4≠0:=by dsimp [R];exact_mod_cast hZQ
  obtain ⟨bad,hbad⟩:=finite_bad_ratios_with_Z R hB' hA' hv' hK' hZQ'
  obtain ⟨a,k,ha,hG,hab,hSmall,hEarly',hBbox',S2,hS0',hS1',hInc,hin,hAt⟩:=
    select law Q early S0 S1 hS0 hLarge hC hBQ hAQ hv hK hExtra hE es ars krs e0 e ar kr hS hEarly hBbox hbox bad
  obtain ⟨hD,hV,hSum,hN,hZ⟩:=hbad (a:ℚ) (k:ℚ) (by exact_mod_cast ha) hab
  let W:=secondW Q a k
  let WR:=secondW R (a:ℚ) (k:ℚ)
  have EQ:(fun i=>(W i:ℚ))=WR:=D5RaySecondGlobalWitness.second_map (Int.castRingHom ℚ) Q a k
  change finalV WR≠0 at hV
  change finalU WR+finalV WR≠0 at hSum
  change finalNormGuard WR≠0 at hN
  have hDi:D2 Q a k≠0:=by unfold D2;dsimp [R] at hD;exact_mod_cast hD
  have hU':U W≠0:=by
    change secondW Q a k 0+secondW Q a k 2≠0
    rw [(second_actual_UV Q a k).1]
    exact mul_ne_zero hBQ hDi
  refine ⟨⟨a,k,S2,hSmall,hEarly',hBbox',hInc,hin,hAt,hDi,hU',?_,?_,?_⟩,?_⟩
  · intro E;apply hV;unfold finalV;rw [←congrFun EQ 1,←congrFun EQ 3,←Int.cast_add]
    exact_mod_cast E
  · intro E;apply hSum;unfold finalU finalV
    rw [←congrFun EQ 0,←congrFun EQ 1,←congrFun EQ 2,←congrFun EQ 3,←Int.cast_add,←Int.cast_add,←Int.cast_add]
    exact_mod_cast E
  · intro E;apply hN;unfold finalNormGuard finalU finalV
    rw [←congrFun EQ 0,←congrFun EQ 1,←congrFun EQ 2,←congrFun EQ 3,←congrFun EQ 4]
    exact_mod_cast E
  · change Z W≠0
    intro E;change W 4=0 at E;change WR 4≠0 at hZ;apply hZ;rw [←congrFun EQ 4]
    exact_mod_cast E
#print axioms prepareZ
end D5AtlasRawSecondZPrepare


