import D6WeightedSamePhysical
set_option linter.all false
namespace AtlasD6WeightedUpper
open D6PhysicalActualELiteral AtlasD6PhaseUpper GammaActualUpperCRT GammaUpperProductionCore Polynomial D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT D6Tag1InputBridge
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
local notation "RPT" => GammaActualRawAST.Port (Fin 364) A
def weightedClear (d : Fin 364→A) (N H S Z E : RPT) (w : Nat) :=
  GammaActualRawAST.clearData d (fun _ : Fin 1 => N) (fun _=>w) H S Z E
theorem weightedClear_eq (d : Fin 364→A) (N H S Z E : RPT) (w : Nat) :
  weightedClear d N H S Z E w = tag1Clear d (GammaActualRawAST.ppow N w) H S Z E := by
  simp [weightedClear,tag1Clear,GammaActualRawAST.clearData,GammaActualRawAST.ppow]
theorem weightedClearNormal (φ : A→+*K) (hi : Function.Injective φ) (d raw : Fin 364→A)
  (hd : ∀i,φ (d i)≠0) (N H S Z E : RPT) (w : Nat)
  (h : 4*value φ d (adopt Z)^3-value φ d (adopt S)^6+value φ d (adopt H)^6=
      value φ d (adopt N)^w*value φ d (adopt E)) :
  let o := tag1Normal raw (weightedClear d N H S Z E w)
  o.1=N.num^w ∧ 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2 := by
  rw [weightedClear_eq]
  apply sameTag1ClearNormal φ hi d raw hd
  change 4*value φ d (adopt Z)^3-value φ d (adopt S)^6+value φ d (adopt H)^6=
      value φ d (pPow (adopt N) w)*value φ d (adopt E)
  rw [value_pow]
  exact h
theorem weightedUpperClearSameChart (negate sg : Bool) (k : Nat)
  (φ : A→+*K) (hi : Function.Injective φ) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
  (q : A) (D : Fin 10→PT) (Y E : Fin 9→PT)
  (hD : (bankPoly φ d D).Monic) (hD9 : (bankPoly φ d D).natDegree=9)
  (h274 : d 274=ctrEta raw+ctrXi raw*q)
  (hY : ((bankPoly φ d Y)^3-GammaActualUpperPE.Pe (intPhase negate:K))%ₘ(bankPoly φ d D)=C (φ q)*bankPoly φ d E) :
    let P := weightPhysicalSameChartUpper negate sg k φ d raw hd q D Y E hD hD9
    let o := tag1Normal raw (weightedClear d (readUnaltered P.N) (readUnaltered P.H)
      (readUnaltered P.S) (readUnaltered P.Z) (readUnaltered P.E) (k+1))
    o.1=P.N.num^(k+1) ∧ 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2 := by
  let P := weightPhysicalSameChartUpper negate sg k φ d raw hd q D Y E hD hD9
  have he:(intPhase negate:K)^6=1:=by cases negate <;> norm_num [intPhase]
  have hs:(if sg then (-1:K) else 1)^2=1:=by cases sg <;> norm_num
  have hb := weighted_certified_same_bank_upper (if sg then (-1:K) else 1) k hs φ d raw hd q
     (intPhase negate:K) he _ _ _ hD hD9 h274 hY
  dsimp only at hb
  rw [←weightPhysicalSameChartUpper_reads negate sg k φ d raw hd q D Y E hD hD9] at hb
  exact weightedClearNormal φ hi d raw hd _ _ _ _ _ (k+1) hb
#print axioms weightedUpperClearSameChart
end AtlasD6WeightedUpper