import D5AtlasRawUniformS0
namespace D5AtlasRawS0IntegralModuli
open D5AtlasRawInitialActual D5AtlasRawAxes D5AtlasRawJointSeed D5AtlasRawCubicChain
open D5AtlasRawCenterContinuity D5AtlasRawLocalSevenBox D5AtlasRawPadicNear D5RayMove
variable {R:Type*}[CommRing R]
def first5 (P:Fin 5→R)(a:Fin 7→R):Fin 5→R:=
  let A:=Araw (a 0) (a 1) (a 2)
  let P0:=secant A P
  let Q:=rawFirst P0 (a 3) (a 4)
  let W:=secondW Q (a 5) (a 6)
  ![polar A P,rawD P0 (a 3) (a 4),Q 0+Q 2,D5AtlasRawCubicChain.D2 Q (a 5) (a 6),V W]
def all7 (P:Fin 5→R)(a:Fin 7→R)(z:Fin 8→R):Fin 7→R:=
  let W:=seedTwo P (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)
  ![first5 P a 0,first5 P a 1,first5 P a 2,first5 P a 3,first5 P a 4,
    z 2*z 4-z 5*z 1,z 6^2+U W*V W*z 7^2]
theorem first5_map {S:Type*}[CommRing S](f:R→+*S)(P:Fin 5→R)(a:Fin 7→R):
    (fun i=>f (first5 P a i))=first5 (fun i=>f (P i)) (fun i=>f (a i)):=by
  let A:=Araw (a 0) (a 1) (a 2)
  let P0:=secant A P
  let Q:=rawFirst P0 (a 3) (a 4)
  let W:=secondW Q (a 5) (a 6)
  have HA:(fun i=>f (A i))=Araw (f (a 0)) (f (a 1)) (f (a 2)):=A_map f _ _ _
  have HP0:(fun i=>f (P0 i))=secant (fun i=>f (A i)) (fun i=>f (P i)):=sec_map f A P
  have HQ:(fun i=>f (Q i))=rawFirst (fun i=>f (P0 i)) (f (a 3)) (f (a 4)):=raw_first_map f P0 _ _
  have HW:(fun i=>f (W i))=secondW (fun i=>f (Q i)) (f (a 5)) (f (a 6)):=D5RaySecondGlobalWitness.second_map f Q _ _
  rw [HA] at HP0
  rw [HP0] at HQ
  rw [HQ] at HW
  funext i
  fin_cases i
  · change f (polar A P)=_
    rw [polar_map,HA];rfl
  · change f (rawD P0 (a 3) (a 4))=_
    simp only [rawD,map_add,map_mul,map_pow,congrFun HP0];rfl
  · change f (Q 0+Q 2)=_
    rw [map_add,congrFun HQ 0,congrFun HQ 2];rfl
  · change f (D5AtlasRawCubicChain.D2 Q (a 5) (a 6))=_
    simp only [D5AtlasRawCubicChain.D2,map_add,map_mul,map_pow,congrFun HQ];rfl
  · change f (V W)=_
    simp only [V,map_add,congrFun HW];rfl
theorem all7_map {S:Type*}[CommRing S](f:R→+*S)(P:Fin 5→R)(a:Fin 7→R)(z:Fin 8→R):
    (fun i=>f (all7 P a z i))=all7 (fun i=>f (P i)) (fun i=>f (a i)) (fun i=>f (z i)):=by
  have H:=seed_two_map f P (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)
  funext i
  fin_cases i
  · exact congrFun (first5_map f P a) 0
  · exact congrFun (first5_map f P a) 1
  · exact congrFun (first5_map f P a) 2
  · exact congrFun (first5_map f P a) 3
  · exact congrFun (first5_map f P a) 4
  · simp [all7,map_sub,map_mul]
  · let W:=seedTwo P (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)
    let W':=seedTwo (fun i=>f (P i)) (f (a 0)) (f (a 1)) (f (a 2)) (f (a 3)) (f (a 4)) (f (a 5)) (f (a 6))
    change f (z 6^2+U W*V W*z 7^2)=f (z 6)^2+U W'*V W'*f (z 7)^2
    have HH:(fun i=>f (W i))=W':=H
    simp only [map_add,map_mul,map_pow,U,V,congrFun HH]
variable {p:ℕ}[Fact p.Prime]
local notation "KP" => ℚ_[p]
local notation "ZP" => ℤ_[p]
/-- The actual seven source quantities in the p-adic field are
exactly the same integral polynomial values in Z_p. -/
theorem physical_integral (P:Fin 5→ZP)(a:Fin 7→ZP)(z:Fin 8→ZP):
    let x:=liftInput (P,a)
    (∀ i:Fin 5,((all7 (R:=ZP) P a z i.castSucc.castSucc:ZP):KP)=fiveRaw x i)∧
    ((all7 P a z 5:ZP):KP)=deltaRaw (fun i=>(z i:KP))∧
    ((all7 P a z 6:ZP):KP)=mRaw (target x) (fun i=>(z i:KP)):=by
  have H:=all7_map (PadicInt.Coe.ringHom (p:=p)) P a z
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact congrFun H 0
    · exact congrFun H 1
    · exact congrFun H 2
    · exact congrFun H 3
    · exact congrFun H 4
  · exact congrFun H 5
  · exact congrFun H 6
#print axioms first5_map
#print axioms all7_map
#print axioms physical_integral
end D5AtlasRawS0IntegralModuli



