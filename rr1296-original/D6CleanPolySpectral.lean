import D6CleanProductionSpectrum
import D6CleanRingMaps
import Mathlib.Algebra.MvPolynomial.Eval
namespace AtlasD6GenericStart
noncomputable section
open MvPolynomial AtlasRaw137 AtlasSixBridge AtlasD6RingMap D6Tag1DnormActual
abbrev P := MvPolynomial (Fin 137) ℚ
def vX (a:Fin 137→P):Fin 6→P := fun i=> a (xIdx i)*C (1/12:ℚ)
def vPhi (a:Fin 137→P):Fin 6→P := fun i=>a (phiIdx i)
def vBlock (a:Fin 137→P)(j:Fin 4)(i:Fin 7):P := a (blockIdx j i)
def vA (a:Fin 137→P)(j:Fin 16)(i:Fin 6):P := a (aIdx j i)*C (1/(DA:ℚ))
def vEll (a:Fin 137→P):P := a ellIdx*C (1/(DL:ℚ))
def vFact (a:Fin 137→P)(r:P)(j:Fin 4):P×P×P :=
 let t:=vBlock a j 0
 let n:=vBlock a j 1
 let p:=vBlock a j 2
 let y:=vBlock a j 3
 let z:=vBlock a j 4
 let l:=vBlock a j 5
 let N:=vBlock a j 6
 let k:P:=if j=3 then 4 else 16
 let dlt:=t^2+r*n
 let A:=l^3+k*N^3
 let B:=3*r*(p*l^2+k*z*N^2)
 let c:=3*r^2*dlt*(l*p^2+k*N*z^2)-y^2*N
 let d1:=r^2*dlt*(p^3+k*z^3)-y^2*z
 (c,dlt*B*d1,A*dlt*r*d1*d1)
noncomputable def pPair (a:Fin 137→P)(r:P)(n:Nat):P×P :=
 AtlasPolynomialLift.newt (fun i=>C ((i:ℚ)⁻¹)) r
 (AtlasPolynomialLift.tr4 r (fun j=>(vFact a r j).1) (fun j=>(vFact a r j).2.1) (fun j=>(vFact a r j).2.2)) n
noncomputable def pE (a:Fin 137→P)(r:P)(j:Fin 82):P :=
 (pPair a r j.val).1+r*(pPair a r j.val).2
noncomputable def pEp (a:Fin 137→P)(r:P)(j:Fin 82):P := (pPair a r j.val).2
def readEval (v:Fin 137→ℤ):P→+*ℚ := eval (fun i=>(v i:ℚ))
def vars (i:Fin 137):P := X i
lemma vFact_eval (v:Fin 137→ℤ)(r:P)(j:Fin 4):
 (readEval v (vFact vars r j).1,readEval v (vFact vars r j).2.1,readEval v (vFact vars r j).2.2)=
 actualFact v (readEval v r) j := by
 unfold vFact actualFact vBlock vars readBlock readEval
 split_ifs <;> simp [map_ofNat]
lemma pair_eval (v:Fin 137→ℤ)(r:P)(i:Nat):
 AtlasPolynomialLift.pair (readEval v) (pPair vars r i)=AtlasSpectral.newton (readEval v r)
 (AtlasSpectral.tr4 (readEval v r) (fun j=>(actualFact v (readEval v r) j).1)
 (fun j=>(actualFact v (readEval v r) j).2.1) (fun j=>(actualFact v (readEval v r) j).2.2)) i := by
 unfold pPair
 rw [AtlasPolynomialLift.physical_pair_map _ _ (fun n=>by simp [readEval])]
 have h1 (j:Fin 4):readEval v (vFact vars r j).1=(actualFact v (readEval v r) j).1:=congrArg Prod.fst (vFact_eval v r j)
 have h2 (j:Fin 4):readEval v (vFact vars r j).2.1=(actualFact v (readEval v r) j).2.1:=congrArg (fun z=>z.2.1) (vFact_eval v r j)
 have h3 (j:Fin 4):readEval v (vFact vars r j).2.2=(actualFact v (readEval v r) j).2.2:=congrArg (fun z=>z.2.2) (vFact_eval v r j)
 simp [Function.comp_def,h1,h2,h3]
lemma pE_eval (v:Fin 137→ℤ)(r:P)(j:Fin 82):
 readEval v (pE vars r j)=srcE v (readEval v r) j := by
 unfold pE srcE AtlasSpectral.actualE AtlasSpectral.tot
 rw [map_add,map_mul]
 have h:=pair_eval v r j.val
 exact congrArg (fun z=>z.1+readEval v r*z.2) h
lemma pEp_eval (v:Fin 137→ℤ)(r:P)(j:Fin 82):
 readEval v (pEp vars r j)=srcEp v (readEval v r) j := by
 exact congrArg Prod.snd (pair_eval v r j.val)
#print axioms pE_eval
#print axioms pEp_eval
end
end AtlasD6GenericStart
namespace AtlasD6StartMap
open AtlasD6RingMap
variable {R S:Type*}[CommRing R][Nontrivial R][CommRing S][Nontrivial S]
lemma rho_map (φ:R→+*S)(x:Fin 6→R):
 φ (AtlasSix.rOf x)=AtlasSix.rOf (vecMap φ x) := by
 have h2:φ (2:R)=(2:S):=map_natCast φ 2
 have h4:φ (4:R)=(4:S):=map_natCast φ 4
 simp [AtlasSix.rOf,AtlasSix.norm,AtlasSix.w0,AtlasSix.wi,AtlasSix.cof0,AtlasSix.cof1,AtlasSix.cof2,AtlasSix.cofi0,AtlasSix.cofi1,AtlasSix.cofi2,vecMap,h2,h4]
lemma bar_map (φ:R→+*S)(x:Fin 6→R):
 vecMap φ (AtlasSix.barOf x)=AtlasSix.barOf (vecMap φ x) := by
 have h2:φ (2:R)=(2:S):=map_natCast φ 2
 have h4:φ (4:R)=(4:S):=map_natCast φ 4
 funext i;fin_cases i <;> simp [AtlasSix.barOf,AtlasSix.bar,AtlasSix.w0,AtlasSix.wi,AtlasSix.cof0,AtlasSix.cof1,AtlasSix.cof2,AtlasSix.cofi0,AtlasSix.cofi1,AtlasSix.cofi2,vecMap,h2,h4]
lemma dot_map (φ:R→+*S)(x y:Fin 6→R):
 φ (AtlasSix.dot6 x y)=AtlasSix.dot6 (vecMap φ x) (vecMap φ y) := by
 simp [AtlasSix.dot6,vecMap]
lemma gamma_map (φ:R→+*S)(x p:Fin 6→R):
 φ (AtlasSix.gammaOf x p)=AtlasSix.gammaOf (vecMap φ x) (vecMap φ p) := by
 rw [AtlasSix.gammaOf,dot_map,bar_map];rfl
lemma rhoOf_map (φ:R→+*S)(x p z:Fin 6→R):
 φ (AtlasSix.rhoOf x p z)=AtlasSix.rhoOf (vecMap φ x) (vecMap φ p) (vecMap φ z) := by
 rw [AtlasSix.rhoOf,dot_map,vec_mul,bar_map];rfl
lemma smul_map (φ:R→+*S)(r:R)(x:Fin 6→R):
 vecMap φ (r•x)=φ r•vecMap φ x := by funext i;simp [vecMap,Pi.smul_apply,smul_eq_mul]
lemma dev_map (φ:R→+*S)(A:Fin 16→Fin 6→R)(τ:Fin 16→R):
 vecMap φ (AtlasSix.dev A τ)=AtlasSix.dev (fun i=>vecMap φ (A i)) (φ∘τ) := by
 funext i;simp [AtlasSix.dev,vecMap]
lemma mkZ_map (φ:R→+*S)(A:Fin 16→Fin 6→R)(τ:Fin 16→R)(e:R):
 vecMap φ (AtlasSix.mkZ A τ e)=AtlasSix.mkZ (fun i=>vecMap φ (A i)) (φ∘τ) (φ e) := by
 unfold AtlasSix.mkZ
 rw [vec_add,vec_one,smul_map,dev_map]
lemma mkC_map (φ:R→+*S)(x p z:Fin 6→R)(l:R):
 φ (AtlasSix.mkC x p z l)=AtlasSix.mkC (vecMap φ x) (vecMap φ p) (vecMap φ z) (φ l) := by
 simp [AtlasSix.mkC,gamma_map,rhoOf_map,rho_map]
lemma matOf_map (φ:R→+*S)(x:Fin 6→R):
 (AtlasSix.matOf x).map φ=AtlasSix.matOf (vecMap φ x) := by
 have h2:φ (2:R)=(2:S):=map_natCast φ 2
 ext i j
 fin_cases i <;> fin_cases j <;> simp [AtlasSix.matOf,AtlasSix.mat,vecMap,Matrix.map_apply,h2]
lemma actualJ_map (φ:R→+*S)(x p z:Fin 6→R):
 vecMap φ (AtlasSix.actualJ x p z)=AtlasSix.actualJ (vecMap φ x) (vecMap φ p) (vecMap φ z) := by
 funext j
 simp only [vecMap,AtlasSix.actualJ,AtlasJacobi.productionJ,map_sum,map_mul,map_pow,map_neg,map_one]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro m _
 rw [RingHom.map_det]
 have H:((AtlasSix.matOf x).submatrix (Fin.succ ∘ m.succAbove) (j.succAbove ∘ i.succAbove)).map φ=
  (AtlasSix.matOf (vecMap φ x)).submatrix (Fin.succ ∘ m.succAbove) (j.succAbove ∘ i.succAbove) := by
   ext a b
   exact congrFun (congrFun (matOf_map φ x) ((Fin.succ ∘ m.succAbove) a)) ((j.succAbove ∘ i.succAbove) b)
 change _ * (φ.mapMatrix _).det = _
 rw [show φ.mapMatrix ((AtlasSix.matOf x).submatrix (Fin.succ ∘ m.succAbove) (j.succAbove ∘ i.succAbove)) = _ from H]
 split_ifs <;> simp
lemma H0_map (φ:R→+*S)(x p z:Fin 6→R)(l c:R)(Ut:Fin 16→Fin 6→R)(τ:Fin 16→R):
 vecMap φ (AtlasSix.mkH0 x p z l c Ut τ)=AtlasSix.mkH0 (vecMap φ x) (vecMap φ p) (vecMap φ z) (φ l) (φ c) (fun i=>vecMap φ (Ut i)) (φ∘τ) := by
 simp [AtlasSix.mkH0,vec_add,smul_map,vec_mul,bar_map,actualJ_map,dev_map]
#print axioms actualJ_map
#print axioms H0_map
end AtlasD6StartMap
namespace AtlasD6StartMap
open AtlasD6RingMap
variable {R S:Type*}[CommRing R][Nontrivial R][CommRing S][Nontrivial S]
def tapeMap (φ:R→+*S)(A:Fin 16→Fin 6→R):Fin 16→Fin 6→S := fun i=>vecMap φ (A i)
lemma dmul_map (φ:R→+*S)(d:Nat→R)(A B:Fin 16→Fin 6→R):
 tapeMap φ (AtlasXorPower.dmul AtlasSix.mul d A B) =
 AtlasXorPower.dmul AtlasSix.mul (φ∘d) (tapeMap φ A) (tapeMap φ B) := by
 funext i k
 simp only [tapeMap,vecMap,AtlasXorPower.dmul,map_sum]
 apply Finset.sum_congr rfl
 intro a _
 apply Finset.sum_congr rfl
 intro b _
 split_ifs
 · rw [map_mul]
   have H:=congrFun (vec_mul φ (A a) (B b)) k
   exact congrArg (fun t=>φ (d (a.val &&& b.val))*t) H
 · simp
lemma unitTape_map (φ:R→+*S):
 tapeMap φ (AtlasXorPower.unitTape:Fin 16→Fin 6→R)=AtlasXorPower.unitTape := by
 funext i
 simp only [tapeMap,AtlasXorPower.unitTape]
 split_ifs
 · exact vec_one φ
 · exact vec_zero φ
lemma powerTape_map (φ:R→+*S)(d:Nat→R)(A:Fin 16→Fin 6→R)(n:Nat):
 tapeMap φ (AtlasXorPower.powerTape AtlasSix.mul d A n)=
 AtlasXorPower.powerTape AtlasSix.mul (φ∘d) (tapeMap φ A) n := by
 induction n with
 | zero=>exact unitTape_map φ
 | succ n ih=>rw [AtlasXorPower.powerTape,AtlasXorPower.powerTape,dmul_map,ih]
lemma eval_map (φ:R→+*S)(e:Fin 82→R)(c:R)(p:Fin 82→Fin 16→Fin 6→R):
 tapeMap φ (AtlasStartupEval.ev e c p)=AtlasStartupEval.ev (φ∘e) (φ c) (fun i=>tapeMap φ (p i)) := by
 funext j k
 simp [tapeMap,vecMap,AtlasStartupEval.ev]
#print axioms powerTape_map
#print axioms eval_map
end AtlasD6StartMap
