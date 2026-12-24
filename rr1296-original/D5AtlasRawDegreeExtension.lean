import D5AtlasRawDegreeEval
import D5PhaseBaseChange
namespace D5AtlasRawDegreeExtension
open MvPolynomial QuadraticAlgebra D5AtlasRawDegree D5PhasePolynomial D5SixNormBridge D5PhaseBaseChange
variable {K L:Type*}[Field K][Field L]
noncomputable def pm (f:K→+*L)(A:K):E A→+*E (f A) where
  toFun q:=⟨MvPolynomial.map f q.re,MvPolynomial.map f q.im⟩
  map_zero':=by ext <;> simp
  map_one':=by ext <;> simp
  map_add' p q:=by ext <;> simp [re_add,im_add,map_add]
  map_mul' p q:=by ext <;> simp [re_mul,im_mul,map_add,map_mul,map_neg]
theorem pm_const (f:K→+*L)(A a b:K):pm f A (ec A a b)=ec (f A) (f a) (f b):=by ext <;> simp [pm,ec]
theorem pm_star (f:K→+*L)(A:K)(q:E A):pm f A (star q)=star (pm f A q):=by ext <;> simp [pm,re_star,im_star]
theorem pm_input (f:K→+*L)(A:K): (fun i=>pm f A (ea A i))=ea (f A):=by
  funext i;fin_cases i <;> ext <;> simp [pm,ea]
theorem pm_mul (f:K→+*L)(d A:K)(p q:T A):
    (fun i=>pm f A (eMul d A p q i))=eMul (f d) (f A) (fun i=>pm f A (p i)) (fun i=>pm f A (q i)):=by
  funext i;fin_cases i <;> simp [eMul,map_mul,map_add,pm_const]
theorem pm_adj (f:K→+*L)(d A:K)(p:T A):
    (fun i=>pm f A (eAdj d A p i))=eAdj (f d) (f A) (fun i=>pm f A (p i)):=by
  funext i;fin_cases i <;> simp [eAdj,map_mul,map_sub,pm_const]
theorem pm_norm (f:K→+*L)(d A:K)(p:T A):
    pm f A (eNorm d A p)=eNorm (f d) (f A) (fun i=>pm f A (p i)):=by
  simp [eNorm,map_mul,map_add,map_sub,pm_const,map_ofNat]
theorem pm_wp (f:K→+*L)(d A:K)(w:D5PhasePolynomial.Tri A)(eta:Q A):
    (fun i=>pm f A (wP d A w eta i))=wP (f d) (f A) (Tmap f A w) (Qmap f A eta):=by
  have hA:(fun i=>pm f A (star (ea A i)))=fun i=>star (ea (f A) i):=by
    funext i;rw [pm_star,congrFun (pm_input f A) i]
  have hW:(fun i=>pm f A (ec A (w i).re (w i).im))=fun i=>ec (f A) (Tmap f A w i).re (Tmap f A w i).im:=by
    funext i;rw [pm_const];rfl
  have hEta:pm f A (ec A eta.re eta.im)=ec (f A) (Qmap f A eta).re (Qmap f A eta).im:=by rw [pm_const];rfl
  have H:=pm_mul f d A (eMul d A (fun i=>ec A (w i).re (w i).im) (ea A)) (eAdj d A (fun i=>star (ea A i)))
  have Hinner:=pm_mul f d A (fun i=>ec A (w i).re (w i).im) (ea A)
  rw [hW,pm_input] at Hinner
  rw [Hinner,pm_adj,hA] at H
  funext i
  simp only [wP,map_mul,pm_star,hEta,congrFun H i]
theorem pm_lp (f:K→+*L)(d A:K)(eta:Q A):pm f A (lP d A eta)=lP (f d) (f A) (Qmap f A eta):=by
  rw [lP,pm_star,map_mul,pm_const,pm_norm,pm_input,lP]
  rfl
theorem map_e (f:K→+*L)(d A:K)(w:D5PhasePolynomial.Tri A)(eta:Q A):
    MvPolynomial.map f (eP d A w eta)=eP (f d) (f A) (Tmap f A w) (Qmap f A eta):=by
  change (pm f A (wP d A w eta 2)).re=_
  rw [congrFun (pm_wp f d A w eta) 2]
  rfl
theorem map_m (f:K→+*L)(d A:K)(eta:Q A):
    MvPolynomial.map f (mP d A eta)=mP (f d) (f A) (Qmap f A eta):=by
  simp only [mP,map_add,map_pow,map_mul,map_C]
  change (pm f A (lP d A eta)).re^2+C (f A)*(pm f A (lP d A eta)).im^2=_
  rw [pm_lp]
#print axioms map_e
#print axioms map_m
end D5AtlasRawDegreeExtension

