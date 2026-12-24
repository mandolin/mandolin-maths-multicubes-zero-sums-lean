import D5AtlasRawMinorDirection
namespace D5AtlasRawIntegralPolys
open MvPolynomial QuadraticAlgebra
noncomputable section
variable {R:Type}[CommRing R]
abbrev PZ (R:Type)[CommRing R]:=MvPolynomial (Fin 6) R
abbrev E (A:R):=QuadraticAlgebra (PZ R) (-C A) 0
abbrev T (A:R):=Fin 3→E A
def ec (A:R)(a b:R):E A:=⟨C a,C b⟩
def ea (A:R):T A:=![⟨X 0,X 3⟩,⟨X 1,X 4⟩,⟨X 2,X 5⟩]
def eMul (d A:R)(x y:T A):T A:=
  let D:=ec A d 0
  ![x 0*y 0+D*(x 1*y 2+x 2*y 1),x 0*y 1+x 1*y 0+D*x 2*y 2,x 0*y 2+x 1*y 1+x 2*y 0]
def eAdj (d A:R)(x:T A):T A:=
  let D:=ec A d 0
  ![x 0*x 0-D*x 1*x 2,D*(x 2*x 2)-x 0*x 1,x 1*x 1-x 0*x 2]
def eNorm (d A:R)(x:T A):E A:=
  let D:=ec A d 0
  x 0*x 0*x 0+D*(x 1*x 1*x 1)+D*D*(x 2*x 2*x 2)-ec A 3 0*D*x 0*x 1*x 2
/-- General coefficient-ring definitions of precisely the physical
    lambda and w polynomial expressions. In particular these
    exist over Z, rather than only a field. -/
def wP (d A:R)(wr wi:Fin 3→R)(er ei:R):T A:=
  fun i=>star (ec A er ei)*(eMul d A (eMul d A (fun i=>ec A (wr i) (wi i)) (ea A))
    (eAdj d A (fun i=>star (ea A i)))) i
def lP (d A:R)(er ei:R):E A:=star (ec A er ei*eNorm d A (ea A))
def mP (d A:R)(er ei:R):PZ R:=(lP d A er ei).re^2+C A*(lP d A er ei).im^2
def eP (d A:R)(wr wi:Fin 3→R)(er ei:R):PZ R:=(wP d A wr wi er ei 2).re
def deltaP (d A:R)(wr wi:Fin 3→R)(er ei:R):PZ R:=
  (wP d A wr wi er ei 2).re*(wP d A wr wi er ei 1).im-
  (wP d A wr wi er ei 1).re*(wP d A wr wi er ei 2).im
def minorP (d A:R)(i j:Fin 6):PZ R:=
  ((D5AtlasRawMulMat.mulMat (C d) (C A) MvPolynomial.X).submatrix i.succAbove j.succAbove).det
variable {K:Type}[Field K]
def pm (f:R→+*K)(A:R):E A→+*D5AtlasRawDegree.E (f A) where
  toFun q:=⟨MvPolynomial.map f q.re,MvPolynomial.map f q.im⟩
  map_zero':=by ext <;> simp
  map_one':=by ext <;> simp
  map_add' p q:=by ext <;> simp [re_add,im_add,map_add]
  map_mul' p q:=by ext <;> simp [re_mul,im_mul,map_add,map_mul,map_neg]
theorem pm_const (f:R→+*K)(A a b:R):pm f A (ec A a b)=D5AtlasRawDegree.ec (f A) (f a) (f b):=by ext <;> simp [pm,ec,D5AtlasRawDegree.ec]
theorem pm_star (f:R→+*K)(A:R)(q:E A):pm f A (star q)=star (pm f A q):=by ext <;> simp [pm,re_star,im_star]
theorem pm_input (f:R→+*K)(A:R):(fun i=>pm f A (ea A i))=D5AtlasRawDegree.ea (f A):=by
  funext i;fin_cases i <;> ext <;> simp [pm,ea,D5AtlasRawDegree.ea]
theorem pm_mul (f:R→+*K)(d A:R)(p q:T A):
    (fun i=>pm f A (eMul d A p q i))=D5AtlasRawDegree.eMul (f d) (f A) (fun i=>pm f A (p i)) (fun i=>pm f A (q i)):=by
  funext i;fin_cases i <;> simp [eMul,D5AtlasRawDegree.eMul,map_mul,map_add,pm_const]
theorem pm_adj (f:R→+*K)(d A:R)(p:T A):
    (fun i=>pm f A (eAdj d A p i))=D5AtlasRawDegree.eAdj (f d) (f A) (fun i=>pm f A (p i)):=by
  funext i;fin_cases i <;> simp [eAdj,D5AtlasRawDegree.eAdj,map_mul,map_sub,pm_const]
theorem pm_norm (f:R→+*K)(d A:R)(p:T A):
    pm f A (eNorm d A p)=D5AtlasRawDegree.eNorm (f d) (f A) (fun i=>pm f A (p i)):=by
  simp [eNorm,D5AtlasRawDegree.eNorm,map_mul,map_add,map_sub,pm_const,map_ofNat]
def w (f:R→+*K)(A:R)(wr wi:Fin 3→R):D5PhasePolynomial.Tri (f A):=fun i=>⟨f (wr i),f (wi i)⟩
def eta (f:R→+*K)(A er ei:R):D5SixNormBridge.Q (f A):=⟨f er,f ei⟩
theorem pm_wp (f:R→+*K)(d A:R)(wr wi:Fin 3→R)(er ei:R):
    (fun i=>pm f A (wP d A wr wi er ei i))=D5AtlasRawDegree.wP (f d) (f A) (w f A wr wi) (eta f A er ei):=by
  have hA:(fun i=>pm f A (star (ea A i)))=fun i=>star (D5AtlasRawDegree.ea (f A) i):=by
    funext i;rw [pm_star,congrFun (pm_input f A) i]
  have hW:(fun i=>pm f A (ec A (wr i) (wi i)))=fun i=>D5AtlasRawDegree.ec (f A) (w f A wr wi i).re (w f A wr wi i).im:=by
    funext i;rw [pm_const];rfl
  have hEta:pm f A (ec A er ei)=D5AtlasRawDegree.ec (f A) (eta f A er ei).re (eta f A er ei).im:=by rw [pm_const];rfl
  have H:=pm_mul f d A (eMul d A (fun i=>ec A (wr i) (wi i)) (ea A)) (eAdj d A (fun i=>star (ea A i)))
  have Hinner:=pm_mul f d A (fun i=>ec A (wr i) (wi i)) (ea A)
  rw [hW,pm_input] at Hinner
  rw [Hinner,pm_adj,hA] at H
  funext i
  simp only [wP,D5AtlasRawDegree.wP,map_mul,pm_star,hEta,congrFun H i]
theorem pm_lp (f:R→+*K)(d A er ei:R):
    pm f A (lP d A er ei)=D5AtlasRawDegree.lP (f d) (f A) (eta f A er ei):=by
  rw [lP,pm_star,map_mul,pm_const,pm_norm,pm_input,D5AtlasRawDegree.lP]
  rfl
theorem map_e (f:R→+*K)(d A:R)(wr wi:Fin 3→R)(er ei:R):
    MvPolynomial.map f (eP d A wr wi er ei)=D5AtlasRawDegree.eP (f d) (f A) (w f A wr wi) (eta f A er ei):=by
  change (pm f A (wP d A wr wi er ei 2)).re=_
  rw [congrFun (pm_wp f d A wr wi er ei) 2]
  rfl
theorem map_m (f:R→+*K)(d A er ei:R):
    MvPolynomial.map f (mP d A er ei)=D5AtlasRawDegree.mP (f d) (f A) (eta f A er ei):=by
  simp only [mP,map_add,map_pow,map_mul,map_C]
  change (pm f A (lP d A er ei)).re^2+C (f A)*(pm f A (lP d A er ei)).im^2=_
  rw [pm_lp]
  rfl
theorem map_delta (f:R→+*K)(d A:R)(wr wi:Fin 3→R)(er ei:R):
    MvPolynomial.map f (deltaP d A wr wi er ei)=D5AtlasRawDeltaLineEval.deltaP (f d) (f A) (w f A wr wi) (eta f A er ei):=by
  simp only [deltaP,map_sub,map_mul]
  change (pm f A (wP d A wr wi er ei 2)).re*(pm f A (wP d A wr wi er ei 1)).im-
    (pm f A (wP d A wr wi er ei 1)).re*(pm f A (wP d A wr wi er ei 2)).im=_
  rw [congrFun (pm_wp f d A wr wi er ei) 1,congrFun (pm_wp f d A wr wi er ei) 2]
  rfl
theorem eval_minor (f:R→+*K)(d A:R)(x:Fin 6→K)(i j:Fin 6):
    MvPolynomial.eval₂ f x (minorP d A i j)=
      ((D5AtlasRawMulMat.mulMat (f d) (f A) x).submatrix i.succAbove j.succAbove).det:=by
  change (MvPolynomial.eval₂Hom f x)
    (((D5AtlasRawMulMat.mulMat (C d) (C A) MvPolynomial.X).submatrix i.succAbove j.succAbove).det)=_
  rw [RingHom.map_det]
  change (((D5AtlasRawMulMat.mulMat (C d) (C A) MvPolynomial.X).submatrix i.succAbove j.succAbove).map (MvPolynomial.eval₂Hom f x)).det=_
  rw [←Matrix.submatrix_map,D5AtlasRawMulMat.mulMat_map]
  simp
theorem eval_m (f:R→+*K)(d A er ei:R)(x:Fin 6→K):
    MvPolynomial.eval₂ f x (mP d A er ei)=QuadraticAlgebra.norm (D5PhasePolynomial.lambdaPoly (f d) (f A) (eta f A er ei) x):=by
  rw [MvPolynomial.eval₂_eq_eval_map,map_m,D5AtlasRawDegreeEval.actual_m]
theorem eval_e (f:R→+*K)(d A:R)(wr wi:Fin 3→R)(er ei:R)(x:Fin 6→K):
    MvPolynomial.eval₂ f x (eP d A wr wi er ei)=
      (D5PhasePolynomial.wPoly (f d) (f A) (w f A wr wi) (eta f A er ei) x 2).re:=by
  rw [MvPolynomial.eval₂_eq_eval_map,map_e,D5AtlasRawDegreeEval.actual_e]
theorem eval_delta (f:R→+*K)(d A:R)(wr wi:Fin 3→R)(er ei:R)(x:Fin 6→K):
    MvPolynomial.eval₂ f x (deltaP d A wr wi er ei)=
      D5AtlasRawDeltaDet.cross (f A) (D5PhasePolynomial.wPoly (f d) (f A) (w f A wr wi) (eta f A er ei) x):=by
  rw [MvPolynomial.eval₂_eq_eval_map,map_delta,D5AtlasRawDeltaLineEval.actual_delta]
#print axioms map_e
#print axioms map_m
#print axioms map_delta
#print axioms eval_minor
#print axioms eval_m
#print axioms eval_e
#print axioms eval_delta
end
end D5AtlasRawIntegralPolys


