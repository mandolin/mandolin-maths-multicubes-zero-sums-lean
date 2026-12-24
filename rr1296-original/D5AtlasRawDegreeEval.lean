import D5AtlasRawDegree
namespace D5AtlasRawDegreeEval
open MvPolynomial QuadraticAlgebra D5AtlasRawDegree D5PhasePolynomial D5SixNormBridge
variable {K:Type*}[Field K]
noncomputable def ev (A:K)(x:Fin 6→K)(q:E A):Q A:=⟨MvPolynomial.eval x q.re,MvPolynomial.eval x q.im⟩
theorem ev_const (A a b:K)(x:Fin 6→K):ev A x (ec A a b)=⟨a,b⟩:=by ext <;> simp [ev,ec]
theorem ev_add (A:K)(x:Fin 6→K)(p q:E A):ev A x (p+q)=ev A x p+ev A x q:=by ext <;> simp [ev]
theorem ev_sub (A:K)(x:Fin 6→K)(p q:E A):ev A x (p-q)=ev A x p-ev A x q:=by ext <;> simp [ev]
theorem ev_mul (A:K)(x:Fin 6→K)(p q:E A):ev A x (p*q)=ev A x p*ev A x q:=by
  ext <;> simp [ev,re_mul,im_mul,map_add,map_mul,map_neg]
theorem ev_star (A:K)(x:Fin 6→K)(q:E A):ev A x (star q)=star (ev A x q):=by
  ext <;> simp [ev,re_star,im_star]
theorem ev_input (A:K)(x:Fin 6→K): (fun i=>ev A x (ea A i))=inputTri A x:=by
  funext i;fin_cases i <;> ext <;> simp [ev,ea,inputTri]
theorem ev_triMul (d A:K)(x:Fin 6→K)(p q:T A):
    (fun i=>ev A x (eMul d A p q i))=triMul d A (fun i=>ev A x (p i)) (fun i=>ev A x (q i)):=by
  funext i;fin_cases i <;> simp [eMul,triMul,ev_mul,ev_add,ev_const] <;> rfl
theorem ev_triAdj (d A:K)(x:Fin 6→K)(p:T A):
    (fun i=>ev A x (eAdj d A p i))=triAdj d A (fun i=>ev A x (p i)):=by
  funext i;fin_cases i <;> simp [eAdj,triAdj,ev_mul,ev_sub,ev_const,pow_two] <;> rfl
theorem ev_triNorm (d A:K)(x:Fin 6→K)(p:T A):
    ev A x (eNorm d A p)=triNorm d A (fun i=>ev A x (p i)):=by
  have P (a:K):(⟨a,0⟩:Q A)=algebraMap K (Q A) a:=rfl
  have P3:(⟨3,0⟩:Q A)=3:=by ext <;> simp
  simp only [eNorm,triNorm,D5NormDivisibility.N,ev_mul,ev_add,ev_sub,ev_const,P3,P,QuadraticAlgebra.C_eq_algebraMap]
  ring
theorem ev_wp (d A:K)(w:D5PhasePolynomial.Tri A)(eta:Q A)(x:Fin 6→K):
    (fun i=>ev A x (wP d A w eta i))=wPoly d A w eta x:=by
  have hA:(fun i=>ev A x (star (ea A i)))=triStar A (inputTri A x):=by
    funext i
    simp only [ev_star,triStar]
    rw [congrFun (ev_input A x) i]
  have hW:(fun i=>ev A x (ec A (w i).re (w i).im))=w:=by funext i;rw [ev_const] <;> ext <;> rfl
  have hEta:ev A x (ec A eta.re eta.im)=eta:=by rw [ev_const] <;> ext <;> rfl
  have H:=ev_triMul d A x (eMul d A (fun i=>ec A (w i).re (w i).im) (ea A))
    (eAdj d A (fun i=>star (ea A i)))
  have Hinner:=ev_triMul d A x (fun i=>ec A (w i).re (w i).im) (ea A)
  rw [hW,ev_input] at Hinner
  rw [Hinner,ev_triAdj,hA] at H
  funext i
  simp only [wP,wPoly,triScale,ev_mul,ev_star,hEta,congrFun H i]
theorem ev_lp (d A:K)(eta:Q A)(x:Fin 6→K):ev A x (lP d A eta)=lambdaPoly d A eta x:=by
  have hEta:ev A x (ec A eta.re eta.im)=eta:=by rw [ev_const] <;> ext <;> rfl
  rw [lP,ev_star,ev_mul,hEta,ev_triNorm,ev_input,lambdaPoly]
theorem actual_e (d A:K)(w:D5PhasePolynomial.Tri A)(eta:Q A)(x:Fin 6→K):
    MvPolynomial.eval x (eP d A w eta)=(wPoly d A w eta x 2).re:=by
  change (ev A x (wP d A w eta 2)).re=_
  rw [congrFun (ev_wp d A w eta x) 2]
theorem actual_m (d A:K)(eta:Q A)(x:Fin 6→K):
    MvPolynomial.eval x (mP d A eta)=QuadraticAlgebra.norm (lambdaPoly d A eta x):=by
  rw [←ev_lp d A eta x,QuadraticAlgebra.norm_def]
  simp [mP,ev] <;> ring
#print axioms actual_e
#print axioms actual_m
end D5AtlasRawDegreeEval

