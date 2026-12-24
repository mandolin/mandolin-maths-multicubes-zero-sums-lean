import D5PhasePolynomial
import D5CayleyFiniteGrid
namespace D5AtlasRawDegree
noncomputable section
open MvPolynomial QuadraticAlgebra
variable {K:Type*}[Field K]
abbrev P (K:Type*)[Field K]:=MvPolynomial (Fin 6) K
abbrev E (A:K):Type _:=QuadraticAlgebra (P K) (-C A) 0
abbrev T (A:K):=Fin 3→E A
def ec (A:K)(a b:K):E A:=⟨C a,C b⟩
noncomputable def ea (A:K):T A:=![⟨X 0,X 3⟩,⟨X 1,X 4⟩,⟨X 2,X 5⟩]
def eb {A:K}(q:E A)(n:ℕ):Prop:=q.re.totalDegree≤n∧q.im.totalDegree≤n
def tb {A:K}(q:T A)(n:ℕ):Prop:=∀ i,eb (q i) n
theorem dm {x y:P K}{m n:ℕ}(hx:x.totalDegree≤m)(hy:y.totalDegree≤n):
    (x*y).totalDegree≤m+n:=(totalDegree_mul _ _).trans (Nat.add_le_add hx hy)
theorem da {x y:P K}{m n:ℕ}(hx:x.totalDegree≤m)(hy:y.totalDegree≤n):
    (x+y).totalDegree≤max m n:=(totalDegree_add _ _).trans (max_le_max hx hy)
theorem ds {x y:P K}{m n:ℕ}(hx:x.totalDegree≤m)(hy:y.totalDegree≤n):
    (x-y).totalDegree≤max m n:=(totalDegree_sub _ _).trans (max_le_max hx hy)
theorem e_const (A a b:K):eb (ec A a b) 0:=by simp [eb,ec]
theorem e_add {A:K}{p q:E A}{m n:ℕ}(hp:eb p m)(hq:eb q n):eb (p+q) (max m n):=⟨da hp.1 hq.1,da hp.2 hq.2⟩
theorem e_sub {A:K}{p q:E A}{m n:ℕ}(hp:eb p m)(hq:eb q n):eb (p-q) (max m n):=⟨ds hp.1 hq.1,ds hp.2 hq.2⟩
theorem e_mul {A:K}{p q:E A}{m n:ℕ}(hp:eb p m)(hq:eb q n):eb (p*q) (m+n):=by
  have hA:(-C A:P K).totalDegree≤0:=by simp
  refine ⟨?_,?_⟩
  · change (p.re*q.re+(-C A)*p.im*q.im).totalDegree≤m+n
    exact (da (dm hp.1 hq.1) (dm (dm hA hp.2) hq.2)).trans (by omega)
  · change (p.re*q.im+p.im*q.re+0*p.im*q.im).totalDegree≤m+n
    simp only [zero_mul,add_zero]
    exact (da (dm hp.1 hq.2) (dm hp.2 hq.1)).trans (by omega)
theorem e_star {A:K}{p:E A}{n:ℕ}(hp:eb p n):eb (star p) n:=by
  change (p.re+0*p.im).totalDegree≤n∧(-p.im).totalDegree≤n
  simpa only [eb,zero_mul,add_zero,totalDegree_neg] using hp
noncomputable def eMul (d A:K)(x y:T A):T A:=
  let D:=ec A d 0
  ![x 0*y 0+D*(x 1*y 2+x 2*y 1),x 0*y 1+x 1*y 0+D*x 2*y 2,x 0*y 2+x 1*y 1+x 2*y 0]
noncomputable def eAdj (d A:K)(x:T A):T A:=
  let D:=ec A d 0
  ![x 0*x 0-D*x 1*x 2,D*(x 2*x 2)-x 0*x 1,x 1*x 1-x 0*x 2]
noncomputable def eNorm (d A:K)(x:T A):E A:=
  let D:=ec A d 0
  x 0*x 0*x 0+D*(x 1*x 1*x 1)+D*D*(x 2*x 2*x 2)-ec A 3 0*D*x 0*x 1*x 2
theorem t_mul (d A:K)(x y:T A){m n:ℕ}(hx:tb x m)(hy:tb y n):tb (eMul d A x y) (m+n):=by
  intro i
  fin_cases i
  · simpa [eMul,max_self,zero_add] using e_add (e_mul (hx 0) (hy 0)) (e_mul (e_const A d 0) (e_add (e_mul (hx 1) (hy 2)) (e_mul (hx 2) (hy 1))))
  · simpa [eMul,max_self,zero_add] using e_add (e_add (e_mul (hx 0) (hy 1)) (e_mul (hx 1) (hy 0))) (e_mul (e_mul (e_const A d 0) (hx 2)) (hy 2))
  · simpa [eMul,max_self,zero_add] using e_add (e_add (e_mul (hx 0) (hy 2)) (e_mul (hx 1) (hy 1))) (e_mul (hx 2) (hy 0))
theorem t_adj (d A:K)(x:T A){n:ℕ}(hx:tb x n):tb (eAdj d A x) (n+n):=by
  intro i
  fin_cases i
  · simpa [eAdj,max_self,zero_add] using e_sub (e_mul (hx 0) (hx 0)) (e_mul (e_mul (e_const A d 0) (hx 1)) (hx 2))
  · simpa [eAdj,max_self,zero_add] using e_sub (e_mul (e_const A d 0) (e_mul (hx 2) (hx 2))) (e_mul (hx 0) (hx 1))
  · simpa [eAdj,max_self,zero_add] using e_sub (e_mul (hx 1) (hx 1)) (e_mul (hx 0) (hx 2))
theorem t_norm (d A:K)(x:T A){n:ℕ}(hx:tb x n):eb (eNorm d A x) (n+n+n):=by
  have hd:=e_const A d 0
  have h3:=e_const A 3 0
  simpa [eNorm,max_self,zero_add] using e_sub (e_add (e_add (e_mul (e_mul (hx 0) (hx 0)) (hx 0))
     (e_mul hd (e_mul (e_mul (hx 1) (hx 1)) (hx 1))))
     (e_mul (e_mul hd hd) (e_mul (e_mul (hx 2) (hx 2)) (hx 2))))
     (e_mul (e_mul (e_mul (e_mul h3 hd) (hx 0)) (hx 1)) (hx 2))
noncomputable def wP (d A:K)(w:D5PhasePolynomial.Tri A)(eta:D5SixNormBridge.Q A):T A:=
    fun i=>star (ec A eta.re eta.im)*(eMul d A
      (eMul d A (fun i=>ec A (w i).re (w i).im) (ea A))
      (eAdj d A (fun i=>star (ea A i)))) i
noncomputable def lP (d A:K)(eta:D5SixNormBridge.Q A):E A:=
    star (ec A eta.re eta.im*eNorm d A (ea A))
noncomputable def mP (d A:K)(eta:D5SixNormBridge.Q A):P K:=
    (lP d A eta).re^2+C A*(lP d A eta).im^2
noncomputable def eP (d A:K)(w:D5PhasePolynomial.Tri A)(eta:D5SixNormBridge.Q A):P K:=(wP d A w eta 2).re
theorem input_bound (A:K):tb (ea A) 1:=by intro i;fin_cases i <;> simp [ea,eb]
theorem w_bound (d A:K)(w:D5PhasePolynomial.Tri A)(eta:D5SixNormBridge.Q A):tb (wP d A w eta) 3:=by
  intro i
  exact e_mul (e_star (e_const A eta.re eta.im)) (t_mul d A _ _
    (t_mul d A _ _ (fun i=>e_const A (w i).re (w i).im) (input_bound A))
    (t_adj d A _ (fun i=>e_star (input_bound A i))) i)
theorem l_bound (d A:K)(eta:D5SixNormBridge.Q A):eb (lP d A eta) 3:=
  e_star (e_mul (e_const A eta.re eta.im) (t_norm d A _ (input_bound A)))
theorem m_degree (d A:K)(eta:D5SixNormBridge.Q A):(mP d A eta).totalDegree≤6:=by
  have h:=l_bound d A eta
  unfold mP
  rw [pow_two,pow_two]
  have hA:(C A:P K).totalDegree≤0:=by simp
  exact (da (dm h.1 h.1) (dm hA (dm h.2 h.2))).trans (by decide)
theorem e_degree (d A:K)(w:D5PhasePolynomial.Tri A)(eta:D5SixNormBridge.Q A):(eP d A w eta).totalDegree≤3:=(w_bound d A w eta 2).1
theorem common_good_degree (d A:K)(w:D5PhasePolynomial.Tri A)(eta:D5SixNormBridge.Q A):
    (mP d A eta*eP d A w eta).totalDegree≤9:=dm (m_degree d A eta) (e_degree d A w eta)
#print axioms common_good_degree
end
end D5AtlasRawDegree

