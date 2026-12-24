import D5AtlasRawDeltaSplitNorm
namespace D5AtlasRawVandermonde
open QuadraticAlgebra D5PhasePolynomial D5AtlasRawDeltaSplit D5AtlasRawDeltaSplitNorm D5SixNormBridge
variable {K:Type*}[Field K]
def ev (r:K)(x:Fin 3→K):K:=x 0+r*x 1+r^2*x 2

/-- Exact interpolation at three distinct cubic roots, not a
    dimension-only assertion. -/
theorem interpolate (r s t a b c:K)(h1:s-r≠0)(h2:t-r≠0)(h3:t-s≠0):
    ∃ x:Fin 3→K,ev r x=a∧ev s x=b∧ev t x=c:=by
  let u:=(b-a)/(s-r)
  let v:=(c-a)/(t-r)
  let e:=(v-u)/(t-s)
  let k:=u-(s+r)*e
  let f:=a-r*k-r^2*e
  have hu:u*(s-r)=b-a:=div_mul_cancel₀ _ h1
  have hv:v*(t-r)=c-a:=div_mul_cancel₀ _ h2
  have he:e*(t-s)=v-u:=div_mul_cancel₀ _ h3
  refine ⟨![f,k,e],?_,?_,?_⟩
  · simp [ev,f];ring
  · simp [ev,f,k]
    linear_combination hu
  · simp [ev,f,k]
    linear_combination hv+(t-r)*he

/-- Evaluation coordinate map from all six ORIGINAL scalar inputs
    to two triples is genuinely surjective. -/
theorem six_coordinates (A j r s t:K)(hj:j≠0)(h2:(2:K)≠0)
    (h1:s-r≠0)(htr:t-r≠0)(h3:t-s≠0)(u v:Fin 3→K):
    ∃ x:Fin 6→K,
    ![evalTri A r j (inputTri A x),evalTri A s j (inputTri A x),evalTri A t j (inputTri A x)]=u∧
    ![evalTri A r (-j) (inputTri A x),evalTri A s (-j) (inputTri A x),evalTri A t (-j) (inputTri A x)]=v:=by
  let a:Fin 3→K:=fun i=>(u i+v i)/2
  let b:Fin 3→K:=fun i=>(u i-v i)/(2*j)
  obtain ⟨f,fr,fs,ft⟩:=interpolate r s t (a 0) (a 1) (a 2) h1 htr h3
  obtain ⟨g,gr,gs,gt⟩:=interpolate r s t (b 0) (b 1) (b 2) h1 htr h3
  let x:Fin 6→K:=![f 0,f 1,f 2,g 0,g 1,g 2]
  have E (z w:K):evalTri A z w (inputTri A x)=ev z f+w*ev z g:=by
    simp [evalTri,inputTri,x,qEval,ev];ring
  have H (i:Fin 3):a i+j*b i=u i∧a i-j*b i=v i:=by
    constructor <;> simp only [a,b] <;> field_simp <;> ring
  refine ⟨x,?_,?_⟩
  · funext i
    fin_cases i
    · change evalTri A r j (inputTri A x)=u 0;rw [E,fr,gr];exact (H 0).1
    · change evalTri A s j (inputTri A x)=u 1;rw [E,fs,gs];exact (H 1).1
    · change evalTri A t j (inputTri A x)=u 2;rw [E,ft,gt];exact (H 2).1
  · funext i
    fin_cases i
    · change evalTri A r (-j) (inputTri A x)=v 0;rw [E,fr,gr];simpa only [neg_mul,←sub_eq_add_neg] using (H 0).2
    · change evalTri A s (-j) (inputTri A x)=v 1;rw [E,fs,gs];simpa only [neg_mul,←sub_eq_add_neg] using (H 1).2
    · change evalTri A t (-j) (inputTri A x)=v 2;rw [E,ft,gt];simpa only [neg_mul,←sub_eq_add_neg] using (H 2).2
#print axioms interpolate
#print axioms six_coordinates
end D5AtlasRawVandermonde

