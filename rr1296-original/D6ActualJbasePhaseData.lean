
import D6ActualJbase
set_option linter.all false
namespace D6ActualJbase
variable {K : Type*} [CommRing K]
def scalarT (δ : K) (x : QPair K) : QPair K := ⟨δ*x.hi,x.lo⟩
def scaleQ (t : K) (x : QPair K) : QPair K := ⟨t*x.lo,t*x.hi⟩
def conjugate (x : QPair K) : QPair K := ⟨x.lo,-x.hi⟩
theorem actual_dnorm_nu_step (δ : K) (U X : QPair K) (c : K) :
    (qmul δ (scaleQ c (conjugate U)) X).lo=c*step δ U X := by
  unfold qmul scaleQ conjugate step
  dsimp only
  ring
theorem scalar_t_q1 (δ : K) (v : QPair K) :
    qmul δ (scalarT δ v) (scalarT δ v)=qmul δ v (scaleQ δ v) := by
  cases v
  unfold qmul scalarT scaleQ
  congr 1 <;> ring
theorem scalar_t_q2 (δ : K) (v w : QPair K) :
    qmul δ (scalarT δ v) (scalarT δ w)=qmul δ v (scaleQ δ w) := by
  cases v; cases w
  unfold qmul scalarT scaleQ
  congr 1 <;> ring
theorem scalar_t_q6 (δ : K) (v w : QPair K) :
    qmul δ v (scalarT δ w)=qmul δ w (scalarT δ v) := by
  cases v; cases w
  unfold qmul scalarT
  congr 1 <;> ring
def recurrenceThird (r c B A : K) (v v1 v2 : QPair K) : QPair K :=
  ⟨c*v2.lo-r*B*v1.lo+r*A*v.lo,c*v2.hi-r*B*v1.hi+r*A*v.hi⟩
theorem scalar_t_third (δ r c B A : K) (v v1 v2 : QPair K) :
    scalarT δ (recurrenceThird r c B A v v1 v2)=
      recurrenceThird r c B A (scalarT δ v) (scalarT δ v1) (scalarT δ v2) := by
  cases v; cases v1; cases v2
  unfold scalarT recurrenceThird
  congr 1 <;> ring
#print axioms actual_dnorm_nu_step
#print axioms scalar_t_q2
#print axioms scalar_t_third
end D6ActualJbase
