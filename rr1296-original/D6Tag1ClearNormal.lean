import D6Tag1UpperBank
set_option linter.all false
namespace D6Tag1ActualCRT
open D6FormalActualPorts D6Tag1InputBridge
variable {A K : Type*} [CommRing A] [Field K]
local notation "RawP" => GammaActualRawAST.Port (Fin 364) A
def tag1Clear (d : Fin 364→A) (N H S Z E : RawP) : A×A×A×A×A :=
  GammaActualRawAST.clearData d (fun _ : Fin 1=>N) (fun _=>1) H S Z E
def sextErr (x y n : A) :=
  6*x^5*y+15*x^4*y^2*n+20*x^3*y^3*n^2+15*x^2*y^4*n^3+6*x*y^5*n^4+y^6*n^5
def cbErr (x y n : A) := 3*x^2*y+3*x*y^2*n+y^3*n^2
def err (H S Z E n t a b c : A) :=
  t^6*E+4*cbErr (t^2*Z) c n-sextErr (t*S) b n+sextErr (t*H) a n

theorem actual_normalize (H S Z E n t a b c : A) (h : 4*Z^3-S^6+H^6=n*E) :
    4*(t^2*Z+n*c)^3-(t*S+n*b)^6+(t*H+n*a)^6=n*err H S Z E n t a b c := by
  unfold err cbErr sextErr
  linear_combination t^6*h

def tag1Normal (raw : Fin 364→A) (o : A×A×A×A×A) : A×A×A×A×A :=
  let t := raw 360
  let a := raw 361
  let b := raw 362
  let c := raw 363
  (o.1,t*o.2.1+o.1*a,t*o.2.2.1+o.1*b,t^2*o.2.2.2.1+o.1*c,
    err o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2 o.1 t a b c)
theorem sameTag1ClearNormal (φ : A→+*K) (hi : Function.Injective φ) (d raw : Fin 364→A)
    (hd : ∀ i,φ (d i)≠0) (N H S Z E : RawP)
    (h : 4*value φ d (adopt Z)^3-value φ d (adopt S)^6+value φ d (adopt H)^6 =
      value φ d (adopt N)*value φ d (adopt E)) :
    let o := tag1Normal raw (tag1Clear d N H S Z E)
    o.1=N.num ∧ 4*o.2.2.2.1^3-o.2.2.1^6+o.2.1^6=o.1*o.2.2.2.2 := by
  let v := tag1Clear d N H S Z E
  have hv : 4*v.2.2.2.1^3-v.2.2.1^6+v.2.1^6=v.1*v.2.2.2.2 :=
    cleared_one_terminal φ hi d hd N H S Z E h
  constructor
  · change v.1 = N.num
    unfold v tag1Clear
    rw [cleared_one_literal]
  · exact actual_normalize v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2 v.1
      (raw 360) (raw 361) (raw 362) (raw 363) hv
#print axioms sameTag1ClearNormal
end D6Tag1ActualCRT


