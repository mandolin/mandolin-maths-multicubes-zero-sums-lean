import D5AtlasRawGeneratorDim
import D5AtlasRawPhysicalTorus
namespace D5AtlasRawSplitDim
open D5AtlasRawVandermonde D5AtlasRawPhysicalTorus D5AtlasRawDeltaSplit D5PhasePolynomial
open Polynomial
variable {K:Type}[Field K][CharZero K]
theorem root_constant (d:ℚ)(x:K)(n:ℕ)(hn:0<n)(h:x^n=algebraMap ℚ K d):IsAlgebraic ℚ x:=by
  refine ⟨X^n-C d,?_,?_⟩
  · intro E
    have H:=congrArg (fun f:ℚ[X]=>coeff f n) E
    simp [coeff_sub,coeff_X_pow,coeff_C,ne_of_gt hn] at H
  · simp [h]

theorem interpolate_injective (r s t:K)(h1:s-r≠0)(h2:t-r≠0)(h3:t-s≠0)
    (x y:Fin 3→K)(hr:ev r x=ev r y)(hs:ev s x=ev s y)(ht:ev t x=ev t y):x=y:=by
  have E1:(s-r)*((x 1-y 1)+(s+r)*(x 2-y 2))=0:=by
    unfold ev at hr hs
    linear_combination hs-hr
  have E2:(t-r)*((x 1-y 1)+(t+r)*(x 2-y 2))=0:=by
    unfold ev at hr ht
    linear_combination ht-hr
  have E3: (t-s)*(x 2-y 2)=0:=by
    linear_combination (mul_eq_zero.mp E2).resolve_left h2-(mul_eq_zero.mp E1).resolve_left h1
  have hxy2:x 2=y 2:=sub_eq_zero.mp ((mul_eq_zero.mp E3).resolve_left h3)
  have hxy1:x 1=y 1:=by
    have H:=(mul_eq_zero.mp E1).resolve_left h1
    rw [hxy2,sub_self,mul_zero,add_zero] at H
    exact sub_eq_zero.mp H
  have hxy0:x 0=y 0:=by
    unfold ev at hr
    rw [hxy1,hxy2] at hr
    linear_combination hr
  funext i
  fin_cases i <;> assumption
/-- True split-coordinate inversion. A subfield containing six
    evaluations and the algebraic splitting constants contains all
    six ORIGINAL coordinates. -/
theorem original_in_field (L:IntermediateField ℚ K)(A j r s t:K)
    (hA:A∈L)(hj:j∈L)(hr:r∈L)(hs:s∈L)(ht:t∈L)
    (hj0:j≠0)(h1:s-r≠0)(h2:t-r≠0)(h3:t-s≠0)
    (x:Fin 6→K)
    (hu:∀ i,evalThree A j r s t (inputTri A x) i∈L)
    (hv:∀ i,evalThree A (-j) r s t (inputTri A x) i∈L):
    ∀ i,x i∈L:=by
  let a:Fin 3→K:=fun i=>x (Fin.castLE (by decide:3≤6) i)
  let b:Fin 3→K:=fun i=>x (Fin.natAdd 3 i)
  let rL:L:=⟨r,hr⟩
  let sL:L:=⟨s,hs⟩
  let tL:L:=⟨t,ht⟩
  let jL:L:=⟨j,hj⟩
  have hjL:jL≠0:=fun E=>hj0 (congrArg Subtype.val E)
  have h1L:sL-rL≠0:=fun E=>h1 (congrArg Subtype.val E)
  have h2L:tL-rL≠0:=fun E=>h2 (congrArg Subtype.val E)
  have h3L:tL-sL≠0:=fun E=>h3 (congrArg Subtype.val E)
  let u:Fin 3→L:=fun i=>⟨evalThree A j r s t (inputTri A x) i,hu i⟩
  let v:Fin 3→L:=fun i=>⟨evalThree A (-j) r s t (inputTri A x) i,hv i⟩
  let c:Fin 3→L:=fun i=>(u i+v i)/2
  let d:Fin 3→L:=fun i=>(u i-v i)/(2*jL)
  obtain ⟨aa,ar,as,aT⟩:=interpolate rL sL tL (c 0) (c 1) (c 2) h1L h2L h3L
  obtain ⟨bb,br,bs,bt⟩:=interpolate rL sL tL (d 0) (d 1) (d 2) h1L h2L h3L
  have E(z:K):evalTri A z j (inputTri A x)=ev z a+j*ev z b∧
      evalTri A z (-j) (inputTri A x)=ev z a-j*ev z b:=by
    constructor <;> simp [evalTri,inputTri,a,b,qEval,ev,Fin.castLE,Fin.natAdd] <;> ring
  have Ar (i:Fin 3): (c i:K)=ev (![r,s,t] i) a:=by
    fin_cases i
    · have H:=E r
      change (evalTri A r j (inputTri A x)+evalTri A r (-j) (inputTri A x))/2=ev r a
      rw [H.1,H.2];ring
    · have H:=E s
      change (evalTri A s j (inputTri A x)+evalTri A s (-j) (inputTri A x))/2=ev s a
      rw [H.1,H.2];ring
    · have H:=E t
      change (evalTri A t j (inputTri A x)+evalTri A t (-j) (inputTri A x))/2=ev t a
      rw [H.1,H.2];ring
  have Br (i:Fin 3): (d i:K)=ev (![r,s,t] i) b:=by
    fin_cases i
    · have H:=E r
      change (evalTri A r j (inputTri A x)-evalTri A r (-j) (inputTri A x))/(2*j)=ev r b
      rw [H.1,H.2];field_simp;ring
    · have H:=E s
      change (evalTri A s j (inputTri A x)-evalTri A s (-j) (inputTri A x))/(2*j)=ev s b
      rw [H.1,H.2];field_simp;ring
    · have H:=E t
      change (evalTri A t j (inputTri A x)-evalTri A t (-j) (inputTri A x))/(2*j)=ev t b
      rw [H.1,H.2];field_simp;ring
  have Ha:a=(fun i=>(aa i:K)):=by
    apply interpolate_injective r s t h1 h2 h3
    · have Eq:(c 0:K)=ev r a:=Ar 0;rw [←Eq];exact (congrArg Subtype.val ar).symm
    · have Eq:(c 1:K)=ev s a:=Ar 1;rw [←Eq];exact (congrArg Subtype.val as).symm
    · have Eq:(c 2:K)=ev t a:=Ar 2;rw [←Eq];exact (congrArg Subtype.val aT).symm
  have Hb:b=(fun i=>(bb i:K)):=by
    apply interpolate_injective r s t h1 h2 h3
    · have Eq:(d 0:K)=ev r b:=Br 0;rw [←Eq];exact (congrArg Subtype.val br).symm
    · have Eq:(d 1:K)=ev s b:=Br 1;rw [←Eq];exact (congrArg Subtype.val bs).symm
    · have Eq:(d 2:K)=ev t b:=Br 2;rw [←Eq];exact (congrArg Subtype.val bt).symm
  intro i
  fin_cases i
  · change x 0∈L;have Eq:x 0=(aa 0:K):=congrFun Ha 0;rw [Eq];exact (aa 0).property
  · change x 1∈L;have Eq:x 1=(aa 1:K):=congrFun Ha 1;rw [Eq];exact (aa 1).property
  · change x 2∈L;have Eq:x 2=(aa 2:K):=congrFun Ha 2;rw [Eq];exact (aa 2).property
  · change x 3∈L;have Eq:x 3=(bb 0:K):=congrFun Hb 0;rw [Eq];exact (bb 0).property
  · change x 4∈L;have Eq:x 4=(bb 1:K):=congrFun Hb 1;rw [Eq];exact (bb 1).property
  · change x 5∈L;have Eq:x 5=(bb 2:K):=congrFun Hb 2;rw [Eq];exact (bb 2).property
#print axioms root_constant
#print axioms interpolate_injective
#print axioms original_in_field
end D5AtlasRawSplitDim




