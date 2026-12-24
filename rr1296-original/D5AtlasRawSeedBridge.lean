import Mathlib.Data.Fin.VecNotation
import D5CommonGoodObj
namespace D5AtlasRawSeedBridge
open D5InitialDegree
variable {K:Type*}[Field K]
def Sraw (c r w:K):Fin 5→K:=
 let t:=6*c*r
 let D:=3*r^2
 let K0:=c^6-1-4*w^3
 ![-t*c^2+D-K0,t+c*(D+K0),-t*c^2-D+K0,t-c*(D+K0),2*t*w]
def Araw (c r w:K):Fin 5→K:=![Sraw c r w 1,Sraw c r w 2,Sraw c r w 0,Sraw c r w 3,Sraw c r w 4]
def oldP (P:Fin 5→K):D5InitialSeed.Five (K:=K):=⟨P 0,P 1,P 2,P 3,P 4⟩
def dRaw (A P:Fin 5→K):K:=A 0^2*P 0+A 1^2*P 1+A 2^2*P 2+A 3^2*P 3+A 4^2*P 4
def qRaw (A P:Fin 5→K):K:=dRaw P A
def P0 (A P:Fin 5→K):Fin 5→K:=fun i=>dRaw A P*P i-qRaw A P*A i
def goodAt (P:Fin 5→K)(c r w:K):Prop:=
  let A:=Araw c r w
  let Q:=P0 A P
  let u:=Q 0+Q 1
  let v:=Q 2+Q 3
  let p:=Q 0-Q 1
  let q:=Q 2-Q 3
  (dRaw A P=0→qRaw A P*c*r*(A 0+A 1)≠0) ∧
   (u≠0∨v≠0) ∧
   (u*(Q 1+Q 2)≠0∨u*p+v*q≠0∨v*(Q 0+Q 3)≠0) ∧ (u*p≠0∨v*q≠0)

/-- Exact coordinates of the verified earlier initial certificate;
    no intermediate gcd normalization or reordered target. -/
theorem actual_dq (P:Fin 5→K)(c r w:K):
  D5InitialDegree.eval (oldP P) c r w d0=dRaw (Araw c r w) P ∧
  D5InitialDegree.eval (oldP P) c r w q0=qRaw (Araw c r w) P:=by
  simp [D5InitialDegree.eval,d0,q0,a1,a2,a3,a4,a5,s1,s2,s3,s4,s5,eT,eD,eK,oldP,coeff,dRaw,qRaw,Araw,Sraw]

theorem actual_P0 (P:Fin 5→K)(c r w:K):
  ![D5InitialDegree.eval (oldP P) c r w x0,D5InitialDegree.eval (oldP P) c r w y0,
    D5InitialDegree.eval (oldP P) c r w w0,D5InitialDegree.eval (oldP P) c r w l0,
    D5InitialDegree.eval (oldP P) c r w z0]=P0 (Araw c r w) P:=by
  have H:=actual_dq P c r w
  funext i
  fin_cases i <;>
    simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,x0,y0,w0,l0,z0,D5InitialDegree.eval,H.1,H.2] <;>
    simp [oldP,coeff,P0,Araw,Sraw,a1,a2,a3,a4,a5,s1,s2,s3,s4,s5,eT,eD,eK,D5InitialDegree.eval] <;> ring

/-- Transports exact already-proved finite-field common-point
    witness into the original raw bad-list specification. The
    upstream actual_ZMod_common_good theorem provides the premises,
    but its former standalone quartic objects are not recompiled here. -/
theorem actual_good (P:Fin 5→K)(c r w:K)(e1 e2 e3:E)
    (h1:e1∈bad1)(h2:e2∈bad2)(h3:e3∈bad3)
    (hd:D5InitialDegree.eval (oldP P) c r w d0≠0)
    (he1:D5InitialDegree.eval (oldP P) c r w e1≠0)
    (he2:D5InitialDegree.eval (oldP P) c r w e2≠0)
    (he3:D5InitialDegree.eval (oldP P) c r w e3≠0):goodAt P c r w:=by
  have H:=actual_P0 P c r w
  have H0:=congrFun H 0
  have H1:=congrFun H 1
  have H2:=congrFun H 2
  have H3:=congrFun H 3
  change D5InitialDegree.eval (oldP P) c r w x0=P0 (Araw c r w) P 0 at H0
  change D5InitialDegree.eval (oldP P) c r w y0=P0 (Araw c r w) P 1 at H1
  change D5InitialDegree.eval (oldP P) c r w w0=P0 (Araw c r w) P 2 at H2
  change D5InitialDegree.eval (oldP P) c r w l0=P0 (Araw c r w) P 3 at H3
  have hd':dRaw (Araw c r w) P≠0:=by rwa [←(actual_dq P c r w).1]
  refine ⟨fun h=>False.elim (hd' h),?_,?_,?_⟩
  · simp only [bad1,List.mem_cons,List.mem_nil_iff,or_false] at h1
    rcases h1 with rfl|rfl
    · exact Or.inl (by simpa only [u0,D5InitialDegree.eval,H0,H1] using he1)
    · exact Or.inr (by simpa only [v0,D5InitialDegree.eval,H2,H3] using he1)
  · simp only [bad2,List.mem_cons,List.mem_nil_iff,or_false] at h2
    rcases h2 with rfl|rfl|rfl
    · exact Or.inl (by simpa only [u0,D5InitialDegree.eval,H0,H1,H2] using he2)
    · exact Or.inr (Or.inl (by simpa only [u0,v0,p0,q1,D5InitialDegree.eval,H0,H1,H2,H3] using he2))
    · exact Or.inr (Or.inr (by simpa only [v0,D5InitialDegree.eval,H0,H2,H3] using he2))
  · simp only [bad3,List.mem_cons,List.mem_nil_iff,or_false] at h3
    rcases h3 with rfl|rfl
    · exact Or.inl (by simpa only [u0,p0,D5InitialDegree.eval,H0,H1] using he3)
    · exact Or.inr (by simpa only [v0,q1,D5InitialDegree.eval,H2,H3] using he3)
#print axioms actual_dq
#print axioms actual_P0
#print axioms actual_good
end D5AtlasRawSeedBridge

