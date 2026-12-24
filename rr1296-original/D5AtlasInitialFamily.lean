import D5AtlasRawLocalPointwise
namespace D5AtlasInitialFamily
open D5AtlasRawAxes D5AtlasRawInitialActual
variable {R:Type*}[CommRing R]
def lists (Q:Fin 5→R)(l:Fin 3):Fin 3→R:=
  let u:=Q 0+Q 1
  let v:=Q 2+Q 3
  let p:=Q 0-Q 1
  let q:=Q 2-Q 3
  (![![u,v,0],![u*(Q 1+Q 2),u*p+v*q,v*(Q 0+Q 3)],![u*p,v*q,0]]:Fin 3→Fin 3→R) l
def family (P:Fin 5→R)(c r w:R)(l:Fin 7):Fin 3→R:=
  let A:=Araw c r w
  let d:=polar A P
  let q:=polar P A
  let Q:=secant A P
  (![![d,q,0],![d,c,0],![d,r,0],![d,A 0+A 1,0],lists Q 0,lists Q 1,lists Q 2]:Fin 7→Fin 3→R) l
theorem family_map {T:Type*}[CommRing T](f:R→+*T)(P:Fin 5→R)(c r w:R)(l:Fin 7)(i:Fin 3):
    f (family P c r w l i)=family (fun j=>f (P j)) (f c) (f r) (f w) l i:=by
  have HA:=A_map f c r w
  have HQ:=D5AtlasRawJointSeed.sec_map f (Araw c r w) P
  rw [HA] at HQ
  fin_cases l <;> fin_cases i <;> simp [family,lists,polar_map,HA,congrFun HA,congrFun HQ,map_add,map_sub,map_mul]
noncomputable def famPoly (P:Fin 5→R)(l:Fin 7)(i:Fin 3):MvPolynomial (Fin 3) R:=
    family (fun j=>MvPolynomial.C (P j)) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) l i
theorem eval_fam {T:Type*}[CommRing T](f:R→+*T)(P:Fin 5→R)(a:Fin 3→T)(l:Fin 7)(i:Fin 3):
    MvPolynomial.eval₂ f a (famPoly P l i)=family (fun j=>f (P j)) (a 0) (a 1) (a 2) l i:=by
  unfold famPoly
  have H:=family_map (MvPolynomial.eval₂Hom f a) (fun j=>MvPolynomial.C (P j)) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) l i
  simpa using H
variable {K:Type*}[Field K]
def good (P:Fin 5→K)(c r w:K):Prop:=∀ l:Fin 7,∃ i:Fin 3,family P c r w l i≠0
def GoodAt (P:Fin 5→K)(c r w:K):Prop:=
  let A:=Araw c r w
  let d:=polar A P
  let q:=polar P A
  let Q:=secant A P
  (d=0→q*c*r*(A 0+A 1)≠0)∧
  (Q 0+Q 1≠0∨Q 2+Q 3≠0)∧
  ((Q 0+Q 1)*(Q 1+Q 2)≠0∨(Q 0+Q 1)*(Q 0-Q 1)+(Q 2+Q 3)*(Q 2-Q 3)≠0∨(Q 2+Q 3)*(Q 0+Q 3)≠0)∧
  ((Q 0+Q 1)*(Q 0-Q 1)≠0∨(Q 2+Q 3)*(Q 2-Q 3)≠0)
theorem good_imp (P:Fin 5→K)(c r w:K)(H:good P c r w):
    GoodAt P c r w:=by
  let A:=Araw c r w
  let Q:=secant A P
  let d:=polar A P
  let q:=polar P A
  have E (l:Fin 7):∃ i:Fin 3,family P c r w l i≠0:=H l
  have h1:¬(d=0∧q=0):=by
    intro ⟨hd,hq⟩
    obtain ⟨i,hi⟩:=E 0
    fin_cases i
    · exact hi hd
    · exact hi hq
    · exact hi rfl
  -- binding original actual goodAt, which is the literal raw predicates
  change (d=0→q*c*r*(A 0+A 1)≠0)∧
    (Q 0+Q 1≠0∨Q 2+Q 3≠0)∧
    ((Q 0+Q 1)*(Q 1+Q 2)≠0∨(Q 0+Q 1)*(Q 0-Q 1)+(Q 2+Q 3)*(Q 2-Q 3)≠0∨(Q 2+Q 3)*(Q 0+Q 3)≠0)∧
    ((Q 0+Q 1)*(Q 0-Q 1)≠0∨(Q 2+Q 3)*(Q 2-Q 3)≠0)
  refine ⟨?_,?_,?_,?_⟩
  · intro hd
    have hq:q≠0:=fun hq=>h1 ⟨hd,hq⟩
    have hc:c≠0:=by
      intro he
      obtain ⟨i,hi⟩:=E 1
      fin_cases i
      · exact hi hd
      · exact hi he
      · exact hi rfl
    have hr:r≠0:=by
      intro he
      obtain ⟨i,hi⟩:=E 2
      fin_cases i
      · exact hi hd
      · exact hi he
      · exact hi rfl
    have hs:A 0+A 1≠0:=by
      intro he
      obtain ⟨i,hi⟩:=E 3
      fin_cases i
      · exact hi hd
      · exact hi he
      · exact hi rfl
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hq hc) hr) hs
  · obtain ⟨i,hi⟩:=E 4
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
    · exact False.elim (hi rfl)
  · obtain ⟨i,hi⟩:=E 5
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · obtain ⟨i,hi⟩:=E 6
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
    · exact False.elim (hi rfl)
theorem d_good (P:Fin 5→K)(c r w:K)(hd:polar (Araw c r w) P≠0)
    (H:GoodAt P c r w):good P c r w:=by
  intro l
  fin_cases l
  · exact ⟨0,hd⟩
  · exact ⟨0,hd⟩
  · exact ⟨0,hd⟩
  · exact ⟨0,hd⟩
  · rcases H.2.1 with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  · rcases H.2.2.1 with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rcases H.2.2.2 with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
theorem guard_good (P:Fin 5→K)(c r w:K)
    (H:D5AtlasRawGuardGrid.scalarGuard P c r w≠0):good P c r w:=by
  let A:=Araw c r w
  let Q:=secant A P
  obtain ⟨hd,hq,hc,hr,hu,hv,hs,hK,hy,hN,hz⟩:=D5AtlasRawLocalPointwise.seed_unpack P c r w H
  apply d_good P c r w hd
  refine ⟨fun E=>False.elim (hd E),Or.inl hu,Or.inl (mul_ne_zero hu hy),?_⟩
  by_contra! HH
  apply hK
  change (Q 0+Q 1)*(Q 0-Q 1)^2+(Q 2+Q 3)*(Q 2-Q 3)^2=0
  calc
    _=((Q 0+Q 1)*(Q 0-Q 1))*(Q 0-Q 1)+((Q 2+Q 3)*(Q 2-Q 3))*(Q 2-Q 3):=by ring
    _=0:=by rw [show (Q 0+Q 1)*(Q 0-Q 1)=0 from HH.1,show (Q 2+Q 3)*(Q 2-Q 3)=0 from HH.2,zero_mul,zero_mul,add_zero]

#print axioms family_map
#print axioms eval_fam
#print axioms good_imp
#print axioms d_good
#print axioms guard_good
end D5AtlasInitialFamily



