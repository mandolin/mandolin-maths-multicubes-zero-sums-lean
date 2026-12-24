import D5AtlasRawFirstGlobalStrong
import D5AtlasRawFirstExtraGuard
import D5AtlasRawInitialActual
namespace D5AtlasRawFirstPrepare
open D5RaySelectionInterface D5AtlasRawAxes D5AtlasRawInitialActual D5AtlasRawFirstBoxesInt
open D5AtlasRawFirstGlobalStrong D5AtlasRawFirstSelected D5AtlasRawFirstExtraGuard
open D5RayMove D5RayFirstAvoid D5RayOutsideFirst

structure Prepared (P:Fin 5→ℤ)(d0:ℤ)(S0:Finset ℕ)(e0 es:ℕ→ℕ)(ars brs:ℕ→ℤ) where
  a:ℤ
  b:ℤ
  S1:Finset ℕ
  small:∀ p∈S0,(((p^es p:ℕ):ℤ)∣a-ars p)∧(((p^es p:ℕ):ℤ)∣b-brs p)
  early:∀ p:ℕ,p.Prime→p∉S0→p∣d0.natAbs→(((p^e0 p:ℕ):ℤ)∣a-1)∧(((p^e0 p:ℕ):ℤ)∣b)
  dinc:∀ p:ℕ,p.Prime→p∣d0.natAbs→p∈S1
  inside:∀ p:ℕ,∀ hp:p.Prime,p∉S0→p∈S1→
    letI:Fact p.Prime:=⟨hp⟩
    let P':Fin 5→ZMod p:=fun i=>(P i:ZMod p)
    let Q:=rawFirst P' (a:ZMod p) (b:ZMod p)
    rawD P' (a:ZMod p) (b:ZMod p)≠0∧Q 0+Q 2≠0∧(Q 1+Q 3≠0∨Q 0-Q 2≠0)
  rawAt:∀ p:ℕ,∀ hp:p.Prime,p∉S0→
    letI:Fact p.Prime:=⟨hp⟩
    RawAt (fun i=>(P i:ZMod p)) (a:ZMod p) (b:ZMod p)
  Daxis:∀ p:ℕ,∀ hp:p.Prime,p∉S0→
    letI:Fact p.Prime:=⟨hp⟩
    let P':Fin 5→ZMod p:=fun i=>(P i:ZMod p)
    rawD P' (a:ZMod p) (b:ZMod p)=0→
      (a:ZMod p)≠0∧(b:ZMod p)≠0∧(a:ZMod p)+(b:ZMod p)≠0∧
      (a:ZMod p)-(b:ZMod p)≠0∧rawJ P' (a:ZMod p) (b:ZMod p)≠0
  D1nz:rawD P a b≠0
  cubic:cube (rawFirst P a b)=0
  guard:let Q:=rawFirst P a b
    Q 0+Q 2≠0∧Q 1+Q 3≠0∧Q 1+Q 4≠0∧
    (Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2≠0∧Q 1+Q 4-Q 3≠0

/-- Same fixed unnormalized P0, actual local initial guards and
    supplied legal small-prime boxes; all first char0 and prime
    guards are obtained on one selected center. -/
theorem prepare (law:FiveRaySelectionLaw)(P:Fin 5→ℤ)(d0:ℤ)(S0:Finset ℕ)(e0 es:ℕ→ℕ)(ars brs:ℕ→ℤ)
    (hS:∀ p∈S0,p.Prime)(hLarge:∀ p:ℕ,p.Prime→p∉S0→1009<p)
    (hC:cube P=0)(hd0:d0≠0)
    (hu:P 0+P 1≠0)(hv:P 2+P 3≠0)(hs:P 0+P 1+P 2+P 3≠0)(hyw:P 1+P 2≠0)
    (hK:(P 0+P 1)*(P 0-P 1)^2+(P 2+P 3)*(P 2-P 3)^2≠0)
    (he0:∀ p:ℕ,p.Prime→p∣d0.natAbs→1≤e0 p)
    (hAxis:∀ p:ℕ,∀ hp:p.Prime,p∉S0→p∣d0.natAbs→
      letI:Fact p.Prime:=⟨hp⟩
      let p0:Fin 5→ZMod p:=fun i=>(P i:ZMod p)
      rawD p0 1 0≠0∧rawFirst p0 1 0 0+rawFirst p0 1 0 2≠0∧rawFirst p0 1 0 1+rawFirst p0 1 0 3≠0)
    (hInitial:∀ p:ℕ,∀ hp:p.Prime,p∉S0→¬p∣d0.natAbs→
      letI:Fact p.Prime:=⟨hp⟩
      let x:ZMod p:=P 0
      let y:ZMod p:=P 1
      let w:ZMod p:=P 2
      let l:ZMod p:=P 3
      (x+y≠0∨w+l≠0)∧
      ((x+y)*(y+w)≠0∨(x+y)*(x-y)+(w+l)*(w-l)≠0∨(w+l)*(x+l)≠0)∧
      ((x+y)*(x-y)≠0∨(w+l)*(w-l)≠0)):
    Nonempty (Prepared P d0 S0 e0 es ars brs):=by
  obtain ⟨e,ar,br,Hsmall,Hearly,Hbox⟩:=first_boxes P d0 S0 e0 es ars brs he0 hLarge hAxis hInitial
  let x:=P 0;let y:=P 1;let w:=P 2;let l:=P 3;let z:=P 4
  have huQ:(x:ℚ)+y≠0:=by exact_mod_cast hu
  have hvQ:(w:ℚ)+l≠0:=by exact_mod_cast hv
  have hsQ:(x:ℚ)+y+((w:ℚ)+l)≠0:=by rw [←add_assoc];exact_mod_cast hs
  have hKQ:((x:ℚ)+y)*((x:ℚ)-y)^2+((w:ℚ)+l)*((w:ℚ)-l)^2≠0:=by exact_mod_cast hK
  obtain ⟨bad,hbad⟩:=finite_bad_with_extra (x:ℚ) (y:ℚ) (w:ℚ) (l:ℚ) (z:ℚ) huQ hvQ hsQ hKQ
  have PE:∀ p:ℕ,(![x,y,w,l,z]:Fin 5→ZMod p)=(fun i=>(P i:ZMod p)):=by
    intro p;funext i;fin_cases i <;> rfl
  have Hbox' (p:ℕ)(hp:p.Prime)(h:p∉S0)(a b:ℤ)
      (ha:((p^e p:ℕ):ℤ)∣a-ar p)(hb:((p^e p:ℕ):ℤ)∣b-br p):
      letI:Fact p.Prime:=⟨hp⟩
      let P':Fin 5→ZMod p:=![x,y,w,l,z]
      let Q:=rawFirst P' (a:ZMod p) (b:ZMod p)
      rawD P' (a:ZMod p) (b:ZMod p)≠0∧Q 0+Q 2≠0∧(Q 1+Q 3≠0∨Q 0-Q 2≠0):=by
    rw [PE]
    exact Hbox p hp h a b ha hb
  obtain ⟨a,b,ha,hG,hab,hSmall,hEarly,S1,hsub,hdinc,hin,hAt,hDaxis⟩:=
    select law x y w l z d0 S0 hS hLarge hC hd0 hu hv hs hyw hK es ars brs e0 e ar br Hsmall Hearly Hbox' bad
  let R:=firstQ (x:ℚ) (y:ℚ) (w:ℚ) (l:ℚ) (z:ℚ) (a:ℚ) (b:ℚ)
  obtain ⟨hD,hB,hA,hV,hk,hEx⟩:=hbad (a:ℚ) (b:ℚ) (by exact_mod_cast ha) hab
  change R 0+R 2≠0 at hB
  change R 1+R 3≠0 at hA
  change R 1+R 4≠0 at hV
  change secondK R≠0 at hk
  change R 1+R 4-R 3≠0 at hEx
  let Q:=rawFirst P a b
  have ER (i:Fin 5):(Q i:ℚ)=R i:=by
    fin_cases i <;> simp [Q,rawFirst,R,D5RayFirstGCDBox.Yscaled,firstQ,firstD,firstJ,x,y,w,l,z,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow]
  have hCQ:(x:ℚ)^3+(y:ℚ)^3+(w:ℚ)^3+(l:ℚ)^3+(z:ℚ)^3=0:=by exact_mod_cast hC
  have hCY:cube Q=0:=by
    have E:=first_cubic (x:ℚ) (y:ℚ) (w:ℚ) (l:ℚ) (z:ℚ) (a:ℚ) (b:ℚ) hCQ
    change R 0^3+R 1^3+R 2^3+R 3^3+R 4^3=0 at E
    simp only [←ER,←Int.cast_pow,←Int.cast_add] at E
    exact_mod_cast E
  refine ⟨⟨a,b,S1,hSmall,hEarly,hdinc,?_,?_,?_,?_,hCY,?_⟩⟩
  · intro p hp hs hS
    have H:=hin p hp hs hS;rw [PE] at H;exact H
  · intro p hp hs
    have H:=hAt p hp hs;rw [PE] at H;exact H
  · intro p hp hs
    have H:=hDaxis p hp hs;rw [PE] at H;exact H
  · unfold firstD at hD;exact_mod_cast hD
  · refine ⟨?_,?_,?_,?_,?_⟩
    · intro E;apply hB;rw [←ER,←ER,←Int.cast_add,E,Int.cast_zero]
    · intro E;apply hA;rw [←ER,←ER,←Int.cast_add,E,Int.cast_zero]
    · intro E;apply hV;rw [←ER,←ER,←Int.cast_add,E,Int.cast_zero]
    · intro E
      change (Q 0+Q 2)*(Q 0-Q 2)^2+(Q 1+Q 4)*(Q 1-Q 4)^2=0 at E
      apply hk;unfold secondK;simp only [←ER,←Int.cast_add,←Int.cast_sub,←Int.cast_mul,←Int.cast_pow,E,Int.cast_zero]
    · intro E;apply hEx;rw [←ER,←ER,←ER,←Int.cast_add,←Int.cast_sub,E,Int.cast_zero]
#print axioms prepare
end D5AtlasRawFirstPrepare

