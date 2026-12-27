import Lean
namespace RR1296D3SourceRemainderVectorsCore
open Lean.Grind
variable {R:Type}[CommRing R]

/-- Literal ascending coefficient row, no normalization beyond original monic divisor. -/
def ev (s:R):List R→R
| []=>0
| a::as=>a+s*ev s as

structure Params (R:Type) where
 u:R
 i:R
 x:Fin 4→R
 y:Fin 4→R
 half:R
 quarter:R
 invY1:R
 invX2:R
 delta:R
 invDelta:R

def weierD (p:Params R)(g:Nat):List R :=
 let c:=p.u^2*p.i*p.half
 if g=2 then [-c^2,0] else [c^2,c]

def quarticD (p:Params R)(g:Nat):List R :=
 let u:=p.u
 let m:R:=if g=6 then 1 else -1
 [u^2*p.half,m*(1+u+u^2*p.half),
  m^2*(2+u+u^2*p.half),m^3*(u+u^2)]

def quarticZ (p:Params R)(g:Nat):List R :=
 let u:=p.u
 let m:R:=if g=6 then 1 else -1
 [(-1-u*p.half-u^2*p.half),m*(-2-3*u*p.half-u^2),
  m^2*(-1-3*u*p.half-u^2),m^3*(-1-u^2*p.half)]

def variableD (p:Params R)(g:Fin 4):List R :=
 if g.val=0 then [p.y 0,0,0]
 else if g.val=1 then [p.invY1,0,0]
 else if g.val=2 then [1,0,0,2*p.y 2,0,0]
 else [p.delta,0,0,0,0,0]

def variableHead (p:Params R)(g:Fin 2):List R :=
 if g.val=0 then [p.x 0,0,0] else [0,0,-p.x 1]

def activeC (p:Params R)(g:Fin 2):R := if g.val=0 then 2*p.y 2 else 0
def activeD (p:Params R)(g:Fin 2):R := if g.val=0 then 1 else p.delta
def activeDinv (p:Params R)(g:Fin 2):R := if g.val=0 then 1 else p.invDelta
def activeK (p:Params R)(g:Fin 2):R := if g.val=0 then p.invX2 else p.x 3

def sexticD (p:Params R)(g:Fin 2):List R :=
 [activeD p g,0,0,activeC p g,0,0]
def bottomVec (p:Params R)(g:Fin 2):List R :=
 [-(activeD p g+1)*p.quarter,0,0,-activeC p g*p.quarter,0,0]
def invSqVec (p:Params R)(g:Fin 2):List R :=
 [0,-activeDinv p g*activeC p g,0,0,-activeDinv p g,0]
def kVec (p:Params R)(g:Fin 2):List R :=
 [activeK p g,0,0,0,0,0]

theorem weier_len (p:Params R)(g:Nat):(weierD p g).length=2:=by
 unfold weierD;split <;> rfl
theorem quartic_len (p:Params R)(g:Nat):(quarticD p g).length=4 ∧ (quarticZ p g).length=4:=⟨rfl,rfl⟩
theorem variable_len (p:Params R)(g:Fin 4):(variableD p g).length=(if g.val<2 then 3 else 6):=by
 have h:g.val=0∨g.val=1∨g.val=2∨g.val=3:=by omega
 rcases h with h|h|h|h
 all_goals simp [variableD,h]
theorem head_len (p:Params R)(g:Fin 2):(variableHead p g).length=3:=by
 unfold variableHead;split <;> rfl
theorem sextic_lengths (p:Params R)(g:Fin 2):
 (sexticD p g).length=6 ∧ (bottomVec p g).length=6 ∧
 (invSqVec p g).length=6 ∧ (kVec p g).length=6 :=⟨rfl,rfl,rfl,rfl⟩

theorem weier_exact (p:Params R)(g:Nat)(s:R):
 let c:=p.u^2*p.i*p.half
 s^2+ev s (weierD p g)=
 (if g=2 then s^2-c^2 else s^2+c*s+c^2):=by
 unfold weierD
 split <;> simp [ev] <;> grind

theorem quarticD_exact (p:Params R)(g:Nat)(s:R):
 let u:=p.u
 let m:R:=if g=6 then 1 else -1
 s^4+ev s (quarticD p g)=s^4+m^3*(u+u^2)*s^3+
  m^2*(2+u+u^2*p.half)*s^2+m*(1+u+u^2*p.half)*s+u^2*p.half:=by
 simp [quarticD,ev];grind

theorem quarticZ_exact (p:Params R)(g:Nat)(s:R):
 let u:=p.u
 let m:R:=if g=6 then 1 else -1
 ev s (quarticZ p g)= -1-u*p.half-u^2*p.half+
  m*(-2-3*u*p.half-u^2)*s+
  m^2*(-1-3*u*p.half-u^2)*s^2+
  m^3*(-1-u^2*p.half)*s^3:=by
 simp [quarticZ,ev];grind

theorem variableD_exact (p:Params R)(g:Fin 4)(s:R):
 s^(variableD p g).length+ev s (variableD p g)=
 (if g.val=0 then s^3+p.y 0 else if g.val=1 then s^3+p.invY1
  else if g.val=2 then s^6+2*p.y 2*s^3+1 else s^6+p.delta):=by
 have h:g.val=0∨g.val=1∨g.val=2∨g.val=3:=by omega
 rcases h with h|h|h|h
 all_goals simp [variableD,h,ev] <;> grind

theorem variableHead_exact (p:Params R)(g:Fin 2)(s:R):
 ev s (variableHead p g)=(if g.val=0 then p.x 0 else -p.x 1*s^2):=by
 unfold variableHead;split <;> simp [ev] <;> grind

theorem sexticD_exact (p:Params R)(g:Fin 2)(s:R):
 s^6+ev s (sexticD p g)=s^6+activeC p g*s^3+activeD p g:=by
 simp [sexticD,ev];grind

/-- Exact polynomial difference, independent of root specialization. -/
theorem bottom_congr (p:Params R)(g:Fin 2)(s:R):
 ev s (bottomVec p g)=p.quarter*(s^6-1)-
   p.quarter*(s^6+ev s (sexticD p g)):=by
 simp [bottomVec,sexticD,ev];grind

theorem invSq_exact (p:Params R)(g:Fin 2)(s:R):
 ev s (invSqVec p g)= -activeDinv p g*(s^4+activeC p g*s):=by
 simp [invSqVec,ev];grind

theorem kVec_exact (p:Params R)(g:Fin 2)(s:R):
 ev s (kVec p g)=activeK p g:=by
 simp [kVec,ev];grind

/-- Uses the actual denominator unit, not an arbitrary inverse branch. -/
theorem invSq_congr (p:Params R)(g:Fin 2)(s:R)
 (h:activeD p g*activeDinv p g=1):
 s^2*ev s (invSqVec p g)=1-activeDinv p g*(s^6+ev s (sexticD p g)):=by
 rw [invSq_exact,sexticD_exact]
 grind

#print axioms weier_len
#print axioms quartic_len
#print axioms variable_len
#print axioms head_len
#print axioms sextic_lengths
#print axioms weier_exact
#print axioms quarticD_exact
#print axioms quarticZ_exact
#print axioms variableD_exact
#print axioms variableHead_exact
#print axioms sexticD_exact
#print axioms bottom_congr
#print axioms invSq_exact
#print axioms kVec_exact
#print axioms invSq_congr

/-- Original G0,G1,G4,G5,G8, with exact integer index selectors. -/
def simpleJet (p:Params R)(g h a b:Nat):R :=
 if g=0 then if a=h then (-p.u*p.half)^b else 0
 else if g=1 then if 23-a-2*b=h then (p.u*p.half)^b else 0
 else if g=4 then if b=h then (-1)^a else 0
 else if g=5 then if b=h/2 then if a%3=h%2 then 1 else if a%3=2 then -1 else 0 else 0
 else if g=8 then if b=h then 1 else 0 else 0

variable {S:Type}[CommRing S]
structure CoeffHom (R S:Type)[CommRing R][CommRing S] where
 f:R→S
 zero:f 0=0
 one:f 1=1
 add:∀ a b,f (a+b)=f a+f b
 neg:∀ a,f (-a)= -f a
 sub:∀ a b,f (a-b)=f a-f b
 mul:∀ a b,f (a*b)=f a*f b
 pow:∀ (a:R)(n:Nat),f (a^n)=(f a)^n
 two:f 2=2
 three:f 3=3

def Params.map (f:CoeffHom R S)(p:Params R):Params S :=
 ⟨f.f p.u,f.f p.i,fun j=>f.f (p.x j),fun j=>f.f (p.y j),
 f.f p.half,f.f p.quarter,f.f p.invY1,f.f p.invX2,f.f p.delta,f.f p.invDelta⟩

theorem map_simple (f:CoeffHom R S)(p:Params R)(g h a b:Nat):
 f.f (simpleJet p g h a b)=simpleJet (p.map f) g h a b:=by
 have hn:2≠h%2:=by omega
 by_cases h0:g=0
 · by_cases H:a=h <;> simp [simpleJet,h0,H,Params.map,f.zero,f.neg,f.mul,f.pow]
 · by_cases h1:g=1
   · by_cases H:23-a-2*b=h <;> simp [simpleJet,h0,h1,H,Params.map,f.zero,f.mul,f.pow]
   · by_cases h4:g=4
     · by_cases H:b=h <;> simp [simpleJet,h0,h1,h4,H,f.zero,f.one,f.neg,f.pow]
     · by_cases h5:g=5
       · by_cases H:b=h/2 <;> by_cases I:a%3=h%2 <;> by_cases J:a%3=2 <;>
          simp [simpleJet,h0,h1,h4,h5,H,I,J,hn,f.zero,f.one,f.neg]
       · by_cases h8:g=8 <;> by_cases H:b=h <;>
          simp [simpleJet,h0,h1,h4,h5,h8,H,f.zero,f.one]

theorem map_weierD (f:CoeffHom R S)(p:Params R)(g:Nat):
 (weierD p g).map f.f=weierD (p.map f) g:=by
 unfold weierD
 split <;> simp_all [Params.map,f.zero,f.neg,f.pow,f.mul]

theorem map_quarticD (f:CoeffHom R S)(p:Params R)(g:Nat):
 (quarticD p g).map f.f=quarticD (p.map f) g:=by
 by_cases h:g=6 <;> simp [quarticD,h,Params.map,f.one,f.two,f.neg,f.add,f.pow,f.mul]

theorem map_quarticZ (f:CoeffHom R S)(p:Params R)(g:Nat):
 (quarticZ p g).map f.f=quarticZ (p.map f) g:=by
 by_cases h:g=6 <;> simp [quarticZ,h,Params.map,f.one,f.two,f.three,f.neg,f.sub,f.pow,f.mul]

theorem map_variableD (f:CoeffHom R S)(p:Params R)(g:Fin 4):
 (variableD p g).map f.f=variableD (p.map f) g:=by
 have h:g.val=0∨g.val=1∨g.val=2∨g.val=3:=by omega
 rcases h with h|h|h|h <;> simp [variableD,h,Params.map,f.zero,f.one,f.two,f.mul]

theorem map_variableHead (f:CoeffHom R S)(p:Params R)(g:Fin 2):
 (variableHead p g).map f.f=variableHead (p.map f) g:=by
 unfold variableHead
 split <;> simp_all [Params.map,f.zero,f.neg]

theorem map_sexticD (f:CoeffHom R S)(p:Params R)(g:Fin 2):
 (sexticD p g).map f.f=sexticD (p.map f) g:=by
 by_cases h:g.val=0 <;> simp [sexticD,activeC,activeD,h,Params.map,f.zero,f.one,f.two,f.mul]

theorem map_bottom (f:CoeffHom R S)(p:Params R)(g:Fin 2):
 (bottomVec p g).map f.f=bottomVec (p.map f) g:=by
 by_cases h:g.val=0 <;> simp [bottomVec,activeC,activeD,h,Params.map,f.zero,f.one,f.two,f.add,f.neg,f.mul]

theorem map_invSq (f:CoeffHom R S)(p:Params R)(g:Fin 2):
 (invSqVec p g).map f.f=invSqVec (p.map f) g:=by
 by_cases h:g.val=0 <;> simp [invSqVec,activeDinv,activeC,h,Params.map,f.zero,f.one,f.two,f.neg,f.mul]

theorem map_kVec (f:CoeffHom R S)(p:Params R)(g:Fin 2):
 (kVec p g).map f.f=kVec (p.map f) g:=by
 by_cases h:g.val=0 <;> simp [kVec,activeK,h,Params.map,f.zero]

#print axioms map_simple
#print axioms map_weierD
#print axioms map_quarticD
#print axioms map_quarticZ
#print axioms map_variableD
#print axioms map_variableHead
#print axioms map_sexticD
#print axioms map_bottom
#print axioms map_invSq
#print axioms map_kVec
end RR1296D3SourceRemainderVectorsCore
