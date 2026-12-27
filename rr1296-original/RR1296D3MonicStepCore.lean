import Lean
namespace RR1296D3MonicStepCore
open Lean.Grind
variable {R:Type}[CommRing R]

/-- Ascending coefficient order, explicit Horner evaluation. -/
def ev (s:R):List R→R
 | []=>0
 | a::t=>a+s*ev s t

def init : List R→List R
 | []=>[]
 | [_]=>[]
 | a::b::t=>a::init (b::t)

def top : List R→R
 | []=>0
 | [a]=>a
 | _::b::t=>top (b::t)

/-- No truncation is hidden: both lists must have equal length. -/
def subScale (k:R):List R→List R→List R
 | a::as,b::bs=>(a-k*b)::subScale k as bs
 | _,_=>[]

theorem init_len (a:List R): (init a).length=a.length-1:=by
 induction a with
 | nil => rfl
 | cons x xs ih =>
   cases xs with
   | nil => rfl
   | cons y ys =>
     simp only [init,List.length_cons] at ih ⊢
     omega

theorem ev_split (s:R)(a:List R):
 ev s a=ev s (init a)+top a*s^(a.length-1):=by
 induction a with
 | nil => simp [ev,init,top];grind
 | cons x xs ih =>
   cases xs with
   | nil => simp [ev,init,top];grind
   | cons y ys =>
     simp only [ev,init,top,List.length_cons] at ih ⊢
     have H:ys.length+1-1=ys.length:=by omega
     have E:ys.length+1+1-1=ys.length+1:=by omega
     rw [H] at ih
     rw [E,Semiring.pow_succ]
     grind

theorem subScale_len (k:R)(a b:List R)(h:a.length=b.length):
 (subScale k a b).length=a.length:=by
 induction a generalizing b with
 | nil => rfl
 | cons x xs ih =>
   cases b with
   | nil => simp at h
   | cons y ys =>
     simp only [List.length_cons] at h
     simp only [subScale,List.length_cons,ih ys (by omega)]

theorem ev_subScale (s k:R)(a b:List R)(h:a.length=b.length):
 ev s (subScale k a b)=ev s a-k*ev s b:=by
 induction a generalizing b with
 | nil =>
   cases b with
   | nil => simp [ev,subScale];grind
   | cons y ys => simp at h
 | cons x xs ih =>
   cases b with
   | nil => simp at h
   | cons y ys =>
     simp only [List.length_cons] at h
     simp only [subScale,ev,ih ys (by omega)]
     grind

/-- Multiplication by X modulo a monic polynomial X^n+d(X).
    d and a are both ascending lists of length n. -/
def shiftStep (a d:List R):List R := subScale (top a) (0::init a) d

theorem shift_len (a d:List R)(hn:a.length>0)(h:a.length=d.length):
 (shiftStep a d).length=a.length:=by
 have E:(0::init a).length=d.length:=by
   simp only [List.length_cons,init_len]
   omega
 rw [shiftStep,subScale_len _ _ _ E]
 omega

theorem shift_eval (s:R)(a d:List R)(hn:a.length>0)(h:a.length=d.length):
 ev s (shiftStep a d)=s*ev s a-top a*(s^a.length+ev s d):=by
 have E:((0:R)::init a).length=d.length:=by
   simp only [List.length_cons,init_len]
   omega
 rw [shiftStep,ev_subScale _ _ _ _ E]
 have H:=ev_split s a
 have P:a.length=(a.length-1)+1:=by omega
 have Q:s^a.length=s^(a.length-1)*s:=by
   calc
    _ = s^((a.length-1)+1) := congrArg (fun n:Nat=>s^n) P
    _ = _ := Semiring.pow_succ s _
 rw [Q]
 simp only [ev]
 grind

theorem shift_at_root (s:R)(a d:List R)(hn:a.length>0)(h:a.length=d.length)
 (hr:s^a.length+ev s d=0):
 ev s (shiftStep a d)=s*ev s a:=by
 rw [shift_eval s a d hn h,hr];grind

#print axioms init_len
#print axioms ev_split
#print axioms subScale_len
#print axioms ev_subScale
#print axioms shift_len
#print axioms shift_eval
#print axioms shift_at_root

def shiftIter (a d:List R):Nat→List R
 | 0=>a
 | n+1=>shiftStep (shiftIter a d n) d

theorem iter_len (a d:List R)(hn:a.length>0)(h:a.length=d.length)(n:Nat):
 (shiftIter a d n).length=a.length:=by
 induction n with
 | zero => rfl
 | succ n ih =>
   rw [shiftIter,shift_len _ _ (by omega) (by omega),ih]

theorem iter_root (s:R)(a d:List R)(hn:a.length>0)(h:a.length=d.length)
 (hr:s^a.length+ev s d=0)(n:Nat):
 ev s (shiftIter a d n)=s^n*ev s a:=by
 induction n with
 | zero => simp [shiftIter,Semiring.pow_zero];grind
 | succ n ih =>
   have E:=iter_len a d hn h n
   have H:s^(shiftIter a d n).length+ev s d=0:=by rwa [E]
   rw [shiftIter,shift_at_root _ _ _ (by omega) (by omega) H,ih,Semiring.pow_succ]
   grind

def scale (k:R):List R→List R
 | []=>[]
 | a::as=>(k*a)::scale k as

theorem scale_len (k:R)(a:List R):(scale k a).length=a.length:=by
 induction a with
 | nil=>rfl
 | cons x xs ih=>simp [scale,ih]

theorem ev_scale (s k:R)(a:List R):ev s (scale k a)=k*ev s a:=by
 induction a with
 | nil=>simp [scale,ev];grind
 | cons x xs ih=>simp only [scale,ev,ih];grind

theorem ev_zeros (s:R)(n:Nat):ev s (List.replicate n 0)=0:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp [List.replicate_succ,ev,ih];grind

/-- Horner multiplication in a monic quotient, any degree. -/
def mulRem (a d:List R):List R→List R
 | []=>List.replicate d.length 0
 | b::bs=>subScale (-1) (scale b a) (shiftStep (mulRem a d bs) d)

theorem mulRem_len (a d b:List R)(hn:a.length>0)(h:a.length=d.length):
 (mulRem a d b).length=a.length:=by
 induction b with
 | nil=>simp [mulRem,h]
 | cons x xs ih=>
   have H:(shiftStep (mulRem a d xs) d).length=a.length:=by
     rw [shift_len _ _ (by omega) (by omega),ih]
   have E:(scale x a).length=(shiftStep (mulRem a d xs) d).length:=by rw [scale_len,H]
   rw [mulRem,subScale_len _ _ _ E,scale_len]

theorem mulRem_root (s:R)(a d b:List R)(hn:a.length>0)(h:a.length=d.length)
 (hr:s^a.length+ev s d=0):
 ev s (mulRem a d b)=ev s a*ev s b:=by
 induction b with
 | nil=>simp [mulRem,ev_zeros,ev];grind
 | cons x xs ih=>
   have E:=mulRem_len a d xs hn h
   have H:(shiftStep (mulRem a d xs) d).length=a.length:=by
     rw [shift_len _ _ (by omega) (by omega),E]
   have J:(scale x a).length=(shiftStep (mulRem a d xs) d).length:=by rw [scale_len,H]
   have H0:s^(mulRem a d xs).length+ev s d=0:=by rwa [E]
   rw [mulRem,ev_subScale _ _ _ _ J,ev_scale,
     shift_at_root _ _ _ (by omega) (by omega) H0,ih]
   simp only [ev]
   grind

#print axioms iter_len
#print axioms iter_root
#print axioms scale_len
#print axioms ev_scale
#print axioms ev_zeros
#print axioms mulRem_len
#print axioms mulRem_root

/-- Stronger than agreement at roots: a genuine multiple of the
    same monic polynomial is removed at every multiplication. -/
theorem mulRem_congr (s:R)(a d b:List R)(hn:a.length>0)(h:a.length=d.length):
 ∃ q:R, ev s (mulRem a d b)=ev s a*ev s b+q*(s^a.length+ev s d):=by
 induction b with
 | nil=>refine ⟨0,?_⟩;simp [mulRem,ev_zeros,ev];grind
 | cons x xs ih=>
   obtain ⟨q,hq⟩:=ih
   have E:=mulRem_len a d xs hn h
   have H:(shiftStep (mulRem a d xs) d).length=a.length:=by
     rw [shift_len _ _ (by omega) (by omega),E]
   have J:(scale x a).length=(shiftStep (mulRem a d xs) d).length:=by rw [scale_len,H]
   refine ⟨s*q-top (mulRem a d xs),?_⟩
   rw [mulRem,ev_subScale _ _ _ _ J,ev_scale,
      shift_eval _ _ _ (by omega) (by omega),E,hq]
   simp only [ev]
   grind

def unitVec (n:Nat):List R := 1::List.replicate (n-1) 0
theorem unitVec_len (n:Nat)(hn:n>0):(unitVec (R:=R) n).length=n:=by
 simp [unitVec];omega
theorem unitVec_eval (s:R)(n:Nat):ev s (unitVec n)=1:=by
 simp [unitVec,ev,ev_zeros];grind

def powRem (a d:List R):Nat→List R
 | 0=>unitVec a.length
 | n+1=>mulRem (powRem a d n) d a

theorem powRem_len (a d:List R)(hn:a.length>0)(h:a.length=d.length)(n:Nat):
 (powRem a d n).length=a.length:=by
 induction n with
 | zero=>exact unitVec_len _ hn
 | succ n ih=>rw [powRem,mulRem_len _ _ _ (by omega) (by omega),ih]

theorem powRem_congr (s:R)(a d:List R)(hn:a.length>0)(h:a.length=d.length)(n:Nat):
 ∃ q:R, ev s (powRem a d n)=(ev s a)^n+q*(s^a.length+ev s d):=by
 induction n with
 | zero=>refine ⟨0,?_⟩;simp [powRem,unitVec_eval,Semiring.pow_zero];grind
 | succ n ih=>
   obtain ⟨q,hq⟩:=ih
   have E:=powRem_len a d hn h n
   obtain ⟨r,hr⟩:=mulRem_congr s (powRem a d n) d a (by omega) (by omega)
   rw [E,hq] at hr
   refine ⟨q*ev s a+r,?_⟩
   rw [powRem,hr,Semiring.pow_succ]
   grind

theorem iter_congr (s:R)(a d:List R)(hn:a.length>0)(h:a.length=d.length)(n:Nat):
 ∃ q:R, ev s (shiftIter a d n)=s^n*ev s a+q*(s^a.length+ev s d):=by
 induction n with
 | zero=>refine ⟨0,?_⟩;simp [shiftIter,Semiring.pow_zero];grind
 | succ n ih=>
   obtain ⟨q,hq⟩:=ih
   have E:=iter_len a d hn h n
   refine ⟨s*q-top (shiftIter a d n),?_⟩
   rw [shiftIter,shift_eval _ _ _ (by omega) (by omega),E,hq,Semiring.pow_succ]
   grind

/-- Actual chart monomial reduction X^a Z^b modulo a monic D:
    coefficient list has degree below D and exact quotient relation. -/
def monoRem (z d:List R)(a b:Nat):List R := shiftIter (powRem z d b) d a
theorem monoRem_len (z d:List R)(hn:z.length>0)(h:z.length=d.length)(a b:Nat):
 (monoRem z d a b).length=z.length:=by
 have E:=powRem_len z d hn h b
 rw [monoRem,iter_len _ _ (by omega) (by omega),E]

theorem monoRem_congr (s:R)(z d:List R)(hn:z.length>0)(h:z.length=d.length)(a b:Nat):
 ∃ q:R, ev s (monoRem z d a b)=s^a*(ev s z)^b+q*(s^z.length+ev s d):=by
 have E:=powRem_len z d hn h b
 obtain ⟨q,hq⟩:=powRem_congr s z d hn h b
 obtain ⟨r,hr⟩:=iter_congr s (powRem z d b) d (by omega) (by omega) a
 rw [E,hq] at hr
 refine ⟨s^a*q+r,?_⟩
 rw [monoRem,hr]
 grind

#print axioms mulRem_congr
#print axioms unitVec_len
#print axioms unitVec_eval
#print axioms powRem_len
#print axioms powRem_congr
#print axioms iter_congr
#print axioms monoRem_len
#print axioms monoRem_congr

variable {S:Type}[CommRing S]
structure CoeffHom (R S:Type)[CommRing R][CommRing S] where
 f:R→S
 zero:f 0=0
 one:f 1=1
 sub:∀ a b,f (a-b)=f a-f b
 mul:∀ a b,f (a*b)=f a*f b

theorem map_init (f:CoeffHom R S)(a:List R):
 (init a).map f.f=init (a.map f.f):=by
 induction a with
 | nil=>rfl
 | cons x xs ih=>
   cases xs with
   | nil=>rfl
   | cons y ys=>simp only [init,List.map_cons] at ih ⊢;rw [ih]

theorem map_top (f:CoeffHom R S)(a:List R):f.f (top a)=top (a.map f.f):=by
 induction a with
 | nil=>exact f.zero
 | cons x xs ih=>
   cases xs with
   | nil=>rfl
   | cons y ys=>simpa only [top,List.map_cons] using ih

theorem map_subScale (f:CoeffHom R S)(k:R)(a b:List R):
 (subScale k a b).map f.f=subScale (f.f k) (a.map f.f) (b.map f.f):=by
 induction a generalizing b with
 | nil=>rfl
 | cons x xs ih=>
   cases b with
   | nil=>rfl
   | cons y ys=>simp only [subScale,List.map_cons,f.sub,f.mul,ih ys]

theorem map_shift (f:CoeffHom R S)(a d:List R):
 (shiftStep a d).map f.f=shiftStep (a.map f.f) (d.map f.f):=by
 simp only [shiftStep,map_subScale,map_top,List.map_cons,f.zero,map_init]

theorem map_iter (f:CoeffHom R S)(a d:List R)(n:Nat):
 (shiftIter a d n).map f.f=shiftIter (a.map f.f) (d.map f.f) n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [shiftIter,map_shift,ih]

theorem map_scale (f:CoeffHom R S)(k:R)(a:List R):
 (scale k a).map f.f=scale (f.f k) (a.map f.f):=by
 induction a with
 | nil=>rfl
 | cons x xs ih=>simp only [scale,List.map_cons,f.mul,ih]

theorem map_neg_one (f:CoeffHom R S):f.f (-1)= -1:=by
 have a:(0:R)-1= -1:=by grind
 have h:=f.sub 0 1
 rw [a,f.zero,f.one] at h
 grind

theorem map_mulRem (f:CoeffHom R S)(a d b:List R):
 (mulRem a d b).map f.f=mulRem (a.map f.f) (d.map f.f) (b.map f.f):=by
 induction b with
 | nil=>simp [mulRem,f.zero]
 | cons x xs ih=>simp only [mulRem,List.map_cons,map_subScale,map_neg_one,map_scale,map_shift,ih]

theorem map_unitVec (f:CoeffHom R S)(n:Nat):
 (unitVec (R:=R) n).map f.f=unitVec (R:=S) n:=by
 simp [unitVec,f.zero,f.one]

theorem map_powRem (f:CoeffHom R S)(a d:List R)(n:Nat):
 (powRem a d n).map f.f=powRem (a.map f.f) (d.map f.f) n:=by
 induction n with
 | zero=>simp [powRem,map_unitVec]
 | succ n ih=>simp only [powRem,map_mulRem,ih]

theorem map_monoRem (f:CoeffHom R S)(z d:List R)(a b:Nat):
 (monoRem z d a b).map f.f=monoRem (z.map f.f) (d.map f.f) a b:=by
 simp only [monoRem,map_iter,map_powRem]

#print axioms map_init
#print axioms map_top
#print axioms map_subScale
#print axioms map_shift
#print axioms map_iter
#print axioms map_scale
#print axioms map_neg_one
#print axioms map_mulRem
#print axioms map_unitVec
#print axioms map_powRem
#print axioms map_monoRem
end RR1296D3MonicStepCore
