import Lean
namespace RR1296D3FractionPairCore
open Lean.Grind
variable {S K F : Type} [CommRing S] [Field K] [Field F]
structure Hom (S R : Type) [CommRing S] [CommRing R] where
 f : S → R
 map0 : f 0=0
 map1 : f 1=1
 mapAdd : ∀ a b, f (a+b)=f a+f b
 mapMul : ∀ a b, f (a*b)=f a*f b

def Lift (f:Hom S K)(g:Hom S F)(x:K)(y:F) : Prop :=
 ∃ a d:S, f.f d≠0 ∧ g.f d≠0 ∧ f.f a=f.f d*x ∧ g.f a=g.f d*y

theorem lift_add (f:Hom S K)(g:Hom S F){a b:K}{A B:F}
 (ha:Lift f g a A)(hb:Lift f g b B):Lift f g (a+b) (A+B):=by
 obtain ⟨x,d,hd,hD,hx,hX⟩:=ha
 obtain ⟨y,e,he,hE,hy,hY⟩:=hb
 refine ⟨x*e+y*d,d*e,?_,?_,?_,?_⟩
 · rw [f.mapMul];grind
 · rw [g.mapMul];grind
 · rw [f.mapAdd,f.mapMul,f.mapMul,f.mapMul,hx,hy];grind
 · rw [g.mapAdd,g.mapMul,g.mapMul,g.mapMul,hX,hY];grind

theorem lift_mul (f:Hom S K)(g:Hom S F){a b:K}{A B:F}
 (ha:Lift f g a A)(hb:Lift f g b B):Lift f g (a*b) (A*B):=by
 obtain ⟨x,d,hd,hD,hx,hX⟩:=ha
 obtain ⟨y,e,he,hE,hy,hY⟩:=hb
 refine ⟨x*y,d*e,?_,?_,?_,?_⟩
 · rw [f.mapMul];grind
 · rw [g.mapMul];grind
 · rw [f.mapMul,f.mapMul,hx,hy];grind
 · rw [g.mapMul,g.mapMul,hX,hY];grind

theorem lift_inv (f:Hom S K)(g:Hom S F){a:K}{A:F}
 (ha:Lift f g a A)(hna:a≠0)(hNA:A≠0):Lift f g a⁻¹ A⁻¹:=by
 obtain ⟨x,d,hd,hD,hx,hX⟩:=ha
 refine ⟨d,x,?_,?_,?_,?_⟩
 · rw [hx];grind
 · rw [hX];grind
 · rw [hx];have H:=Field.mul_inv_cancel hna;grind
 · rw [hX];have H:=Field.mul_inv_cancel hNA;grind

theorem lift_zero_left (f:Hom S K)(g:Hom S F)
 (hf:Function.Injective f.f){a:K}{A:F}(ha:Lift f g a A)
 (h:a=0):A=0:=by
 obtain ⟨x,d,hd,hD,hx,hX⟩:=ha
 rw [h] at hx
 have hx0:f.f x=f.f 0:=by rw [f.map0];grind
 have E:x=0:=hf hx0
 rw [E,g.map0] at hX
 grind

theorem lift_nonzero_left (f:Hom S K)(g:Hom S F)
 (hf:Function.Injective f.f){a:K}{A:F}(ha:Lift f g a A)
 (h:A≠0):a≠0:=fun h0=>h (lift_zero_left f g hf ha h0)

#print axioms lift_add
#print axioms lift_mul
#print axioms lift_inv
#print axioms lift_zero_left
#print axioms lift_nonzero_left

theorem lift_integral (f:Hom S K)(g:Hom S F)(a:S):Lift f g (f.f a) (g.f a):=by
 refine ⟨a,1,?_,?_,?_,?_⟩
 · rw [f.map1];exact Ne.symm Field.zero_ne_one
 · rw [g.map1];exact Ne.symm Field.zero_ne_one
 · rw [f.map1];grind
 · rw [g.map1];grind

theorem lift_zero (f:Hom S K)(g:Hom S F):Lift f g 0 0:=by
 have h:=lift_integral f g 0
 rwa [f.map0,g.map0] at h
theorem lift_one (f:Hom S K)(g:Hom S F):Lift f g 1 1:=by
 have h:=lift_integral f g 1
 rwa [f.map1,g.map1] at h

theorem map_neg' {R:Type}[CommRing R](f:Hom S R)(a:S):f.f (-a)= -f.f a:=by
 have h:f.f (a+(-a))=f.f a+f.f (-a):=f.mapAdd a (-a)
 have H:a+(-a)=0:=by grind
 rw [H,f.map0] at h
 grind

theorem lift_neg (f:Hom S K)(g:Hom S F){a:K}{A:F}(ha:Lift f g a A):Lift f g (-a) (-A):=by
 obtain ⟨x,d,hd,hD,hx,hX⟩:=ha
 refine ⟨-x,d,hd,hD,?_,?_⟩
 · rw [map_neg',hx];grind
 · rw [map_neg',hX];grind

theorem lift_sub (f:Hom S K)(g:Hom S F){a b:K}{A B:F}
 (ha:Lift f g a A)(hb:Lift f g b B):Lift f g (a-b) (A-B):=by
 have h:=lift_add f g ha (lift_neg f g hb)
 have h1:a+(-b)=a-b:=by grind
 have h2:A+(-B)=A-B:=by grind
 rwa [h1,h2] at h

theorem lift_pow (f:Hom S K)(g:Hom S F){a:K}{A:F}(ha:Lift f g a A)(n:Nat):Lift f g (a^n) (A^n):=by
 induction n with
 | zero => simpa only [Semiring.pow_zero] using lift_one f g
 | succ n ih => simpa only [Semiring.pow_succ] using lift_mul f g ih ha

theorem lift_same_left (f:Hom S K)(g:Hom S F)(hf:Function.Injective f.f)
 {a:K}{A B:F}(ha:Lift f g a A)(hb:Lift f g a B):A=B:=by
 have h:=lift_sub f g ha hb
 have h0:a-a=0:=by grind
 have e:=lift_zero_left f g hf h h0
 grind

#print axioms lift_integral
#print axioms lift_zero
#print axioms lift_one
#print axioms map_neg'
#print axioms lift_neg
#print axioms lift_sub
#print axioms lift_pow
#print axioms lift_same_left

/-- A ring circuit with explicit inversion gates, checked on both realizations.
    Every expression corresponds to a uniquely determined sampled value. -/
inductive Expr (ι : Type) where
 | zero
 | one
 | var (j : ι)
 | neg (a : Expr ι)
 | add (a b : Expr ι)
 | mul (a b : Expr ι)
 | inv (a : Expr ι)

def eval {ι R:Type}[Field R](v:ι→R):Expr ι→R
 | .zero => 0
 | .one => 1
 | .var j => v j
 | .neg a => -(eval v a)
 | .add a b => eval v a+eval v b
 | .mul a b => eval v a*eval v b
 | .inv a => (eval v a)⁻¹

def valid {ι R:Type}[Field R](v:ι→R):Expr ι→Prop
 | .zero => True
 | .one => True
 | .var _ => True
 | .neg a => valid v a
 | .add a b => valid v a ∧ valid v b
 | .mul a b => valid v a ∧ valid v b
 | .inv a => valid v a ∧ eval v a≠0

/-- All real inverse gates are automatically legal if sampled inverse
    gates are legal. This is proved simultaneously with the paired lift. -/
theorem eval_lift_valid {ι:Type}(f:Hom S K)(g:Hom S F)
 (hf:Function.Injective f.f)(v:ι→K)(w:ι→F)
 (hvw:∀ j,Lift f g (v j) (w j))(e:Expr ι)
 (hw:valid w e):valid v e ∧ Lift f g (eval v e) (eval w e):=by
 induction e with
 | zero => exact ⟨True.intro,lift_zero f g⟩
 | one => exact ⟨True.intro,lift_one f g⟩
 | var j => exact ⟨True.intro,hvw j⟩
 | neg a ih =>
    have H:=ih hw
    exact ⟨H.1,lift_neg f g H.2⟩
 | add a b ihA ihB =>
    obtain ⟨ha,hb⟩:=hw
    have A:=ihA ha
    have B:=ihB hb
    exact ⟨⟨A.1,B.1⟩,lift_add f g A.2 B.2⟩
 | mul a b ihA ihB =>
    obtain ⟨ha,hb⟩:=hw
    have A:=ihA ha
    have B:=ihB hb
    exact ⟨⟨A.1,B.1⟩,lift_mul f g A.2 B.2⟩
 | inv a ih =>
    obtain ⟨ha,hna⟩:=hw
    have A:=ih ha
    have nqa:=lift_nonzero_left f g hf A.2 hna
    exact ⟨⟨A.1,nqa⟩,lift_inv f g A.2 nqa hna⟩

theorem eval_nonzero_of_sample {ι:Type}(f:Hom S K)(g:Hom S F)
 (hf:Function.Injective f.f)(v:ι→K)(w:ι→F)
 (hvw:∀ j,Lift f g (v j) (w j))(e:Expr ι)
 (hw:valid w e)(hn:eval w e≠0):eval v e≠0:=
 lift_nonzero_left f g hf (eval_lift_valid f g hf v w hvw e hw).2 hn

#print axioms eval_lift_valid
#print axioms eval_nonzero_of_sample
end RR1296D3FractionPairCore
