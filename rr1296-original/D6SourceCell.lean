import D6SourceHighFix
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts
variable {I A K:Type*}[Fintype I][CommRing A][Field K]
inductive Cell (I A:Type*) where
 | plain : A→Cell I A
 | localized : Port I A→Cell I A
def toPort : Cell I A→Port I A
 | .plain a=>pConst a
 | .localized p=>p
def add (d:I→A)(x y:Cell I A):Cell I A:=
 match x,y with
 | .plain a,.plain b=>.plain (a+b)
 | _,_=>.localized (pAdd d (toPort x) (toPort y))
def neg (x:Cell I A):Cell I A:=
 match x with
 | .plain a=>.plain (-a)
 | .localized p=>.localized (pNeg p)
def mul (x y:Cell I A):Cell I A:=
 match x,y with
 | .plain a,.plain b=>.plain (a*b)
 | _,_=>.localized (pMul (toPort x) (toPort y))
def truthful [DecidableEq A] : Cell I A→Bool
 | .plain a=>decide (a≠0)
 | .localized _=>true
def mvTerm [DecidableEq A] (x y:Cell I A):Cell I A:=
 if truthful x && truthful y then mul x y else .plain 0
theorem cell_add_value (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(x y:Cell I A):
 value φ d (toPort (add d x y))=value φ d (toPort x)+value φ d (toPort y):=by
 cases x <;> cases y <;> simp [add,toPort,value_add φ d _ _ hd,value_const,map_add]
theorem cell_mul_value (φ:A→+*K)(d:I→A)(x y:Cell I A):
 value φ d (toPort (mul x y))=value φ d (toPort x)*value φ d (toPort y):=by
 cases x <;> cases y <;> simp [mul,toPort,value_mul,value_const,map_mul]
lemma false_value [DecidableEq A](φ:A→+*K)(d:I→A)(x:Cell I A)(h:truthful x=false):
 value φ d (toPort x)=0:=by
 cases x <;> simp_all [truthful,toPort,value_const]
theorem mvTerm_value [DecidableEq A](φ:A→+*K)(d:I→A)(x y:Cell I A):
 value φ d (toPort (mvTerm x y))=value φ d (toPort x)*value φ d (toPort y):=by
 unfold mvTerm
 cases hx:truthful x <;> cases hy:truthful y
 · rw [false_value φ d x hx]; simp [hx,hy,toPort,value_const]
 · rw [false_value φ d x hx]; simp [hx,hy,toPort,value_const]
 · rw [false_value φ d y hy]; simp [hx,hy,toPort,value_const]
 · simp [hx,hy,cell_mul_value]
#print axioms cell_add_value
#print axioms mvTerm_value
end AtlasD6SourceCell