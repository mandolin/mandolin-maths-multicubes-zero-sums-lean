import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Ring.Pi
namespace RR1296D4B2ActualPivotReduction
set_option maxHeartbeats 300000
def gbar {R:Type*}[CommRing R](a:Fin 6→R):Fin 6→R:=![
 a 0^2-a 3^2-2*(a 1*a 2-a 4*a 5),
 2*(a 2^2-a 5^2)-(a 0*a 1-a 3*a 4),
 a 1^2-a 4^2-(a 0*a 2-a 3*a 5),
 2*a 0*a 3-2*(a 1*a 5+a 4*a 2),
 4*a 2*a 5-(a 0*a 4+a 3*a 1),
 2*a 1*a 4-(a 0*a 5+a 3*a 2)]
def glo {R:Type*}(a:Fin 6→R):Fin 3→R:=![a 0,a 1,a 2]
def ghi {R:Type*}(a:Fin 6→R):Fin 3→R:=![a 3,a 4,a 5]
def gm3 {R:Type*}[CommRing R](a b:Fin 3→R):Fin 3→R:=![a 0*b 0+2*(a 1*b 2+a 2*b 1),a 0*b 1+a 1*b 0+2*a 2*b 2,a 0*b 2+a 1*b 1+a 2*b 0]
def gm6 {R:Type*}[CommRing R](a b:Fin 6→R):Fin 6→R:=
 let r:=gm3 (glo a) (glo b)-gm3 (ghi a) (ghi b)
 let s:=gm3 (glo a) (ghi b)+gm3 (ghi a) (glo b)
 ![r 0,r 1,r 2,s 0,s 1,s 2]
def gt {R:Type*}[CommRing R](a:Fin 6→R):Fin 6→R:=gm6 a (gbar a)
def gn {R:Type*}[CommRing R](a:Fin 6→R):R:=(gt a 0)^2+(gt a 3)^2
def gadj {R:Type*}[CommRing R](a:Fin 6→R):Fin 6→R:=gm6 (gbar a) ![gt a 0,0,0,-gt a 3,0,0]
lemma map_gbar {R S:Type*}[CommRing R][CommRing S](f:R→+*S)(a:Fin 6→R)(k:Fin 6):
 f (gbar a k)=gbar (fun j=>f (a j)) k:=by
 fin_cases k <;> simp [gbar,map_add,map_sub,map_mul,map_pow,map_ofNat]
#print axioms map_gbar
lemma map_gm6 {R S:Type*}[CommRing R][CommRing S](f:R→+*S)(a b:Fin 6→R)(k:Fin 6):
 f (gm6 a b k)=gm6 (fun j=>f (a j)) (fun j=>f (b j)) k:=by
 fin_cases k <;> simp [gm6,gm3,glo,ghi,map_add,map_sub,map_mul,map_ofNat]
#print axioms map_gm6
lemma map_gt {R S:Type*}[CommRing R][CommRing S](f:R→+*S)(a:Fin 6→R)(k:Fin 6):
 f (gt a k)=gt (fun j=>f (a j)) k:=by
 unfold gt
 rw [map_gm6]
 have H:(fun j=>f (gbar a j))=gbar (fun j=>f (a j)):=by funext j;exact map_gbar f a j
 rw [H]
#print axioms map_gt
lemma map_norm {R S:Type*}[CommRing R][CommRing S](f:R→+*S)(a:Fin 6→R):
 f (gn a)=gn (fun k=>f (a k)):=by
 simp [gn,map_add,map_pow,map_gt]
#print axioms map_norm
lemma map_adj {R S:Type*}[CommRing R][CommRing S](f:R→+*S)(a:Fin 6→R)(k:Fin 6):
 f (gadj a k)=gadj (fun k=>f (a k)) k:=by
 unfold gadj
 rw [map_gm6]
 have H:(fun j=>f (gbar a j))=gbar (fun j=>f (a j)):=by funext j;exact map_gbar f a j
 have J:(fun j=>f (![gt a 0,0,0,-gt a 3,0,0] j))=![gt (fun k=>f (a k)) 0,0,0,-gt (fun k=>f (a k)) 3,0,0]:=by
  funext j;fin_cases j <;> simp [map_gt,map_neg,map_zero]
 rw [H,J]
#print axioms map_adj
end RR1296D4B2ActualPivotReduction





