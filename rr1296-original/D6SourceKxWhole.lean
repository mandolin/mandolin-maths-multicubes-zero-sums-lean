import D6SourceKxMul
import D6SourceStableCell
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts GammaActualKxLane GammaActualKxUnified GammaActualFixedOneReplay
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
structure SourceKx (I A:Type*) where
 c : Fin 6→Cell I A
 e : Cell I A
def SourceKx.port (x:SourceKx I A):PhysicalKx I A:=⟨toPort∘x.c,toPort x.e⟩
def SourceKx.read (φ:A→+*K)(d:I→A)(x:SourceKx I A):Pair K:=x.port.read φ d
def sourceKxMul (d:I→A)(u i q eu ei:Cell I A)(x y:SourceKx I A):SourceKx I A:=
 ⟨sourceKxLowMul d x.c y.c,sourceKxErrorProduct d u i q eu ei x.c y.c x.e y.e⟩
theorem sourceKxMul_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:Cell I A)(x y:SourceKx I A):
 (sourceKxMul d u i q eu ei x y).read φ d=
 times (value φ d (toPort u)) (value φ d (toPort i)) (value φ d (toPort q)) (value φ d (toPort eu)) (value φ d (toPort ei)) (x.read φ d) (y.read φ d):=by
 rw [SourceKx.read,SourceKx.read,SourceKx.read,←kxMul_read φ d hd]
 have he:=sourceKxErrorProduct_read φ d hd u i q eu ei x.c y.c x.e y.e
 have hc : toPort ∘ sourceKxLowMul d x.c y.c = kxLowMul d (toPort∘x.c) (toPort∘y.c):=funext (sourceKxLowMul_port d x.c y.c)
 simp only [sourceKxMul,SourceKx.port,PhysicalKx.read,kxMul,hc,he]
def sourceKxSub (d:I→A)(x y:SourceKx I A):SourceKx I A:=
 ⟨fun j=>sub d (x.c j) (y.c j),sub d x.e y.e⟩
theorem sourceKxSub_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(x y:SourceKx I A):
 (sourceKxSub d x y).read φ d=plus (x.read φ d) (GammaActualKxLane.neg (y.read φ d)):=by
 rw [SourceKx.read,SourceKx.read,SourceKx.read,←kxSub_read φ d hd]
 have h:(sourceKxSub d x y).port=kxSub d x.port y.port:=by
   simp [sourceKxSub,SourceKx.port,kxSub,sub_port,Function.comp_def]
 rw [h]
def sourceKxScalarMul (s:Cell I A)(x:SourceKx I A):SourceKx I A:=
 ⟨fun j=>mul (x.c j) s,mul x.e s⟩
def sourceKxScalarAdd (d:I→A)(s:Cell I A)(x:SourceKx I A):SourceKx I A:=
 ⟨fun j=>add d (x.c j) (if j=0 then s else .plain 0),x.e⟩
def sourceKxZero : SourceKx I A:=⟨fun _=>.plain 0,.plain 0⟩
def sourceKxOne : SourceKx I A:=⟨fun j=>if j=0 then .plain 1 else .plain 0,.plain 0⟩
theorem sourceKxDV_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(u i q eu ei:Cell I A)
 (D s:Nat→SourceKx I A)(DL SL:Nat→Expr K)(m n:Nat)
 (hD:∀ k<m,(D k).read φ d=(DL k).replay (value φ d (toPort u)) (value φ d (toPort i)) (value φ d (toPort q)) (value φ d (toPort eu)) (value φ d (toPort ei)))
 (hS:∀ k<m+n,(s k).read φ d=(SL k).replay (value φ d (toPort u)) (value φ d (toPort i)) (value φ d (toPort q)) (value φ d (toPort eu)) (value φ d (toPort ei))) (k:Nat)(hk:k<m):
 (dv (sourceKxSub d) (sourceKxMul d u i q eu ei) D m s n k).read φ d=
 (actualDV DL m SL n k).replay (value φ d (toPort u)) (value φ d (toPort i)) (value φ d (toPort q)) (value φ d (toPort eu)) (value φ d (toPort ei)):=by
 exact dv_err_low _ _ (SourceKx.read φ d) _ _ _ _ _ (sourceKxSub_read φ d hd) (sourceKxMul_read φ d hd u i q eu ei) D s DL SL m n hD hS k hk
#print axioms sourceKxMul_read
#print axioms sourceKxDV_read
end AtlasD6SourceCell