import D6SourceStableKx
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts GammaActualKxLane GammaActualKxUnified GammaActualFixedOneReplay
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "C0" => Cell I A
def sourceKxAdd (d:I→A)(x y:SourceKx I A):SourceKx I A:=
 ⟨fun j=>add d (x.c j) (y.c j),add d x.e y.e⟩
def sourceKxNeg (x:SourceKx I A):SourceKx I A:=
 ⟨fun j=>neg (x.c j),neg x.e⟩
def sourceScalarKx (a:A):SourceKx I A:=
 ⟨fun j=>if j=0 then .plain a else .plain 0,.plain 0⟩
def scalarPair (a:K):Pair K:=⟨fun j=>if j=0 then a else 0,0⟩
theorem scalarPair_read (φ:A→+*K)(d:I→A)(a:A):
 (sourceScalarKx (I:=I) a).read φ d=scalarPair (φ a):=by
 unfold SourceKx.read SourceKx.port PhysicalKx.read sourceScalarKx scalarPair
 congr
 · funext j
   by_cases h:j=0 <;> simp [h,Function.comp_def,toPort,value_const]
 · simp [toPort,value_const]
theorem sourceKxAdd_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(x y:SourceKx I A):
 (sourceKxAdd d x y).read φ d=plus (x.read φ d) (y.read φ d):=by
 simp [sourceKxAdd,SourceKx.read,SourceKx.port,PhysicalKx.read,plus,Function.comp_def,cell_add_value φ d hd]
theorem sourceKxNeg_read (φ:A→+*K)(d:I→A)(x:SourceKx I A):
 (sourceKxNeg x).read φ d=GammaActualKxLane.neg (x.read φ d):=by
 simp [sourceKxNeg,SourceKx.read,SourceKx.port,PhysicalKx.read,GammaActualKxLane.neg,Function.comp_def,neg_port,D6FormalActualPorts.value_neg]
theorem scalarAdd_port (d:I→A)(a:A)(x:SourceKx I A):
 (sourceKxScalarAdd d (.plain a) x).port=(sourceKxAdd d x (sourceScalarKx a)).port:=by
 have hz:pAdd d (toPort x.e) (pConst 0)=toPort x.e:=by
  simp [pAdd,pConst,flat,m]
 simp only [sourceKxScalarAdd,sourceKxAdd,sourceScalarKx,SourceKx.port,Function.comp_def,add_port,toPort_plain,hz]
theorem scalarAdd_read (φ:A→+*K)(d:I→A)(hd:∀i,φ (d i)≠0)(a:A)(x:SourceKx I A):
 (sourceKxScalarAdd d (.plain a) x).read φ d=plus (x.read φ d) (scalarPair (φ a)):=by
 change (sourceKxScalarAdd d (.plain a) x).port.read φ d=_
 rw [scalarAdd_port,←SourceKx.read,sourceKxAdd_read φ d hd,scalarPair_read]
theorem scalarPair_times (u i q eu ei:K)(x:Pair K)(a:K):
 times u i q eu ei x (scalarPair a)=⟨fun j=>x.c j*a,x.e*a⟩:=by
 have hc : rawMul x.c (scalarPair a).c=fun j=>x.c j*a:=by
   funext j
   fin_cases j <;> norm_num [rawMul,rawIndex,rawFactor,scalarPair,Fin.sum_univ_succ,Fin.succ] <;> ring
 have hcarry:carryProduct u i eu ei x.c (scalarPair a).c=0:=by
   norm_num [carryProduct,carry,scalarPair,Fin.sum_univ_succ,Fin.succ]
 have hvalue:GammaActualKxLane.value u i (scalarPair a).c=a:=by
   norm_num [GammaActualKxLane.value,scalarPair,mon,Fin.sum_univ_succ,Fin.succ]
 unfold times
 rw [hc,hcarry,hvalue]
 simp [scalarPair]
theorem scalarMul_read (φ:A→+*K)(d:I→A)(u i q eu ei:K)(a:A)(x:SourceKx I A):
 (sourceKxScalarMul (.plain a) x).read φ d=times u i q eu ei (x.read φ d) (scalarPair (φ a)):=by
 rw [scalarPair_times]
 simp [sourceKxScalarMul,SourceKx.read,SourceKx.port,PhysicalKx.read,Function.comp_def,cell_mul_value,value_const]
inductive SourceAtom (I A:Type*)
 | scalar (a:A)
 | kx (a:SourceKx I A)
def SourceAtom.read (φ:A→+*K)(d:I→A):SourceAtom I A→Pair K
 | .scalar a=>scalarPair (φ a)
 | .kx a=>a.read φ d
def atomAdd (d:I→A):SourceAtom I A→SourceAtom I A→SourceAtom I A
 | .scalar a,.scalar b=>.scalar (a+b)
 | .kx a,.scalar b=>.kx (sourceKxScalarAdd d (.plain b) a)
 | .scalar a,.kx b=>.kx (sourceKxScalarAdd d (.plain a) b)
 | .kx a,.kx b=>.kx (sourceKxAdd d a b)
def atomNeg : SourceAtom I A→SourceAtom I A
 | .scalar a=>.scalar (-a)
 | .kx a=>.kx (sourceKxNeg a)
def atomMul (d:I→A)(u i q eu ei:C0):SourceAtom I A→SourceAtom I A→SourceAtom I A
 | .scalar a,.scalar b=>.scalar (a*b)
 | .kx a,.scalar b=>.kx (sourceKxScalarMul (.plain b) a)
 | .scalar a,.kx b=>.kx (sourceKxScalarMul (.plain a) b)
 | .kx a,.kx b=>.kx (sourceKxMul d u i q eu ei a b)
#print axioms scalarPair_times
#print axioms scalarMul_read
end AtlasD6SourceCell