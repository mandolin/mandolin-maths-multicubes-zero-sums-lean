import D6SourceMultiCommonCRT
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open Polynomial D6LiteralTapes D6FormalActualPorts D6Tag1ActualUpperPorts AtlasD6SourceExactAudit
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K]
local notation "PA" => Port I A
def crtMul (d:I→A){n m:Nat}(a:Fin n→PA)(b:Fin m→PA)(k:Fin (n+m-1)):PA:=mulTape d a b k.val
def crtAdd (d:I→A){n m:Nat}(a:Fin n→PA)(b:Fin m→PA)(k:Fin (max n m)):PA:=
 pAdd d (padded (List.ofFn a) k.val) (padded (List.ofFn b) k.val)
def crtScale {n:Nat}(v:PA)(a:Fin n→PA)(k:Fin n):PA:=pMul v (a k)
theorem crtMul_read (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0){n m:Nat}(a:Fin n→PA)(b:Fin m→PA):
 crtTapePoly φ d (crtMul d a b)=crtTapePoly φ d a*crtTapePoly φ d b:=full_mul_tape φ d hd a b
theorem crtAdd_read (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0){n m:Nat}(a:Fin n→PA)(b:Fin m→PA):
 crtTapePoly φ d (crtAdd d a b)=crtTapePoly φ d a+crtTapePoly φ d b:=by
 ext k
 rw [crtTapePoly,polyOf_coeff,coeff_add]
 by_cases hk:k<max n m
 · rw [dif_pos hk]
   change value φ d (pAdd d (padded (List.ofFn a) k) (padded (List.ofFn b) k))=_
   rw [value_add φ d _ _ hd,crtPadded_read,crtPadded_read]
 · rw [dif_neg hk,crtTapePoly,crtTapePoly,polyOf_coeff,polyOf_coeff,dif_neg (by omega),dif_neg (by omega),add_zero]
theorem crtScale_read (φ:A→+*K)(d:I→A){n:Nat}(v:PA)(a:Fin n→PA):
 crtTapePoly φ d (crtScale v a)=C (value φ d v)*crtTapePoly φ d a:=by
 ext k
 by_cases hk:k<n <;> simp [crtTapePoly,polyOf_coeff,hk,coeff_C_mul,crtScale,value_mul]
def sourceCubeErr (d:I→A)(q:A)(Y W:Fin 9→PA):Fin 25→PA:=
 crtMul d W (crtAdd d (crtAdd d (crtScale (pConst 3) (crtMul d Y Y))
   (crtScale (pMul (pConst 3) (pConst q)) (crtMul d Y W)))
   (crtScale (pMul (pConst q) (pConst q)) (crtMul d W W)))
theorem sourceCubeErr_read (φ:A→+*K)(d:I→A)(hd:∀j,φ (d j)≠0)(q:A)(Y W:Fin 9→PA):
 crtTapePoly φ d (sourceCubeErr d q Y W)=GammaActualLowerTerminal.cubeErr (crtTapePoly φ d Y) (crtTapePoly φ d W) (C (φ q)):=by
 simp only [sourceCubeErr,crtAdd_read φ d hd,crtMul_read φ d hd,crtScale_read,value_mul,value_const,map_ofNat,C_mul,C_ofNat,GammaActualLowerTerminal.cubeErr]
 ring
#print axioms sourceCubeErr_read
end AtlasD6SourceMultiCRT