import D6SourceCoefficientPhysicalLowerTapes
import D6SourceCoefficientStartupCofAST
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6GenericStart AtlasSixBridge D6ActualJbase D6Tag1DnormActual AtlasJbaseFinal
open AtlasD6PhysicalPairLaw AtlasD6PhysicalProduction AtlasD6PhysicalAux AtlasD6Aux
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
structure LowerState (B:Type*)[CommRing B][Nontrivial B] where
 tapes:LowerTapes B
 up:Fin 16→WorkSix B
 cc:Fin 16→WorkSix B
 q:B
def lowerStateFromTapes (f:P→+*B)(t:LowerTapes B)(z:Fin 6→B)(c:B):LowerState B:=
 let up:=fun i=>enc (t.u i)
 let h0:=AtlasSix.mkH0 (xAST f) (phiAST f) z (ellAST f) c t.ut (tauAST f)
 let norm:=actualDnormNO (fun i=>scalar (tAST f i)) (fun i=>scalar (deltaAST f i)) (fun i=>scalar (nAST f i))
   (enc (AtlasSix.barOf (xAST f))) 4 up (enc h0)
 let N:=decode norm.1
 let q:=AtlasSix.rOf (decode norm.2)
 let rel:=actualL (dWorkAST f) 4 up
 let cc:=enc (AtlasSix.barOf N) • rel
 ⟨t,up,cc,q⟩
def fastLowerState (f:P→+*B):LowerState B:=
 let e:=fastOutputs f
 let z:=AtlasSix.mkZ (aAST f) (tauAST f) (e[1]).1
 let c:=fastC f e
 let tape:=lowerTapesFromBanks f e (fastScalarPower f e) (fastPower f) (fun j=>momentBankFn (rAST f) (fAST f j))
 lowerStateFromTapes f tape z c
def originalLowerState (f:P→+*B):LowerState B:=⟨originalLowerTapes f,upAST f,ccAST f,qAST f⟩
theorem lowerStateFromTapes_eq (f:P→+*B):
 lowerStateFromTapes f (originalLowerTapes f) (zAST f) (cAST f)=originalLowerState f:=rfl
attribute [local irreducible] lowerStateFromTapes originalLowerState fastOutputs fastPower lowerTapesFromBanks
theorem fastLowerState_eq (f:P→+*B):fastLowerState f=originalLowerState f:=by
 have hz:AtlasSix.mkZ (aAST f) (tauAST f) ((fastOutputs f)[1]'(by decide)).1=zAST f:=by
   unfold zAST
   rw [show (fastOutputs f)[1]'(by decide)=(eAST f 1,epAST f 1) from fastOutputs_read f 1]
 unfold fastLowerState
 dsimp only
 change lowerStateFromTapes f (fastLowerTapes f) _ _=_
 rw [fastLowerTapes_eq,hz,fastC_eq,lowerStateFromTapes_eq]
def nuFromState (f:P→+*B)(s:LowerState B)(X:Fin 16→WorkSix B):B:=
 ∑ i:Fin 16,dsAST f i.val*decode (s.cc i*X i) 0
def qvalFromState (f:P→+*B)(s:LowerState B)(X Y Z V E:Fin 16→WorkSix B):B:=
 let J:=jIter (dWorkAST f) 4 ⟨s.up,E,X,Y,Z,V⟩
 rAST f*finalRaw (decode (J.U 0)) (decode (J.E 0)) (decode (J.X 0)) (decode (J.Y 0)) (decode (J.Z 0)) (decode (J.W 0))
theorem nuFromState_eq (f:P→+*B)(X:Fin 16→WorkSix B):nuFromState f (originalLowerState f) X=nuAST f X:=by
 unfold nuFromState originalLowerState nuAST
 rfl
theorem qvalFromState_eq (f:P→+*B)(X Y Z V E:Fin 16→WorkSix B):qvalFromState f (originalLowerState f) X Y Z V E=qvalAST f X Y Z V E:=by
 unfold qvalFromState originalLowerState qvalAST jAST
 rfl
#print axioms fastLowerState_eq
#print axioms nuFromState_eq
#print axioms qvalFromState_eq
end
end D6RationalStartupAST


