import D6SourceCoefficientPhysicalLowerState
set_option linter.all false
namespace D6RationalStartupAST
open AtlasD6GenericStart AtlasSixBridge D6ActualJbase D6Tag1DnormActual
open GammaActualRawAST.Cof137 D6Tag1ActualUpperPorts D6Tag1CofactorPoint AtlasD6PolyNu AtlasD6PolyW AtlasD6PolyTape AtlasD6PolyJ AtlasD6PolyCof AtlasD6JMap AtlasD6ActualCofWitness AtlasD6ActualStartupUnit AtlasD6ActualStartupValues
noncomputable section
variable {B:Type*}[CommRing B][Nontrivial B]
def cofFromState (f:P→+*B)(s:LowerState B)(nu0:B):CofInputScalars B:=
 ⟨rAST f,s.q,fun j=>nuFromState f s (ttAST f j (s.tapes.w1 j)),fun j=>nuFromState f s (ttAST f j (s.tapes.w0)),fun j=>nuFromState f s (s.tapes.w1 j),fun _=>nu0,
 fun j=>nuFromState f s (ttAST f j (s.tapes.w2 j)),fun j=>nuFromState f s (ttAST f j (s.tapes.w3 j)),
 fun j=> ![ qvalFromState f s (ttAST f j (s.tapes.w1 j)) (ttAST f j (s.tapes.w1 j)) (s.tapes.w1 j) (ssAST f j (s.tapes.w1 j)) 0,
 qvalFromState f s (ttAST f j (s.tapes.w1 j)) (ttAST f j (s.tapes.w0)) (s.tapes.w1 j) (ssAST f j (s.tapes.w0)) 0,
 qvalFromState f s (ttAST f j (s.tapes.w0)) (ttAST f j (s.tapes.w0)) (s.tapes.w0) (ssAST f j (s.tapes.w0)) 0,
 qvalFromState f s (s.tapes.w1 j) (ttAST f j (s.tapes.w1 j)) (s.tapes.w0) (ttAST f j (s.tapes.w2 j)) (ttAST f j (s.tapes.s1 j)),
 qvalFromState f s (s.tapes.w1 j) (ttAST f j (s.tapes.w2 j)) (s.tapes.w0) (ttAST f j (s.tapes.w3 j)) (ttAST f j (s.tapes.s2 j)),
 qvalFromState f s (s.tapes.w1 j) (ttAST f j (s.tapes.w0)) (s.tapes.w0) (ttAST f j (s.tapes.w1 j)) 0]⟩

theorem cofFromState_eq (f:P→+*B):
 cofFromState f (originalLowerState f) (nuAST f (tapeW0AST f))=cofAST f:=by
 unfold cofFromState cofAST
 simp only [nuFromState_eq,qvalFromState_eq]
 rfl
structure StartupScalars (B:Type*)[CommRing B][Nontrivial B] where
 q:B
 b:B
 bU:B
 bI:B
 eU:B
 eI:B
 cof:CofInputScalars B
def originalStartupScalars (f:P→+*B):StartupScalars B:=
 ⟨qAST f,bAST f,bUAST f,bIAST f,euAST f,eiAST f,cofAST f⟩
def startupScalarsFromState (f:P→+*B)(s:LowerState B):StartupScalars B:=
 let w:=s.tapes.w0
 let u:=unitAST (B:=B) 1 • w
 let u2:=unitAST (B:=B) 2 • w
 let ii:=unitAST (B:=B) 3 • w
 let b:=nuFromState f s w
 let bu:=nuFromState f s u
 let bi:=nuFromState f s ii
 ⟨s.q,16*b,16*bu,16*bi,
 4096*(bu*qvalFromState f s u u w u2 0+b*qvalFromState f s u u2 w ((2:WorkSix B) • w) 0),
 256*qvalFromState f s ii ii w ((-1:WorkSix B) • w) 0,
 cofFromState f s b⟩
theorem startupScalarsFromState_eq (f:P→+*B):
 startupScalarsFromState f (originalLowerState f)=originalStartupScalars f:=by
 unfold startupScalarsFromState originalStartupScalars
 dsimp only
 rw [show (originalLowerState f).tapes.w0=tapeW0AST f from rfl]
 simp only [nuFromState_eq,qvalFromState_eq,cofFromState_eq]
 rfl
def fastStartupScalars (f:P→+*B):StartupScalars B:=startupScalarsFromState f (fastLowerState f)
theorem fastStartupScalars_eq (f:P→+*B):fastStartupScalars f=originalStartupScalars f:=by
 unfold fastStartupScalars
 rw [fastLowerState_eq,startupScalarsFromState_eq]
#print axioms cofFromState_eq
#print axioms fastStartupScalars_eq
end
end D6RationalStartupAST


