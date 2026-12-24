import D6SourcePairPolyFull
import D6SourceTypedStart
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial Matrix D6FormalActualPorts D6LiteralTapes D6Tag1ActualBasisPort D6Tag1ActualBasis
open GammaActualFixedBasis GammaActualKxLane GammaActualKxUnified GammaActualIntegralFixedHandoff GammaIntegralJetRows GammaActualFixedOneReplay D6Tag1FixedDV GammaActualLowerTerminal
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "PT" => Port (Fin 364) A
local notation "C0" => Cell (Fin 364) A
local notation "AT" => SourceAtom (Fin 364) A
def sourceNorm0 (d:Fin 364→A)(u i q eu ei:C0)(a:Fin 24→PT):List AT:=
 atomNor d u i q eu ei
  (List.ofFn fun j:Fin 12=>.kx (typedStart d a ⟨j.val,by omega⟩))
  (List.ofFn fun j:Fin 10=>.kx (typedStart d a ⟨12+j.val,by omega⟩))
  (List.ofFn fun j:Fin 8=>.kx (typedStart d a ⟨22+j.val,by omega⟩))
  ([.scalar (-8192),.scalar 0,.scalar 0,.scalar 0,.scalar 0,.scalar 0,.scalar 128])
def initialPair (a:Fin 24→K)(r:Fin 30):Pair K:=⟨fun j=>fixedCoeffs sourceBasis a r j,0⟩
lemma typedStartPair_read (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(a:Fin 24→PT)(r:Fin 30):
 (typedStart d a r).read φ d=initialPair (D6FormalActualPorts.value φ d∘a) r:=by
 unfold typedStart SourceKx.read SourceKx.port PhysicalKx.read initialPair
 simp only [Function.comp_def,sourceStartCoeff_port,startCoeff_value φ d hd,toPort_plain,value_const,map_zero]
def pairNorm0 (u i q eu ei:K)(a:Fin 24→K):List (Pair K):=
 pairNor u i q eu ei
  (List.ofFn fun j:Fin 12=>initialPair a ⟨j.val,by omega⟩)
  (List.ofFn fun j:Fin 10=>initialPair a ⟨12+j.val,by omega⟩)
  (List.ofFn fun j:Fin 8=>initialPair a ⟨22+j.val,by omega⟩)
  ([scalarPair (-8192),scalarPair 0,scalarPair 0,scalarPair 0,scalarPair 0,scalarPair 0,scalarPair 128])
theorem sourceNorm0_read (φ:A→+*K)(d:Fin 364→A)(hd:∀j,φ (d j)≠0)(u i q eu ei:C0)(a:Fin 24→PT):
 let V:=D6FormalActualPorts.value φ d
 (sourceNorm0 d u i q eu ei a).map (SourceAtom.read φ d)=
 pairNorm0 (V (toPort u)) (V (toPort i)) (V (toPort q)) (V (toPort eu)) (V (toPort ei)) (V∘a):=by
 simp only [sourceNorm0,pairNorm0,atomNor_read φ d hd,List.map_ofFn,Function.comp_def,SourceAtom.read,typedStartPair_read φ d hd,List.map_cons,List.map_nil,map_neg,map_ofNat,map_zero]
theorem pairEvalPoly_ofFn (f:Pair K→K)(hz:f (scalarPair 0)=0){n:Nat}(a:Fin n→Pair K):
 pairEvalPoly f (List.ofFn a)=polyOf (fun j=>f (a j)):=by
 ext k
 rw [←pairAt_coeff f hz,polyOf_coeff]
 by_cases h:k<n
 · simp [h,pairAt,List.getElem?_ofFn]
 · simp [h,pairAt,List.getElem?_ofFn,hz]
theorem pairEvalPoly_scalarP (f:Pair K→K)(hs:∀a,f (scalarPair a)=a):
 pairEvalPoly f [scalarPair (-8192),scalarPair 0,scalarPair 0,scalarPair 0,scalarPair 0,scalarPair 0,scalarPair 128]=GammaFixedActualG2.sourceP:=by
 have H:[scalarPair (-8192),scalarPair 0,scalarPair 0,scalarPair 0,scalarPair 0,scalarPair 0,scalarPair (128:K)]=List.ofFn (fun j:Fin 7=>scalarPair (![(-8192:K),0,0,0,0,0,128] j)):=rfl
 rw [H,pairEvalPoly_ofFn f (hs 0)]
 simp only [hs,GammaFixedActualG2.sourceP,polyOf,Fin.sum_univ_succ,Fin.sum_univ_zero]
 norm_num [Fin.succ]
 ring
theorem pairEvalPoly_pack0 (f:Pair K→K)(hz:f (scalarPair 0)=0)(a:Fin 24→K):
 pairEvalPoly f (List.ofFn fun j:Fin 12=>initialPair a ⟨j.val,by omega⟩)=pack D6Tag1G8.ab (fun r=>f (initialPair a r)) 0:=by
 rw [pairEvalPoly_ofFn f hz]
 simp [polyOf,pack,D6Tag1G8.ab,Fin.sum_univ_succ,Function.comp_def] <;> rfl
theorem pairEvalPoly_pack1 (f:Pair K→K)(hz:f (scalarPair 0)=0)(a:Fin 24→K):
 pairEvalPoly f (List.ofFn fun j:Fin 10=>initialPair a ⟨12+j.val,by omega⟩)=pack D6Tag1G8.ab (fun r=>f (initialPair a r)) 1:=by
 rw [pairEvalPoly_ofFn f hz]
 simp [polyOf,pack,D6Tag1G8.ab,Fin.sum_univ_succ,Function.comp_def] <;> rfl
theorem pairEvalPoly_pack2 (f:Pair K→K)(hz:f (scalarPair 0)=0)(a:Fin 24→K):
 pairEvalPoly f (List.ofFn fun j:Fin 8=>initialPair a ⟨22+j.val,by omega⟩)=pack D6Tag1G8.ab (fun r=>f (initialPair a r)) 2:=by
 rw [pairEvalPoly_ofFn f hz]
 simp [polyOf,pack,D6Tag1G8.ab,Fin.sum_univ_succ,Function.comp_def] <;> rfl
#print axioms sourceNorm0_read
#print axioms pairEvalPoly_pack0
end AtlasD6SourceCell