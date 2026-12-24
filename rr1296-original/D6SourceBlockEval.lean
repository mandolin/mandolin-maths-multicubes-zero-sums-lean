import D6SourceGeneralHEval
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6FormalActualPorts D6LiteralTapes GammaActualKxLane D6Tag1FixedDV
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "AT" => SourceAtom I A
def quadPair (a b c e:Int):Pair K:=⟨fun j=>(![a,b,c,e,0,0] j:K),0⟩
lemma quadKx_read (φ:A→+*K)(d:I→A)(a b c e:Int):
 (quadKx (I:=I) a b c e).read φ d=quadPair a b c e:=by
 simp [quadKx,quadPair,SourceKx.read,SourceKx.port,PhysicalKx.read,Function.comp_def,toPort,D6FormalActualPorts.value_const,map_intCast]
lemma quadPair_low (u i:K)(a b c e:Int):
 GammaActualKxLane.value u i (quadPair a b c e).c=(a:K)+b*u+c*u^2+e*i:=by
 simp [GammaActualKxLane.value,quadPair,mon,Fin.sum_univ_succ,Fin.succ]
 ring
lemma quadPair_ev (u i q:K)(a b c e:Int):
 (quadPair a b c e).ev u i q=(a:K)+b*u+c*u^2+e*i:=by
 rw [Pair.ev,quadPair_low]
 simp [quadPair]
lemma cubPair_quad (a b c:Int):cubPair (K:=K) a b c=quadPair a b c 0:=by
 unfold cubPair quadPair
 congr 1
noncomputable def scaledBlockPoly (u i:K)(j:Fin 9):K[X]:=
 ![X^3,1,X^6+C 64,X^6+C (16*i)*X^3-C 64,X+C 2,X^2+C 2*X+C 4,
 X^4+C (2*u+2*u^2)*X^3+C (8+4*u+2*u^2)*X^2+C (8+8*u+4*u^2)*X+C (8*u^2),
 X^4-C (2*u+2*u^2)*X^3+C (8+4*u+2*u^2)*X^2-C (8+8*u+4*u^2)*X+C (8*u^2),X-C 2] j
lemma sourceEvalPoly_asSum (φ:A→+*K)(d:I→A)(f:Pair K→K)(hz:f (scalarPair 0)=0)(L:List AT):
 sourceEvalPoly φ d f L=∑ j:Fin L.length,C (f ((L[j.val]).read φ d))*X^j.val:=by
 unfold sourceEvalPoly
 have h:L.map (SourceAtom.read φ d)=List.ofFn (fun j:Fin L.length=>(L[j.val]).read φ d):=by
   apply List.ext_getElem
   · simp
   · intro j h1 h2; simp
 rw [h,pairEvalPoly_ofFn f hz]
 rfl
lemma sourceEvalPoly_ofFn (φ:A→+*K)(d:I→A)(f:Pair K→K)(hz:f (scalarPair 0)=0){n:Nat}(a:Fin n→AT):
 sourceEvalPoly φ d f (List.ofFn a)=D6LiteralTapes.polyOf (fun j=>f ((a j).read φ d)):=by
 unfold sourceEvalPoly
 rw [List.map_ofFn,pairEvalPoly_ofFn f hz]
 rfl
theorem sourceBlock_eval (φ:A→+*K)(d:I→A)(f:Pair K→K)(u i:K)
 (hf:∀a b c e:Int,f (quadPair a b c e)=(a:K)+b*u+c*u^2+e*i)(j:Fin 9):
 sourceEvalPoly φ d f (sourceBlocks j)=scaledBlockPoly u i j:=by
 have hz:f (scalarPair 0)=0:=by
   have h:quadPair (K:=K) 0 0 0 0=scalarPair 0:=by simpa using (cubPair_quad (K:=K) 0 0 0).symm.trans (cubPair_scalar (K:=K) 0)
   rw [←h,hf]
   norm_num
 fin_cases j
 · change sourceEvalPoly φ d f (List.ofFn (![scalarKx 0,scalarKx 0,scalarKx 0,scalarKx 1] : Fin 4→AT))=scaledBlockPoly u i 0
   rw [sourceEvalPoly_ofFn φ d f hz]
   simp [D6LiteralTapes.polyOf,scalarKx,scaledBlockPoly,SourceAtom.read,quadKx_read,cubKx_read,cubPair_quad,hf,Fin.sum_univ_succ,Fin.succ] <;> norm_num <;> ring
 · change sourceEvalPoly φ d f (List.ofFn (![scalarKx 1] : Fin 1→AT))=scaledBlockPoly u i 1
   rw [sourceEvalPoly_ofFn φ d f hz]
   simp [D6LiteralTapes.polyOf,scalarKx,scaledBlockPoly,SourceAtom.read,quadKx_read,cubKx_read,cubPair_quad,hf,Fin.sum_univ_succ,Fin.succ] <;> norm_num <;> ring
 · change sourceEvalPoly φ d f (List.ofFn (![scalarKx 64,scalarKx 0,scalarKx 0,scalarKx 0,scalarKx 0,scalarKx 0,scalarKx 1] : Fin 7→AT))=scaledBlockPoly u i 2
   rw [sourceEvalPoly_ofFn φ d f hz]
   simp [D6LiteralTapes.polyOf,scalarKx,scaledBlockPoly,SourceAtom.read,quadKx_read,cubKx_read,cubPair_quad,hf,Fin.sum_univ_succ,Fin.succ] <;> norm_num <;> ring
 · change sourceEvalPoly φ d f (List.ofFn (![scalarKx (-64),scalarKx 0,scalarKx 0,.kx (quadKx 0 0 0 16),scalarKx 0,scalarKx 0,scalarKx 1] : Fin 7→AT))=scaledBlockPoly u i 3
   rw [sourceEvalPoly_ofFn φ d f hz]
   simp [D6LiteralTapes.polyOf,scalarKx,scaledBlockPoly,SourceAtom.read,quadKx_read,cubKx_read,cubPair_quad,hf,Fin.sum_univ_succ,Fin.succ] <;> norm_num <;> ring
 · change sourceEvalPoly φ d f (List.ofFn (![scalarKx 2,scalarKx 1] : Fin 2→AT))=scaledBlockPoly u i 4
   rw [sourceEvalPoly_ofFn φ d f hz]
   simp [D6LiteralTapes.polyOf,scalarKx,scaledBlockPoly,SourceAtom.read,quadKx_read,cubKx_read,cubPair_quad,hf,Fin.sum_univ_succ,Fin.succ] <;> norm_num <;> ring
 · change sourceEvalPoly φ d f (List.ofFn (![scalarKx 4,scalarKx 2,scalarKx 1] : Fin 3→AT))=scaledBlockPoly u i 5
   rw [sourceEvalPoly_ofFn φ d f hz]
   simp [D6LiteralTapes.polyOf,scalarKx,scaledBlockPoly,SourceAtom.read,quadKx_read,cubKx_read,cubPair_quad,hf,Fin.sum_univ_succ,Fin.succ] <;> norm_num <;> ring
 · change sourceEvalPoly φ d f (List.ofFn (![.kx (cubKx 0 0 8),.kx (cubKx 8 8 4),.kx (cubKx 8 4 2),.kx (cubKx 0 2 2),.kx (cubKx 1 0 0)] : Fin 5→AT))=scaledBlockPoly u i 6
   rw [sourceEvalPoly_ofFn φ d f hz]
   simp [D6LiteralTapes.polyOf,scalarKx,scaledBlockPoly,SourceAtom.read,quadKx_read,cubKx_read,cubPair_quad,hf,Fin.sum_univ_succ,Fin.succ] <;> norm_num <;> ring
 · change sourceEvalPoly φ d f (List.ofFn (![.kx (cubKx 0 0 8),.kx (cubKx (-8) (-8) (-4)),.kx (cubKx 8 4 2),.kx (cubKx 0 (-2) (-2)),.kx (cubKx 1 0 0)] : Fin 5→AT))=scaledBlockPoly u i 7
   rw [sourceEvalPoly_ofFn φ d f hz]
   simp [D6LiteralTapes.polyOf,scalarKx,scaledBlockPoly,SourceAtom.read,quadKx_read,cubKx_read,cubPair_quad,hf,Fin.sum_univ_succ,Fin.succ] <;> norm_num <;> ring
 · change sourceEvalPoly φ d f (List.ofFn (![.kx (cubKx (-2) 0 0),.kx (cubKx 1 0 0)] : Fin 2→AT))=scaledBlockPoly u i 8
   rw [sourceEvalPoly_ofFn φ d f hz]
   simp [D6LiteralTapes.polyOf,scalarKx,scaledBlockPoly,SourceAtom.read,quadKx_read,cubKx_read,cubPair_quad,hf,Fin.sum_univ_succ,Fin.succ] <;> norm_num <;> ring
#print axioms sourceBlock_eval
end AtlasD6SourceCell
