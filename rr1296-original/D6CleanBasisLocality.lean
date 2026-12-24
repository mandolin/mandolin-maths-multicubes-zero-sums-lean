import D6CleanFourZLocality
namespace AtlasD6BasisLocality
open AtlasD6PortLocality AtlasD6FoldHLocality D6FormalActualPorts D6Tag1ActualBasisPort D6Tag1PhysicalVmat Matrix
variable {A:Type*}[CommRing A][Nontrivial A]
local notation "PT" => Port (Fin 364) A
lemma ofFn_fold_local {S:Fin 364→Prop}{n:Nat}(f:Fin n→(Fin 364→A)→PT)(hf:∀i,Local S (f i)):
 Local S (fun d=>(List.ofFn (fun i=>f i d)).foldl (pAdd d) (pConst 0)) := by
 have he:(fun d=>(List.ofFn (fun i=>f i d)).foldl (pAdd d) (pConst 0))=
   (fun d=>((List.ofFn fun i:Fin n=>i).map (fun i=>f i d)).foldl (pAdd d) (pConst 0)):=by
   funext d;rw [List.map_ofFn];rfl
 rw [he]
 exact fold_map_local _ f hf _ (const_local S 0)
lemma sourceUS_local {S:Fin 364→Prop}(u i:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(k:Fin 6):
 Local S (fun d=>sourceUS (u d) (i d) k) := by
 fin_cases k
 · exact const_local S 1
 · exact hu
 · exact mul_local hu hu
 · exact hi
 · exact mul_local hi hu
 · exact mul_local (mul_local hi hu) hu
lemma sourceBasis_local {S:Fin 364→Prop}(u i:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)(r:Fin 30)(c:Fin 24):
 Local S (fun d=>sourceBasisEval d (u d) (i d) r c) := by
 unfold sourceBasisEval
 apply ofFn_fold_local
 intro k
 try dsimp only
 split
 · exact const_local S 0
 · exact mul_local (const_local S _) (sourceUS_local u i hu hi k)
lemma startCoeff_local {S:Fin 364→Prop}(a:(Fin 364→A)→Fin 24→PT)(ha:∀k,Local S (fun d=>a d k))(r:Fin 30)(k:Fin 6):
 Local S (fun d=>startCoeff d (a d) r k) := by
 unfold startCoeff
 apply ofFn_fold_local
 intro c
 try dsimp only
 split
 · exact const_local S 0
 · exact mul_local (const_local S _) (ha c)
lemma startRead_local {S:Fin 364→Prop}(u i:(Fin 364→A)→PT)(hu:Local S u)(hi:Local S i)
 (a:(Fin 364→A)→Fin 24→PT)(ha:∀k,Local S (fun d=>a d k))(r:Fin 30):
 Local S (fun d=>startRead d (u d) (i d) (a d) r) := by
 unfold startRead
 apply ofFn_fold_local
 intro k
 try dsimp only
 split
 · exact mul_local (startCoeff_local a ha r k) (sourceUS_local u i hu hi k)
 · exact const_local S 0
lemma sparseProject_local {S:Fin 364→Prop}{r w c:Nat}(V:(Fin 364→A)→Matrix (Fin r) (Fin w) PT)
 (B:(Fin 364→A)→Matrix (Fin w) (Fin c) PT)(keep:Fin w→Fin c→Bool)
 (hV:∀i j,Local S (fun d=>V d i j))(hB:∀i j,Local S (fun d=>B d i j))(i:Fin r)(j:Fin c):
 Local S (fun d=>sparseProject d (V d) (B d) keep i j) := by
 unfold sparseProject
 apply ofFn_fold_local
 intro k
 try dsimp only
 split
 · exact mul_local (hV i k) (hB k j)
 · exact const_local S 0
#print axioms startRead_local
#print axioms sparseProject_local
end AtlasD6BasisLocality
