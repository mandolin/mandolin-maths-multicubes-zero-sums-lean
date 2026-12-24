import D6WeightedUpperMap
set_option linter.all false
namespace AtlasD6MultiUpper
open Matrix Polynomial AdjoinRoot D6FormalActualPorts D6Tag1ActualUpperPorts D6Tag1ActualCRT GammaUpperProductionCore
open AtlasD6WeightedUpper AtlasD6WeightedUpperMap AtlasD6PortMap AtlasD6PortOpsMap 
variable {A B K:Type*}[CommRing A][CommRing B][Nontrivial A][Nontrivial B][Field K][CharZero K]
local notation "PA" => Port (Fin 364) A
def portId (n:Nat):Matrix (Fin n) (Fin n) PA:=fun i j=>pConst (if i=j then 1 else 0)
lemma portId_read (φ:A→+*K)(d:Fin 364→A)(n:Nat):(portId n : Matrix (Fin n) (Fin n) PA).map (value φ d)=1:=by
 ext i j;by_cases h:i=j <;> simp [portId,Matrix.one_apply,h,value_const]
def orderedPortProduct {n:Nat}(d:Fin 364→A)(L:List (Matrix (Fin n) (Fin n) PA)):Matrix (Fin n) (Fin n) PA:=
 match L with
 | []=>portId n
 | a::as=>as.foldl (portMatMul d) a
lemma orderedPortProduct_read_aux (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0){n:Nat}
 (L:List (Matrix (Fin n) (Fin n) PA))(M:Matrix (Fin n) (Fin n) PA):
 (L.foldl (portMatMul d) M).map (value φ d)=(L.map (fun m=>m.map (value φ d))).foldl (·*·) (M.map (value φ d)):=by
 induction L generalizing M with
 | nil=>rfl
 | cons a L ih=>simp only [List.foldl_cons,List.map_cons,ih,portMatMul_read φ d hd]
lemma orderedPortProduct_read (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0){n:Nat}
 (L:List (Matrix (Fin n) (Fin n) PA)):
 (orderedPortProduct d L).map (value φ d)=(L.map (fun m=>m.map (value φ d))).prod:=by
 cases L with
 | nil=> simp [orderedPortProduct,portId_read]
 | cons a L=>
   rw [orderedPortProduct,orderedPortProduct_read_aux φ d hd]
   simp only [List.map_cons,List.prod_cons]
   have h (T:List (Matrix (Fin n) (Fin n) K))(U:Matrix (Fin n) (Fin n) K):T.foldl (·*·) U=U*T.prod:=by
     induction T generalizing U with
     | nil=>simp
     | cons b T ih=>simp only [List.foldl_cons,List.prod_cons,ih,mul_assoc]
   exact h _ _
lemma orderedPortProduct_alpha (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)
 (f:K[X])(hf:f.Monic)(L:List (AdjoinRoot f))(M:List (Matrix (Fin f.natDegree) (Fin f.natDegree) PA))
 (hm:M.map (fun m=>m.map (value φ d))=L.map (alphaMatrix f hf)):
 (orderedPortProduct d M).map (value φ d)=alphaMatrix f hf L.prod:=by
 rw [orderedPortProduct_read φ d hd,hm]
 unfold alphaMatrix
 rw [map_list_prod]
#print axioms orderedPortProduct_alpha
end AtlasD6MultiUpper