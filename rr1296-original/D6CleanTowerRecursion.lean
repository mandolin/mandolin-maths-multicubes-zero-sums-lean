import D6CleanActualGuards
namespace AtlasD6TowerRecursion
open D6Tag1DnormActual D6ActualJbase
variable {S B:Type*}[CommRing S][CommRing B]
structure TapeHom (d:Nat→S)(k:Nat)(f:S→+*B) where
 read : (Fin (2^k)→S)→B
 read_add : ∀ x y,read (x+y)=read x+read y
 read_smul : ∀ c x,read (c•x)=f c*read x
 read_mul : ∀ x y,read (mulAt d k x y)=read x*read y
def extendRead {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(V:Fin (2^(k+1))→S):Quad B (f (d k)) :=
 ⟨h.read (lower k V),h.read (upper k V)⟩
def CMap (δ:B):B→+*Quad B δ := algebraMap _ _
lemma CMap_re (δ:B)(v:B):(CMap δ v).re=v := rfl
lemma CMap_im (δ:B)(v:B):(CMap δ v).im=0 := rfl
def extendTape {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f):
 TapeHom d (k+1) ((CMap (f (d k))).comp f) where
 read := extendRead h
 read_add x y := by
   apply QuadraticAlgebra.ext
   · exact h.read_add (lower k x) (lower k y)
   · exact h.read_add (upper k x) (upper k y)
 read_smul c x := by
   apply QuadraticAlgebra.ext <;>
    simp [extendRead,CMap,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> exact h.read_smul _ _
 read_mul x y := by
   apply QuadraticAlgebra.ext
   · simp only [extendRead,QuadraticAlgebra.re_mul,mul_lower,h.read_add,h.read_smul,h.read_mul]
     ring
   · simp only [extendRead,QuadraticAlgebra.im_mul,mul_upper,h.read_add,h.read_mul]
     ring
lemma extend_norm {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(U:Fin (2^(k+1))→S):
 normU ((extendTape h).read U)=h.read (normW d k (lower k U) (upper k U)) := by
 unfold normU normW
 change (h.read (lower k U))^2-f (d k)*(h.read (upper k U))^2 =
 h.read (sqAt d k (lower k U) - d k • sqAt d k (upper k U))
 have hsub (x y:Fin (2^k)→S):h.read (x-y)=h.read x-h.read y := by
   rw [sub_eq_add_neg,←neg_one_smul S y,h.read_add,h.read_smul,map_neg,map_one];ring
 rw [hsub,h.read_smul,sq_is_mul,sq_is_mul,h.read_mul,h.read_mul]
 ring
def baseTape (d:Nat→S)(f:S→+*B):TapeHom d 0 f where
 read := fun v=>f (v ⟨0,by decide⟩)
 read_add _ _ := map_add _ _ _
 read_smul _ _ := map_mul _ _ _
 read_mul x y := by
   simp [mulAt,mulK,maskPrefix,andMask,xorMask,Fin.sum_univ_one]
#print axioms extendTape
#print axioms extend_norm
#print axioms baseTape
end AtlasD6TowerRecursion