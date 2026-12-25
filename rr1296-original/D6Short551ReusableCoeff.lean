import D6Short551Reusable
namespace D6Short551ReusableCoeff
open D6Short551Reusable D6Short551Anchor D6Short551Coeff D6Short551Small D6RankListInverseCore D6RankListPermutationCore D6RankTwoCore D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum
open D6RankTwo538Det (sub6I scalarI dotI ev_dot ev_sub ev_mul ev_scalar)
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def oldCI (r c:Nat):Six Int:=D6Short550ReusableCoeff.reusableCI r (D6Direct551Source.perm c)
def vcI (c:Nat):Six Int:=dotI (List.range 24) vI (fun j=>oldCI j c)
def reusableCI (r c:Nat):Six Int:=sub6I (mul6 B (oldCI r c)) (mul6 (vcI c) (oldCI r 10))
def reusableDI:Six Int:=mul6 dI B
variable {K:Type}[Lean.Grind.CommRing K]
theorem ev_oldCI (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat):
 D6Short551Anchor.ev e u i (oldCI r c)=oldC e u i r c:=by
 exact D6Short550ReusableCoeff.reusableCI_eval e u i hu hi r (D6Direct551Source.perm c)
theorem ev_vcI (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(c:Nat):
 D6Short551Anchor.ev e u i (vcI c)=VC (List.range 24) (V e u i 10) (oldC e u i) c:=by
 unfold vcI VC
 change D6RankTwo538.ev e u i (dotI (List.range 24) vI (fun j=>oldCI j c))=_
 rw [ev_dot e u i hu hi]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact ev_v e u i 10 j (by have H:=List.mem_range.mp hj;omega)
 · intro j hj;exact ev_oldCI e u i hu hi j c
theorem reusableCI_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat):
 D6Short551Anchor.ev e u i (reusableCI r c)=reusableC e u i r c:=by
 unfold reusableCI
 change D6RankTwo538.ev e u i (sub6I (mul6 B (oldCI r c)) (mul6 (vcI c) (oldCI r 10)))=_
 rw [ev_sub,ev_mul e u i hu hi,ev_mul e u i hu hi]
 rw [show D6RankTwo538.ev e u i (oldCI r c)=_ from ev_oldCI e u i hu hi r c,
     show D6RankTwo538.ev e u i (vcI c)=_ from ev_vcI e u i hu hi c,
     show D6RankTwo538.ev e u i (oldCI r 10)=_ from ev_oldCI e u i hu hi r 10]
 unfold reusableC newInv corr dot S CBunit
 simp only [List.map_cons,List.map_nil,sumR]
 have E:D6RankTwo538.ev e u i B=D6Short551Anchor.ev e u i B:=rfl
 rw [E]
 grind
theorem reusableDI_eval (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1):
 D6Short551Anchor.ev e u i reusableDI=reusableD e u i:=by
 unfold reusableDI reusableD
 change D6RankTwo538.ev e u i (mul6 dI B)=_
 rw [ev_mul e u i hu hi]
 rw [show D6RankTwo538.ev e u i dI=d0 e u i from ev_dI e u i hu hi]
 rfl
#print axioms ev_oldCI
#print axioms ev_vcI
#print axioms reusableCI_eval
#print axioms reusableDI_eval
end D6Short551ReusableCoeff
