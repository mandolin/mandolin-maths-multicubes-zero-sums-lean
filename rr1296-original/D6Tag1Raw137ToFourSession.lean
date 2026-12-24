import D6Tag1CofInputSameRaw
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open D6FormalActualPorts D6Tag1ActualProjective D6PhysicalMovingInputs
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K]
def raw137Of364 (raw : Fin 364→A) : Fin 137→A := fun k=>raw ⟨k.val,by omega⟩
def raw364CofactorPoints (raw : Fin 364→A) (c : CofInputScalars A) : FourLowerPorts A :=
  cofactorFourPorts (raw137Of364 raw) c
theorem raw364CofactorSession (φ : A→+*K) (d raw : Fin 364→A) (c : CofInputScalars A)
    (h : ∀j,CofRegularWitness (raw137Of364 raw) c j)
    (inv : let P := raw364CofactorPoints raw c; ∀j, d (iRead j)=raw (iRead j)*(zInput j (P.z j)).num+raw (iNext j)*c.q)
    (ctr : ∀j, d (cRead j)=raw (cRead j)+raw (cNext j)*c.q)
    (i167 : let P := raw364CofactorPoints raw c
       d 167=raw 167*(projective d raw c.q 1 (P.x 1) (P.y 1) (P.z 1) (P.E 1)).2.1.num+raw 168*c.q)
    (i169 : let P := raw364CofactorPoints raw c
       d 169=raw 169*(projective d raw c.q 2 (P.x 2) (P.y 2) (P.z 2) (P.E 2)).1.num+raw 170*c.q)
    (i171 : let P := raw364CofactorPoints raw c
       d 171=raw 171*(pAdd d (projective d raw c.q 3 (P.x 3) (P.y 3) (P.z 3) (P.E 3)).2.1 (pConst 2)).num+raw 172*c.q)
    (i173 : let P := raw364CofactorPoints raw c
       d 173=raw 173*(f3Value d raw c.q (projective d raw c.q 3 (P.x 3) (P.y 3) (P.z 3) (P.E 3)).2.1).num+raw 174*c.q) :
    FourLowerSession φ d raw c.q (raw364CofactorPoints raw c) :=
  ⟨inv,ctr,(fun j=>cofactorPorts_regular φ d (raw137Of364 raw) c j (h j)),i167,i169,i171,i173⟩
#print axioms raw364CofactorSession
end D6Tag1ActualUpperPorts

