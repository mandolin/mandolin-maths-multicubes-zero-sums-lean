import D6Tag1LiteralUpperObs
set_option linter.all false
namespace D6Tag1ActualUpperPorts
open Polynomial Matrix AdjoinRoot D6FormalActualPorts D6LiteralTapes D6Tag1ActualCRT GammaUpperProductionCore
variable {A K : Type*} [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (Fin 364) A
def sourceXBank (i : Fin 2) : PT := if i=0 then pConst 1 else pConst 18
def shortReadTape {k : Nat} (p : Fin k→PT) (n : Nat) (i : Fin n) : PT :=
  bankTape p i.val
theorem shortReadTape_repr (φ : A→+*K) (d : Fin 364→A) (f : K[X]) (hf : f.Monic)
    {k : Nat} (p : Fin k→PT) (hp : (bankPoly φ d p).degree<f.degree) (i : Fin f.natDegree) :
    value φ d (shortReadTape p f.natDegree i)=(powerBasisAux' hf).repr (mk f (bankPoly φ d p)) i := by
  have hh := (Polynomial.modByMonic_eq_self_iff hf).2 hp
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun,AdjoinRoot.modByMonicHom_mk,hh]
  exact bankTape_coeff φ d p i.val
theorem sourceXPoly (φ : A→+*K) (d : Fin 364→A) :
    bankPoly φ d (sourceXBank (A:=A)) = 1+C 18*X := by
  unfold bankPoly polyOf
  rw [Fin.sum_univ_two]
  simp [sourceXBank,value_const,map_ofNat]
theorem directShortRead (φ : A→+*K) (d : Fin 364→A) (hd : ∀ i,φ (d i)≠0)
    (f : K[X]) (hf : f.Monic) (hf33 : f.natDegree=33) (α : AdjoinRoot f)
    (M : Matrix (Fin f.natDegree) (Fin f.natDegree) PT) (phi : Fin f.natDegree→PT)
    (hM : M.map (value φ d)=alphaMatrix f hf α) {k : Nat} (p : Fin (k+1)→PT) (hk : k<33) :
    value φ d (sourceDot d (upperAdjRow d M phi) (shortReadTape p f.natDegree)) =
      obs f hf α (value φ d ∘ phi) (mk f (bankPoly φ d p)) := by
  have hl : (bankPoly φ d p).degree<f.degree := by
    rw [degree_eq_natDegree hf.ne_zero,hf33]
    exact (bankPoly φ d p).degree_le_natDegree.trans_lt (by exact_mod_cast ((bank_poly_deg φ d p).trans_lt hk))
  exact actual_read_observation φ d hd f hf (by omega) α _ M phi _ hM
    (shortReadTape_repr φ d f hf p hl)
#print axioms sourceXPoly
#print axioms directShortRead
end D6Tag1ActualUpperPorts


