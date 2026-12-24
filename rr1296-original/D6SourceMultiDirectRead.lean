import D6SourceMultiRow
import D6Tag1LiteralUpperObs
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open D6Tag1ActualUpperPorts D6LiteralTapes Polynomial Matrix AdjoinRoot D6FormalActualPorts D6LiteralTapes D6Tag1ActualCRT GammaUpperProductionCore
variable {I A K : Type*} [Fintype I] [CommRing A] [Nontrivial A] [Field K] [CharZero K]
local notation "PT" => Port (I) A
def genericXBank (i : Fin 2) : PT := if i=0 then pConst 1 else pConst 18
def genericShortReadTape {k : Nat} (p : Fin k→PT) (n : Nat) (i : Fin n) : PT :=
  generalBankTape p i.val
theorem genericShortReadTape_repr (φ : A→+*K) (d : I→A) (f : K[X]) (hf : f.Monic)
    {k : Nat} (p : Fin k→PT) (hp : (crtTapePoly φ d p).degree<f.degree) (i : Fin f.natDegree) :
    value φ d (genericShortReadTape p f.natDegree i)=(powerBasisAux' hf).repr (mk f (crtTapePoly φ d p)) i := by
  have hh := (Polynomial.modByMonic_eq_self_iff hf).2 hp
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun,AdjoinRoot.modByMonicHom_mk,hh]
  exact generalBankTape_coeff φ d p i.val
theorem genericXPoly (φ : A→+*K) (d : I→A) :
    crtTapePoly φ d (genericXBank (A:=A)) = 1+C 18*X := by
  unfold crtTapePoly polyOf
  rw [Fin.sum_univ_two]
  simp [genericXBank,value_const,map_ofNat]
theorem genericDirectShortRead (φ : A→+*K) (d : I→A) (hd : ∀ i,φ (d i)≠0)
    (f : K[X]) (hf : f.Monic) (hf33 : f.natDegree=33) (α : AdjoinRoot f)
    (M : Matrix (Fin f.natDegree) (Fin f.natDegree) PT) (phi : Fin f.natDegree→PT)
    (hM : M.map (value φ d)=alphaMatrix f hf α) {k : Nat} (p : Fin (k+1)→PT) (hk : k<33) :
    value φ d (sourceDot d (upperAdjRow d M phi) (genericShortReadTape p f.natDegree)) =
      obs f hf α (value φ d ∘ phi) (mk f (crtTapePoly φ d p)) := by
  have hl : (crtTapePoly φ d p).degree<f.degree := by
    rw [degree_eq_natDegree hf.ne_zero,hf33]
    exact (crtTapePoly φ d p).degree_le_natDegree.trans_lt (by exact_mod_cast ((general_bank_poly_deg φ d p).trans_lt hk))
  exact actual_read_observation φ d hd f hf (by omega) α _ M phi _ hM
    (genericShortReadTape_repr φ d f hf p hl)
#print axioms genericXPoly
#print axioms genericDirectShortRead
end AtlasD6SourceMultiCRT



