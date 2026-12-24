import D6Tag1ActualCRT
set_option linter.all false
namespace D6Tag1ActualCRT
open D6FormalActualPorts
variable {A K : Type*} [CommRing A] [Field K]
local notation "PT" => Port (Fin 364) A
def bank (raw : Fin 364→A) (s n : Nat) (hs : s+n≤364) (k : Fin n) : PT :=
  pConst (raw ⟨s+k.val,by omega⟩)
def g0Bank (raw : Fin 364→A) (k : Fin 12) : PT :=
  if hk : k.val<11 then bank raw 263 11 (by decide) ⟨k.val,hk⟩ else pConst 1
def gTailBank (raw : Fin 364→A) : Fin 9→PT := bank raw 276 9 (by decide)
def alphaBank (raw : Fin 364→A) : Fin 33→PT := bank raw 285 33 (by decide)
def alphaTailBank (raw : Fin 364→A) : Fin 9→PT := bank raw 318 9 (by decide)
def phiBank (raw : Fin 364→A) : Fin 33→PT := bank raw 327 33 (by decide)
def normalizeBank (raw : Fin 364→A) : Fin 4→PT := bank raw 360 4 (by decide)
def den274 : Fin 364→Nat := fun k=>if k=274 then 1 else 0
def rhoBank (raw : Fin 364→A) : PT := ⟨ctrEta raw,den274⟩
def etaBank (raw : Fin 364→A) : PT := ⟨-ctrXi raw,den274⟩
theorem den274_monom (d : Fin 364→A) : m d den274=d 274 := by
  unfold m
  rw [Finset.prod_eq_single (274 : Fin 364)]
  · simp [den274]
  · intro k _ hk; simp [den274,hk]
  · simp
theorem rho_274_value (φ : A→+*K) (raw d : Fin 364→A) :
    value φ d (rhoBank raw)=φ (raw 274)/φ (d 274) := by
  simp [value,rhoBank,ctrEta,den274_monom]
theorem eta_274_value (φ : A→+*K) (raw d : Fin 364→A) :
    value φ d (etaBank raw)= -φ (raw 275)/φ (d 274) := by
  simp [value,etaBank,ctrXi,den274_monom]
theorem actual_g0_bank_values (φ : A→+*K) (raw d : Fin 364→A) (k : Fin 12) :
    value φ d (g0Bank raw k)=if hk : k.val<11 then φ (raw ⟨263+k.val,by omega⟩) else 1 := by
  unfold g0Bank
  split_ifs <;> simp [bank,value_const]
theorem actual_upper_bank_values (φ : A→+*K) (raw d : Fin 364→A) :
    (∀ k : Fin 9, value φ d (gTailBank raw k)=φ (raw ⟨276+k.val,by omega⟩)) ∧
    (∀ k : Fin 33, value φ d (alphaBank raw k)=φ (raw ⟨285+k.val,by omega⟩)) ∧
    (∀ k : Fin 9, value φ d (alphaTailBank raw k)=φ (raw ⟨318+k.val,by omega⟩)) ∧
    (∀ k : Fin 33, value φ d (phiBank raw k)=φ (raw ⟨327+k.val,by omega⟩)) ∧
    (∀ k : Fin 4, value φ d (normalizeBank raw k)=φ (raw ⟨360+k.val,by omega⟩)) := by
  simp only [gTailBank,alphaBank,alphaTailBank,phiBank,normalizeBank,bank,value_const,true_and] <;> simp
#print axioms actual_g0_bank_values
#print axioms actual_upper_bank_values
#print axioms eta_274_value
end D6Tag1ActualCRT


