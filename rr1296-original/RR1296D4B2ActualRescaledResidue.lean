import RR1296D4B2ActualStartLateDYE
namespace RR1296D4B2ActualRescaledResidue
open Polynomial D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalProjectionCenters D6PhysicalComp36 D6LiteralTapes D6Tag1ActualCRT
set_option maxHeartbeats 1200000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
abbrev PT:=Port (Fin 364) ℤ
lemma scale_identity {K:Type*}[Field K](h:K)(h6:6*h=1):h^18*36^9=1:=by
 calc
  h^18*36^9=(6*h)^18:=by ring
  _=1:=by rw [h6];simp
lemma actual_rescale_modq (p:ℕ)[Fact p.Prime](raw:Fin 364→ℤ)(G:Fin 10→PT)(A:Fin 12→PT)(B:Fin 10→PT)(C0:Fin 8→PT)
 (h215:raw 215*(lead215 G).num+raw 216*(p:ℤ)=1)
 (D Y:ℤ[X])
 (hD:D.map (Int.castRingHom (ZMod p))=
  C (value (Int.castRingHom (ZMod p)) one (h215Tape one raw G))^18*
  GammaActualLowerTerminal.change36 1 (pol (Int.castRingHom (ZMod p)) one (D0Tape one raw (p:ℤ) G)))
 (hY:Y.map (Int.castRingHom (ZMod p))=
  81*C (value (Int.castRingHom (ZMod p)) one (h215Tape one raw G))^5*
  GammaActualLowerTerminal.change36 1 (tap (Int.castRingHom (ZMod p)) one (lateZ one raw (p:ℤ) G A B C0))):
 (∀k:Fin 9,((rescaleD one (phasePort false) (h215Tape one raw G) (D0Tape one raw (p:ℤ) G) k).num:ZMod p)=(D.coeff k.val:ZMod p)) ∧
 (∀k:Fin 9,((rescaleZ one (phasePort false) (h215Tape one raw G) (lateZ one raw (p:ℤ) G A B C0) k).num:ZMod p)=(Y.coeff k.val:ZMod p)):=by
 let φ:=Int.castRingHom (ZMod p)
 have hd:∀i:Fin 364,φ (one i)≠0:=by intro;simp [φ]
 have H6:=h215Tape_exact φ one raw hd (p:ℤ) G h215.symm
 have h6:6*value φ one (h215Tape one raw G)=1:=by simpa [φ] using H6
 have hT:D0Tape one raw (p:ℤ) G (Fin.last 9)=pConst 1:=rfl
 have htop:=cpTape_high φ one hd (phasePort false) 9 (D0Tape one raw (p:ℤ) G)
 rw [hT,value_const,map_one,one_mul] at htop
 have htop':value φ one (cpTape one (phasePort false) 9 (D0Tape one raw (p:ℤ) G) 9)=36^9:=htop
 have cp:=actual_shared_cp_inputs φ one hd (phasePort false) (h215Tape one raw G) (D0Tape one raw (p:ℤ) G) (lateZ one raw (p:ℤ) G A B C0)
 have hp:(value φ one (phasePort false):ZMod p)=1:=by simp [phasePort,intPhase,value_const,φ]
 rw [hp,htop'] at cp
 change (tap φ one _+X^9=C (value φ one (h215Tape one raw G))^18*(GammaActualLowerTerminal.change36 1 (pol φ one (D0Tape one raw (p:ℤ) G))-C ((36:ZMod p)^9)*X^9)+X^9) ∧ _ at cp
 have Htop:C (value φ one (h215Tape one raw G))^18*C ((36:ZMod p)^9)=(1:(ZMod p)[X]):=by
  rw [←map_pow,←map_mul,scale_identity _ h6,map_one]
 have Hd:tap φ one (rescaleD one (phasePort false) (h215Tape one raw G) (D0Tape one raw (p:ℤ) G))+X^9=D.map φ:=by
  rw [cp.1,mul_sub,←mul_assoc,Htop,one_mul,sub_add_cancel]
  exact hD.symm
 have Hy:tap φ one (rescaleZ one (phasePort false) (h215Tape one raw G) (lateZ one raw (p:ℤ) G A B C0))=Y.map φ:=by rw [cp.2];exact hY.symm
 constructor
 · intro k
   have H:=congrArg (fun P:(ZMod p)[X]=>P.coeff k.val) Hd
   simp only [tap,polyOf_coeff,coeff_add,k.isLt,dif_pos,Function.comp_apply,coeff_X_pow,ne_of_lt k.isLt,if_false,add_zero,coeff_map] at H
   simpa [φ,value,m] using H
 · intro k
   have H:=congrArg (fun P:(ZMod p)[X]=>P.coeff k.val) Hy
   simp only [tap,polyOf_coeff,k.isLt,dif_pos,Function.comp_apply,coeff_map] at H
   simpa [φ,value,m] using H
#print axioms actual_rescale_modq
end RR1296D4B2ActualRescaledResidue
