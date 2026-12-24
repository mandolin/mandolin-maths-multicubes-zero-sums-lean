import D6SourceGeneralLateZE
import D6Tag1ScaledYE
set_option linter.all false
namespace AtlasD6SourceCell
open Polynomial D6LiteralTapes D6FormalActualPorts D6PhysicalActualELiteral D6PhysicalComp36
open D6PhysicalProjectionCenters GammaActualLowerTerminal GammaActualLowerPortalJoined
variable {A K:Type*}[CommRing A][Nontrivial A][Field K]
local notation "PT" => Port (Fin 364) A
noncomputable def lateYGeneral (d raw:Fin 364→A)(q:A)(G:Fin 10→PT)(negate:Bool)(r:Nat)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT)(k:Fin 9):PT:=
 (centerY d raw q k (rescaleZ d (phasePort negate) (h215Tape d raw G) (lateZGeneral d raw q G r a b c) k)).1
noncomputable def lateEGeneral (d raw:Fin 364→A)(q:A)(G:Fin 10→PT)(negate:Bool)(r:Nat)(a:Fin (r+4)→PT)(b:Fin (r+2)→PT)(c:Fin r→PT){l m:Nat}(H:Fin l→PT)(err:Fin m→PT):Fin 9→PT:=
 let d0:=D0Tape d raw q G
 let bD:=padded (List.ofFn d0)
 let Z:=lateZGeneral d raw q G r a b c
 let EZ:=stageEZGeneral d raw q G r a b c H err
 let eps:=phasePort negate
 let h:=h215Tape d raw G
 let tau:=tau215 d raw G
 let DfT:=lateDf d raw q G negate
 let DDT:=lateDD d raw q G negate
 let ef:=EfTape d q bD (padded (List.ofFn DfT)) d0 Z EZ eps h (jTape d q tau 18) (jTape d q tau 5) (peTape negate)
 let zf:=rescaleZ d eps h Z
 let dx:=fun k=>(centerD d raw q k (rescaleD d eps h d0 k)).2
 let dy:=fun k=>(centerY d raw q k (zf k)).2
 EfinalTape d q (padded (List.ofFn DfT)) (padded (List.ofFn DDT)) zf ef dx dy (peTape negate)
lemma lateGeneral_tag1 (d raw:Fin 364→A)(q:A)(G:Fin 10→PT)(negate:Bool)(a:Fin 12→PT)(b:Fin 10→PT)(c:Fin 8→PT){l m:Nat}(H:Fin l→PT)(err:Fin m→PT):
 lateYGeneral d raw q G negate 8 a b c=lateY d raw q G negate a b c ∧ lateEGeneral d raw q G negate 8 a b c H err=lateE d raw q G negate a b c H err:=⟨rfl,rfl⟩
set_option maxHeartbeats 1250000 in
theorem actual_scaled_Y_EGeneral_identity (φ : A→+*K) (d raw : Fin 364→A) (hd : ∀i,φ (d i)≠0)
    (q : A) (G : Fin 10→PT) (negate : Bool) (r:Nat) (a : Fin (r+4)→PT) (b : Fin (r+2)→PT) (c : Fin r→PT)
    (h215 : d 215=raw 215*(lead215 G).num+raw 216*q)
    (h241 : d 241=raw 241+raw 242*q) (h252 : d 252=raw 252+raw 253*q)
    {l m : Nat} (H : Fin l→PT) (err : Fin m→PT)
    (hZ : ((pol φ d (lateZGeneral d raw q G r a b c))^3-P)%ₘ(pol φ d (D0Tape d raw q G))=
       C (φ q)*pol φ d (stageEZGeneral d raw q G r a b c H err)) :
    (((pol φ d (lateYGeneral d raw q G negate r a b c))^3-Pe (intPhase negate:K))%ₘ
      (pol φ d (lateDD d raw q G negate)))=
      C (φ q)*pol φ d (lateEGeneral d raw q G negate r a b c H err) := by
  let d0 := D0Tape d raw q G
  let Z := lateZGeneral d raw q G r a b c
  let EZ := stageEZGeneral d raw q G r a b c H err
  let eps := phasePort (A:=A) negate
  let h := h215Tape d raw G
  let tau := tau215 d raw G
  let j18 := jTape d q tau 18
  let j5 := jTape d q tau 5
  let PeT := peTape (A:=A) negate
  let zf := rescaleZ d eps h Z
  let di := rescaleD d eps h d0
  let dx := fun k=>(centerD d raw q k (di k)).2
  let dy := fun k=>(centerY d raw q k (zf k)).2
  let D := pol φ d d0
  let bD := padded (List.ofFn d0)
  let DfT := lateDf d raw q G negate
  let DDT := lateDD d raw q G negate
  let Df := pol φ d DfT
  let DD := pol φ d DDT
  let ef := EfTape d q bD (padded (List.ofFn DfT)) d0 Z EZ eps h j18 j5 PeT
  let G36 := change36 (value φ d eps)
  let Q := C (φ q)
  let HH := C (value φ d h)
  let TT := C (value φ d tau)
  let ZZ := pol φ d Z
  let ep := value φ d eps
  have heps : ep=(intPhase negate:K) := by simp [ep,eps,phasePort,value_const]
  have ht : d0 (Fin.last 9)=pConst 1 := rfl
  have ha := h215Tape_exact φ d raw hd q G h215
  obtain ⟨hm,hn,hb⟩:=D0Tape_spec φ d raw q G
  have hs := late_divisor_specs φ d raw q G negate
  obtain ⟨hfM,hfn,hfb⟩:=hs DfT (by simp [DfT])
  obtain ⟨hDM,hDn,hDb⟩:=hs DDT (by simp [DDT])
  have hv := actual_rescale_centered_DY φ d raw hd q eps h d0 Z ht h241 h252
  have hsc := actual_shared_cp_inputs φ d hd eps h d0 Z
  have ht' := cpTape_high φ d hd eps 9 d0
  rw [ht,value_const,map_one,one_mul] at ht'
  have hp9 : value φ d (cpTape d eps 9 d0 9)=36^9 := ht'
  rw [hp9,map_pow,C_ofNat] at hsc
  have hDf : Df=HH^18*(G36 D-36^9*X^9)+X^9 := by
    change pol φ d (monic9Tape di)=_
    rw [monic9Tape_value]
    exact hsc.1
  have hDX : pol φ d (rawDXL d eps d0)=G36 D-36^9*X^9 := by
    have B : pol φ d (rawDXL d eps d0)=
        polyOf (value φ d ∘ cpTape d eps 9 d0)-C (value φ d (cpTape d eps 9 d0 9))*X^9 := by
      ext k
      rcases lt_trichotomy k 9 with hk|rfl|hk
      · simp [pol,polyOf_coeff,rawDXL,hk,show k<10 by omega,coeff_sub,coeff_C_mul,coeff_X_pow,ne_of_lt hk,Ne.symm (ne_of_lt hk)]
      · simp [pol,polyOf_coeff,coeff_sub,coeff_C_mul,coeff_X_pow,rawDXL]
      · simp [pol,polyOf_coeff,show ¬k<10 by omega,not_lt_of_ge hk.le,coeff_sub,coeff_C_mul,coeff_X_pow,ne_of_gt hk,ne_of_lt hk]
    rw [B,cpTape_exact φ d hd,hp9,map_pow,C_ofNat]
    rfl
  have hDD : DD=HH^18*(G36 D-36^9*X^9)+X^9+Q*pol φ d dx := by
    change pol φ d (monic9Tape (fun k=>(centerD d raw q k (di k)).1))=_
    rw [monic9Tape_value]
    exact hv.1
  have hY : pol φ d (lateYGeneral d raw q G negate r a b c)=
        81*HH^5*G36 ZZ+Q*pol φ d dy := hv.2
  have hsZ : pol φ d zf=81*HH^5*G36 ZZ := hsc.2
  have hj18 : C (value φ d j18)=TT*geom (1+Q*TT) 18 := jTape_exact φ d hd q tau 18
  have hj5 : C (value φ d j5)=TT*geom (1+Q*TT) 5 := jTape_exact φ d hd q tau 5
  have hPe : pol φ d PeT=Pe ep := by rw [heps]; exact peTape_value φ d negate
  have F := actual_Ef_quotient_tape φ d hd q bD (padded (List.ofFn DfT)) D Df hm hn hb hfM hfn hfb
    d0 Z EZ eps h j18 j5 PeT
  have E := actual_Efinal_quotient_tape φ d hd q (padded (List.ofFn DfT)) (padded (List.ofFn DDT))
    Df DD hfM hfn hfb hDM hDn hDb zf ef dx dy PeT
  change pol φ d ef=_ at F
  change pol φ d (lateEGeneral d raw q G negate r a b c H err)=_ at E
  rw [hDX,hj18,hj5,hPe,hDf] at F
  change ((pol φ d (lateYGeneral d raw q G negate r a b c))^3-Pe (intPhase negate:K))%ₘDD=_
  rw [hY,←heps,E,F,hsZ,hPe,hDf,hDD]
  have he6 : ep^6=1 := by rw [heps]; cases negate <;> norm_num [intPhase]
  exact actual_terminal_rescale_and_center D ZZ (pol φ d EZ) (pol φ d dx) (pol φ d dy)
    (φ q) ep (value φ d h) (value φ d tau) hm he6 ha hZ (hDf ▸ hfM) (hDD ▸ hDM)
#print axioms actual_scaled_Y_EGeneral_identity
end AtlasD6SourceCell
