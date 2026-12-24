import RR1296D4B2ActualPhysicalSemantic
import RR1296D4B2ActualNeutralClear
namespace RR1296D4B2ActualPhysicalUpperTerminal
open RR1296D4B2ActualPhysicalSemantic Polynomial D6FormalActualPorts D6Tag1ActualCRT D6Tag1ActualUpperPorts AtlasD6ActualFinalPoly RR1296D4B2ActualUpperRawLocality RR1296D4B2ActualNeutralClear RR1296D4B2ActualUpperBankReverse RR1296D4B2ActualUpperTerminalReverse RR1296D4B2ActualIdealIndex RR1296D4B2ActualTargetInterpolation GammaActualUpperCRT
set_option maxHeartbeats 1500000
local notation "one" => (fun _ : Fin 364 => (1:ℤ))
local notation "φ" => (Int.castRingHom ℚ)
abbrev PT:=Port (Fin 364) ℤ
lemma physical_terminal (raw:Fin 364→ℤ)(q:ℤ)(hq:q≠0)(Dp:Fin 10→PT)(Yp Ep:Fin 9→PT)(D Y e g a Tg Ta:ℤ[X])
 (hld:bankPoly φ one Dp=D.map φ)(hly:bankPoly φ one Yp=Y.map φ)(hle:bankPoly φ one Ep=e.map φ)
 (hD:D.Monic)(hD9:D.natDegree=9)(hg:g.Monic)(hg11:g.natDegree=11)(ha:a.natDegree<33)(hTg:Tg.natDegree<9)(hTa:Ta.natDegree<9)
 (hgR:g+(Y-g)%ₘ D+C q*Tg=g)(haR:a-a%ₘ D+C q*Ta=a)(harem:a%ₘ D=C q*Ta)
 (hY:(Y^3-targetP)%ₘ D=C q*e)
 (f:ℤ[X])(hf:f.Monic)(hf33:f.natDegree=33)(hfEq:f=g^3-targetP)
 (n:ℕ)(hn:0<n)(t y H S Z:ℤ)(hroot:(n:ℤ)∣f.eval t)(hgy:((g.eval t:ℤ):ZMod n)=(y:ZMod n))
 (hNorm:Algebra.norm ℤ (AdjoinRoot.mk f a)=(n:ℤ)*q^9)
 (hsum:Ideal.span ({AdjoinRoot.mk f a}:Set (AdjoinRoot f))⊔Ideal.span ({AdjoinRoot.of f (n:ℤ)}:Set (AdjoinRoot f))=sourceIdeal f n t)
 (hS:(S:ZMod n)=(H:ZMod n)*(1+18*(t:ZMod n)))(hZ:(Z:ZMod n)=3*(H:ZMod n)^2*(y:ZMod n)):
 ∃w:Fin 364→ℤ,(∀k,k.val<263→w k=raw k)∧w 274=1∧w 275=0∧
 (let out:=outDirect one w (upperDirect one w q Dp Yp Ep)
 out.1=(n:ℤ) ∧ out.2.1=H ∧ out.2.2.1=S ∧ out.2.2.2.1=Z):=by
 let v:=patchUpper raw g a Tg Ta
 let P:=upperDirect one v q Dp Yp Ep
 have Hr:=physical_semantic v q Dp Yp Ep _ _ _ hld hly hle (hD.map φ) (by rw [hD.natDegree_map,hD9])
 have ht:=actual_source_upper_terminal raw one q hq D Y e g a Tg Ta hD hD9 hg hg11 ha hTg hTa rfl hgR haR harem hY f hf hf33 hfEq n hn t y H S Z hroot hgy hNorm hsum hS hZ
 obtain ⟨hN',l,jh,js,jz,hH',hS'',hZ''⟩:=physical_int_translations P _ Hr n H S Z ht.1 ht.2
 let w:=setFinal v l jh js jz
 have hp:∀k:Fin 364,k.val<360→w k=v k:=fun k hk=>setFinal_low v l jh js jz k hk
 refine ⟨w,fun k hk=>(hp k (by omega)).trans (patchUpper_low raw g a Tg Ta k hk),?_,?_,?_⟩
 · rw [hp 274 (by decide)];exact patchUpper_274 raw g a Tg Ta
 · rw [hp 275 (by decide)];exact patchUpper_275 raw g a Tg Ta
 dsimp only
 rw [upperDirect_agree360 one v w q Dp Yp Ep hp]
 exact actual_neutral_final_return v one (fun _=>rfl) P (n:ℤ) H S Z l jh js jz hN' hH' hS'' hZ''
#print axioms physical_terminal
end RR1296D4B2ActualPhysicalUpperTerminal
