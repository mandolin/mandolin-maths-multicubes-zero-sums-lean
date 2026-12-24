import RR1296D4B2ActualSameQBaseAndFour
import RR1296D4B2ActualProjectiveNeutralAssembly
import D6Tag1CenteredFixedErrors
namespace RR1296D4B2ActualFixedBaseNeutral
open D6Tag1ActualUpperPorts D6PhysicalH0Exact D6FormalActualPorts RR1296D4B2ActualNeutralWitness

def patchFixed (raw:Fin 364→ℤ)(η ξ du di:ℤ)(k:Fin 364):ℤ:=if k=137 then η else if k=138 then ξ else if k=139 then 1 else if k=140 then 0 else if k=141 then du else if k=142 then di else raw k

def fixedBank (base raw:Fin 364→ℤ)(q b:ℤ)(k:Fin 364):ℤ:=if k=137 then raw 137*b+raw 138*q else if k=139 then raw 139+raw 140*q else base k
lemma actual_fixed_base_neutral (raw base:Fin 364→ℤ)(q:ℕ)[Fact q.Prime](b bu bi u i:ℤ)
 (hb:(b:ZMod q)≠0)(hu:(u:ZMod q)*(b:ZMod q)=(bu:ZMod q))(hi:(i:ZMod q)*(b:ZMod q)=(bi:ZMod q)):
 ∃ w:Fin 364→ℤ,(∀k,k.val<137→w k=raw k) ∧
 let d:=fixedBank base w (q:ℤ) b
 d 137=1 ∧ d 139=1 ∧ (actual_u_from_lower d w (q:ℤ) b bu).num=u ∧ (actual_i_from_lower d w (q:ℤ) b bi).num=i := by
 obtain ⟨η,ξ,du,di,hB,hU,hI⟩:=neutral_projective_witness q bu bi b 1 u i (by simpa using hb) (by simpa using hu) (by simpa using hi)
 let w:=patchFixed raw η ξ du di
 let d:=fixedBank base w (q:ℤ) b
 have H137:d 137=1:=by simp [d,fixedBank,w,patchFixed];simpa using hB
 have H139:d 139=1:=by simp [d,fixedBank,w,patchFixed]
 refine ⟨w,?_,H137,H139,?_,?_⟩
 · intro k hk
   have H (n:Fin 364)(hn:137≤n.val):k≠n:=fun E=>by rw [E] at hk;omega
   simp [w,patchFixed,H 137 (by decide),H 138 (by decide),H 139 (by decide),H 140 (by decide),H 141 (by decide),H 142 (by decide)]
 · simp [actual_u_from_lower,fixedCenterU,fixedLead137,physInv,physCenter,pMul,pAdd,pConst,unitPort,flat,m,w,patchFixed];rw [show fixedBank base (patchFixed raw η ξ du di) (q:ℤ) b 137=1 from H137,mul_one];simpa using hU
 · simp [actual_i_from_lower,fixedCenterI,fixedLead137,physInv,physCenter,pMul,pAdd,pConst,unitPort,flat,m,w,patchFixed];rw [show fixedBank base (patchFixed raw η ξ du di) (q:ℤ) b 137=1 from H137,mul_one];simpa using hI
#print axioms actual_fixed_base_neutral
end RR1296D4B2ActualFixedBaseNeutral

