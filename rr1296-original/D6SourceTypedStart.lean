import D6SourceStart
set_option linter.all false
namespace AtlasD6SourceCell
open D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualUpperPorts D6Tag1ActualBasisPort
variable {A K:Type*}[CommRing A][Nontrivial A][Field K][CharZero K][DecidableEq A]
local notation "PT" => Port (Fin 364) A
local notation "C0" => Cell (Fin 364) A
lemma sourceMono_port (u i:PT)(j:Fin 6):
 toPort (sourceMono (.localized u) (.localized i) j)=sourceUS u i j:=by
 fin_cases j <;> norm_num [sourceMono,sourceUS,toPort,mul]
def typedStart (d:Fin 364→A)(a:Fin 24→PT)(r:Fin 30):SourceKx (Fin 364) A:=
 ⟨sourceStartCoeff d a r,.plain 0⟩
def typedStartRead (d:Fin 364→A)(u i:PT)(q:A)(a:Fin 24→PT)(r:Fin 30):C0:=
 sourceKxVal d (.localized u) (.localized i) (.plain q) (typedStart d a r).c (typedStart d a r).e
theorem typedStartRead_port (d:Fin 364→A)(u i:PT)(q:A)(a:Fin 24→PT)(r:Fin 30):
 toPort (typedStartRead d u i q a r)=startRead d u i a r:=by
 have hz (p:PT):pAdd d p (pConst 0)=p:=by simp [pAdd,pConst,flat,m]
 have hmul (j:Fin 6):
   toPort (sourceLeftTerm (sourceStartCoeff d a r j) (sourceMono (.localized u) (.localized i) j))=
   if coefLive r j then pMul (startCoeff d a r j) (sourceUS u i j) else pConst 0:=by
   unfold sourceLeftTerm
   rw [sourceStartCoeff_truthful]
   cases hb:coefLive r j <;> simp [hb,mul_port,sourceStartCoeff_port,sourceMono_port]
 unfold typedStartRead sourceKxVal typedStart
 rw [add_port,mul_port,toPort_plain,toPort_plain]
 have hp:pMul (pConst q) (pConst 0)= (pConst 0:PT):=by simp [pMul,pConst]
 rw [hp,hz]
 unfold sourceKxLow cellSum
 rw [cellFold_port,List.map_ofFn]
 unfold startRead
 simp only [Function.comp_def,hmul,toPort_plain]
theorem typedStartRead_field (φ:A→+*K)(d:Fin 364→A)(hd:∀i,φ (d i)≠0)(u i:PT)(q:A)(a:Fin 24→PT)(r:Fin 30):
 D6FormalActualPorts.value φ d (toPort (typedStartRead d u i q a r))=
 D6FormalActualPorts.value φ d (startRead d u i a r):=by rw [typedStartRead_port]
#print axioms typedStartRead_port
end AtlasD6SourceCell