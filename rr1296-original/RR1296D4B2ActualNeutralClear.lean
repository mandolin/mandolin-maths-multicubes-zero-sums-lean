import RR1296D4B2ActualUpperTerminalReverse
import D6Tag1PhysicalChartUpperClear
namespace RR1296D4B2ActualNeutralClear
open D6Tag1ActualCRT D6Tag1ActualUpperPorts D6Tag1InputBridge D6FormalActualPorts
variable {A K:Type*}[CommRing A][Nontrivial A][Field K]
lemma actual_neutral_clear (d:Fin 364→A)(hd:∀i,d i=1)(P:PhysicalUpper A):
 tag1Clear d (readUnaltered P.N) (readUnaltered P.H) (readUnaltered P.S) (readUnaltered P.Z) (readUnaltered P.E)=(P.N.num,P.H.num,P.S.num,P.Z.num,P.E.num):=by
 unfold tag1Clear
 rw [cleared_one_literal]
 simp [flat,m,hd,adopt,readUnaltered]
lemma actual_neutral_read (φ:A→+*K)(d:Fin 364→A)(hd:∀i,d i=1)(P:PhysicalUpper A):
 readPhysicalUpper φ d P=⟨φ P.N.num,φ P.H.num,φ P.S.num,φ P.Z.num,φ P.E.num⟩:=by
 simp [readPhysicalUpper,value,m,hd]
def setFinal (raw:Fin 364→ℤ)(l h s z:ℤ)(k:Fin 364):ℤ:=if k=360 then l else if k=361 then h else if k=362 then s else if k=363 then z else raw k
lemma setFinal_low (raw:Fin 364→ℤ)(l h s z:ℤ)(k:Fin 364)(hk:k.val<360):setFinal raw l h s z k=raw k:=by
 have h1:k≠360:=by intro E;have H:=congrArg (fun x:Fin 364=>x.val) E;norm_num at H;omega
 have h2:k≠361:=by intro E;have H:=congrArg (fun x:Fin 364=>x.val) E;norm_num at H;omega
 have h3:k≠362:=by intro E;have H:=congrArg (fun x:Fin 364=>x.val) E;norm_num at H;omega
 have h4:k≠363:=by intro E;have H:=congrArg (fun x:Fin 364=>x.val) E;norm_num at H;omega
 simp [setFinal,h1,h2,h3,h4]
lemma actual_neutral_final_return (raw:Fin 364→ℤ)(d:Fin 364→ℤ)(hd:∀i,d i=1)(P:PhysicalUpper ℤ)(n H S Z l jh js jz:ℤ)
 (hN:P.N.num=n)(hH:H=l*P.H.num+n*jh)(hS:S=l*P.S.num+n*js)(hZ:Z=l^2*P.Z.num+n*jz):
 let o:=tag1Normal (setFinal raw l jh js jz) (tag1Clear d (readUnaltered P.N) (readUnaltered P.H) (readUnaltered P.S) (readUnaltered P.Z) (readUnaltered P.E))
 o.1=n ∧ o.2.1=H ∧ o.2.2.1=S ∧ o.2.2.2.1=Z := by
 rw [actual_neutral_clear d hd P]
 dsimp [tag1Normal,setFinal]
 simp [hN,hH,hS,hZ]
#print axioms actual_neutral_clear
#print axioms actual_neutral_final_return
end RR1296D4B2ActualNeutralClear

