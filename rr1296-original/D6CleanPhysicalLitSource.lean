import D6CleanPhysicalPolyExpr
namespace AtlasD6PhysicalLitSource
open AtlasD6PhysicalExpr AtlasD6PhysicalPolyExpr D6FormalActualPorts D6Tag1FixedDV GammaActualKxLane GammaActualFixedNorExpr GammaActualIntegralLiterals GammaActualIntegralFixedHandoff GammaActualAllFixedNat
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K]
noncomputable section
def kxPE (a b c e:ℤ):PE I A :=
 .lit ⟨fun j=>pConst (if j=0 then (a:A) else if j=1 then (b:A) else if j=2 then (c:A) else if j=3 then (e:A) else 0),pConst 0⟩
def litPE (a b c e:ℤ)(n k:Nat):PE I A:=if k=n then kxPE a b c e else zlit
lemma read_kx (φ:A→+*K)(d:I→A)(a b c e:ℤ):
 readExpr φ d (kxPE a b c e)=kx (a:K) (b:K) (c:K) (e:K) := by
 simp [kxPE,readExpr,kx,PhysicalKx.read,value_const,Function.comp_def]
 funext j
 split_ifs <;> simp
lemma read_litPE (φ:A→+*K)(d:I→A)(a b c e:ℤ)(n:Nat):
 readExpr φ d ∘ litPE a b c e n=litTerm (a:K) (b:K) (c:K) (e:K) n := by
 funext k
 by_cases hk:k=n <;> simp [litPE,litTerm,monoE,Function.comp_def,hk,read_kx,read_zlit]
def pP : Nat→PE I A := pAddE (litPE 128 0 0 0 6) (litPE (-8192) 0 0 0 0)
lemma read_pP (φ:A→+*K)(d:I→A):readExpr φ d ∘ (pP:Nat→PE I A)=integralP := by
 simp only [pP,read_pAddE,read_litPE,integralP]
 norm_num
def pwrPE (a:Nat→PE I A):Nat→Nat→PE I A
 | 0=>litPE 1 0 0 0 0
 | n+1=>pMulE (pwrPE a n) a
lemma read_pwrPE (φ:A→+*K)(d:I→A)(a:Nat→PE I A)(n:Nat):
 readExpr φ d ∘ pwrPE a n=pwr (readExpr φ d ∘ a) n := by
 induction n with
 | zero=>simp [pwrPE,read_litPE,pwr.eq_1,eOne,litTerm,monoE,kx,zeroLit]
 | succ n ih=>simp [pwrPE,read_pMulE,pwr.eq_2,ih]
def pQuartic (r:Bool):Nat→PE I A :=
 let s:ℤ:=if r then -1 else 1
 pAddE (pAddE (pAddE (pAddE (litPE 1 0 0 0 4) (litPE 0 (2*s) (2*s) 0 3)) (litPE 8 4 2 0 2))
  (litPE (8*s) (8*s) (4*s) 0 1)) (litPE 0 0 8 0 0)
lemma read_pQuartic (φ:A→+*K)(d:I→A)(r:Bool):
 readExpr φ d ∘ (pQuartic r:Nat→PE I A)=quartic r := by
 cases r <;> simp [pQuartic,quartic,read_pAddE,read_litPE] <;> norm_num
def pBlock9 : Nat→PE I A := pAddE (litPE 1 0 0 0 1) (litPE (-2) 0 0 0 0)
lemma read_pBlock9 (φ:A→+*K)(d:I→A):
 readExpr φ d ∘ (pBlock9:Nat→PE I A)=block9 := by
 simp [pBlock9,block9,read_pAddE,read_litPE]
def pH : Nat→PE I A :=
 pMulE (pMulE (pMulE (pMulE (pMulE (pMulE (pMulE
 (pwrPE (litPE 1 0 0 0 3) 0) (pwrPE (litPE 1 0 0 0 6) 0))
 (pwrPE (litPE 1 0 0 0 6) 0)) (pwrPE (litPE 1 0 0 0 1) 0))
 (pwrPE (litPE 1 0 0 0 2) 0)) (pwrPE (pQuartic false) 0)) (pwrPE (pQuartic true) 1)) (pwrPE pBlock9 2)
theorem read_pH (φ:A→+*K)(d:I→A):
 readExpr φ d ∘ (pH:Nat→PE I A)=hExpr D6PhysicalTag1.tag1 := by
 simp only [pH,read_pMulE,read_pwrPE,read_pQuartic,read_pBlock9,read_litPE,hExpr,actualHexpr,D6PhysicalTag1.tag1,flag,pwr.eq_1]
 rfl
#print axioms read_pP
#print axioms read_pH
end
end AtlasD6PhysicalLitSource