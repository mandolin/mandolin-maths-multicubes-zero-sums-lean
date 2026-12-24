import D6CleanPhysicalExpr
import D6Tag1PhysicalInitResidual
namespace AtlasD6PhysicalPolyExpr
noncomputable section
open AtlasD6PhysicalExpr D6FormalActualPorts D6Tag1FixedDV D6Tag1ActualBasisPort GammaActualKxLane GammaActualFixedBasis GammaActualFixedNorExpr GammaActualFixedCorporate
variable {I A K:Type*}[Fintype I][CommRing A][Nontrivial A][Field K][CharZero K]
def zlit : PE I A:=.lit ⟨fun _=>pConst 0,pConst 0⟩
def intLit (c:ℤ):PE I A:=.lit ⟨fun j=>pConst (if j=0 then (c:A) else 0),pConst 0⟩
def sumsPE : List (PE I A)→PE I A
 | []=>zlit
 | x::xs=>.plus x (sumsPE xs)
lemma read_zlit (φ:A→+*K)(d:I→A):readExpr φ d (zlit:PE I A)=zeroLit := by
 simp [zlit,readExpr,PhysicalKx.read,zeroLit,value_const,Function.comp_def]
lemma read_sums (φ:A→+*K)(d:I→A)(xs:List (PE I A)):
 readExpr φ d (sumsPE xs)=sums (xs.map (readExpr φ d)) := by
 induction xs with
 | nil=>exact read_zlit φ d
 | cons a l ih=>simp only [sumsPE,readExpr,sums,List.map_cons,ih]
def pMulE (a b:Nat→PE I A)(k:Nat):PE I A:=
 sumsPE ((Finset.antidiagonal k).toList.map (fun ab=>.times (a ab.1) (b ab.2)))
def pAddE (a b:Nat→PE I A)(k:Nat):PE I A:=.plus (a k) (b k)
def pSubE (a b:Nat→PE I A)(k:Nat):PE I A:=.plus (a k) (.neg (b k))
def pCubeE (a:Nat→PE I A):Nat→PE I A:=pMulE a (pMulE a a)
def pScale3E (a:Nat→PE I A)(k:Nat):PE I A:=.times (intLit 3) (a k)
lemma read_pMulE (φ:A→+*K)(d:I→A)(a b:Nat→PE I A):
 readExpr φ d ∘ pMulE a b=mul (readExpr φ d ∘ a) (readExpr φ d ∘ b) := by
 funext k
 simp [pMulE,mul,read_sums,List.map_map,Function.comp_def,readExpr]
lemma read_pAddE (φ:A→+*K)(d:I→A)(a b:Nat→PE I A):
 readExpr φ d ∘ pAddE a b=GammaActualFixedNorExpr.add (readExpr φ d ∘ a) (readExpr φ d ∘ b) := rfl
lemma read_pSubE (φ:A→+*K)(d:I→A)(a b:Nat→PE I A):
 readExpr φ d ∘ pSubE a b=sub (readExpr φ d ∘ a) (readExpr φ d ∘ b) := rfl
lemma read_intLit (φ:A→+*K)(d:I→A):
 readExpr φ d (intLit 3:PE I A)=t3Lit := by
 simp [intLit,readExpr,PhysicalKx.read,t3Lit,value_const,Function.comp_def]
 funext k; by_cases hk:k=0 <;> simp [hk,map_ofNat]
lemma read_pCubeE (φ:A→+*K)(d:I→A)(a:Nat→PE I A):
 readExpr φ d ∘ pCubeE a=cube (readExpr φ d ∘ a) := by simp [pCubeE,cube,read_pMulE]
lemma read_pScale3E (φ:A→+*K)(d:I→A)(a:Nat→PE I A):
 readExpr φ d ∘ pScale3E a=scale3 (readExpr φ d ∘ a) := by funext k; simp [pScale3E,scale3,readExpr,read_intLit,Function.comp_def]
def pNorE (P a b c:Nat→PE I A):Nat→PE I A:=
 pSubE (pAddE (pCubeE a) (pMulE P (pAddE (pCubeE b) (pMulE P (pCubeE c))))) (pScale3E (pMulE (pMulE a b) (pMulE c P)))
theorem read_pNorE (φ:A→+*K)(d:I→A)(P a b c:Nat→PE I A):
 readExpr φ d ∘ pNorE P a b c=actualNor (readExpr φ d ∘ P) (readExpr φ d ∘ a) (readExpr φ d ∘ b) (readExpr φ d ∘ c) := by
 simp [pNorE,actualNor,read_pSubE,read_pAddE,read_pCubeE,read_pMulE,read_pScale3E]
#print axioms read_pNorE
end
end AtlasD6PhysicalPolyExpr