import RR1296D4B2ActualRootEvaluationAdj
namespace RR1296D4B2ActualRootCProduct
open RR1296D4B2ActualRootEvaluationAdj
open AtlasD6TowerRecursion AtlasD6NuCombine AtlasSixBridge AtlasEmbed AtlasD6ActualNorm D6Tag1DnormActual D6ActualJbase
variable {S B:Type*}[CommRing S][CommRing B]
lemma relativeNormTape_actual (t d n:Nat→S) (bar:S) (k:Nat) (U:Fin (2^k)→S) (H:S) :
    relativeNormTape d k U=(actualDnormNO t d n bar k U H).1 := by
  induction k generalizing H with
  | zero=>rfl
  | succ k ih=>simp only [relativeNormTape,actualDnormNO]; exact ih _ _
noncomputable def rootCphysical_product (v:Fin 137→ℤ) (f:W→+*B) (t:Nat→B)
    (ht:∀k,t k^2=f ((normInputs (embed v)).2.1 k)) := by
  let d:Nat→W:=(normInputs (embed v)).2.1
  let h:=rootEval t ht 4
  let U:=fun j=>enc ((AtlasRaw137.exactStart (embed v)).U j)
  let N:=actualN (embed v)
  let c:=enc (AtlasSix.barOf N)
  have H:=rootEval_actualL_product t ht 4 U
  rw [relativeNormTape_actual (normInputs (embed v)).1 d (normInputs (embed v)).2.2 (enc (AtlasSix.barOf (AtlasRaw137.exactStart (embed v)).x)) 4 U (enc (AtlasRaw137.exactStart (embed v)).H0)] at H
  have HE : enc N=(actualDnormNO (normInputs (embed v)).1 d (normInputs (embed v)).2.2 (enc (AtlasSix.barOf (AtlasRaw137.exactStart (embed v)).x)) 4 U (enc (AtlasRaw137.exactStart (embed v)).H0)).1 := by unfold N actualN;rw [enc_decode];rfl
  rw [←HE] at H
  have E : h.read (Cphysical v)=f c*h.read (actualL d 4 U) := by unfold Cphysical actualRelativeL;rw [h.read_smul];rfl
  have hbar : f (enc N)*f c=f (enc ((AtlasSix.rOf N) • AtlasSix.one6)) := by rw [←map_mul,←enc_mul,AtlasSix.bar_product]
  exact calc h.read U*h.read (Cphysical v)=f c*(h.read U*h.read (actualL d 4 U)) := by rw [E];ring
       _=f (enc ((AtlasSix.rOf N) • AtlasSix.one6)) := by rw [H,mul_comm,hbar]
#print axioms relativeNormTape_actual
#print axioms rootCphysical_product
end RR1296D4B2ActualRootCProduct

