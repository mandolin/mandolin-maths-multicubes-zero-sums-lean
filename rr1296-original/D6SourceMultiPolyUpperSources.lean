import D6SourceMultiPolyLowerSources
import D6SourceMultiDirectRawUpper
import D6SourceMultiAllGuardGrid
set_option linter.all false
namespace AtlasD6SourceMultiCRT
open AtlasD6PortMap AtlasD6SourceLabel AtlasD6SourceCell AtlasD6ActualLowerSession AtlasD6ActualNeutral
open D6FormalActualPorts D6PhysicalActualELiteral GammaActualAllFixedNat
noncomputable section
variable {m:Nat} {A:Type*}
def rawUpperP (k:Fin (57+44*m)):MultiPP m:=MvPolynomial.X (Sum.inr k)
def rawUpperQ (v:MultiRaw m→ℤ)(k:Fin (57+44*m)):ℚ:=(v (Sum.inr k):ℚ)
lemma rawUpper_eval (v:MultiRaw m→ℤ)(k:Fin (57+44*m)):
 multiEv v (rawUpperP k)=rawUpperQ v k:=by simp [rawUpperP,rawUpperQ,multiEv]
def pG0 (r:Fin (57+44*m)→A)(k:Fin 11):A:=r ⟨k.val,by omega⟩
def pEta (r:Fin (57+44*m)→A)(i:Fin m):A:=r ⟨11+2*i.val,by have h:=i.isLt;omega⟩
def pXi (r:Fin (57+44*m)→A)(i:Fin m):A:=r ⟨12+2*i.val,by have h:=i.isLt;omega⟩
def pGtail (r:Fin (57+44*m)→A)(k:Fin 9):A:=r ⟨11+2*m+k.val,by have h:=k.isLt;omega⟩
def pAlpha0 (r:Fin (57+44*m)→A)(i:Fin m)(k:Fin 33):A:=r ⟨20+2*m+42*i.val+k.val,by have h:=k.isLt;have hi:=i.isLt;omega⟩
def pAlphaTail (r:Fin (57+44*m)→A)(i:Fin m)(k:Fin 9):A:=r ⟨53+2*m+42*i.val+k.val,by have h:=k.isLt;have hi:=i.isLt;omega⟩
def pPhi (r:Fin (57+44*m)→A)(k:Fin 33):A:=r ⟨20+44*m+k.val,by have h:=k.isLt;omega⟩
def pNorm (r:Fin (57+44*m)→A)(k:Fin 4):A:=r ⟨53+44*m+k.val,by have h:=k.isLt;omega⟩
def pShared [CommRing A](q:Fin m→A)(r:Fin (57+44*m)→A)(i:Fin m):A:=
 pEta r i*qOut q i+pXi r i*q i
def pSharedBankP (i:Fin m):MultiPP m:=pShared multiLocalQP (rawUpperP (m:=m)) i
lemma pSharedBank_eval (v:MultiRaw m→ℤ)(i:Fin m):
 multiEv v (pSharedBankP i)=pShared (fun j=>q (localRawRead v j)) (rawUpperQ v) i:=by
 unfold pSharedBankP pShared
 have hq:multiEv v∘multiLocalQP=(fun j=>q (localRawRead v j)):=funext (multiLocalQP_eval v)
 simp [map_add,map_mul,pEta,pXi,rawUpper_eval,qOut_map,hq,multiLocalQP_eval,Function.comp_apply]
def multiNeutral (j:MultiRaw m):ℤ:=
 Sum.elim (fun x=>neutral x.2) (fun k=>if ∃i:Fin m,k.val=11+2*i.val then 1 else 0) j
theorem multiNeutral_local (i:Fin m):localRawRead (multiNeutral (m:=m)) i=neutral:=rfl
lemma multiNeutral_eta (i:Fin m):pEta (rawUpperQ (multiNeutral (m:=m))) i=1:=by
 simp [pEta,rawUpperQ,multiNeutral,show ∃j:Fin m,11+2*i.val=11+2*j.val from ⟨i,rfl⟩]
lemma multiNeutral_xi (i:Fin m):pXi (rawUpperQ (multiNeutral (m:=m))) i=0:=by
 have h:¬∃j:Fin m,12+2*i.val=11+2*j.val:=by rintro ⟨j,h⟩;omega
 simp [pXi,rawUpperQ,multiNeutral,h]
theorem multiNeutral_shared (i:Fin m):multiEv (multiNeutral (m:=m)) (pSharedBankP i)=1:=by
 rw [pSharedBank_eval]
 simp [pShared,multiNeutral_eta,multiNeutral_xi,multiNeutral_local,q_neutral,qOut]
#print axioms pSharedBank_eval
#print axioms multiNeutral_shared
end
end AtlasD6SourceMultiCRT
