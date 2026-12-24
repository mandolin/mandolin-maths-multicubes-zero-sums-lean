import RR1296D4B2OldQuarticSourcePolys
namespace RR1296D4B2OldQuarticRowsExact
open Polynomial AdjoinRoot GammaIntegralJetRows GammaActualAllFixedNat GammaActualQuarticChartFixed GammaActualG7G8 GammaActualQuarticDMonic RR1296D4B2OldQuarticSourcePolys Multicubes
variable {K ι:Type*}[Field K][CharZero K]
set_option maxHeartbeats 1200000
lemma masterQuarticValue_poly (u:K)(r:Bool)(ab:ι→Nat×Nat)(k:Fin (oldD (masterQuarticD u r)).natDegree)(j:ι):
 masterQuarticValues u r ab k j=
 ((X^(ab j).1*(cZ u r)^(ab j).2)%ₘ (cD u r)).coeff k.val:=by
 unfold masterQuarticValues trueMasterValue oldValue
 rw [←AdjoinRoot.mk_X,←map_pow,←map_pow,←map_mul,AdjoinRoot.modByMonicHom_mk]
 congr 1
 rw [oldD_source,oldZ_source]
lemma masterQuarticTangent_poly (u:K)(r:Bool)(ab:ι→Nat×Nat)(k:Fin (oldD (masterQuarticD u r)).natDegree)(j:ι):
 masterQuarticTangents u r ab k j=
 (2*(ab j).1:K)*((X^((ab j).1-1)*(cZ u r)^((ab j).2+2))%ₘ (cD u r)).coeff k.val+
 ((ab j).2:K)*((X^((ab j).1+5)*(cZ u r)^((ab j).2-1))%ₘ (cD u r)).coeff k.val:=by
 let D0:=masterQuarticD u r
 let Z0:=masterQuarticZ u r
 let P:=oldD D0
 let Z:=oldZ Z0
 let hm:=masterQuarticMonic u r
 let A:=X^((ab j).1-1)*Z^((ab j).2+2)
 let B:=X^((ab j).1+5)*Z^((ab j).2-1)
 have HH:oldTang (AdjoinRoot.root P) (AdjoinRoot.mk P Z) (ab j).1 (ab j).2=
   (2*(ab j).1:K) • AdjoinRoot.mk P A+((ab j).2:K) • AdjoinRoot.mk P B:=by
  unfold oldTang A B
  rw [←AdjoinRoot.mk_X,←map_pow,←map_pow,←map_pow,←map_pow]
  simp [Algebra.smul_def,map_mul,map_natCast,mul_assoc,map_ofNat]
 change (AdjoinRoot.modByMonicHom hm (oldTang (AdjoinRoot.root P) (AdjoinRoot.mk P Z) (ab j).1 (ab j).2)).coeff k.val=_
 rw [HH,map_add,map_smul,map_smul,AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,coeff_add,coeff_smul,coeff_smul,smul_eq_mul,smul_eq_mul]
 simp only [P,D0,Z,Z0,A,B,oldD_source,oldZ_source]
lemma quartic_C_entry (u i:K)(x:Tag)(r:Bool)(ab:ι→Nat×Nat)(j:ι)(k:Fin (oldD (masterQuarticD u r)).natDegree):
 masterQuarticValues u r ab k j=
 rrChartFixedEntry u i x.n (if r then 7 else 6) k.val (ab j).1 (ab j).2 ∧
 masterQuarticTangents u r ab k j=
 rrChartFixedEntry u i x.n (if r then 7 else 6) (4+k.val) (ab j).1 (ab j).2:=by
 have hk:k.val<4:=by
  have H: (oldD (masterQuarticD u r)).natDegree=4:=(actual_old_quartics_monic u r).2
  simpa only [H] using k.isLt
 rw [masterQuarticValue_poly,masterQuarticTangent_poly]
 cases r <;> constructor <;> simp [rrChartFixedEntry,rrFixedJet,rrQuarticJet,cD,cZ,hk]
#print axioms masterQuarticValue_poly
#print axioms masterQuarticTangent_poly
#print axioms quartic_C_entry
end RR1296D4B2OldQuarticRowsExact




