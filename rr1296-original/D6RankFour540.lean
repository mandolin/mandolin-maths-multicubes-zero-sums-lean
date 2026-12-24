import D6RankFourCore
import D6Direct540SourceAll
import D6RankTwo537
namespace D6RankFour540
open D6RankTwoCore D6RankFourCore D6Direct540Source D6DirectWeightedBasisCore D6InjectiveRing D6DirectListSum RR1296D3DenseCancellation
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
variable {K:Type}[Lean.Grind.CommRing K]
def ev (e:Emb Int K)(u i:K)(x:Six Int):K:=eval6 u i (map6 e x)
def oldA (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (RR1296D3Pivot522IntegralData.A (perm r) c)
def oldC (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (RR1296D3Pivot522IntegralData.C r (perm c))
def newA (e:Emb Int K)(u i:K)(r c:Nat):K:=ev e u i (D6Direct540Data.rowAt r c)
def v (e:Emb Int K)(u i:K)(c:Nat):K:=newA e u i 13 c-oldA e u i 13 c
def w (e:Emb Int K)(u i:K)(c:Nat):K:=newA e u i 15 c-oldA e u i 15 c
def x (e:Emb Int K)(u i:K)(c:Nat):K:=newA e u i 14 c-oldA e u i 14 c
def y (e:Emb Int K)(u i:K)(c:Nat):K:=newA e u i 16 c-oldA e u i 16 c
theorem same_row (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<18)(h:r<13∨r=17):newA e u i r c=oldA e u i r c:=by
 have H:=old_rows_same r hr h
 unfold newA oldA
 rw [RR1296D3Pivot522IntegralData.A_eq _ _ (perm_lt r hr)]
 unfold D6Direct540Data.rowAt
 rw [H]
theorem actual_update (e:Emb Int K)(u i:K)(r c:Nat)(hr:r<18):
 newA e u i r c=updateFour (oldA e u i) 13 15 14 16 (v e u i) (w e u i) (x e u i) (y e u i) r c:=by
 unfold updateFour update δ v w x y
 by_cases h13:r=13
 · subst r;simp;grind
 · by_cases h14:r=14
   · subst r;simp;grind
   · by_cases h15:r=15
     · subst r;simp;grind
     · by_cases h16:r=16
       · subst r;simp;grind
       · have H:=same_row e u i r c hr (by omega)
         rw [H]
         simp [h13,h14,h15,h16];grind
theorem old_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 18)(hc:c∈List.range 18):
 dot (List.range 18) (oldA e u i r) (fun j=>oldC e u i j c)=e.f RR1296D3Pivot522IntegralData.D*δ r c:=by
 have H:=RR1296D3ActualPivotDense.dense522_right e u i hu hi (perm r) (perm c) (perm_lt r (List.mem_range.mp hr)) (perm_lt c (List.mem_range.mp hc))
 unfold dot oldA oldC ev δ
 simp only [RR1296D3Pivot522IntegralData.oneScale,e.one,Lean.Grind.Semiring.mul_one] at H
 rw [H]
 by_cases h:r=c
 · subst c;simp;grind
 · have Hn:perm r≠perm c:=by intro hh;exact h ((perm_eq r c).mp hh)
   simp [h,Hn];grind
theorem old_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r∈List.range 18)(hc:c∈List.range 18):
 dot (List.range 18) (oldC e u i r) (fun j=>oldA e u i j c)=e.f RR1296D3Pivot522IntegralData.D*δ r c:=by
 let f:=fun j=>ev e u i (RR1296D3Pivot522IntegralData.C r j)*ev e u i (RR1296D3Pivot522IntegralData.A j c)
 have E:dot (List.range 18) (oldC e u i r) (fun j=>oldA e u i j c)=sumR (((List.range 18).map perm).map f):=by
   unfold dot oldC oldA
   rw [List.map_map]
   rfl
 rw [E,D6RankTwo537.sum_perm perm_range f]
 have H:=RR1296D3ActualPivotDense.dense522_left e u i hu hi r c (List.mem_range.mp hr) (List.mem_range.mp hc)
 simp only [RR1296D3Pivot522IntegralData.oneScale,e.one,Lean.Grind.Semiring.mul_one] at H
 unfold f ev δ
 rw [H]
 by_cases h:r=c <;> simp [h] <;> grind
def d0 (e:Emb Int K):K:=e.f RR1296D3Pivot522IntegralData.D
def det1 (e:Emb Int K)(u i:K):K:=detUpd (List.range 18) (oldC e u i) 13 15 (v e u i) (w e u i) (d0 e)
def d1 (e:Emb Int K)(u i:K):K:=scaleUpd (List.range 18) (oldC e u i) 13 15 (v e u i) (w e u i) (d0 e)
def C1 (e:Emb Int K)(u i:K):Nat→Nat→K:=updateInverse (List.range 18) (oldC e u i) 13 15 (v e u i) (w e u i) (d0 e)
def detNext (e:Emb Int K)(u i:K):K:=detUpd (List.range 18) (C1 e u i) 14 16 (x e u i) (y e u i) (d1 e u i)
def updC (e:Emb Int K)(u i:K):Nat→Nat→K:=
 inverseFour (List.range 18) (oldC e u i) 13 15 14 16 (v e u i) (w e u i) (x e u i) (y e u i) (d0 e)
def scale (e:Emb Int K)(u i:K):K:=
 scaleFour (List.range 18) (oldC e u i) 13 15 14 16 (v e u i) (w e u i) (x e u i) (y e u i) (d0 e)
theorem scale_product (e:Emb Int K)(u i:K):scale e u i=(d0 e*det1 e u i)*detNext e u i:=by rfl
theorem actual_left (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<18)(hc:c<18):
 dot (List.range 18) (updC e u i r) (fun j=>newA e u i j c)=scale e u i*δ r c:=by
 have H:=inverseFour_left (List.range 18) List.nodup_range (oldA e u i) (oldC e u i) (d0 e) (fun a ha b hb=>old_left e u i hu hi a b ha hb) 13 15 14 16 (by decide) (by decide) (by decide) (by decide) (v e u i) (w e u i) (x e u i) (y e u i) r c (List.mem_range.mpr hr) (List.mem_range.mpr hc)
 unfold updC scale
 rw [←H]
 apply dot_congr _ _ _ _ _
 · intro j hj;rfl
 · intro j hj;exact actual_update e u i j c (List.mem_range.mp hj)
theorem actual_right (e:Emb Int K)(u i:K)(hu:u^3=2)(hi:i^2= -1)(r c:Nat)(hr:r<18)(hc:c<18):
 dot (List.range 18) (newA e u i r) (fun j=>updC e u i j c)=scale e u i*δ r c:=by
 have H:=inverseFour_right (List.range 18) (oldA e u i) (oldC e u i) (d0 e) (fun a ha b hb=>old_right e u i hu hi a b ha hb) 13 15 14 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (v e u i) (w e u i) (x e u i) (y e u i) r c (List.mem_range.mpr hr) (List.mem_range.mpr hc)
 unfold updC scale
 rw [←H]
 apply dot_congr _ _ _ _ _
 · intro j hj;exact actual_update e u i r j hr
 · intro j hj;rfl
#print axioms actual_update
#print axioms old_right
#print axioms old_left
#print axioms scale_product
#print axioms actual_left
#print axioms actual_right
end D6RankFour540
