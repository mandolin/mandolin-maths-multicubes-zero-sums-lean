import D6CleanPolyCof
namespace AtlasD6PolyEmbed364
open MvPolynomial AtlasRaw137 AtlasEmbed AtlasD6GenericStart AtlasD6PolyCof AtlasD6PolyQ AtlasIntegralBasis AtlasD6ActualLowerSession
noncomputable section
abbrev PP:=MvPolynomial (Fin 364) ℚ
def vr (i:Fin 137):PP:=X ⟨i.val,by omega⟩
def pEmbed (i:Fin 137):PP :=
 if h:i.val<6 then 6*AtlasDyadic.k2 (fun j=>vr (xIdx j)) ⟨i.val,h⟩
 else if h:i.val<12 then phiOld (fun j=>vr (phiIdx j)) ⟨i.val-6,by omega⟩
 else if h:i.val<40 then
  let j:Fin 4:=⟨(i.val-12)/7,by omega⟩
  let k:Fin 7:=⟨(i.val-12)%7,by omega⟩
  if k=0 then 2*vr (blockIdx j k)-1 else if k=1 then 4*vr (blockIdx j k) else vr (blockIdx j k)
 else if h:i.val<136 then
  let k:Fin 16:=⟨(i.val-40)/6,by omega⟩
  let l:Fin 6:=⟨(i.val-40)%6,by omega⟩
  ∑ j:Fin 16,if AtlasDyadic.subset k j then AtlasDyadic.k2 (fun i=>vr (aIdx j i)) l * (DA / 2^(AtlasDyadic.bitCount j+1):Nat) else 0
 else vr 136*(DL:Nat)
def ev (v:Fin 364→ℤ):PP→+*ℚ:=eval (fun i=>(v i:ℚ))
lemma ev_vr (v:Fin 364→ℤ)(i:Fin 137):ev v (vr i)=(v137 v i:ℚ):=by simp [ev,vr,v137]
lemma evalEmbed (v:Fin 364→ℤ)(i:Fin 137):ev v (pEmbed i)=(embed (v137 v) i:ℚ) := by
 have hk (f:Fin 6→Fin 137)(j:Fin 6):
   ev v (AtlasDyadic.k2 (fun k=>vr (f k)) j)=((AtlasDyadic.k2 (R:=ℤ) (fun k=>v137 v (f k)) j:ℤ):ℚ) := by
   fin_cases j <;> simp [AtlasDyadic.k2,ev_vr,map_ofNat]
 have hp (j:Fin 6): ev v (phiOld (fun j=>vr (phiIdx j)) j)=((phiOld (R:=ℤ) (newPhi (v137 v)) j:ℤ):ℚ) := by
   fin_cases j <;> simp [phiOld,ev_vr,newPhi,map_ofNat]
 unfold pEmbed embed
 split_ifs with h h' h'' h'''
 · rw [map_mul,map_ofNat,hk,Int.cast_mul];rfl
 · exact hp _
 · simp only [blockInt,Fin.ext_iff]
   split_ifs <;> simp [ev_vr,map_ofNat]
 · unfold AtlasDyadic.rawEmbeddedA
   rw [map_sum,Int.cast_sum]
   apply Finset.sum_congr rfl
   intro j _
   split_ifs with hsub
   · rw [map_mul,map_natCast,hk]
     simp [newA,Int.cast_mul,Int.cast_natCast,←Int.natCast_ediv]
     exact Or.inl rfl
   · simp
 · rw [map_mul,map_natCast,ev_vr,Int.cast_mul,Int.cast_natCast]
def liftP :P→+*PP:=eval₂Hom (C:ℚ→+*PP) pEmbed
theorem liftP_eval (v:Fin 364→ℤ)(a:P):ev v (liftP a)=readEval (embed (v137 v)) a := by
 have h:(ev v).comp liftP=readEval (embed (v137 v)) := by
   apply MvPolynomial.ringHom_ext
   · intro r;simp [liftP,ev,readEval]
   · intro i;simp [liftP,readEval,evalEmbed]
 exact DFunLike.congr_fun h a
#print axioms evalEmbed
#print axioms liftP_eval
end
end AtlasD6PolyEmbed364