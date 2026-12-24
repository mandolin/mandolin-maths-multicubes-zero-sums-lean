import D5RayFirstAllLocal
import D5ActualAdicPrecision
namespace D5RayBoxPrecision
open D5ActualAdicPrecision D5RayFirstAllLocal D5RayFirstGCDActual D5RayFirstGCDBox D5RayMove
variable {p:ℕ}[Fact p.Prime]
local notation "ZP" => ℤ_[p]
local notation "KP" => ℚ_[p]

/-- Stability under exact prescribed center precision after dividing
    by the SAME local nonzero scalar. -/
theorem normalize_perturb (s:KP)(hs:s≠0)(Y0 Y1 P0:ZP)
    (hY:(Y0:KP)=s*(P0:KP))(n:ℕ)(hn:(p:ℝ)^(-(n:ℤ))<‖s‖)
    (hres:PadicInt.toZModPow n Y1=PadicInt.toZModPow n Y0):
    ∃ P1:ZP,(Y1:KP)=s*(P1:KP) ∧ PadicInt.toZMod P1=PadicInt.toZMod P0:=by
  have hD:dist Y1 Y0≤(p:ℝ)^(-(n:ℤ)):=residue_dist_le n Y1 Y0 hres
  have H:‖(Y1:KP)-(Y0:KP)‖<‖s‖:=by
    change dist Y1 Y0<‖s‖
    exact hD.trans_lt hn
  have HT:‖((Y1:KP)-(Y0:KP))/s‖<1:=by
    rw [norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hs)).2 (by simpa using H)
  let T:ZP:=⟨((Y1:KP)-(Y0:KP))/s,HT.le⟩
  have hT:‖T‖<1:=HT
  obtain ⟨a,ha⟩:=(PadicInt.norm_lt_one_iff_dvd T).1 hT
  have hT0:PadicInt.toZMod T=0:=by
    rw [ha,map_mul,map_natCast,ZMod.natCast_self,zero_mul]
  refine ⟨P0+T,?_,by rw [map_add,hT0,add_zero]⟩
  change (Y1:KP)=s*((P0:KP)+((Y1:KP)-(Y0:KP))/s)
  field_simp
  linear_combination hY

/-- Exact all pair-coordinate congruences from actual polynomial
    integral first move (not an assumed continuity certificate). -/
theorem first_congr (x y w l z a b a' b':ZP)(n:ℕ)
    (ha:PadicInt.toZModPow n a'=PadicInt.toZModPow n a)
    (hb:PadicInt.toZModPow n b'=PadicInt.toZModPow n b):
    ∀ i,PadicInt.toZModPow n (Yscaled (x+y) (w+l) x y w l z a' b' i)=
      PadicInt.toZModPow n (Yscaled (x+y) (w+l) x y w l z a b i):=by
  intro i
  have H1:=congrFun (map_scaled (PadicInt.toZModPow n) (x+y) (w+l) x y w l z a' b') i
  have H2:=congrFun (map_scaled (PadicInt.toZModPow n) (x+y) (w+l) x y w l z a b) i
  rw [H1,H2,ha,hb]

theorem field_first_scaled (x y w l z a b:ZP)(i:Fin 5):
    ((Yscaled (x+y) (w+l) x y w l z a b i:ZP):KP)=firstQ (x:KP) (y:KP) (w:KP) (l:KP) (z:KP) (a:KP) (b:KP) i:=by
  have H:=congrFun (map_scaled (PadicInt.Coe.ringHom (p:=p)) (x+y) (w+l) x y w l z a b) i
  simp only [map_add] at H
  exact H

/-- From one actual first S-box center, produce a whole prescribed
    prime-power congruence box of true centers preserving normalized
    coordinate residues and the original Good property. -/
theorem first_prepared_open (x y w l z:ZP)(h:FirstPrepared x y w l z):
    ∃ a b:ZP,∃ n:ℕ,∀ a' b':ZP,
      PadicInt.toZModPow n a'=PadicInt.toZModPow n a→
      PadicInt.toZModPow n b'=PadicInt.toZModPow n b→
      ∃ s:KP,s≠0 ∧ ∃ P:Fin 5→ZP,
        D5RayFirstAxisRoute.Good (fun i=>PadicInt.toZMod (P i)) ∧
        ∀ i,firstQ (x:KP) (y:KP) (w:KP) (l:KP) (z:KP) (a':KP) (b':KP) i=s*(P i:KP):=by
  classical
  obtain ⟨a,b,s,hs,P,hGood,hP⟩:=h
  obtain ⟨n,hn⟩:=PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr hs)
  refine ⟨a,b,n,?_⟩
  intro a' b' ha hb
  let Y:=Yscaled (x+y) (w+l) x y w l z a b
  let Y':=Yscaled (x+y) (w+l) x y w l z a' b'
  have H (i:Fin 5):(Y i:KP)=s*(P i:KP):=(field_first_scaled x y w l z a b i).trans (hP i)
  choose P' hP' hres using fun i=>normalize_perturb s hs (Y i) (Y' i) (P i) (H i) n hn (first_congr x y w l z a b a' b' n ha hb i)
  refine ⟨s,hs,P',?_,?_⟩
  · have E:(fun i=>PadicInt.toZMod (P' i))=(fun i=>PadicInt.toZMod (P i)):=funext hres
    rw [E];exact hGood
  · intro i
    exact (field_first_scaled x y w l z a' b' i).symm.trans (hP' i)
#print axioms normalize_perturb
#print axioms first_congr
#print axioms field_first_scaled
#print axioms first_prepared_open
end D5RayBoxPrecision
