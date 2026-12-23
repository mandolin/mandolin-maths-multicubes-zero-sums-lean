import D6FFixedMerged
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import D6ActualUpper
set_option linter.all false
namespace D6PhysicalChartScale
open Polynomial AdjoinRoot GammaActualQuarticChartFixed GammaIntegralJetRows
variable {K : Type*} [Field K] [CharZero K]
theorem actual_chart_scale_rem (D F : K[X]) (hD : D.Monic) (hd : D.natDegree=4)
    (hm : (oldD D).Monic) (ho : (oldD D).natDegree=4) :
    (F.comp (C 2*X))%ₘ(oldD D)= (F%ₘD).comp (C 2*X) := by
  let s : K[X] := C 2*X
  have hs : s.natDegree=1 := by simp [s,natDegree_C_mul]
  have hb := natDegree_modByMonic_lt F hD (by intro h; simp [h] at hd)
  have hp : ((F%ₘD).comp s).natDegree<4 := by
    rw [natDegree_comp,hs,mul_one,←hd]; exact hb
  have he : (F%ₘD).comp s + oldD D*(C 16*(F/ₘD).comp s)=F.comp s := by
    have H := congrArg (fun p : K[X]=>p.comp s) (modByMonic_add_div F D)
    change (F%ₘD+D*(F/ₘD)).comp s = F.comp s at H
    rw [add_comp,mul_comp] at H
    have he : oldD D*C 16=D.comp s := by
      unfold oldD
      rw [mul_comm,←mul_assoc,←map_mul,show (16:K)*16⁻¹=1 by norm_num,map_one,one_mul]
    rw [←mul_assoc,he]
    exact H
  exact (div_modByMonic_unique (C 16*(F/ₘD).comp s) ((F%ₘD).comp s) hm
    ⟨he,by rw [degree_eq_natDegree hm.ne_zero,ho]; exact degree_le_natDegree.trans_lt (mod_cast hp)⟩).2

theorem weighted_old_value (D Z : K[X]) (hD : D.Monic) (hd : D.natDegree=4)
    (hm : (oldD D).Monic) (ho : (oldD D).natDegree=4)
    {ι : Type*} (ab : ι→ℕ×ℕ) (r : Fin (oldD D).natDegree) (j : ι) :
    ((2:K)^(ab j).1*32^(ab j).2)*trueMasterValue D Z hm ab r j =
       (2:K)^r.val * ((X^(ab j).1 * Z^(ab j).2)%ₘ D).coeff r.val := by
  let s : K[X] := C 2*X
  have hP : (X^(ab j).1*Z^(ab j).2).comp s =
      C ((2:K)^(ab j).1*32^(ab j).2)*(X^(ab j).1*(oldZ Z)^(ab j).2) := by
    have hz : Z.comp s=C 32*(oldZ Z) := by
      unfold oldZ
      rw [←mul_assoc,←map_mul,show (32:K)*32⁻¹=1 by norm_num,map_one,one_mul]
    rw [mul_comp,pow_comp,X_comp,pow_comp,hz]
    simp only [s,mul_pow,map_pow,map_mul]
    ring
  unfold trueMasterValue oldValue
  rw [←AdjoinRoot.mk_X,←map_pow,←map_pow,←map_mul,AdjoinRoot.modByMonicHom_mk]
  rw [←coeff_C_mul,←GammaActualUpperRemainders.rem_C_mul _ hm,←hP,
      actual_chart_scale_rem D _ hD hd hm ho,comp_C_mul_X_coeff,mul_comm]
#print axioms weighted_old_value

end D6PhysicalChartScale
namespace D6Tag1G8
open Polynomial AdjoinRoot GammaActualG7G8 GammaActualFixedBasis
set_option maxRecDepth 8000
set_option maxHeartbeats 0
abbrev Cub := Fin 3→ℤ
abbrev Four := Fin 4→Cub
def mk3 {A : Type*} (a b c : A) : Fin 3→A := fun i=>if i.val=0 then a else if i.val=1 then b else c
def mk4 {A : Type*} (a b c d : A) : Fin 4→A := fun i=>if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d
def d4 : Four := mk4 (mk3 (0) (0) (8)) (mk3 (-8) (-8) (-4)) (mk3 (8) (4) (2)) (mk3 (0) (-2) (-2))
def z4 : Four := mk4 (mk3 (-32) (-16) (-16)) (mk3 (32) (24) (16)) (mk3 (-8) (-12) (-8)) (mk3 (4) (0) (2))
def zz4 : Four := mk4 (mk3 (0) (256) (0)) (mk3 (0) (128) (0)) (mk3 (0) (-64) (0)) (mk3 (0) (0) (0))
def quo3 : Fin 3→Cub := mk3 (mk3 (160) (128) (80)) (mk3 (-64) (-64) (-48)) (mk3 (16) (8) (16))
def rawR : Fin 30→Four := ![![![1,0,0],![0,0,0],![0,0,0],![0,0,0]],
![![0,0,0],![1,0,0],![0,0,0],![0,0,0]],
![![0,0,0],![0,0,0],![1,0,0],![0,0,0]],
![![0,0,0],![0,0,0],![0,0,0],![1,0,0]],
![![0,0,-8],![8,8,4],![-8,-4,-2],![0,2,2]],
![![-32,-32,0],![48,32,24],![-16,-16,-20],![8,4,2]],
![![-64,-32,-64],![96,80,80],![-48,-40,-24],![8,8,4]],
![![-128,-64,-64],![128,128,64],![-32,-32,0],![0,-8,8]],
![![128,-128,0],![-64,-64,-64],![96,160,32],![-32,0,-16]],
![![0,256,256],![-384,-512,-256],![320,128,128],![32,32,-32]],
![![-512,512,-256],![0,512,384],![-512,-768,-192],![320,64,256]],
![![-1024,-4096,-2560],![6656,5632,3584],![-4864,-2304,-2560],![768,896,576]],
![![-32,-16,-16],![32,24,16],![-8,-12,-8],![4,0,2]],
![![0,-32,-32],![32,32,16],![-16,0,-8],![0,4,0]],
![![-64,0,0],![32,0,0],![16,0,0],![0,0,0]],
![![0,0,0],![-64,0,0],![32,0,0],![16,0,0]],
![![0,0,-128],![128,128,64],![-192,-64,-32],![32,32,32]],
![![-512,-512,-256],![1024,768,512],![-512,-384,-384],![64,128,96]],
![![-2048,-1536,-512],![2560,1792,1792],![-768,-896,-896],![384,128,0]],
![![-2048,0,-3072],![2048,2560,2048],![-1024,-768,512],![-256,-128,128]],
![![2048,-2048,2048],![-3072,-2048,-4096],![3584,4096,2048],![-1024,-768,-256]],
![![12288,4096,8192],![-16384,-18432,-10240],![10240,9216,3072],![-512,1024,-1536]],
![![0,256,0],![0,128,0],![0,-64,0],![0,0,0]],
![![0,0,0],![0,256,0],![0,128,0],![0,-64,0]],
![![1024,0,0],![-512,-512,-512],![256,768,256],![-256,128,-128]],
![![-2048,2048,2048],![-2048,-2048,-1024],![2048,0,512],![256,-256,0]],
![![4096,0,-2048],![-2048,2048,1024],![-3072,-1024,-512],![1024,512,512]],
![![-8192,-8192,-8192],![24576,16384,10240],![-16384,-8192,-7168],![1024,3072,2560]],
![![-49152,-40960,-8192],![65536,45056,40960],![-16384,-22528,-24576],![6144,4096,1024]],
![![-65536,-16384,-49152],![49152,49152,57344],![-8192,-16384,4096],![4096,-6144,-4096]]]
def ab (i : Fin 30) : ℕ×ℕ :=
  if i.val<12 then (i.val,0) else if i.val<22 then (i.val-12,1) else (i.val-22,2)

def cmul (x y : Cub) : Cub := mk3 (x 0*y 0+2*(x 1*y 2+x 2*y 1)) (x 0*y 1+x 1*y 0+2*x 2*y 2) (x 0*y 2+x 1*y 1+x 2*y 0)
def shift4 (r : Four) : Four :=
  mk4 (fun i=> -cmul (r 3) (d4 0) i) (fun i=>r 0 i-cmul (r 3) (d4 1) i)
    (fun i=>r 1 i-cmul (r 3) (d4 2) i) (fun i=>r 2 i-cmul (r 3) (d4 3) i)
theorem actual_z_seed : rawR 12=z4 := by funext k l; fin_cases k <;> fin_cases l <;> rfl
theorem actual_zz_seed : rawR 22=zz4 := by funext k l; fin_cases k <;> fin_cases l <;> rfl
theorem actual_shift_table (i : Fin 29) (h1 : i.val+1≠12) (h2 : i.val+1≠22) (k : Fin 4) (l : Fin 3) :
    rawR i.succ k l=shift4 (rawR i.castSucc) k l := by
  revert i k l
  decide
variable {K : Type*} [Field K] [CharZero K]
noncomputable def ev (u : K) (r : Cub) : K := (r 0:K)+(r 1:K)*u+(r 2:K)*u^2
noncomputable def poly4 (u : K) (r : Four) : K[X] :=
  C (ev u (r 0))+C (ev u (r 1))*X+C (ev u (r 2))*X^2+C (ev u (r 3))*X^3
theorem ev_cmul (u : K) (h : u^3=2) (x y : Cub) :
    ev u (cmul x y)=ev u x*ev u y := by
  unfold ev cmul
  simp [mk3,Int.cast_add,Int.cast_mul]
  linear_combination -( (x 1:K)*(y 2:K)+(x 2:K)*(y 1:K)+(x 2:K)*(y 2:K)*u)*h
theorem poly4_d (u : K) : X^4+poly4 u d4=reflectX (D (C u)) := by
  unfold poly4 d4 reflectX D ev
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Int.cast_ofNat,Int.cast_zero,Int.cast_neg,
      map_add,map_mul,map_neg,map_pow,map_ofNat,map_zero,X_comp,C_comp,C_pow]
  norm_num [mk3,mk4,map_add,map_mul,map_pow,map_neg,map_ofNat]
  ring
theorem poly4_z (u : K) : poly4 u z4=reflectX (Z (C u)) := by
  unfold poly4 z4 reflectX Z ev
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,Int.cast_ofNat,Int.cast_zero,Int.cast_neg,
      map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,map_zero,X_comp,C_comp,C_pow]
  norm_num [mk3,mk4,map_add,map_mul,map_pow,map_neg,map_ofNat]
  ring
theorem shift_symb (u : K) (hu : u^3=2) (r : Four) :
    poly4 u (shift4 r)=X*poly4 u r-C (ev u (r 3))*reflectX (D (C u)) := by
  rw [←poly4_d]
  unfold poly4
  have hs : (∀x y : Cub,ev u (fun k=>x k-y k)=ev u x-ev u y) := by
    intro x y; unfold ev; push_cast; ring
  have hn : (∀x : Cub,ev u (fun k=>-x k) = -ev u x) := by
    intro x; unfold ev; push_cast; ring
  simp [shift4,mk4,hs,hn,ev_cmul u hu]
  ring
#print axioms actual_shift_table
#print axioms shift_symb

noncomputable def poly3 (u : K) (r : Fin 3→Cub) : K[X] :=
  C (ev u (r 0))+C (ev u (r 1))*X+C (ev u (r 2))*X^2
theorem zz_symb (u : K) (hu : u^3=2) :
    (reflectX (Z (C u)))^2=poly4 u zz4+reflectX (D (C u))*poly3 u quo3 := by
  rw [←poly4_z,←poly4_d]
  have hh : (C u:K[X])^3=2 := by rw [←map_pow,hu,map_ofNat]
  unfold poly4 poly3 zz4 z4 d4 quo3 ev
  norm_num [mk3,mk4,map_add,map_mul,map_pow,map_neg,map_ofNat]
  linear_combination (((-384:K[X])*(C u)^1*X^0)+((192:K[X])*(C u)^1*X^1)+((32:K[X])*(C u)^1*X^2)+((4:K[X])*(C u)^1*X^6)+((-512:K[X])*(C u)^0*X^0)+((384:K[X])*(C u)^0*X^1)+((128:K[X])*(C u)^0*X^2)+((64:K[X])*(C u)^0*X^3)+((-16:K[X])*(C u)^0*X^4))*hh
#print axioms zz_symb


theorem chain_ab (i : Fin 29) (h1 : i.val+1≠12) (h2 : i.val+1≠22) :
    (ab i.succ).1=(ab i.castSucc).1+1 ∧ (ab i.succ).2=(ab i.castSucc).2 := by
  revert i
  decide

theorem chain_mk (u : K) (hu : u^3=2) (i : Fin 30) :
    mk (reflectX (D (C u))) (poly4 u (rawR i)) =
      mk (reflectX (D (C u))) (X^(ab i).1*(reflectX (Z (C u)))^(ab i).2) := by
  let F := reflectX (D (C u))
  let Y := reflectX (Z (C u))
  let pred := fun n (hn : n<30) =>
    mk F (poly4 u (rawR ⟨n,hn⟩))=mk F (X^(ab ⟨n,hn⟩).1*Y^(ab ⟨n,hn⟩).2)
  have h : ∀n (hn : n<30),pred n hn := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hz : n=0
      · subst n
        dsimp [pred,ab]
        have H : poly4 u (rawR 0)=1 := by simp [poly4,ev,rawR,Matrix.cons_val_succ]
        simpa [H]
      by_cases h12 : n=12
      · subst n
        dsimp [pred,ab]
        rw [actual_z_seed,poly4_z]
        simp [Y]
      by_cases h22 : n=22
      · subst n
        dsimp [pred,ab]
        rw [actual_zz_seed]
        have H := congrArg (mk F) (zz_symb u hu)
        change mk F (Y^2)=mk F (poly4 u zz4+F*poly3 u quo3) at H
        simpa [AdjoinRoot.mk_self] using H.symm
      let p : Fin 29 := ⟨n-1,by omega⟩
      have step : p.succ=(⟨n,hn⟩ : Fin 30) := Fin.ext (by dsimp [p];omega)
      have hp1 : p.val+1≠12 := by dsimp [p];omega
      have hp2 : p.val+1≠22 := by dsimp [p];omega
      have hw : rawR p.succ=shift4 (rawR p.castSucc) :=
        funext fun k=>funext fun l=>actual_shift_table p hp1 hp2 k l
      have hp := ih (n-1) (by omega) (by omega)
      change mk F (poly4 u (rawR p.castSucc))=mk F (X^(ab p.castSucc).1*Y^(ab p.castSucc).2) at hp
      unfold pred
      rw [←step,hw,shift_symb u hu,map_sub,map_mul,map_mul]
      change mk F X*mk F (poly4 u (rawR p.castSucc))-mk F (C (ev u (rawR p.castSucc 3)))*mk F F=_
      rw [hp,AdjoinRoot.mk_self,mul_zero,sub_zero,←map_mul]
      rw [(chain_ab p hp1 hp2).1,(chain_ab p hp1 hp2).2,pow_succ']
      simp only [mul_assoc]
  exact h i.val i.isLt
#print axioms chain_mk


theorem poly4_lt (u : K) (r : Four) : (poly4 u r).degree<4 := by
  have H : (poly4 u r).natDegree≤3 := by
    unfold poly4
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  exact degree_le_natDegree.trans_lt (by exact_mod_cast (show _<4 by omega))
theorem actual_G8_remainder (u : K) (hu : u^3=2) (i : Fin 30) :
    (X^(ab i).1*(reflectX (Z (C u)))^(ab i).2)%ₘ (reflectX (D (C u)))=poly4 u (rawR i) := by
  have hm := (GammaActualQuarticDMonic.D_reflected_monic_degree u).1
  have hn := (GammaActualQuarticDMonic.D_reflected_monic_degree u).2
  have H := congrArg (AdjoinRoot.modByMonicHom hm) (chain_mk u hu i)
  simp only [AdjoinRoot.modByMonicHom_mk] at H
  rw [(modByMonic_eq_self_iff hm).2 (by rw [degree_eq_natDegree hm.ne_zero,hn]; exact poly4_lt u _)] at H
  exact H.symm
#print axioms actual_G8_remainder

def tabA : Array (Array (Six ℤ)) := #[#[![8,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,-64,0,0,0],![-256,-256,0,0,0,0],![-512,-256,-512,0,0,0],![-1024,-512,-512,0,0,0],![1024,-1024,0,0,0,0],![0,2048,2048,0,0,0],![-4096,4096,-2048,0,0,0],![-8192,-32768,-20480,0,0,0],![-256,-128,-128,0,0,0],![0,-256,-256,0,0,0],![-512,0,0,0,0,0],![0,0,0,0,0,0],![0,0,-1024,0,0,0],![-4096,-4096,-2048,0,0,0],![-16384,-12288,-4096,0,0,0],![-16384,0,-24576,0,0,0],![16384,-16384,16384,0,0,0],![98304,32768,65536,0,0,0],![0,2048,0,0,0,0],![0,0,0,0,0,0],![8192,0,0,0,0,0],![-16384,16384,16384,0,0,0],![32768,0,-16384,0,0,0],![-65536,-65536,-65536,0,0,0],![-393216,-327680,-65536,0,0,0],![-524288,-131072,-393216,0,0,0] ],
#[![0,0,0,0,0,0],![16,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![128,128,64,0,0,0],![768,512,384,0,0,0],![1536,1280,1280,0,0,0],![2048,2048,1024,0,0,0],![-1024,-1024,-1024,0,0,0],![-6144,-8192,-4096,0,0,0],![0,8192,6144,0,0,0],![106496,90112,57344,0,0,0],![512,384,256,0,0,0],![512,512,256,0,0,0],![512,0,0,0,0,0],![-1024,0,0,0,0,0],![2048,2048,1024,0,0,0],![16384,12288,8192,0,0,0],![40960,28672,28672,0,0,0],![32768,40960,32768,0,0,0],![-49152,-32768,-65536,0,0,0],![-262144,-294912,-163840,0,0,0],![0,2048,0,0,0,0],![0,4096,0,0,0,0],![-8192,-8192,-8192,0,0,0],![-32768,-32768,-16384,0,0,0],![-32768,32768,16384,0,0,0],![393216,262144,163840,0,0,0],![1048576,720896,655360,0,0,0],![786432,786432,917504,0,0,0] ],
#[![0,0,0,0,0,0],![0,0,0,0,0,0],![32,0,0,0,0,0],![0,0,0,0,0,0],![-256,-128,-64,0,0,0],![-512,-512,-640,0,0,0],![-1536,-1280,-768,0,0,0],![-1024,-1024,0,0,0,0],![3072,5120,1024,0,0,0],![10240,4096,4096,0,0,0],![-16384,-24576,-6144,0,0,0],![-155648,-73728,-81920,0,0,0],![-256,-384,-256,0,0,0],![-512,0,-256,0,0,0],![512,0,0,0,0,0],![1024,0,0,0,0,0],![-6144,-2048,-1024,0,0,0],![-16384,-12288,-12288,0,0,0],![-24576,-28672,-28672,0,0,0],![-32768,-24576,16384,0,0,0],![114688,131072,65536,0,0,0],![327680,294912,98304,0,0,0],![0,-2048,0,0,0,0],![0,4096,0,0,0,0],![8192,24576,8192,0,0,0],![65536,0,16384,0,0,0],![-98304,-32768,-16384,0,0,0],![-524288,-262144,-229376,0,0,0],![-524288,-720896,-786432,0,0,0],![-262144,-524288,131072,0,0,0] ],
#[![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![64,0,0,0,0,0],![0,128,128,0,0,0],![512,256,128,0,0,0],![512,512,256,0,0,0],![0,-512,512,0,0,0],![-2048,0,-1024,0,0,0],![2048,2048,-2048,0,0,0],![20480,4096,16384,0,0,0],![49152,57344,36864,0,0,0],![256,0,128,0,0,0],![0,256,0,0,0,0],![0,0,0,0,0,0],![1024,0,0,0,0,0],![2048,2048,2048,0,0,0],![4096,8192,6144,0,0,0],![24576,8192,0,0,0,0],![-16384,-8192,8192,0,0,0],![-65536,-49152,-16384,0,0,0],![-32768,65536,-98304,0,0,0],![0,0,0,0,0,0],![0,-4096,0,0,0,0],![-16384,8192,-8192,0,0,0],![16384,-16384,0,0,0,0],![65536,32768,32768,0,0,0],![65536,196608,163840,0,0,0],![393216,262144,65536,0,0,0],![262144,-393216,-262144,0,0,0] ],
#[![1,0,0,0,0,0],![2,0,0,0,0,0],![4,0,0,0,0,0],![8,0,0,0,0,0],![16,0,0,0,0,0],![32,0,0,0,0,0],![64,0,0,0,0,0],![128,0,0,0,0,0],![256,0,0,0,0,0],![512,0,0,0,0,0],![1024,0,0,0,0,0],![2048,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0] ],
#[![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![32,0,0,0,0,0],![64,0,0,0,0,0],![128,0,0,0,0,0],![256,0,0,0,0,0],![512,0,0,0,0,0],![1024,0,0,0,0,0],![2048,0,0,0,0,0],![4096,0,0,0,0,0],![8192,0,0,0,0,0],![16384,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0] ]]

def aOld (r : Fin 6) (i : Fin 30) (k : Fin 6) := ((tabA[r.val]!)[i.val]!) k
def colWeight (i : Fin 30) : ℤ := 2^(ab i).1*32^(ab i).2
theorem frozen_first_four (r : Fin 4) (i : Fin 30) (k : Fin 6) :
    aOld ⟨r.val,by omega⟩ i k = if h : k.val < 3 then 8*2^r.val*rawR i r ⟨k.val,h⟩ else 0 := by
  revert r i k
  decide
theorem frozen_last_two (r : Fin 2) (i : Fin 30) (k : Fin 6) :
    aOld ⟨r.val+4,by omega⟩ i k = if k.val=0 ∧ (ab i).2=r.val then colWeight i else 0 := by
  revert r i k
  decide
#print axioms frozen_first_four
#print axioms frozen_last_two

open GammaActualKxLane GammaActualQuarticChartFixed GammaActualAllFixedNat
def chartRowValue (u v : K) (r : Fin 6) (i : Fin 30) : K :=
    value u v (fun k=>(aOld r i k:K))

theorem poly4_coeff (u : K) (x : Four) (i : Fin 4) :
    (poly4 u x).coeff i.val=ev u (x i) := by
  fin_cases i <;> simp [poly4,coeff_add,coeff_X_pow,coeff_X,coeff_C_mul]

theorem actualTag1OldDeg (u : K) : (oldD (masterQuarticD u true)).natDegree=4 :=
  (GammaActualQuarticDMonic.actual_old_quartics_monic u true).2
theorem frozen_G8_actual_row (u v : K) (hu : u^3=2)
    (i : Fin 30) (r : Fin (oldD (masterQuarticD u true)).natDegree) :
    let r4 : Fin 4 := ⟨r.val,by simpa only [actualTag1OldDeg u] using r.isLt⟩
    chartRowValue u v ⟨r4.val,by omega⟩ i =
      8*(((2:K)^(ab i).1*32^(ab i).2)*masterQuarticValues u true ab r i) := by
  let r4 : Fin 4 := ⟨r.val,by simpa only [actualTag1OldDeg u] using r.isLt⟩
  have D0 := GammaActualQuarticDMonic.D_reflected_monic_degree u
  have oD := GammaActualQuarticDMonic.actual_old_quartics_monic u true
  have H := D6PhysicalChartScale.weighted_old_value (masterQuarticD u true) (masterQuarticZ u true)
      D0.1 D0.2 oD.1 oD.2 ab r i
  have HH : (2:K)^(ab i).1*32^(ab i).2*masterQuarticValues u true ab r i =
      (2:K)^r4.val*((X^(ab i).1*(reflectX (Z (C u)))^(ab i).2)%ₘ reflectX (D (C u))).coeff r4.val := H
  rw [actual_G8_remainder u hu i,poly4_coeff] at HH
  change chartRowValue u v ⟨r4.val,by omega⟩ i =
      8*((2:K)^(ab i).1*32^(ab i).2*masterQuarticValues u true ab r i)
  rw [HH]
  simp only [chartRowValue,value,frozen_first_four,Fin.sum_univ_succ]
  simp [ev,mon]
  ring

theorem frozen_G9_actual_row (u v : K) (i : Fin 30) (r : Fin 2) :
    chartRowValue u v ⟨r.val+4,by omega⟩ i =
      if (ab i).2=r.val then (2:K)^(ab i).1*32^(ab i).2 else 0 := by
  by_cases h : (ab i).2=r.val <;>
    simp [chartRowValue,value,frozen_last_two,Fin.sum_univ_succ,mon,colWeight,h,
      Int.cast_mul,Int.cast_pow]

#print axioms frozen_G8_actual_row
#print axioms frozen_G9_actual_row

end D6Tag1G8


namespace D6Tag1ActualBasis
open Matrix GammaActualKxLane GammaActualFixedBasis
set_option maxRecDepth 8000
set_option maxHeartbeats 0
def tabA : Array (Array (Six ℤ)) := #[#[![8,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,-64,0,0,0],![-256,-256,0,0,0,0],![-512,-256,-512,0,0,0],![-1024,-512,-512,0,0,0],![1024,-1024,0,0,0,0],![0,2048,2048,0,0,0],![-4096,4096,-2048,0,0,0],![-8192,-32768,-20480,0,0,0],![-256,-128,-128,0,0,0],![0,-256,-256,0,0,0],![-512,0,0,0,0,0],![0,0,0,0,0,0],![0,0,-1024,0,0,0],![-4096,-4096,-2048,0,0,0],![-16384,-12288,-4096,0,0,0],![-16384,0,-24576,0,0,0],![16384,-16384,16384,0,0,0],![98304,32768,65536,0,0,0],![0,2048,0,0,0,0],![0,0,0,0,0,0],![8192,0,0,0,0,0],![-16384,16384,16384,0,0,0],![32768,0,-16384,0,0,0],![-65536,-65536,-65536,0,0,0],![-393216,-327680,-65536,0,0,0],![-524288,-131072,-393216,0,0,0] ],
#[![0,0,0,0,0,0],![16,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![128,128,64,0,0,0],![768,512,384,0,0,0],![1536,1280,1280,0,0,0],![2048,2048,1024,0,0,0],![-1024,-1024,-1024,0,0,0],![-6144,-8192,-4096,0,0,0],![0,8192,6144,0,0,0],![106496,90112,57344,0,0,0],![512,384,256,0,0,0],![512,512,256,0,0,0],![512,0,0,0,0,0],![-1024,0,0,0,0,0],![2048,2048,1024,0,0,0],![16384,12288,8192,0,0,0],![40960,28672,28672,0,0,0],![32768,40960,32768,0,0,0],![-49152,-32768,-65536,0,0,0],![-262144,-294912,-163840,0,0,0],![0,2048,0,0,0,0],![0,4096,0,0,0,0],![-8192,-8192,-8192,0,0,0],![-32768,-32768,-16384,0,0,0],![-32768,32768,16384,0,0,0],![393216,262144,163840,0,0,0],![1048576,720896,655360,0,0,0],![786432,786432,917504,0,0,0] ],
#[![0,0,0,0,0,0],![0,0,0,0,0,0],![32,0,0,0,0,0],![0,0,0,0,0,0],![-256,-128,-64,0,0,0],![-512,-512,-640,0,0,0],![-1536,-1280,-768,0,0,0],![-1024,-1024,0,0,0,0],![3072,5120,1024,0,0,0],![10240,4096,4096,0,0,0],![-16384,-24576,-6144,0,0,0],![-155648,-73728,-81920,0,0,0],![-256,-384,-256,0,0,0],![-512,0,-256,0,0,0],![512,0,0,0,0,0],![1024,0,0,0,0,0],![-6144,-2048,-1024,0,0,0],![-16384,-12288,-12288,0,0,0],![-24576,-28672,-28672,0,0,0],![-32768,-24576,16384,0,0,0],![114688,131072,65536,0,0,0],![327680,294912,98304,0,0,0],![0,-2048,0,0,0,0],![0,4096,0,0,0,0],![8192,24576,8192,0,0,0],![65536,0,16384,0,0,0],![-98304,-32768,-16384,0,0,0],![-524288,-262144,-229376,0,0,0],![-524288,-720896,-786432,0,0,0],![-262144,-524288,131072,0,0,0] ],
#[![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![64,0,0,0,0,0],![0,128,128,0,0,0],![512,256,128,0,0,0],![512,512,256,0,0,0],![0,-512,512,0,0,0],![-2048,0,-1024,0,0,0],![2048,2048,-2048,0,0,0],![20480,4096,16384,0,0,0],![49152,57344,36864,0,0,0],![256,0,128,0,0,0],![0,256,0,0,0,0],![0,0,0,0,0,0],![1024,0,0,0,0,0],![2048,2048,2048,0,0,0],![4096,8192,6144,0,0,0],![24576,8192,0,0,0,0],![-16384,-8192,8192,0,0,0],![-65536,-49152,-16384,0,0,0],![-32768,65536,-98304,0,0,0],![0,0,0,0,0,0],![0,-4096,0,0,0,0],![-16384,8192,-8192,0,0,0],![16384,-16384,0,0,0,0],![65536,32768,32768,0,0,0],![65536,196608,163840,0,0,0],![393216,262144,65536,0,0,0],![262144,-393216,-262144,0,0,0] ],
#[![1,0,0,0,0,0],![2,0,0,0,0,0],![4,0,0,0,0,0],![8,0,0,0,0,0],![16,0,0,0,0,0],![32,0,0,0,0,0],![64,0,0,0,0,0],![128,0,0,0,0,0],![256,0,0,0,0,0],![512,0,0,0,0,0],![1024,0,0,0,0,0],![2048,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0] ],
#[![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![32,0,0,0,0,0],![64,0,0,0,0,0],![128,0,0,0,0,0],![256,0,0,0,0,0],![512,0,0,0,0,0],![1024,0,0,0,0,0],![2048,0,0,0,0,0],![4096,0,0,0,0,0],![8192,0,0,0,0,0],![16384,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0],![0,0,0,0,0,0] ]]
def sparseCols : Fin 24→List (Fin 30 × Six ℤ) := ![[(0,![0,0,-16,0,0,0]),(1,![16,16,16,0,0,0]),(2,![-24,-16,-8,0,0,0]),(3,![8,8,6,0,0,0]),(4,![-2,-2,-2,0,0,0]),(5,![1,0,0,0,0,0])],
[(0,![-64,-64,-32,0,0,0]),(1,![160,128,80,0,0,0]),(2,![-128,-96,-80,0,0,0]),(3,![48,40,36,0,0,0]),(4,![-12,-8,-6,0,0,0]),(6,![1,0,0,0,0,0])],
[(0,![-256,-192,-192,0,0,0]),(1,![576,448,384,0,0,0]),(2,![-448,-352,-288,0,0,0]),(3,![160,136,104,0,0,0]),(4,![-32,-24,-16,0,0,0]),(7,![1,0,0,0,0,0])],
[(0,![-768,-512,-512,0,0,0]),(1,![1536,1216,960,0,0,0]),(2,![-1088,-896,-640,0,0,0]),(3,![352,288,224,0,0,0]),(4,![-64,-40,-40,0,0,0]),(8,![1,0,0,0,0,0])],
[(0,![-1280,-1280,-1024,0,0,0]),(1,![2816,2432,1792,0,0,0]),(2,![-1920,-1408,-1152,0,0,0]),(3,![544,416,384,0,0,0]),(4,![-96,-80,-64,0,0,0]),(9,![1,0,0,0,0,0])],
[(0,![-2560,-2048,-1536,0,0,0]),(1,![4864,3584,2816,0,0,0]),(2,![-2816,-2048,-1792,0,0,0]),(3,![832,768,576,0,0,0]),(4,![-224,-192,-96,0,0,0]),(10,![1,0,0,0,0,0])],
[(0,![-6144,-3072,-3584,0,0,0]),(1,![10240,7680,6656,0,0,0]),(2,![-6656,-6144,-4352,0,0,0]),(3,![2816,2432,1856,0,0,0]),(4,![-768,-448,-448,0,0,0]),(11,![1,0,0,0,0,0])],
[(0,![-64,-32,-32,0,0,0]),(1,![96,64,48,0,0,0]),(2,![-48,-48,-32,0,0,0]),(3,![16,12,12,0,0,0]),(4,![-4,0,-2,0,0,0]),(12,![-2,0,0,0,0,0]),(13,![1,0,0,0,0,0])],
[(0,![-128,-128,-128,0,0,0]),(1,![256,224,160,0,0,0]),(2,![-160,-128,-96,0,0,0]),(3,![48,32,32,0,0,0]),(4,![-8,-4,-4,0,0,0]),(12,![-4,0,0,0,0,0]),(14,![1,0,0,0,0,0])],
[(0,![-384,-256,-256,0,0,0]),(1,![640,448,320,0,0,0]),(2,![-320,-256,-192,0,0,0]),(3,![80,64,64,0,0,0]),(4,![-16,-8,-8,0,0,0]),(12,![-8,0,0,0,0,0]),(15,![1,0,0,0,0,0])],
[(0,![-768,-512,-512,0,0,0]),(1,![1152,896,640,0,0,0]),(2,![-512,-512,-384,0,0,0]),(3,![160,128,128,0,0,0]),(4,![-48,-16,-16,0,0,0]),(12,![-16,0,0,0,0,0]),(16,![1,0,0,0,0,0])],
[(0,![-1536,-1024,-1280,0,0,0]),(1,![2560,2048,1536,0,0,0]),(2,![-1536,-1280,-896,0,0,0]),(3,![576,384,352,0,0,0]),(4,![-128,-64,-64,0,0,0]),(12,![-32,0,0,0,0,0]),(17,![1,0,0,0,0,0])],
[(0,![-4096,-3072,-3072,0,0,0]),(1,![7680,6144,4352,0,0,0]),(2,![-5120,-4096,-3072,0,0,0]),(3,![1792,1408,1280,0,0,0]),(4,![-320,-256,-224,0,0,0]),(12,![-64,0,0,0,0,0]),(18,![1,0,0,0,0,0])],
[(0,![-12288,-9216,-7168,0,0,0]),(1,![22528,17408,12800,0,0,0]),(2,![-14336,-11776,-9728,0,0,0]),(3,![5120,3968,3456,0,0,0]),(4,![-1024,-640,-448,0,0,0]),(12,![-128,0,0,0,0,0]),(19,![1,0,0,0,0,0])],
[(0,![-28672,-18432,-20480,0,0,0]),(1,![51200,39936,32768,0,0,0]),(2,![-32768,-27648,-20480,0,0,0]),(3,![10752,8448,6656,0,0,0]),(4,![-1792,-1152,-1024,0,0,0]),(12,![-256,0,0,0,0,0]),(20,![1,0,0,0,0,0])],
[(0,![-53248,-40960,-36864,0,0,0]),(1,![94208,77824,55296,0,0,0]),(2,![-55296,-45056,-32768,0,0,0]),(3,![15872,11264,10752,0,0,0]),(4,![-2560,-1536,-1792,0,0,0]),(12,![-512,0,0,0,0,0]),(21,![1,0,0,0,0,0])],
[(0,![-1536,-1536,-1024,0,0,0]),(1,![3072,2304,1920,0,0,0]),(2,![-2048,-1536,-1280,0,0,0]),(3,![704,576,448,0,0,0]),(4,![-128,-96,-80,0,0,0]),(22,![1,0,0,0,0,0])],
[(0,![-3072,-2560,-2048,0,0,0]),(1,![6144,4608,3840,0,0,0]),(2,![-4096,-3328,-2560,0,0,0]),(3,![1408,1216,896,0,0,0]),(4,![-256,-192,-160,0,0,0]),(23,![1,0,0,0,0,0])],
[(0,![-6144,-5120,-4096,0,0,0]),(1,![12288,9728,7680,0,0,0]),(2,![-8192,-6656,-5120,0,0,0]),(3,![2816,2176,1792,0,0,0]),(4,![-512,-320,-320,0,0,0]),(24,![1,0,0,0,0,0])],
[(0,![-10240,-10240,-8192,0,0,0]),(1,![22528,18432,14336,0,0,0]),(2,![-15360,-11264,-9216,0,0,0]),(3,![4864,3840,3072,0,0,0]),(4,![-768,-768,-512,0,0,0]),(25,![1,0,0,0,0,0])],
[(0,![-24576,-16384,-12288,0,0,0]),(1,![43008,30720,24576,0,0,0]),(2,![-24576,-20480,-16384,0,0,0]),(3,![8192,7168,5632,0,0,0]),(4,![-1792,-1280,-1024,0,0,0]),(26,![1,0,0,0,0,0])],
[(0,![-40960,-32768,-28672,0,0,0]),(1,![77824,65536,53248,0,0,0]),(2,![-53248,-45056,-34816,0,0,0]),(3,![21504,16384,12800,0,0,0]),(4,![-4608,-3072,-2560,0,0,0]),(27,![1,0,0,0,0,0])],
[(0,![-98304,-81920,-73728,0,0,0]),(1,![212992,172032,135168,0,0,0]),(2,![-163840,-122880,-94208,0,0,0]),(3,![61440,47104,37888,0,0,0]),(4,![-10240,-9216,-7680,0,0,0]),(28,![1,0,0,0,0,0])],
[(0,![-294912,-245760,-163840,0,0,0]),(1,![606208,475136,360448,0,0,0]),(2,![-425984,-335872,-278528,0,0,0]),(3,![151552,124928,102400,0,0,0]),(4,![-26624,-22528,-16384,0,0,0]),(29,![1,0,0,0,0,0])]]
def A : Matrix (Fin 6) (Fin 30) (Six ℤ) := fun o c=>(tabA[o.val]!)[c.val]!
def B : Matrix (Fin 30) (Fin 24) (Six ℤ) := fun r c=>((sparseCols c).find? (fun a=>a.1==r)).getD (r, fun _=>0) |>.2
def colSupport (c : Fin 24) : Finset (Fin 30) := ((sparseCols c).map Prod.fst).toFinset
theorem B_zero_outside (r : Fin 30) (c : Fin 24) (h : r∉colSupport c) : B r c=fun _=>0 := by
  unfold B
  have H : (sparseCols c).find? (fun a=>a.1==r)=none := by
    rw [List.find?_eq_none]
    intro t ht
    have hp : t.1≠r := by
      intro he
      apply h
      unfold colSupport
      rw [List.mem_toFinset,←he]
      exact List.mem_map_of_mem ht
    simp [hp]
  rw [H]; rfl
def cert (i : Fin 6) : Prop := ∀c : Fin 24, ∀k : Fin 6, (∑x : Fin 30,rawMul (A i x) (B x c) k)=0


def oldPivot : Fin 6→Fin 30 := ![0,1,2,3,4,12]
def evalPF (s : Six ℤ) : ZMod 100049 :=
  ∑ k : Fin 6, (s k : ZMod 100049)*17682^(k.val/3)*42704^(k.val%3)
def oldSelected : Matrix (Fin 6) (Fin 6) (ZMod 100049) := fun i j=>evalPF (A i (oldPivot j))
def oldSelectedLiteral : Matrix (Fin 6) (Fin 6) (ZMod 100049) := ![![8,0,0,0,37673,11624],![0,16,0,0,25921,40218],![0,0,32,0,74000,60087],![0,0,0,64,88169,24959],![1,2,4,8,16,0],![0,0,0,0,0,32]]
def oldInverse : Matrix (Fin 6) (Fin 6) (ZMod 100049) := ![![73306,85812,85812,85812,13847,88122],![24890,18637,24890,24890,978,27712],![67823,67823,14672,67823,57710,12887],![35630,35630,35630,59079,15107,99809],![20067,20067,20067,20067,39562,25445],![0,0,0,0,0,46898]]
theorem oldSelected_exact : ∀i j,oldSelected i j=oldSelectedLiteral i j := by intro i j; fin_cases i <;> fin_cases j <;> decide
theorem oldSelected_left_inverse : ∀i j, (oldInverse*oldSelectedLiteral) i j=(1 : Matrix (Fin 6) (Fin 6) (ZMod 100049)) i j := by intro i j; fin_cases i <;> fin_cases j <;> decide
#print axioms oldSelected_exact
#print axioms oldSelected_left_inverse

def fastMul {R : Type*} [CommRing R] (a b : Six R) : Six R := ![a 0*b 0 + 2*a 1*b 2 + 2*a 2*b 1 - a 3*b 3 - 2*a 4*b 5 - 2*a 5*b 4,
a 0*b 1 + a 1*b 0 + 2*a 2*b 2 - a 3*b 4 - a 4*b 3 - 2*a 5*b 5,
a 0*b 2 + a 1*b 1 + a 2*b 0 - a 3*b 5 - a 4*b 4 - a 5*b 3,
a 0*b 3 + 2*a 1*b 5 + 2*a 2*b 4 + a 3*b 0 + 2*a 4*b 2 + 2*a 5*b 1,
a 0*b 4 + a 1*b 3 + 2*a 2*b 5 + a 3*b 1 + a 4*b 0 + 2*a 5*b 2,
a 0*b 5 + a 1*b 4 + a 2*b 3 + a 3*b 2 + a 4*b 1 + a 5*b 0]
theorem raw_eq_fast {R : Type*} [CommRing R] (a b : Six R) (k : Fin 6) :
    rawMul a b k=fastMul a b k := by
  fin_cases k <;> simp [rawMul,rawFactor,rawIndex,Fin.sum_univ_succ,fastMul] <;> ring
#print axioms raw_eq_fast


def verifySparse (i : Fin 6) : Prop :=
    ∀ c : Fin 24, ∀ k : Fin 6, (∑ r ∈ colSupport c, fastMul (A i r) (B r c) k)=0
theorem fromSparse (i : Fin 6) (h : verifySparse i) : cert i := by
  intro c k
  rw [← Finset.sum_subset (show colSupport c ⊆ Finset.univ from Finset.subset_univ _) (fun r _ hr=>?_) ]
  · simp only [raw_eq_fast]
    exact h c k
  · rw [B_zero_outside r c hr]; simp [rawMul]
theorem verified_row0 : verifySparse 0 := by unfold verifySparse; decide
theorem verified_row1 : verifySparse 1 := by unfold verifySparse; decide
theorem verified_row2 : verifySparse 2 := by unfold verifySparse; decide
theorem verified_row3 : verifySparse 3 := by unfold verifySparse; decide
theorem verified_row4 : verifySparse 4 := by unfold verifySparse; decide
theorem verified_row5 : verifySparse 5 := by unfold verifySparse; decide
theorem six_rows_kernel : ∀o c k, (∑ x : Fin 30,rawMul (A o x) (B x c) k)=0 := by
  intro o
  have H : cert o := by
    apply fromSparse
    fin_cases o
    · exact verified_row0
    · exact verified_row1
    · exact verified_row2
    · exact verified_row3
    · exact verified_row4
    · exact verified_row5
  exact H
#print axioms six_rows_kernel



variable {K : Type*} [Field K] [CharZero K]
def liftSix (s : Six ℤ) : Six K := fun k=>(s k:K)
def oldRowsScaled : Matrix (Fin 6) (Fin 30) (Six K) := fun a b=>liftSix (A a b)
def sourceBasis : Matrix (Fin 30) (Fin 24) (Six K) := fun a b=>liftSix (B a b)
theorem rawMul_lift (a b : Six ℤ) (k : Fin 6) :
    rawMul (liftSix (K:=K) a) (liftSix b) k=((rawMul a b k : ℤ):K) := by
  rw [raw_eq_fast,raw_eq_fast]
  fin_cases k <;> simp [fastMul,liftSix,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg]
theorem all_conjugates_kernel (u v : K) (hu : u^3=2) (hv : v^2= -1) :
    fixedEval u v oldRowsScaled*fixedEval u v sourceBasis=0 := by
  apply actual_kernel_binds_each_conjugate u v hu hv
  intro o c k
  change (∑ x : Fin 30, rawMul (liftSix (A o x)) (liftSix (B x c)) k)=0
  simp only [rawMul_lift,←Int.cast_sum,six_rows_kernel,Int.cast_zero]
#print axioms all_conjugates_kernel

theorem actual_selected_basis_values (u v : K) (hu : u^3=2) (hv : v^2= -1) (a : Fin 24→K) :
    fixedEval u v oldRowsScaled *ᵥ fixedStart u v sourceBasis a=0 := by
  rw [actual_Fixed_eval_eq_start,Matrix.mulVec_mulVec,all_conjugates_kernel u v hu hv,Matrix.zero_mulVec]
#print axioms actual_selected_basis_values

end D6Tag1ActualBasis
namespace D6PhysicalTag1
open Polynomial Matrix GammaActualAllFixedNat GammaActualIntegralFixedHandoff GammaActualSmallMasterFibres GammaActualFixedBasis GammaActualKxLane
def tag1 : Tag := ⟨false,false,false,false,0,0,0,1⟩
theorem tag_shape : tag1.d=4 ∧ tag1.n=11 ∧ tag1.l=2 ∧ tag1.dH=6 := by decide
variable {K j r : Type*} [Field K] [CharZero K] [Fintype r] [Fintype j]
theorem tag1_oldRows_from_six (u i : K) (ab : r→Nat×Nat) (c : r→K)
    (hp : ∀j,(ab j).2≤2) (ha : ∀j,(ab j).1+2*(ab j).2≤11)
    (hQ : ∀j,∑ z,legacyWeight ab c z*masterQuarticValues u true ab j z=0)
    (h9 : ∀b<2, (∑j, if (ab j).2=b then legacyWeight ab c j else 0)=0) :
    OldRows u i tag1 ab c := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact hp
  · exact ha
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro b h; change b<0 at h; omega
  · intro b h; change b<0 at h; omega
  · intro b h; change b<0 at h; omega
  · intro h; change 1≤0 at h; omega
  · intro h; change 2≤0 at h; omega
  · intro _; exact hQ
  · intro h; change 2≤1 at h; omega
  · exact h9
#print axioms tag1_oldRows_from_six

theorem tag1_quotient_bounded (N H : K[X]) (hm : H.Monic) (hH : H.natDegree=6) :
    ((GammaActualFixedOneReplay.actualCut N 34)/ₘ H).natDegree≤27 := by
  have h := GammaActualFixedOneReplay.actualCut_deg N 34
  have hd : (GammaActualFixedOneReplay.actualCut N 34).natDegree ≤ 33 := by
    by_contra hn
    have hn' : (GammaActualFixedOneReplay.actualCut N 34)≠0 := by intro hz; simp [hz] at hn
    rw [degree_eq_natDegree hn'] at h
    have hlt : (GammaActualFixedOneReplay.actualCut N 34).natDegree < 34 := by exact_mod_cast h
    omega
  rw [natDegree_divByMonic _ hm,hH]
  omega
theorem tag1_actual_start_error (ab : r→Nat×Nat) (B : Matrix r j (Six K)) (a : j→K)
    (k : Nat) (q u0 i0 eu ei u i w : K)
    (hU0 : u0^3=2+q*eu) (hI0 : i0^2= -1+q*ei)
    (hu : u^3=2) (hi : i^2= -1) (hw : w^3=1) (hw' : w≠1)
    (hp : ∀j,(ab j).2≤2) (ha : ∀j,(ab j).1+2*(ab j).2≤11)
    (hLocal : ∀ s t:K, (s=u ∨ s=u*w ∨ s=u*w^2) → (t=i ∨ t= -i) →
       let c := fixedStart s t B a
       (∀j,∑ z,legacyWeight ab c z*masterQuarticValues s true ab j z=0) ∧
       (∀b<2, (∑j, if (ab j).2=b then legacyWeight ab c j else 0)=0)) :
    let H := prodH tag1 u0 i0
    let N := normP ab (fixedStart u0 i0 B a)
    let Q := (GammaActualFixedOneReplay.actualCut N 34)/ₘ H
    (N-H*Q).coeff k = q*(if k<6 then
      ((GammaActualFixedOneReplay.actualDV (hExpr tag1) 6
          (GammaActualFixedOneReplay.actualTake (nExpr ab B a) 34) 28 k).replay u0 i0 q eu ei).e
      else if 34≤k then ((nExpr ab B a k).replay u0 i0 q eu ei).e else 0) := by
  have hOld : ∀ s t:K, (s=u ∨ s=u*w ∨ s=u*w^2) → (t=i ∨ t= -i) →
      OldRows s t tag1 ab (fixedStart s t B a) := by
    intro s t hs ht
    exact tag1_oldRows_from_six s t ab _ hp ha (hLocal s t hs ht).1 (hLocal s t hs ht).2
  have h := actual_fixed_merged_error tag1 ab B a k q u0 i0 eu ei u i w
    hU0 hI0 hu hi hw hw' hOld
  have hs : tag1.dH=6 := rfl
  simpa only [hs,show 6+28=34 by decide] using h
#print axioms tag1_quotient_bounded
#print axioms tag1_actual_start_error


open GammaActualFixedInfinityRows GammaIntegralJetRows

theorem tag1_norm_no_high (ab : r→Nat×Nat) (c : r→K)
    (ha : ∀j,(ab j).1+2*(ab j).2≤11) :
    (normP ab c).natDegree≤33 :=
  GammaFixedActualG2.coarse_source_norm 11 (by decide) _ _ _
    (manifest_pack_degree ab c 11 0 ha) (manifest_pack_degree ab c 11 1 ha) (manifest_pack_degree ab c 11 2 ha)

theorem tag1_actual_cut_is_full (ab : r→Nat×Nat) (c : r→K)
    (ha : ∀j,(ab j).1+2*(ab j).2≤11) :
    GammaActualFixedOneReplay.actualCut (normP ab c) 34=normP ab c := by
  ext k
  rw [GammaActualFixedOneReplay.actualCut_coeff]
  split
  · rfl
  · rename_i h
    exact (coeff_eq_zero_of_natDegree_lt ((tag1_norm_no_high ab c ha).trans_lt (by omega))).symm

theorem tag1_first_physical_state (ab : r→Nat×Nat) (B : Matrix r j (Six K)) (a : j→K)
    (q u0 i0 eu ei u i w : K)
    (hU0 : u0^3=2+q*eu) (hI0 : i0^2= -1+q*ei)
    (hu : u^3=2) (hi : i^2= -1) (hw : w^3=1) (hw' : w≠1)
    (hp : ∀j,(ab j).2≤2) (ha : ∀j,(ab j).1+2*(ab j).2≤11)
    (hLocal : ∀ s t:K, (s=u ∨ s=u*w ∨ s=u*w^2) → (t=i ∨ t= -i) →
       let c := fixedStart s t B a
       (∀j,∑ z,legacyWeight ab c z*masterQuarticValues s true ab j z=0) ∧
       (∀b<2, (∑j, if (ab j).2=b then legacyWeight ab c j else 0)=0)) :
    let H := prodH tag1 u0 i0
    let N := normP ab (fixedStart u0 i0 B a)
    let G := (GammaActualFixedOneReplay.actualCut N 34)/ₘ H
    let E := ∑ k∈Finset.range 6,
      C (((GammaActualFixedOneReplay.actualDV (hExpr tag1) 6
          (GammaActualFixedOneReplay.actualTake (nExpr ab B a) 34) 28 k).replay u0 i0 q eu ei).e)*X^k
    N=H*G+C q*E ∧ G.natDegree≤27 := by
  dsimp only
  have hH := prodH_sized tag1 u0 i0
  refine ⟨?_, tag1_quotient_bounded _ _ hH.1 hH.2⟩
  have H := tag1_actual_cut_is_full ab (fixedStart u0 i0 B a) ha
  conv_rhs => rw [add_comm]
  apply sub_eq_iff_eq_add.mp
  ext k
  rw [coeff_sub,coeff_C_mul,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
  by_cases hk : k<6
  · have hh := tag1_actual_start_error ab B a k q u0 i0 eu ei u i w hU0 hI0 hu hi hw hw' hp ha hLocal
    simpa only [if_pos hk,coeff_sub] using hh
  · have hr : normP ab (fixedStart u0 i0 B a) %ₘ (prodH tag1 u0 i0) +
      prodH tag1 u0 i0 * ((normP ab (fixedStart u0 i0 B a))/ₘ(prodH tag1 u0 i0)) =
      normP ab (fixedStart u0 i0 B a) := modByMonic_add_div _ _
    have hEq : normP ab (fixedStart u0 i0 B a) -
       prodH tag1 u0 i0 * ((normP ab (fixedStart u0 i0 B a))/ₘ(prodH tag1 u0 i0)) =
       normP ab (fixedStart u0 i0 B a) %ₘ (prodH tag1 u0 i0) := by linear_combination -hr
    have hm : (prodH tag1 u0 i0).degree=(6:WithBot ℕ) := by rw [degree_eq_natDegree hH.1.ne_zero,hH.2]; rfl
    have hb := degree_modByMonic_lt (normP ab (fixedStart u0 i0 B a)) hH.1
    rw [hm] at hb
    have hl : (6:WithBot ℕ)≤(k:WithBot ℕ) := by exact_mod_cast (show 6≤k by omega)
    have hc := coeff_eq_zero_of_degree_lt (hb.trans_le hl)
    rw [if_neg hk,mul_zero, H,←coeff_sub,hEq,hc]
#print axioms tag1_actual_cut_is_full
#print axioms tag1_first_physical_state

end D6PhysicalTag1



namespace D6Tag1ProductionStartup
open Polynomial Matrix GammaActualAllFixedNat GammaActualFixedBasis GammaActualSmallMasterFibres
open D6Tag1G8 D6Tag1ActualBasis D6PhysicalTag1

variable {K : Type*} [Field K] [CharZero K]
theorem row_dot_start (u v : K) (hu : u^3=2) (hv : v^2= -1) (a : Fin 24→K) (k : Fin 6) :
    ∑ i : Fin 30, chartRowValue u v k i * fixedStart u v sourceBasis a i = 0 := by
  have H := congrFun (actual_selected_basis_values u v hu hv a) k
  exact H
theorem actual_tag1_OldRows (u v : K) (hu : u^3=2) (hv : v^2= -1) (a : Fin 24→K) :
    OldRows u v tag1 ab (fixedStart u v sourceBasis a) := by
  apply tag1_oldRows_from_six
  · decide
  · decide
  · intro r
    let r4 : Fin 4 := ⟨r.val,by simpa only [actualTag1OldDeg u] using r.isLt⟩
    have H := row_dot_start u v hu hv a ⟨r4.val,by omega⟩
    have hc : (8:K)* (∑ i : Fin 30,
      legacyWeight ab (fixedStart u v sourceBasis a) i*masterQuarticValues u true ab r i)=0 := by
      rw [Finset.mul_sum,←H]
      apply Finset.sum_congr rfl
      intro i _
      rw [frozen_G8_actual_row u v hu i r]
      unfold legacyWeight
      ring
    exact (mul_eq_zero.mp hc).resolve_left (by norm_num)
  · intro b hb
    let r : Fin 2 := ⟨b,hb⟩
    calc
      _ = ∑ i : Fin 30, chartRowValue u v ⟨r.val+4,by omega⟩ i * fixedStart u v sourceBasis a i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [frozen_G9_actual_row u v i r]
        unfold legacyWeight
        by_cases hi : (ab i).2=b <;> simp [r,hi,mul_comm]
      _ = 0 := row_dot_start u v hu hv a ⟨r.val+4,by omega⟩
#print axioms actual_tag1_OldRows

open GammaActualIntegralFixedHandoff GammaActualKxLane

theorem actual_tag1_startup (a : Fin 24→K) (q u0 i0 eu ei u i w : K)
    (hU0 : u0^3=2+q*eu) (hI0 : i0^2= -1+q*ei)
    (hu : u^3=2) (hi : i^2= -1) (hw : w^3=1) (hw' : w≠1) :
    let H := prodH tag1 u0 i0
    let N := normP ab (fixedStart u0 i0 sourceBasis a)
    let G := (GammaActualFixedOneReplay.actualCut N 34)/ₘ H
    let E := ∑ k∈Finset.range 6,
      C (((GammaActualFixedOneReplay.actualDV (hExpr tag1) 6
          (GammaActualFixedOneReplay.actualTake (nExpr ab sourceBasis a) 34) 28 k).replay u0 i0 q eu ei).e)*X^k
    N=H*G+C q*E ∧ G.natDegree≤27 := by
  refine tag1_first_physical_state ab sourceBasis a q u0 i0 eu ei u i w hU0 hI0 hu hi hw hw'
    (by decide) (by decide) ?_
  intro s t hs ht
  have hs' : s^3=2 := by
    rcases hs with rfl|rfl|rfl
    · exact hu
    · rw [mul_pow,hu,hw,mul_one]
    · rw [mul_pow,hu,←pow_mul,show (2*3:Nat)=3*2 by decide,pow_mul,hw,one_pow,mul_one]
  have ht' : t^2= -1 := by rcases ht with rfl|rfl <;> simpa using hi
  have H := actual_tag1_OldRows s t hs' ht' a
  exact ⟨H.G8V (by decide), H.G9⟩
#print axioms actual_tag1_startup
end D6Tag1ProductionStartup
