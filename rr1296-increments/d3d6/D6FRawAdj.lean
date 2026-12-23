import D6FCofRaw
namespace GammaActualRawAST.Cof137
open IntegralTower137
structure Six (A : Type*) where
  a : A
  b : A
  c : A
  d : A
  e : A
  f : A
@[ext] theorem Six.ext' {A : Type*} {x y : Six A}
    (a : x.a=y.a) (b : x.b=y.b) (c : x.c=y.c) (d : x.d=y.d) (e : x.e=y.e) (f : x.f=y.f) :
    x=y := by cases x;cases y;congr
def Six.map {A B : Type*} (h : A→B) (x : Six A) : Six B :=
  ⟨h x.a,h x.b,h x.c,h x.d,h x.e,h x.f⟩
def P3 (A : Type*) := A×A×A
def cub {A : Type*} [Add A] [Mul A] [OfNat A 2] (x y : P3 A) : P3 A :=
  (x.1*y.1+2*(x.2.1*y.2.2+x.2.2*y.2.1),
   x.1*y.2.1+x.2.1*y.1+2*x.2.2*y.2.2,
   x.1*y.2.2+x.2.1*y.2.1+x.2.2*y.1)
def oldMul {A : Type*} [Add A] [Sub A] [Mul A] [OfNat A 2] (x y : Six A) : Six A :=
  let ac:=cub (x.a,x.b,x.c) (y.a,y.b,y.c)
  let bd:=cub (x.d,x.e,x.f) (y.d,y.e,y.f)
  let ad:=cub (x.a,x.b,x.c) (y.d,y.e,y.f)
  let bc:=cub (x.d,x.e,x.f) (y.a,y.b,y.c)
  ⟨ac.1-bd.1,ac.2.1-bd.2.1,ac.2.2-bd.2.2,ad.1+bc.1,ad.2.1+bc.2.1,ad.2.2+bc.2.2⟩
def zz {A : Type*} [Add A] [Sub A] [Mul A] (x y : A×A) : A×A :=
  (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def oldAdj {A : Type*} [Add A] [Sub A] [Mul A] [Neg A] [OfNat A 0] [OfNat A 2]
    (x : Six A) : A×Six A :=
  let a := (x.a,x.d)
  let b := (x.b,x.e)
  let c := (x.c,x.f)
  let aa:=zz a a
  let bc:=zz b c
  let cc:=zz c c
  let ab:=zz a b
  let bb:=zz b b
  let ac:=zz a c
  let z:=Six.mk (aa.1-2*bc.1) (2*cc.1-ab.1) (bb.1-ac.1)
    (aa.2-2*bc.2) (2*cc.2-ab.2) (bb.2-ac.2)
  let t:=oldMul x z
  (t.a*t.a+t.d*t.d, oldMul z ⟨t.a,0,0,-t.d,0,0⟩)

theorem actual_oldAdj_scale {A : Type*} [CommRing A] (x : Six A) (k : A) :
    oldAdj (x.map (fun t=>k*t)) =
      (k^6*(oldAdj x).1,((oldAdj x).2.map (fun t=>k^5*t))) := by
  apply Prod.ext
  · simp only [oldAdj,oldMul,zz,cub,Six.map]; ring
  · apply Six.ext' <;> (simp only [oldAdj,oldMul,zz,cub,Six.map]; ring)

theorem production_oldAdj_exact {A : Type*} [CommRing A] (x : Six A) :
    oldMul x (oldAdj x).2=⟨(oldAdj x).1,0,0,0,0,0⟩ := by
  apply Six.ext' <;> (simp only [oldAdj,oldMul,zz,cub]; ring)

def oldX {A : Type*} [CommRing A] (x : Fin 137→A) : Six A :=
  ⟨inputEmbed x 0,inputEmbed x 1,inputEmbed x 2,inputEmbed x 3,inputEmbed x 4,inputEmbed x 5⟩
def gateX {r : Type*} : Six (G r) :=
  ⟨actualGate 0,actualGate 1,actualGate 2,actualGate 3,actualGate 4,actualGate 5⟩
def Six.run {r A : Type*} [Fintype r] [DecidableEq r] [CommRing A]
    (x : Six (G r)) (ρ : r→A) (p : Fin 137→A) : Six (Port r A) :=
  x.map (fun t=>t.run ρ p)
theorem actual_rawAdj_gate {r A : Type*} [Fintype r] [DecidableEq r] [CommRing A]
    (roots : r→A) (x : Fin 137→A) :
    ((oldAdj (gateX (r:=r))).1.run roots x, ((oldAdj (gateX (r:=r))).2).run roots x)=
    (plain (oldAdj (oldX x)).1, (oldAdj (oldX x)).2.map plain) := by
  have h16 : (OfNat.ofNat 2 : G r).run roots x=plain (2:A) := by
    change plain (((2:Int):A)) = _
    norm_num
  have h0 : (OfNat.ofNat 0 : G r).run roots x=plain (0:A) := by
    change plain (((0:Int):A)) = _
    simp
  have hneg (g : G r) : (-g).run roots x=pneg (g.run roots x) := rfl
  simp [oldAdj,oldMul,cub,zz,gateX,oldX,Six.run,Six.map,raw137_entry_exact,add_plain,
    hneg,h16,h0,sub_eq_add_neg]
theorem actual_rawAdj_fixed_scale {A : Type*} [Field A] [CharZero A] (x : Fin 137→A) :
    let v:=oldX x
    let a:=oldAdj (v.map (fun t=>t/12))
    oldAdj v = (12^6*a.1,a.2.map (fun t=>12^5*t)) := by
  have hv : ((oldX x).map (fun t=>t/12)).map (fun t=>12*t) = oldX x := by
    apply Six.ext' <;> (simp only [Six.map]; field_simp)
  have hh := actual_oldAdj_scale ((oldX x).map (fun t=>t/12)) 12
  rw [hv] at hh
  exact hh

#print axioms production_oldAdj_exact
#print axioms actual_rawAdj_gate
#print axioms actual_rawAdj_fixed_scale
end GammaActualRawAST.Cof137

namespace GammaActualRawAST.Cof137
variable {A : Type*} [CommRing A]
def Six.zero : Six A := ⟨0,0,0,0,0,0⟩
def Six.scale (a : A) (x : Six A) : Six A := x.map (a*·)
def Six.add (x y : Six A) : Six A := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f⟩
def Six.sum {ι : Type*} [Fintype ι] (x : ι→Six A) : Six A :=
  ⟨∑i,(x i).a,∑i,(x i).b,∑i,(x i).c,∑i,(x i).d,∑i,(x i).e,∑i,(x i).f⟩
def ev81 (kp : Fin 81 → Fin 16 → Six A) (c : A) (co : Fin 81→A) (j : Fin 16) : Six A :=
  Six.sum (fun i=>(kp i j).scale (co i*c^(80-i.val)))
def dkm (L : Fin 16→Six A) (nb : Six A) (i : Fin 16) : Six A :=
  oldMul (L i) nb
def nu (ds : Fin 16→A) (C X : Fin 16→Six A) : A :=
  ∑ i,ds i*(oldMul (C i) (X i)).a
def activeMask (j : Fin 4) : Nat := 2^j.val
def shiftIndex (j : Fin 4) (i : Fin 16) : Fin 16 := Fin.ofNat 16 (Nat.xor i.val (activeMask j))
def scalarT (ds : Fin 16→A) (j : Fin 4) (D : Fin 16→Six A) (i : Fin 16) : Six A :=
  (D (shiftIndex j i)).scale (if (i.val &&& activeMask j)=0
       then ds (Fin.ofNat 16 (activeMask j)) else 1)
theorem shiftIndex_exact (j : Fin 4) (i : Fin 16) :
    (shiftIndex j i).val=Nat.xor i.val (activeMask j) := by
  revert j i
  decide
theorem oldMul_scalar_right (x y : Six A) (s : A) :
    oldMul x (y.scale s)=(oldMul x y).scale s := by
  apply Six.ext' <;> (simp only [oldMul,cub,Six.scale,Six.map]; ring)
theorem oldMul_finite_sum_right {ι : Type*} [Fintype ι] (x : Six A) (ys : ι→Six A) :
    oldMul x (Six.sum ys)=Six.sum (fun j=>oldMul x (ys j)) := by
  apply Six.ext' <;> simp only [oldMul,cub,Six.sum,mul_add,Finset.mul_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
theorem production_nu_ev81 (ds : Fin 16→A) (C : Fin 16→Six A)
    (kp : Fin 81→Fin 16→Six A) (c : A) (co : Fin 81→A) :
    nu ds C (ev81 kp c co)=∑ j,(co j*c^(80-j.val))*nu ds C (kp j) := by
  simp only [nu,ev81,oldMul_finite_sum_right,oldMul_scalar_right]
  simp only [Six.sum,Six.scale,Six.map,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

def actualProdR {F : Type*} [Field F] (x : Fin 137→F) : F := (oldAdj ((oldX x).map (·/12))).1
def slotComputed (x : Fin 137→A) (R : A)
    (ds : Fin 16→A) (L : Fin 16→Six A) (n out : Six A)
    (kp : Fin 81 → Fin 16 → Six A) (c : A) (W : Fin 5→Fin 81→A) (j : Fin 4) :
    A × A × A × A :=
  let C := dkm L (oldAdj n).2
  let w := ev81 kp c (W 0)
  let v := ev81 kp c (W j.succ)
  let u := scalarT ds j w
  let vv := scalarT ds j v
  let mu := nu ds C vv
  let s := nu ds C u
  let lm := nu ds C v
  ((oldAdj out).1,pointCoors R (readBlock x j) (valFactor R (factorK j) (readBlock x j)).d mu s lm)
theorem production_slotComputed_q (x : Fin 137→A) (R : A)
    (ds : Fin 16→A) (L : Fin 16→Six A) (n out : Six A)
    (kp : Fin 81 → Fin 16 → Six A) (c : A) (W : Fin 5→Fin 81→A) (j : Fin 4) :
    (slotComputed x R ds L n out kp c W j).1=(oldAdj out).1 := rfl
#print axioms shiftIndex_exact
#print axioms production_nu_ev81
#print axioms production_slotComputed_q
end GammaActualRawAST.Cof137
