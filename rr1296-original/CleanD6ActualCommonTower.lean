import CleanD6ActualTowerGenerators
set_option linter.all false
namespace D6ActualJbase
open AdjoinRoot
variable {A : Type*} [CommRing A] [Nontrivial A]
variable (d : Fin 4→A)
abbrev b0 := CubicTowerBase A
abbrev b1 := T0 (CubicTowerBase A)
abbrev b2 := T1 (CubicTowerBase A) (of _ (d 0))
abbrev b3 := T2 (CubicTowerBase A) (of _ (d 0)) (of _ (d 1))
abbrev b4 := T3 (CubicTowerBase A) (of _ (d 0)) (of _ (d 1)) (of _ (d 2))
abbrev b5 := T4 (CubicTowerBase A) (of _ (d 0)) (of _ (d 1)) (of _ (d 2)) (of _ (d 3))
noncomputable abbrev m1 : b0 (A:=A)→+*b1 (A:=A) := algebraMap _ _
noncomputable abbrev m2 : b1 (A:=A)→+*b2 d := algebraMap _ _
noncomputable abbrev m3 : b2 d→+*b3 d := algebraMap _ _
noncomputable abbrev m4 : b3 d→+*b4 d := algebraMap _ _
noncomputable abbrev m5 : b4 d→+*b5 d := algebraMap _ _
noncomputable def towerCoeff : A→+*b5 d :=
  (m5 d).comp ((m4 d).comp ((m3 d).comp ((m2 d).comp (m1.comp (of _)))))
noncomputable def towerU : b5 d := m5 d (m4 d (m3 d (m2 d (m1 (root _)))))
noncomputable def towerII : b5 d := m5 d (m4 d (m3 d (m2 d (GenX (-1)))))
noncomputable def towerT : Fin 4→b5 d :=
  ![m5 d (m4 d (m3 d (GenX (m1 (of _ (d 0)))))),
    m5 d (m4 d (GenX (m2 d (m1 (of _ (d 1)))))),
    m5 d (GenX (m3 d (m2 d (m1 (of _ (d 2)))))),
    GenX (m4 d (m3 d (m2 d (m1 (of _ (d 3))))))]
theorem towerU_cube : towerU d^3=2 := by
  have hh : root (cubicMod (K:=A))^3=(2:CubicTowerBase A) := real_cubic_root
  simp only [towerU,←map_pow,hh]
  simp only [←one_add_one_eq_two,map_add,map_one]
theorem towerII_square : towerII d^2= -1 := by
  simp only [towerII,←map_pow,genX_square,map_neg,map_one]

theorem towerT_square (j : Fin 4) : towerT d j^2=towerCoeff d (d j) := by
  fin_cases j <;> simp [towerT,towerCoeff] <;> simp only [←map_pow,genX_square] <;> rfl
#print axioms towerU_cube
#print axioms towerII_square
#print axioms towerT_square
end D6ActualJbase




