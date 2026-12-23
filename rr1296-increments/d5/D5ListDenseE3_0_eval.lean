import D5ListDenseE3_0_part0
import D5ListDenseE3_0_part1
import D5ListDenseE3_0_part2
import D5ListDenseE3_0_part3
import D5ListDenseE3_0_part4
namespace D5ListDenseE3_0
open D5InitialDegree D5InitialSeed D5Sparse D5ActualSparse D5ListDense
variable {K:Type*} [Field K]
theorem rowEval0 (P:Five (K:=K)) : lev (coeff P) mo row0=D5InitialDegree.eval P (-2:Int) (-2:Int) (-2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (-2) (-2) (E.mul u0 p0) mo row0 verify0
theorem rowEval1 (P:Five (K:=K)) : lev (coeff P) mo row1=D5InitialDegree.eval P (-2:Int) (-2:Int) (-2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (-2) (-2) (E.mul v0 q1) mo row1 verify1
theorem rowEval2 (P:Five (K:=K)) : lev (coeff P) mo row2=D5InitialDegree.eval P (-2:Int) (-2:Int) (-1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (-2) (-1) (E.mul u0 p0) mo row2 verify2
theorem rowEval3 (P:Five (K:=K)) : lev (coeff P) mo row3=D5InitialDegree.eval P (-2:Int) (-2:Int) (-1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (-2) (-1) (E.mul v0 q1) mo row3 verify3
theorem rowEval4 (P:Five (K:=K)) : lev (coeff P) mo row4=D5InitialDegree.eval P (-2:Int) (-2:Int) (0:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (-2) (0) (E.mul u0 p0) mo row4 verify4
theorem rowEval5 (P:Five (K:=K)) : lev (coeff P) mo row5=D5InitialDegree.eval P (-2:Int) (-2:Int) (0:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (-2) (0) (E.mul v0 q1) mo row5 verify5
theorem rowEval6 (P:Five (K:=K)) : lev (coeff P) mo row6=D5InitialDegree.eval P (-2:Int) (-2:Int) (1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (-2) (1) (E.mul u0 p0) mo row6 verify6
theorem rowEval7 (P:Five (K:=K)) : lev (coeff P) mo row7=D5InitialDegree.eval P (-2:Int) (-2:Int) (1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (-2) (1) (E.mul v0 q1) mo row7 verify7
theorem rowEval8 (P:Five (K:=K)) : lev (coeff P) mo row8=D5InitialDegree.eval P (-2:Int) (-2:Int) (2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (-2) (2) (E.mul u0 p0) mo row8 verify8
theorem rowEval9 (P:Five (K:=K)) : lev (coeff P) mo row9=D5InitialDegree.eval P (-2:Int) (-2:Int) (2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (-2) (2) (E.mul v0 q1) mo row9 verify9
theorem rowEval10 (P:Five (K:=K)) : lev (coeff P) mo row10=D5InitialDegree.eval P (-2:Int) (-1:Int) (-2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (-1) (-2) (E.mul u0 p0) mo row10 verify10
theorem rowEval11 (P:Five (K:=K)) : lev (coeff P) mo row11=D5InitialDegree.eval P (-2:Int) (-1:Int) (-2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (-1) (-2) (E.mul v0 q1) mo row11 verify11
theorem rowEval12 (P:Five (K:=K)) : lev (coeff P) mo row12=D5InitialDegree.eval P (-2:Int) (-1:Int) (-1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (-1) (-1) (E.mul u0 p0) mo row12 verify12
theorem rowEval13 (P:Five (K:=K)) : lev (coeff P) mo row13=D5InitialDegree.eval P (-2:Int) (-1:Int) (-1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (-1) (-1) (E.mul v0 q1) mo row13 verify13
theorem rowEval14 (P:Five (K:=K)) : lev (coeff P) mo row14=D5InitialDegree.eval P (-2:Int) (-1:Int) (0:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (-1) (0) (E.mul u0 p0) mo row14 verify14
theorem rowEval15 (P:Five (K:=K)) : lev (coeff P) mo row15=D5InitialDegree.eval P (-2:Int) (-1:Int) (0:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (-1) (0) (E.mul v0 q1) mo row15 verify15
theorem rowEval16 (P:Five (K:=K)) : lev (coeff P) mo row16=D5InitialDegree.eval P (-2:Int) (-1:Int) (1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (-1) (1) (E.mul u0 p0) mo row16 verify16
theorem rowEval17 (P:Five (K:=K)) : lev (coeff P) mo row17=D5InitialDegree.eval P (-2:Int) (-1:Int) (1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (-1) (1) (E.mul v0 q1) mo row17 verify17
theorem rowEval18 (P:Five (K:=K)) : lev (coeff P) mo row18=D5InitialDegree.eval P (-2:Int) (-1:Int) (2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (-1) (2) (E.mul u0 p0) mo row18 verify18
theorem rowEval19 (P:Five (K:=K)) : lev (coeff P) mo row19=D5InitialDegree.eval P (-2:Int) (-1:Int) (2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (-1) (2) (E.mul v0 q1) mo row19 verify19
theorem rowEval20 (P:Five (K:=K)) : lev (coeff P) mo row20=D5InitialDegree.eval P (-2:Int) (1:Int) (-2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (1) (-2) (E.mul u0 p0) mo row20 verify20
theorem rowEval21 (P:Five (K:=K)) : lev (coeff P) mo row21=D5InitialDegree.eval P (-2:Int) (1:Int) (-2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (1) (-2) (E.mul v0 q1) mo row21 verify21
theorem rowEval22 (P:Five (K:=K)) : lev (coeff P) mo row22=D5InitialDegree.eval P (-2:Int) (1:Int) (-1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (1) (-1) (E.mul u0 p0) mo row22 verify22
theorem rowEval23 (P:Five (K:=K)) : lev (coeff P) mo row23=D5InitialDegree.eval P (-2:Int) (1:Int) (-1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (1) (-1) (E.mul v0 q1) mo row23 verify23
theorem rowEval24 (P:Five (K:=K)) : lev (coeff P) mo row24=D5InitialDegree.eval P (-2:Int) (1:Int) (0:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (1) (0) (E.mul u0 p0) mo row24 verify24
theorem rowEval25 (P:Five (K:=K)) : lev (coeff P) mo row25=D5InitialDegree.eval P (-2:Int) (1:Int) (0:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (1) (0) (E.mul v0 q1) mo row25 verify25
theorem rowEval26 (P:Five (K:=K)) : lev (coeff P) mo row26=D5InitialDegree.eval P (-2:Int) (1:Int) (1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (1) (1) (E.mul u0 p0) mo row26 verify26
theorem rowEval27 (P:Five (K:=K)) : lev (coeff P) mo row27=D5InitialDegree.eval P (-2:Int) (1:Int) (1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (1) (1) (E.mul v0 q1) mo row27 verify27
theorem rowEval28 (P:Five (K:=K)) : lev (coeff P) mo row28=D5InitialDegree.eval P (-2:Int) (1:Int) (2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (1) (2) (E.mul u0 p0) mo row28 verify28
theorem rowEval29 (P:Five (K:=K)) : lev (coeff P) mo row29=D5InitialDegree.eval P (-2:Int) (1:Int) (2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (1) (2) (E.mul v0 q1) mo row29 verify29
theorem rowEval30 (P:Five (K:=K)) : lev (coeff P) mo row30=D5InitialDegree.eval P (-2:Int) (2:Int) (-2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (2) (-2) (E.mul u0 p0) mo row30 verify30
theorem rowEval31 (P:Five (K:=K)) : lev (coeff P) mo row31=D5InitialDegree.eval P (-2:Int) (2:Int) (-2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (2) (-2) (E.mul v0 q1) mo row31 verify31
theorem rowEval32 (P:Five (K:=K)) : lev (coeff P) mo row32=D5InitialDegree.eval P (-2:Int) (2:Int) (-1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (2) (-1) (E.mul u0 p0) mo row32 verify32
theorem rowEval33 (P:Five (K:=K)) : lev (coeff P) mo row33=D5InitialDegree.eval P (-2:Int) (2:Int) (-1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (2) (-1) (E.mul v0 q1) mo row33 verify33
theorem rowEval34 (P:Five (K:=K)) : lev (coeff P) mo row34=D5InitialDegree.eval P (-2:Int) (2:Int) (0:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (2) (0) (E.mul u0 p0) mo row34 verify34
theorem rowEval35 (P:Five (K:=K)) : lev (coeff P) mo row35=D5InitialDegree.eval P (-2:Int) (2:Int) (0:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (2) (0) (E.mul v0 q1) mo row35 verify35
theorem rowEval36 (P:Five (K:=K)) : lev (coeff P) mo row36=D5InitialDegree.eval P (-2:Int) (2:Int) (1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (2) (1) (E.mul u0 p0) mo row36 verify36
theorem rowEval37 (P:Five (K:=K)) : lev (coeff P) mo row37=D5InitialDegree.eval P (-2:Int) (2:Int) (1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (2) (1) (E.mul v0 q1) mo row37 verify37
theorem rowEval38 (P:Five (K:=K)) : lev (coeff P) mo row38=D5InitialDegree.eval P (-2:Int) (2:Int) (2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-2) (2) (2) (E.mul u0 p0) mo row38 verify38
theorem rowEval39 (P:Five (K:=K)) : lev (coeff P) mo row39=D5InitialDegree.eval P (-2:Int) (2:Int) (2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-2) (2) (2) (E.mul v0 q1) mo row39 verify39
theorem rowEval40 (P:Five (K:=K)) : lev (coeff P) mo row40=D5InitialDegree.eval P (-1:Int) (-2:Int) (-2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-1) (-2) (-2) (E.mul u0 p0) mo row40 verify40
theorem rowEval41 (P:Five (K:=K)) : lev (coeff P) mo row41=D5InitialDegree.eval P (-1:Int) (-2:Int) (-2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-1) (-2) (-2) (E.mul v0 q1) mo row41 verify41
theorem rowEval42 (P:Five (K:=K)) : lev (coeff P) mo row42=D5InitialDegree.eval P (-1:Int) (-2:Int) (-1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-1) (-2) (-1) (E.mul u0 p0) mo row42 verify42
theorem rowEval43 (P:Five (K:=K)) : lev (coeff P) mo row43=D5InitialDegree.eval P (-1:Int) (-2:Int) (-1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-1) (-2) (-1) (E.mul v0 q1) mo row43 verify43
theorem rowEval44 (P:Five (K:=K)) : lev (coeff P) mo row44=D5InitialDegree.eval P (-1:Int) (-2:Int) (0:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-1) (-2) (0) (E.mul u0 p0) mo row44 verify44
theorem rowEval45 (P:Five (K:=K)) : lev (coeff P) mo row45=D5InitialDegree.eval P (-1:Int) (-2:Int) (0:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-1) (-2) (0) (E.mul v0 q1) mo row45 verify45
theorem rowEval46 (P:Five (K:=K)) : lev (coeff P) mo row46=D5InitialDegree.eval P (-1:Int) (-2:Int) (1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-1) (-2) (1) (E.mul u0 p0) mo row46 verify46
theorem rowEval47 (P:Five (K:=K)) : lev (coeff P) mo row47=D5InitialDegree.eval P (-1:Int) (-2:Int) (1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-1) (-2) (1) (E.mul v0 q1) mo row47 verify47
theorem rowEval48 (P:Five (K:=K)) : lev (coeff P) mo row48=D5InitialDegree.eval P (-1:Int) (-2:Int) (2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-1) (-2) (2) (E.mul u0 p0) mo row48 verify48
theorem rowEval49 (P:Five (K:=K)) : lev (coeff P) mo row49=D5InitialDegree.eval P (-1:Int) (-2:Int) (2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-1) (-2) (2) (E.mul v0 q1) mo row49 verify49
theorem rowEval50 (P:Five (K:=K)) : lev (coeff P) mo row50=D5InitialDegree.eval P (-1:Int) (-1:Int) (-2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-1) (-1) (-2) (E.mul u0 p0) mo row50 verify50
theorem rowEval51 (P:Five (K:=K)) : lev (coeff P) mo row51=D5InitialDegree.eval P (-1:Int) (-1:Int) (-2:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-1) (-1) (-2) (E.mul v0 q1) mo row51 verify51
theorem rowEval52 (P:Five (K:=K)) : lev (coeff P) mo row52=D5InitialDegree.eval P (-1:Int) (-1:Int) (-1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-1) (-1) (-1) (E.mul u0 p0) mo row52 verify52
theorem rowEval53 (P:Five (K:=K)) : lev (coeff P) mo row53=D5InitialDegree.eval P (-1:Int) (-1:Int) (-1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-1) (-1) (-1) (E.mul v0 q1) mo row53 verify53
theorem rowEval54 (P:Five (K:=K)) : lev (coeff P) mo row54=D5InitialDegree.eval P (-1:Int) (-1:Int) (0:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-1) (-1) (0) (E.mul u0 p0) mo row54 verify54
theorem rowEval55 (P:Five (K:=K)) : lev (coeff P) mo row55=D5InitialDegree.eval P (-1:Int) (-1:Int) (0:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-1) (-1) (0) (E.mul v0 q1) mo row55 verify55
theorem rowEval56 (P:Five (K:=K)) : lev (coeff P) mo row56=D5InitialDegree.eval P (-1:Int) (-1:Int) (1:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-1) (-1) (1) (E.mul u0 p0) mo row56 verify56
theorem rowEval57 (P:Five (K:=K)) : lev (coeff P) mo row57=D5InitialDegree.eval P (-1:Int) (-1:Int) (1:Int) (E.mul v0 q1) := by
  exact row_lev_eq P (-1) (-1) (1) (E.mul v0 q1) mo row57 verify57
theorem rowEval58 (P:Five (K:=K)) : lev (coeff P) mo row58=D5InitialDegree.eval P (-1:Int) (-1:Int) (2:Int) (E.mul u0 p0) := by
  exact row_lev_eq P (-1) (-1) (2) (E.mul u0 p0) mo row58 verify58
theorem rowEval59 (P:Five (K:=K)) : lev (coeff P) mo row59=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 0)) := by
  exact row_lev_eq P (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 0)) mo row59 verify59
theorem rowEval60 (P:Five (K:=K)) : lev (coeff P) mo row60=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 1)) := by
  exact row_lev_eq P (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 1)) mo row60 verify60
theorem rowEval61 (P:Five (K:=K)) : lev (coeff P) mo row61=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 2)) := by
  exact row_lev_eq P (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 2)) mo row61 verify61
theorem rowEval62 (P:Five (K:=K)) : lev (coeff P) mo row62=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 3)) := by
  exact row_lev_eq P (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 3)) mo row62 verify62
theorem rowEval63 (P:Five (K:=K)) : lev (coeff P) mo row63=D5InitialDegree.eval P (0:Int) (0:Int) (0:Int) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 4)) := by
  exact row_lev_eq P (0) (0) (0) (E.mul (E.add (E.add (E.add (E.add (E.pow (E.pi 0) 3) (E.pow (E.pi 1) 3)) (E.pow (E.pi 2) 3)) (E.pow (E.pi 3) 3)) (E.pow (E.pi 4) 3)) (E.pi 4)) mo row63 verify63
end D5ListDenseE3_0
