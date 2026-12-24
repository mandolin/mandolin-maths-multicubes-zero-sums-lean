import D6SourceSevenUnit2DAGPosFinal
import D6SourceSevenUnit2DAGNegFinal
import D6SourceSevenGammaActualLocalOrder
import D6SourceSevenGammaSplit1Actual
import D6SourceSevenGammaSplit0Actual
import D6SourceSevenBVDPhysical
set_option linter.all false
namespace AtlasD6SevenActual
open AtlasD6SevenInterface
noncomputable local instance sgPhysicalCoreCR : CommRing SevenGammaR:=Ideal.Quotient.commRing _
def sourceE17Full {R:Type*}[CommRing R](t:Fin 149→R)(off:Nat):R×R×R×R×R:=
 let p:Nat→R:=fun i=>t (Fin.ofNat 149 (off+i))
 AtlasD6E17.actual (p 0,p 1,p 2) (p 3) (p 4) (fun i=>p (5+i.val)) (p 10) (p 11) (p 12) (p 13) (p 14) (p 15) (p 16)
theorem sourceE17Full_valid {R:Type*}[CommRing R](t:Fin 149→R)(off:Nat):
 let o:=sourceE17Full t off
 3*o.2.1^6+12*o.2.2.1^3+16*o.2.2.2.1^2=o.1*o.2.2.2.2:=by
 unfold sourceE17Full
 dsimp only
 exact AtlasD6E17.actual_valid _ _ _ _ _ _ _ _ _ _ _

noncomputable def sgE17B:=sourceE17Full sgTail 0
noncomputable def sgE17D:=sourceE17Full sgTail 17
theorem sgE17B_mod:sgE17B.1=sgMods 0:=rfl
theorem sgE17D_mod:sgE17D.1=sgMods 2:=rfl
theorem sgE17B_rel:
 3*sgE17B.2.1^6+12*sgE17B.2.2.1^3+16*sgE17B.2.2.2.1^2=sgE17B.1*sgE17B.2.2.2.2:=
 sourceE17Full_valid sgTail 0
theorem sgE17D_rel:
 3*sgE17D.2.1^6+12*sgE17D.2.2.1^3+16*sgE17D.2.2.2.1^2=sgE17D.1*sgE17D.2.2.2.2:=
 sourceE17Full_valid sgTail 17
noncomputable def sgF8:Fin 5→SevenGammaR:=F8 (sgTail 34) (sgTail 35) (sgTail 36) (sgTail 37) (sgTail 38) (sgTail 39) (sgTail 40) (sgTail 41)
theorem sgF8_shape:
 (sgF8 0+sgF8 2)^3+(sgF8 1+sgF8 3)^3+3*((sgF8 0+sgF8 2)*(sgF8 0-sgF8 2)*(sgF8 0-sgF8 2)+(sgF8 1+sgF8 3)*(sgF8 1-sgF8 3)*(sgF8 1-sgF8 3))+4*(sgF8 4)^3=0:=by
 have hc:cube sgF8=0:=F8_valid _ _ _ _ _ _ _ _
 unfold cube at hc
 simp [Fin.sum_univ_succ] at hc
 linear_combination 4*hc
def join84 {R:Type*}(row:Fin 8→R)(a b c d:R):Fin 12→R:=![row 0,row 1,row 2,row 3,row 4,row 5,row 6,row 7,a,b,c,d]
def NslotBase {R:Type*}[CommRing R](n u rho da b de s dh z g k l:R):Fin 8→R:=
 let V:=rho*l
 let h0:=N_h0 rho b s z k l
 let t1:=N_t1 u V da b de s z g h0
 ![96*n*V*V*z*u,V,4*V*z+2*n*da,2*b,-4*z+4*n*de,4*s,3*V*V*z+n*t1,h0+n*dh]
noncomputable def sgRowB:Fin 8→SevenGammaR:=BslotBase (sgTail 49) sgE17B.2.1 sgE17B.2.2.1 sgE17B.2.2.2.1 (sgTail 50) (sgTail 51) (sgTail 52) (sgTail 53)
noncomputable def sgRowN:Fin 8→SevenGammaR:=NslotBase (sgTail 45) (sgTail 57) (sgTail 58) (sgTail 59) (sgTail 60) (sgTail 61) (sgTail 62) (sgTail 63) (sgTail 64) (sgTail 65) (sgTail 68) (sgTail 69)
noncomputable def sgRowV:Fin 8→SevenGammaR:=VslotBase (sgTail 70) sgE17D.2.1 sgE17D.2.2.1 sgE17D.2.2.2.1 (sgTail 73) (sgTail 71) (sgTail 72) (sgTail 74)
noncomputable def sgRowD:Fin 8→SevenGammaR:=DslotBase (sgF8 0+sgF8 2) (sgF8 1+sgF8 3) (sgF8 0-sgF8 2) (sgF8 1-sgF8 3) (sgF8 4) (sgTail 79) (sgTail 80)
noncomputable def sgRow1:Fin 8→SevenGammaR:=splitSourceRow (split1W (sgTail 88) (sgTail 89)) 1 (sgTail 85) (sgTail 86) (sgTail 87)
noncomputable def sgRow0(i:Fin 16):Fin 8→SevenGammaR:=splitSourceRow (sgW0 i) (sgC0 i) (sgTail 90) (sgTail 91) (sgTail 92)
noncomputable def sgRowGamma:Fin 8→SevenGammaR:=
 let v0:=sgTail 93
 let V:=sgH*sgH*v0
 let j:=sgS*sgH*v0
 let al:=sgZ*v0
 let a:=sgTail 94
 let b:=sgTail 95
 let e:=sgTail 96
 let h:=sgTail 97
 ![-sgS*sgS*v0,V,j*(a+al*(e-b)),V*(a-al*(e+b)),j*(b+e),V*(b-e),j*h,h]
noncomputable def sgRowLow2 (pos:Bool):Fin 8→SevenGammaR:=
 if pos then unit2PosRow (sgTail 102) (sgTail 103) (sgTail 104) (sgTail 105) (sgTail 106)
 else unit2NegRow (sgTail 102) (sgTail 103) (sgTail 104) (sgTail 105) (sgTail 106)
noncomputable def sgRowLow3:Fin 8→SevenGammaR:=
 unit3row (sgTail 111) (sgTail 112) (sgTail 113) (sgTail 114) (sgTail 115) (unit3ActualD (sgTail 111) (sgTail 112) (sgTail 114))
noncomputable def sgRows (i:Fin 16)(pos:Bool):Fin 9→Fin 12→SevenGammaR:=
 ![join84 sgRowB (sgTail 54) (sgTail 55) (sgTail 56) 0,
 join84 sgRowN (sgTail 66) (sgTail 67) (sgTail 68) (sgTail 69),
 join84 sgRowV (sgTail 75) (sgTail 76) (sgTail 77) (sgTail 78),
 join84 sgRowD (sgTail 81) (sgTail 82) (sgTail 83) (sgTail 84),
 join84 sgRow1 (sgTail 88) (sgTail 89) 1 0,
 join84 (sgRow0 i) 1 0 1 0,
 join84 sgRowGamma (sgTail 98) (sgTail 99) (sgTail 100) (sgTail 101),
 join84 (sgRowLow2 pos) (sgTail 107) (sgTail 108) (sgTail 109) (sgTail 110),
 join84 sgRowLow3 (sgTail 116) (sgTail 117) (sgTail 118) (sgTail 119)]
#print axioms sgE17B_rel
#print axioms sgE17D_rel
#print axioms sgF8_shape
end AtlasD6SevenActual


