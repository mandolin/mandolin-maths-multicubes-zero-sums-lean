import D6SourceSevenCenters
import D6SourceSevenSplitGenericGuards
set_option linter.all false
namespace AtlasD6SevenActual
open Polynomial
variable {R:Type*}[CommRing R]
def A0witnessPre:Fin 16→Fin 5→ℤ:=![![-3130565248,243958949533,3124791532,-243958948584,112931],
 ![-3133095632,243958993629,3122260028,-243958991848,211939],
 ![-4780748,103715931,4647648,-103715656,10725],
 ![-4823208,103718923,4604924,-103718472,17589],
 ![-3130516015,243955109359,3124742299,-243955108410,130013],
 ![-3133046399,243955153455,3122210795,-243955151674,243997],
 ![-4784645,103801665,4651545,-103801390,9075],
 ![-4827105,103804657,4608821,-103804206,14883],
 ![-1287500,18976100,1242500,-18975900,2200],
 ![-1289743,18976215,1240243,-18975995,2420],
 ![-1825,5412,801,-5348,192],
 ![-1944,5456,664,-5376,240],
 ![-18620275666,1954298408545,18604454791,-1954298407110,157850],
 ![-18619503968,1954298403015,18605226593,-1954298401720,142450],
 ![-10300694,254204475,10035069,-254204050,12750],
 ![-10269504,254202925,10066379,-254202600,9750]]
theorem A0witnessPre_exact (i:Fin 16)(j:Fin 5):
 (anchors i).L*A0witnessPre i j=s0 ((anchors i).c+(anchors i).L) ((anchors i).w+(anchors i).L) ((anchors i).r+(anchors i).L) j:=by
 fin_cases i <;> fin_cases j <;> decide
theorem map_s0 {T:Type*}[CommRing T](f:R→+*T)(c w r:R)(j:Fin 5):
 f (s0 c w r j)=s0 (f c) (f w) (f r) j:=by
 fin_cases j <;> simp [s0,map_ofNat]
theorem A0pre_eval_all_one (f:R→+*ℤ)(i:Fin 16)(c w r:R)(hc:f c=1)(hw:f w=1)(hr:f r=1)(j:Fin 5):
 f (A0pre i c w r j)=A0witnessPre i j:=by
 have h:=congrArg f (A0pre_source i c w r j)
 rw [map_mul,map_intCast,map_s0] at h
 simp only [map_add,map_mul,map_intCast,hc,hw,hr,mul_one] at h
 simp only [Int.cast_id] at h
 rw [←A0witnessPre_exact] at h
 exact mul_left_cancel₀ (anchors_checked i).1 h
theorem split0W_A0 (i:Fin 16)(c w r:R):split0W (A0 i c w r)=A0pre i c w r:=by funext j;fin_cases j <;> rfl
theorem s0_U_relation (c w r:R):s0 c w r 0+s0 c w r 2= -c^2*(s0 c w r 1+s0 c w r 3):=by simp [s0];ring
theorem A0pre_U_relation [IsDomain R][CharZero R](i:Fin 16)(c w r:R):
 let W:=A0pre i c w r
 let cc:=(anchors i).c+(anchors i).L*c
 W 0+W 2= -cc^2*(W 1+W 3):=by
 dsimp only
 let W:=A0pre i c w r
 let L:=((anchors i).L:R)
 let cc:=((anchors i).c:R)+L*c
 let ww:=((anchors i).w:R)+L*w
 let rr:=((anchors i).r:R)+L*r
 have h0:L*W 0=s0 cc ww rr 0:=A0pre_source i c w r 0
 have h1:L*W 1=s0 cc ww rr 1:=A0pre_source i c w r 1
 have h2:L*W 2=s0 cc ww rr 2:=A0pre_source i c w r 2
 have h3:L*W 3=s0 cc ww rr 3:=A0pre_source i c w r 3
 have hh:=s0_U_relation cc ww rr
 rw [←h0,←h1,←h2,←h3] at hh
 have hz:L*(W 0+W 2+cc^2*(W 1+W 3))=0:=by linear_combination hh
 have hL:L≠0:=by dsimp [L];exact_mod_cast (anchors_checked i).1
 change W 0+W 2= -cc^2*(W 1+W 3)
 have h:W 0+W 2+cc^2*(W 1+W 3)=0:=(mul_eq_zero.mp hz).resolve_left hL
 linear_combination h
def A0witness_c (i:Fin 16):ℤ:=(anchors i).c+(anchors i).L
def A0witness_V (i:Fin 16):ℤ:=sourceV (A0witnessPre i) 1
def A0witness_X (i:Fin 16):ℤ:=sourceX (A0witnessPre i) 1
def A0witness_Y (i:Fin 16):ℤ:=sourceY (A0witnessPre i) 1
def A0witness_B (i:Fin 16):ℤ:=sourceB (A0witnessPre i) 1
def A0witness_d (i:Fin 16):ℤ:=splitActualD4 (A0witness_c i) (A0witness_V i)
theorem A0witness_nonzero (i:Fin 16):
 A0witness_c i≠0 ∧ A0witness_V i≠0 ∧ splitG0 (A0witness_c i) (A0witness_V i) (A0witness_X i) (A0witness_Y i)≠0 ∧
 splitJ0 (A0witness_d i) 1≠0 ∧ splitR0 (A0witness_d i) 1 (A0witness_V i) (A0witness_B i)≠0 ∧
 A0witnessPre i 0+A0witnessPre i 2≠0 ∧ A0witnessPre i 2+A0witnessPre i 1≠0:=by
 fin_cases i <;> decide
#print axioms A0witnessPre_exact
#print axioms A0pre_eval_all_one
#print axioms A0pre_U_relation
#print axioms A0witness_nonzero
end AtlasD6SevenActual

