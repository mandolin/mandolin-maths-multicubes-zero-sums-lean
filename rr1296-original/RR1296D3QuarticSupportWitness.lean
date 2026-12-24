import RR1296D3FixedSupportAvoidance
namespace RR1296D3QuarticSupportWitness
open Multicubes Polynomial RR1296D3Bridge RR1296D3ActiveSupportConditions
variable {K : Type*} [Field K] [CharZero K]

private theorem bezout_pos_0 (u a : K) (hu : u^3=2)
    (hd : (1*a^3 + 2)=0) (hq : (2*u^2*a^3 + 1*u^2*a^2 + 1*u^2*a + 1*u^2 + 2*u*a^3 + 2*u*a^2 + 2*u*a + 2*a^4 + 4*a^2 + 2*a)=0) : False := by
  have H : (10210:K)=0 := by
    linear_combination (-1252*u^2*a^3 - 3226*u^2*a^2 - 4346*u^2*a - 1518*u^2 - 2816*u*a^3 - 4418*u*a^2 - 4458*u*a - 1294*u - 4768*a^3 - 5044*a^2 - 6504*a + 2798)*hd + (626*u^2*a^2 - 2179*u^2*a + 1294*u^2 + 1408*u*a^2 - 1427*u*a + 2307*u + 2384*a^2 - 1546*a + 3036)*hq + (-1252*u*a^5 + 3732*u*a^4 - 1035*u*a^3 + 259*u*a^2 + 885*u*a - 1294*u - 4068*a^5 + 4552*a^4 - 4077*a^3 - 518*a^2 - 3468*a - 2307)*hu
  norm_num at H

private theorem bezout_pos_1 (u a : K) (hu : u^3=2)
    (hd : (3*a^3 + 1)=0) (hq : (2*u^2*a^3 + 1*u^2*a^2 + 1*u^2*a + 1*u^2 + 2*u*a^3 + 2*u*a^2 + 2*u*a + 2*a^4 + 4*a^2 + 2*a)=0) : False := by
  have H : (20420:K)=0 := by
    linear_combination (13194*u^2*a^3 + 22464*u^2*a^2 + 34542*u^2*a + 12672*u^2 + 12942*u*a^3 + 29682*u*a^2 + 38646*u*a + 21456*u + 15996*a^3 + 45036*a^2 + 41418*a + 31688)*hd + (-19791*u^2*a^2 + 9711*u^2*a - 10728*u^2 - 19413*u*a^2 + 19053*u*a - 5634*u - 23994*a^2 + 10854*a - 12672)*hq + (39582*u*a^5 + 369*u*a^4 + 31536*u*a^3 + 20808*u*a^2 + 1017*u*a + 10728*u + 78408*a^5 + 1467*a^4 + 53244*a^3 + 8028*a^2 + 8037*a + 5634)*hu
  norm_num at H

private theorem bezout_pos_2 (u a : K) (hu : u^3=2)
    (hd : (1*a^6 + 8*a^3 + 1)=0) (hq : (2*u^2*a^3 + 1*u^2*a^2 + 1*u^2*a + 1*u^2 + 2*u*a^3 + 2*u*a^2 + 2*u*a + 2*a^4 + 4*a^2 + 2*a)=0) : False := by
  have H : (3298833644:K)=0 := by
    linear_combination (8309523580*u^2*a^3 + 18643020778*u^2*a^2 + 23854351154*u^2*a + 12921311622*u^2 + 9951381716*u*a^3 + 24156988586*u*a^2 + 29118706218*u*a + 16900044322*u + 12698672348*a^3 + 30467349256*a^2 + 36927626112*a + 21163960398)*hd + (-4154761790*u^2*a^5 + 2003516643*u^2*a^4 - 1074889181*u^2*a^3 - 32708815616*u^2*a^2 + 15744544051*u^2*a - 8450022161*u^2 - 4975690858*u*a^5 + 2580365461*u*a^4 - 1138137383*u*a^3 - 39169769596*u*a^2 + 20290106265*u*a - 8932563377*u - 6349336174*a^5 + 3027230668*a^4 - 1647690478*a^3 - 49957925934*a^2 + 23832131544*a - 12921311622)*hq + (8309523580*u*a^8 + 147728504*u*a^7 + 4301023509*u*a^6 + 68643765560*u*a^5 + 291100052*u*a^4 + 34939205068*u*a^3 + 25414293726*u*a^2 - 7294521890*u*a + 8450022161*u + 18260905296*a^8 + 4117450230*a^7 + 11123868819*a^6 + 145433378280*a^5 + 33225650480*a^4 + 88711514920*a^3 + 13223182928*a^2 + 5542501434*a + 8932563377)*hu
  norm_num at H

private theorem bezout_pos_3 (u a : K) (hu : u^3=2)
    (hd : (7*a^6 - 3)=0) (hq : (2*u^2*a^3 + 1*u^2*a^2 + 1*u^2*a + 1*u^2 + 2*u*a^3 + 2*u*a^2 + 2*u*a + 2*a^4 + 4*a^2 + 2*a)=0) : False := by
  have H : (376504720:K)=0 := by
    linear_combination (-33982032*u^2*a^3 - 126982646*u^2*a^2 - 141951936*u^2*a - 60471278*u^2 - 96105156*u*a^3 - 113104068*u*a^2 - 225004388*u*a - 105513114*u - 71599668*a^3 - 218874824*a^2 - 186339804*a - 131566812)*hd + (118937112*u^2*a^5 - 142527623*u^2*a^4 + 34447343*u^2*a^3 - 140886074*u^2*a^2 + 11274781*u^2*a - 158269671*u^2 + 336368046*u*a^5 - 92608824*u*a^4 + 174846994*u*a^3 + 19768658*u*a^2 + 227541328*u*a - 9097858*u + 250598838*a^5 - 144548432*a^4 + 47022262*a^3 - 116185006*a^2 + 90293084*a - 181413834)*hq + (-237874224*u*a^8 + 166118134*u*a^7 - 45304175*u*a^6 + 270915316*u*a^5 + 226416792*u*a^4 + 411703292*u*a^3 + 287880964*u*a^2 + 146994890*u*a + 158269671*u - 910610316*a^8 - 103969376*a^7 - 615166874*a^6 + 39789176*a^5 - 366761584*a^4 + 171800664*a^3 + 55777652*a^2 + 98095872*a + 9097858)*hu
  norm_num at H

private theorem bezout_neg_0 (u a : K) (hu : u^3=2)
    (hd : (1*a^3 + 2)=0) (hq : (-2*u^2*a^3 + 1*u^2*a^2 - 1*u^2*a + 1*u^2 - 2*u*a^3 + 2*u*a^2 - 2*u*a + 2*a^4 + 4*a^2 - 2*a)=0) : False := by
  have H : (2122:K)=0 := by
    linear_combination (1740*u^2*a^3 - 4294*u^2*a^2 + 3750*u^2*a - 1042*u^2 + 2160*u*a^3 - 5550*u*a^2 + 4582*u*a - 1074*u + 2096*a^3 - 7036*a^2 + 5688*a - 382)*hd + (-870*u^2*a^2 + 19*u^2*a + 1074*u^2 - 1080*u*a^2 - 13*u*a + 1443*u - 1048*a^2 - 382*a + 2084)*hq + (-1740*u*a^5 + 908*u*a^4 + 1259*u*a^3 - 185*u*a^2 + 1055*u*a - 1074*u - 3900*a^5 + 2832*a^4 + 2189*a^3 - 2486*a^2 + 3604*a - 1443)*hu
  norm_num at H

private theorem bezout_neg_1 (u a : K) (hu : u^3=2)
    (hd : (3*a^3 + 1)=0) (hq : (-2*u^2*a^3 + 1*u^2*a^2 - 1*u^2*a + 1*u^2 - 2*u*a^3 + 2*u*a^2 - 2*u*a + 2*a^4 + 4*a^2 - 2*a)=0) : False := by
  have H : (368996:K)=0 := by
    linear_combination (-17730*u^2*a^3 + 206226*u^2*a^2 - 206100*u^2*a + 155448*u^2 - 186930*u*a^3 + 142920*u*a^2 - 386028*u*a + 147006*u - 51864*a^3 + 360504*a^2 - 268542*a + 199418)*hd + (26595*u^2*a^2 + 48852*u^2*a - 73503*u^2 + 280395*u*a^2 - 83394*u*a + 84789*u + 77796*a^2 + 73224*a - 155448)*hq + (53190*u*a^5 + 71109*u*a^4 - 169263*u*a^3 + 95760*u*a^2 - 122355*u*a + 73503*u + 613980*a^5 - 402669*a^4 + 341847*a^3 - 203868*a^2 + 21177*a - 84789)*hu
  norm_num at H

private theorem bezout_neg_2 (u a : K) (hu : u^3=2)
    (hd : (1*a^6 + 8*a^3 + 1)=0) (hq : (-2*u^2*a^3 + 1*u^2*a^2 - 1*u^2*a + 1*u^2 - 2*u*a^3 + 2*u*a^2 - 2*u*a + 2*a^4 + 4*a^2 - 2*a)=0) : False := by
  have H : (86239064596:K)=0 := by
    linear_combination (-7267139908*u^2*a^3 + 36361789062*u^2*a^2 - 34669613246*u^2*a + 26481526634*u^2 - 24859484972*u*a^3 + 29941940774*u*a^2 - 61324088678*u*a + 23583168910*u - 15896657860*a^3 + 55172120184*a^2 - 54306316320*a + 35068832642)*hd + (3633569954*u^2*a^5 + 2197176885*u^2*a^4 - 1551176997*u^2*a^3 + 28554686224*u^2*a^2 + 17974049227*u^2*a - 11791584455*u^2 + 12429742486*u*a^5 + 244498451*u*a^4 + 3155579041*u*a^3 + 97771872812*u*a^2 + 2673578593*u*a + 25585115977*u + 7948328930*a^5 + 4540564788*a^4 - 3557031422*a^3 + 63186248734*a^2 + 35775149656*a - 26481526634)*hq + (7267139908*u*a^8 + 760783816*u*a^7 - 1665960925*u*a^6 + 57224156376*u*a^5 + 3645058348*u*a^4 - 11451354916*u*a^3 + 1210947458*u*a^2 - 29765633682*u*a + 11791584455*u + 32126624880*a^8 - 14813531722*a^7 + 18266834261*a^6 + 244809002760*a^5 - 113777263024*a^4 + 140691052216*a^3 - 61152142832*a^2 - 671631526*a - 25585115977)*hu
  norm_num at H

private theorem bezout_neg_3 (u a : K) (hu : u^3=2)
    (hd : (7*a^6 - 3)=0) (hq : (-2*u^2*a^3 + 1*u^2*a^2 - 1*u^2*a + 1*u^2 - 2*u*a^3 + 2*u*a^2 - 2*u*a + 2*a^4 + 4*a^2 - 2*a)=0) : False := by
  have H : (376504720:K)=0 := by
    linear_combination (33982032*u^2*a^3 - 126982646*u^2*a^2 + 141951936*u^2*a - 60471278*u^2 + 96105156*u*a^3 - 113104068*u*a^2 + 225004388*u*a - 105513114*u + 71599668*a^3 - 218874824*a^2 + 186339804*a - 131566812)*hd + (-118937112*u^2*a^5 - 142527623*u^2*a^4 - 34447343*u^2*a^3 - 140886074*u^2*a^2 - 11274781*u^2*a - 158269671*u^2 - 336368046*u*a^5 - 92608824*u*a^4 - 174846994*u*a^3 + 19768658*u*a^2 - 227541328*u*a - 9097858*u - 250598838*a^5 - 144548432*a^4 - 47022262*a^3 - 116185006*a^2 - 90293084*a - 181413834)*hq + (-237874224*u*a^8 - 166118134*u*a^7 - 45304175*u*a^6 - 270915316*u*a^5 + 226416792*u*a^4 - 411703292*u*a^3 + 287880964*u*a^2 - 146994890*u*a + 158269671*u - 910610316*a^8 + 103969376*a^7 - 615166874*a^6 - 39789176*a^5 - 366761584*a^4 - 171800664*a^3 + 55777652*a^2 - 98095872*a + 9097858)*hu
  norm_num at H

theorem independent_active_avoids_actual_quartics (u a : K) (hu : u^3=2)
    (g : Fin 4) (q : Nat) (hq : q=6 ∨ q=7)
    (ha : (rrVariableDivisor (![2,3,4,5]:Fin 4→K) g).eval a=0) :
    (quarticD u q).eval a ≠ 0 := by
  intro hq0
  rw [actual_root_equations] at ha
  rcases hq with rfl|rfl
  · have he : (2*a^4+2*(u+u^2)*a^3+(4+2*u+u^2)*a^2+(2+2*u+u^2)*a+u^2)=0 := by
      simp [quarticD] at hq0
      linear_combination 2*hq0
    fin_cases g <;> simp [delta] at ha
    · exact bezout_pos_0 u a hu (by linear_combination ha) (by linear_combination he)
    · exact bezout_pos_1 u a hu (by linear_combination 3*ha) (by linear_combination he)
    · exact bezout_pos_2 u a hu (by linear_combination ha) (by linear_combination he)
    · exact bezout_pos_3 u a hu (by linear_combination 7*ha) (by linear_combination he)
  · have he : (2*a^4-2*(u+u^2)*a^3+(4+2*u+u^2)*a^2-(2+2*u+u^2)*a+u^2)=0 := by
      simp [quarticD] at hq0
      linear_combination 2*hq0
    fin_cases g <;> simp [delta] at ha
    · exact bezout_neg_0 u a hu (by linear_combination ha) (by linear_combination he)
    · exact bezout_neg_1 u a hu (by linear_combination 3*ha) (by linear_combination he)
    · exact bezout_neg_2 u a hu (by linear_combination ha) (by linear_combination he)
    · exact bezout_neg_3 u a hu (by linear_combination 7*ha) (by linear_combination he)

#print axioms independent_active_avoids_actual_quartics
end RR1296D3QuarticSupportWitness