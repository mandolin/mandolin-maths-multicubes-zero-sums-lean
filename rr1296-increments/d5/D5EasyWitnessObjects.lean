import D5ListDenseCore
namespace D5ActualSparse
open D5Sparse D5InitialDegree
def E1_0_0 : List Sample := [(-2,-2,-2,u0,250047607541),
(-2,-2,-2,v0,21762052515),
(-2,-2,-1,u0,-903168815602),
(-2,-2,-1,v0,-114772058730),
(-2,-2,0,u0,1158071713029),
(-2,-2,0,v0,62193875625),
(-2,-2,1,u0,-691885896170),
(-2,-2,1,v0,32377784670),
(-2,-2,2,u0,177525247522),
(-2,-1,-2,u0,-167906459520),
(-2,-1,-2,v0,-4653936000),
(-2,-1,-1,u0,210679004160),
(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 0) 2)),-11620195614720)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem E1_0_0_verified : isZero (sumRows E1_0_0)=true := by decide
def E1_0_1 : List Sample := [(-2,-2,-2,u0,-195133089881),
(-2,-2,-2,v0,26451302409),
(-2,-2,-1,u0,699052516234),
(-2,-2,-1,v0,-87770769534),
(-2,-2,0,u0,-914543781921),
(-2,-2,0,v0,70077061467),
(-2,-2,1,u0,547266248354),
(-2,-2,1,v0,-4072632102),
(-2,-2,2,u0,-137973722866),
(-2,-1,-2,u0,116869772160),
(-2,-1,-2,v0,-13961808000),
(-2,-1,-1,u0,-123045143040),
(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 1) 2)),-46480782458880)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem E1_0_1_verified : isZero (sumRows E1_0_1)=true := by decide
def E1_0_2 : List Sample := [(-2,-2,-2,u0,822630991463),
(-2,-2,-2,v0,-181959535863),
(-2,-2,-1,u0,-2929194508150),
(-2,-2,-1,v0,876710467458),
(-2,-2,0,u0,3857525890911),
(-2,-2,0,v0,-511176332709),
(-2,-2,1,u0,-2388717451358),
(-2,-2,1,v0,-201099828006),
(-2,-2,2,u0,602887328974),
(-2,-1,-2,u0,-562421681280),
(-2,-1,-2,v0,52227504000),
(-2,-1,-1,u0,713041436160),
(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 2) 2)),-46480782458880)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem E1_0_2_verified : isZero (sumRows E1_0_2)=true := by decide
def E1_0_3 : List Sample := [(-2,-2,-2,u0,50867396539),
(-2,-2,-2,v0,-1801579563),
(-2,-2,-1,u0,-182486769662),
(-2,-2,-1,v0,8680301658),
(-2,-2,0,u0,236712705075),
(-2,-2,0,v0,-5061151809),
(-2,-2,1,u0,-143596027078),
(-2,-2,1,v0,-1991087406),
(-2,-2,2,u0,36559533206),
(-2,-1,-2,u0,-34469988480),
(-2,-1,-2,v0,517104000),
(-2,-1,-1,u0,43380264960),
(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 3) 2)),-1660027944960)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem E1_0_3_verified : isZero (sumRows E1_0_3)=true := by decide
def E1_0_4 : List Sample := [(-2,-2,-2,u0,1),
(-2,-2,-1,u0,-8),
(-2,-2,1,u0,8),
(-2,-2,2,u0,-1),
(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 4) 2)),-98496)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem E1_0_4_verified : isZero (sumRows E1_0_4)=true := by decide

def E1_1_0 : List Sample := [(-1,-2,-3,u0,219800954356931343385728781),
(-1,-2,-3,v0,-120117939248321748443778716),
(1,-3,1,u0,-334168615261177781335521480),
(1,-3,1,v0,915760352841576966311512176),
(1,-1,-2,u0,-441149106539828542863896280),
(1,-1,-2,v0,-296319717317261189340741168),
(3,2,-3,u0,-660777612340284371045484),
(3,2,-3,v0,-784875187178805142311045),
(-3,2,3,u0,838712441568553766480385),
(-3,2,3,v0,1997799411416426776804821),
(-2,1,2,u0,-199898204875598340158241600),
(-2,1,2,v0,-195331621376159650315037160),
(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 0) 2)),-161389732682660205092434055424)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem E1_1_0_verified : isZero (sumRows E1_1_0)=true := by decide
def E1_1_1 : List Sample := [(-1,-2,-3,u0,147482999657465454465384965),
(-1,-2,-3,v0,-53604639026527045717472381),
(1,-3,1,u0,-103923682695704917947317640),
(1,-3,1,v0,586168242624892235235441864),
(1,-1,-2,u0,-557347567499857287542868248),
(1,-1,-2,v0,-376878431729971570864700072),
(3,2,-3,u0,-311642043357663258653196),
(3,2,-3,v0,-378088223798821002459510),
(-3,2,3,u0,486453064135152004747353),
(-3,2,3,v0,938426333696776220301201),
(-2,1,2,u0,-137582709008743081424439616),
(-2,1,2,v0,-126236437459756729900742416),
(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 1) 2)),-322779465365320410184868110848)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem E1_1_1_verified : isZero (sumRows E1_1_1)=true := by decide
def E1_1_2 : List Sample := [(-1,-2,-3,u0,174875407094835175971128873),
(-1,-2,-3,v0,-33260706745411020422006429),
(1,-3,1,u0,-45531720150473287439392488),
(1,-3,1,v0,683343252578925344621255880),
(1,-1,-2,u0,-868727189067189866128624952),
(1,-1,-2,v0,-718319736293912868900289448),
(3,2,-3,u0,-570137393468037771154758),
(3,2,-3,v0,-645199406445081684835716),
(-3,2,3,u0,955663322851963854883335),
(-3,2,3,v0,1466730412037917031769855),
(-2,1,2,u0,-158483176181964958413729136),
(-2,1,2,v0,-146600058188247408950285920),
(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 2) 2)),-322779465365320410184868110848)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem E1_1_2_verified : isZero (sumRows E1_1_2)=true := by decide
def E1_1_3 : List Sample := [(-1,-2,-3,u0,173913550012433474596172953),
(-1,-2,-3,v0,-112601157453074401535555450),
(1,-3,1,u0,-312831642569945509482650136),
(1,-3,1,v0,748132794900426254129555472),
(1,-1,-2,u0,-224308655547280788265451208),
(1,-1,-2,v0,-106603034064834680802665424),
(3,2,-3,u0,-433011819817791777565317),
(3,2,-3,v0,-561536712524380942323576),
(-3,2,3,u0,480262912194705280520754),
(-3,2,3,v0,1495378149116383121199246),
(-2,1,2,u0,-160217359316193270125883240),
(-2,1,2,v0,-159731623436851738414441152),
(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 3) 2)),-161389732682660205092434055424)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem E1_1_3_verified : isZero (sumRows E1_1_3)=true := by decide
def E1_1_4 : List Sample := [(-1,-2,-3,u0,-56435258504173977969405837),
(-1,-2,-3,v0,6962783484222099185045285),
(1,-3,1,u0,84723104787509322455320440),
(1,-3,1,v0,-155230349319429604433945928),
(1,-1,-2,u0,115606990905924739119167976),
(1,-1,-2,v0,168465504914539636072480296),
(3,2,-3,u0,168479673254716550996430),
(3,2,-3,v0,147692462509437832691964),
(-3,2,3,u0,-214661591179829111179071),
(-3,2,3,v0,-334046147179703163611679),
(-2,1,2,u0,51356021302919801113951872),
(-2,1,2,v0,33308094538617393260746848),
(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 4) 2)),-161389732682660205092434055424)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem E1_1_4_verified : isZero (sumRows E1_1_4)=true := by decide

def polar_0_0 : List Sample := [(-2,-2,-2,d0,-2292),
(-2,-2,-1,d0,11361),
(-2,-2,0,d0,-6488),
(-2,-2,1,d0,-2853),
(-2,-1,-2,d0,660),
(0,0,0,(E.pi 0),(-873216))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polar_0_0_verified : isZero (sumRows polar_0_0)=true := by decide
def polar_0_1 : List Sample := [(-2,-2,-2,d0,380247),
(-2,-2,-1,d0,-2199282),
(-2,-2,0,d0,1112261),
(-2,-2,1,d0,745494),
(-2,-1,-2,d0,-67200),
(0,0,0,(E.pi 1),(-279429120))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polar_0_1_verified : isZero (sumRows polar_0_1)=true := by decide
def polar_0_2 : List Sample := [(-2,-2,-2,d0,-151803),
(-2,-2,-1,d0,760362),
(-2,-2,0,d0,-428209),
(-2,-2,1,d0,-191166),
(-2,-1,-2,d0,38016),
(0,0,0,(E.pi 2),(-55885824))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polar_0_2_verified : isZero (sumRows polar_0_2)=true := by decide
def polar_0_3 : List Sample := [(-2,-2,-2,d0,45045),
(-2,-2,-1,d0,-223638),
(-2,-2,0,d0,127583),
(-2,-2,1,d0,55554),
(-2,-1,-2,d0,-12096),
(0,0,0,(E.pi 3),(-13971456))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polar_0_3_verified : isZero (sumRows polar_0_3)=true := by decide
def polar_0_4 : List Sample := [(-2,-2,-2,d0,-1),
(-2,-2,-1,d0,36),
(-2,-2,0,d0,-63),
(-2,-2,1,d0,28),
(0,0,0,(E.pi 4),(-138240))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polar_0_4_verified : isZero (sumRows polar_0_4)=true := by decide

def polar_1_0 : List Sample := [(-2,-2,-2,q0,-553),
(-2,-2,-1,q0,650),
(-2,-2,0,q0,-217),
(-2,-1,-2,q0,168),
(-1,-2,-2,q0,288),
(0,0,0,(E.pow (E.pi 0) 2),(-5184))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polar_1_0_verified : isZero (sumRows polar_1_0)=true := by decide
def polar_1_1 : List Sample := [(-2,-2,-2,q0,-169),
(-2,-2,-1,q0,242),
(-2,-2,0,q0,-121),
(-2,-1,-2,q0,78),
(-1,-2,-2,q0,18),
(0,0,0,(E.pow (E.pi 1) 2),(-1296))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polar_1_1_verified : isZero (sumRows polar_1_1)=true := by decide
def polar_1_2 : List Sample := [(-2,-2,-2,q0,679),
(-2,-2,-1,q0,-1118),
(-2,-2,0,q0,559),
(-2,-1,-2,q0,-276),
(-1,-2,-2,q0,36),
(0,0,0,(E.pow (E.pi 2) 2),(-2592))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polar_1_2_verified : isZero (sumRows polar_1_2)=true := by decide
def polar_1_3 : List Sample := [(-2,-2,-2,q0,143),
(-2,-2,-1,q0,-292),
(-2,-2,0,q0,173),
(-2,-1,-2,q0,-66),
(-1,-2,-2,q0,72),
(0,0,0,(E.pow (E.pi 3) 2),(-1296))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polar_1_3_verified : isZero (sumRows polar_1_3)=true := by decide
def polar_1_4 : List Sample := [(-2,-2,-2,q0,1),
(-2,-2,-1,q0,-8),
(-2,-2,0,q0,7),
(0,0,0,(E.pow (E.pi 4) 2),(-288))]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem polar_1_4_verified : isZero (sumRows polar_1_4)=true := by decide
end D5ActualSparse
deriving instance DecidableEq for D5InitialDegree.E
namespace D5ActualWitnessEasy
open D5InitialDegree D5InitialSeed D5ActualSparse
variable {K:Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem E1_0_0_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈bad1,D5InitialDegree.eval P c r w e=0) :
    ((-11620195614720:Int):K)*P.x1^2=0 := by
  let rs := E1_0_0.take 12
  have hsplit:E1_0_0=rs++[(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 0) 2)),(-11620195614720))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈bad1 := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈bad1))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.mul (E.lit 1) (E.pow (E.pi 0) 2)) (-11620195614720) (by rw [←hsplit]; exact E1_0_0_verified) (actual_bad_vanish P rs bad1 hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms E1_0_0_field
theorem E1_0_1_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈bad1,D5InitialDegree.eval P c r w e=0) :
    ((-46480782458880:Int):K)*P.x2^2=0 := by
  let rs := E1_0_1.take 12
  have hsplit:E1_0_1=rs++[(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 1) 2)),(-46480782458880))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈bad1 := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈bad1))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.mul (E.lit 1) (E.pow (E.pi 1) 2)) (-46480782458880) (by rw [←hsplit]; exact E1_0_1_verified) (actual_bad_vanish P rs bad1 hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms E1_0_1_field
theorem E1_0_2_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈bad1,D5InitialDegree.eval P c r w e=0) :
    ((-46480782458880:Int):K)*P.x3^2=0 := by
  let rs := E1_0_2.take 12
  have hsplit:E1_0_2=rs++[(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 2) 2)),(-46480782458880))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈bad1 := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈bad1))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.mul (E.lit 1) (E.pow (E.pi 2) 2)) (-46480782458880) (by rw [←hsplit]; exact E1_0_2_verified) (actual_bad_vanish P rs bad1 hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms E1_0_2_field
theorem E1_0_3_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈bad1,D5InitialDegree.eval P c r w e=0) :
    ((-1660027944960:Int):K)*P.x4^2=0 := by
  let rs := E1_0_3.take 12
  have hsplit:E1_0_3=rs++[(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 3) 2)),(-1660027944960))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈bad1 := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈bad1))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.mul (E.lit 1) (E.pow (E.pi 3) 2)) (-1660027944960) (by rw [←hsplit]; exact E1_0_3_verified) (actual_bad_vanish P rs bad1 hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms E1_0_3_field
theorem E1_0_4_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈bad1,D5InitialDegree.eval P c r w e=0) :
    ((-98496:Int):K)*P.x5^2=0 := by
  let rs := E1_0_4.take 4
  have hsplit:E1_0_4=rs++[(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 4) 2)),(-98496))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈bad1 := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈bad1))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.mul (E.lit 1) (E.pow (E.pi 4) 2)) (-98496) (by rw [←hsplit]; exact E1_0_4_verified) (actual_bad_vanish P rs bad1 hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms E1_0_4_field
theorem E1_1_0_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈bad1,D5InitialDegree.eval P c r w e=0) :
    ((-161389732682660205092434055424:Int):K)*P.x1^2=0 := by
  let rs := E1_1_0.take 12
  have hsplit:E1_1_0=rs++[(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 0) 2)),(-161389732682660205092434055424))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈bad1 := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈bad1))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.mul (E.lit 1) (E.pow (E.pi 0) 2)) (-161389732682660205092434055424) (by rw [←hsplit]; exact E1_1_0_verified) (actual_bad_vanish P rs bad1 hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms E1_1_0_field
theorem E1_1_1_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈bad1,D5InitialDegree.eval P c r w e=0) :
    ((-322779465365320410184868110848:Int):K)*P.x2^2=0 := by
  let rs := E1_1_1.take 12
  have hsplit:E1_1_1=rs++[(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 1) 2)),(-322779465365320410184868110848))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈bad1 := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈bad1))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.mul (E.lit 1) (E.pow (E.pi 1) 2)) (-322779465365320410184868110848) (by rw [←hsplit]; exact E1_1_1_verified) (actual_bad_vanish P rs bad1 hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms E1_1_1_field
theorem E1_1_2_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈bad1,D5InitialDegree.eval P c r w e=0) :
    ((-322779465365320410184868110848:Int):K)*P.x3^2=0 := by
  let rs := E1_1_2.take 12
  have hsplit:E1_1_2=rs++[(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 2) 2)),(-322779465365320410184868110848))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈bad1 := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈bad1))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.mul (E.lit 1) (E.pow (E.pi 2) 2)) (-322779465365320410184868110848) (by rw [←hsplit]; exact E1_1_2_verified) (actual_bad_vanish P rs bad1 hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms E1_1_2_field
theorem E1_1_3_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈bad1,D5InitialDegree.eval P c r w e=0) :
    ((-161389732682660205092434055424:Int):K)*P.x4^2=0 := by
  let rs := E1_1_3.take 12
  have hsplit:E1_1_3=rs++[(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 3) 2)),(-161389732682660205092434055424))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈bad1 := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈bad1))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.mul (E.lit 1) (E.pow (E.pi 3) 2)) (-161389732682660205092434055424) (by rw [←hsplit]; exact E1_1_3_verified) (actual_bad_vanish P rs bad1 hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms E1_1_3_field
theorem E1_1_4_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈bad1,D5InitialDegree.eval P c r w e=0) :
    ((-161389732682660205092434055424:Int):K)*P.x5^2=0 := by
  let rs := E1_1_4.take 12
  have hsplit:E1_1_4=rs++[(0,0,0,(E.mul (E.lit 1) (E.pow (E.pi 4) 2)),(-161389732682660205092434055424))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈bad1 := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈bad1))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.mul (E.lit 1) (E.pow (E.pi 4) 2)) (-161389732682660205092434055424) (by rw [←hsplit]; exact E1_1_4_verified) (actual_bad_vanish P rs bad1 hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms E1_1_4_field
theorem polar_0_0_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈[d0],D5InitialDegree.eval P c r w e=0) :
    ((-873216:Int):K)*P.x1=0 := by
  let rs := polar_0_0.take 5
  have hsplit:polar_0_0=rs++[(0,0,0,(E.pi 0),(-873216))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈[d0] := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈[d0]))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.pi 0) (-873216) (by rw [←hsplit]; exact polar_0_0_verified) (actual_bad_vanish P rs [d0] hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms polar_0_0_field
theorem polar_0_1_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈[d0],D5InitialDegree.eval P c r w e=0) :
    ((-279429120:Int):K)*P.x2=0 := by
  let rs := polar_0_1.take 5
  have hsplit:polar_0_1=rs++[(0,0,0,(E.pi 1),(-279429120))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈[d0] := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈[d0]))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.pi 1) (-279429120) (by rw [←hsplit]; exact polar_0_1_verified) (actual_bad_vanish P rs [d0] hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms polar_0_1_field
theorem polar_0_2_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈[d0],D5InitialDegree.eval P c r w e=0) :
    ((-55885824:Int):K)*P.x3=0 := by
  let rs := polar_0_2.take 5
  have hsplit:polar_0_2=rs++[(0,0,0,(E.pi 2),(-55885824))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈[d0] := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈[d0]))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.pi 2) (-55885824) (by rw [←hsplit]; exact polar_0_2_verified) (actual_bad_vanish P rs [d0] hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms polar_0_2_field
theorem polar_0_3_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈[d0],D5InitialDegree.eval P c r w e=0) :
    ((-13971456:Int):K)*P.x4=0 := by
  let rs := polar_0_3.take 5
  have hsplit:polar_0_3=rs++[(0,0,0,(E.pi 3),(-13971456))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈[d0] := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈[d0]))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.pi 3) (-13971456) (by rw [←hsplit]; exact polar_0_3_verified) (actual_bad_vanish P rs [d0] hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms polar_0_3_field
theorem polar_0_4_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈[d0],D5InitialDegree.eval P c r w e=0) :
    ((-138240:Int):K)*P.x5=0 := by
  let rs := polar_0_4.take 4
  have hsplit:polar_0_4=rs++[(0,0,0,(E.pi 4),(-138240))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈[d0] := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈[d0]))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.pi 4) (-138240) (by rw [←hsplit]; exact polar_0_4_verified) (actual_bad_vanish P rs [d0] hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms polar_0_4_field
theorem polar_1_0_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈[q0],D5InitialDegree.eval P c r w e=0) :
    ((-5184:Int):K)*P.x1^2=0 := by
  let rs := polar_1_0.take 5
  have hsplit:polar_1_0=rs++[(0,0,0,(E.pow (E.pi 0) 2),(-5184))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈[q0] := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈[q0]))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.pow (E.pi 0) 2) (-5184) (by rw [←hsplit]; exact polar_1_0_verified) (actual_bad_vanish P rs [q0] hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms polar_1_0_field
theorem polar_1_1_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈[q0],D5InitialDegree.eval P c r w e=0) :
    ((-1296:Int):K)*P.x2^2=0 := by
  let rs := polar_1_1.take 5
  have hsplit:polar_1_1=rs++[(0,0,0,(E.pow (E.pi 1) 2),(-1296))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈[q0] := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈[q0]))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.pow (E.pi 1) 2) (-1296) (by rw [←hsplit]; exact polar_1_1_verified) (actual_bad_vanish P rs [q0] hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms polar_1_1_field
theorem polar_1_2_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈[q0],D5InitialDegree.eval P c r w e=0) :
    ((-2592:Int):K)*P.x3^2=0 := by
  let rs := polar_1_2.take 5
  have hsplit:polar_1_2=rs++[(0,0,0,(E.pow (E.pi 2) 2),(-2592))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈[q0] := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈[q0]))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.pow (E.pi 2) 2) (-2592) (by rw [←hsplit]; exact polar_1_2_verified) (actual_bad_vanish P rs [q0] hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms polar_1_2_field
theorem polar_1_3_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈[q0],D5InitialDegree.eval P c r w e=0) :
    ((-1296:Int):K)*P.x4^2=0 := by
  let rs := polar_1_3.take 5
  have hsplit:polar_1_3=rs++[(0,0,0,(E.pow (E.pi 3) 2),(-1296))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈[q0] := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈[q0]))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.pow (E.pi 3) 2) (-1296) (by rw [←hsplit]; exact polar_1_3_verified) (actual_bad_vanish P rs [q0] hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms polar_1_3_field
theorem polar_1_4_field (P:Five (K:=K)) (h:∀c r w:K,∀e∈[q0],D5InitialDegree.eval P c r w e=0) :
    ((-288:Int):K)*P.x5^2=0 := by
  let rs := polar_1_4.take 3
  have hsplit:polar_1_4=rs++[(0,0,0,(E.pow (E.pi 4) 2),(-288))] := by rfl
  have hmem:∀t∈rs,t.2.2.2.1∈[q0] := by
    intro t ht
    have H:rs.all (fun t=>decide (t.2.2.2.1∈[q0]))=true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp H) t ht)
  have H:=check_single P rs (E.pow (E.pi 4) 2) (-288) (by rw [←hsplit]; exact polar_1_4_verified) (actual_bad_vanish P rs [q0] hmem h)
  simpa [D5InitialDegree.eval,coeff] using H
#print axioms polar_1_4_field
end D5ActualWitnessEasy
