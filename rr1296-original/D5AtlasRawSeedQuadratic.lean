import D5AtlasRawSeedInvolution
namespace D5AtlasRawSeedQuadratic
open D5AtlasRawAxes D5AtlasRawInitialActual
variable {K:Type*}[Field K][CharZero K]
def qform (z:Fin 15→K)(x:Fin 5→K):K:=z 0*x 0*x 0+z 1*x 0*x 1+z 2*x 0*x 2+z 3*x 0*x 3+z 4*x 0*x 4+z 5*x 1*x 1+z 6*x 1*x 2+z 7*x 1*x 3+z 8*x 1*x 4+z 9*x 2*x 2+z 10*x 2*x 3+z 11*x 2*x 4+z 12*x 3*x 3+z 13*x 3*x 4+z 14*x 4*x 4
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem quad_test (z:Fin 15→K)(H:∀ c r w:K,qform z (Sraw c r w)=0):∀ i,z i=0:=by
  have h0:=H (1) (1) (0)
  have h1:=H (1) (1) (1)
  have h2:=H (1) (1) (-1)
  have h3:=H (1) (1) (2)
  have h4:=H (1) (1) (-2)
  have h5:=H (1) (-1) (0)
  have h6:=H (1) (-1) (1)
  have h7:=H (1) (-1) (-1)
  have h8:=H (1) (-1) (2)
  have h9:=H (1) (2) (0)
  have h10:=H (2) (1) (0)
  have h11:=H (2) (1) (1)
  have h12:=H (2) (1) (2)
  have h13:=H (2) (-1) (0)
  have h14:=H (3) (1) (0)
  simp [qform,Sraw] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  intro i
  fin_cases i
  · apply (mul_eq_zero.mp (show (537477120:K)*z 0=0 from by
      linear_combination (-2357120022:K)*h0 + (1355681070:K)*h1 + (1752728190:K)*h2 + (-19200759:K)*h3 + (-185629599:K)*h4 + (2491461308:K)*h5 + (-1529024274:K)*h6 + (-1297157154:K)*h7 + (148028280:K)*h8 + (-89902880:K)*h9 + (-8503488:K)*h10 + (13754880:K)*h11 + (-6877440:K)*h12 + (1563840:K)*h13 + (10368:K)*h14)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (537477120:K)*z 1=0 from by
      linear_combination (-10496824014:K)*h0 + (6088790790:K)*h1 + (7837428630:K)*h2 + (-89035203:K)*h3 + (-831185163:K)*h4 + (11168489836:K)*h5 + (-6885196218:K)*h6 + (-5810878218:K)*h7 + (669327960:K)*h8 + (-412224160:K)*h9 + (-35519040:K)*h10 + (56643840:K)*h11 + (-28321920:K)*h12 + (6575040:K)*h13 + (51840:K)*h14)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (268738560:K)*z 2=0 from by
      linear_combination (-2023737414:K)*h0 + (1179470430:K)*h1 + (1513652910:K)*h2 + (-17690703:K)*h3 + (-160670583:K)*h4 + (2160716636:K)*h5 + (-1335232098:K)*h6 + (-1123340658:K)*h7 + (130057080:K)*h8 + (-80767520:K)*h9 + (-6481728:K)*h10 + (10333440:K)*h11 + (-5166720:K)*h12 + (1252800:K)*h13 + (10368:K)*h14)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (537477120:K)*z 3=0 from by
      linear_combination (-10191492462:K)*h0 + (5928514470:K)*h1 + (7621303350:K)*h2 + (-87334419:K)*h3 + (-808817499:K)*h4 + (10868881708:K)*h5 + (-6710192154:K)*h6 + (-5653637994:K)*h7 + (653188440:K)*h8 + (-404597920:K)*h9 + (-33652800:K)*h10 + (53533440:K)*h11 + (-26766720:K)*h12 + (6264000:K)*h13 + (51840:K)*h14)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (5598720:K)*z 4=0 from by
      linear_combination (-114042:K)*h0 + (109440:K)*h1 + (24240:K)*h2 + (-10839:K)*h3 + (-2079:K)*h4 + (106048:K)*h5 + (-98964:K)*h6 + (-20964:K)*h7 + (11640:K)*h8 + (-1120:K)*h9 + (3780:K)*h10 + (-4320:K)*h11 + (540:K)*h12)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (134369280:K)*z 5=0 from by
      linear_combination (-2035427550:K)*h0 + (1184152230:K)*h1 + (1521816630:K)*h2 + (-17557755:K)*h3 + (-161371395:K)*h4 + (2171107820:K)*h5 + (-1339987770:K)*h6 + (-1129141770:K)*h7 + (130441560:K)*h8 + (-80658080:K)*h9 + (-6753888:K)*h10 + (10722240:K)*h11 + (-5361120:K)*h12 + (1252800:K)*h13 + (10368:K)*h14)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (537477120:K)*z 6=0 from by
      linear_combination (-9852267054:K)*h0 + (5745700710:K)*h1 + (7369542390:K)*h2 + (-86341683:K)*h3 + (-782060283:K)*h4 + (10530048556:K)*h5 + (-6509369178:K)*h6 + (-5472203178:K)*h7 + (634785240:K)*h8 + (-393953440:K)*h9 + (-31475520:K)*h10 + (49800960:K)*h11 + (-24900480:K)*h12 + (5952960:K)*h13 + (51840:K)*h14)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (67184640:K)*z 7=0 from by
      linear_combination (-1998917394:K)*h0 + (1164584250:K)*h1 + (1495617450:K)*h2 + (-17304333:K)*h3 + (-158709573:K)*h4 + (2135208116:K)*h5 + (-1318742118:K)*h6 + (-1109999958:K)*h7 + (128482440:K)*h8 + (-79704800:K)*h9 + (-6520608:K)*h10 + (10333440:K)*h11 + (-5166720:K)*h12 + (1213920:K)*h13 + (10368:K)*h14)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (5598720:K)*z 8=0 from by
      linear_combination (-36282:K)*h0 + (81900:K)*h1 + (-29220:K)*h2 + (-10839:K)*h3 + (1161:K)*h4 + (28288:K)*h5 + (-45504:K)*h6 + (6576:K)*h7 + (8400:K)*h8 + (-1120:K)*h9 + (3780:K)*h10 + (-4320:K)*h11 + (540:K)*h12)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (537477120:K)*z 9=0 from by
      linear_combination (-1710556854:K)*h0 + (1009091790:K)*h1 + (1282275870:K)*h2 + (-16110663:K)*h3 + (-136574703:K)*h4 + (1845617276:K)*h5 + (-1149418098:K)*h6 + (-955636098:K)*h7 + (113019000:K)*h8 + (-70388000:K)*h9 + (-4459968:K)*h10 + (6912000:K)*h11 + (-3456000:K)*h12 + (941760:K)*h13 + (10368:K)*h14)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (537477120:K)*z 10=0 from by
      linear_combination (-9564384846:K)*h0 + (5586824070:K)*h1 + (7154816790:K)*h2 + (-84780867:K)*h3 + (-759832587:K)*h4 + (10237096684:K)*h5 + (-6335204922:K)*h6 + (-5315802762:K)*h7 + (618645720:K)*h8 + (-383838880:K)*h9 + (-29609280:K)*h10 + (46690560:K)*h11 + (-23345280:K)*h12 + (5641920:K)*h13 + (51840:K)*h14)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (5598720:K)*z 11=0 from by
      linear_combination (12318:K)*h0 + (17100:K)*h1 + (-16260:K)*h2 + (-4359:K)*h3 + (-2079:K)*h4 + (-20312:K)*h5 + (-6624:K)*h6 + (19536:K)*h7 + (5160:K)*h8 + (-1120:K)*h9 + (3780:K)*h10 + (-4320:K)*h11 + (540:K)*h12)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (134369280:K)*z 12=0 from by
      linear_combination (-1960459350:K)*h0 + (1143208350:K)*h1 + (1467143790:K)*h2 + (-17033415:K)*h3 + (-155796975:K)*h4 + (2096221340:K)*h5 + (-1295291970:K)*h6 + (-1089120210:K)*h7 + (126290040:K)*h8 + (-78440480:K)*h9 + (-6287328:K)*h10 + (9944640:K)*h11 + (-4972320:K)*h12 + (1175040:K)*h13 + (10368:K)*h14)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (5598720:K)*z 13=0 from by
      linear_combination (31758:K)*h0 + (18720:K)*h1 + (-40560:K)*h2 + (-4359:K)*h3 + (1161:K)*h4 + (-39752:K)*h5 + (17676:K)*h6 + (17916:K)*h7 + (1920:K)*h8 + (-1120:K)*h9 + (3780:K)*h10 + (-4320:K)*h11 + (540:K)*h12)).resolve_left; norm_num
  · apply (mul_eq_zero.mp (show (17280:K)*z 14=0 from by
      linear_combination (-78:K)*h0 + (40:K)*h1 + (40:K)*h2 + (-1:K)*h3 + (-1:K)*h4 + (-48:K)*h5 + (24:K)*h6 + (24:K)*h7)).resolve_left; norm_num
#print axioms quad_test
end D5AtlasRawSeedQuadratic

