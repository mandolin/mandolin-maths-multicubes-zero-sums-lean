import D5EasyWitnessObjects
import D5ActualScales
import D5CertificateImplicationsObj
import D5ListDenseE2_0
import D5ListDenseE2_1
import D5ListDenseE3_0
import D5ListDenseE3_1
import D5CommonGoodObj
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
namespace D5ActualWitnesses
open D5InitialDegree D5InitialSeed D5ActualWitnessEasy D5CertificateScales D5CertificateImplications D5InitialCommonGood
variable {K:Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def nonzeroTarget (P:Five (K:=K)) : Prop :=
  ¬(P.x1=0 ∧ P.x2=0 ∧ P.x3=0 ∧ P.x4=0 ∧ P.x5=0)
private theorem neg_scale_cancel (a:Nat) (x:K) (ha:(a:K)≠0)
    (h:((-(a:Int)):K)*x=0) : x=0 := by
  apply (mul_eq_zero.mp h).resolve_left
  simpa using ha

private theorem two_neg_scale_cancel (a b:Nat) (x:K) (hs:(a:K)≠0 ∨ (b:K)≠0)
    (ha:((-(a:Int)):K)*x=0) (hb:((-(b:Int)):K)*x=0) : x=0 := by
  rcases hs with hs | hs
  · exact neg_scale_cancel a x hs ha
  · exact neg_scale_cancel b x hs hb
private theorem power_zero {x:K}{n:Nat}(h:x^n=0):x=0 := by
  by_contra hx
  exact (pow_ne_zero n hx) h

theorem d0_exists (p:Nat) [CharP K p] (hp:p=0 ∨ 1009<p) (P:Five (K:=K)) (hP:nonzeroTarget P) :
    ∃c r w:K,D5InitialDegree.eval P c r w d0≠0 := by
  by_contra! hn
  have h:∀c r w:K,∀e∈[d0],D5InitialDegree.eval P c r w e=0 := by
    intro c r w e he
    have he' : e=d0 := by simpa using he
    rw [he']
    exact hn c r w
  have H0:P.x1=0 := neg_scale_cancel 873216 _ (polar_0_0_scale (K:=K) p hp) (by simpa using polar_0_0_field P h)
  have H1:P.x2=0 := neg_scale_cancel 279429120 _ (polar_0_1_scale (K:=K) p hp) (by simpa using polar_0_1_field P h)
  have H2:P.x3=0 := neg_scale_cancel 55885824 _ (polar_0_2_scale (K:=K) p hp) (by simpa using polar_0_2_field P h)
  have H3:P.x4=0 := neg_scale_cancel 13971456 _ (polar_0_3_scale (K:=K) p hp) (by simpa using polar_0_3_field P h)
  have H4:P.x5=0 := neg_scale_cancel 138240 _ (polar_0_4_scale (K:=K) p hp) (by simpa using polar_0_4_field P h)
  exact hP ⟨H0,H1,H2,H3,H4⟩
#print axioms d0_exists
theorem q0_exists (p:Nat) [CharP K p] (hp:p=0 ∨ 1009<p) (P:Five (K:=K)) (hP:nonzeroTarget P) :
    ∃c r w:K,D5InitialDegree.eval P c r w q0≠0 := by
  by_contra! hn
  have h:∀c r w:K,∀e∈[q0],D5InitialDegree.eval P c r w e=0 := by
    intro c r w e he
    have he' : e=q0 := by simpa using he
    rw [he']
    exact hn c r w
  have H0:P.x1^2=0 := neg_scale_cancel 5184 _ (polar_1_0_scale (K:=K) p hp) (by simpa using polar_1_0_field P h)
  have H1:P.x2^2=0 := neg_scale_cancel 1296 _ (polar_1_1_scale (K:=K) p hp) (by simpa using polar_1_1_field P h)
  have H2:P.x3^2=0 := neg_scale_cancel 2592 _ (polar_1_2_scale (K:=K) p hp) (by simpa using polar_1_2_field P h)
  have H3:P.x4^2=0 := neg_scale_cancel 1296 _ (polar_1_3_scale (K:=K) p hp) (by simpa using polar_1_3_field P h)
  have H4:P.x5^2=0 := neg_scale_cancel 288 _ (polar_1_4_scale (K:=K) p hp) (by simpa using polar_1_4_field P h)
  exact hP ⟨power_zero H0,power_zero H1,power_zero H2,power_zero H3,power_zero H4⟩
#print axioms q0_exists
theorem bad1_exists (p:Nat) [CharP K p] (hp:p=0 ∨ 1009<p) (P:Five (K:=K)) (hP:nonzeroTarget P) :
    ∃e∈bad1,∃c r w:K,D5InitialDegree.eval P c r w e≠0 := by
  by_contra! hn
  have h:∀c r w:K,∀e∈bad1,D5InitialDegree.eval P c r w e=0 := by
    intro c r w e he
    exact hn e he c r w
  have H0:P.x1^2=0 := two_neg_scale_cancel 11620195614720 161389732682660205092434055424 _ (E1_0_scale (K:=K) p hp)
    (by simpa using E1_0_0_field P h) (by simpa using E1_1_0_field P h)
  have H1:P.x2^2=0 := two_neg_scale_cancel 46480782458880 322779465365320410184868110848 _ (E1_1_scale (K:=K) p hp)
    (by simpa using E1_0_1_field P h) (by simpa using E1_1_1_field P h)
  have H2:P.x3^2=0 := two_neg_scale_cancel 46480782458880 322779465365320410184868110848 _ (E1_2_scale (K:=K) p hp)
    (by simpa using E1_0_2_field P h) (by simpa using E1_1_2_field P h)
  have H3:P.x4^2=0 := two_neg_scale_cancel 1660027944960 161389732682660205092434055424 _ (E1_3_scale (K:=K) p hp)
    (by simpa using E1_0_3_field P h) (by simpa using E1_1_3_field P h)
  have H4:P.x5^2=0 := two_neg_scale_cancel 98496 161389732682660205092434055424 _ (E1_4_scale (K:=K) p hp)
    (by simpa using E1_0_4_field P h) (by simpa using E1_1_4_field P h)
  exact hP ⟨power_zero H0,power_zero H1,power_zero H2,power_zero H3,power_zero H4⟩
#print axioms bad1_exists
theorem bad2_exists (p:Nat) [CharP K p] (hp:p=0 ∨ 1009<p) (P:Five (K:=K)) (hP:nonzeroTarget P)
    (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) :
    ∃e∈bad2,∃c r w:K,D5InitialDegree.eval P c r w e≠0 := by
  by_contra! hn
  have h:∀c r w:K,∀e∈bad2,D5InitialDegree.eval P c r w e=0 := by
    intro c r w e he
    exact hn e he c r w
  have H0:P.x5^4=0 := two_neg_scale_cancel 200484062948970316300314151815278518284231320306382356017323715155143137268026574899873514616511449526249296950647062528 2965407734279099540243517285339278461201680589019205397667686506735402907702366416335008694732062916747419255806482884531533744870209814342348097585237014220353704705037175831150650916164774141633635017786350423569515630468272791753079153206110045092976589083335834002452158870718335220922460055044758162688599654400 _ (E2_0_scale (K:=K) p hp)
    (by simpa [D5ListDenseE2_0.targetExpr0,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE2_0.fieldCert0 P h hC)
    (by simpa [D5ListDenseE2_1.targetExpr0,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE2_1.fieldCert0 P h hC)
  have H1:8*P.x1^3*P.x2+5*P.x1^4=0 := two_neg_scale_cancel 111877267270630756864014593646918816006825513563829439741810108903539697136175544028947273781535407101701616601923584 92668991696221860632609915166852451912552518406850168677115203335481340865698950510469021710376966148356851743952590141610429527194056698198378049538656694386053272032411744723457841130149191926051094305823450736547363452133524742283723537690938909155518408854244812576629964709947975653826876720148692584018739200 _ (E2_1_scale (K:=K) p hp)
    (by simpa [D5ListDenseE2_0.targetExpr1,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE2_0.fieldCert1 P h hC)
    (by simpa [D5ListDenseE2_1.targetExpr1,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE2_1.fieldCert1 P h hC)
  have H2:4*P.x1^2*P.x2^2-P.x1^4=0 := two_neg_scale_cancel 596678758776697369941411166116900352036402739007090345289653914152211718059602901487718793501522171209075288543592448 1976938489519399693495678190226185640801120392679470265111791004490268605134910944223339129821375277831612837204321923021022496580139876228232065056824676146902469803358117220767100610776516094422423345190900282379677086978848527835386102137406696728651059388890556001634772580478890147281640036696505441792399769600 _ (E2_2_scale (K:=K) p hp)
    (by simpa [D5ListDenseE2_0.targetExpr2,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE2_0.fieldCert2 P h hC)
    (by simpa [D5ListDenseE2_1.targetExpr2,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE2_1.fieldCert2 P h hC)
  have H3:16*P.x2^4-P.x1^4=0 := two_neg_scale_cancel 298339379388348684970705583058450176018201369503545172644826957076105859029801450743859396750761085604537644271796224 741351933569774885060879321334819615300420147254801349416921626683850726925591604083752173683015729186854813951620721132883436217552453585587024396309253555088426176259293957787662729041193535408408754446587605892378907617068197938269788301527511273244147270833958500613039717679583805230615013761189540672149913600 _ (E2_3_scale (K:=K) p hp)
    (by simpa [D5ListDenseE2_0.targetExpr3,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE2_0.fieldCert3 P h hC)
    (by simpa [D5ListDenseE2_1.targetExpr3,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE2_1.fieldCert3 P h hC)
  have H4:16*P.x3^4-P.x1^4=0 := two_neg_scale_cancel 99446459796116228323568527686150058672733789834515057548275652358701953009933816914619798916920361868179214757265408 741351933569774885060879321334819615300420147254801349416921626683850726925591604083752173683015729186854813951620721132883436217552453585587024396309253555088426176259293957787662729041193535408408754446587605892378907617068197938269788301527511273244147270833958500613039717679583805230615013761189540672149913600 _ (E2_4_scale (K:=K) p hp)
    (by simpa [D5ListDenseE2_0.targetExpr4,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE2_0.fieldCert4 P h hC)
    (by simpa [D5ListDenseE2_1.targetExpr4,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE2_1.fieldCert4 P h hC)
  have H5:P.x4^4-P.x1^4=0 := two_neg_scale_cancel 149169689694174342485352791529225088009100684751772586322413478538052929514900725371929698375380542802268822135898112 494234622379849923373919547556546410200280098169867566277947751122567151283727736055834782455343819457903209301080480755255624145034969057058016264206169036725617450839529305191775152694129023605605836297725070594919271744712131958846525534351674182162764847222639000408693145119722536820410009174126360448099942400 _ (E2_5_scale (K:=K) p hp)
    (by simpa [D5ListDenseE2_0.targetExpr5,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE2_0.fieldCert5 P h hC)
    (by simpa [D5ListDenseE2_1.targetExpr5,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE2_1.fieldCert5 P h hC)
  have h9 : (9:K)≠0 := small_nonzero p 9 hp (by decide) (by decide)
  have h16 : (16:K)≠0 := small_nonzero p 16 hp (by decide) (by decide)
  exact hP (E2_force_zero P.x1 P.x2 P.x3 P.x4 P.x5 h9 h16 H0 H1 H2 H3 H4 H5)
#print axioms bad2_exists
theorem bad3_exists (p:Nat) [CharP K p] (hp:p=0 ∨ 1009<p) (P:Five (K:=K)) (hP:nonzeroTarget P)
    (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) :
    ∃e∈bad3,∃c r w:K,D5InitialDegree.eval P c r w e≠0 := by
  by_contra! hn
  have h:∀c r w:K,∀e∈bad3,D5InitialDegree.eval P c r w e=0 := by
    intro c r w e he
    exact hn e he c r w
  have H0:P.x1^4=0 := two_neg_scale_cancel 390767730125272028968365278604713412037348625214914569411736791377840017812709646293346690729132705359175216520194794182410240 5778664337701893527817491469406206002772789506637473783593442737548137377493591012515745359168390041383212152490367854634255575877245183942730119229404781691616738079789208673680512398558572393744629160210117694276919853312881964424690240377554490305042263071164063323295498400607662323655897907200 _ (E3_0_scale (K:=K) p hp)
    (by simpa [D5ListDenseE3_0.targetExpr0,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE3_0.fieldCert0 P h hC)
    (by simpa [D5ListDenseE3_1.targetExpr0,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE3_1.fieldCert0 P h hC)
  have H1:P.x2^4=0 := two_neg_scale_cancel 130255910041757342989455092868237804012449541738304856470578930459280005937569882097782230243044235119725072173398264727470080 5778664337701893527817491469406206002772789506637473783593442737548137377493591012515745359168390041383212152490367854634255575877245183942730119229404781691616738079789208673680512398558572393744629160210117694276919853312881964424690240377554490305042263071164063323295498400607662323655897907200 _ (E3_1_scale (K:=K) p hp)
    (by simpa [D5ListDenseE3_0.targetExpr1,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE3_0.fieldCert1 P h hC)
    (by simpa [D5ListDenseE3_1.targetExpr1,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE3_1.fieldCert1 P h hC)
  have H2:P.x3^4=0 := two_neg_scale_cancel 130255910041757342989455092868237804012449541738304856470578930459280005937569882097782230243044235119725072173398264727470080 5778664337701893527817491469406206002772789506637473783593442737548137377493591012515745359168390041383212152490367854634255575877245183942730119229404781691616738079789208673680512398558572393744629160210117694276919853312881964424690240377554490305042263071164063323295498400607662323655897907200 _ (E3_2_scale (K:=K) p hp)
    (by simpa [D5ListDenseE3_0.targetExpr2,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE3_0.fieldCert2 P h hC)
    (by simpa [D5ListDenseE3_1.targetExpr2,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE3_1.fieldCert2 P h hC)
  have H3:P.x4^4=0 := two_neg_scale_cancel 390767730125272028968365278604713412037348625214914569411736791377840017812709646293346690729132705359175216520194794182410240 5778664337701893527817491469406206002772789506637473783593442737548137377493591012515745359168390041383212152490367854634255575877245183942730119229404781691616738079789208673680512398558572393744629160210117694276919853312881964424690240377554490305042263071164063323295498400607662323655897907200 _ (E3_3_scale (K:=K) p hp)
    (by simpa [D5ListDenseE3_0.targetExpr3,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE3_0.fieldCert3 P h hC)
    (by simpa [D5ListDenseE3_1.targetExpr3,D5InitialDegree.eval,coeff,mul_assoc,sub_eq_add_neg] using D5ListDenseE3_1.fieldCert3 P h hC)
  exact hP (E3_force_zero P.x1 P.x2 P.x3 P.x4 P.x5 H0 H1 H2 H3 hC)
#print axioms bad3_exists
theorem actual_finite_field_common_good [Fintype K] (p:Nat) [CharP K p] (hp:p=0 ∨ 1009<p) (P:Five (K:=K))
    (hc:197≤Fintype.card K) (hP:nonzeroTarget P)
    (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) :
    ∃e1 e2 e3, e1∈bad1 ∧ e2∈bad2 ∧ e3∈bad3 ∧
      ∃c r w:K,D5InitialDegree.eval P c r w d0≠0 ∧
      D5InitialDegree.eval P c r w q0≠0 ∧ c≠0 ∧ r≠0 ∧
      D5InitialDegree.eval P c r w e1≠0 ∧
      D5InitialDegree.eval P c r w e2≠0 ∧
      D5InitialDegree.eval P c r w e3≠0 := by
  obtain ⟨e1,he1,h1⟩ := bad1_exists p hp P hP
  obtain ⟨e2,he2,h2⟩ := bad2_exists p hp P hP hC
  obtain ⟨e3,he3,h3⟩ := bad3_exists p hp P hP hC
  exact ⟨e1,e2,e3,he1,he2,he3,
    finite_field_common_good P e1 e2 e3 he1 he2 he3 hc (d0_exists p hp P hP) (q0_exists p hp P hP) h1 h2 h3⟩
#print axioms actual_finite_field_common_good
theorem actual_infinite_field_common_good [Infinite K] (p:Nat) [CharP K p] (hp:p=0 ∨ 1009<p) (P:Five (K:=K))
    (hP:nonzeroTarget P)
    (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) :
    ∃e1 e2 e3, e1∈bad1 ∧ e2∈bad2 ∧ e3∈bad3 ∧
      ∃c r w:K,D5InitialDegree.eval P c r w d0≠0 ∧
      D5InitialDegree.eval P c r w q0≠0 ∧ c≠0 ∧ r≠0 ∧
      D5InitialDegree.eval P c r w e1≠0 ∧
      D5InitialDegree.eval P c r w e2≠0 ∧
      D5InitialDegree.eval P c r w e3≠0 := by
  obtain ⟨e1,he1,h1⟩ := bad1_exists p hp P hP
  obtain ⟨e2,he2,h2⟩ := bad2_exists p hp P hP hC
  obtain ⟨e3,he3,h3⟩ := bad3_exists p hp P hP hC
  exact ⟨e1,e2,e3,he1,he2,he3,
    common_nonzero_infinite P e1 e2 e3 (d0_exists p hp P hP) (q0_exists p hp P hP) h1 h2 h3⟩
#print axioms actual_infinite_field_common_good
end D5ActualWitnesses
namespace D5ActualWitnesses
open D5InitialDegree D5InitialSeed
variable {K:Type*} [Field K]
def fromInt (a b c d e:Int):Five (K:=K) := ⟨(a:K),(b:K),(c:K),(d:K),(e:K)⟩
theorem fromInt_nonzero_of_bezout (a b c d e u v w x y:Int)
    (h:u*a+v*b+w*c+x*d+y*e=1) : nonzeroTarget (fromInt (K:=K) a b c d e) := by
  intro H
  obtain ⟨ha,hb,hc,hd,he⟩ := H
  change (a:K)=0 at ha
  change (b:K)=0 at hb
  change (c:K)=0 at hc
  change (d:K)=0 at hd
  change (e:K)=0 at he
  have E:=congrArg (fun z:Int=>(z:K)) h
  push_cast at E
  simp [ha,hb,hc,hd,he] at E
theorem fromInt_cubic_zero (a b c d e:Int) (h:a^3+b^3+c^3+d^3+e^3=0) :
    (fromInt (K:=K) a b c d e).x1^3+(fromInt (K:=K) a b c d e).x2^3+
      (fromInt (K:=K) a b c d e).x3^3+(fromInt (K:=K) a b c d e).x4^3+
      (fromInt (K:=K) a b c d e).x5^3=0 := by
  have H:=congrArg (fun z:Int=>(z:K)) h
  push_cast at H
  simpa [fromInt] using H

theorem actual_ZMod_common_good (p:Nat) [Fact p.Prime] (hp:1009<p)
    (P:Five (K:=ZMod p)) (hP:nonzeroTarget P)
    (hC:P.x1^3+P.x2^3+P.x3^3+P.x4^3+P.x5^3=0) :
    ∃e1 e2 e3, e1∈bad1 ∧ e2∈bad2 ∧ e3∈bad3 ∧
      ∃c r w:ZMod p,D5InitialDegree.eval P c r w d0≠0 ∧
      D5InitialDegree.eval P c r w q0≠0 ∧ c≠0 ∧ r≠0 ∧
      D5InitialDegree.eval P c r w e1≠0 ∧
      D5InitialDegree.eval P c r w e2≠0 ∧
      D5InitialDegree.eval P c r w e3≠0 := by
  have hc : 197≤Fintype.card (ZMod p) := by rw [ZMod.card]; omega
  exact actual_finite_field_common_good (K:=ZMod p) p (Or.inr hp) P hc hP hC

#print axioms fromInt_nonzero_of_bezout
#print axioms fromInt_cubic_zero
#print axioms actual_ZMod_common_good
end D5ActualWitnesses
