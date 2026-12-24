import D6AtlasJbaseAssembly
import D6Tag1ActualSixNormOrder
import D6CleanTowerRecursion
namespace AtlasD6OrderBridge
open AtlasD6PhysicalRead AtlasSixBridge AtlasD6RingMap D6ActualJbase
open GammaActualRawAST.Cof137 GammaActualRawAST.Cof137.Tensor
variable {R B:Type*}[CommRing R][Nontrivial R][CommRing B]
noncomputable def evalWork (φ:R→+*B)(u ii:B)(hu:u^3=2)(hi:ii^2= -1):WorkSix R→+*B where
 toFun := fun w=>eval6 u ii ((pack6 (decode w)).map φ)
 map_one' := by
   rw [←enc_one,decode_enc]
   simp [pack6,Six.map,AtlasSix.one6,eval6,eval3]
 map_zero' := by
   rw [←enc_zero,decode_enc]
   simp [pack6,Six.map,eval6,eval3]
 map_add' a b := by
   have h:decode (a+b)=decode a+decode b := by apply enc_inj;rw [enc_decode,enc_add,enc_decode,enc_decode]
   rw [h]
   simp [pack6,Six.map,eval6,eval3]
   ring
 map_mul' a b := by
   have h:decode (a*b)=AtlasSix.mul (decode a) (decode b) := by apply enc_inj;rw [enc_decode,enc_mul,enc_decode,enc_decode]
   rw [h,pack6_mul,six_map_prod,eval6_oldMul u ii hu hi]
lemma evalWork_enc (φ:R→+*B)(u ii:B)(hu:u^3=2)(hi:ii^2= -1)(x:Fin 6→R):
 evalWork φ u ii hu hi (enc x)=eval6 u ii ((pack6 x).map φ) := by
 change eval6 u ii ((pack6 (decode (enc x))).map φ)=_
 rw [decode_enc]
lemma evalWork_scalar (φ:R→+*B)(u ii:B)(hu:u^3=2)(hi:ii^2= -1)(x:R):
 evalWork φ u ii hu hi (scalar x)=φ x := by
 rw [scalar,evalWork_enc]
 simp [pack6,Six.map,AtlasSix.one6,eval6,eval3,Pi.smul_apply,smul_eq_mul]
#print axioms evalWork
#print axioms evalWork_scalar
end AtlasD6OrderBridge
namespace AtlasD6TowerRecursion
open D6Tag1DnormActual D6ActualJbase
variable {S B:Type*}[CommRing S][CommRing B]
def packFour (d:Nat→S)(f:S→+*B) :=
 extendTape (extendTape (extendTape (extendTape (baseTape d f))))
theorem normFour_read (d t n:Nat→S)(f:S→+*B)(bar H:S)(A:Fin (2^4)→S):
 normU (normU (normU (normU ((packFour d f).read A)))) =
 f ((actualDnormNO t d n bar 4 A H).1) := by
 unfold packFour
 rw [extend_norm,extend_norm,extend_norm,extend_norm]
 rfl
#print axioms normFour_read
end AtlasD6TowerRecursion
namespace AtlasD6PhysicalN
open AtlasSixBridge AtlasD6OrderBridge AtlasD6TowerRecursion D6ActualJbase D6Tag1DnormActual
variable {B:Type*}[CommRing B]
noncomputable def actualPack (raw:Fin 137→ℤ)(φ:ℚ→+*B)(u ii:B)(hu:u^3=2)(hi:ii^2= -1) :=
 packFour (normInputs raw).2.1 (evalWork φ u ii hu hi)
noncomputable def actualPackedU (raw:Fin 137→ℤ)(φ:ℚ→+*B)(u ii:B)(hu:u^3=2)(hi:ii^2= -1) :=
 (actualPack raw φ u ii hu hi).read (fun i=>enc ((AtlasRaw137.exactStart raw).U i))
theorem actualN_tower (raw:Fin 137→ℤ)(φ:ℚ→+*B)(u ii:B)(hu:u^3=2)(hi:ii^2= -1):
 normU (normU (normU (normU (actualPackedU raw φ u ii hu hi)))) =
 evalWork φ u ii hu hi (enc (actualN raw)) := by
 unfold actualPackedU actualPack
 rw [normFour_read (normInputs raw).2.1 (normInputs raw).1 (normInputs raw).2.2 _ (enc (AtlasSix.barOf (AtlasRaw137.exactStart raw).x)) (enc (AtlasRaw137.exactStart raw).H0)]
 rw [actualN,enc_decode]
 rfl
#print axioms actualN_tower
end AtlasD6PhysicalN

namespace AtlasD6BaseNorm
open D6ActualJbase AtlasSixBridge Polynomial AdjoinRoot
def realCub {R:Type*}(x:Fin 6→R):Cub R:=⟨x 0,x 1,x 2⟩
def imagCub {R:Type*}(x:Fin 6→R):Cub R:=⟨x 3,x 4,x 5⟩
lemma norm6_pack {R:Type*}[CommRing R][Nontrivial R](x:Fin 6→R):
 norm6 (pack x)=AtlasSix.rOf x := by
 have h0:(mul6 (pack x) (adjBar6 (pack x))).c0.lo=AtlasSix.w0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
   simp [pack,mul6,adjBar6,gadd,gsub,gsc,gmul,qmul,AtlasSix.w0,AtlasSix.cof0,AtlasSix.cof1,AtlasSix.cof2,AtlasSix.cofi0,AtlasSix.cofi1,AtlasSix.cofi2]
   ring
 have h1:(mul6 (pack x) (adjBar6 (pack x))).c0.hi=AtlasSix.wi (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
   simp [pack,mul6,adjBar6,gadd,gsub,gsc,gmul,qmul,AtlasSix.wi,AtlasSix.cof0,AtlasSix.cof1,AtlasSix.cof2,AtlasSix.cofi0,AtlasSix.cofi1,AtlasSix.cofi2]
   ring
 unfold norm6 AtlasSix.rOf AtlasSix.norm
 dsimp only
 rw [h0,h1]
lemma prodReal_pack {R:Type*}[CommRing R][Nontrivial R](x:Fin 6→R):
 prodReal (pack x)=
 ⟨(cmul (realCub x) (realCub x)).c0+(cmul (imagCub x) (imagCub x)).c0,
  (cmul (realCub x) (realCub x)).c1+(cmul (imagCub x) (imagCub x)).c1,
  (cmul (realCub x) (realCub x)).c2+(cmul (imagCub x) (imagCub x)).c2⟩ := by
 have extc (u v:Cub R)(e0:u.c0=v.c0)(e1:u.c1=v.c1)(e2:u.c2=v.c2):u=v:=by cases u;cases v;congr
 have h2:(2:G R)=1+1 := by norm_num
 apply extc <;> simp [prodReal,conjProduct,cubMap,gConj,toC,toG,pack,cmul,realCub,imagCub,h2,add_mul,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring
#print axioms norm6_pack
#print axioms prodReal_pack
end AtlasD6BaseNorm
namespace AtlasD6CubicFirst
open D6ActualJbase AtlasSixBridge AtlasD6OrderBridge AtlasD6PhysicalRead AtlasD6BaseNorm
open GammaActualRawAST.Cof137 Polynomial AdjoinRoot
abbrev Cb0 := CubicTowerBase ℚ
abbrev Base := T0 Cb0
noncomputable def bc:ℚ→+*Base := m1.comp (of _)
noncomputable def bu:Base := m1 (root _)
noncomputable def bi:Base := GenX (-1)
lemma bu_cube:bu^3=2 := by
 rw [bu,←map_pow,real_cubic_root]
 exact map_natCast m1 2
lemma bi_square:bi^2= -1 := by
 rw [bi,genX_square]
 rfl
noncomputable def fBase:WorkSix ℚ→+*Base := evalWork bc bu bi bu_cube bi_square
lemma cubEncode_formula (x:Cub ℚ):
 cubEncode x = of _ x.c0 + root _ * of _ x.c1 + root _ ^ 2 * of _ x.c2 := by
 unfold cubEncode cubPoly
 simp only [map_add,map_mul,map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
 ring
lemma fBase_enc (x:Fin 6→ℚ):
 fBase (enc x)=⟨cubEncode (realCub x),cubEncode (imagCub x)⟩ := by
 rw [fBase,evalWork_enc]
 apply QuadraticAlgebra.ext <;>
 simp [pack6,Six.map,eval6,eval3,bc,bu,bi,realCub,imagCub,GenX,cubEncode_formula,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,pow_two]
lemma cubEncode_add (x y:Cub ℚ):
 cubEncode ⟨x.c0+y.c0,x.c1+y.c1,x.c2+y.c2⟩=cubEncode x+cubEncode y := by
 simp [cubEncode_formula]
 ring
theorem base_norm (x:Fin 6→ℚ):
 cnorm (cubDecode (normU (fBase (enc x))))=AtlasSix.rOf x := by
 rw [fBase_enc]
 change cnorm (cubDecode ((cubEncode (realCub x))^2-(-1:Cb0)*(cubEncode (imagCub x))^2))=_
 rw [show (cubEncode (realCub x))^2-(-1:Cb0)*(cubEncode (imagCub x))^2=
   cubEncode (cmul (realCub x) (realCub x))+cubEncode (cmul (imagCub x) (imagCub x)) by rw [pow_two,pow_two,←cubEncode_mul,←cubEncode_mul];ring]
 rw [←cubEncode_add,cubDecode_encode,←prodReal_pack,←norm6_complex_first,norm6_pack]
#print axioms fBase_enc
#print axioms base_norm
end AtlasD6CubicFirst

namespace AtlasD6ActualNorm
open AtlasSix AtlasSixBridge
variable {R:Type*}[CommRing R]
lemma mat_mul (x y:Fin 6→R):matOf (mul x y)=matOf x * matOf y := by
 apply Matrix.ext_of_mulVec_single
 intro j
 rw [←Matrix.mulVec_mulVec,matrix_action,matrix_action,matrix_action,mul_assoc_actual]
lemma r_mul (x y:Fin 6→R):rOf (mul x y)=rOf x*rOf y := by
 have h (z:Fin 6→R): (matOf z).det=rOf z := detNorm _ _ _ _ _ _
 rw [←h (mul x y),mat_mul,Matrix.det_mul,h,h]
theorem actual_norm_N (raw:Fin 137→ℤ):
 rOf (actualN raw)=(AtlasRaw137.exactStart raw).r*rOf (actualOut raw) := by
 rw [actual_n_eq_x_out,r_mul]
 rfl
#print axioms actual_norm_N
end AtlasD6ActualNorm
namespace AtlasD6CubicFirst
open AtlasD6PhysicalN AtlasD6ActualNorm AtlasD6OrderBridge AtlasSixBridge D6ActualJbase
noncomputable def totalNormActual (raw:Fin 137→ℤ) :=
 (congrArg (fun v:Base=>cnorm (cubDecode (normU v))) (actualN_tower raw bc bu bi bu_cube bi_square)).trans
 ((base_norm (actualN raw)).trans (actual_norm_N raw))
#print axioms totalNormActual
end AtlasD6CubicFirst

namespace AtlasD6TowerRecursion
open D6Tag1DnormActual D6ActualJbase
variable {S B:Type*}[CommRing S][CommRing B]
theorem extend_adj {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(U:Fin (2^(k+1))→S):
 (extendTape h).read (actualL d (k+1) U) =
 qAdj ((extendTape h).read U) (h.read (actualL d k (normW d k (lower k U) (upper k U)))) := by
 apply QuadraticAlgebra.ext
 · change h.read (lower k (actualL d (k+1) U))=_
   rw [actualL,lower_join,h.read_mul]
   simp [qAdj,extendTape,extendRead,mul_comm]
 · change h.read (upper k (actualL d (k+1) U))=_
   rw [actualL,upper_join,h.read_smul,h.read_mul,map_neg,map_one]
   simp [qAdj,extendTape,extendRead]
   ring
lemma extend_down {d:Nat→S}{k:Nat}{f:S→+*B}(h:TapeHom d k f)(U X:Fin (2^(k+1))→S)(L:Fin (2^k)→S):
 ((extendTape h).read (mulAt d (k+1) (join k (mulAt d k (lower k U) L) ((-1:S)•mulAt d k (upper k U) L)) X)).re =
 h.read L * lowAfterAdj ((extendTape h).read U) ((extendTape h).read X) := by
 rw [(extendTape h).read_mul]
 simp only [QuadraticAlgebra.re_mul,extendTape,extendRead,lower_join,upper_join,h.read_mul,h.read_smul,map_neg,map_one,lowAfterAdj]
 ring
#print axioms extend_adj
#print axioms extend_down
end AtlasD6TowerRecursion
namespace AtlasD6QBase
open D6ActualJbase AtlasSixBridge AtlasD6CubicFirst AtlasD6BaseNorm
open AtlasJbaseFinal
def asCub {R:Type*}(x:Fin 3→R):Cub R:=⟨x 0,x 1,x 2⟩
lemma encode_cub (x y:Fin 3→ℚ): cubEncode (asCub (cub x y))=cubEncode (asCub x)*cubEncode (asCub y) := by rw [←cubEncode_mul];rfl
lemma encode_add (x y:Fin 3→ℚ):cubEncode (asCub (x+y))=cubEncode (asCub x)+cubEncode (asCub y):=by
 simp [asCub,cubEncode_formula]
 ring
lemma encode_sub (x y:Fin 3→ℚ):cubEncode (asCub (x-y))=cubEncode (asCub x)-cubEncode (asCub y) := by
 simp [asCub,cubEncode_formula]
 ring
lemma real_eq (x:Fin 6→ℚ): asCub (re3 x)=realCub x:=rfl
lemma imag_eq (x:Fin 6→ℚ): asCub (im3 x)=imagCub x:=rfl
lemma enc_nm (x:Fin 6→ℚ):cubEncode (asCub (nm x))=(fBase (enc x)).re^2+(fBase (enc x)).im^2 := by
 rw [fBase_enc]
 unfold nm
 rw [encode_add,encode_cub,encode_cub,real_eq,imag_eq,pow_two,pow_two]
lemma enc_down (u x:Fin 6→ℚ):cubEncode (asCub (down u x))=(fBase (enc u)).re*(fBase (enc x)).re+(fBase (enc u)).im*(fBase (enc x)).im := by
 rw [fBase_enc,fBase_enc]
 unfold down
 rw [encode_add,encode_cub,encode_cub,real_eq,real_eq,imag_eq,imag_eq]
def fullE (U E X Y Z W:Fin 6→ℚ):Fin 3→ℚ :=
 cub (re3 U) (re3 E)+(cub (im3 X) (im3 Y)-cub (im3 Z) (im3 W))
lemma enc_fullE (U E X Y Z W:Fin 6→ℚ):cubEncode (asCub (fullE U E X Y Z W))=
 (fBase (enc U)).re*(fBase (enc E)).re+
 ((fBase (enc X)).im*(fBase (enc Y)).im-(fBase (enc Z)).im*(fBase (enc W)).im) := by
 unfold fullE
 rw [encode_add,encode_sub,encode_cub,encode_cub,encode_cub,real_eq,real_eq,imag_eq,imag_eq,imag_eq,imag_eq]
 simp only [fBase_enc]
lemma decode_nm (U:Fin 6→ℚ):
 cubDecode (normU (fBase (enc U)))=asCub (nm U) := by
 unfold normU
 rw [show (fBase (enc U)).re^2-(-1:Cb0)*(fBase (enc U)).im^2 = (fBase (enc U)).re^2+(fBase (enc U)).im^2 by ring,←enc_nm,cubDecode_encode]
lemma decode_down (U X:Fin 6→ℚ):
 cubDecode (lowAfterAdj (fBase (enc U)) (fBase (enc X)))=asCub (down U X) := by
 unfold lowAfterAdj
 rw [show (fBase (enc U)).re*(fBase (enc X)).re-(-1:Cb0)*(fBase (enc U)).im*(fBase (enc X)).im =
   (fBase (enc U)).re*(fBase (enc X)).re+(fBase (enc U)).im*(fBase (enc X)).im by ring,←enc_down,cubDecode_encode]
lemma full_final (U E X Y Z W:Fin 6→ℚ):
 finalRaw U E X Y Z W=
 cJbase (asCub (nm U)) (asCub (down U X)) (asCub (down U Y)) (asCub (down U Z)) (asCub (down U W)) (asCub (fullE U E X Y Z W)) := by
 unfold finalRaw linRaw bilinRaw cJbase cAdj0 D6ActualJbase.quad AtlasJbaseFinal.quad fullE
 simp [asCub,Pi.add_apply,Pi.sub_apply]
 ring
#print axioms decode_nm
#print axioms decode_down
#print axioms full_final
end AtlasD6QBase

namespace AtlasD6QBase
open D6ActualJbase AtlasSixBridge AtlasD6CubicFirst AtlasD6BaseNorm AtlasJbaseFinal
lemma decode_fullE (U E X Y Z W:Fin 6→ℚ):
 cubDecode ((fBase (enc U)).re*(fBase (enc E)).re-(-1:Cb0)*
 ((fBase (enc X)).im*(fBase (enc Y)).im-(fBase (enc Z)).im*(fBase (enc W)).im))=
 asCub (fullE U E X Y Z W) := by
 rw [show (fBase (enc U)).re*(fBase (enc E)).re-(-1:Cb0)*((fBase (enc X)).im*(fBase (enc Y)).im-(fBase (enc Z)).im*(fBase (enc W)).im)=
   (fBase (enc U)).re*(fBase (enc E)).re+((fBase (enc X)).im*(fBase (enc Y)).im-(fBase (enc Z)).im*(fBase (enc W)).im) by ring,←enc_fullE,cubDecode_encode]
noncomputable def cRead (S:D6ActualJbase.JState Cb0):ℚ :=
 cJbase (cubDecode S.U) (cubDecode S.X) (cubDecode S.Y) (cubDecode S.Z) (cubDecode S.W) (cubDecode S.E)
theorem bottomQ_eq (U E X Y Z W:Fin 6→ℚ):
 finalRaw U E X Y Z W=
 cRead (D6ActualJbase.reduce (⟨fBase (enc U),fBase (enc X),fBase (enc Y),fBase (enc Z),fBase (enc W),fBase (enc E)⟩:D6ActualJbase.JState Base)) := by
 rw [full_final]
 unfold cRead D6ActualJbase.reduce
 change _=cJbase (cubDecode (normU (fBase (enc U))))
   (cubDecode (lowAfterAdj (fBase (enc U)) (fBase (enc X))))
   (cubDecode (lowAfterAdj (fBase (enc U)) (fBase (enc Y))))
   (cubDecode (lowAfterAdj (fBase (enc U)) (fBase (enc Z))))
   (cubDecode (lowAfterAdj (fBase (enc U)) (fBase (enc W)))) _
 rw [decode_nm,decode_down,decode_down,decode_down,decode_down,decode_fullE]
#print axioms bottomQ_eq
end AtlasD6QBase
