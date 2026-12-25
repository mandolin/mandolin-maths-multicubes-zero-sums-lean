import D6Direct569Data
import D6Direct522Slim
namespace D6Direct570Data
open D6DirectWeightedBasisCore
set_option maxRecDepth 30000
def flags : List Nat := [1,1,1,0]
def trits : List Nat := [0,1,0,0]
def mon : Array (Nat×Nat) := #[(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,0),(11,0),(12,0),(13,0),(14,0),(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1),(8,1),(9,1),(10,1),(11,1),(12,1),(0,2),(1,2),(2,2),(3,2),(4,2),(5,2),(6,2),(7,2),(8,2),(9,2),(10,2)]
def rowDescriptor : Array (Nat×Nat) := #[(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(5,0),(5,1),(8,0)]
def rowDen : Array Nat := #[4,4,4,4,4,4,2,2,2,2,2,2,1,1,1]
def pivot : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14]
def keep : List Nat := [15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38]
def lc : Array Int := #[4096,8192,4096,4096,8192,2048,4096,8192,8192,16384,32768,65536,131072,8192,4096,8192,8192,16384,32768,65536,131072,262144,524288,1048576]
def weights : Array Int := #[1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576]
def r0:List (Nat×Six Int):=D6Direct569Data.r0
def r1:List (Nat×Six Int):=D6Direct569Data.r1
def r2:List (Nat×Six Int):=D6Direct569Data.r2
def r3:List (Nat×Six Int):=D6Direct569Data.r3
def r4:List (Nat×Six Int):=D6Direct569Data.r4
def r5:List (Nat×Six Int):=D6Direct569Data.r5
def r6:List (Nat×Six Int):=D6Direct569Data.r6
def r7:List (Nat×Six Int):=D6Direct569Data.r7
def r8:List (Nat×Six Int):=D6Direct569Data.r8
def r9:List (Nat×Six Int):=D6Direct569Data.r9
def r10:List (Nat×Six Int):=D6Direct569Data.r10
def r11:List (Nat×Six Int):=D6Direct569Data.r11
def r12:List (Nat×Six Int):=[(0,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩)]
def r13:List (Nat×Six Int):=[(1,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(2,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨(-1),0,0⟩,⟨0,0,0⟩⟩)]
def r14:List (Nat×Six Int):=D6Direct569Data.r14
def c0:List (Nat×Six Int):=[(0,⟨⟨0,2048,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨0,(-256),0⟩,⟨0,0,0⟩⟩),(4,⟨⟨0,0,64⟩,⟨0,0,0⟩⟩),(6,⟨⟨0,32,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨0,(-4),0⟩,⟨0,0,0⟩⟩),(10,⟨⟨0,0,(-1)⟩,⟨0,0,0⟩⟩),(15,⟨⟨128,0,0⟩,⟨0,0,0⟩⟩)]
def c1:List (Nat×Six Int):=[(1,⟨⟨0,2048,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨0,(-256),0⟩,⟨0,0,0⟩⟩),(5,⟨⟨0,0,64⟩,⟨0,0,0⟩⟩),(7,⟨⟨0,32,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨0,(-4),0⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,0,(-1)⟩,⟨0,0,0⟩⟩),(16,⟨⟨128,0,0⟩,⟨0,0,0⟩⟩)]
def c2:List (Nat×Six Int):=[(2,⟨⟨0,512,0⟩,⟨0,0,0⟩⟩),(3,⟨⟨0,0,(-128)⟩,⟨0,0,0⟩⟩),(5,⟨⟨0,(-64),0⟩,⟨0,0,0⟩⟩),(6,⟨⟨0,0,32⟩,⟨0,0,0⟩⟩),(8,⟨⟨0,8,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨0,0,(-2)⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,(-1),0⟩,⟨0,0,0⟩⟩),(17,⟨⟨32,0,0⟩,⟨0,0,0⟩⟩)]
def c3:List (Nat×Six Int):=[(4,⟨⟨0,0,(-64)⟩,⟨0,0,0⟩⟩),(7,⟨⟨0,0,16⟩,⟨0,0,0⟩⟩),(10,⟨⟨0,0,(-1)⟩,⟨0,0,0⟩⟩),(18,⟨⟨16,0,0⟩,⟨0,0,0⟩⟩)]
def c4:List (Nat×Six Int):=[(5,⟨⟨0,0,(-64)⟩,⟨0,0,0⟩⟩),(8,⟨⟨0,0,16⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,0,(-1)⟩,⟨0,0,0⟩⟩),(19,⟨⟨16,0,0⟩,⟨0,0,0⟩⟩)]
def c5:List (Nat×Six Int):=[(3,⟨⟨0,0,(-64)⟩,⟨0,0,0⟩⟩),(9,⟨⟨0,0,1⟩,⟨0,0,0⟩⟩),(20,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩)]
def c6:List (Nat×Six Int):=[(4,⟨⟨0,0,(-64)⟩,⟨0,0,0⟩⟩),(10,⟨⟨0,0,1⟩,⟨0,0,0⟩⟩),(21,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩)]
def c7:List (Nat×Six Int):=[(5,⟨⟨0,0,(-64)⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,0,1⟩,⟨0,0,0⟩⟩),(22,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩)]
def c8:List (Nat×Six Int):=[(3,⟨⟨0,0,256⟩,⟨0,0,0⟩⟩),(6,⟨⟨0,0,(-64)⟩,⟨0,0,0⟩⟩),(9,⟨⟨0,0,4⟩,⟨0,0,0⟩⟩),(23,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
def c9:List (Nat×Six Int):=[(4,⟨⟨0,0,256⟩,⟨0,0,0⟩⟩),(7,⟨⟨0,0,(-64)⟩,⟨0,0,0⟩⟩),(10,⟨⟨0,0,4⟩,⟨0,0,0⟩⟩),(24,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
def c10:List (Nat×Six Int):=[(3,⟨⟨0,2048,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨0,0,256⟩,⟨0,0,0⟩⟩),(6,⟨⟨0,(-256),0⟩,⟨0,0,0⟩⟩),(8,⟨⟨0,0,(-64)⟩,⟨0,0,0⟩⟩),(9,⟨⟨0,32,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,0,4⟩,⟨0,0,0⟩⟩),(12,⟨⟨0,(-4),0⟩,⟨0,0,0⟩⟩),(25,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
def c11:List (Nat×Six Int):=[(3,⟨⟨0,0,2048⟩,⟨0,0,0⟩⟩),(4,⟨⟨0,2048,0⟩,⟨0,0,0⟩⟩),(7,⟨⟨0,(-256),0⟩,⟨0,0,0⟩⟩),(9,⟨⟨0,0,(-32)⟩,⟨0,0,0⟩⟩),(10,⟨⟨0,32,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,(-4),0⟩,⟨0,0,0⟩⟩),(26,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
def c12:List (Nat×Six Int):=[(4,⟨⟨0,0,2048⟩,⟨0,0,0⟩⟩),(5,⟨⟨0,2048,0⟩,⟨0,0,0⟩⟩),(8,⟨⟨0,(-256),0⟩,⟨0,0,0⟩⟩),(10,⟨⟨0,0,(-32)⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,32,0⟩,⟨0,0,0⟩⟩),(14,⟨⟨0,(-4),0⟩,⟨0,0,0⟩⟩),(27,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
def c13:List (Nat×Six Int):=[(0,⟨⟨0,0,(-2048)⟩,⟨0,0,0⟩⟩),(3,⟨⟨0,0,256⟩,⟨0,0,0⟩⟩),(5,⟨⟨0,64,0⟩,⟨0,0,0⟩⟩),(6,⟨⟨0,0,(-32)⟩,⟨0,0,0⟩⟩),(8,⟨⟨0,(-16),0⟩,⟨0,0,0⟩⟩),(9,⟨⟨0,0,4⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,1,0⟩,⟨0,0,0⟩⟩),(28,⟨⟨8,0,0⟩,⟨0,0,0⟩⟩)]
def c14:List (Nat×Six Int):=[(1,⟨⟨0,0,(-512)⟩,⟨0,0,0⟩⟩),(3,⟨⟨0,128,0⟩,⟨0,0,0⟩⟩),(4,⟨⟨0,0,64⟩,⟨0,0,0⟩⟩),(7,⟨⟨0,0,(-8)⟩,⟨0,0,0⟩⟩),(9,⟨⟨0,(-2),0⟩,⟨0,0,0⟩⟩),(10,⟨⟨0,0,1⟩,⟨0,0,0⟩⟩),(29,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩)]
def c15:List (Nat×Six Int):=[(2,⟨⟨0,0,(-512)⟩,⟨0,0,0⟩⟩),(4,⟨⟨0,128,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨0,0,64⟩,⟨0,0,0⟩⟩),(8,⟨⟨0,0,(-8)⟩,⟨0,0,0⟩⟩),(10,⟨⟨0,(-2),0⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,0,1⟩,⟨0,0,0⟩⟩),(30,⟨⟨2,0,0⟩,⟨0,0,0⟩⟩)]
def c16:List (Nat×Six Int):=[(5,⟨⟨0,64,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,(-1),0⟩,⟨0,0,0⟩⟩),(31,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
def c17:List (Nat×Six Int):=[(3,⟨⟨0,(-512),0⟩,⟨0,0,0⟩⟩),(6,⟨⟨0,128,0⟩,⟨0,0,0⟩⟩),(9,⟨⟨0,(-8),0⟩,⟨0,0,0⟩⟩),(32,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
def c18:List (Nat×Six Int):=[(4,⟨⟨0,(-512),0⟩,⟨0,0,0⟩⟩),(7,⟨⟨0,128,0⟩,⟨0,0,0⟩⟩),(10,⟨⟨0,(-8),0⟩,⟨0,0,0⟩⟩),(33,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
def c19:List (Nat×Six Int):=[(5,⟨⟨0,(-512),0⟩,⟨0,0,0⟩⟩),(8,⟨⟨0,128,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,(-8),0⟩,⟨0,0,0⟩⟩),(34,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
def c20:List (Nat×Six Int):=D6Direct569Data.c20
def c21:List (Nat×Six Int):=[(3,⟨⟨0,0,8192⟩,⟨0,0,0⟩⟩),(4,⟨⟨0,(-4096),0⟩,⟨0,0,0⟩⟩),(6,⟨⟨0,0,(-1024)⟩,⟨0,0,0⟩⟩),(9,⟨⟨0,0,128⟩,⟨0,0,0⟩⟩),(10,⟨⟨0,64,0⟩,⟨0,0,0⟩⟩),(12,⟨⟨0,0,(-16)⟩,⟨0,0,0⟩⟩),(36,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
def c22:List (Nat×Six Int):=[(4,⟨⟨0,0,8192⟩,⟨0,0,0⟩⟩),(5,⟨⟨0,(-4096),0⟩,⟨0,0,0⟩⟩),(7,⟨⟨0,0,(-1024)⟩,⟨0,0,0⟩⟩),(10,⟨⟨0,0,128⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,64,0⟩,⟨0,0,0⟩⟩),(13,⟨⟨0,0,(-16)⟩,⟨0,0,0⟩⟩),(37,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
def c23:List (Nat×Six Int):=[(3,⟨⟨0,32768,0⟩,⟨0,0,0⟩⟩),(5,⟨⟨0,0,8192⟩,⟨0,0,0⟩⟩),(6,⟨⟨0,(-8192),0⟩,⟨0,0,0⟩⟩),(8,⟨⟨0,0,(-1024)⟩,⟨0,0,0⟩⟩),(9,⟨⟨0,512,0⟩,⟨0,0,0⟩⟩),(11,⟨⟨0,0,128⟩,⟨0,0,0⟩⟩),(14,⟨⟨0,0,(-16)⟩,⟨0,0,0⟩⟩),(38,⟨⟨1,0,0⟩,⟨0,0,0⟩⟩)]
def rows : Array (List (Nat×Six Int)):= #[r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14]
def cols : Array (List (Nat×Six Int)):= #[c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23]
theorem r0_exact:rows[0]?.getD []=r0:=rfl
theorem r1_exact:rows[1]?.getD []=r1:=rfl
theorem r2_exact:rows[2]?.getD []=r2:=rfl
theorem r3_exact:rows[3]?.getD []=r3:=rfl
theorem r4_exact:rows[4]?.getD []=r4:=rfl
theorem r5_exact:rows[5]?.getD []=r5:=rfl
theorem r6_exact:rows[6]?.getD []=r6:=rfl
theorem r7_exact:rows[7]?.getD []=r7:=rfl
theorem r8_exact:rows[8]?.getD []=r8:=rfl
theorem r9_exact:rows[9]?.getD []=r9:=rfl
theorem r10_exact:rows[10]?.getD []=r10:=rfl
theorem r11_exact:rows[11]?.getD []=r11:=rfl
theorem r12_exact:rows[12]?.getD []=r12:=rfl
theorem r13_exact:rows[13]?.getD []=r13:=rfl
theorem r14_exact:rows[14]?.getD []=r14:=rfl
theorem c0_exact:cols[0]?.getD []=c0:=rfl
theorem c1_exact:cols[1]?.getD []=c1:=rfl
theorem c2_exact:cols[2]?.getD []=c2:=rfl
theorem c3_exact:cols[3]?.getD []=c3:=rfl
theorem c4_exact:cols[4]?.getD []=c4:=rfl
theorem c5_exact:cols[5]?.getD []=c5:=rfl
theorem c6_exact:cols[6]?.getD []=c6:=rfl
theorem c7_exact:cols[7]?.getD []=c7:=rfl
theorem c8_exact:cols[8]?.getD []=c8:=rfl
theorem c9_exact:cols[9]?.getD []=c9:=rfl
theorem c10_exact:cols[10]?.getD []=c10:=rfl
theorem c11_exact:cols[11]?.getD []=c11:=rfl
theorem c12_exact:cols[12]?.getD []=c12:=rfl
theorem c13_exact:cols[13]?.getD []=c13:=rfl
theorem c14_exact:cols[14]?.getD []=c14:=rfl
theorem c15_exact:cols[15]?.getD []=c15:=rfl
theorem c16_exact:cols[16]?.getD []=c16:=rfl
theorem c17_exact:cols[17]?.getD []=c17:=rfl
theorem c18_exact:cols[18]?.getD []=c18:=rfl
theorem c19_exact:cols[19]?.getD []=c19:=rfl
theorem c20_exact:cols[20]?.getD []=c20:=rfl
theorem c21_exact:cols[21]?.getD []=c21:=rfl
theorem c22_exact:cols[22]?.getD []=c22:=rfl
theorem c23_exact:cols[23]?.getD []=c23:=rfl
def rowAt (r j:Nat):Six Int:=D6Direct522Data.lookup j (rows[r]?.getD [])
def colAt (j k:Nat):Six Int:=D6Direct522Data.lookup j (cols[k]?.getD [])
def weightAt (j:Nat):Int:=weights[j]?.getD 0
def residual (r k:Nat):Six Int:=rowDotRec (rows[r]?.getD []) weightAt (fun j=>colAt j k)
theorem residual_slim_eq (r k:Nat)(R C:List (Nat×Six Int))(hr:rows[r]?.getD []=R)(hc:cols[k]?.getD []=C):
 residual r k=D6Direct522Slim.sparseDot R weightAt (fun j=>D6Direct522Data.lookup j C):=by unfold residual colAt;rw [hr,hc,D6Direct522Slim.sparseDot_exact]
#print axioms residual_slim_eq
end D6Direct570Data
