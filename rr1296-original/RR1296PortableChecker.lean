import RR1296PortableMother
namespace RR1296Portable
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

-- Same old linear label convention: k = 81*m+t; little-endian binary/trit digits.
def flag (k j : Nat) : Nat := (k/81)/2^j%2
def trit (k j : Nat) : Nat := (k%81)/3^j%3
def weight (k : Nat) : Nat :=
  3*flag k 0+3*flag k 1+6*flag k 2+6*flag k 3+
  trit k 0+2*trit k 1+4*trit k 2+4*trit k 3
def tagH (k : Nat) := (11+weight k)/3
def tagN (k : Nat) := 6+tagH k
def tagL (k : Nat) := 3*tagH k-9-weight k

def selectedRows (k g : Nat) : Nat :=
  let step := ([3,3,6,6,1,2,4,4,1] : List Nat)[g]?.getD 0
  if g < 4 then step*flag k g
  else if g < 8 then step*trit k (g-4)
  else tagL k

def descriptors (k : Nat) : List (Nat × Nat) :=
  (List.range 9).flatMap fun g => (List.range (selectedRows k g)).map fun h => (g,h)
def monomials (N : Nat) : List (Nat × Nat) :=
  (List.range 3).flatMap fun b => (List.range (N-2*b+1)).map fun a => (a,b)
def nfix (k : Nat) := (descriptors k).length
def rankWidth (k : Nat) := 3*tagN k-3
def desc (k r : Nat) : Nat × Nat := (descriptors k)[r]?.getD (0,0)
def adjustedMonomial (k g c : Nat) : Nat × Nat :=
  let m := (monomials (tagN k))[c]?.getD (0,0)
  (if g=1 then m.1+23-tagN k else m.1,m.2)
def masterIndex (k g c : Nat) : Nat :=
  (monomials 23).idxOf (adjustedMonomial k g c)

structure Pack where
  p : Int
  m : Int
  x : Int
  y : Int
  z : Int
  w : Int
  deriving Inhabited, DecidableEq

def residue (a : Pack) : Pack :=
  ⟨a.p%100049,a.m%100049,a.x%100049,a.y%100049,a.z%100049,a.w%100049⟩
def zeroP : Pack := ⟨0,0,0,0,0,0⟩
def oneP : Pack := ⟨1,1,1,0,1,0⟩
def allUnits (a : Pack) : Bool :=
  decide (a.p ≠ 0 ∧ (a.x ≠ 0 ∨ a.y ≠ 0) ∧ a.m ≠ 0 ∧ (a.z ≠ 0 ∨ a.w ≠ 0))

-- This reads the identical old six-lane mother literal, NOT a fresh
-- calculation of raw coefficients. All groups use the old row remainder.
def groupPeriod (g : Nat) : Nat :=
  ([3,3,6,6,2,4,8,8,2] : List Nat)[g]?.getD 1
def motherPack (g h j : Nat) : Pack :=
  let a := RR1296PortableMother.groupData g
  let lane := fun k : Nat => (((a[h % groupPeriod g]?.getD #[])[j]?.getD #[])[k]?.getD 0 : Int)
  residue ⟨lane 0,lane 1,lane 2,lane 3,lane 4,lane 5⟩
def matrixPack (k r c : Nat) : Pack :=
  let d := desc k r
  motherPack d.1 d.2 (masterIndex k d.1 c)

def digit (B x i : Nat) : Nat := x/B^i%B
def leftN (B : Nat) (A : Fin 6 → Nat) (k : Nat) (i : Fin 6) : Nat := digit B (A i) k
def rightN (B f : Nat) (C : Fin 6 → Nat) (k : Nat) (i : Fin 6) : Nat :=
  digit B (C i) (f-1-k)
def natPack (a : Fin 6 → Nat) : Pack :=
  ⟨a 0,a 1,a 2,a 3,a 4,a 5⟩
def pLf (B : Nat) (A : Nat → Fin 6 → Nat) (r k : Nat) : Pack :=
  residue (natPack (leftN B (A r) k))
def pUf (B f : Nat) (C : Nat → Fin 6 → Nat) (k c : Nat) : Pack :=
  residue (natPack (rightN B f (C c) k))
def radixVal (B f A C : Nat) : Nat := (A*C)/B^(f-1)%B
def radixChannels (B f : Nat) (L U : Fin 6 → Nat) : Pack :=
  let d : Fin 6 → Fin 6 → Int := fun i j => (radixVal B f (L i) (U j) : Int)
  ⟨d 0 0,d 1 1,d 2 2-d 3 3,d 2 3+d 3 2-d 3 3,d 4 4-d 5 5,d 4 5+d 5 4-d 5 5⟩
def nextCol (J : Nat → Nat) (t : Nat) : Nat := if t=0 then 0 else J (t-1)+1
def swap {f : Nat} (a b r : Fin f) : Fin f :=
  if r=a then b else if r=b then a else r
def kFin (hf : 0<f) (K : Nat → Nat) (t : Fin f) : Fin f :=
  ⟨K t.val%f,Nat.mod_lt _ hf⟩
def colAt (hn : 0<n) (j : Nat) : Fin n := ⟨j%n,Nat.mod_lt _ hn⟩

structure Data (f n : Nat) where
  A : Nat → Fin 6 → Nat
  C : Nat → Fin 6 → Nat
  P : Fin f → Fin f
  O : Nat → Fin f → Fin f
  J : Nat → Nat
  K : Nat → Nat
  Q : Fin n → Fin n
  Qi : Fin n → Fin n
  keep : Fin 24 → Nat

def splitL (h : f+24=n) (k : Fin f) : Fin n := ⟨k.val,by omega⟩
def splitR (h : f+24=n) (k : Fin 24) : Fin n := ⟨f+k.val,by omega⟩

def FinitePlanChecks (hf:0<f) (L U:Nat→Nat→Pack)
  (J K:Nat→Nat) (O:Nat→Fin f→Fin f) (n:Nat) : Prop :=
  (∀ t:Fin f,J t.val<n) ∧
  (∀ a b:Fin f,a.val<b.val→J a.val<J b.val) ∧
  (∀ t:Fin f,t.val≤K t.val∧K t.val<f) ∧
  (∀ t:Fin f,O t.val (kFin hf K t)=t) ∧
  (∀ t r:Fin f,O (t.val+1) r=O t.val (swap t (kFin hf K t) r)) ∧
  (∀ t r:Fin f,t.val≤r.val→r.val<K t.val→(L (O t.val r).val t.val).p=0) ∧
  (∀ t:Fin f,allUnits (U t.val (J t.val))=true) ∧
  (∀ t a:Fin f,t.val<a.val→U a.val (J t.val)=zeroP) ∧
  (∀ t:Fin f,∀ c:Fin n,nextCol J t.val≤c.val→c.val<J t.val→
    ∀ a:Fin f,t.val≤a.val→(U a.val c.val).p=0)
def FiniteLowerChecks (L:Nat→Nat→Pack) (f:Nat) : Prop :=
  (∀ r:Fin f,L r.val r.val=oneP) ∧ (∀ r a:Fin f,r.val<a.val→L r.val a.val=zeroP)

def PackedProbeChecks (k B p : Nat) (d : Data f n) (m : Nat) : Prop :=
  (∀ r:Fin f,∀ j:Fin 6,d.A r.val j<B^f) ∧
  (∀ c:Fin n,c.val<m→∀ j:Fin 6,d.C c.val j<B^f) ∧
  (∀ r t:Fin f,∀ j:Fin 6,leftN B (d.A r.val) t.val j≤p) ∧
  (∀ c:Fin n,c.val<m→∀ t:Fin f,∀ j:Fin 6,rightN B f (d.C c.val) t.val j≤p) ∧
  (∀ r:Fin f,∀ c:Fin n,c.val<m→
    matrixPack k (d.P r).val c.val=residue (radixChannels B f (d.A r.val) (d.C c.val)))

-- Match old eleven conjuncts, with f and n deliberately generic.
-- The label dimensions are required to agree in the eventual old-library bridge.
def ProbeChecks (k B p : Nat) (hf : 0<f) (hn:0<n) (hwidth:f+24=n)
  (d:Data f n) : Prop :=
  (∀ r:Fin f,d.O 0 (d.P r)=r) ∧
  (∀ r:Fin f,d.P (d.O 0 r)=r) ∧
  FinitePlanChecks hf (pLf B d.A) (pUf B f d.C) d.J d.K d.O n ∧
  FiniteLowerChecks (pLf B d.A) f ∧
  nextCol d.J f≤n ∧
  PackedProbeChecks k B p d (nextCol d.J f) ∧
  (∀ c:Fin n,d.Qi (d.Q c)=c) ∧
  (∀ c:Fin n,d.Q (d.Qi c)=c) ∧
  (∀ j:Fin f,d.Q (splitL hwidth j)=colAt hn (d.J j.val)) ∧
  (∀ j:Fin 24,(d.Q (splitR hwidth j)).val=d.keep j) ∧
  (∀ a c:Fin 24,a.val<c.val→d.keep a<d.keep c)

-- Explicit finite universal decision avoids depending on Mathlib Fintype instances.
def finForallDecidable : (n : Nat) → (p : Fin n → Prop) →
    ((i : Fin n) → Decidable (p i)) → Decidable (∀ i, p i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | n+1, p, d =>
    match d 0, finForallDecidable n (fun i => p i.succ) (fun i => d i.succ) with
    | isTrue h0, isTrue hs => isTrue (fun i => Fin.cases h0 hs i)
    | isFalse h0, _ => isFalse (fun h => h0 (h 0))
    | _, isFalse hs => isFalse (fun h => hs (fun i => h i.succ))

local instance (p : Fin n → Prop) [d : (i : Fin n) → Decidable (p i)] :
    Decidable (∀ i, p i) := finForallDecidable n p d
instance (hf:0<f) (L U:Nat→Nat→Pack) (J K:Nat→Nat) (O:Nat→Fin f→Fin f) (n:Nat) :
  Decidable (FinitePlanChecks hf L U J K O n) := by
  unfold FinitePlanChecks
  infer_instance
instance (L:Nat→Nat→Pack) (f:Nat) : Decidable (FiniteLowerChecks L f) := by
  unfold FiniteLowerChecks
  infer_instance
instance (k B p:Nat) (d:Data f n) (m:Nat) : Decidable (PackedProbeChecks k B p d m) := by
  unfold PackedProbeChecks
  infer_instance
instance (k B p:Nat) (hf:0<f)(hn:0<n)(hwidth:f+24=n)(d:Data f n) :
  Decidable (ProbeChecks k B p hf hn hwidth d) := by
  unfold ProbeChecks
  infer_instance

-- Label dimension claims are kept as a separate *finite* proposition.
-- No lemma claiming all labels or old matrix equality is supplied in this candidate.
def LabelDimensions (k : Nat) (f n : Nat) : Prop :=
  k<1296 ∧ f=nfix k ∧ n=rankWidth k ∧ f+24=n
end RR1296Portable