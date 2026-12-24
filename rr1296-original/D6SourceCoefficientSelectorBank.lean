import D6SourceCoefficientOptimizedLiteral
namespace AtlasD6SourceMultiCRT
def prefixCap (k:Nat):Nat:=min (2^k) 1296
def prefixParent (k:Nat)(j:Fin (prefixCap (k+1))):Fin (prefixCap k):=
 ⟨j.val % 2^k,by
   have h1: j.val % 2^k < 2^k:=Nat.mod_lt _ (by positivity)
   have h2: j.val <1296:=lt_of_lt_of_le j.isLt (Nat.min_le_right _ _)
   exact lt_min h1 (lt_of_le_of_lt (Nat.mod_le _ _) h2)⟩
theorem prefix_mod_lim (v:Fin 364→ℤ)(j k:Nat):
 selectorPrefix v (j % 2^k) k=selectorPrefix v j k:=by
 rw [selectorPrefix_prod,selectorPrefix_prod]
 apply Finset.prod_congr rfl
 intro h hh
 have hlt:=Finset.mem_range.mp hh
 simp [bitFactor,Nat.testBit_mod_two_pow,hlt]
def factorBank (v:Fin 364→ℤ):Vector (ℤ×ℤ) 11:=
 Vector.ofFn fun h=>let a:=v ⟨327+h.val,by omega⟩; (1-a,a)
def factorRead (b:Vector (ℤ×ℤ) 11)(j h:Nat):ℤ:=
 let a:=b[h%11]'(Nat.mod_lt _ (by decide))
 if j.testBit h then a.2 else a.1
theorem factorRead_eq (v:Fin 364→ℤ)(j h:Nat):
 factorRead (factorBank v) j h=bitFactor v j h:=by
 simp [factorRead,factorBank,bitFactor]
def prefixBankCore (b:Vector (ℤ×ℤ) 11): (k:Nat)→Vector ℤ (prefixCap k)
 | 0=>Vector.ofFn fun _=>1
 | k+1=>
   let prev:=prefixBankCore b k
   Vector.ofFn fun j=>if k=0 then factorRead b j.val k
    else prev[(prefixParent k j).val]'(prefixParent k j).isLt * factorRead b j.val k
def prefixBank (v:Fin 364→ℤ)(k:Nat):Vector ℤ (prefixCap k):=
 let b:=factorBank v
 prefixBankCore b k
theorem prefixBankCore_exact (v:Fin 364→ℤ)(k:Nat)(j:Fin (prefixCap k)):
 (prefixBankCore (factorBank v) k)[j.val]'j.isLt=selectorPrefix v j.val k:=by
 induction k with
 | zero=>simp [prefixBankCore,selectorPrefix]
 | succ k ih=>
   simp only [prefixBankCore,Vector.getElem_ofFn,selectorPrefix,factorRead_eq]
   split
   · rename_i h
     subst k
     simp [selectorPrefix]
   · rw [ih (prefixParent k j)]
     simp only [prefixParent,prefix_mod_lim]
theorem prefixBankFinal (v:Fin 364→ℤ)(j:Fin 1296):
 (prefixBank v 11)[j.val]'(by exact j.isLt)=atlasSelector v j.val:=by
 exact (prefixBankCore_exact v 11 ⟨j.val,by exact j.isLt⟩).trans (selectorPrefix_full v j.val)
#print axioms prefix_mod_lim
#print axioms factorRead_eq
#print axioms prefixBankCore_exact
#print axioms prefixBankFinal
end AtlasD6SourceMultiCRT

