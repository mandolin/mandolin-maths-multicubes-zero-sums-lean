import D6SourceMultiCursor
set_option linter.all false
namespace AtlasD6SourceMultiCursor
def g0Read (same:Bool)(tags:List Bool)(k:Fin 11):Fin (totalRaw same tags):=
 ⟨g0Start same tags+k.val,by
   unfold totalRaw g0Start upperSize
   have hk:=k.isLt
   omega⟩
def invRead (same:Bool)(tags:List Bool)(i:Fin tags.length)(b:Fin 2):Fin (totalRaw same tags):=
 ⟨invStart same tags i.val+b.val,by
   unfold invStart g0Start totalRaw upperSize
   have hi:=i.isLt;have hb:=b.isLt
   omega⟩
def tailRead (same:Bool)(tags:List Bool)(k:Fin 9):Fin (totalRaw same tags):=
 ⟨gTailStart same tags+k.val,by
   unfold gTailStart g0Start totalRaw upperSize
   have hk:=k.isLt
   omega⟩
def alphaRead (same:Bool)(tags:List Bool)(i:Fin tags.length)(k:Fin 42):Fin (totalRaw same tags):=
 ⟨alphaStart same tags i.val+k.val,by
   unfold alphaStart gTailStart g0Start totalRaw upperSize
   have hi:=i.isLt;have hk:=k.isLt
   omega⟩
def phiRead (same:Bool)(tags:List Bool)(k:Fin 33):Fin (totalRaw same tags):=
 ⟨phiStart same tags+k.val,by
   unfold phiStart gTailStart g0Start totalRaw upperSize
   have hk:=k.isLt
   omega⟩
def normRead (same:Bool)(tags:List Bool)(k:Fin 4):Fin (totalRaw same tags):=
 ⟨normStart same tags+k.val,by rw [←cursor_end];have hk:=k.isLt;omega⟩
def alpha0Read (same:Bool)(tags:List Bool)(i:Fin tags.length)(k:Fin 33):Fin (totalRaw same tags):=
 alphaRead same tags i ⟨k.val,by omega⟩
def alphaTailRead (same:Bool)(tags:List Bool)(i:Fin tags.length)(k:Fin 9):Fin (totalRaw same tags):=
 alphaRead same tags i ⟨33+k.val,by omega⟩
theorem invFirstRead_injective (same:Bool)(tags:List Bool):
 Function.Injective (fun i:Fin tags.length=>invRead same tags i 0):=by
 intro i j h
 have he:=congrArg Fin.val h
 simp only [invRead,invStart,Fin.val_zero,add_zero] at he
 apply Fin.ext
 omega
theorem invRead_no_lower (same:Bool)(tags:List Bool)(i:Fin tags.length)(b:Fin 2):
 multiPrefix same tags≤(invRead same tags i b).val:=by
 change multiPrefix same tags ≤ multiPrefix same tags+11+2*i.val+b.val
 omega
theorem normRead_last (same:Bool)(tags:List Bool):
 (normRead same tags 3).val+1=totalRaw same tags:=by
 change normStart same tags+3+1=totalRaw same tags
 simpa [Nat.add_assoc] using cursor_end same tags
#print axioms invFirstRead_injective
#print axioms normRead_last
end AtlasD6SourceMultiCursor
