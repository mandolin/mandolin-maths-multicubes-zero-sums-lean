import D6SourceSevenUnit2DAGPos
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
theorem unit2DAGPos_seed2small (x v z rr l:R):unit2DAGPos x v z rr l=seed2small (u2Posc79 x v z rr l) (u2Posc80 x v z rr l) (u2Posc100 x v z rr l) (u2Posc104 x v z rr l) (u2Posc134 x v z rr l) (u2Posc109 x v z rr l) (u2Posc112 x v z rr l) (u2Posc137 x v z rr l) (u2Posc138 x v z rr l) (u2Posc139 x v z rr l) (u2Posc141 x v z rr l) (u2Posc142 x v z rr l) (u2Posc143 x v z rr l):=by
 unfold unit2DAGPos seed2small norm16 psi16
 funext k
 fin_cases k <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,u2Posc144,u2Posc145,u2Posc146,u2Posc147,u2Posc148,u2Posc149,u2Posc150,u2Posc151,u2Posc152,u2Posc153,u2Posc154,u2Posc155,u2Posc156,u2Posc157,u2Posc158,u2Posc159,u2Posc160,u2Posc161,u2Posc162,u2Posc163,u2Posc164,u2Posc165,u2Posc166,u2Posc167,u2Posc168,u2Posc169,u2Posc170,u2Posc171,u2Posc172,u2Posc173,u2Posc174,u2Posc175,u2Posc176,u2Posc177,u2Posc178,u2Posc179,u2Posc180,u2Posc181,u2Posc182,u2Posc183,u2Posc184,u2Posc185,u2Posc186,u2Posc187,u2Posc188,u2Posc189,u2Posc190,u2Posc191,u2Posc192,u2Posc193,u2Posc194,u2Posc195,u2Posc196,u2Posc197,u2Posc198,u2Posc199,u2Posc200,u2Posc201,u2Posc202,u2Posc203,u2Posc204,u2Posc205,u2Posc206,u2Posc207,u2Posc208,u2Posc209,u2Posc210,u2Posc211,u2Posc212,u2Posc213,u2Posc214,u2Posc215,u2Posc216,u2Posc217,u2Posc218,u2Posc219,u2Posc220,u2Posc221,u2Posc222,u2Posc223,u2Posc224,u2Posc225,u2Posc226,u2Posc227,u2Posc228,u2Posc229,u2Posc230,u2Posc231,u2Posc232,u2Posc233,u2Posc234,u2Posc235,u2Posc236,u2Posc237,u2Posc238,u2Posc239,u2Posc240,u2Posc241,u2Posc242,u2Posc243,u2Posc244,u2Posc245,u2Posc246,u2Posc247,u2Posc248,u2Posc249,u2Posc250,u2Posc251,u2Posc252,u2Posc253,u2Posc254,u2Posc255,u2Posc256,u2Posc257,u2Posc258,u2Posc259,u2Posc260,u2Posc261,u2Posc262,u2Posc263,u2Posc264,u2Posc265,u2Posc266,u2Posc267,u2Posc268,u2Posc269,u2Posc270,u2Posc271,u2Posc272,u2Posc273,u2Posc274,u2Posc275,u2Posc276,u2Posc277,u2Posc278,u2Posc279,u2Posc280,u2Posc281,u2Posc282,u2Posc283] <;> ring
theorem unit2SmallPos_zero (h8:(8:R)=0)(x v z rr l:R):seed2small (u2Posc79 x v z rr l) (u2Posc80 x v z rr l) (u2Posc100 x v z rr l) (u2Posc104 x v z rr l) (u2Posc134 x v z rr l) (u2Posc109 x v z rr l) (u2Posc112 x v z rr l) (u2Posc137 x v z rr l) (u2Posc138 x v z rr l) (u2Posc139 x v z rr l) (u2Posc141 x v z rr l) (u2Posc142 x v z rr l) (u2Posc143 x v z rr l)=0:=by
 rw [←unit2DAGPos_seed2small]
 exact unit2DAGPos_zero h8 x v z rr l
#print axioms unit2DAGPos_seed2small
#print axioms unit2SmallPos_zero
end AtlasD6SevenActual
