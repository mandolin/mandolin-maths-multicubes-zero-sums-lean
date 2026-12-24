import D6SourceSevenUnit2DAGNeg
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
theorem unit2DAGNeg_seed2small (x v z rr l:R):unit2DAGNeg x v z rr l=seed2small (u2Negc79 x v z rr l) (u2Negc80 x v z rr l) (u2Negc100 x v z rr l) (u2Negc104 x v z rr l) (u2Negc134 x v z rr l) (u2Negc109 x v z rr l) (u2Negc112 x v z rr l) (u2Negc137 x v z rr l) (u2Negc138 x v z rr l) (u2Negc139 x v z rr l) (u2Negc141 x v z rr l) (u2Negc142 x v z rr l) (u2Negc143 x v z rr l):=by
 unfold unit2DAGNeg seed2small norm16 psi16
 funext k
 fin_cases k <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,u2Negc144,u2Negc145,u2Negc146,u2Negc147,u2Negc148,u2Negc149,u2Negc150,u2Negc151,u2Negc152,u2Negc153,u2Negc154,u2Negc155,u2Negc156,u2Negc157,u2Negc158,u2Negc159,u2Negc160,u2Negc161,u2Negc162,u2Negc163,u2Negc164,u2Negc165,u2Negc166,u2Negc167,u2Negc168,u2Negc169,u2Negc170,u2Negc171,u2Negc172,u2Negc173,u2Negc174,u2Negc175,u2Negc176,u2Negc177,u2Negc178,u2Negc179,u2Negc180,u2Negc181,u2Negc182,u2Negc183,u2Negc184,u2Negc185,u2Negc186,u2Negc187,u2Negc188,u2Negc189,u2Negc190,u2Negc191,u2Negc192,u2Negc193,u2Negc194,u2Negc195,u2Negc196,u2Negc197,u2Negc198,u2Negc199,u2Negc200,u2Negc201,u2Negc202,u2Negc203,u2Negc204,u2Negc205,u2Negc206,u2Negc207,u2Negc208,u2Negc209,u2Negc210,u2Negc211,u2Negc212,u2Negc213,u2Negc214,u2Negc215,u2Negc216,u2Negc217,u2Negc218,u2Negc219,u2Negc220,u2Negc221,u2Negc222,u2Negc223,u2Negc224,u2Negc225,u2Negc226,u2Negc227,u2Negc228,u2Negc229,u2Negc230,u2Negc231,u2Negc232,u2Negc233,u2Negc234,u2Negc235,u2Negc236,u2Negc237,u2Negc238,u2Negc239,u2Negc240,u2Negc241,u2Negc242,u2Negc243,u2Negc244,u2Negc245,u2Negc246,u2Negc247,u2Negc248,u2Negc249,u2Negc250,u2Negc251,u2Negc252,u2Negc253,u2Negc254,u2Negc255,u2Negc256,u2Negc257,u2Negc258,u2Negc259,u2Negc260,u2Negc261,u2Negc262,u2Negc263,u2Negc264,u2Negc265,u2Negc266,u2Negc267,u2Negc268,u2Negc269,u2Negc270,u2Negc271,u2Negc272,u2Negc273,u2Negc274,u2Negc275,u2Negc276,u2Negc277,u2Negc278,u2Negc279,u2Negc280,u2Negc281,u2Negc282,u2Negc283] <;> ring
theorem unit2SmallNeg_zero (h8:(8:R)=0)(x v z rr l:R):seed2small (u2Negc79 x v z rr l) (u2Negc80 x v z rr l) (u2Negc100 x v z rr l) (u2Negc104 x v z rr l) (u2Negc134 x v z rr l) (u2Negc109 x v z rr l) (u2Negc112 x v z rr l) (u2Negc137 x v z rr l) (u2Negc138 x v z rr l) (u2Negc139 x v z rr l) (u2Negc141 x v z rr l) (u2Negc142 x v z rr l) (u2Negc143 x v z rr l)=0:=by
 rw [←unit2DAGNeg_seed2small]
 exact unit2DAGNeg_zero h8 x v z rr l
#print axioms unit2DAGNeg_seed2small
#print axioms unit2SmallNeg_zero
end AtlasD6SevenActual
