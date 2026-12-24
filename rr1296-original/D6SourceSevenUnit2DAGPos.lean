import D6SourceSevenUnit2Normalized
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
@[irreducible] def u2Posc0 (x v z rr l:R):R:=x*4
@[irreducible] def u2Posc1 (x v z rr l:R):R:=(u2Posc0 x v z rr l)+1
@[irreducible] def u2Posc2 (x v z rr l:R):R:=v*2
@[irreducible] def u2Posc3 (x v z rr l:R):R:=(u2Posc2 x v z rr l)+1
@[irreducible] def u2Posc4 (x v z rr l:R):R:=rr*2
@[irreducible] def u2Posc5 (x v z rr l:R):R:=(u2Posc4 x v z rr l)+1
@[irreducible] def u2Posc6 (x v z rr l:R):R:=z*2
@[irreducible] def u2Posc7 (x v z rr l:R):R:=l*2
@[irreducible] def u2Posc8 (x v z rr l:R):R:=(u2Posc7 x v z rr l)+1
@[irreducible] def u2Posc9 (x v z rr l:R):R:=(u2Posc1 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc10 (x v z rr l:R):R:=x*3
@[irreducible] def u2Posc11 (x v z rr l:R):R:=x*30
@[irreducible] def u2Posc12 (x v z rr l:R):R:=(u2Posc11 x v z rr l)*x
@[irreducible] def u2Posc13 (x v z rr l:R):R:=(u2Posc10 x v z rr l)+(u2Posc12 x v z rr l)
@[irreducible] def u2Posc14 (x v z rr l:R):R:=x*x
@[irreducible] def u2Posc15 (x v z rr l:R):R:=(u2Posc14 x v z rr l)*x
@[irreducible] def u2Posc16 (x v z rr l:R):R:=(u2Posc15 x v z rr l)*160
@[irreducible] def u2Posc17 (x v z rr l:R):R:=(u2Posc13 x v z rr l)+(u2Posc16 x v z rr l)
@[irreducible] def u2Posc18 (x v z rr l:R):R:=x*x
@[irreducible] def u2Posc19 (x v z rr l:R):R:=(u2Posc18 x v z rr l)*(u2Posc18 x v z rr l)
@[irreducible] def u2Posc20 (x v z rr l:R):R:=(u2Posc19 x v z rr l)*480
@[irreducible] def u2Posc21 (x v z rr l:R):R:=(u2Posc17 x v z rr l)+(u2Posc20 x v z rr l)
@[irreducible] def u2Posc22 (x v z rr l:R):R:=x*x
@[irreducible] def u2Posc23 (x v z rr l:R):R:=(u2Posc22 x v z rr l)*(u2Posc22 x v z rr l)
@[irreducible] def u2Posc24 (x v z rr l:R):R:=(u2Posc23 x v z rr l)*x
@[irreducible] def u2Posc25 (x v z rr l:R):R:=(u2Posc24 x v z rr l)*768
@[irreducible] def u2Posc26 (x v z rr l:R):R:=(u2Posc21 x v z rr l)+(u2Posc25 x v z rr l)
@[irreducible] def u2Posc27 (x v z rr l:R):R:=x*x
@[irreducible] def u2Posc28 (x v z rr l:R):R:=(u2Posc27 x v z rr l)*x
@[irreducible] def u2Posc29 (x v z rr l:R):R:=(u2Posc28 x v z rr l)*(u2Posc28 x v z rr l)
@[irreducible] def u2Posc30 (x v z rr l:R):R:=(u2Posc29 x v z rr l)*512
@[irreducible] def u2Posc31 (x v z rr l:R):R:=(u2Posc26 x v z rr l)+(u2Posc30 x v z rr l)
@[irreducible] def u2Posc32 (x v z rr l:R):R:=(u2Posc3 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc33 (x v z rr l:R):R:=(u2Posc32 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc34 (x v z rr l:R):R:=(u2Posc31 x v z rr l)*(u2Posc33 x v z rr l)
@[irreducible] def u2Posc35 (x v z rr l:R):R:=(u2Posc34 x v z rr l)*2
@[irreducible] def u2Posc36 (x v z rr l:R):R:=(u2Posc35 x v z rr l)*(u2Posc35 x v z rr l)
@[irreducible] def u2Posc37 (x v z rr l:R):R:=(u2Posc36 x v z rr l)+1
@[irreducible] def u2Posc38 (x v z rr l:R):R:=(u2Posc37 x v z rr l)*3
@[irreducible] def u2Posc39 (x v z rr l:R):R:=(u2Posc34 x v z rr l)*6
@[irreducible] def u2Posc40 (x v z rr l:R):R:=(u2Posc39 x v z rr l)*(u2Posc34 x v z rr l)
@[irreducible] def u2Posc41 (x v z rr l:R):R:=(u2Posc40 x v z rr l)+1
@[irreducible] def u2Posc42 (x v z rr l:R):R:=(u2Posc3 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc43 (x v z rr l:R):R:=(u2Posc42 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc44 (x v z rr l:R):R:=(u2Posc43 x v z rr l)*(u2Posc5 x v z rr l)
@[irreducible] def u2Posc45 (x v z rr l:R):R:=(u2Posc3 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc46 (x v z rr l:R):R:=(u2Posc45 x v z rr l)+(u2Posc3 x v z rr l)
@[irreducible] def u2Posc47 (x v z rr l:R):R:=(u2Posc46 x v z rr l)+1
@[irreducible] def u2Posc48 (x v z rr l:R):R:=v*(u2Posc47 x v z rr l)
@[irreducible] def u2Posc49 (x v z rr l:R):R:=(u2Posc3 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc50 (x v z rr l:R):R:=(u2Posc49 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc51 (x v z rr l:R):R:=(u2Posc50 x v z rr l)*rr
@[irreducible] def u2Posc52 (x v z rr l:R):R:=(u2Posc48 x v z rr l)+(u2Posc51 x v z rr l)
@[irreducible] def u2Posc53 (x v z rr l:R):R:=(u2Posc41 x v z rr l)*(u2Posc41 x v z rr l)
@[irreducible] def u2Posc54 (x v z rr l:R):R:=(u2Posc41 x v z rr l)+(u2Posc53 x v z rr l)
@[irreducible] def u2Posc55 (x v z rr l:R):R:=(u2Posc54 x v z rr l)+(u2Posc52 x v z rr l)
@[irreducible] def u2Posc56 (x v z rr l:R):R:=(u2Posc52 x v z rr l)*(u2Posc52 x v z rr l)
@[irreducible] def u2Posc57 (x v z rr l:R):R:=(u2Posc55 x v z rr l)+(u2Posc56 x v z rr l)
@[irreducible] def u2Posc58 (x v z rr l:R):R:=(u2Posc57 x v z rr l)*2
@[irreducible] def u2Posc59 (x v z rr l:R):R:=(u2Posc58 x v z rr l)+1
@[irreducible] def u2Posc60 (x v z rr l:R):R:=0-(u2Posc52 x v z rr l)
@[irreducible] def u2Posc61 (x v z rr l:R):R:=(u2Posc41 x v z rr l)+(u2Posc60 x v z rr l)
@[irreducible] def u2Posc62 (x v z rr l:R):R:=(u2Posc61 x v z rr l)*2
@[irreducible] def u2Posc63 (x v z rr l:R):R:=(u2Posc41 x v z rr l)+1
@[irreducible] def u2Posc64 (x v z rr l:R):R:=(u2Posc63 x v z rr l)+(u2Posc52 x v z rr l)
@[irreducible] def u2Posc65 (x v z rr l:R):R:=(u2Posc62 x v z rr l)*(u2Posc64 x v z rr l)
@[irreducible] def u2Posc66 (x v z rr l:R):R:=(u2Posc6 x v z rr l)*(u2Posc35 x v z rr l)
@[irreducible] def u2Posc67 (x v z rr l:R):R:=0-1
@[irreducible] def u2Posc68 (x v z rr l:R):R:=(u2Posc66 x v z rr l)+(u2Posc67 x v z rr l)
@[irreducible] def u2Posc69 (x v z rr l:R):R:=(u2Posc3 x v z rr l)*(u2Posc68 x v z rr l)
@[irreducible] def u2Posc70 (x v z rr l:R):R:=(u2Posc6 x v z rr l)+(u2Posc35 x v z rr l)
@[irreducible] def u2Posc71 (x v z rr l:R):R:=(u2Posc3 x v z rr l)*(u2Posc70 x v z rr l)
@[irreducible] def u2Posc72 (x v z rr l:R):R:=(u2Posc38 x v z rr l)*(u2Posc44 x v z rr l)
@[irreducible] def u2Posc73 (x v z rr l:R):R:=(u2Posc72 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc74 (x v z rr l:R):R:=(u2Posc73 x v z rr l)*(u2Posc9 x v z rr l)
@[irreducible] def u2Posc75 (x v z rr l:R):R:=(u2Posc8 x v z rr l)*(u2Posc44 x v z rr l)
@[irreducible] def u2Posc76 (x v z rr l:R):R:=0-(u2Posc1 x v z rr l)
@[irreducible] def u2Posc77 (x v z rr l:R):R:=(u2Posc76 x v z rr l)*(u2Posc1 x v z rr l)
@[irreducible] def u2Posc78 (x v z rr l:R):R:=(u2Posc77 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc79 (x v z rr l:R):R:=(u2Posc78 x v z rr l)*(u2Posc74 x v z rr l)
@[irreducible] def u2Posc80 (x v z rr l:R):R:=(u2Posc3 x v z rr l)*(u2Posc74 x v z rr l)
@[irreducible] def u2Posc81 (x v z rr l:R):R:=0-(u2Posc75 x v z rr l)
@[irreducible] def u2Posc82 (x v z rr l:R):R:=(u2Posc81 x v z rr l)*(u2Posc69 x v z rr l)
@[irreducible] def u2Posc83 (x v z rr l:R):R:=(u2Posc82 x v z rr l)*(u2Posc9 x v z rr l)
@[irreducible] def u2Posc84 (x v z rr l:R):R:=(u2Posc83 x v z rr l)*(u2Posc74 x v z rr l)
@[irreducible] def u2Posc85 (x v z rr l:R):R:=(u2Posc75 x v z rr l)*(u2Posc69 x v z rr l)
@[irreducible] def u2Posc86 (x v z rr l:R):R:=(u2Posc85 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc87 (x v z rr l:R):R:=(u2Posc86 x v z rr l)*(u2Posc74 x v z rr l)
@[irreducible] def u2Posc88 (x v z rr l:R):R:=(u2Posc38 x v z rr l)+(u2Posc71 x v z rr l)
@[irreducible] def u2Posc89 (x v z rr l:R):R:=(u2Posc75 x v z rr l)*(u2Posc88 x v z rr l)
@[irreducible] def u2Posc90 (x v z rr l:R):R:=(u2Posc89 x v z rr l)*(u2Posc9 x v z rr l)
@[irreducible] def u2Posc91 (x v z rr l:R):R:=0-(u2Posc71 x v z rr l)
@[irreducible] def u2Posc92 (x v z rr l:R):R:=(u2Posc38 x v z rr l)+(u2Posc91 x v z rr l)
@[irreducible] def u2Posc93 (x v z rr l:R):R:=(u2Posc75 x v z rr l)*(u2Posc92 x v z rr l)
@[irreducible] def u2Posc94 (x v z rr l:R):R:=(u2Posc93 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc95 (x v z rr l:R):R:=0-(u2Posc8 x v z rr l)
@[irreducible] def u2Posc96 (x v z rr l:R):R:=(u2Posc95 x v z rr l)*(u2Posc59 x v z rr l)
@[irreducible] def u2Posc97 (x v z rr l:R):R:=(u2Posc96 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc98 (x v z rr l:R):R:=(u2Posc97 x v z rr l)*(u2Posc9 x v z rr l)
@[irreducible] def u2Posc99 (x v z rr l:R):R:=(u2Posc74 x v z rr l)*(u2Posc74 x v z rr l)
@[irreducible] def u2Posc100 (x v z rr l:R):R:=(u2Posc98 x v z rr l)*(u2Posc99 x v z rr l)
@[irreducible] def u2Posc101 (x v z rr l:R):R:=0-(u2Posc8 x v z rr l)
@[irreducible] def u2Posc102 (x v z rr l:R):R:=(u2Posc101 x v z rr l)*(u2Posc65 x v z rr l)
@[irreducible] def u2Posc103 (x v z rr l:R):R:=(u2Posc102 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc104 (x v z rr l:R):R:=(u2Posc103 x v z rr l)*(u2Posc74 x v z rr l)
@[irreducible] def u2Posc105 (x v z rr l:R):R:=(u2Posc100 x v z rr l)*(u2Posc100 x v z rr l)
@[irreducible] def u2Posc106 (x v z rr l:R):R:=(u2Posc79 x v z rr l)*(u2Posc80 x v z rr l)
@[irreducible] def u2Posc107 (x v z rr l:R):R:=(u2Posc106 x v z rr l)*(u2Posc104 x v z rr l)
@[irreducible] def u2Posc108 (x v z rr l:R):R:=(u2Posc107 x v z rr l)*(u2Posc104 x v z rr l)
@[irreducible] def u2Posc109 (x v z rr l:R):R:=(u2Posc105 x v z rr l)+(u2Posc108 x v z rr l)
@[irreducible] def u2Posc110 (x v z rr l:R):R:=(u2Posc74 x v z rr l)*(u2Posc74 x v z rr l)
@[irreducible] def u2Posc111 (x v z rr l:R):R:=(u2Posc110 x v z rr l)*(u2Posc74 x v z rr l)
@[irreducible] def u2Posc112 (x v z rr l:R):R:=(u2Posc34 x v z rr l)*(u2Posc111 x v z rr l)
@[irreducible] def u2Posc113 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*6
@[irreducible] def u2Posc114 (x v z rr l:R):R:=(u2Posc113 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc115 (x v z rr l:R):R:=(u2Posc114 x v z rr l)*(u2Posc74 x v z rr l)
@[irreducible] def u2Posc116 (x v z rr l:R):R:=(u2Posc115 x v z rr l)*(u2Posc75 x v z rr l)
@[irreducible] def u2Posc117 (x v z rr l:R):R:=(u2Posc116 x v z rr l)*(u2Posc75 x v z rr l)
@[irreducible] def u2Posc118 (x v z rr l:R):R:=(u2Posc117 x v z rr l)*(u2Posc9 x v z rr l)
@[irreducible] def u2Posc119 (x v z rr l:R):R:=(u2Posc118 x v z rr l)*(u2Posc9 x v z rr l)
@[irreducible] def u2Posc120 (x v z rr l:R):R:=(u2Posc119 x v z rr l)*(u2Posc38 x v z rr l)
@[irreducible] def u2Posc121 (x v z rr l:R):R:=(u2Posc120 x v z rr l)*(u2Posc71 x v z rr l)
@[irreducible] def u2Posc122 (x v z rr l:R):R:=0-(u2Posc121 x v z rr l)
@[irreducible] def u2Posc123 (x v z rr l:R):R:=(u2Posc109 x v z rr l)+(u2Posc122 x v z rr l)
@[irreducible] def u2Posc124 (x v z rr l:R):R:=(u2Posc9 x v z rr l)*(u2Posc9 x v z rr l)
@[irreducible] def u2Posc125 (x v z rr l:R):R:=(u2Posc124 x v z rr l)*(u2Posc9 x v z rr l)
@[irreducible] def u2Posc126 (x v z rr l:R):R:=(u2Posc125 x v z rr l)*(-3)
@[irreducible] def u2Posc127 (x v z rr l:R):R:=(u2Posc74 x v z rr l)*(u2Posc74 x v z rr l)
@[irreducible] def u2Posc128 (x v z rr l:R):R:=(u2Posc127 x v z rr l)*(u2Posc74 x v z rr l)
@[irreducible] def u2Posc129 (x v z rr l:R):R:=(u2Posc126 x v z rr l)*(u2Posc128 x v z rr l)
@[irreducible] def u2Posc130 (x v z rr l:R):R:=(u2Posc129 x v z rr l)*(u2Posc75 x v z rr l)
@[irreducible] def u2Posc131 (x v z rr l:R):R:=(u2Posc130 x v z rr l)*(u2Posc75 x v z rr l)
@[irreducible] def u2Posc132 (x v z rr l:R):R:=(u2Posc131 x v z rr l)*(u2Posc69 x v z rr l)
@[irreducible] def u2Posc133 (x v z rr l:R):R:=(u2Posc132 x v z rr l)*(u2Posc3 x v z rr l)
@[irreducible] def u2Posc134 (x v z rr l:R):R:=(u2Posc133 x v z rr l)*(u2Posc38 x v z rr l)
@[irreducible] def u2Posc135 (x v z rr l:R):R:=0-(u2Posc79 x v z rr l)
@[irreducible] def u2Posc136 (x v z rr l:R):R:=(u2Posc135 x v z rr l)*(u2Posc94 x v z rr l)
@[irreducible] def u2Posc137 (x v z rr l:R):R:=(u2Posc136 x v z rr l)*(u2Posc123 x v z rr l)
@[irreducible] def u2Posc138 (x v z rr l:R):R:=(u2Posc134 x v z rr l)*(u2Posc84 x v z rr l)
@[irreducible] def u2Posc139 (x v z rr l:R):R:=(u2Posc134 x v z rr l)*(u2Posc90 x v z rr l)
@[irreducible] def u2Posc140 (x v z rr l:R):R:=(u2Posc80 x v z rr l)*(u2Posc90 x v z rr l)
@[irreducible] def u2Posc141 (x v z rr l:R):R:=(u2Posc140 x v z rr l)*(u2Posc123 x v z rr l)
@[irreducible] def u2Posc142 (x v z rr l:R):R:=(u2Posc134 x v z rr l)*(u2Posc87 x v z rr l)
@[irreducible] def u2Posc143 (x v z rr l:R):R:=(u2Posc134 x v z rr l)*(u2Posc94 x v z rr l)
@[irreducible] def u2Posc144 (x v z rr l:R):R:=(u2Posc137 x v z rr l)*(u2Posc137 x v z rr l)
@[irreducible] def u2Posc145 (x v z rr l:R):R:=(u2Posc144 x v z rr l)*(u2Posc137 x v z rr l)
@[irreducible] def u2Posc146 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*2
@[irreducible] def u2Posc147 (x v z rr l:R):R:=(u2Posc138 x v z rr l)*(u2Posc138 x v z rr l)
@[irreducible] def u2Posc148 (x v z rr l:R):R:=(u2Posc147 x v z rr l)*(u2Posc138 x v z rr l)
@[irreducible] def u2Posc149 (x v z rr l:R):R:=(u2Posc146 x v z rr l)*(u2Posc148 x v z rr l)
@[irreducible] def u2Posc150 (x v z rr l:R):R:=(u2Posc145 x v z rr l)+(u2Posc149 x v z rr l)
@[irreducible] def u2Posc151 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*4
@[irreducible] def u2Posc152 (x v z rr l:R):R:=(u2Posc151 x v z rr l)*(u2Posc112 x v z rr l)
@[irreducible] def u2Posc153 (x v z rr l:R):R:=(u2Posc139 x v z rr l)*(u2Posc139 x v z rr l)
@[irreducible] def u2Posc154 (x v z rr l:R):R:=(u2Posc153 x v z rr l)*(u2Posc139 x v z rr l)
@[irreducible] def u2Posc155 (x v z rr l:R):R:=(u2Posc152 x v z rr l)*(u2Posc154 x v z rr l)
@[irreducible] def u2Posc156 (x v z rr l:R):R:=(u2Posc150 x v z rr l)+(u2Posc155 x v z rr l)
@[irreducible] def u2Posc157 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*6
@[irreducible] def u2Posc158 (x v z rr l:R):R:=(u2Posc157 x v z rr l)*(u2Posc137 x v z rr l)
@[irreducible] def u2Posc159 (x v z rr l:R):R:=(u2Posc158 x v z rr l)*(u2Posc138 x v z rr l)
@[irreducible] def u2Posc160 (x v z rr l:R):R:=(u2Posc159 x v z rr l)*(u2Posc139 x v z rr l)
@[irreducible] def u2Posc161 (x v z rr l:R):R:=0-(u2Posc160 x v z rr l)
@[irreducible] def u2Posc162 (x v z rr l:R):R:=(u2Posc156 x v z rr l)+(u2Posc161 x v z rr l)
@[irreducible] def u2Posc163 (x v z rr l:R):R:=(u2Posc80 x v z rr l)*(u2Posc162 x v z rr l)
@[irreducible] def u2Posc164 (x v z rr l:R):R:=(u2Posc141 x v z rr l)*(u2Posc141 x v z rr l)
@[irreducible] def u2Posc165 (x v z rr l:R):R:=(u2Posc164 x v z rr l)*(u2Posc137 x v z rr l)
@[irreducible] def u2Posc166 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*2
@[irreducible] def u2Posc167 (x v z rr l:R):R:=(u2Posc166 x v z rr l)*(u2Posc142 x v z rr l)
@[irreducible] def u2Posc168 (x v z rr l:R):R:=(u2Posc167 x v z rr l)*(u2Posc142 x v z rr l)
@[irreducible] def u2Posc169 (x v z rr l:R):R:=(u2Posc168 x v z rr l)*(u2Posc138 x v z rr l)
@[irreducible] def u2Posc170 (x v z rr l:R):R:=(u2Posc165 x v z rr l)+(u2Posc169 x v z rr l)
@[irreducible] def u2Posc171 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*4
@[irreducible] def u2Posc172 (x v z rr l:R):R:=(u2Posc171 x v z rr l)*(u2Posc112 x v z rr l)
@[irreducible] def u2Posc173 (x v z rr l:R):R:=(u2Posc172 x v z rr l)*(u2Posc143 x v z rr l)
@[irreducible] def u2Posc174 (x v z rr l:R):R:=(u2Posc173 x v z rr l)*(u2Posc143 x v z rr l)
@[irreducible] def u2Posc175 (x v z rr l:R):R:=(u2Posc174 x v z rr l)*(u2Posc139 x v z rr l)
@[irreducible] def u2Posc176 (x v z rr l:R):R:=(u2Posc170 x v z rr l)+(u2Posc175 x v z rr l)
@[irreducible] def u2Posc177 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*2
@[irreducible] def u2Posc178 (x v z rr l:R):R:=(u2Posc141 x v z rr l)*(u2Posc142 x v z rr l)
@[irreducible] def u2Posc179 (x v z rr l:R):R:=(u2Posc178 x v z rr l)*(u2Posc139 x v z rr l)
@[irreducible] def u2Posc180 (x v z rr l:R):R:=(u2Posc141 x v z rr l)*(u2Posc143 x v z rr l)
@[irreducible] def u2Posc181 (x v z rr l:R):R:=(u2Posc180 x v z rr l)*(u2Posc138 x v z rr l)
@[irreducible] def u2Posc182 (x v z rr l:R):R:=(u2Posc179 x v z rr l)+(u2Posc181 x v z rr l)
@[irreducible] def u2Posc183 (x v z rr l:R):R:=(u2Posc142 x v z rr l)*(u2Posc143 x v z rr l)
@[irreducible] def u2Posc184 (x v z rr l:R):R:=(u2Posc183 x v z rr l)*(u2Posc137 x v z rr l)
@[irreducible] def u2Posc185 (x v z rr l:R):R:=(u2Posc182 x v z rr l)+(u2Posc184 x v z rr l)
@[irreducible] def u2Posc186 (x v z rr l:R):R:=(u2Posc177 x v z rr l)*(u2Posc185 x v z rr l)
@[irreducible] def u2Posc187 (x v z rr l:R):R:=0-(u2Posc186 x v z rr l)
@[irreducible] def u2Posc188 (x v z rr l:R):R:=(u2Posc176 x v z rr l)+(u2Posc187 x v z rr l)
@[irreducible] def u2Posc189 (x v z rr l:R):R:=(u2Posc188 x v z rr l)*3
@[irreducible] def u2Posc190 (x v z rr l:R):R:=(u2Posc79 x v z rr l)*(u2Posc189 x v z rr l)
@[irreducible] def u2Posc191 (x v z rr l:R):R:=0-(u2Posc190 x v z rr l)
@[irreducible] def u2Posc192 (x v z rr l:R):R:=(u2Posc163 x v z rr l)+(u2Posc191 x v z rr l)
@[irreducible] def u2Posc193 (x v z rr l:R):R:=(u2Posc137 x v z rr l)*(u2Posc137 x v z rr l)
@[irreducible] def u2Posc194 (x v z rr l:R):R:=(u2Posc193 x v z rr l)*(u2Posc141 x v z rr l)
@[irreducible] def u2Posc195 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*2
@[irreducible] def u2Posc196 (x v z rr l:R):R:=(u2Posc195 x v z rr l)*(u2Posc138 x v z rr l)
@[irreducible] def u2Posc197 (x v z rr l:R):R:=(u2Posc196 x v z rr l)*(u2Posc138 x v z rr l)
@[irreducible] def u2Posc198 (x v z rr l:R):R:=(u2Posc197 x v z rr l)*(u2Posc142 x v z rr l)
@[irreducible] def u2Posc199 (x v z rr l:R):R:=(u2Posc194 x v z rr l)+(u2Posc198 x v z rr l)
@[irreducible] def u2Posc200 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*4
@[irreducible] def u2Posc201 (x v z rr l:R):R:=(u2Posc200 x v z rr l)*(u2Posc112 x v z rr l)
@[irreducible] def u2Posc202 (x v z rr l:R):R:=(u2Posc201 x v z rr l)*(u2Posc139 x v z rr l)
@[irreducible] def u2Posc203 (x v z rr l:R):R:=(u2Posc202 x v z rr l)*(u2Posc139 x v z rr l)
@[irreducible] def u2Posc204 (x v z rr l:R):R:=(u2Posc203 x v z rr l)*(u2Posc143 x v z rr l)
@[irreducible] def u2Posc205 (x v z rr l:R):R:=(u2Posc199 x v z rr l)+(u2Posc204 x v z rr l)
@[irreducible] def u2Posc206 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*2
@[irreducible] def u2Posc207 (x v z rr l:R):R:=(u2Posc137 x v z rr l)*(u2Posc138 x v z rr l)
@[irreducible] def u2Posc208 (x v z rr l:R):R:=(u2Posc207 x v z rr l)*(u2Posc143 x v z rr l)
@[irreducible] def u2Posc209 (x v z rr l:R):R:=(u2Posc137 x v z rr l)*(u2Posc139 x v z rr l)
@[irreducible] def u2Posc210 (x v z rr l:R):R:=(u2Posc209 x v z rr l)*(u2Posc142 x v z rr l)
@[irreducible] def u2Posc211 (x v z rr l:R):R:=(u2Posc208 x v z rr l)+(u2Posc210 x v z rr l)
@[irreducible] def u2Posc212 (x v z rr l:R):R:=(u2Posc138 x v z rr l)*(u2Posc139 x v z rr l)
@[irreducible] def u2Posc213 (x v z rr l:R):R:=(u2Posc212 x v z rr l)*(u2Posc141 x v z rr l)
@[irreducible] def u2Posc214 (x v z rr l:R):R:=(u2Posc211 x v z rr l)+(u2Posc213 x v z rr l)
@[irreducible] def u2Posc215 (x v z rr l:R):R:=(u2Posc206 x v z rr l)*(u2Posc214 x v z rr l)
@[irreducible] def u2Posc216 (x v z rr l:R):R:=0-(u2Posc215 x v z rr l)
@[irreducible] def u2Posc217 (x v z rr l:R):R:=(u2Posc205 x v z rr l)+(u2Posc216 x v z rr l)
@[irreducible] def u2Posc218 (x v z rr l:R):R:=(u2Posc217 x v z rr l)*3
@[irreducible] def u2Posc219 (x v z rr l:R):R:=(u2Posc80 x v z rr l)*(u2Posc218 x v z rr l)
@[irreducible] def u2Posc220 (x v z rr l:R):R:=(u2Posc141 x v z rr l)*(u2Posc141 x v z rr l)
@[irreducible] def u2Posc221 (x v z rr l:R):R:=(u2Posc220 x v z rr l)*(u2Posc141 x v z rr l)
@[irreducible] def u2Posc222 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*2
@[irreducible] def u2Posc223 (x v z rr l:R):R:=(u2Posc142 x v z rr l)*(u2Posc142 x v z rr l)
@[irreducible] def u2Posc224 (x v z rr l:R):R:=(u2Posc223 x v z rr l)*(u2Posc142 x v z rr l)
@[irreducible] def u2Posc225 (x v z rr l:R):R:=(u2Posc222 x v z rr l)*(u2Posc224 x v z rr l)
@[irreducible] def u2Posc226 (x v z rr l:R):R:=(u2Posc221 x v z rr l)+(u2Posc225 x v z rr l)
@[irreducible] def u2Posc227 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*4
@[irreducible] def u2Posc228 (x v z rr l:R):R:=(u2Posc227 x v z rr l)*(u2Posc112 x v z rr l)
@[irreducible] def u2Posc229 (x v z rr l:R):R:=(u2Posc143 x v z rr l)*(u2Posc143 x v z rr l)
@[irreducible] def u2Posc230 (x v z rr l:R):R:=(u2Posc229 x v z rr l)*(u2Posc143 x v z rr l)
@[irreducible] def u2Posc231 (x v z rr l:R):R:=(u2Posc228 x v z rr l)*(u2Posc230 x v z rr l)
@[irreducible] def u2Posc232 (x v z rr l:R):R:=(u2Posc226 x v z rr l)+(u2Posc231 x v z rr l)
@[irreducible] def u2Posc233 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*6
@[irreducible] def u2Posc234 (x v z rr l:R):R:=(u2Posc233 x v z rr l)*(u2Posc141 x v z rr l)
@[irreducible] def u2Posc235 (x v z rr l:R):R:=(u2Posc234 x v z rr l)*(u2Posc142 x v z rr l)
@[irreducible] def u2Posc236 (x v z rr l:R):R:=(u2Posc235 x v z rr l)*(u2Posc143 x v z rr l)
@[irreducible] def u2Posc237 (x v z rr l:R):R:=0-(u2Posc236 x v z rr l)
@[irreducible] def u2Posc238 (x v z rr l:R):R:=(u2Posc232 x v z rr l)+(u2Posc237 x v z rr l)
@[irreducible] def u2Posc239 (x v z rr l:R):R:=(u2Posc79 x v z rr l)*(u2Posc238 x v z rr l)
@[irreducible] def u2Posc240 (x v z rr l:R):R:=0-(u2Posc239 x v z rr l)
@[irreducible] def u2Posc241 (x v z rr l:R):R:=(u2Posc219 x v z rr l)+(u2Posc240 x v z rr l)
@[irreducible] def u2Posc242 (x v z rr l:R):R:=(u2Posc80 x v z rr l)*(u2Posc137 x v z rr l)
@[irreducible] def u2Posc243 (x v z rr l:R):R:=(u2Posc242 x v z rr l)*(u2Posc137 x v z rr l)
@[irreducible] def u2Posc244 (x v z rr l:R):R:=(u2Posc79 x v z rr l)*(u2Posc141 x v z rr l)
@[irreducible] def u2Posc245 (x v z rr l:R):R:=(u2Posc244 x v z rr l)*(u2Posc141 x v z rr l)
@[irreducible] def u2Posc246 (x v z rr l:R):R:=(u2Posc243 x v z rr l)+(u2Posc245 x v z rr l)
@[irreducible] def u2Posc247 (x v z rr l:R):R:=(u2Posc112 x v z rr l)*4
@[irreducible] def u2Posc248 (x v z rr l:R):R:=(u2Posc80 x v z rr l)*(u2Posc138 x v z rr l)
@[irreducible] def u2Posc249 (x v z rr l:R):R:=(u2Posc248 x v z rr l)*(u2Posc139 x v z rr l)
@[irreducible] def u2Posc250 (x v z rr l:R):R:=(u2Posc79 x v z rr l)*(u2Posc142 x v z rr l)
@[irreducible] def u2Posc251 (x v z rr l:R):R:=(u2Posc250 x v z rr l)*(u2Posc143 x v z rr l)
@[irreducible] def u2Posc252 (x v z rr l:R):R:=(u2Posc249 x v z rr l)+(u2Posc251 x v z rr l)
@[irreducible] def u2Posc253 (x v z rr l:R):R:=(u2Posc247 x v z rr l)*(u2Posc252 x v z rr l)
@[irreducible] def u2Posc254 (x v z rr l:R):R:=(u2Posc246 x v z rr l)+(u2Posc253 x v z rr l)
@[irreducible] def u2Posc255 (x v z rr l:R):R:=(u2Posc241 x v z rr l)*(u2Posc100 x v z rr l)
@[irreducible] def u2Posc256 (x v z rr l:R):R:=(u2Posc80 x v z rr l)*(u2Posc192 x v z rr l)
@[irreducible] def u2Posc257 (x v z rr l:R):R:=(u2Posc256 x v z rr l)*(u2Posc104 x v z rr l)
@[irreducible] def u2Posc258 (x v z rr l:R):R:=0-(u2Posc257 x v z rr l)
@[irreducible] def u2Posc259 (x v z rr l:R):R:=(u2Posc255 x v z rr l)+(u2Posc258 x v z rr l)
@[irreducible] def u2Posc260 (x v z rr l:R):R:=(u2Posc259 x v z rr l)*(-3)
@[irreducible] def u2Posc261 (x v z rr l:R):R:=(u2Posc192 x v z rr l)*(u2Posc100 x v z rr l)
@[irreducible] def u2Posc262 (x v z rr l:R):R:=(u2Posc79 x v z rr l)*(u2Posc241 x v z rr l)
@[irreducible] def u2Posc263 (x v z rr l:R):R:=(u2Posc262 x v z rr l)*(u2Posc104 x v z rr l)
@[irreducible] def u2Posc264 (x v z rr l:R):R:=(u2Posc261 x v z rr l)+(u2Posc263 x v z rr l)
@[irreducible] def u2Posc265 (x v z rr l:R):R:=(u2Posc264 x v z rr l)*(-3)
@[irreducible] def u2Posc266 (x v z rr l:R):R:=(u2Posc134 x v z rr l)*(u2Posc134 x v z rr l)
@[irreducible] def u2Posc267 (x v z rr l:R):R:=(u2Posc266 x v z rr l)*(u2Posc134 x v z rr l)
@[irreducible] def u2Posc268 (x v z rr l:R):R:=(u2Posc267 x v z rr l)*4
@[irreducible] def u2Posc269 (x v z rr l:R):R:=(u2Posc268 x v z rr l)*(u2Posc109 x v z rr l)
@[irreducible] def u2Posc270 (x v z rr l:R):R:=(u2Posc269 x v z rr l)*(u2Posc109 x v z rr l)
@[irreducible] def u2Posc271 (x v z rr l:R):R:=(u2Posc270 x v z rr l)*(u2Posc79 x v z rr l)
@[irreducible] def u2Posc272 (x v z rr l:R):R:=(u2Posc271 x v z rr l)+(u2Posc260 x v z rr l)
@[irreducible] def u2Posc273 (x v z rr l:R):R:=(u2Posc270 x v z rr l)*(u2Posc80 x v z rr l)
@[irreducible] def u2Posc274 (x v z rr l:R):R:=(u2Posc273 x v z rr l)+(u2Posc265 x v z rr l)
@[irreducible] def u2Posc275 (x v z rr l:R):R:=(u2Posc270 x v z rr l)*(u2Posc79 x v z rr l)
@[irreducible] def u2Posc276 (x v z rr l:R):R:=0-(u2Posc260 x v z rr l)
@[irreducible] def u2Posc277 (x v z rr l:R):R:=(u2Posc275 x v z rr l)+(u2Posc276 x v z rr l)
@[irreducible] def u2Posc278 (x v z rr l:R):R:=(u2Posc270 x v z rr l)*(u2Posc80 x v z rr l)
@[irreducible] def u2Posc279 (x v z rr l:R):R:=0-(u2Posc265 x v z rr l)
@[irreducible] def u2Posc280 (x v z rr l:R):R:=(u2Posc278 x v z rr l)+(u2Posc279 x v z rr l)
@[irreducible] def u2Posc281 (x v z rr l:R):R:=(u2Posc134 x v z rr l)*(-6)
@[irreducible] def u2Posc282 (x v z rr l:R):R:=(u2Posc281 x v z rr l)*(u2Posc109 x v z rr l)
@[irreducible] def u2Posc283 (x v z rr l:R):R:=(u2Posc282 x v z rr l)*(u2Posc254 x v z rr l)
def unit2DAGPos (x v z rr l:R):Fin 5→R:=![(u2Posc272 x v z rr l),(u2Posc274 x v z rr l),(u2Posc277 x v z rr l),(u2Posc280 x v z rr l),(u2Posc283 x v z rr l)]
variable (h8 : (8:R)=0)
include h8
theorem u2Posc0_zero (x v z rr l:R):(u2Posc0 x v z rr l)=(4*x):=by
 unfold u2Posc0
 ring
theorem u2Posc1_zero (x v z rr l:R):(u2Posc1 x v z rr l)=(4*x+1):=by
 unfold u2Posc1
 rw [u2Posc0_zero h8 x v z rr l] <;> ring
theorem u2Posc2_zero (x v z rr l:R):(u2Posc2 x v z rr l)=(2*v):=by
 unfold u2Posc2
 ring
theorem u2Posc3_zero (x v z rr l:R):(u2Posc3 x v z rr l)=(2*v+1):=by
 unfold u2Posc3
 rw [u2Posc2_zero h8 x v z rr l] <;> ring
theorem u2Posc4_zero (x v z rr l:R):(u2Posc4 x v z rr l)=(2*rr):=by
 unfold u2Posc4
 ring
theorem u2Posc5_zero (x v z rr l:R):(u2Posc5 x v z rr l)=(2*rr+1):=by
 unfold u2Posc5
 rw [u2Posc4_zero h8 x v z rr l] <;> ring
theorem u2Posc6_zero (x v z rr l:R):(u2Posc6 x v z rr l)=(2*z):=by
 unfold u2Posc6
 ring
theorem u2Posc7_zero (x v z rr l:R):(u2Posc7 x v z rr l)=(2*l):=by
 unfold u2Posc7
 ring
theorem u2Posc8_zero (x v z rr l:R):(u2Posc8 x v z rr l)=(2*l+1):=by
 unfold u2Posc8
 rw [u2Posc7_zero h8 x v z rr l] <;> ring
theorem u2Posc9_zero (x v z rr l:R):(u2Posc9 x v z rr l)=(4*x+2*v+1):=by
 unfold u2Posc9
 rw [u2Posc1_zero h8 x v z rr l,u2Posc3_zero h8 x v z rr l] <;> linear_combination (x*v)*h8
theorem u2Posc10_zero (x v z rr l:R):(u2Posc10 x v z rr l)=(3*x):=by
 unfold u2Posc10
 ring
theorem u2Posc11_zero (x v z rr l:R):(u2Posc11 x v z rr l)=(6*x):=by
 unfold u2Posc11
 linear_combination (3*x)*h8
theorem u2Posc12_zero (x v z rr l:R):(u2Posc12 x v z rr l)=(6*x^2):=by
 unfold u2Posc12
 rw [u2Posc11_zero h8 x v z rr l] <;> ring
theorem u2Posc13_zero (x v z rr l:R):(u2Posc13 x v z rr l)=(6*x^2+3*x):=by
 unfold u2Posc13
 rw [u2Posc10_zero h8 x v z rr l,u2Posc12_zero h8 x v z rr l] <;> ring
theorem u2Posc14_zero (x v z rr l:R):(u2Posc14 x v z rr l)=(x^2):=by
 unfold u2Posc14
 ring
theorem u2Posc15_zero (x v z rr l:R):(u2Posc15 x v z rr l)=(x^3):=by
 unfold u2Posc15
 rw [u2Posc14_zero h8 x v z rr l] <;> ring
theorem u2Posc16_zero (x v z rr l:R):(u2Posc16 x v z rr l)=0:=by
 unfold u2Posc16
 rw [u2Posc15_zero h8 x v z rr l] <;> linear_combination (20*x^3)*h8
theorem u2Posc17_zero (x v z rr l:R):(u2Posc17 x v z rr l)=(6*x^2+3*x):=by
 unfold u2Posc17
 rw [u2Posc13_zero h8 x v z rr l,u2Posc16_zero h8 x v z rr l] <;> ring
theorem u2Posc18_zero (x v z rr l:R):(u2Posc18 x v z rr l)=(x^2):=by
 unfold u2Posc18
 ring
theorem u2Posc19_zero (x v z rr l:R):(u2Posc19 x v z rr l)=(x^4):=by
 unfold u2Posc19
 rw [u2Posc18_zero h8 x v z rr l] <;> ring
theorem u2Posc20_zero (x v z rr l:R):(u2Posc20 x v z rr l)=0:=by
 unfold u2Posc20
 rw [u2Posc19_zero h8 x v z rr l] <;> linear_combination (60*x^4)*h8
theorem u2Posc21_zero (x v z rr l:R):(u2Posc21 x v z rr l)=(6*x^2+3*x):=by
 unfold u2Posc21
 rw [u2Posc17_zero h8 x v z rr l,u2Posc20_zero h8 x v z rr l] <;> ring
theorem u2Posc22_zero (x v z rr l:R):(u2Posc22 x v z rr l)=(x^2):=by
 unfold u2Posc22
 ring
theorem u2Posc23_zero (x v z rr l:R):(u2Posc23 x v z rr l)=(x^4):=by
 unfold u2Posc23
 rw [u2Posc22_zero h8 x v z rr l] <;> ring
theorem u2Posc24_zero (x v z rr l:R):(u2Posc24 x v z rr l)=(x^5):=by
 unfold u2Posc24
 rw [u2Posc23_zero h8 x v z rr l] <;> ring
theorem u2Posc25_zero (x v z rr l:R):(u2Posc25 x v z rr l)=0:=by
 unfold u2Posc25
 rw [u2Posc24_zero h8 x v z rr l] <;> linear_combination (96*x^5)*h8
theorem u2Posc26_zero (x v z rr l:R):(u2Posc26 x v z rr l)=(6*x^2+3*x):=by
 unfold u2Posc26
 rw [u2Posc21_zero h8 x v z rr l,u2Posc25_zero h8 x v z rr l] <;> ring
theorem u2Posc27_zero (x v z rr l:R):(u2Posc27 x v z rr l)=(x^2):=by
 unfold u2Posc27
 ring
theorem u2Posc28_zero (x v z rr l:R):(u2Posc28 x v z rr l)=(x^3):=by
 unfold u2Posc28
 rw [u2Posc27_zero h8 x v z rr l] <;> ring
theorem u2Posc29_zero (x v z rr l:R):(u2Posc29 x v z rr l)=(x^6):=by
 unfold u2Posc29
 rw [u2Posc28_zero h8 x v z rr l] <;> ring
theorem u2Posc30_zero (x v z rr l:R):(u2Posc30 x v z rr l)=0:=by
 unfold u2Posc30
 rw [u2Posc29_zero h8 x v z rr l] <;> linear_combination (64*x^6)*h8
theorem u2Posc31_zero (x v z rr l:R):(u2Posc31 x v z rr l)=(6*x^2+3*x):=by
 unfold u2Posc31
 rw [u2Posc26_zero h8 x v z rr l,u2Posc30_zero h8 x v z rr l] <;> ring
theorem u2Posc32_zero (x v z rr l:R):(u2Posc32 x v z rr l)=(4*v^2+4*v+1):=by
 unfold u2Posc32
 rw [u2Posc3_zero h8 x v z rr l] <;> ring
theorem u2Posc33_zero (x v z rr l:R):(u2Posc33 x v z rr l)=(4*v^2+6*v+1):=by
 unfold u2Posc33
 rw [u2Posc32_zero h8 x v z rr l,u2Posc3_zero h8 x v z rr l] <;> linear_combination (v^3+v^2)*h8
theorem u2Posc34_zero (x v z rr l:R):(u2Posc34 x v z rr l)=(4*x^2*v+6*x^2+4*x*v^2+2*x*v+3*x):=by
 unfold u2Posc34
 rw [u2Posc31_zero h8 x v z rr l,u2Posc33_zero h8 x v z rr l] <;> linear_combination (3*x^2*v^2+4*x^2*v+x*v^2+2*x*v)*h8
theorem u2Posc35_zero (x v z rr l:R):(u2Posc35 x v z rr l)=(4*x^2+4*x*v+6*x):=by
 unfold u2Posc35
 rw [u2Posc34_zero h8 x v z rr l] <;> linear_combination (x^2*v+x^2+x*v^2)*h8
theorem u2Posc36_zero (x v z rr l:R):(u2Posc36 x v z rr l)=(4*x^2):=by
 unfold u2Posc36
 rw [u2Posc35_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3*v+6*x^3+2*x^2*v^2+6*x^2*v+4*x^2)*h8
theorem u2Posc37_zero (x v z rr l:R):(u2Posc37 x v z rr l)=(4*x^2+1):=by
 unfold u2Posc37
 rw [u2Posc36_zero h8 x v z rr l] <;> ring
theorem u2Posc38_zero (x v z rr l:R):(u2Posc38 x v z rr l)=(4*x^2+3):=by
 unfold u2Posc38
 rw [u2Posc37_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Posc39_zero (x v z rr l:R):(u2Posc39 x v z rr l)=(4*x^2+4*x*v+2*x):=by
 unfold u2Posc39
 rw [u2Posc34_zero h8 x v z rr l] <;> linear_combination (3*x^2*v+4*x^2+3*x*v^2+x*v+2*x)*h8
theorem u2Posc40_zero (x v z rr l:R):(u2Posc40 x v z rr l)=(6*x^2):=by
 unfold u2Posc40
 rw [u2Posc39_zero h8 x v z rr l,u2Posc34_zero h8 x v z rr l] <;> linear_combination (2*x^4*v+3*x^4+4*x^3*v^2+5*x^3*v+3*x^3+2*x^2*v^3+2*x^2*v^2+2*x^2*v)*h8
theorem u2Posc41_zero (x v z rr l:R):(u2Posc41 x v z rr l)=(6*x^2+1):=by
 unfold u2Posc41
 rw [u2Posc40_zero h8 x v z rr l] <;> ring
theorem u2Posc42_zero (x v z rr l:R):(u2Posc42 x v z rr l)=(4*v^2+4*v+1):=by
 unfold u2Posc42
 rw [u2Posc3_zero h8 x v z rr l] <;> ring
theorem u2Posc43_zero (x v z rr l:R):(u2Posc43 x v z rr l)=(4*v^2+6*v+1):=by
 unfold u2Posc43
 rw [u2Posc42_zero h8 x v z rr l,u2Posc3_zero h8 x v z rr l] <;> linear_combination (v^3+v^2)*h8
theorem u2Posc44_zero (x v z rr l:R):(u2Posc44 x v z rr l)=(4*v^2+4*v*rr+6*v+2*rr+1):=by
 unfold u2Posc44
 rw [u2Posc43_zero h8 x v z rr l,u2Posc5_zero h8 x v z rr l] <;> linear_combination (v^2*rr+v*rr)*h8
theorem u2Posc45_zero (x v z rr l:R):(u2Posc45 x v z rr l)=(4*v^2+4*v+1):=by
 unfold u2Posc45
 rw [u2Posc3_zero h8 x v z rr l] <;> ring
theorem u2Posc46_zero (x v z rr l:R):(u2Posc46 x v z rr l)=(4*v^2+6*v+2):=by
 unfold u2Posc46
 rw [u2Posc45_zero h8 x v z rr l,u2Posc3_zero h8 x v z rr l] <;> ring
theorem u2Posc47_zero (x v z rr l:R):(u2Posc47 x v z rr l)=(4*v^2+6*v+3):=by
 unfold u2Posc47
 rw [u2Posc46_zero h8 x v z rr l] <;> ring
theorem u2Posc48_zero (x v z rr l:R):(u2Posc48 x v z rr l)=(4*v^3+6*v^2+3*v):=by
 unfold u2Posc48
 rw [u2Posc47_zero h8 x v z rr l] <;> ring
theorem u2Posc49_zero (x v z rr l:R):(u2Posc49 x v z rr l)=(4*v^2+4*v+1):=by
 unfold u2Posc49
 rw [u2Posc3_zero h8 x v z rr l] <;> ring
theorem u2Posc50_zero (x v z rr l:R):(u2Posc50 x v z rr l)=(4*v^2+6*v+1):=by
 unfold u2Posc50
 rw [u2Posc49_zero h8 x v z rr l,u2Posc3_zero h8 x v z rr l] <;> linear_combination (v^3+v^2)*h8
theorem u2Posc51_zero (x v z rr l:R):(u2Posc51 x v z rr l)=(4*v^2*rr+6*v*rr+rr):=by
 unfold u2Posc51
 rw [u2Posc50_zero h8 x v z rr l] <;> ring
theorem u2Posc52_zero (x v z rr l:R):(u2Posc52 x v z rr l)=(4*v^3+4*v^2*rr+6*v^2+6*v*rr+3*v+rr):=by
 unfold u2Posc52
 rw [u2Posc48_zero h8 x v z rr l,u2Posc51_zero h8 x v z rr l] <;> ring
theorem u2Posc53_zero (x v z rr l:R):(u2Posc53 x v z rr l)=(4*x^4+4*x^2+1):=by
 unfold u2Posc53
 rw [u2Posc41_zero h8 x v z rr l] <;> linear_combination (4*x^4+x^2)*h8
theorem u2Posc54_zero (x v z rr l:R):(u2Posc54 x v z rr l)=(4*x^4+2*x^2+2):=by
 unfold u2Posc54
 rw [u2Posc41_zero h8 x v z rr l,u2Posc53_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Posc55_zero (x v z rr l:R):(u2Posc55 x v z rr l)=(4*x^4+2*x^2+4*v^3+4*v^2*rr+6*v^2+6*v*rr+3*v+rr+2):=by
 unfold u2Posc55
 rw [u2Posc54_zero h8 x v z rr l,u2Posc52_zero h8 x v z rr l] <;> ring
theorem u2Posc56_zero (x v z rr l:R):(u2Posc56 x v z rr l)=(4*v^4+4*v^3+4*v^2*rr^2+v^2+4*v*rr^2+6*v*rr+rr^2):=by
 unfold u2Posc56
 rw [u2Posc52_zero h8 x v z rr l] <;> linear_combination (2*v^6+4*v^5*rr+6*v^5+2*v^4*rr^2+12*v^4*rr+7*v^4+6*v^3*rr^2+13*v^3*rr+4*v^3+5*v^2*rr^2+6*v^2*rr+v^2+v*rr^2)*h8
theorem u2Posc57_zero (x v z rr l:R):(u2Posc57 x v z rr l)=(4*x^4+2*x^2+4*v^4+4*v^2*rr^2+4*v^2*rr+7*v^2+4*v*rr^2+4*v*rr+3*v+rr^2+rr+2):=by
 unfold u2Posc57
 rw [u2Posc55_zero h8 x v z rr l,u2Posc56_zero h8 x v z rr l] <;> linear_combination (v^3+v*rr)*h8
theorem u2Posc58_zero (x v z rr l:R):(u2Posc58 x v z rr l)=(4*x^2+6*v^2+6*v+2*rr^2+2*rr+4):=by
 unfold u2Posc58
 rw [u2Posc57_zero h8 x v z rr l] <;> linear_combination (x^4+v^4+v^2*rr^2+v^2*rr+v^2+v*rr^2+v*rr)*h8
theorem u2Posc59_zero (x v z rr l:R):(u2Posc59 x v z rr l)=(4*x^2+6*v^2+6*v+2*rr^2+2*rr+5):=by
 unfold u2Posc59
 rw [u2Posc58_zero h8 x v z rr l] <;> ring
theorem u2Posc60_zero (x v z rr l:R):(u2Posc60 x v z rr l)=(4*v^3+4*v^2*rr+2*v^2+2*v*rr+5*v+7*rr):=by
 unfold u2Posc60
 rw [u2Posc52_zero h8 x v z rr l] <;> linear_combination (-v^3-v^2*rr-v^2-v*rr-v-rr)*h8
theorem u2Posc61_zero (x v z rr l:R):(u2Posc61 x v z rr l)=(6*x^2+4*v^3+4*v^2*rr+2*v^2+2*v*rr+5*v+7*rr+1):=by
 unfold u2Posc61
 rw [u2Posc41_zero h8 x v z rr l,u2Posc60_zero h8 x v z rr l] <;> ring
theorem u2Posc62_zero (x v z rr l:R):(u2Posc62 x v z rr l)=(4*x^2+4*v^2+4*v*rr+2*v+6*rr+2):=by
 unfold u2Posc62
 rw [u2Posc61_zero h8 x v z rr l] <;> linear_combination (x^2+v^3+v^2*rr+v+rr)*h8
theorem u2Posc63_zero (x v z rr l:R):(u2Posc63 x v z rr l)=(6*x^2+2):=by
 unfold u2Posc63
 rw [u2Posc41_zero h8 x v z rr l] <;> ring
theorem u2Posc64_zero (x v z rr l:R):(u2Posc64 x v z rr l)=(6*x^2+4*v^3+4*v^2*rr+6*v^2+6*v*rr+3*v+rr+2):=by
 unfold u2Posc64
 rw [u2Posc63_zero h8 x v z rr l,u2Posc52_zero h8 x v z rr l] <;> ring
theorem u2Posc65_zero (x v z rr l:R):(u2Posc65 x v z rr l)=(4*x^2+2*v^2+2*v+6*rr^2+6*rr+4):=by
 unfold u2Posc65
 rw [u2Posc62_zero h8 x v z rr l,u2Posc64_zero h8 x v z rr l] <;> linear_combination (3*x^4+2*x^2*v^3+2*x^2*v^2*rr+6*x^2*v^2+6*x^2*v*rr+3*x^2*v+5*x^2*rr+2*x^2+2*v^5+4*v^4*rr+4*v^4+2*v^3*rr^2+10*v^3*rr+4*v^3+6*v^2*rr^2+9*v^2*rr+3*v^2+5*v*rr^2+5*v*rr+v+rr)*h8
theorem u2Posc66_zero (x v z rr l:R):(u2Posc66 x v z rr l)=(4*x*z):=by
 unfold u2Posc66
 rw [u2Posc6_zero h8 x v z rr l,u2Posc35_zero h8 x v z rr l] <;> linear_combination (x^2*z+x*v*z+x*z)*h8
theorem u2Posc67_zero (x v z rr l:R):(u2Posc67 x v z rr l)=(7):=by
 unfold u2Posc67
 linear_combination (-1)*h8
theorem u2Posc68_zero (x v z rr l:R):(u2Posc68 x v z rr l)=(4*x*z+7):=by
 unfold u2Posc68
 rw [u2Posc66_zero h8 x v z rr l,u2Posc67_zero h8 x v z rr l] <;> ring
theorem u2Posc69_zero (x v z rr l:R):(u2Posc69 x v z rr l)=(4*x*z+6*v+7):=by
 unfold u2Posc69
 rw [u2Posc3_zero h8 x v z rr l,u2Posc68_zero h8 x v z rr l] <;> linear_combination (x*v*z+v)*h8
theorem u2Posc70_zero (x v z rr l:R):(u2Posc70 x v z rr l)=(4*x^2+4*x*v+6*x+2*z):=by
 unfold u2Posc70
 rw [u2Posc6_zero h8 x v z rr l,u2Posc35_zero h8 x v z rr l] <;> ring
theorem u2Posc71_zero (x v z rr l:R):(u2Posc71 x v z rr l)=(4*x^2+6*x+4*v*z+2*z):=by
 unfold u2Posc71
 rw [u2Posc3_zero h8 x v z rr l,u2Posc70_zero h8 x v z rr l] <;> linear_combination (x^2*v+x*v^2+2*x*v)*h8
theorem u2Posc72_zero (x v z rr l:R):(u2Posc72 x v z rr l)=(4*x^2+4*v^2+4*v*rr+2*v+6*rr+3):=by
 unfold u2Posc72
 rw [u2Posc38_zero h8 x v z rr l,u2Posc44_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v*rr+3*x^2*v+x^2*rr+v^2+v*rr+2*v)*h8
theorem u2Posc73_zero (x v z rr l:R):(u2Posc73 x v z rr l)=(4*x^2+6*rr+3):=by
 unfold u2Posc73
 rw [u2Posc72_zero h8 x v z rr l,u2Posc3_zero h8 x v z rr l] <;> linear_combination (x^2*v+v^3+v^2*rr+v^2+2*v*rr+v)*h8
theorem u2Posc74_zero (x v z rr l:R):(u2Posc74 x v z rr l)=(4*x^2+4*x+4*v*rr+6*v+6*rr+3):=by
 unfold u2Posc74
 rw [u2Posc73_zero h8 x v z rr l,u2Posc9_zero h8 x v z rr l] <;> linear_combination (2*x^3+x^2*v+3*x*rr+x+v*rr)*h8
theorem u2Posc75_zero (x v z rr l:R):(u2Posc75 x v z rr l)=(4*v^2+4*v*rr+4*v*l+6*v+4*rr*l+2*rr+2*l+1):=by
 unfold u2Posc75
 rw [u2Posc8_zero h8 x v z rr l,u2Posc44_zero h8 x v z rr l] <;> linear_combination (v^2*l+v*rr*l+v*l)*h8
theorem u2Posc76_zero (x v z rr l:R):(u2Posc76 x v z rr l)=(4*x+7):=by
 unfold u2Posc76
 rw [u2Posc1_zero h8 x v z rr l] <;> linear_combination (-x-1)*h8
theorem u2Posc77_zero (x v z rr l:R):(u2Posc77 x v z rr l)=(7):=by
 unfold u2Posc77
 rw [u2Posc76_zero h8 x v z rr l,u2Posc1_zero h8 x v z rr l] <;> linear_combination (2*x^2+4*x)*h8
theorem u2Posc78_zero (x v z rr l:R):(u2Posc78 x v z rr l)=(6*v+7):=by
 unfold u2Posc78
 rw [u2Posc77_zero h8 x v z rr l,u2Posc3_zero h8 x v z rr l] <;> linear_combination (v)*h8
theorem u2Posc79_zero (x v z rr l:R):(u2Posc79 x v z rr l)=(4*x^2+4*x+4*v^2+4*v+2*rr+5):=by
 unfold u2Posc79
 rw [u2Posc78_zero h8 x v z rr l,u2Posc74_zero h8 x v z rr l] <;> linear_combination (3*x^2*v+3*x^2+3*x*v+3*x+3*v^2*rr+4*v^2+8*v*rr+7*v+5*rr+2)*h8
theorem u2Posc80_zero (x v z rr l:R):(u2Posc80 x v z rr l)=(4*x^2+4*x+4*v^2+4*v+6*rr+3):=by
 unfold u2Posc80
 rw [u2Posc3_zero h8 x v z rr l,u2Posc74_zero h8 x v z rr l] <;> linear_combination (x^2*v+x*v+v^2*rr+v^2+2*v*rr+v)*h8
theorem u2Posc81_zero (x v z rr l:R):(u2Posc81 x v z rr l)=(4*v^2+4*v*rr+4*v*l+2*v+4*rr*l+6*rr+6*l+7):=by
 unfold u2Posc81
 rw [u2Posc75_zero h8 x v z rr l] <;> linear_combination (-v^2-v*rr-v*l-v-rr*l-rr-l-1)*h8
theorem u2Posc82_zero (x v z rr l:R):(u2Posc82 x v z rr l)=(4*x*z+4*rr*l+2*rr+2*l+1):=by
 unfold u2Posc82
 rw [u2Posc81_zero h8 x v z rr l,u2Posc69_zero h8 x v z rr l] <;> linear_combination (2*x*v^2*z+2*x*v*z*rr+2*x*v*z*l+x*v*z+2*x*z*rr*l+3*x*z*rr+3*x*z*l+3*x*z+3*v^3+3*v^2*rr+3*v^2*l+5*v^2+3*v*rr*l+8*v*rr+8*v*l+7*v+3*rr*l+5*rr+5*l+6)*h8
theorem u2Posc83_zero (x v z rr l:R):(u2Posc83 x v z rr l)=(4*x*z+4*x+4*v*rr+4*v*l+2*v+4*rr*l+2*rr+2*l+1):=by
 unfold u2Posc83
 rw [u2Posc82_zero h8 x v z rr l,u2Posc9_zero h8 x v z rr l] <;> linear_combination (2*x^2*z+x*v*z+2*x*rr*l+x*rr+x*l+v*rr*l)*h8
theorem u2Posc84_zero (x v z rr l:R):(u2Posc84 x v z rr l)=(4*x^2+4*x*z+4*v^2+4*v+4*rr^2+4*rr+6*l+3):=by
 unfold u2Posc84
 rw [u2Posc83_zero h8 x v z rr l,u2Posc74_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3+2*x^2*v*rr+2*x^2*v*l+x^2*v+2*x^2*z+2*x^2*rr*l+x^2*rr+x^2*l+2*x^2+2*x*v*z*rr+3*x*v*z+4*x*v*rr+2*x*v*l+4*x*v+3*x*z*rr+x*z+2*x*rr*l+4*x*rr+x*l+2*x+2*v^2*rr^2+2*v^2*rr*l+4*v^2*rr+3*v^2*l+v^2+2*v*rr^2*l+4*v*rr^2+7*v*rr*l+5*v*rr+3*v*l+v+3*rr^2*l+rr^2+3*rr*l+rr)*h8
theorem u2Posc85_zero (x v z rr l:R):(u2Posc85 x v z rr l)=(4*x*z+4*rr*l+6*rr+6*l+7):=by
 unfold u2Posc85
 rw [u2Posc75_zero h8 x v z rr l,u2Posc69_zero h8 x v z rr l] <;> linear_combination (2*x*v^2*z+2*x*v*z*rr+2*x*v*z*l+3*x*v*z+2*x*z*rr*l+x*z*rr+x*z*l+3*v^3+3*v^2*rr+3*v^2*l+8*v^2+3*v*rr*l+5*v*rr+5*v*l+6*v+3*rr*l+rr+l)*h8
theorem u2Posc86_zero (x v z rr l:R):(u2Posc86 x v z rr l)=(4*x*z+4*v*rr+4*v*l+6*v+4*rr*l+6*rr+6*l+7):=by
 unfold u2Posc86
 rw [u2Posc85_zero h8 x v z rr l,u2Posc3_zero h8 x v z rr l] <;> linear_combination (x*v*z+v*rr*l+v*rr+v*l+v)*h8
theorem u2Posc87_zero (x v z rr l:R):(u2Posc87 x v z rr l)=(4*x^2+4*x*z+4*x+4*v^2+4*v+4*rr^2+4*rr+2*l+5):=by
 unfold u2Posc87
 rw [u2Posc86_zero h8 x v z rr l,u2Posc74_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^2*v*rr+2*x^2*v*l+3*x^2*v+2*x^2*z+2*x^2*rr*l+3*x^2*rr+3*x^2*l+3*x^2+2*x*v*z*rr+3*x*v*z+2*x*v*rr+2*x*v*l+3*x*v+3*x*z*rr+x*z+2*x*rr*l+3*x*rr+3*x*l+3*x+2*v^2*rr^2+2*v^2*rr*l+6*v^2*rr+3*v^2*l+4*v^2+2*v*rr^2*l+6*v*rr^2+9*v*rr*l+14*v*rr+6*v*l+7*v+3*rr^2*l+4*rr^2+6*rr*l+7*rr+2*l+2)*h8
theorem u2Posc88_zero (x v z rr l:R):(u2Posc88 x v z rr l)=(6*x+4*v*z+2*z+3):=by
 unfold u2Posc88
 rw [u2Posc38_zero h8 x v z rr l,u2Posc71_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Posc89_zero (x v z rr l:R):(u2Posc89 x v z rr l)=(4*x*v+4*x*rr+4*x*l+6*x+4*v^2+4*v*rr+4*v*l+2*v+4*z*rr+4*z*l+2*z+4*rr*l+6*rr+6*l+3):=by
 unfold u2Posc89
 rw [u2Posc75_zero h8 x v z rr l,u2Posc88_zero h8 x v z rr l] <;> linear_combination (3*x*v^2+3*x*v*rr+3*x*v*l+4*x*v+3*x*rr*l+x*rr+x*l+2*v^3*z+2*v^2*z*rr+2*v^2*z*l+4*v^2*z+v^2+2*v*z*rr*l+2*v*z*rr+2*v*z*l+2*v*z+v*rr+v*l+2*v+z*rr*l+rr*l)*h8
theorem u2Posc90_zero (x v z rr l:R):(u2Posc90 x v z rr l)=(4*x*rr+4*x*l+2*x+4*v*z+4*z*rr+4*z*l+2*z+4*rr*l+6*rr+6*l+3):=by
 unfold u2Posc90
 rw [u2Posc89_zero h8 x v z rr l,u2Posc9_zero h8 x v z rr l] <;> linear_combination (2*x^2*v+2*x^2*rr+2*x^2*l+3*x^2+3*x*v^2+3*x*v*rr+3*x*v*l+3*x*v+2*x*z*rr+2*x*z*l+x*z+2*x*rr*l+3*x*rr+3*x*l+2*x+v^3+v^2*rr+v^2*l+v^2+v*z*rr+v*z*l+v*rr*l+2*v*rr+2*v*l+v)*h8
theorem u2Posc91_zero (x v z rr l:R):(u2Posc91 x v z rr l)=(4*x^2+2*x+4*v*z+6*z):=by
 unfold u2Posc91
 rw [u2Posc71_zero h8 x v z rr l] <;> linear_combination (-x^2-x-v*z-z)*h8
theorem u2Posc92_zero (x v z rr l:R):(u2Posc92 x v z rr l)=(2*x+4*v*z+6*z+3):=by
 unfold u2Posc92
 rw [u2Posc38_zero h8 x v z rr l,u2Posc91_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Posc93_zero (x v z rr l:R):(u2Posc93 x v z rr l)=(4*x*v+4*x*rr+4*x*l+2*x+4*v^2+4*v*rr+4*v*l+2*v+4*z*rr+4*z*l+6*z+4*rr*l+6*rr+6*l+3):=by
 unfold u2Posc93
 rw [u2Posc75_zero h8 x v z rr l,u2Posc92_zero h8 x v z rr l] <;> linear_combination (x*v^2+x*v*rr+x*v*l+x*v+x*rr*l+2*v^3*z+2*v^2*z*rr+2*v^2*z*l+6*v^2*z+v^2+2*v*z*rr*l+4*v*z*rr+4*v*z*l+5*v*z+v*rr+v*l+2*v+3*z*rr*l+z*rr+z*l+rr*l)*h8
theorem u2Posc94_zero (x v z rr l:R):(u2Posc94 x v z rr l)=(4*x*rr+4*x*l+2*x+4*v*z+4*z*rr+4*z*l+6*z+4*rr*l+6*rr+6*l+3):=by
 unfold u2Posc94
 rw [u2Posc93_zero h8 x v z rr l,u2Posc3_zero h8 x v z rr l] <;> linear_combination (x*v^2+x*v*rr+x*v*l+x*v+v^3+v^2*rr+v^2*l+v^2+v*z*rr+v*z*l+v*z+v*rr*l+2*v*rr+2*v*l+v)*h8
theorem u2Posc95_zero (x v z rr l:R):(u2Posc95 x v z rr l)=(6*l+7):=by
 unfold u2Posc95
 rw [u2Posc8_zero h8 x v z rr l] <;> linear_combination (-l-1)*h8
theorem u2Posc96_zero (x v z rr l:R):(u2Posc96 x v z rr l)=(4*x^2+4*v^2*l+2*v^2+4*v*l+2*v+4*rr^2*l+6*rr^2+4*rr*l+6*rr+6*l+3):=by
 unfold u2Posc96
 rw [u2Posc95_zero h8 x v z rr l,u2Posc59_zero h8 x v z rr l] <;> linear_combination (3*x^2*l+3*x^2+4*v^2*l+5*v^2+4*v*l+5*v+rr^2*l+rr^2+rr*l+rr+3*l+4)*h8
theorem u2Posc97_zero (x v z rr l:R):(u2Posc97 x v z rr l)=(4*x^2+4*v^3+4*v^2*l+6*v^2+4*v*rr^2+4*v*rr+4*rr^2*l+6*rr^2+4*rr*l+6*rr+6*l+3):=by
 unfold u2Posc97
 rw [u2Posc96_zero h8 x v z rr l,u2Posc3_zero h8 x v z rr l] <;> linear_combination (x^2*v+v^3*l+v^2*l+v*rr^2*l+v*rr^2+v*rr*l+v*rr+2*v*l+v)*h8
theorem u2Posc98_zero (x v z rr l:R):(u2Posc98 x v z rr l)=(4*x^2+4*x+4*v^2*l+6*v^2+4*v*l+6*v+4*rr^2*l+6*rr^2+4*rr*l+6*rr+6*l+3):=by
 unfold u2Posc98
 rw [u2Posc97_zero h8 x v z rr l,u2Posc9_zero h8 x v z rr l] <;> linear_combination (2*x^3+x^2*v+2*x*v^3+2*x*v^2*l+3*x*v^2+2*x*v*rr^2+2*x*v*rr+2*x*rr^2*l+3*x*rr^2+2*x*rr*l+3*x*rr+3*x*l+x+v^4+v^3*l+2*v^3+v^2*rr^2+v^2*rr+v*rr^2*l+2*v*rr^2+v*rr*l+2*v*rr+v*l)*h8
theorem u2Posc99_zero (x v z rr l:R):(u2Posc99 x v z rr l)=(4*v^2+4*v+4*rr^2+4*rr+1):=by
 unfold u2Posc99
 rw [u2Posc74_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+4*x^2*v*rr+6*x^2*v+6*x^2*rr+5*x^2+4*x*v*rr+6*x*v+6*x*rr+3*x+2*v^2*rr^2+6*v^2*rr+4*v^2+6*v*rr^2+12*v*rr+4*v+4*rr^2+4*rr+1)*h8
theorem u2Posc100_zero (x v z rr l:R):(u2Posc100 x v z rr l)=(4*x^2+4*x+4*v^2*l+2*v^2+4*v*l+2*v+4*rr^2*l+2*rr^2+4*rr*l+2*rr+6*l+3):=by
 unfold u2Posc100
 rw [u2Posc98_zero h8 x v z rr l,u2Posc99_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v+2*x^2*rr^2+2*x^2*rr+2*x*v^2+2*x*v+2*x*rr^2+2*x*rr+2*v^4*l+3*v^4+4*v^3*l+6*v^3+4*v^2*rr^2*l+6*v^2*rr^2+4*v^2*rr*l+6*v^2*rr+5*v^2*l+5*v^2+4*v*rr^2*l+6*v*rr^2+4*v*rr*l+6*v*rr+3*v*l+2*v+2*rr^4*l+3*rr^4+4*rr^3*l+6*rr^3+5*rr^2*l+5*rr^2+3*rr*l+2*rr)*h8
theorem u2Posc101_zero (x v z rr l:R):(u2Posc101 x v z rr l)=(6*l+7):=by
 unfold u2Posc101
 rw [u2Posc8_zero h8 x v z rr l] <;> linear_combination (-l-1)*h8
theorem u2Posc102_zero (x v z rr l:R):(u2Posc102 x v z rr l)=(4*x^2+4*v^2*l+6*v^2+4*v*l+6*v+4*rr^2*l+2*rr^2+4*rr*l+2*rr+4):=by
 unfold u2Posc102
 rw [u2Posc101_zero h8 x v z rr l,u2Posc65_zero h8 x v z rr l] <;> linear_combination (3*x^2*l+3*x^2+v^2*l+v^2+v*l+v+4*rr^2*l+5*rr^2+4*rr*l+5*rr+3*l+3)*h8
theorem u2Posc103_zero (x v z rr l:R):(u2Posc103 x v z rr l)=(4*x^2+4*v^3+4*v^2*l+2*v^2+4*v*rr^2+4*v*rr+4*v*l+6*v+4*rr^2*l+2*rr^2+4*rr*l+2*rr+4):=by
 unfold u2Posc103
 rw [u2Posc102_zero h8 x v z rr l,u2Posc3_zero h8 x v z rr l] <;> linear_combination (x^2*v+v^3*l+v^3+v^2*l+2*v^2+v*rr^2*l+v*rr*l+v)*h8
theorem u2Posc104_zero (x v z rr l:R):(u2Posc104 x v z rr l)=(4*x^2+4*v^2*rr+4*v^2*l+2*v^2+4*v*rr+4*v*l+2*v+4*rr^3+4*rr^2*l+2*rr^2+4*rr*l+6*rr+4):=by
 unfold u2Posc104
 rw [u2Posc103_zero h8 x v z rr l,u2Posc74_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3+2*x^2*v^3+2*x^2*v^2*l+x^2*v^2+2*x^2*v*rr^2+4*x^2*v*rr+2*x^2*v*l+6*x^2*v+2*x^2*rr^2*l+x^2*rr^2+2*x^2*rr*l+4*x^2*rr+3*x^2+2*x*v^3+2*x*v^2*l+x*v^2+2*x*v*rr^2+2*x*v*rr+2*x*v*l+3*x*v+2*x*rr^2*l+x*rr^2+2*x*rr*l+x*rr+2*x+2*v^4*rr+3*v^4+2*v^3*rr*l+4*v^3*rr+3*v^3*l+3*v^3+2*v^2*rr^3+5*v^2*rr^2+5*v^2*rr*l+7*v^2*rr+4*v^2*l+5*v^2+2*v*rr^3*l+4*v*rr^3+5*v*rr^2*l+7*v*rr^2+6*v*rr*l+9*v*rr+v*l+5*v+3*rr^3*l+rr^3+4*rr^2*l+2*rr^2+rr*l+3*rr+1)*h8
theorem u2Posc105_zero (x v z rr l:R):(u2Posc105 x v z rr l)=(4*v^4+4*v+4*rr^4+4*rr+4*l^2+4*l+1):=by
 unfold u2Posc105
 rw [u2Posc100_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+4*x^2*v^2*l+2*x^2*v^2+4*x^2*v*l+2*x^2*v+4*x^2*rr^2*l+2*x^2*rr^2+4*x^2*rr*l+2*x^2*rr+6*x^2*l+5*x^2+4*x*v^2*l+2*x*v^2+4*x*v*l+2*x*v+4*x*rr^2*l+2*x*rr^2+4*x*rr*l+2*x*rr+6*x*l+3*x+2*v^4*l^2+2*v^4*l+4*v^3*l^2+4*v^3*l+v^3+4*v^2*rr^2*l^2+4*v^2*rr^2*l+v^2*rr^2+4*v^2*rr*l^2+4*v^2*rr*l+v^2*rr+8*v^2*l^2+8*v^2*l+2*v^2+4*v*rr^2*l^2+4*v*rr^2*l+v*rr^2+4*v*rr*l^2+4*v*rr*l+v*rr+6*v*l^2+6*v*l+v+2*rr^4*l^2+2*rr^4*l+4*rr^3*l^2+4*rr^3*l+rr^3+8*rr^2*l^2+8*rr^2*l+2*rr^2+6*rr*l^2+6*rr*l+rr+4*l^2+4*l+1)*h8
theorem u2Posc106_zero (x v z rr l:R):(u2Posc106 x v z rr l)=(4*rr^2+4*rr+7):=by
 unfold u2Posc106
 rw [u2Posc79_zero h8 x v z rr l,u2Posc80_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+4*x^2*v^2+4*x^2*v+4*x^2*rr+6*x^2+4*x*v^2+4*x*v+4*x*rr+4*x+2*v^4+4*v^3+4*v^2*rr+6*v^2+4*v*rr+4*v+rr^2+4*rr+1)*h8
theorem u2Posc107_zero (x v z rr l:R):(u2Posc107 x v z rr l)=(4*x^2+4*v^2*rr+4*v^2*l+6*v^2+4*v*rr+4*v*l+6*v+4*rr^3+4*rr^2*l+6*rr^2+4*rr*l+2*rr+4):=by
 unfold u2Posc107
 rw [u2Posc106_zero h8 x v z rr l,u2Posc104_zero h8 x v z rr l] <;> linear_combination (2*x^2*rr^2+2*x^2*rr+3*x^2+2*v^2*rr^3+2*v^2*rr^2*l+3*v^2*rr^2+2*v^2*rr*l+4*v^2*rr+3*v^2*l+v^2+2*v*rr^3+2*v*rr^2*l+3*v*rr^2+2*v*rr*l+4*v*rr+3*v*l+v+2*rr^5+2*rr^4*l+3*rr^4+4*rr^3*l+7*rr^3+5*rr^2*l+6*rr^2+3*rr*l+7*rr+3)*h8
theorem u2Posc108_zero (x v z rr l:R):(u2Posc108 x v z rr l)=(4*v^4+4*v^2+4*rr^4+4*rr^2):=by
 unfold u2Posc108
 rw [u2Posc107_zero h8 x v z rr l,u2Posc104_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^2*v^2*rr+4*x^2*v^2*l+4*x^2*v^2+4*x^2*v*rr+4*x^2*v*l+4*x^2*v+4*x^2*rr^3+4*x^2*rr^2*l+4*x^2*rr^2+4*x^2*rr*l+4*x^2*rr+4*x^2+2*v^4*rr^2+4*v^4*rr*l+4*v^4*rr+2*v^4*l^2+4*v^4*l+v^4+4*v^3*rr^2+8*v^3*rr*l+8*v^3*rr+4*v^3*l^2+8*v^3*l+3*v^3+4*v^2*rr^4+8*v^2*rr^3*l+8*v^2*rr^3+4*v^2*rr^2*l^2+12*v^2*rr^2*l+9*v^2*rr^2+4*v^2*rr*l^2+12*v^2*rr*l+13*v^2*rr+2*v^2*l^2+8*v^2*l+5*v^2+4*v*rr^4+8*v*rr^3*l+8*v*rr^3+4*v*rr^2*l^2+12*v*rr^2*l+7*v*rr^2+4*v*rr*l^2+8*v*rr*l+9*v*rr+4*v*l+4*v+2*rr^6+4*rr^5*l+4*rr^5+2*rr^4*l^2+8*rr^4*l+5*rr^4+4*rr^3*l^2+8*rr^3*l+9*rr^3+2*rr^2*l^2+8*rr^2*l+5*rr^2+4*rr*l+4*rr+2)*h8
theorem u2Posc109_zero (x v z rr l:R):(u2Posc109 x v z rr l)=(4*v^2+4*v+4*rr^2+4*rr+4*l^2+4*l+1):=by
 unfold u2Posc109
 rw [u2Posc105_zero h8 x v z rr l,u2Posc108_zero h8 x v z rr l] <;> linear_combination (v^4+rr^4)*h8
theorem u2Posc110_zero (x v z rr l:R):(u2Posc110 x v z rr l)=(4*v^2+4*v+4*rr^2+4*rr+1):=by
 unfold u2Posc110
 rw [u2Posc74_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+4*x^2*v*rr+6*x^2*v+6*x^2*rr+5*x^2+4*x*v*rr+6*x*v+6*x*rr+3*x+2*v^2*rr^2+6*v^2*rr+4*v^2+6*v*rr^2+12*v*rr+4*v+4*rr^2+4*rr+1)*h8
theorem u2Posc111_zero (x v z rr l:R):(u2Posc111 x v z rr l)=(4*x^2+4*x+4*v^2+4*v*rr+2*v+4*rr^2+2*rr+3):=by
 unfold u2Posc111
 rw [u2Posc110_zero h8 x v z rr l,u2Posc74_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v+2*x^2*rr^2+2*x^2*rr+2*x*v^2+2*x*v+2*x*rr^2+2*x*rr+2*v^3*rr+3*v^3+5*v^2*rr+4*v^2+2*v*rr^3+5*v*rr^2+6*v*rr+2*v+3*rr^3+4*rr^2+2*rr)*h8
theorem u2Posc112_zero (x v z rr l:R):(u2Posc112 x v z rr l)=(4*x^3+4*x^2*rr+6*x^2+4*x*v^2+4*x*v+4*x*rr^2+6*x*rr+x):=by
 unfold u2Posc112
 rw [u2Posc34_zero h8 x v z rr l,u2Posc111_zero h8 x v z rr l] <;> linear_combination (2*x^4*v+3*x^4+2*x^3*v^2+3*x^3*v+4*x^3+2*x^2*v^3+2*x^2*v^2*rr+6*x^2*v^2+2*x^2*v*rr^2+4*x^2*v*rr+4*x^2*v+3*x^2*rr^2+x^2*rr+3*x^2+2*x*v^4+2*x*v^3*rr+2*x*v^3+2*x*v^2*rr^2+2*x*v^2*rr+3*x*v^2+x*v*rr^2+2*x*v*rr+x*v+x*rr^2+x)*h8
theorem u2Posc113_zero (x v z rr l:R):(u2Posc113 x v z rr l)=(4*x^2+4*x*rr+6*x):=by
 unfold u2Posc113
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (3*x^3+3*x^2*rr+4*x^2+3*x*v^2+3*x*v+3*x*rr^2+4*x*rr)*h8
theorem u2Posc114_zero (x v z rr l:R):(u2Posc114 x v z rr l)=(4*x^2+4*x*v+4*x*rr+6*x):=by
 unfold u2Posc114
 rw [u2Posc113_zero h8 x v z rr l,u2Posc3_zero h8 x v z rr l] <;> linear_combination (x^2*v+x*v*rr+x*v)*h8
theorem u2Posc115_zero (x v z rr l:R):(u2Posc115 x v z rr l)=(4*x^2+2*x):=by
 unfold u2Posc115
 rw [u2Posc114_zero h8 x v z rr l,u2Posc74_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*v+2*x^3*rr+5*x^3+2*x^2*v*rr+5*x^2*v+5*x^2*rr+4*x^2+2*x*v^2*rr+3*x*v^2+2*x*v*rr^2+9*x*v*rr+6*x*v+3*x*rr^2+6*x*rr+2*x)*h8
theorem u2Posc116_zero (x v z rr l:R):(u2Posc116 x v z rr l)=(4*x^2+4*x*v+4*x*rr+4*x*l+2*x):=by
 unfold u2Posc116
 rw [u2Posc115_zero h8 x v z rr l,u2Posc75_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v*rr+2*x^2*v*l+3*x^2*v+2*x^2*rr*l+x^2*rr+x^2*l+x*v^2+x*v*rr+x*v*l+x*v+x*rr*l)*h8
theorem u2Posc117_zero (x v z rr l:R):(u2Posc117 x v z rr l)=(4*x^2+2*x):=by
 unfold u2Posc117
 rw [u2Posc116_zero h8 x v z rr l,u2Posc75_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v*rr+2*x^2*v*l+3*x^2*v+2*x^2*rr*l+x^2*rr+x^2*l+2*x*v^3+4*x*v^2*rr+4*x*v^2*l+4*x*v^2+2*x*v*rr^2+6*x*v*rr*l+5*x*v*rr+2*x*v*l^2+5*x*v*l+2*x*v+2*x*rr^2*l+x*rr^2+2*x*rr*l^2+3*x*rr*l+x*rr+x*l^2+x*l)*h8
theorem u2Posc118_zero (x v z rr l:R):(u2Posc118 x v z rr l)=(4*x^2+4*x*v+2*x):=by
 unfold u2Posc118
 rw [u2Posc117_zero h8 x v z rr l,u2Posc9_zero h8 x v z rr l] <;> linear_combination (2*x^3+x^2*v+x^2)*h8
theorem u2Posc119_zero (x v z rr l:R):(u2Posc119 x v z rr l)=(4*x^2+2*x):=by
 unfold u2Posc119
 rw [u2Posc118_zero h8 x v z rr l,u2Posc9_zero h8 x v z rr l] <;> linear_combination (2*x^3+3*x^2*v+x^2+x*v^2+x*v)*h8
theorem u2Posc120_zero (x v z rr l:R):(u2Posc120 x v z rr l)=(4*x^2+6*x):=by
 unfold u2Posc120
 rw [u2Posc119_zero h8 x v z rr l,u2Posc38_zero h8 x v z rr l] <;> linear_combination (2*x^4+x^3+x^2)*h8
theorem u2Posc121_zero (x v z rr l:R):(u2Posc121 x v z rr l)=(4*x^2+4*x*z):=by
 unfold u2Posc121
 rw [u2Posc120_zero h8 x v z rr l,u2Posc71_zero h8 x v z rr l] <;> linear_combination (2*x^4+6*x^3+2*x^2*v*z+x^2*z+4*x^2+3*x*v*z+x*z)*h8
theorem u2Posc122_zero (x v z rr l:R):(u2Posc122 x v z rr l)=(4*x^2+4*x*z):=by
 unfold u2Posc122
 rw [u2Posc121_zero h8 x v z rr l] <;> linear_combination (-x^2-x*z)*h8
theorem u2Posc123_zero (x v z rr l:R):(u2Posc123 x v z rr l)=(4*x^2+4*x*z+4*v^2+4*v+4*rr^2+4*rr+4*l^2+4*l+1):=by
 unfold u2Posc123
 rw [u2Posc109_zero h8 x v z rr l,u2Posc122_zero h8 x v z rr l] <;> ring
theorem u2Posc124_zero (x v z rr l:R):(u2Posc124 x v z rr l)=(4*v^2+4*v+1):=by
 unfold u2Posc124
 rw [u2Posc9_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x*v+x)*h8
theorem u2Posc125_zero (x v z rr l:R):(u2Posc125 x v z rr l)=(4*x+4*v^2+6*v+1):=by
 unfold u2Posc125
 rw [u2Posc124_zero h8 x v z rr l,u2Posc9_zero h8 x v z rr l] <;> linear_combination (2*x*v^2+2*x*v+v^3+v^2)*h8
theorem u2Posc126_zero (x v z rr l:R):(u2Posc126 x v z rr l)=(4*x+4*v^2+6*v+5):=by
 unfold u2Posc126
 rw [u2Posc125_zero h8 x v z rr l] <;> linear_combination (-2*x-2*v^2-3*v-1)*h8
theorem u2Posc127_zero (x v z rr l:R):(u2Posc127 x v z rr l)=(4*v^2+4*v+4*rr^2+4*rr+1):=by
 unfold u2Posc127
 rw [u2Posc74_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+4*x^2*v*rr+6*x^2*v+6*x^2*rr+5*x^2+4*x*v*rr+6*x*v+6*x*rr+3*x+2*v^2*rr^2+6*v^2*rr+4*v^2+6*v*rr^2+12*v*rr+4*v+4*rr^2+4*rr+1)*h8
theorem u2Posc128_zero (x v z rr l:R):(u2Posc128 x v z rr l)=(4*x^2+4*x+4*v^2+4*v*rr+2*v+4*rr^2+2*rr+3):=by
 unfold u2Posc128
 rw [u2Posc127_zero h8 x v z rr l,u2Posc74_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v+2*x^2*rr^2+2*x^2*rr+2*x*v^2+2*x*v+2*x*rr^2+2*x*rr+2*v^3*rr+3*v^3+5*v^2*rr+4*v^2+2*v*rr^3+5*v*rr^2+6*v*rr+2*v+3*rr^3+4*rr^2+2*rr)*h8
theorem u2Posc129_zero (x v z rr l:R):(u2Posc129 x v z rr l)=(4*x^2+4*v^2+4*v+4*rr^2+2*rr+7):=by
 unfold u2Posc129
 rw [u2Posc126_zero h8 x v z rr l,u2Posc128_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*v^2+3*x^2*v+4*x^2+4*x*v^2+2*x*v*rr+4*x*v+2*x*rr^2+x*rr+4*x+2*v^4+2*v^3*rr+4*v^3+2*v^2*rr^2+4*v^2*rr+5*v^2+3*v*rr^2+4*v*rr+3*v+2*rr^2+rr+1)*h8
theorem u2Posc130_zero (x v z rr l:R):(u2Posc130 x v z rr l)=(4*x^2+4*v*l+6*v+6*l+7):=by
 unfold u2Posc130
 rw [u2Posc129_zero h8 x v z rr l,u2Posc75_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v*rr+2*x^2*v*l+3*x^2*v+2*x^2*rr*l+x^2*rr+x^2*l+2*v^4+2*v^3*rr+2*v^3*l+5*v^3+2*v^2*rr^2+2*v^2*rr*l+4*v^2*rr+3*v^2*l+7*v^2+2*v*rr^3+2*v*rr^2*l+4*v*rr^2+3*v*rr*l+6*v*rr+4*v*l+5*v+2*rr^3*l+rr^3+2*rr^2*l+rr^2+4*rr*l+2*rr+l)*h8
theorem u2Posc131_zero (x v z rr l:R):(u2Posc131 x v z rr l)=(4*x^2+6*rr+4*l^2+4*l+7):=by
 unfold u2Posc131
 rw [u2Posc130_zero h8 x v z rr l,u2Posc75_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v*rr+2*x^2*v*l+3*x^2*v+2*x^2*rr*l+x^2*rr+x^2*l+2*v^3*l+3*v^3+2*v^2*rr*l+3*v^2*rr+2*v^2*l^2+9*v^2*l+8*v^2+2*v*rr*l^2+7*v*rr*l+5*v*rr+4*v*l^2+10*v*l+6*v+3*rr*l^2+5*rr*l+rr+l^2+2*l)*h8
theorem u2Posc132_zero (x v z rr l:R):(u2Posc132 x v z rr l)=(4*x^2+4*x*z+4*v*rr+2*v+2*rr+4*l^2+4*l+1):=by
 unfold u2Posc132
 rw [u2Posc131_zero h8 x v z rr l,u2Posc69_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+3*x^2*v+3*x^2+3*x*z*rr+2*x*z*l^2+2*x*z*l+3*x*z+4*v*rr+3*v*l^2+3*v*l+5*v+5*rr+3*l^2+3*l+6)*h8
theorem u2Posc133_zero (x v z rr l:R):(u2Posc133 x v z rr l)=(4*x^2+4*x*z+4*v^2+4*v+2*rr+4*l^2+4*l+1):=by
 unfold u2Posc133
 rw [u2Posc132_zero h8 x v z rr l,u2Posc3_zero h8 x v z rr l] <;> linear_combination (x^2*v+x*v*z+v^2*rr+v*rr+v*l^2+v*l)*h8
theorem u2Posc134_zero (x v z rr l:R):(u2Posc134 x v z rr l)=(4*x*z+4*v^2+4*v+6*rr+4*l^2+4*l+3):=by
 unfold u2Posc134
 rw [u2Posc133_zero h8 x v z rr l,u2Posc38_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*z+2*x^2*v^2+2*x^2*v+x^2*rr+2*x^2*l^2+2*x^2*l+2*x^2+x*z+v^2+v+l^2+l)*h8
theorem u2Posc135_zero (x v z rr l:R):(u2Posc135 x v z rr l)=(4*x^2+4*x+4*v^2+4*v+6*rr+3):=by
 unfold u2Posc135
 rw [u2Posc79_zero h8 x v z rr l] <;> linear_combination (-x^2-x-v^2-v-rr-1)*h8
theorem u2Posc136_zero (x v z rr l:R):(u2Posc136 x v z rr l)=(4*x^2+4*x*l+2*x+4*v^2+4*v*z+4*v+4*z*l+2*z+4*rr^2+4*rr+2*l+1):=by
 unfold u2Posc136
 rw [u2Posc135_zero h8 x v z rr l,u2Posc94_zero h8 x v z rr l] <;> linear_combination (2*x^3*rr+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*rr+2*x^2*z*l+3*x^2*z+2*x^2*rr*l+5*x^2*rr+5*x^2*l+2*x^2+2*x*v^2*rr+2*x*v^2*l+x*v^2+2*x*v*z+2*x*v*rr+2*x*v*l+x*v+2*x*z*rr+2*x*z*l+3*x*z+3*x*rr^2+5*x*rr*l+6*x*rr+4*x*l+2*x+2*v^3*z+2*v^2*z*rr+2*v^2*z*l+5*v^2*z+2*v^2*rr*l+3*v^2*rr+3*v^2*l+v^2+5*v*z*rr+2*v*z*l+4*v*z+2*v*rr*l+3*v*rr+3*v*l+v+3*z*rr^2+3*z*rr*l+6*z*rr+z*l+2*z+3*rr^2*l+4*rr^2+6*rr*l+4*rr+2*l+1)*h8
theorem u2Posc137_zero (x v z rr l:R):(u2Posc137 x v z rr l)=(4*x*z+4*x*l+2*x+4*v*z+4*z*l+2*z+4*l^2+6*l+1):=by
 unfold u2Posc137
 rw [u2Posc136_zero h8 x v z rr l,u2Posc123_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*z+2*x^3*l+x^3+4*x^2*v^2+2*x^2*v*z+4*x^2*v+4*x^2*z*l+2*x^2*z+4*x^2*rr^2+4*x^2*rr+2*x^2*l^2+3*x^2*l+x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+2*x*v*z^2+2*x*v*z+2*x*v*l+x*v+2*x*z^2*l+x*z^2+2*x*z*rr^2+2*x*z*rr+x*z*l+2*x*rr^2*l+x*rr^2+2*x*rr*l+x*rr+2*x*l^3+3*x*l^2+x*l+2*v^4+2*v^3*z+4*v^3+2*v^2*z*l+3*v^2*z+4*v^2*rr^2+4*v^2*rr+2*v^2*l^2+3*v^2*l+3*v^2+2*v*z*rr^2+2*v*z*rr+2*v*z*l^2+4*v*z*l+v*z+4*v*rr^2+4*v*rr+2*v*l^2+3*v*l+v+2*z*rr^2*l+z*rr^2+2*z*rr*l+z*rr+2*z*l^3+3*z*l^2+z*l+2*rr^4+4*rr^3+2*rr^2*l^2+3*rr^2*l+3*rr^2+2*rr*l^2+3*rr*l+rr+l^3+l^2)*h8
theorem u2Posc138_zero (x v z rr l:R):(u2Posc138 x v z rr l)=(4*x^2+4*rr^2+4*rr*l+6*rr+4*l^2+6*l+1):=by
 unfold u2Posc138
 rw [u2Posc134_zero h8 x v z rr l,u2Posc84_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^2*v^2+2*x^2*v+2*x^2*z^2+3*x^2*rr+2*x^2*l^2+2*x^2*l+x^2+4*x*v^2*z+4*x*v*z+2*x*z*rr^2+5*x*z*rr+2*x*z*l^2+5*x*z*l+3*x*z+2*v^4+4*v^3+2*v^2*rr^2+5*v^2*rr+2*v^2*l^2+5*v^2*l+5*v^2+2*v*rr^2+5*v*rr+2*v*l^2+5*v*l+3*v+3*rr^3+2*rr^2*l^2+2*rr^2*l+4*rr^2+2*rr*l^2+6*rr*l+3*rr+3*l^3+4*l^2+3*l+1)*h8
theorem u2Posc139_zero (x v z rr l:R):(u2Posc139 x v z rr l)=(4*x*z+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z*l+6*z+4*rr^2+4*rr+4*l^2+6*l+1):=by
 unfold u2Posc139
 rw [u2Posc134_zero h8 x v z rr l,u2Posc90_zero h8 x v z rr l] <;> linear_combination (2*x^2*z*rr+2*x^2*z*l+x^2*z+2*x*v^2*rr+2*x*v^2*l+x*v^2+2*x*v*z^2+2*x*v*rr+2*x*v*l+x*v+2*x*z^2*rr+2*x*z^2*l+x*z^2+2*x*z*rr*l+3*x*z*rr+3*x*z*l+x*z+3*x*rr^2+2*x*rr*l^2+5*x*rr*l+3*x*rr+2*x*l^3+3*x*l^2+2*x*l+2*v^3*z+2*v^2*z*rr+2*v^2*z*l+3*v^2*z+2*v^2*rr*l+3*v^2*rr+3*v^2*l+v^2+5*v*z*rr+2*v*z*l^2+4*v*z*l+2*v*z+2*v*rr*l+3*v*rr+3*v*l+v+3*z*rr^2+2*z*rr*l^2+5*z*rr*l+3*z*rr+2*z*l^3+3*z*l^2+2*z*l+3*rr^2*l+4*rr^2+2*rr*l^3+5*rr*l^2+9*rr*l+4*rr+3*l^3+4*l^2+3*l+1)*h8
theorem u2Posc140_zero (x v z rr l:R):(u2Posc140 x v z rr l)=(4*x^2+4*x*l+2*x+4*v^2+4*v*z+4*v+4*z*l+6*z+4*rr^2+4*rr+2*l+1):=by
 unfold u2Posc140
 rw [u2Posc80_zero h8 x v z rr l,u2Posc90_zero h8 x v z rr l] <;> linear_combination (2*x^3*rr+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*rr+2*x^2*z*l+x^2*z+2*x^2*rr*l+5*x^2*rr+5*x^2*l+2*x^2+2*x*v^2*rr+2*x*v^2*l+x*v^2+2*x*v*z+2*x*v*rr+2*x*v*l+x*v+2*x*z*rr+2*x*z*l+x*z+3*x*rr^2+5*x*rr*l+6*x*rr+4*x*l+2*x+2*v^3*z+2*v^2*z*rr+2*v^2*z*l+3*v^2*z+2*v^2*rr*l+3*v^2*rr+3*v^2*l+v^2+5*v*z*rr+2*v*z*l+2*v*z+2*v*rr*l+3*v*rr+3*v*l+v+3*z*rr^2+3*z*rr*l+3*z*rr+z*l+3*rr^2*l+4*rr^2+6*rr*l+4*rr+2*l+1)*h8
theorem u2Posc141_zero (x v z rr l:R):(u2Posc141 x v z rr l)=(4*x*z+4*x*l+2*x+4*v*z+4*z*l+6*z+4*l^2+6*l+1):=by
 unfold u2Posc141
 rw [u2Posc140_zero h8 x v z rr l,u2Posc123_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*z+2*x^3*l+x^3+4*x^2*v^2+2*x^2*v*z+4*x^2*v+4*x^2*z*l+4*x^2*z+4*x^2*rr^2+4*x^2*rr+2*x^2*l^2+3*x^2*l+x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+2*x*v*z^2+2*x*v*z+2*x*v*l+x*v+2*x*z^2*l+3*x*z^2+2*x*z*rr^2+2*x*z*rr+x*z*l+2*x*rr^2*l+x*rr^2+2*x*rr*l+x*rr+2*x*l^3+3*x*l^2+x*l+2*v^4+2*v^3*z+4*v^3+2*v^2*z*l+5*v^2*z+4*v^2*rr^2+4*v^2*rr+2*v^2*l^2+3*v^2*l+3*v^2+2*v*z*rr^2+2*v*z*rr+2*v*z*l^2+4*v*z*l+3*v*z+4*v*rr^2+4*v*rr+2*v*l^2+3*v*l+v+2*z*rr^2*l+3*z*rr^2+2*z*rr*l+3*z*rr+2*z*l^3+5*z*l^2+3*z*l+2*rr^4+4*rr^3+2*rr^2*l^2+3*rr^2*l+3*rr^2+2*rr*l^2+3*rr*l+rr+l^3+l^2)*h8
theorem u2Posc142_zero (x v z rr l:R):(u2Posc142 x v z rr l)=(4*x^2+4*x+4*rr^2+4*rr*l+2*rr+4*l^2+2*l+7):=by
 unfold u2Posc142
 rw [u2Posc134_zero h8 x v z rr l,u2Posc87_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^2*v^2+2*x^2*v+2*x^2*z^2+2*x^2*z+3*x^2*rr+2*x^2*l^2+2*x^2*l+x^2+4*x*v^2*z+2*x*v^2+4*x*v*z+2*x*v+2*x*z*rr^2+5*x*z*rr+2*x*z*l^2+3*x*z*l+4*x*z+3*x*rr+2*x*l^2+2*x*l+x+2*v^4+4*v^3+2*v^2*rr^2+5*v^2*rr+2*v^2*l^2+3*v^2*l+6*v^2+2*v*rr^2+5*v*rr+2*v*l^2+3*v*l+4*v+3*rr^3+2*rr^2*l^2+2*rr^2*l+4*rr^2+2*rr*l^2+3*rr*l+5*rr+l^3+3*l^2+3*l+1)*h8
theorem u2Posc143_zero (x v z rr l:R):(u2Posc143 x v z rr l)=(4*x*z+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z*l+2*z+4*rr^2+4*rr+4*l^2+6*l+1):=by
 unfold u2Posc143
 rw [u2Posc134_zero h8 x v z rr l,u2Posc94_zero h8 x v z rr l] <;> linear_combination (2*x^2*z*rr+2*x^2*z*l+x^2*z+2*x*v^2*rr+2*x*v^2*l+x*v^2+2*x*v*z^2+2*x*v*rr+2*x*v*l+x*v+2*x*z^2*rr+2*x*z^2*l+3*x*z^2+2*x*z*rr*l+3*x*z*rr+3*x*z*l+x*z+3*x*rr^2+2*x*rr*l^2+5*x*rr*l+3*x*rr+2*x*l^3+3*x*l^2+2*x*l+2*v^3*z+2*v^2*z*rr+2*v^2*z*l+5*v^2*z+2*v^2*rr*l+3*v^2*rr+3*v^2*l+v^2+5*v*z*rr+2*v*z*l^2+4*v*z*l+4*v*z+2*v*rr*l+3*v*rr+3*v*l+v+3*z*rr^2+2*z*rr*l^2+5*z*rr*l+6*z*rr+2*z*l^3+5*z*l^2+4*z*l+2*z+3*rr^2*l+4*rr^2+2*rr*l^3+5*rr*l^2+9*rr*l+4*rr+3*l^3+4*l^2+3*l+1)*h8
theorem u2Posc144_zero (x v z rr l:R):(u2Posc144 x v z rr l)=(4*x^2+4*x+4*z^2+4*z+4*l^2+4*l+1):=by
 unfold u2Posc144
 rw [u2Posc137_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+2*x^2*z+2*x^2*l^2+2*x^2*l+4*x*v*z^2+4*x*v*z*l+2*x*v*z+4*x*z^2*l+2*x*z^2+8*x*z*l^2+10*x*z*l+2*x*z+4*x*l^3+8*x*l^2+4*x*l+2*v^2*z^2+4*v*z^2*l+2*v*z^2+4*v*z*l^2+6*v*z*l+v*z+2*z^2*l^2+2*z^2*l+4*z*l^3+8*z*l^2+4*z*l+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Posc145_zero (x v z rr l:R):(u2Posc145 x v z rr l)=(4*x^2+4*x*z+4*x*l+6*x+4*v*z+4*z^2+4*z*l+6*z+2*l+1):=by
 unfold u2Posc145
 rw [u2Posc144_zero h8 x v z rr l,u2Posc137_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*l+3*x^2*z+2*x^2*l^2+5*x^2*l+x^2+2*x*v*z+2*x*z^3+2*x*z^2*l+3*x*z^2+2*x*z*l^2+6*x*z*l+2*x*z+2*x*l^3+5*x*l^2+4*x*l+2*v*z^3+2*v*z^2+2*v*z*l^2+2*v*z*l+2*z^3*l+z^3+2*z^2*l^2+5*z^2*l+z^2+2*z*l^3+5*z*l^2+4*z*l+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Posc146_zero (x v z rr l:R):(u2Posc146 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Posc146
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (x^3+x^2*rr+x^2+x*v^2+x*v+x*rr^2+x*rr)*h8
theorem u2Posc147_zero (x v z rr l:R):(u2Posc147 x v z rr l)=(4*rr^2+4*rr+4*l^2+4*l+1):=by
 unfold u2Posc147
 rw [u2Posc138_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^2*rr^2+4*x^2*rr*l+6*x^2*rr+4*x^2*l^2+6*x^2*l+x^2+2*rr^4+4*rr^3*l+6*rr^3+6*rr^2*l^2+12*rr^2*l+5*rr^2+4*rr*l^3+12*rr*l^2+10*rr*l+rr+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Posc148_zero (x v z rr l:R):(u2Posc148 x v z rr l)=(4*x^2+4*rr*l+2*rr+2*l+1):=by
 unfold u2Posc148
 rw [u2Posc147_zero h8 x v z rr l,u2Posc138_zero h8 x v z rr l] <;> linear_combination (2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+2*x^2*l+2*rr^4+2*rr^3*l+5*rr^3+4*rr^2*l^2+7*rr^2*l+4*rr^2+2*rr*l^3+7*rr*l^2+6*rr*l+rr+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Posc149_zero (x v z rr l:R):(u2Posc149 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Posc149
 rw [u2Posc146_zero h8 x v z rr l,u2Posc148_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+x^3+2*x^2*rr*l+x^2*rr+x^2*l+2*x*rr^2*l+x*rr^2+2*x*rr*l+x*rr)*h8
theorem u2Posc150_zero (x v z rr l:R):(u2Posc150 x v z rr l)=(4*x*z+4*v*z+4*z^2+4*z*l+6*z+2*l+1):=by
 unfold u2Posc150
 rw [u2Posc145_zero h8 x v z rr l,u2Posc149_zero h8 x v z rr l] <;> linear_combination (x^2+x*l+x)*h8
theorem u2Posc151_zero (x v z rr l:R):(u2Posc151 x v z rr l)=(4*x):=by
 unfold u2Posc151
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*rr+3*x^2+2*x*v^2+2*x*v+2*x*rr^2+3*x*rr)*h8
theorem u2Posc152_zero (x v z rr l:R):(u2Posc152 x v z rr l)=(4*x^2):=by
 unfold u2Posc152
 rw [u2Posc151_zero h8 x v z rr l,u2Posc112_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+3*x^3+2*x^2*v^2+2*x^2*v+2*x^2*rr^2+3*x^2*rr)*h8
theorem u2Posc153_zero (x v z rr l:R):(u2Posc153 x v z rr l)=(4*x^2+4*x+4*z^2+4*z+4*l^2+4*l+1):=by
 unfold u2Posc153
 rw [u2Posc139_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+6*x^2*z+2*x^2*l^2+6*x^2*l+4*x^2+4*x*v^2*z+4*x*v^2*l+6*x*v^2+4*x*v*z^2+4*x*v*z*l+10*x*v*z+4*x*v*l+6*x*v+4*x*z^2*l+6*x*z^2+4*x*z*rr^2+4*x*z*rr+8*x*z*l^2+18*x*z*l+10*x*z+4*x*rr^2*l+6*x*rr^2+4*x*rr*l+6*x*rr+4*x*l^3+12*x*l^2+10*x*l+x+2*v^4+4*v^3*z+4*v^3+2*v^2*z^2+4*v^2*z*l+10*v^2*z+4*v^2*rr^2+4*v^2*rr+4*v^2*l^2+6*v^2*l+3*v^2+4*v*z^2*l+6*v*z^2+4*v*z*rr^2+4*v*z*rr+4*v*z*l^2+10*v*z*l+7*v*z+4*v*rr^2+4*v*rr+4*v*l^2+6*v*l+v+2*z^2*l^2+6*z^2*l+4*z^2+4*z*rr^2*l+6*z*rr^2+4*z*rr*l+6*z*rr+4*z*l^3+12*z*l^2+10*z*l+z+2*rr^4+4*rr^3+4*rr^2*l^2+6*rr^2*l+3*rr^2+4*rr*l^2+6*rr*l+rr+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Posc154_zero (x v z rr l:R):(u2Posc154 x v z rr l)=(4*x^2+4*x*z+4*x*l+2*x+4*v^2+4*v*z+4*v+4*z^2+4*z*l+2*z+4*rr^2+4*rr+2*l+1):=by
 unfold u2Posc154
 rw [u2Posc153_zero h8 x v z rr l,u2Posc139_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+5*x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+5*x^2*l+3*x^2+2*x*v^2+2*x*v*z+2*x*v+2*x*z^3+2*x*z^2*l+5*x*z^2+2*x*z*l^2+6*x*z*l+6*x*z+2*x*rr^2+2*x*rr+2*x*l^3+7*x*l^2+6*x*l+x+2*v^2*z^2+2*v^2*z+2*v^2*l^2+2*v^2*l+2*v*z^3+4*v*z^2+2*v*z*l^2+2*v*z*l+2*v*z+2*v*l^2+2*v*l+2*z^3*l+3*z^3+2*z^2*rr^2+2*z^2*rr+2*z^2*l^2+5*z^2*l+3*z^2+2*z*rr^2+2*z*rr+2*z*l^3+7*z*l^2+6*z*l+z+2*rr^2*l^2+2*rr^2*l+2*rr*l^2+2*rr*l+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Posc155_zero (x v z rr l:R):(u2Posc155 x v z rr l)=(4*x^2):=by
 unfold u2Posc155
 rw [u2Posc152_zero h8 x v z rr l,u2Posc154_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*z+2*x^3*l+x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z^2+2*x^2*z*l+x^2*z+2*x^2*rr^2+2*x^2*rr+x^2*l)*h8
theorem u2Posc156_zero (x v z rr l:R):(u2Posc156 x v z rr l)=(4*x^2+4*x*z+4*v*z+4*z^2+4*z*l+6*z+2*l+1):=by
 unfold u2Posc156
 rw [u2Posc150_zero h8 x v z rr l,u2Posc155_zero h8 x v z rr l] <;> ring
theorem u2Posc157_zero (x v z rr l:R):(u2Posc157 x v z rr l)=(4*x^2+4*x*rr+6*x):=by
 unfold u2Posc157
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (3*x^3+3*x^2*rr+4*x^2+3*x*v^2+3*x*v+3*x*rr^2+4*x*rr)*h8
theorem u2Posc158_zero (x v z rr l:R):(u2Posc158 x v z rr l)=(4*x*z+4*x*rr+4*x*l+6*x):=by
 unfold u2Posc158
 rw [u2Posc157_zero h8 x v z rr l,u2Posc137_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*rr+2*x^2*z*l+4*x^2*z+2*x^2*rr*l+x^2*rr+2*x^2*l^2+6*x^2*l+2*x^2+2*x*v*z*rr+3*x*v*z+2*x*z*rr*l+x*z*rr+3*x*z*l+x*z+2*x*rr*l^2+3*x*rr*l+3*x*l^2+4*x*l)*h8
theorem u2Posc159_zero (x v z rr l:R):(u2Posc159 x v z rr l)=(4*x*z+6*x):=by
 unfold u2Posc159
 rw [u2Posc158_zero h8 x v z rr l,u2Posc138_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*rr+2*x^3*l+3*x^3+2*x*z*rr^2+2*x*z*rr*l+3*x*z*rr+2*x*z*l^2+3*x*z*l+2*x*rr^3+4*x*rr^2*l+6*x*rr^2+4*x*rr*l^2+9*x*rr*l+5*x*rr+2*x*l^3+6*x*l^2+5*x*l)*h8
theorem u2Posc160_zero (x v z rr l:R):(u2Posc160 x v z rr l)=(4*x^2+4*x*l+6*x):=by
 unfold u2Posc160
 rw [u2Posc159_zero h8 x v z rr l,u2Posc139_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+2*x^2*z*l+6*x^2*z+3*x^2*l+4*x^2+2*x*v^2*z+3*x*v^2+2*x*v*z^2+5*x*v*z+3*x*v+2*x*z^2*l+3*x*z^2+2*x*z*rr^2+2*x*z*rr+2*x*z*l^2+6*x*z*l+5*x*z+3*x*rr^2+3*x*rr+3*x*l^2+4*x*l)*h8
theorem u2Posc161_zero (x v z rr l:R):(u2Posc161 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Posc161
 rw [u2Posc160_zero h8 x v z rr l] <;> linear_combination (-x^2-x*l-x)*h8
theorem u2Posc162_zero (x v z rr l:R):(u2Posc162 x v z rr l)=(4*x*z+4*x*l+2*x+4*v*z+4*z^2+4*z*l+6*z+2*l+1):=by
 unfold u2Posc162
 rw [u2Posc156_zero h8 x v z rr l,u2Posc161_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Posc163_zero (x v z rr l:R):(u2Posc163 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+2*x+4*v^2+4*v*z+4*v+4*z^2+4*z*rr+4*z*l+2*z+4*rr*l+6*rr+6*l+3):=by
 unfold u2Posc163
 rw [u2Posc80_zero h8 x v z rr l,u2Posc162_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*l+5*x^2*z+3*x^2*l+x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z+2*x*v*l+x*v+2*x*z^2+3*x*z*rr+2*x*z*l+4*x*z+3*x*rr*l+x*rr+2*x*l+x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+5*v^2*z+v^2*l+2*v*z^2+3*v*z*rr+2*v*z*l+4*v*z+v*l+3*z^2*rr+z^2+3*z*rr*l+4*z*rr+z*l+2*z+rr*l)*h8
theorem u2Posc164_zero (x v z rr l:R):(u2Posc164 x v z rr l)=(4*x^2+4*x+4*z^2+4*z+4*l^2+4*l+1):=by
 unfold u2Posc164
 rw [u2Posc141_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+2*x^2*z+2*x^2*l^2+2*x^2*l+4*x*v*z^2+4*x*v*z*l+2*x*v*z+4*x*z^2*l+6*x*z^2+8*x*z*l^2+14*x*z*l+4*x*z+4*x*l^3+8*x*l^2+4*x*l+2*v^2*z^2+4*v*z^2*l+6*v*z^2+4*v*z*l^2+6*v*z*l+v*z+2*z^2*l^2+6*z^2*l+4*z^2+4*z*l^3+12*z*l^2+10*z*l+z+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Posc165_zero (x v z rr l:R):(u2Posc165 x v z rr l)=(4*x^2+4*x*z+4*x*l+6*x+4*v*z+4*z^2+4*z*l+6*z+2*l+1):=by
 unfold u2Posc165
 rw [u2Posc164_zero h8 x v z rr l,u2Posc137_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*l+3*x^2*z+2*x^2*l^2+5*x^2*l+x^2+2*x*v*z+2*x*z^3+2*x*z^2*l+3*x*z^2+2*x*z*l^2+6*x*z*l+2*x*z+2*x*l^3+5*x*l^2+4*x*l+2*v*z^3+2*v*z^2+2*v*z*l^2+2*v*z*l+2*z^3*l+z^3+2*z^2*l^2+5*z^2*l+z^2+2*z*l^3+5*z*l^2+4*z*l+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Posc166_zero (x v z rr l:R):(u2Posc166 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Posc166
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (x^3+x^2*rr+x^2+x*v^2+x*v+x*rr^2+x*rr)*h8
theorem u2Posc167_zero (x v z rr l:R):(u2Posc167 x v z rr l)=(4*x^2+4*x*l+6*x):=by
 unfold u2Posc167
 rw [u2Posc166_zero h8 x v z rr l,u2Posc142_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+3*x^3+2*x^2*rr^2+2*x^2*rr*l+3*x^2*rr+2*x^2*l^2+x^2*l+4*x^2+2*x*rr^3+2*x*rr^2*l+2*x*rr^2+2*x*rr*l^2+2*x*rr*l+4*x*rr+x*l^2+x)*h8
theorem u2Posc168_zero (x v z rr l:R):(u2Posc168 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Posc168
 rw [u2Posc167_zero h8 x v z rr l,u2Posc142_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*l+5*x^3+2*x^2*rr^2+2*x^2*rr*l+x^2*rr+2*x^2*l^2+3*x^2*l+6*x^2+2*x*rr^2*l+3*x*rr^2+2*x*rr*l^2+4*x*rr*l+x*rr+2*x*l^3+4*x*l^2+5*x*l+5*x)*h8
theorem u2Posc169_zero (x v z rr l:R):(u2Posc169 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Posc169
 rw [u2Posc168_zero h8 x v z rr l,u2Posc138_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+x^3+2*x^2*rr^2+2*x^2*rr*l+3*x^2*rr+2*x^2*l^2+3*x^2*l+2*x*rr^3+2*x*rr^2*l+4*x*rr^2+2*x*rr*l^2+4*x*rr*l+2*x*rr+x*l^2+x*l)*h8
theorem u2Posc170_zero (x v z rr l:R):(u2Posc170 x v z rr l)=(4*x*z+4*v*z+4*z^2+4*z*l+6*z+2*l+1):=by
 unfold u2Posc170
 rw [u2Posc165_zero h8 x v z rr l,u2Posc169_zero h8 x v z rr l] <;> linear_combination (x^2+x*l+x)*h8
theorem u2Posc171_zero (x v z rr l:R):(u2Posc171 x v z rr l)=(4*x):=by
 unfold u2Posc171
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*rr+3*x^2+2*x*v^2+2*x*v+2*x*rr^2+3*x*rr)*h8
theorem u2Posc172_zero (x v z rr l:R):(u2Posc172 x v z rr l)=(4*x^2):=by
 unfold u2Posc172
 rw [u2Posc171_zero h8 x v z rr l,u2Posc112_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+3*x^3+2*x^2*v^2+2*x^2*v+2*x^2*rr^2+3*x^2*rr)*h8
theorem u2Posc173_zero (x v z rr l:R):(u2Posc173 x v z rr l)=(4*x^2):=by
 unfold u2Posc173
 rw [u2Posc172_zero h8 x v z rr l,u2Posc143_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+3*x^2*l)*h8
theorem u2Posc174_zero (x v z rr l:R):(u2Posc174 x v z rr l)=(4*x^2):=by
 unfold u2Posc174
 rw [u2Posc173_zero h8 x v z rr l,u2Posc143_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+3*x^2*l)*h8
theorem u2Posc175_zero (x v z rr l:R):(u2Posc175 x v z rr l)=(4*x^2):=by
 unfold u2Posc175
 rw [u2Posc174_zero h8 x v z rr l,u2Posc139_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+3*x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+3*x^2*l)*h8
theorem u2Posc176_zero (x v z rr l:R):(u2Posc176 x v z rr l)=(4*x^2+4*x*z+4*v*z+4*z^2+4*z*l+6*z+2*l+1):=by
 unfold u2Posc176
 rw [u2Posc170_zero h8 x v z rr l,u2Posc175_zero h8 x v z rr l] <;> ring
theorem u2Posc177_zero (x v z rr l:R):(u2Posc177 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Posc177
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (x^3+x^2*rr+x^2+x*v^2+x*v+x*rr^2+x*rr)*h8
theorem u2Posc178_zero (x v z rr l:R):(u2Posc178 x v z rr l)=(4*x^2+4*x*z+4*x*rr+2*x+4*v*z+4*z*rr+2*z+4*rr^2+2*rr+4*l^2+4*l+7):=by
 unfold u2Posc178
 rw [u2Posc141_zero h8 x v z rr l,u2Posc142_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*l+5*x^2*z+2*x^2*l^2+5*x^2*l+x^2+2*x*v*z+2*x*z*rr^2+2*x*z*rr*l+x*z*rr+2*x*z*l^2+3*x*z*l+6*x*z+2*x*rr^2*l+x*rr^2+2*x*rr*l^2+2*x*rr*l+2*x*l^3+4*x*l^2+7*x*l+2*x+2*v*z*rr^2+2*v*z*rr*l+v*z*rr+2*v*z*l^2+v*z*l+3*v*z+2*z*rr^2*l+3*z*rr^2+2*z*rr*l^2+4*z*rr*l+z*rr+2*z*l^3+4*z*l^2+5*z*l+5*z+2*rr^2*l^2+3*rr^2*l+2*rr*l^3+4*rr*l^2+2*rr*l+2*l^4+4*l^3+5*l^2+5*l)*h8
theorem u2Posc179_zero (x v z rr l:R):(u2Posc179 x v z rr l)=(4*x+4*v^2+4*v+4*z^2+4*z+4*rr*l+6*rr+6*l+7):=by
 unfold u2Posc179
 rw [u2Posc178_zero h8 x v z rr l,u2Posc139_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z^2+2*x^2*z*rr+4*x^2*z*l+7*x^2*z+2*x^2*rr^2+2*x^2*rr*l+5*x^2*rr+2*x^2*l^2+4*x^2*l+2*x^2+2*x*v^2*z+2*x*v^2*rr+x*v^2+4*x*v*z^2+2*x*v*z*rr+2*x*v*z*l+6*x*v*z+2*x*v*rr+x*v+2*x*z^2*rr+2*x*z^2*l+4*x*z^2+4*x*z*rr^2+4*x*z*rr*l+9*x*z*rr+4*x*z*l^2+7*x*z*l+7*x*z+2*x*rr^3+2*x*rr^2*l+6*x*rr^2+2*x*rr*l^2+4*x*rr*l+3*x*rr+2*x*l^3+6*x*l^2+8*x*l+5*x+2*v^3*z+2*v^2*z^2+2*v^2*z*rr+3*v^2*z+2*v^2*rr^2+v^2*rr+2*v^2*l^2+2*v^2*l+3*v^2+2*v*z^2*rr+2*v*z^2*l+4*v*z^2+4*v*z*rr^2+5*v*z*rr+4*v*z*l^2+5*v*z*l+5*v*z+2*v*rr^2+v*rr+2*v*l^2+2*v*l+3*v+2*z^2*rr*l+3*z^2*rr+z^2*l+z^2+2*z*rr^3+2*z*rr^2*l+6*z*rr^2+2*z*rr*l^2+4*z*rr*l+3*z*rr+2*z*l^3+6*z*l^2+8*z*l+5*z+2*rr^4+3*rr^3+4*rr^2*l^2+5*rr^2*l+5*rr^2+3*rr*l^2+3*rr*l+3*rr+2*l^4+5*l^3+7*l^2+5*l)*h8
theorem u2Posc180_zero (x v z rr l:R):(u2Posc180 x v z rr l)=(4*x^2+4*v^2+4*v+4*z^2+4*rr^2+4*rr+4*l^2+4*l+1):=by
 unfold u2Posc180
 rw [u2Posc141_zero h8 x v z rr l,u2Posc143_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+4*x^2*z+2*x^2*l^2+4*x^2*l+x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z^2+4*x*v*z*l+6*x*v*z+2*x*v*l+x*v+4*x*z^2*l+4*x*z^2+2*x*z*rr^2+2*x*z*rr+8*x*z*l^2+14*x*z*l+6*x*z+2*x*rr^2*l+x*rr^2+2*x*rr*l+x*rr+4*x*l^3+10*x*l^2+7*x*l+x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+5*v^2*z+2*v^2*l^2+3*v^2*l+4*v*z^2*l+4*v*z^2+2*v*z*rr^2+2*v*z*rr+4*v*z*l^2+8*v*z*l+4*v*z+2*v*l^2+3*v*l+2*z^2*l^2+4*z^2*l+z^2+2*z*rr^2*l+3*z*rr^2+2*z*rr*l+3*z*rr+4*z*l^3+10*z*l^2+7*z*l+z+2*rr^2*l^2+3*rr^2*l+2*rr*l^2+3*rr*l+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Posc181_zero (x v z rr l:R):(u2Posc181 x v z rr l)=(4*v^2+4*v+4*z^2+4*rr*l+2*rr+2*l+1):=by
 unfold u2Posc181
 rw [u2Posc180_zero h8 x v z rr l,u2Posc138_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^2*v^2+2*x^2*v+2*x^2*z^2+4*x^2*rr^2+2*x^2*rr*l+5*x^2*rr+4*x^2*l^2+5*x^2*l+x^2+2*v^2*rr^2+2*v^2*rr*l+3*v^2*rr+2*v^2*l^2+3*v^2*l+2*v*rr^2+2*v*rr*l+3*v*rr+2*v*l^2+3*v*l+2*z^2*rr^2+2*z^2*rr*l+3*z^2*rr+2*z^2*l^2+3*z^2*l+2*rr^4+2*rr^3*l+5*rr^3+4*rr^2*l^2+7*rr^2*l+4*rr^2+2*rr*l^3+7*rr*l^2+6*rr*l+rr+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Posc182_zero (x v z rr l:R):(u2Posc182 x v z rr l)=(4*x+4*z):=by
 unfold u2Posc182
 rw [u2Posc179_zero h8 x v z rr l,u2Posc181_zero h8 x v z rr l] <;> linear_combination (v^2+v+z^2+rr*l+rr+l+1)*h8
theorem u2Posc183_zero (x v z rr l:R):(u2Posc183 x v z rr l)=(4*x^2+4*x*z+4*x*rr+6*x+4*v^2+4*v*z+4*v+4*z*rr+6*z+6*rr+4*l^2+4*l+7):=by
 unfold u2Posc183
 rw [u2Posc142_zero h8 x v z rr l,u2Posc143_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+3*x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+5*x^2*l+3*x^2+2*x*v^2+2*x*v*z+2*x*v+2*x*z*rr^2+2*x*z*rr*l+x*z*rr+2*x*z*l^2+3*x*z*l+4*x*z+2*x*rr^2*l+5*x*rr^2+2*x*rr*l^2+4*x*rr*l+3*x*rr+2*x*l^3+6*x*l^2+8*x*l+5*x+2*v^2*rr^2+2*v^2*rr*l+v^2*rr+2*v^2*l^2+v^2*l+3*v^2+2*v*z*rr^2+2*v*z*rr*l+v*z*rr+2*v*z*l^2+v*z*l+3*v*z+2*v*rr^2+2*v*rr*l+v*rr+2*v*l^2+v*l+3*v+2*z*rr^2*l+z*rr^2+2*z*rr*l^2+2*z*rr*l+2*z*l^3+2*z*l^2+4*z*l+z+2*rr^4+2*rr^3*l+3*rr^3+4*rr^2*l^2+6*rr^2*l+5*rr^2+2*rr*l^3+6*rr*l^2+3*rr*l+3*rr+2*l^4+4*l^3+5*l^2+5*l)*h8
theorem u2Posc184_zero (x v z rr l:R):(u2Posc184 x v z rr l)=(4*x+4*v^2+4*v+4*z^2+4*z+4*rr*l+6*rr+6*l+7):=by
 unfold u2Posc184
 rw [u2Posc183_zero h8 x v z rr l,u2Posc137_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*rr+4*x^2*z*l+5*x^2*z+2*x^2*rr*l+x^2*rr+2*x^2*l^2+6*x^2*l+2*x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z^2+2*x*v*z*rr+2*x*v*z*l+6*x*v*z+2*x*v*l+x*v+2*x*z^2*rr+2*x*z^2*l+4*x*z^2+4*x*z*rr*l+5*x*z*rr+4*x*z*l^2+11*x*z*l+7*x*z+2*x*rr*l^2+6*x*rr*l+2*x*rr+2*x*l^3+6*x*l^2+9*x*l+2*x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+3*v^2*z+2*v^2*l^2+3*v^2*l+2*v*z^2*rr+2*v*z^2*l+4*v*z^2+3*v*z*rr+4*v*z*l^2+7*v*z*l+5*v*z+2*v*l^2+3*v*l+2*z^2*rr*l+z^2*rr+3*z^2*l+z^2+2*z*rr*l^2+6*z*rr*l+2*z*rr+2*z*l^3+6*z*l^2+9*z*l+2*z+3*rr*l^2+4*rr*l+2*l^4+5*l^3+7*l^2+5*l)*h8
theorem u2Posc185_zero (x v z rr l:R):(u2Posc185 x v z rr l)=(4*v^2+4*v+4*z^2+4*rr*l+6*rr+6*l+7):=by
 unfold u2Posc185
 rw [u2Posc182_zero h8 x v z rr l,u2Posc184_zero h8 x v z rr l] <;> linear_combination (x+z)*h8
theorem u2Posc186_zero (x v z rr l:R):(u2Posc186 x v z rr l)=(4*x^2+4*x*l+6*x):=by
 unfold u2Posc186
 rw [u2Posc177_zero h8 x v z rr l,u2Posc185_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v+2*x^2*z^2+2*x^2*rr*l+3*x^2*rr+3*x^2*l+3*x^2+2*x*v^2*rr+x*v^2+2*x*v*rr+x*v+2*x*z^2*rr+x*z^2+2*x*rr^2*l+3*x*rr^2+4*x*rr*l+5*x*rr+x*l+x)*h8
theorem u2Posc187_zero (x v z rr l:R):(u2Posc187 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Posc187
 rw [u2Posc186_zero h8 x v z rr l] <;> linear_combination (-x^2-x*l-x)*h8
theorem u2Posc188_zero (x v z rr l:R):(u2Posc188 x v z rr l)=(4*x*z+4*x*l+2*x+4*v*z+4*z^2+4*z*l+6*z+2*l+1):=by
 unfold u2Posc188
 rw [u2Posc176_zero h8 x v z rr l,u2Posc187_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Posc189_zero (x v z rr l:R):(u2Posc189 x v z rr l)=(4*x*z+4*x*l+6*x+4*v*z+4*z^2+4*z*l+2*z+6*l+3):=by
 unfold u2Posc189
 rw [u2Posc188_zero h8 x v z rr l] <;> linear_combination (x*z+x*l+v*z+z^2+z*l+2*z)*h8
theorem u2Posc190_zero (x v z rr l:R):(u2Posc190 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+2*x+4*v^2+4*v*z+4*v+4*z^2+4*z*rr+4*z*l+2*z+4*rr*l+6*rr+6*l+7):=by
 unfold u2Posc190
 rw [u2Posc79_zero h8 x v z rr l,u2Posc189_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*l+3*x^2*z+5*x^2*l+4*x^2+2*x*v^2*z+2*x*v^2*l+3*x*v^2+4*x*v*z+2*x*v*l+3*x*v+2*x*z^2+x*z*rr+2*x*z*l+3*x*z+x*rr*l+x*rr+5*x*l+5*x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+3*v^2*z+3*v^2*l+v^2+2*v*z^2+v*z*rr+2*v*z*l+3*v*z+3*v*l+v+z^2*rr+2*z^2+z*rr*l+2*z*l+z+rr*l+3*l+1)*h8
theorem u2Posc191_zero (x v z rr l:R):(u2Posc191 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z^2+4*z*rr+4*z*l+6*z+4*rr*l+2*rr+2*l+1):=by
 unfold u2Posc191
 rw [u2Posc190_zero h8 x v z rr l] <;> linear_combination (-x^2-x*z-x*rr-x*l-x-v^2-v*z-v-z^2-z*rr-z*l-z-rr*l-rr-l-1)*h8
theorem u2Posc192_zero (x v z rr l:R):(u2Posc192 x v z rr l)=(4):=by
 unfold u2Posc192
 rw [u2Posc163_zero h8 x v z rr l,u2Posc191_zero h8 x v z rr l] <;> linear_combination (x^2+x*z+x*rr+x*l+x+v^2+v*z+v+z^2+z*rr+z*l+z+rr*l+rr+l)*h8
theorem u2Posc193_zero (x v z rr l:R):(u2Posc193 x v z rr l)=(4*x^2+4*x+4*z^2+4*z+4*l^2+4*l+1):=by
 unfold u2Posc193
 rw [u2Posc137_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+2*x^2*z+2*x^2*l^2+2*x^2*l+4*x*v*z^2+4*x*v*z*l+2*x*v*z+4*x*z^2*l+2*x*z^2+8*x*z*l^2+10*x*z*l+2*x*z+4*x*l^3+8*x*l^2+4*x*l+2*v^2*z^2+4*v*z^2*l+2*v*z^2+4*v*z*l^2+6*v*z*l+v*z+2*z^2*l^2+2*z^2*l+4*z*l^3+8*z*l^2+4*z*l+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Posc194_zero (x v z rr l:R):(u2Posc194 x v z rr l)=(4*x^2+4*x*z+4*x*l+6*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Posc194
 rw [u2Posc193_zero h8 x v z rr l,u2Posc141_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*l+5*x^2*z+2*x^2*l^2+5*x^2*l+x^2+2*x*v*z+2*x*z^3+2*x*z^2*l+3*x*z^2+2*x*z*l^2+6*x*z*l+4*x*z+2*x*l^3+5*x*l^2+4*x*l+2*v*z^3+2*v*z^2+2*v*z*l^2+2*v*z*l+2*z^3*l+3*z^3+2*z^2*l^2+5*z^2*l+3*z^2+2*z*l^3+7*z*l^2+6*z*l+z+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Posc195_zero (x v z rr l:R):(u2Posc195 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Posc195
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (x^3+x^2*rr+x^2+x*v^2+x*v+x*rr^2+x*rr)*h8
theorem u2Posc196_zero (x v z rr l:R):(u2Posc196 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Posc196
 rw [u2Posc195_zero h8 x v z rr l,u2Posc138_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+x^3+2*x^2*rr^2+2*x^2*rr*l+3*x^2*rr+2*x^2*l^2+3*x^2*l+2*x*rr^3+2*x*rr^2*l+4*x*rr^2+2*x*rr*l^2+4*x*rr*l+2*x*rr+x*l^2+x*l)*h8
theorem u2Posc197_zero (x v z rr l:R):(u2Posc197 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Posc197
 rw [u2Posc196_zero h8 x v z rr l,u2Posc138_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*l+x^3+2*x^2*rr^2+2*x^2*rr*l+3*x^2*rr+2*x^2*l^2+3*x^2*l+2*x*rr^2*l+x*rr^2+2*x*rr*l^2+4*x*rr*l+x*rr+2*x*l^3+4*x*l^2+2*x*l)*h8
theorem u2Posc198_zero (x v z rr l:R):(u2Posc198 x v z rr l)=(4*x^2+4*x*l+6*x):=by
 unfold u2Posc198
 rw [u2Posc197_zero h8 x v z rr l,u2Posc142_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+3*x^3+2*x^2*rr^2+2*x^2*rr*l+3*x^2*rr+2*x^2*l^2+x^2*l+4*x^2+2*x*rr^3+2*x*rr^2*l+2*x*rr^2+2*x*rr*l^2+2*x*rr*l+4*x*rr+x*l^2+x)*h8
theorem u2Posc199_zero (x v z rr l:R):(u2Posc199 x v z rr l)=(4*x*z+4*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Posc199
 rw [u2Posc194_zero h8 x v z rr l,u2Posc198_zero h8 x v z rr l] <;> linear_combination (x^2+x*l+x)*h8
theorem u2Posc200_zero (x v z rr l:R):(u2Posc200 x v z rr l)=(4*x):=by
 unfold u2Posc200
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*rr+3*x^2+2*x*v^2+2*x*v+2*x*rr^2+3*x*rr)*h8
theorem u2Posc201_zero (x v z rr l:R):(u2Posc201 x v z rr l)=(4*x^2):=by
 unfold u2Posc201
 rw [u2Posc200_zero h8 x v z rr l,u2Posc112_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+3*x^3+2*x^2*v^2+2*x^2*v+2*x^2*rr^2+3*x^2*rr)*h8
theorem u2Posc202_zero (x v z rr l:R):(u2Posc202 x v z rr l)=(4*x^2):=by
 unfold u2Posc202
 rw [u2Posc201_zero h8 x v z rr l,u2Posc139_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+3*x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+3*x^2*l)*h8
theorem u2Posc203_zero (x v z rr l:R):(u2Posc203 x v z rr l)=(4*x^2):=by
 unfold u2Posc203
 rw [u2Posc202_zero h8 x v z rr l,u2Posc139_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+3*x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+3*x^2*l)*h8
theorem u2Posc204_zero (x v z rr l:R):(u2Posc204 x v z rr l)=(4*x^2):=by
 unfold u2Posc204
 rw [u2Posc203_zero h8 x v z rr l,u2Posc143_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+3*x^2*l)*h8
theorem u2Posc205_zero (x v z rr l:R):(u2Posc205 x v z rr l)=(4*x^2+4*x*z+4*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Posc205
 rw [u2Posc199_zero h8 x v z rr l,u2Posc204_zero h8 x v z rr l] <;> ring
theorem u2Posc206_zero (x v z rr l:R):(u2Posc206 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Posc206
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (x^3+x^2*rr+x^2+x*v^2+x*v+x*rr^2+x*rr)*h8
theorem u2Posc207_zero (x v z rr l:R):(u2Posc207 x v z rr l)=(4*x^2+4*x*z+4*x*rr+2*x+4*v*z+4*z*rr+2*z+4*rr^2+6*rr+4*l^2+4*l+1):=by
 unfold u2Posc207
 rw [u2Posc137_zero h8 x v z rr l,u2Posc138_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*l+x^2*z+2*x^2*l^2+3*x^2*l+2*x*z*rr^2+2*x*z*rr*l+3*x*z*rr+2*x*z*l^2+3*x*z*l+2*x*rr^2*l+x*rr^2+2*x*rr*l^2+4*x*rr*l+x*rr+2*x*l^3+4*x*l^2+2*x*l+2*v*z*rr^2+2*v*z*rr*l+3*v*z*rr+2*v*z*l^2+3*v*z*l+2*z*rr^2*l+z*rr^2+2*z*rr*l^2+4*z*rr*l+z*rr+2*z*l^3+4*z*l^2+2*z*l+2*rr^2*l^2+3*rr^2*l+2*rr*l^3+6*rr*l^2+5*rr*l+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Posc208_zero (x v z rr l:R):(u2Posc208 x v z rr l)=(4*v^2+4*v+4*z^2+4*z+4*rr*l+2*rr+2*l+1):=by
 unfold u2Posc208
 rw [u2Posc207_zero h8 x v z rr l,u2Posc143_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z^2+2*x^2*z*rr+4*x^2*z*l+5*x^2*z+2*x^2*rr^2+2*x^2*rr*l+5*x^2*rr+2*x^2*l^2+4*x^2*l+2*x^2+2*x*v^2*z+2*x*v^2*rr+x*v^2+4*x*v*z^2+2*x*v*z*rr+2*x*v*z*l+6*x*v*z+2*x*v*rr+x*v+2*x*z^2*rr+2*x*z^2*l+2*x*z^2+4*x*z*rr^2+4*x*z*rr*l+9*x*z*rr+4*x*z*l^2+7*x*z*l+3*x*z+2*x*rr^3+2*x*rr^2*l+6*x*rr^2+2*x*rr*l^2+6*x*rr*l+6*x*rr+2*x*l^3+6*x*l^2+5*x*l+x+2*v^3*z+2*v^2*z^2+2*v^2*z*rr+3*v^2*z+2*v^2*rr^2+3*v^2*rr+2*v^2*l^2+2*v^2*l+2*v*z^2*rr+2*v*z^2*l+2*v*z^2+4*v*z*rr^2+7*v*z*rr+4*v*z*l^2+5*v*z*l+2*v*z+2*v*rr^2+3*v*rr+2*v*l^2+2*v*l+2*z^2*rr*l+z^2*rr+z^2*l+2*z*rr^3+2*z*rr^2*l+4*z*rr^2+2*z*rr*l^2+6*z*rr*l+3*z*rr+2*z*l^3+4*z*l^2+3*z*l+2*rr^4+5*rr^3+4*rr^2*l^2+5*rr^2*l+4*rr^2+5*rr*l^2+6*rr*l+rr+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Posc209_zero (x v z rr l:R):(u2Posc209 x v z rr l)=(4*x^2+4*v^2+4*v+4*z^2+4*rr^2+4*rr+4*l^2+4*l+1):=by
 unfold u2Posc209
 rw [u2Posc137_zero h8 x v z rr l,u2Posc139_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+4*x^2*z+2*x^2*l^2+4*x^2*l+x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z^2+4*x*v*z*l+6*x*v*z+2*x*v*l+x*v+4*x*z^2*l+4*x*z^2+2*x*z*rr^2+2*x*z*rr+8*x*z*l^2+14*x*z*l+4*x*z+2*x*rr^2*l+x*rr^2+2*x*rr*l+x*rr+4*x*l^3+10*x*l^2+7*x*l+x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+3*v^2*z+2*v^2*l^2+3*v^2*l+4*v*z^2*l+4*v*z^2+2*v*z*rr^2+2*v*z*rr+4*v*z*l^2+8*v*z*l+2*v*z+2*v*l^2+3*v*l+2*z^2*l^2+4*z^2*l+z^2+2*z*rr^2*l+z*rr^2+2*z*rr*l+z*rr+4*z*l^3+10*z*l^2+7*z*l+z+2*rr^2*l^2+3*rr^2*l+2*rr*l^2+3*rr*l+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Posc210_zero (x v z rr l:R):(u2Posc210 x v z rr l)=(4*x+4*v^2+4*v+4*z^2+4*rr*l+6*rr+6*l+7):=by
 unfold u2Posc210
 rw [u2Posc209_zero h8 x v z rr l,u2Posc142_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3+2*x^2*v^2+2*x^2*v+2*x^2*z^2+4*x^2*rr^2+2*x^2*rr*l+3*x^2*rr+4*x^2*l^2+3*x^2*l+4*x^2+2*x*v^2+2*x*v+2*x*z^2+2*x*rr^2+2*x*rr+2*x*l^2+2*x*l+2*v^2*rr^2+2*v^2*rr*l+v^2*rr+2*v^2*l^2+v^2*l+3*v^2+2*v*rr^2+2*v*rr*l+v*rr+2*v*l^2+v*l+3*v+2*z^2*rr^2+2*z^2*rr*l+z^2*rr+2*z^2*l^2+z^2*l+3*z^2+2*rr^4+2*rr^3*l+3*rr^3+4*rr^2*l^2+5*rr^2*l+5*rr^2+2*rr*l^3+5*rr*l^2+2*rr*l+3*rr+2*l^4+3*l^3+5*l^2+3*l)*h8
theorem u2Posc211_zero (x v z rr l:R):(u2Posc211 x v z rr l)=(4*x+4*z):=by
 unfold u2Posc211
 rw [u2Posc208_zero h8 x v z rr l,u2Posc210_zero h8 x v z rr l] <;> linear_combination (v^2+v+z^2+rr*l+rr+l+1)*h8
theorem u2Posc212_zero (x v z rr l:R):(u2Posc212 x v z rr l)=(4*x^2+4*x*z+4*x*rr+6*x+4*v^2+4*v*z+4*v+4*z*rr+6*z+2*rr+4*l^2+4*l+1):=by
 unfold u2Posc212
 rw [u2Posc138_zero h8 x v z rr l,u2Posc139_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+3*x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+3*x^2*l+2*x*z*rr^2+2*x*z*rr*l+3*x*z*rr+2*x*z*l^2+3*x*z*l+2*x*rr^2*l+3*x*rr^2+2*x*rr*l^2+6*x*rr*l+4*x*rr+2*x*l^3+6*x*l^2+5*x*l+2*v^2*rr^2+2*v^2*rr*l+3*v^2*rr+2*v^2*l^2+3*v^2*l+2*v*z*rr^2+2*v*z*rr*l+3*v*z*rr+2*v*z*l^2+3*v*z*l+2*v*rr^2+2*v*rr*l+3*v*rr+2*v*l^2+3*v*l+2*z*rr^2*l+3*z*rr^2+2*z*rr*l^2+6*z*rr*l+4*z*rr+2*z*l^3+6*z*l^2+5*z*l+2*rr^4+2*rr^3*l+5*rr^3+4*rr^2*l^2+8*rr^2*l+4*rr^2+2*rr*l^3+8*rr*l^2+8*rr*l+rr+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Posc213_zero (x v z rr l:R):(u2Posc213 x v z rr l)=(4*v^2+4*v+4*z^2+4*z+4*rr*l+2*rr+2*l+1):=by
 unfold u2Posc213
 rw [u2Posc212_zero h8 x v z rr l,u2Posc141_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*rr+4*x^2*z*l+7*x^2*z+2*x^2*rr*l+x^2*rr+2*x^2*l^2+6*x^2*l+2*x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z^2+2*x*v*z*rr+2*x*v*z*l+6*x*v*z+2*x*v*l+x*v+2*x*z^2*rr+2*x*z^2*l+6*x*z^2+4*x*z*rr*l+5*x*z*rr+4*x*z*l^2+11*x*z*l+7*x*z+2*x*rr*l^2+4*x*rr*l+x*rr+2*x*l^3+6*x*l^2+6*x*l+x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+5*v^2*z+2*v^2*l^2+3*v^2*l+2*v*z^2*rr+2*v*z^2*l+6*v*z^2+v*z*rr+4*v*z*l^2+7*v*z*l+4*v*z+2*v*l^2+3*v*l+2*z^2*rr*l+3*z^2*rr+3*z^2*l+4*z^2+2*z*rr*l^2+4*z*rr*l+2*z*rr+2*z*l^3+8*z*l^2+8*z*l+z+rr*l^2+rr*l+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Posc214_zero (x v z rr l:R):(u2Posc214 x v z rr l)=(4*x+4*v^2+4*v+4*z^2+4*rr*l+2*rr+2*l+1):=by
 unfold u2Posc214
 rw [u2Posc211_zero h8 x v z rr l,u2Posc213_zero h8 x v z rr l] <;> linear_combination (z)*h8
theorem u2Posc215_zero (x v z rr l:R):(u2Posc215 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Posc215
 rw [u2Posc206_zero h8 x v z rr l,u2Posc214_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*v^2+2*x^2*v+2*x^2*z^2+2*x^2*rr*l+3*x^2*rr+x^2*l+x^2+2*x*v^2*rr+x*v^2+2*x*v*rr+x*v+2*x*z^2*rr+x*z^2+2*x*rr^2*l+x*rr^2+2*x*rr*l+x*rr)*h8
theorem u2Posc216_zero (x v z rr l:R):(u2Posc216 x v z rr l)=(4*x^2+4*x*l+6*x):=by
 unfold u2Posc216
 rw [u2Posc215_zero h8 x v z rr l] <;> linear_combination (-x^2-x*l-x)*h8
theorem u2Posc217_zero (x v z rr l:R):(u2Posc217 x v z rr l)=(4*x*z+4*x*l+2*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Posc217
 rw [u2Posc205_zero h8 x v z rr l,u2Posc216_zero h8 x v z rr l] <;> linear_combination (x^2+x)*h8
theorem u2Posc218_zero (x v z rr l:R):(u2Posc218 x v z rr l)=(4*x*z+4*x*l+6*x+4*v*z+4*z^2+4*z*l+6*z+6*l+3):=by
 unfold u2Posc218
 rw [u2Posc217_zero h8 x v z rr l] <;> linear_combination (x*z+x*l+v*z+z^2+z*l)*h8
theorem u2Posc219_zero (x v z rr l:R):(u2Posc219 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z^2+4*z*rr+4*z*l+2*z+4*rr*l+2*rr+2*l+1):=by
 unfold u2Posc219
 rw [u2Posc80_zero h8 x v z rr l,u2Posc218_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*l+5*x^2*z+5*x^2*l+4*x^2+2*x*v^2*z+2*x*v^2*l+3*x*v^2+4*x*v*z+2*x*v*l+3*x*v+2*x*z^2+3*x*z*rr+2*x*z*l+4*x*z+3*x*rr*l+4*x*rr+4*x*l+3*x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+5*v^2*z+3*v^2*l+v^2+2*v*z^2+3*v*z*rr+2*v*z*l+4*v*z+3*v*l+v+3*z^2*rr+z^2+3*z*rr*l+4*z*rr+z*l+2*z+4*rr*l+2*rr+2*l+1)*h8
theorem u2Posc220_zero (x v z rr l:R):(u2Posc220 x v z rr l)=(4*x^2+4*x+4*z^2+4*z+4*l^2+4*l+1):=by
 unfold u2Posc220
 rw [u2Posc141_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+2*x^2*z+2*x^2*l^2+2*x^2*l+4*x*v*z^2+4*x*v*z*l+2*x*v*z+4*x*z^2*l+6*x*z^2+8*x*z*l^2+14*x*z*l+4*x*z+4*x*l^3+8*x*l^2+4*x*l+2*v^2*z^2+4*v*z^2*l+6*v*z^2+4*v*z*l^2+6*v*z*l+v*z+2*z^2*l^2+6*z^2*l+4*z^2+4*z*l^3+12*z*l^2+10*z*l+z+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Posc221_zero (x v z rr l:R):(u2Posc221 x v z rr l)=(4*x^2+4*x*z+4*x*l+6*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Posc221
 rw [u2Posc220_zero h8 x v z rr l,u2Posc141_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*l+5*x^2*z+2*x^2*l^2+5*x^2*l+x^2+2*x*v*z+2*x*z^3+2*x*z^2*l+3*x*z^2+2*x*z*l^2+6*x*z*l+4*x*z+2*x*l^3+5*x*l^2+4*x*l+2*v*z^3+2*v*z^2+2*v*z*l^2+2*v*z*l+2*z^3*l+3*z^3+2*z^2*l^2+5*z^2*l+3*z^2+2*z*l^3+7*z*l^2+6*z*l+z+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Posc222_zero (x v z rr l:R):(u2Posc222 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Posc222
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (x^3+x^2*rr+x^2+x*v^2+x*v+x*rr^2+x*rr)*h8
theorem u2Posc223_zero (x v z rr l:R):(u2Posc223 x v z rr l)=(4*rr^2+4*rr+4*l^2+4*l+1):=by
 unfold u2Posc223
 rw [u2Posc142_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+4*x^2*rr^2+4*x^2*rr*l+2*x^2*rr+4*x^2*l^2+2*x^2*l+9*x^2+4*x*rr^2+4*x*rr*l+2*x*rr+4*x*l^2+2*x*l+7*x+2*rr^4+4*rr^3*l+2*rr^3+6*rr^2*l^2+4*rr^2*l+7*rr^2+4*rr*l^3+4*rr*l^2+8*rr*l+3*rr+2*l^4+2*l^3+7*l^2+3*l+6)*h8
theorem u2Posc224_zero (x v z rr l:R):(u2Posc224 x v z rr l)=(4*x^2+4*x+4*rr*l+6*rr+6*l+7):=by
 unfold u2Posc224
 rw [u2Posc223_zero h8 x v z rr l,u2Posc142_zero h8 x v z rr l] <;> linear_combination (2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+2*x^2*l+2*x*rr^2+2*x*rr+2*x*l^2+2*x*l+2*rr^4+2*rr^3*l+3*rr^3+4*rr^2*l^2+5*rr^2*l+5*rr^2+2*rr*l^3+5*rr*l^2+2*rr*l+3*rr+2*l^4+3*l^3+5*l^2+3*l)*h8
theorem u2Posc225_zero (x v z rr l:R):(u2Posc225 x v z rr l)=(4*x^2+4*x*l+6*x):=by
 unfold u2Posc225
 rw [u2Posc222_zero h8 x v z rr l,u2Posc224_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+3*x^3+2*x^2*rr*l+5*x^2*rr+3*x^2*l+4*x^2+2*x*rr^2*l+3*x*rr^2+4*x*rr*l+5*x*rr+x*l+x)*h8
theorem u2Posc226_zero (x v z rr l:R):(u2Posc226 x v z rr l)=(4*x*z+4*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Posc226
 rw [u2Posc221_zero h8 x v z rr l,u2Posc225_zero h8 x v z rr l] <;> linear_combination (x^2+x*l+x)*h8
theorem u2Posc227_zero (x v z rr l:R):(u2Posc227 x v z rr l)=(4*x):=by
 unfold u2Posc227
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*rr+3*x^2+2*x*v^2+2*x*v+2*x*rr^2+3*x*rr)*h8
theorem u2Posc228_zero (x v z rr l:R):(u2Posc228 x v z rr l)=(4*x^2):=by
 unfold u2Posc228
 rw [u2Posc227_zero h8 x v z rr l,u2Posc112_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+3*x^3+2*x^2*v^2+2*x^2*v+2*x^2*rr^2+3*x^2*rr)*h8
theorem u2Posc229_zero (x v z rr l:R):(u2Posc229 x v z rr l)=(4*x^2+4*x+4*z^2+4*z+4*l^2+4*l+1):=by
 unfold u2Posc229
 rw [u2Posc143_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+6*x^2*z+2*x^2*l^2+6*x^2*l+4*x^2+4*x*v^2*z+4*x*v^2*l+6*x*v^2+4*x*v*z^2+4*x*v*z*l+10*x*v*z+4*x*v*l+6*x*v+4*x*z^2*l+2*x*z^2+4*x*z*rr^2+4*x*z*rr+8*x*z*l^2+14*x*z*l+4*x*z+4*x*rr^2*l+6*x*rr^2+4*x*rr*l+6*x*rr+4*x*l^3+12*x*l^2+10*x*l+x+2*v^4+4*v^3*z+4*v^3+2*v^2*z^2+4*v^2*z*l+6*v^2*z+4*v^2*rr^2+4*v^2*rr+4*v^2*l^2+6*v^2*l+3*v^2+4*v*z^2*l+2*v*z^2+4*v*z*rr^2+4*v*z*rr+4*v*z*l^2+10*v*z*l+3*v*z+4*v*rr^2+4*v*rr+4*v*l^2+6*v*l+v+2*z^2*l^2+2*z^2*l+4*z*rr^2*l+2*z*rr^2+4*z*rr*l+2*z*rr+4*z*l^3+8*z*l^2+4*z*l+2*rr^4+4*rr^3+4*rr^2*l^2+6*rr^2*l+3*rr^2+4*rr*l^2+6*rr*l+rr+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Posc230_zero (x v z rr l:R):(u2Posc230 x v z rr l)=(4*x^2+4*x*z+4*x*l+2*x+4*v^2+4*v*z+4*v+4*z^2+4*z*l+6*z+4*rr^2+4*rr+2*l+1):=by
 unfold u2Posc230
 rw [u2Posc229_zero h8 x v z rr l,u2Posc143_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+3*x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+5*x^2*l+3*x^2+2*x*v^2+2*x*v*z+2*x*v+2*x*z^3+2*x*z^2*l+5*x*z^2+2*x*z*l^2+6*x*z*l+4*x*z+2*x*rr^2+2*x*rr+2*x*l^3+7*x*l^2+6*x*l+x+2*v^2*z^2+2*v^2*z+2*v^2*l^2+2*v^2*l+2*v*z^3+4*v*z^2+2*v*z*l^2+2*v*z*l+2*v*z+2*v*l^2+2*v*l+2*z^3*l+z^3+2*z^2*rr^2+2*z^2*rr+2*z^2*l^2+5*z^2*l+z^2+2*z*rr^2+2*z*rr+2*z*l^3+5*z*l^2+4*z*l+2*rr^2*l^2+2*rr^2*l+2*rr*l^2+2*rr*l+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Posc231_zero (x v z rr l:R):(u2Posc231 x v z rr l)=(4*x^2):=by
 unfold u2Posc231
 rw [u2Posc228_zero h8 x v z rr l,u2Posc230_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*z+2*x^3*l+x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z^2+2*x^2*z*l+3*x^2*z+2*x^2*rr^2+2*x^2*rr+x^2*l)*h8
theorem u2Posc232_zero (x v z rr l:R):(u2Posc232 x v z rr l)=(4*x^2+4*x*z+4*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Posc232
 rw [u2Posc226_zero h8 x v z rr l,u2Posc231_zero h8 x v z rr l] <;> ring
theorem u2Posc233_zero (x v z rr l:R):(u2Posc233 x v z rr l)=(4*x^2+4*x*rr+6*x):=by
 unfold u2Posc233
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (3*x^3+3*x^2*rr+4*x^2+3*x*v^2+3*x*v+3*x*rr^2+4*x*rr)*h8
theorem u2Posc234_zero (x v z rr l:R):(u2Posc234 x v z rr l)=(4*x*z+4*x*rr+4*x*l+6*x):=by
 unfold u2Posc234
 rw [u2Posc233_zero h8 x v z rr l,u2Posc141_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*rr+2*x^2*z*l+6*x^2*z+2*x^2*rr*l+x^2*rr+2*x^2*l^2+6*x^2*l+2*x^2+2*x*v*z*rr+3*x*v*z+2*x*z*rr*l+3*x*z*rr+3*x*z*l+4*x*z+2*x*rr*l^2+3*x*rr*l+3*x*l^2+4*x*l)*h8
theorem u2Posc235_zero (x v z rr l:R):(u2Posc235 x v z rr l)=(4*x*z+2*x):=by
 unfold u2Posc235
 rw [u2Posc234_zero h8 x v z rr l,u2Posc142_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*rr+2*x^3*l+3*x^3+2*x^2*z+2*x^2*rr+2*x^2*l+3*x^2+2*x*z*rr^2+2*x*z*rr*l+x*z*rr+2*x*z*l^2+x*z*l+3*x*z+2*x*rr^3+4*x*rr^2*l+4*x*rr^2+4*x*rr*l^2+5*x*rr*l+5*x*rr+2*x*l^3+4*x*l^2+5*x*l+5*x)*h8
theorem u2Posc236_zero (x v z rr l:R):(u2Posc236 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Posc236
 rw [u2Posc235_zero h8 x v z rr l,u2Posc143_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+2*x^2*z*l+4*x^2*z+x^2*l+x^2+2*x*v^2*z+x*v^2+2*x*v*z^2+3*x*v*z+x*v+2*x*z^2*l+x*z^2+2*x*z*rr^2+2*x*z*rr+2*x*z*l^2+4*x*z*l+x*z+x*rr^2+x*rr+x*l^2+x*l)*h8
theorem u2Posc237_zero (x v z rr l:R):(u2Posc237 x v z rr l)=(4*x^2+4*x*l+6*x):=by
 unfold u2Posc237
 rw [u2Posc236_zero h8 x v z rr l] <;> linear_combination (-x^2-x*l-x)*h8
theorem u2Posc238_zero (x v z rr l:R):(u2Posc238 x v z rr l)=(4*x*z+4*x*l+2*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Posc238
 rw [u2Posc232_zero h8 x v z rr l,u2Posc237_zero h8 x v z rr l] <;> linear_combination (x^2+x)*h8
theorem u2Posc239_zero (x v z rr l:R):(u2Posc239 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z^2+4*z*rr+4*z*l+2*z+4*rr*l+2*rr+2*l+5):=by
 unfold u2Posc239
 rw [u2Posc79_zero h8 x v z rr l,u2Posc238_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*l+3*x^2*z+3*x^2*l+x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z+2*x*v*l+x*v+2*x*z^2+x*z*rr+2*x*z*l+3*x*z+x*rr*l+3*x*l+x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+3*v^2*z+v^2*l+2*v*z^2+v*z*rr+2*v*z*l+3*v*z+v*l+z^2*rr+2*z^2+z*rr*l+2*z*l+z+l)*h8
theorem u2Posc240_zero (x v z rr l:R):(u2Posc240 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+2*x+4*v^2+4*v*z+4*v+4*z^2+4*z*rr+4*z*l+6*z+4*rr*l+6*rr+6*l+3):=by
 unfold u2Posc240
 rw [u2Posc239_zero h8 x v z rr l] <;> linear_combination (-x^2-x*z-x*rr-x*l-x-v^2-v*z-v-z^2-z*rr-z*l-z-rr*l-rr-l-1)*h8
theorem u2Posc241_zero (x v z rr l:R):(u2Posc241 x v z rr l)=(4):=by
 unfold u2Posc241
 rw [u2Posc219_zero h8 x v z rr l,u2Posc240_zero h8 x v z rr l] <;> linear_combination (x^2+x*z+x*rr+x*l+x+v^2+v*z+v+z^2+z*rr+z*l+z+rr*l+rr+l)*h8
theorem u2Posc242_zero (x v z rr l:R):(u2Posc242 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+2*x+4*v^2+4*v*z+4*v+4*z*rr+4*z*l+6*z+4*rr*l+6*rr+4*l^2+2*l+3):=by
 unfold u2Posc242
 rw [u2Posc80_zero h8 x v z rr l,u2Posc137_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*l+3*x^2*z+2*x^2*l^2+5*x^2*l+x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z+2*x*v*l+x*v+3*x*z*rr+2*x*z*l+2*x*z+3*x*rr*l+x*rr+2*x*l^2+4*x*l+x+2*v^3*z+2*v^2*z*l+3*v^2*z+2*v^2*l^2+3*v^2*l+3*v*z*rr+2*v*z*l+2*v*z+2*v*l^2+3*v*l+3*z*rr*l+z*rr+z*l+3*rr*l^2+4*rr*l+l^2+2*l)*h8
theorem u2Posc243_zero (x v z rr l:R):(u2Posc243 x v z rr l)=(4*v^2+4*v+4*z^2+4*z+6*rr+4*l^2+4*l+3):=by
 unfold u2Posc243
 rw [u2Posc242_zero h8 x v z rr l,u2Posc137_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*rr+6*x^2*z*l+3*x^2*z+2*x^2*rr*l+x^2*rr+4*x^2*l^2+5*x^2*l+x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z^2+2*x*v*z*rr+4*x*v*z*l+4*x*v*z+2*x*v*l+x*v+2*x*z^2*rr+4*x*z^2*l+4*x*z^2+6*x*z*rr*l+5*x*z*rr+8*x*z*l^2+10*x*z*l+4*x*z+4*x*rr*l^2+7*x*rr*l+2*x*rr+4*x*l^3+6*x*l^2+4*x*l+x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+3*v^2*z+2*v^2*l^2+3*v^2*l+2*v*z^2*rr+4*v*z^2*l+4*v*z^2+2*v*z*rr*l+3*v*z*rr+4*v*z*l^2+6*v*z*l+3*v*z+2*v*l^2+3*v*l+2*z^2*rr*l+z^2*rr+2*z^2*l^2+4*z^2*l+z^2+4*z*rr*l^2+7*z*rr*l+2*z*rr+4*z*l^3+8*z*l^2+7*z*l+z+2*rr*l^3+6*rr*l^2+5*rr*l+2*l^4+4*l^3+3*l^2+2*l)*h8
theorem u2Posc244_zero (x v z rr l:R):(u2Posc244 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z*rr+4*z*l+6*z+4*rr*l+2*rr+4*l^2+6*l+5):=by
 unfold u2Posc244
 rw [u2Posc79_zero h8 x v z rr l,u2Posc141_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*l+5*x^2*z+2*x^2*l^2+5*x^2*l+x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z+2*x*v*l+x*v+x*z*rr+2*x*z*l+5*x*z+x*rr*l+2*x*l^2+5*x*l+x+2*v^3*z+2*v^2*z*l+5*v^2*z+2*v^2*l^2+3*v^2*l+v*z*rr+2*v*z*l+5*v*z+2*v*l^2+3*v*l+z*rr*l+z*rr+2*z*l+3*z+rr*l^2+rr*l+2*l^2+3*l)*h8
theorem u2Posc245_zero (x v z rr l:R):(u2Posc245 x v z rr l)=(4*v^2+4*v+4*z^2+4*z+2*rr+4*l^2+4*l+5):=by
 unfold u2Posc245
 rw [u2Posc244_zero h8 x v z rr l,u2Posc141_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*rr+6*x^2*z*l+7*x^2*z+2*x^2*rr*l+x^2*rr+4*x^2*l^2+7*x^2*l+2*x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z^2+2*x*v*z*rr+4*x*v*z*l+6*x*v*z+2*x*v*l+x*v+2*x*z^2*rr+4*x*z^2*l+6*x*z^2+6*x*z*rr*l+5*x*z*rr+8*x*z*l^2+16*x*z*l+9*x*z+4*x*rr*l^2+5*x*rr*l+x*rr+4*x*l^3+10*x*l^2+9*x*l+2*x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+5*v^2*z+2*v^2*l^2+3*v^2*l+2*v*z^2*rr+4*v*z^2*l+6*v*z^2+2*v*z*rr*l+v*z*rr+4*v*z*l^2+8*v*z*l+6*v*z+2*v*l^2+3*v*l+2*z^2*rr*l+3*z^2*rr+2*z^2*l^2+6*z^2*l+4*z^2+4*z*rr*l^2+7*z*rr*l+2*z*rr+4*z*l^3+12*z*l^2+12*z*l+4*z+2*rr*l^3+4*rr*l^2+2*rr*l+2*l^4+6*l^3+7*l^2+4*l)*h8
theorem u2Posc246_zero (x v z rr l:R):(u2Posc246 x v z rr l)=0:=by
 unfold u2Posc246
 rw [u2Posc243_zero h8 x v z rr l,u2Posc245_zero h8 x v z rr l] <;> linear_combination (v^2+v+z^2+z+rr+l^2+l+1)*h8
theorem u2Posc247_zero (x v z rr l:R):(u2Posc247 x v z rr l)=(4*x):=by
 unfold u2Posc247
 rw [u2Posc112_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*rr+3*x^2+2*x*v^2+2*x*v+2*x*rr^2+3*x*rr)*h8
theorem u2Posc248_zero (x v z rr l:R):(u2Posc248 x v z rr l)=(4*x+4*v^2+4*v+4*l^2+2*l+3):=by
 unfold u2Posc248
 rw [u2Posc80_zero h8 x v z rr l,u2Posc138_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3+2*x^2*v^2+2*x^2*v+2*x^2*rr^2+2*x^2*rr*l+6*x^2*rr+2*x^2*l^2+3*x^2*l+2*x^2+2*x*rr^2+2*x*rr*l+3*x*rr+2*x*l^2+3*x*l+2*v^2*rr^2+2*v^2*rr*l+3*v^2*rr+2*v^2*l^2+3*v^2*l+2*v*rr^2+2*v*rr*l+3*v*rr+2*v*l^2+3*v*l+3*rr^3+3*rr^2*l+6*rr^2+3*rr*l^2+6*rr*l+3*rr+l^2+2*l)*h8
theorem u2Posc249_zero (x v z rr l:R):(u2Posc249 x v z rr l)=(4*x*z+6*x+4*v*z+2*z+4*rr^2+4*rr+4*l^2+4*l+3):=by
 unfold u2Posc249
 rw [u2Posc248_zero h8 x v z rr l,u2Posc139_zero h8 x v z rr l] <;> linear_combination (2*x^2*z+2*x^2*l+3*x^2+2*x*v^2*z+2*x*v^2*l+5*x*v^2+4*x*v*z+2*x*v*l+5*x*v+2*x*z*l^2+3*x*z*l+4*x*z+2*x*rr^2+2*x*rr+2*x*l^3+6*x*l^2+6*x*l+2*x+2*v^4+2*v^3*z+4*v^3+2*v^2*z*l+5*v^2*z+2*v^2*rr^2+2*v^2*rr+4*v^2*l^2+4*v^2*l+4*v^2+2*v*z*l^2+3*v*z*l+4*v*z+2*v*rr^2+2*v*rr+4*v*l^2+4*v*l+2*v+2*z*l^3+4*z*l^2+3*z*l+2*z+2*rr^2*l^2+rr^2*l+rr^2+2*rr*l^2+rr*l+rr+2*l^4+4*l^3+3*l^2+2*l)*h8
theorem u2Posc250_zero (x v z rr l:R):(u2Posc250 x v z rr l)=(4*v^2+4*v+4*l^2+2*l+3):=by
 unfold u2Posc250
 rw [u2Posc79_zero h8 x v z rr l,u2Posc142_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+2*x^2*v^2+2*x^2*v+2*x^2*rr^2+2*x^2*rr*l+2*x^2*rr+2*x^2*l^2+x^2*l+8*x^2+2*x*v^2+2*x*v+2*x*rr^2+2*x*rr*l+2*x*rr+2*x*l^2+x*l+6*x+2*v^2*rr^2+2*v^2*rr*l+v^2*rr+2*v^2*l^2+v^2*l+3*v^2+2*v*rr^2+2*v*rr*l+v*rr+2*v*l^2+v*l+3*v+rr^3+rr^2*l+3*rr^2+rr*l^2+3*rr*l+3*rr+2*l^2+l+4)*h8
theorem u2Posc251_zero (x v z rr l:R):(u2Posc251 x v z rr l)=(4*x*z+2*x+4*v*z+6*z+4*rr^2+4*rr+4*l^2+4*l+3):=by
 unfold u2Posc251
 rw [u2Posc250_zero h8 x v z rr l,u2Posc143_zero h8 x v z rr l] <;> linear_combination (2*x*v^2*z+2*x*v^2*l+3*x*v^2+2*x*v*z+2*x*v*l+3*x*v+2*x*z*l^2+x*z*l+x*z+2*x*l^3+4*x*l^2+3*x*l+2*x+2*v^4+2*v^3*z+4*v^3+2*v^2*z*l+3*v^2*z+2*v^2*rr^2+2*v^2*rr+4*v^2*l^2+4*v^2*l+4*v^2+2*v*z*l^2+3*v*z*l+2*v*z+2*v*rr^2+2*v*rr+4*v*l^2+4*v*l+2*v+2*z*l^3+2*z*l^2+2*z*l+2*rr^2*l^2+rr^2*l+rr^2+2*rr*l^2+rr*l+rr+2*l^4+4*l^3+3*l^2+2*l)*h8
theorem u2Posc252_zero (x v z rr l:R):(u2Posc252 x v z rr l)=(6):=by
 unfold u2Posc252
 rw [u2Posc249_zero h8 x v z rr l,u2Posc251_zero h8 x v z rr l] <;> linear_combination (x*z+x+v*z+z+rr^2+rr+l^2+l)*h8
theorem u2Posc253_zero (x v z rr l:R):(u2Posc253 x v z rr l)=0:=by
 unfold u2Posc253
 rw [u2Posc247_zero h8 x v z rr l,u2Posc252_zero h8 x v z rr l] <;> linear_combination (3*x)*h8
theorem u2Posc254_zero (x v z rr l:R):(u2Posc254 x v z rr l)=0:=by
 unfold u2Posc254
 rw [u2Posc246_zero h8 x v z rr l,u2Posc253_zero h8 x v z rr l] <;> ring
theorem u2Posc255_zero (x v z rr l:R):(u2Posc255 x v z rr l)=(4):=by
 unfold u2Posc255
 rw [u2Posc241_zero h8 x v z rr l,u2Posc100_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2*l+v^2+2*v*l+v+2*rr^2*l+rr^2+2*rr*l+rr+3*l+1)*h8
theorem u2Posc256_zero (x v z rr l:R):(u2Posc256 x v z rr l)=(4):=by
 unfold u2Posc256
 rw [u2Posc80_zero h8 x v z rr l,u2Posc192_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2+2*v+3*rr+1)*h8
theorem u2Posc257_zero (x v z rr l:R):(u2Posc257 x v z rr l)=0:=by
 unfold u2Posc257
 rw [u2Posc256_zero h8 x v z rr l,u2Posc104_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*v^2*rr+2*v^2*l+v^2+2*v*rr+2*v*l+v+2*rr^3+2*rr^2*l+rr^2+2*rr*l+3*rr+2)*h8
theorem u2Posc258_zero (x v z rr l:R):(u2Posc258 x v z rr l)=0:=by
 unfold u2Posc258
 rw [u2Posc257_zero h8 x v z rr l] <;> ring
theorem u2Posc259_zero (x v z rr l:R):(u2Posc259 x v z rr l)=(4):=by
 unfold u2Posc259
 rw [u2Posc255_zero h8 x v z rr l,u2Posc258_zero h8 x v z rr l] <;> ring
theorem u2Posc260_zero (x v z rr l:R):(u2Posc260 x v z rr l)=(4):=by
 unfold u2Posc260
 rw [u2Posc259_zero h8 x v z rr l] <;> linear_combination (-2)*h8
theorem u2Posc261_zero (x v z rr l:R):(u2Posc261 x v z rr l)=(4):=by
 unfold u2Posc261
 rw [u2Posc192_zero h8 x v z rr l,u2Posc100_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2*l+v^2+2*v*l+v+2*rr^2*l+rr^2+2*rr*l+rr+3*l+1)*h8
theorem u2Posc262_zero (x v z rr l:R):(u2Posc262 x v z rr l)=(4):=by
 unfold u2Posc262
 rw [u2Posc79_zero h8 x v z rr l,u2Posc241_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2+2*v+rr+2)*h8
theorem u2Posc263_zero (x v z rr l:R):(u2Posc263 x v z rr l)=0:=by
 unfold u2Posc263
 rw [u2Posc262_zero h8 x v z rr l,u2Posc104_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*v^2*rr+2*v^2*l+v^2+2*v*rr+2*v*l+v+2*rr^3+2*rr^2*l+rr^2+2*rr*l+3*rr+2)*h8
theorem u2Posc264_zero (x v z rr l:R):(u2Posc264 x v z rr l)=(4):=by
 unfold u2Posc264
 rw [u2Posc261_zero h8 x v z rr l,u2Posc263_zero h8 x v z rr l] <;> ring
theorem u2Posc265_zero (x v z rr l:R):(u2Posc265 x v z rr l)=(4):=by
 unfold u2Posc265
 rw [u2Posc264_zero h8 x v z rr l] <;> linear_combination (-2)*h8
theorem u2Posc266_zero (x v z rr l:R):(u2Posc266 x v z rr l)=(4*rr^2+4*rr+1):=by
 unfold u2Posc266
 rw [u2Posc134_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x*v^2*z+4*x*v*z+6*x*z*rr+4*x*z*l^2+4*x*z*l+3*x*z+2*v^4+4*v^3+6*v^2*rr+4*v^2*l^2+4*v^2*l+5*v^2+6*v*rr+4*v*l^2+4*v*l+3*v+4*rr^2+6*rr*l^2+6*rr*l+4*rr+2*l^4+4*l^3+5*l^2+3*l+1)*h8
theorem u2Posc267_zero (x v z rr l:R):(u2Posc267 x v z rr l)=(4*x*z+4*v^2+4*v+4*rr^2+2*rr+4*l^2+4*l+3):=by
 unfold u2Posc267
 rw [u2Posc266_zero h8 x v z rr l,u2Posc134_zero h8 x v z rr l] <;> linear_combination (2*x*z*rr^2+2*x*z*rr+2*v^2*rr^2+2*v^2*rr+2*v*rr^2+2*v*rr+3*rr^3+2*rr^2*l^2+2*rr^2*l+4*rr^2+2*rr*l^2+2*rr*l+2*rr)*h8
theorem u2Posc268_zero (x v z rr l:R):(u2Posc268 x v z rr l)=(4):=by
 unfold u2Posc268
 rw [u2Posc267_zero h8 x v z rr l] <;> linear_combination (2*x*z+2*v^2+2*v+2*rr^2+rr+2*l^2+2*l+1)*h8
theorem u2Posc269_zero (x v z rr l:R):(u2Posc269 x v z rr l)=(4):=by
 unfold u2Posc269
 rw [u2Posc268_zero h8 x v z rr l,u2Posc109_zero h8 x v z rr l] <;> linear_combination (2*v^2+2*v+2*rr^2+2*rr+2*l^2+2*l)*h8
theorem u2Posc270_zero (x v z rr l:R):(u2Posc270 x v z rr l)=(4):=by
 unfold u2Posc270
 rw [u2Posc269_zero h8 x v z rr l,u2Posc109_zero h8 x v z rr l] <;> linear_combination (2*v^2+2*v+2*rr^2+2*rr+2*l^2+2*l)*h8
theorem u2Posc271_zero (x v z rr l:R):(u2Posc271 x v z rr l)=(4):=by
 unfold u2Posc271
 rw [u2Posc270_zero h8 x v z rr l,u2Posc79_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2+2*v+rr+2)*h8
theorem u2Posc272_zero (x v z rr l:R):(u2Posc272 x v z rr l)=0:=by
 unfold u2Posc272
 rw [u2Posc271_zero h8 x v z rr l,u2Posc260_zero h8 x v z rr l] <;> linear_combination (1)*h8
theorem u2Posc273_zero (x v z rr l:R):(u2Posc273 x v z rr l)=(4):=by
 unfold u2Posc273
 rw [u2Posc270_zero h8 x v z rr l,u2Posc80_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2+2*v+3*rr+1)*h8
theorem u2Posc274_zero (x v z rr l:R):(u2Posc274 x v z rr l)=0:=by
 unfold u2Posc274
 rw [u2Posc273_zero h8 x v z rr l,u2Posc265_zero h8 x v z rr l] <;> linear_combination (1)*h8
theorem u2Posc275_zero (x v z rr l:R):(u2Posc275 x v z rr l)=(4):=by
 unfold u2Posc275
 rw [u2Posc270_zero h8 x v z rr l,u2Posc79_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2+2*v+rr+2)*h8
theorem u2Posc276_zero (x v z rr l:R):(u2Posc276 x v z rr l)=(4):=by
 unfold u2Posc276
 rw [u2Posc260_zero h8 x v z rr l] <;> linear_combination (-1)*h8
theorem u2Posc277_zero (x v z rr l:R):(u2Posc277 x v z rr l)=0:=by
 unfold u2Posc277
 rw [u2Posc275_zero h8 x v z rr l,u2Posc276_zero h8 x v z rr l] <;> linear_combination (1)*h8
theorem u2Posc278_zero (x v z rr l:R):(u2Posc278 x v z rr l)=(4):=by
 unfold u2Posc278
 rw [u2Posc270_zero h8 x v z rr l,u2Posc80_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2+2*v+3*rr+1)*h8
theorem u2Posc279_zero (x v z rr l:R):(u2Posc279 x v z rr l)=(4):=by
 unfold u2Posc279
 rw [u2Posc265_zero h8 x v z rr l] <;> linear_combination (-1)*h8
theorem u2Posc280_zero (x v z rr l:R):(u2Posc280 x v z rr l)=0:=by
 unfold u2Posc280
 rw [u2Posc278_zero h8 x v z rr l,u2Posc279_zero h8 x v z rr l] <;> linear_combination (1)*h8
theorem u2Posc281_zero (x v z rr l:R):(u2Posc281 x v z rr l)=(4*rr+6):=by
 unfold u2Posc281
 rw [u2Posc134_zero h8 x v z rr l] <;> linear_combination (-3*x*z-3*v^2-3*v-5*rr-3*l^2-3*l-3)*h8
theorem u2Posc282_zero (x v z rr l:R):(u2Posc282 x v z rr l)=(4*rr+6):=by
 unfold u2Posc282
 rw [u2Posc281_zero h8 x v z rr l,u2Posc109_zero h8 x v z rr l] <;> linear_combination (2*v^2*rr+3*v^2+2*v*rr+3*v+2*rr^3+5*rr^2+2*rr*l^2+2*rr*l+3*rr+3*l^2+3*l)*h8
theorem u2Posc283_zero (x v z rr l:R):(u2Posc283 x v z rr l)=0:=by
 unfold u2Posc283
 rw [u2Posc282_zero h8 x v z rr l,u2Posc254_zero h8 x v z rr l] <;> ring
theorem unit2DAGPos_zero (x v z rr l:R):unit2DAGPos x v z rr l=0:=by
 unfold unit2DAGPos
 funext i
 fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,Pi.zero_apply,u2Posc272_zero h8 x v z rr l,u2Posc274_zero h8 x v z rr l,u2Posc277_zero h8 x v z rr l,u2Posc280_zero h8 x v z rr l,u2Posc283_zero h8 x v z rr l] <;> rfl
#print axioms unit2DAGPos_zero
end AtlasD6SevenActual

