import D6SourceSevenUnit2Normalized
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
@[irreducible] def u2Negc0 (x v z rr l:R):R:=x*4
@[irreducible] def u2Negc1 (x v z rr l:R):R:=(u2Negc0 x v z rr l)+(-1)
@[irreducible] def u2Negc2 (x v z rr l:R):R:=v*2
@[irreducible] def u2Negc3 (x v z rr l:R):R:=(u2Negc2 x v z rr l)+1
@[irreducible] def u2Negc4 (x v z rr l:R):R:=rr*2
@[irreducible] def u2Negc5 (x v z rr l:R):R:=(u2Negc4 x v z rr l)+1
@[irreducible] def u2Negc6 (x v z rr l:R):R:=z*2
@[irreducible] def u2Negc7 (x v z rr l:R):R:=l*2
@[irreducible] def u2Negc8 (x v z rr l:R):R:=(u2Negc7 x v z rr l)+1
@[irreducible] def u2Negc9 (x v z rr l:R):R:=(u2Negc1 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc10 (x v z rr l:R):R:=x*(-3)
@[irreducible] def u2Negc11 (x v z rr l:R):R:=x*30
@[irreducible] def u2Negc12 (x v z rr l:R):R:=(u2Negc11 x v z rr l)*x
@[irreducible] def u2Negc13 (x v z rr l:R):R:=(u2Negc10 x v z rr l)+(u2Negc12 x v z rr l)
@[irreducible] def u2Negc14 (x v z rr l:R):R:=x*x
@[irreducible] def u2Negc15 (x v z rr l:R):R:=(u2Negc14 x v z rr l)*x
@[irreducible] def u2Negc16 (x v z rr l:R):R:=(u2Negc15 x v z rr l)*(-160)
@[irreducible] def u2Negc17 (x v z rr l:R):R:=(u2Negc13 x v z rr l)+(u2Negc16 x v z rr l)
@[irreducible] def u2Negc18 (x v z rr l:R):R:=x*x
@[irreducible] def u2Negc19 (x v z rr l:R):R:=(u2Negc18 x v z rr l)*(u2Negc18 x v z rr l)
@[irreducible] def u2Negc20 (x v z rr l:R):R:=(u2Negc19 x v z rr l)*480
@[irreducible] def u2Negc21 (x v z rr l:R):R:=(u2Negc17 x v z rr l)+(u2Negc20 x v z rr l)
@[irreducible] def u2Negc22 (x v z rr l:R):R:=x*x
@[irreducible] def u2Negc23 (x v z rr l:R):R:=(u2Negc22 x v z rr l)*(u2Negc22 x v z rr l)
@[irreducible] def u2Negc24 (x v z rr l:R):R:=(u2Negc23 x v z rr l)*x
@[irreducible] def u2Negc25 (x v z rr l:R):R:=(u2Negc24 x v z rr l)*(-768)
@[irreducible] def u2Negc26 (x v z rr l:R):R:=(u2Negc21 x v z rr l)+(u2Negc25 x v z rr l)
@[irreducible] def u2Negc27 (x v z rr l:R):R:=x*x
@[irreducible] def u2Negc28 (x v z rr l:R):R:=(u2Negc27 x v z rr l)*x
@[irreducible] def u2Negc29 (x v z rr l:R):R:=(u2Negc28 x v z rr l)*(u2Negc28 x v z rr l)
@[irreducible] def u2Negc30 (x v z rr l:R):R:=(u2Negc29 x v z rr l)*512
@[irreducible] def u2Negc31 (x v z rr l:R):R:=(u2Negc26 x v z rr l)+(u2Negc30 x v z rr l)
@[irreducible] def u2Negc32 (x v z rr l:R):R:=(u2Negc3 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc33 (x v z rr l:R):R:=(u2Negc32 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc34 (x v z rr l:R):R:=(u2Negc31 x v z rr l)*(u2Negc33 x v z rr l)
@[irreducible] def u2Negc35 (x v z rr l:R):R:=(u2Negc34 x v z rr l)*2
@[irreducible] def u2Negc36 (x v z rr l:R):R:=(u2Negc35 x v z rr l)*(u2Negc35 x v z rr l)
@[irreducible] def u2Negc37 (x v z rr l:R):R:=(u2Negc36 x v z rr l)+1
@[irreducible] def u2Negc38 (x v z rr l:R):R:=(u2Negc37 x v z rr l)*3
@[irreducible] def u2Negc39 (x v z rr l:R):R:=(u2Negc34 x v z rr l)*6
@[irreducible] def u2Negc40 (x v z rr l:R):R:=(u2Negc39 x v z rr l)*(u2Negc34 x v z rr l)
@[irreducible] def u2Negc41 (x v z rr l:R):R:=(u2Negc40 x v z rr l)+1
@[irreducible] def u2Negc42 (x v z rr l:R):R:=(u2Negc3 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc43 (x v z rr l:R):R:=(u2Negc42 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc44 (x v z rr l:R):R:=(u2Negc43 x v z rr l)*(u2Negc5 x v z rr l)
@[irreducible] def u2Negc45 (x v z rr l:R):R:=(u2Negc3 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc46 (x v z rr l:R):R:=(u2Negc45 x v z rr l)+(u2Negc3 x v z rr l)
@[irreducible] def u2Negc47 (x v z rr l:R):R:=(u2Negc46 x v z rr l)+1
@[irreducible] def u2Negc48 (x v z rr l:R):R:=v*(u2Negc47 x v z rr l)
@[irreducible] def u2Negc49 (x v z rr l:R):R:=(u2Negc3 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc50 (x v z rr l:R):R:=(u2Negc49 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc51 (x v z rr l:R):R:=(u2Negc50 x v z rr l)*rr
@[irreducible] def u2Negc52 (x v z rr l:R):R:=(u2Negc48 x v z rr l)+(u2Negc51 x v z rr l)
@[irreducible] def u2Negc53 (x v z rr l:R):R:=(u2Negc41 x v z rr l)*(u2Negc41 x v z rr l)
@[irreducible] def u2Negc54 (x v z rr l:R):R:=(u2Negc41 x v z rr l)+(u2Negc53 x v z rr l)
@[irreducible] def u2Negc55 (x v z rr l:R):R:=(u2Negc54 x v z rr l)+(u2Negc52 x v z rr l)
@[irreducible] def u2Negc56 (x v z rr l:R):R:=(u2Negc52 x v z rr l)*(u2Negc52 x v z rr l)
@[irreducible] def u2Negc57 (x v z rr l:R):R:=(u2Negc55 x v z rr l)+(u2Negc56 x v z rr l)
@[irreducible] def u2Negc58 (x v z rr l:R):R:=(u2Negc57 x v z rr l)*2
@[irreducible] def u2Negc59 (x v z rr l:R):R:=(u2Negc58 x v z rr l)+1
@[irreducible] def u2Negc60 (x v z rr l:R):R:=0-(u2Negc52 x v z rr l)
@[irreducible] def u2Negc61 (x v z rr l:R):R:=(u2Negc41 x v z rr l)+(u2Negc60 x v z rr l)
@[irreducible] def u2Negc62 (x v z rr l:R):R:=(u2Negc61 x v z rr l)*2
@[irreducible] def u2Negc63 (x v z rr l:R):R:=(u2Negc41 x v z rr l)+1
@[irreducible] def u2Negc64 (x v z rr l:R):R:=(u2Negc63 x v z rr l)+(u2Negc52 x v z rr l)
@[irreducible] def u2Negc65 (x v z rr l:R):R:=(u2Negc62 x v z rr l)*(u2Negc64 x v z rr l)
@[irreducible] def u2Negc66 (x v z rr l:R):R:=(u2Negc6 x v z rr l)*(u2Negc35 x v z rr l)
@[irreducible] def u2Negc67 (x v z rr l:R):R:=0-1
@[irreducible] def u2Negc68 (x v z rr l:R):R:=(u2Negc66 x v z rr l)+(u2Negc67 x v z rr l)
@[irreducible] def u2Negc69 (x v z rr l:R):R:=(u2Negc3 x v z rr l)*(u2Negc68 x v z rr l)
@[irreducible] def u2Negc70 (x v z rr l:R):R:=(u2Negc6 x v z rr l)+(u2Negc35 x v z rr l)
@[irreducible] def u2Negc71 (x v z rr l:R):R:=(u2Negc3 x v z rr l)*(u2Negc70 x v z rr l)
@[irreducible] def u2Negc72 (x v z rr l:R):R:=(u2Negc38 x v z rr l)*(u2Negc44 x v z rr l)
@[irreducible] def u2Negc73 (x v z rr l:R):R:=(u2Negc72 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc74 (x v z rr l:R):R:=(u2Negc73 x v z rr l)*(u2Negc9 x v z rr l)
@[irreducible] def u2Negc75 (x v z rr l:R):R:=(u2Negc8 x v z rr l)*(u2Negc44 x v z rr l)
@[irreducible] def u2Negc76 (x v z rr l:R):R:=0-(u2Negc1 x v z rr l)
@[irreducible] def u2Negc77 (x v z rr l:R):R:=(u2Negc76 x v z rr l)*(u2Negc1 x v z rr l)
@[irreducible] def u2Negc78 (x v z rr l:R):R:=(u2Negc77 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc79 (x v z rr l:R):R:=(u2Negc78 x v z rr l)*(u2Negc74 x v z rr l)
@[irreducible] def u2Negc80 (x v z rr l:R):R:=(u2Negc3 x v z rr l)*(u2Negc74 x v z rr l)
@[irreducible] def u2Negc81 (x v z rr l:R):R:=0-(u2Negc75 x v z rr l)
@[irreducible] def u2Negc82 (x v z rr l:R):R:=(u2Negc81 x v z rr l)*(u2Negc69 x v z rr l)
@[irreducible] def u2Negc83 (x v z rr l:R):R:=(u2Negc82 x v z rr l)*(u2Negc9 x v z rr l)
@[irreducible] def u2Negc84 (x v z rr l:R):R:=(u2Negc83 x v z rr l)*(u2Negc74 x v z rr l)
@[irreducible] def u2Negc85 (x v z rr l:R):R:=(u2Negc75 x v z rr l)*(u2Negc69 x v z rr l)
@[irreducible] def u2Negc86 (x v z rr l:R):R:=(u2Negc85 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc87 (x v z rr l:R):R:=(u2Negc86 x v z rr l)*(u2Negc74 x v z rr l)
@[irreducible] def u2Negc88 (x v z rr l:R):R:=(u2Negc38 x v z rr l)+(u2Negc71 x v z rr l)
@[irreducible] def u2Negc89 (x v z rr l:R):R:=(u2Negc75 x v z rr l)*(u2Negc88 x v z rr l)
@[irreducible] def u2Negc90 (x v z rr l:R):R:=(u2Negc89 x v z rr l)*(u2Negc9 x v z rr l)
@[irreducible] def u2Negc91 (x v z rr l:R):R:=0-(u2Negc71 x v z rr l)
@[irreducible] def u2Negc92 (x v z rr l:R):R:=(u2Negc38 x v z rr l)+(u2Negc91 x v z rr l)
@[irreducible] def u2Negc93 (x v z rr l:R):R:=(u2Negc75 x v z rr l)*(u2Negc92 x v z rr l)
@[irreducible] def u2Negc94 (x v z rr l:R):R:=(u2Negc93 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc95 (x v z rr l:R):R:=0-(u2Negc8 x v z rr l)
@[irreducible] def u2Negc96 (x v z rr l:R):R:=(u2Negc95 x v z rr l)*(u2Negc59 x v z rr l)
@[irreducible] def u2Negc97 (x v z rr l:R):R:=(u2Negc96 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc98 (x v z rr l:R):R:=(u2Negc97 x v z rr l)*(u2Negc9 x v z rr l)
@[irreducible] def u2Negc99 (x v z rr l:R):R:=(u2Negc74 x v z rr l)*(u2Negc74 x v z rr l)
@[irreducible] def u2Negc100 (x v z rr l:R):R:=(u2Negc98 x v z rr l)*(u2Negc99 x v z rr l)
@[irreducible] def u2Negc101 (x v z rr l:R):R:=0-(u2Negc8 x v z rr l)
@[irreducible] def u2Negc102 (x v z rr l:R):R:=(u2Negc101 x v z rr l)*(u2Negc65 x v z rr l)
@[irreducible] def u2Negc103 (x v z rr l:R):R:=(u2Negc102 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc104 (x v z rr l:R):R:=(u2Negc103 x v z rr l)*(u2Negc74 x v z rr l)
@[irreducible] def u2Negc105 (x v z rr l:R):R:=(u2Negc100 x v z rr l)*(u2Negc100 x v z rr l)
@[irreducible] def u2Negc106 (x v z rr l:R):R:=(u2Negc79 x v z rr l)*(u2Negc80 x v z rr l)
@[irreducible] def u2Negc107 (x v z rr l:R):R:=(u2Negc106 x v z rr l)*(u2Negc104 x v z rr l)
@[irreducible] def u2Negc108 (x v z rr l:R):R:=(u2Negc107 x v z rr l)*(u2Negc104 x v z rr l)
@[irreducible] def u2Negc109 (x v z rr l:R):R:=(u2Negc105 x v z rr l)+(u2Negc108 x v z rr l)
@[irreducible] def u2Negc110 (x v z rr l:R):R:=(u2Negc74 x v z rr l)*(u2Negc74 x v z rr l)
@[irreducible] def u2Negc111 (x v z rr l:R):R:=(u2Negc110 x v z rr l)*(u2Negc74 x v z rr l)
@[irreducible] def u2Negc112 (x v z rr l:R):R:=(u2Negc34 x v z rr l)*(u2Negc111 x v z rr l)
@[irreducible] def u2Negc113 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*6
@[irreducible] def u2Negc114 (x v z rr l:R):R:=(u2Negc113 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc115 (x v z rr l:R):R:=(u2Negc114 x v z rr l)*(u2Negc74 x v z rr l)
@[irreducible] def u2Negc116 (x v z rr l:R):R:=(u2Negc115 x v z rr l)*(u2Negc75 x v z rr l)
@[irreducible] def u2Negc117 (x v z rr l:R):R:=(u2Negc116 x v z rr l)*(u2Negc75 x v z rr l)
@[irreducible] def u2Negc118 (x v z rr l:R):R:=(u2Negc117 x v z rr l)*(u2Negc9 x v z rr l)
@[irreducible] def u2Negc119 (x v z rr l:R):R:=(u2Negc118 x v z rr l)*(u2Negc9 x v z rr l)
@[irreducible] def u2Negc120 (x v z rr l:R):R:=(u2Negc119 x v z rr l)*(u2Negc38 x v z rr l)
@[irreducible] def u2Negc121 (x v z rr l:R):R:=(u2Negc120 x v z rr l)*(u2Negc71 x v z rr l)
@[irreducible] def u2Negc122 (x v z rr l:R):R:=0-(u2Negc121 x v z rr l)
@[irreducible] def u2Negc123 (x v z rr l:R):R:=(u2Negc109 x v z rr l)+(u2Negc122 x v z rr l)
@[irreducible] def u2Negc124 (x v z rr l:R):R:=(u2Negc9 x v z rr l)*(u2Negc9 x v z rr l)
@[irreducible] def u2Negc125 (x v z rr l:R):R:=(u2Negc124 x v z rr l)*(u2Negc9 x v z rr l)
@[irreducible] def u2Negc126 (x v z rr l:R):R:=(u2Negc125 x v z rr l)*(-3)
@[irreducible] def u2Negc127 (x v z rr l:R):R:=(u2Negc74 x v z rr l)*(u2Negc74 x v z rr l)
@[irreducible] def u2Negc128 (x v z rr l:R):R:=(u2Negc127 x v z rr l)*(u2Negc74 x v z rr l)
@[irreducible] def u2Negc129 (x v z rr l:R):R:=(u2Negc126 x v z rr l)*(u2Negc128 x v z rr l)
@[irreducible] def u2Negc130 (x v z rr l:R):R:=(u2Negc129 x v z rr l)*(u2Negc75 x v z rr l)
@[irreducible] def u2Negc131 (x v z rr l:R):R:=(u2Negc130 x v z rr l)*(u2Negc75 x v z rr l)
@[irreducible] def u2Negc132 (x v z rr l:R):R:=(u2Negc131 x v z rr l)*(u2Negc69 x v z rr l)
@[irreducible] def u2Negc133 (x v z rr l:R):R:=(u2Negc132 x v z rr l)*(u2Negc3 x v z rr l)
@[irreducible] def u2Negc134 (x v z rr l:R):R:=(u2Negc133 x v z rr l)*(u2Negc38 x v z rr l)
@[irreducible] def u2Negc135 (x v z rr l:R):R:=0-(u2Negc79 x v z rr l)
@[irreducible] def u2Negc136 (x v z rr l:R):R:=(u2Negc135 x v z rr l)*(u2Negc94 x v z rr l)
@[irreducible] def u2Negc137 (x v z rr l:R):R:=(u2Negc136 x v z rr l)*(u2Negc123 x v z rr l)
@[irreducible] def u2Negc138 (x v z rr l:R):R:=(u2Negc134 x v z rr l)*(u2Negc84 x v z rr l)
@[irreducible] def u2Negc139 (x v z rr l:R):R:=(u2Negc134 x v z rr l)*(u2Negc90 x v z rr l)
@[irreducible] def u2Negc140 (x v z rr l:R):R:=(u2Negc80 x v z rr l)*(u2Negc90 x v z rr l)
@[irreducible] def u2Negc141 (x v z rr l:R):R:=(u2Negc140 x v z rr l)*(u2Negc123 x v z rr l)
@[irreducible] def u2Negc142 (x v z rr l:R):R:=(u2Negc134 x v z rr l)*(u2Negc87 x v z rr l)
@[irreducible] def u2Negc143 (x v z rr l:R):R:=(u2Negc134 x v z rr l)*(u2Negc94 x v z rr l)
@[irreducible] def u2Negc144 (x v z rr l:R):R:=(u2Negc137 x v z rr l)*(u2Negc137 x v z rr l)
@[irreducible] def u2Negc145 (x v z rr l:R):R:=(u2Negc144 x v z rr l)*(u2Negc137 x v z rr l)
@[irreducible] def u2Negc146 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*2
@[irreducible] def u2Negc147 (x v z rr l:R):R:=(u2Negc138 x v z rr l)*(u2Negc138 x v z rr l)
@[irreducible] def u2Negc148 (x v z rr l:R):R:=(u2Negc147 x v z rr l)*(u2Negc138 x v z rr l)
@[irreducible] def u2Negc149 (x v z rr l:R):R:=(u2Negc146 x v z rr l)*(u2Negc148 x v z rr l)
@[irreducible] def u2Negc150 (x v z rr l:R):R:=(u2Negc145 x v z rr l)+(u2Negc149 x v z rr l)
@[irreducible] def u2Negc151 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*4
@[irreducible] def u2Negc152 (x v z rr l:R):R:=(u2Negc151 x v z rr l)*(u2Negc112 x v z rr l)
@[irreducible] def u2Negc153 (x v z rr l:R):R:=(u2Negc139 x v z rr l)*(u2Negc139 x v z rr l)
@[irreducible] def u2Negc154 (x v z rr l:R):R:=(u2Negc153 x v z rr l)*(u2Negc139 x v z rr l)
@[irreducible] def u2Negc155 (x v z rr l:R):R:=(u2Negc152 x v z rr l)*(u2Negc154 x v z rr l)
@[irreducible] def u2Negc156 (x v z rr l:R):R:=(u2Negc150 x v z rr l)+(u2Negc155 x v z rr l)
@[irreducible] def u2Negc157 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*6
@[irreducible] def u2Negc158 (x v z rr l:R):R:=(u2Negc157 x v z rr l)*(u2Negc137 x v z rr l)
@[irreducible] def u2Negc159 (x v z rr l:R):R:=(u2Negc158 x v z rr l)*(u2Negc138 x v z rr l)
@[irreducible] def u2Negc160 (x v z rr l:R):R:=(u2Negc159 x v z rr l)*(u2Negc139 x v z rr l)
@[irreducible] def u2Negc161 (x v z rr l:R):R:=0-(u2Negc160 x v z rr l)
@[irreducible] def u2Negc162 (x v z rr l:R):R:=(u2Negc156 x v z rr l)+(u2Negc161 x v z rr l)
@[irreducible] def u2Negc163 (x v z rr l:R):R:=(u2Negc80 x v z rr l)*(u2Negc162 x v z rr l)
@[irreducible] def u2Negc164 (x v z rr l:R):R:=(u2Negc141 x v z rr l)*(u2Negc141 x v z rr l)
@[irreducible] def u2Negc165 (x v z rr l:R):R:=(u2Negc164 x v z rr l)*(u2Negc137 x v z rr l)
@[irreducible] def u2Negc166 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*2
@[irreducible] def u2Negc167 (x v z rr l:R):R:=(u2Negc166 x v z rr l)*(u2Negc142 x v z rr l)
@[irreducible] def u2Negc168 (x v z rr l:R):R:=(u2Negc167 x v z rr l)*(u2Negc142 x v z rr l)
@[irreducible] def u2Negc169 (x v z rr l:R):R:=(u2Negc168 x v z rr l)*(u2Negc138 x v z rr l)
@[irreducible] def u2Negc170 (x v z rr l:R):R:=(u2Negc165 x v z rr l)+(u2Negc169 x v z rr l)
@[irreducible] def u2Negc171 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*4
@[irreducible] def u2Negc172 (x v z rr l:R):R:=(u2Negc171 x v z rr l)*(u2Negc112 x v z rr l)
@[irreducible] def u2Negc173 (x v z rr l:R):R:=(u2Negc172 x v z rr l)*(u2Negc143 x v z rr l)
@[irreducible] def u2Negc174 (x v z rr l:R):R:=(u2Negc173 x v z rr l)*(u2Negc143 x v z rr l)
@[irreducible] def u2Negc175 (x v z rr l:R):R:=(u2Negc174 x v z rr l)*(u2Negc139 x v z rr l)
@[irreducible] def u2Negc176 (x v z rr l:R):R:=(u2Negc170 x v z rr l)+(u2Negc175 x v z rr l)
@[irreducible] def u2Negc177 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*2
@[irreducible] def u2Negc178 (x v z rr l:R):R:=(u2Negc141 x v z rr l)*(u2Negc142 x v z rr l)
@[irreducible] def u2Negc179 (x v z rr l:R):R:=(u2Negc178 x v z rr l)*(u2Negc139 x v z rr l)
@[irreducible] def u2Negc180 (x v z rr l:R):R:=(u2Negc141 x v z rr l)*(u2Negc143 x v z rr l)
@[irreducible] def u2Negc181 (x v z rr l:R):R:=(u2Negc180 x v z rr l)*(u2Negc138 x v z rr l)
@[irreducible] def u2Negc182 (x v z rr l:R):R:=(u2Negc179 x v z rr l)+(u2Negc181 x v z rr l)
@[irreducible] def u2Negc183 (x v z rr l:R):R:=(u2Negc142 x v z rr l)*(u2Negc143 x v z rr l)
@[irreducible] def u2Negc184 (x v z rr l:R):R:=(u2Negc183 x v z rr l)*(u2Negc137 x v z rr l)
@[irreducible] def u2Negc185 (x v z rr l:R):R:=(u2Negc182 x v z rr l)+(u2Negc184 x v z rr l)
@[irreducible] def u2Negc186 (x v z rr l:R):R:=(u2Negc177 x v z rr l)*(u2Negc185 x v z rr l)
@[irreducible] def u2Negc187 (x v z rr l:R):R:=0-(u2Negc186 x v z rr l)
@[irreducible] def u2Negc188 (x v z rr l:R):R:=(u2Negc176 x v z rr l)+(u2Negc187 x v z rr l)
@[irreducible] def u2Negc189 (x v z rr l:R):R:=(u2Negc188 x v z rr l)*3
@[irreducible] def u2Negc190 (x v z rr l:R):R:=(u2Negc79 x v z rr l)*(u2Negc189 x v z rr l)
@[irreducible] def u2Negc191 (x v z rr l:R):R:=0-(u2Negc190 x v z rr l)
@[irreducible] def u2Negc192 (x v z rr l:R):R:=(u2Negc163 x v z rr l)+(u2Negc191 x v z rr l)
@[irreducible] def u2Negc193 (x v z rr l:R):R:=(u2Negc137 x v z rr l)*(u2Negc137 x v z rr l)
@[irreducible] def u2Negc194 (x v z rr l:R):R:=(u2Negc193 x v z rr l)*(u2Negc141 x v z rr l)
@[irreducible] def u2Negc195 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*2
@[irreducible] def u2Negc196 (x v z rr l:R):R:=(u2Negc195 x v z rr l)*(u2Negc138 x v z rr l)
@[irreducible] def u2Negc197 (x v z rr l:R):R:=(u2Negc196 x v z rr l)*(u2Negc138 x v z rr l)
@[irreducible] def u2Negc198 (x v z rr l:R):R:=(u2Negc197 x v z rr l)*(u2Negc142 x v z rr l)
@[irreducible] def u2Negc199 (x v z rr l:R):R:=(u2Negc194 x v z rr l)+(u2Negc198 x v z rr l)
@[irreducible] def u2Negc200 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*4
@[irreducible] def u2Negc201 (x v z rr l:R):R:=(u2Negc200 x v z rr l)*(u2Negc112 x v z rr l)
@[irreducible] def u2Negc202 (x v z rr l:R):R:=(u2Negc201 x v z rr l)*(u2Negc139 x v z rr l)
@[irreducible] def u2Negc203 (x v z rr l:R):R:=(u2Negc202 x v z rr l)*(u2Negc139 x v z rr l)
@[irreducible] def u2Negc204 (x v z rr l:R):R:=(u2Negc203 x v z rr l)*(u2Negc143 x v z rr l)
@[irreducible] def u2Negc205 (x v z rr l:R):R:=(u2Negc199 x v z rr l)+(u2Negc204 x v z rr l)
@[irreducible] def u2Negc206 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*2
@[irreducible] def u2Negc207 (x v z rr l:R):R:=(u2Negc137 x v z rr l)*(u2Negc138 x v z rr l)
@[irreducible] def u2Negc208 (x v z rr l:R):R:=(u2Negc207 x v z rr l)*(u2Negc143 x v z rr l)
@[irreducible] def u2Negc209 (x v z rr l:R):R:=(u2Negc137 x v z rr l)*(u2Negc139 x v z rr l)
@[irreducible] def u2Negc210 (x v z rr l:R):R:=(u2Negc209 x v z rr l)*(u2Negc142 x v z rr l)
@[irreducible] def u2Negc211 (x v z rr l:R):R:=(u2Negc208 x v z rr l)+(u2Negc210 x v z rr l)
@[irreducible] def u2Negc212 (x v z rr l:R):R:=(u2Negc138 x v z rr l)*(u2Negc139 x v z rr l)
@[irreducible] def u2Negc213 (x v z rr l:R):R:=(u2Negc212 x v z rr l)*(u2Negc141 x v z rr l)
@[irreducible] def u2Negc214 (x v z rr l:R):R:=(u2Negc211 x v z rr l)+(u2Negc213 x v z rr l)
@[irreducible] def u2Negc215 (x v z rr l:R):R:=(u2Negc206 x v z rr l)*(u2Negc214 x v z rr l)
@[irreducible] def u2Negc216 (x v z rr l:R):R:=0-(u2Negc215 x v z rr l)
@[irreducible] def u2Negc217 (x v z rr l:R):R:=(u2Negc205 x v z rr l)+(u2Negc216 x v z rr l)
@[irreducible] def u2Negc218 (x v z rr l:R):R:=(u2Negc217 x v z rr l)*3
@[irreducible] def u2Negc219 (x v z rr l:R):R:=(u2Negc80 x v z rr l)*(u2Negc218 x v z rr l)
@[irreducible] def u2Negc220 (x v z rr l:R):R:=(u2Negc141 x v z rr l)*(u2Negc141 x v z rr l)
@[irreducible] def u2Negc221 (x v z rr l:R):R:=(u2Negc220 x v z rr l)*(u2Negc141 x v z rr l)
@[irreducible] def u2Negc222 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*2
@[irreducible] def u2Negc223 (x v z rr l:R):R:=(u2Negc142 x v z rr l)*(u2Negc142 x v z rr l)
@[irreducible] def u2Negc224 (x v z rr l:R):R:=(u2Negc223 x v z rr l)*(u2Negc142 x v z rr l)
@[irreducible] def u2Negc225 (x v z rr l:R):R:=(u2Negc222 x v z rr l)*(u2Negc224 x v z rr l)
@[irreducible] def u2Negc226 (x v z rr l:R):R:=(u2Negc221 x v z rr l)+(u2Negc225 x v z rr l)
@[irreducible] def u2Negc227 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*4
@[irreducible] def u2Negc228 (x v z rr l:R):R:=(u2Negc227 x v z rr l)*(u2Negc112 x v z rr l)
@[irreducible] def u2Negc229 (x v z rr l:R):R:=(u2Negc143 x v z rr l)*(u2Negc143 x v z rr l)
@[irreducible] def u2Negc230 (x v z rr l:R):R:=(u2Negc229 x v z rr l)*(u2Negc143 x v z rr l)
@[irreducible] def u2Negc231 (x v z rr l:R):R:=(u2Negc228 x v z rr l)*(u2Negc230 x v z rr l)
@[irreducible] def u2Negc232 (x v z rr l:R):R:=(u2Negc226 x v z rr l)+(u2Negc231 x v z rr l)
@[irreducible] def u2Negc233 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*6
@[irreducible] def u2Negc234 (x v z rr l:R):R:=(u2Negc233 x v z rr l)*(u2Negc141 x v z rr l)
@[irreducible] def u2Negc235 (x v z rr l:R):R:=(u2Negc234 x v z rr l)*(u2Negc142 x v z rr l)
@[irreducible] def u2Negc236 (x v z rr l:R):R:=(u2Negc235 x v z rr l)*(u2Negc143 x v z rr l)
@[irreducible] def u2Negc237 (x v z rr l:R):R:=0-(u2Negc236 x v z rr l)
@[irreducible] def u2Negc238 (x v z rr l:R):R:=(u2Negc232 x v z rr l)+(u2Negc237 x v z rr l)
@[irreducible] def u2Negc239 (x v z rr l:R):R:=(u2Negc79 x v z rr l)*(u2Negc238 x v z rr l)
@[irreducible] def u2Negc240 (x v z rr l:R):R:=0-(u2Negc239 x v z rr l)
@[irreducible] def u2Negc241 (x v z rr l:R):R:=(u2Negc219 x v z rr l)+(u2Negc240 x v z rr l)
@[irreducible] def u2Negc242 (x v z rr l:R):R:=(u2Negc80 x v z rr l)*(u2Negc137 x v z rr l)
@[irreducible] def u2Negc243 (x v z rr l:R):R:=(u2Negc242 x v z rr l)*(u2Negc137 x v z rr l)
@[irreducible] def u2Negc244 (x v z rr l:R):R:=(u2Negc79 x v z rr l)*(u2Negc141 x v z rr l)
@[irreducible] def u2Negc245 (x v z rr l:R):R:=(u2Negc244 x v z rr l)*(u2Negc141 x v z rr l)
@[irreducible] def u2Negc246 (x v z rr l:R):R:=(u2Negc243 x v z rr l)+(u2Negc245 x v z rr l)
@[irreducible] def u2Negc247 (x v z rr l:R):R:=(u2Negc112 x v z rr l)*4
@[irreducible] def u2Negc248 (x v z rr l:R):R:=(u2Negc80 x v z rr l)*(u2Negc138 x v z rr l)
@[irreducible] def u2Negc249 (x v z rr l:R):R:=(u2Negc248 x v z rr l)*(u2Negc139 x v z rr l)
@[irreducible] def u2Negc250 (x v z rr l:R):R:=(u2Negc79 x v z rr l)*(u2Negc142 x v z rr l)
@[irreducible] def u2Negc251 (x v z rr l:R):R:=(u2Negc250 x v z rr l)*(u2Negc143 x v z rr l)
@[irreducible] def u2Negc252 (x v z rr l:R):R:=(u2Negc249 x v z rr l)+(u2Negc251 x v z rr l)
@[irreducible] def u2Negc253 (x v z rr l:R):R:=(u2Negc247 x v z rr l)*(u2Negc252 x v z rr l)
@[irreducible] def u2Negc254 (x v z rr l:R):R:=(u2Negc246 x v z rr l)+(u2Negc253 x v z rr l)
@[irreducible] def u2Negc255 (x v z rr l:R):R:=(u2Negc241 x v z rr l)*(u2Negc100 x v z rr l)
@[irreducible] def u2Negc256 (x v z rr l:R):R:=(u2Negc80 x v z rr l)*(u2Negc192 x v z rr l)
@[irreducible] def u2Negc257 (x v z rr l:R):R:=(u2Negc256 x v z rr l)*(u2Negc104 x v z rr l)
@[irreducible] def u2Negc258 (x v z rr l:R):R:=0-(u2Negc257 x v z rr l)
@[irreducible] def u2Negc259 (x v z rr l:R):R:=(u2Negc255 x v z rr l)+(u2Negc258 x v z rr l)
@[irreducible] def u2Negc260 (x v z rr l:R):R:=(u2Negc259 x v z rr l)*(-3)
@[irreducible] def u2Negc261 (x v z rr l:R):R:=(u2Negc192 x v z rr l)*(u2Negc100 x v z rr l)
@[irreducible] def u2Negc262 (x v z rr l:R):R:=(u2Negc79 x v z rr l)*(u2Negc241 x v z rr l)
@[irreducible] def u2Negc263 (x v z rr l:R):R:=(u2Negc262 x v z rr l)*(u2Negc104 x v z rr l)
@[irreducible] def u2Negc264 (x v z rr l:R):R:=(u2Negc261 x v z rr l)+(u2Negc263 x v z rr l)
@[irreducible] def u2Negc265 (x v z rr l:R):R:=(u2Negc264 x v z rr l)*(-3)
@[irreducible] def u2Negc266 (x v z rr l:R):R:=(u2Negc134 x v z rr l)*(u2Negc134 x v z rr l)
@[irreducible] def u2Negc267 (x v z rr l:R):R:=(u2Negc266 x v z rr l)*(u2Negc134 x v z rr l)
@[irreducible] def u2Negc268 (x v z rr l:R):R:=(u2Negc267 x v z rr l)*4
@[irreducible] def u2Negc269 (x v z rr l:R):R:=(u2Negc268 x v z rr l)*(u2Negc109 x v z rr l)
@[irreducible] def u2Negc270 (x v z rr l:R):R:=(u2Negc269 x v z rr l)*(u2Negc109 x v z rr l)
@[irreducible] def u2Negc271 (x v z rr l:R):R:=(u2Negc270 x v z rr l)*(u2Negc79 x v z rr l)
@[irreducible] def u2Negc272 (x v z rr l:R):R:=(u2Negc271 x v z rr l)+(u2Negc260 x v z rr l)
@[irreducible] def u2Negc273 (x v z rr l:R):R:=(u2Negc270 x v z rr l)*(u2Negc80 x v z rr l)
@[irreducible] def u2Negc274 (x v z rr l:R):R:=(u2Negc273 x v z rr l)+(u2Negc265 x v z rr l)
@[irreducible] def u2Negc275 (x v z rr l:R):R:=(u2Negc270 x v z rr l)*(u2Negc79 x v z rr l)
@[irreducible] def u2Negc276 (x v z rr l:R):R:=0-(u2Negc260 x v z rr l)
@[irreducible] def u2Negc277 (x v z rr l:R):R:=(u2Negc275 x v z rr l)+(u2Negc276 x v z rr l)
@[irreducible] def u2Negc278 (x v z rr l:R):R:=(u2Negc270 x v z rr l)*(u2Negc80 x v z rr l)
@[irreducible] def u2Negc279 (x v z rr l:R):R:=0-(u2Negc265 x v z rr l)
@[irreducible] def u2Negc280 (x v z rr l:R):R:=(u2Negc278 x v z rr l)+(u2Negc279 x v z rr l)
@[irreducible] def u2Negc281 (x v z rr l:R):R:=(u2Negc134 x v z rr l)*(-6)
@[irreducible] def u2Negc282 (x v z rr l:R):R:=(u2Negc281 x v z rr l)*(u2Negc109 x v z rr l)
@[irreducible] def u2Negc283 (x v z rr l:R):R:=(u2Negc282 x v z rr l)*(u2Negc254 x v z rr l)
def unit2DAGNeg (x v z rr l:R):Fin 5→R:=![(u2Negc272 x v z rr l),(u2Negc274 x v z rr l),(u2Negc277 x v z rr l),(u2Negc280 x v z rr l),(u2Negc283 x v z rr l)]
variable (h8 : (8:R)=0)
include h8
theorem u2Negc0_zero (x v z rr l:R):(u2Negc0 x v z rr l)=(4*x):=by
 unfold u2Negc0
 ring
theorem u2Negc1_zero (x v z rr l:R):(u2Negc1 x v z rr l)=(4*x+7):=by
 unfold u2Negc1
 rw [u2Negc0_zero h8 x v z rr l] <;> linear_combination (-1)*h8
theorem u2Negc2_zero (x v z rr l:R):(u2Negc2 x v z rr l)=(2*v):=by
 unfold u2Negc2
 ring
theorem u2Negc3_zero (x v z rr l:R):(u2Negc3 x v z rr l)=(2*v+1):=by
 unfold u2Negc3
 rw [u2Negc2_zero h8 x v z rr l] <;> ring
theorem u2Negc4_zero (x v z rr l:R):(u2Negc4 x v z rr l)=(2*rr):=by
 unfold u2Negc4
 ring
theorem u2Negc5_zero (x v z rr l:R):(u2Negc5 x v z rr l)=(2*rr+1):=by
 unfold u2Negc5
 rw [u2Negc4_zero h8 x v z rr l] <;> ring
theorem u2Negc6_zero (x v z rr l:R):(u2Negc6 x v z rr l)=(2*z):=by
 unfold u2Negc6
 ring
theorem u2Negc7_zero (x v z rr l:R):(u2Negc7 x v z rr l)=(2*l):=by
 unfold u2Negc7
 ring
theorem u2Negc8_zero (x v z rr l:R):(u2Negc8 x v z rr l)=(2*l+1):=by
 unfold u2Negc8
 rw [u2Negc7_zero h8 x v z rr l] <;> ring
theorem u2Negc9_zero (x v z rr l:R):(u2Negc9 x v z rr l)=(4*x+6*v+7):=by
 unfold u2Negc9
 rw [u2Negc1_zero h8 x v z rr l,u2Negc3_zero h8 x v z rr l] <;> linear_combination (x*v+v)*h8
theorem u2Negc10_zero (x v z rr l:R):(u2Negc10 x v z rr l)=(5*x):=by
 unfold u2Negc10
 linear_combination (-x)*h8
theorem u2Negc11_zero (x v z rr l:R):(u2Negc11 x v z rr l)=(6*x):=by
 unfold u2Negc11
 linear_combination (3*x)*h8
theorem u2Negc12_zero (x v z rr l:R):(u2Negc12 x v z rr l)=(6*x^2):=by
 unfold u2Negc12
 rw [u2Negc11_zero h8 x v z rr l] <;> ring
theorem u2Negc13_zero (x v z rr l:R):(u2Negc13 x v z rr l)=(6*x^2+5*x):=by
 unfold u2Negc13
 rw [u2Negc10_zero h8 x v z rr l,u2Negc12_zero h8 x v z rr l] <;> ring
theorem u2Negc14_zero (x v z rr l:R):(u2Negc14 x v z rr l)=(x^2):=by
 unfold u2Negc14
 ring
theorem u2Negc15_zero (x v z rr l:R):(u2Negc15 x v z rr l)=(x^3):=by
 unfold u2Negc15
 rw [u2Negc14_zero h8 x v z rr l] <;> ring
theorem u2Negc16_zero (x v z rr l:R):(u2Negc16 x v z rr l)=0:=by
 unfold u2Negc16
 rw [u2Negc15_zero h8 x v z rr l] <;> linear_combination (-20*x^3)*h8
theorem u2Negc17_zero (x v z rr l:R):(u2Negc17 x v z rr l)=(6*x^2+5*x):=by
 unfold u2Negc17
 rw [u2Negc13_zero h8 x v z rr l,u2Negc16_zero h8 x v z rr l] <;> ring
theorem u2Negc18_zero (x v z rr l:R):(u2Negc18 x v z rr l)=(x^2):=by
 unfold u2Negc18
 ring
theorem u2Negc19_zero (x v z rr l:R):(u2Negc19 x v z rr l)=(x^4):=by
 unfold u2Negc19
 rw [u2Negc18_zero h8 x v z rr l] <;> ring
theorem u2Negc20_zero (x v z rr l:R):(u2Negc20 x v z rr l)=0:=by
 unfold u2Negc20
 rw [u2Negc19_zero h8 x v z rr l] <;> linear_combination (60*x^4)*h8
theorem u2Negc21_zero (x v z rr l:R):(u2Negc21 x v z rr l)=(6*x^2+5*x):=by
 unfold u2Negc21
 rw [u2Negc17_zero h8 x v z rr l,u2Negc20_zero h8 x v z rr l] <;> ring
theorem u2Negc22_zero (x v z rr l:R):(u2Negc22 x v z rr l)=(x^2):=by
 unfold u2Negc22
 ring
theorem u2Negc23_zero (x v z rr l:R):(u2Negc23 x v z rr l)=(x^4):=by
 unfold u2Negc23
 rw [u2Negc22_zero h8 x v z rr l] <;> ring
theorem u2Negc24_zero (x v z rr l:R):(u2Negc24 x v z rr l)=(x^5):=by
 unfold u2Negc24
 rw [u2Negc23_zero h8 x v z rr l] <;> ring
theorem u2Negc25_zero (x v z rr l:R):(u2Negc25 x v z rr l)=0:=by
 unfold u2Negc25
 rw [u2Negc24_zero h8 x v z rr l] <;> linear_combination (-96*x^5)*h8
theorem u2Negc26_zero (x v z rr l:R):(u2Negc26 x v z rr l)=(6*x^2+5*x):=by
 unfold u2Negc26
 rw [u2Negc21_zero h8 x v z rr l,u2Negc25_zero h8 x v z rr l] <;> ring
theorem u2Negc27_zero (x v z rr l:R):(u2Negc27 x v z rr l)=(x^2):=by
 unfold u2Negc27
 ring
theorem u2Negc28_zero (x v z rr l:R):(u2Negc28 x v z rr l)=(x^3):=by
 unfold u2Negc28
 rw [u2Negc27_zero h8 x v z rr l] <;> ring
theorem u2Negc29_zero (x v z rr l:R):(u2Negc29 x v z rr l)=(x^6):=by
 unfold u2Negc29
 rw [u2Negc28_zero h8 x v z rr l] <;> ring
theorem u2Negc30_zero (x v z rr l:R):(u2Negc30 x v z rr l)=0:=by
 unfold u2Negc30
 rw [u2Negc29_zero h8 x v z rr l] <;> linear_combination (64*x^6)*h8
theorem u2Negc31_zero (x v z rr l:R):(u2Negc31 x v z rr l)=(6*x^2+5*x):=by
 unfold u2Negc31
 rw [u2Negc26_zero h8 x v z rr l,u2Negc30_zero h8 x v z rr l] <;> ring
theorem u2Negc32_zero (x v z rr l:R):(u2Negc32 x v z rr l)=(4*v^2+4*v+1):=by
 unfold u2Negc32
 rw [u2Negc3_zero h8 x v z rr l] <;> ring
theorem u2Negc33_zero (x v z rr l:R):(u2Negc33 x v z rr l)=(4*v^2+6*v+1):=by
 unfold u2Negc33
 rw [u2Negc32_zero h8 x v z rr l,u2Negc3_zero h8 x v z rr l] <;> linear_combination (v^3+v^2)*h8
theorem u2Negc34_zero (x v z rr l:R):(u2Negc34 x v z rr l)=(4*x^2*v+6*x^2+4*x*v^2+6*x*v+5*x):=by
 unfold u2Negc34
 rw [u2Negc31_zero h8 x v z rr l,u2Negc33_zero h8 x v z rr l] <;> linear_combination (3*x^2*v^2+4*x^2*v+2*x*v^2+3*x*v)*h8
theorem u2Negc35_zero (x v z rr l:R):(u2Negc35 x v z rr l)=(4*x^2+4*x*v+2*x):=by
 unfold u2Negc35
 rw [u2Negc34_zero h8 x v z rr l] <;> linear_combination (x^2*v+x^2+x*v^2+x*v+x)*h8
theorem u2Negc36_zero (x v z rr l:R):(u2Negc36 x v z rr l)=(4*x^2):=by
 unfold u2Negc36
 rw [u2Negc35_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3*v+2*x^3+2*x^2*v^2+2*x^2*v)*h8
theorem u2Negc37_zero (x v z rr l:R):(u2Negc37 x v z rr l)=(4*x^2+1):=by
 unfold u2Negc37
 rw [u2Negc36_zero h8 x v z rr l] <;> ring
theorem u2Negc38_zero (x v z rr l:R):(u2Negc38 x v z rr l)=(4*x^2+3):=by
 unfold u2Negc38
 rw [u2Negc37_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Negc39_zero (x v z rr l:R):(u2Negc39 x v z rr l)=(4*x^2+4*x*v+6*x):=by
 unfold u2Negc39
 rw [u2Negc34_zero h8 x v z rr l] <;> linear_combination (3*x^2*v+4*x^2+3*x*v^2+4*x*v+3*x)*h8
theorem u2Negc40_zero (x v z rr l:R):(u2Negc40 x v z rr l)=(6*x^2):=by
 unfold u2Negc40
 rw [u2Negc39_zero h8 x v z rr l,u2Negc34_zero h8 x v z rr l] <;> linear_combination (2*x^4*v+3*x^4+4*x^3*v^2+9*x^3*v+7*x^3+2*x^2*v^3+6*x^2*v^2+7*x^2*v+3*x^2)*h8
theorem u2Negc41_zero (x v z rr l:R):(u2Negc41 x v z rr l)=(6*x^2+1):=by
 unfold u2Negc41
 rw [u2Negc40_zero h8 x v z rr l] <;> ring
theorem u2Negc42_zero (x v z rr l:R):(u2Negc42 x v z rr l)=(4*v^2+4*v+1):=by
 unfold u2Negc42
 rw [u2Negc3_zero h8 x v z rr l] <;> ring
theorem u2Negc43_zero (x v z rr l:R):(u2Negc43 x v z rr l)=(4*v^2+6*v+1):=by
 unfold u2Negc43
 rw [u2Negc42_zero h8 x v z rr l,u2Negc3_zero h8 x v z rr l] <;> linear_combination (v^3+v^2)*h8
theorem u2Negc44_zero (x v z rr l:R):(u2Negc44 x v z rr l)=(4*v^2+4*v*rr+6*v+2*rr+1):=by
 unfold u2Negc44
 rw [u2Negc43_zero h8 x v z rr l,u2Negc5_zero h8 x v z rr l] <;> linear_combination (v^2*rr+v*rr)*h8
theorem u2Negc45_zero (x v z rr l:R):(u2Negc45 x v z rr l)=(4*v^2+4*v+1):=by
 unfold u2Negc45
 rw [u2Negc3_zero h8 x v z rr l] <;> ring
theorem u2Negc46_zero (x v z rr l:R):(u2Negc46 x v z rr l)=(4*v^2+6*v+2):=by
 unfold u2Negc46
 rw [u2Negc45_zero h8 x v z rr l,u2Negc3_zero h8 x v z rr l] <;> ring
theorem u2Negc47_zero (x v z rr l:R):(u2Negc47 x v z rr l)=(4*v^2+6*v+3):=by
 unfold u2Negc47
 rw [u2Negc46_zero h8 x v z rr l] <;> ring
theorem u2Negc48_zero (x v z rr l:R):(u2Negc48 x v z rr l)=(4*v^3+6*v^2+3*v):=by
 unfold u2Negc48
 rw [u2Negc47_zero h8 x v z rr l] <;> ring
theorem u2Negc49_zero (x v z rr l:R):(u2Negc49 x v z rr l)=(4*v^2+4*v+1):=by
 unfold u2Negc49
 rw [u2Negc3_zero h8 x v z rr l] <;> ring
theorem u2Negc50_zero (x v z rr l:R):(u2Negc50 x v z rr l)=(4*v^2+6*v+1):=by
 unfold u2Negc50
 rw [u2Negc49_zero h8 x v z rr l,u2Negc3_zero h8 x v z rr l] <;> linear_combination (v^3+v^2)*h8
theorem u2Negc51_zero (x v z rr l:R):(u2Negc51 x v z rr l)=(4*v^2*rr+6*v*rr+rr):=by
 unfold u2Negc51
 rw [u2Negc50_zero h8 x v z rr l] <;> ring
theorem u2Negc52_zero (x v z rr l:R):(u2Negc52 x v z rr l)=(4*v^3+4*v^2*rr+6*v^2+6*v*rr+3*v+rr):=by
 unfold u2Negc52
 rw [u2Negc48_zero h8 x v z rr l,u2Negc51_zero h8 x v z rr l] <;> ring
theorem u2Negc53_zero (x v z rr l:R):(u2Negc53 x v z rr l)=(4*x^4+4*x^2+1):=by
 unfold u2Negc53
 rw [u2Negc41_zero h8 x v z rr l] <;> linear_combination (4*x^4+x^2)*h8
theorem u2Negc54_zero (x v z rr l:R):(u2Negc54 x v z rr l)=(4*x^4+2*x^2+2):=by
 unfold u2Negc54
 rw [u2Negc41_zero h8 x v z rr l,u2Negc53_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Negc55_zero (x v z rr l:R):(u2Negc55 x v z rr l)=(4*x^4+2*x^2+4*v^3+4*v^2*rr+6*v^2+6*v*rr+3*v+rr+2):=by
 unfold u2Negc55
 rw [u2Negc54_zero h8 x v z rr l,u2Negc52_zero h8 x v z rr l] <;> ring
theorem u2Negc56_zero (x v z rr l:R):(u2Negc56 x v z rr l)=(4*v^4+4*v^3+4*v^2*rr^2+v^2+4*v*rr^2+6*v*rr+rr^2):=by
 unfold u2Negc56
 rw [u2Negc52_zero h8 x v z rr l] <;> linear_combination (2*v^6+4*v^5*rr+6*v^5+2*v^4*rr^2+12*v^4*rr+7*v^4+6*v^3*rr^2+13*v^3*rr+4*v^3+5*v^2*rr^2+6*v^2*rr+v^2+v*rr^2)*h8
theorem u2Negc57_zero (x v z rr l:R):(u2Negc57 x v z rr l)=(4*x^4+2*x^2+4*v^4+4*v^2*rr^2+4*v^2*rr+7*v^2+4*v*rr^2+4*v*rr+3*v+rr^2+rr+2):=by
 unfold u2Negc57
 rw [u2Negc55_zero h8 x v z rr l,u2Negc56_zero h8 x v z rr l] <;> linear_combination (v^3+v*rr)*h8
theorem u2Negc58_zero (x v z rr l:R):(u2Negc58 x v z rr l)=(4*x^2+6*v^2+6*v+2*rr^2+2*rr+4):=by
 unfold u2Negc58
 rw [u2Negc57_zero h8 x v z rr l] <;> linear_combination (x^4+v^4+v^2*rr^2+v^2*rr+v^2+v*rr^2+v*rr)*h8
theorem u2Negc59_zero (x v z rr l:R):(u2Negc59 x v z rr l)=(4*x^2+6*v^2+6*v+2*rr^2+2*rr+5):=by
 unfold u2Negc59
 rw [u2Negc58_zero h8 x v z rr l] <;> ring
theorem u2Negc60_zero (x v z rr l:R):(u2Negc60 x v z rr l)=(4*v^3+4*v^2*rr+2*v^2+2*v*rr+5*v+7*rr):=by
 unfold u2Negc60
 rw [u2Negc52_zero h8 x v z rr l] <;> linear_combination (-v^3-v^2*rr-v^2-v*rr-v-rr)*h8
theorem u2Negc61_zero (x v z rr l:R):(u2Negc61 x v z rr l)=(6*x^2+4*v^3+4*v^2*rr+2*v^2+2*v*rr+5*v+7*rr+1):=by
 unfold u2Negc61
 rw [u2Negc41_zero h8 x v z rr l,u2Negc60_zero h8 x v z rr l] <;> ring
theorem u2Negc62_zero (x v z rr l:R):(u2Negc62 x v z rr l)=(4*x^2+4*v^2+4*v*rr+2*v+6*rr+2):=by
 unfold u2Negc62
 rw [u2Negc61_zero h8 x v z rr l] <;> linear_combination (x^2+v^3+v^2*rr+v+rr)*h8
theorem u2Negc63_zero (x v z rr l:R):(u2Negc63 x v z rr l)=(6*x^2+2):=by
 unfold u2Negc63
 rw [u2Negc41_zero h8 x v z rr l] <;> ring
theorem u2Negc64_zero (x v z rr l:R):(u2Negc64 x v z rr l)=(6*x^2+4*v^3+4*v^2*rr+6*v^2+6*v*rr+3*v+rr+2):=by
 unfold u2Negc64
 rw [u2Negc63_zero h8 x v z rr l,u2Negc52_zero h8 x v z rr l] <;> ring
theorem u2Negc65_zero (x v z rr l:R):(u2Negc65 x v z rr l)=(4*x^2+2*v^2+2*v+6*rr^2+6*rr+4):=by
 unfold u2Negc65
 rw [u2Negc62_zero h8 x v z rr l,u2Negc64_zero h8 x v z rr l] <;> linear_combination (3*x^4+2*x^2*v^3+2*x^2*v^2*rr+6*x^2*v^2+6*x^2*v*rr+3*x^2*v+5*x^2*rr+2*x^2+2*v^5+4*v^4*rr+4*v^4+2*v^3*rr^2+10*v^3*rr+4*v^3+6*v^2*rr^2+9*v^2*rr+3*v^2+5*v*rr^2+5*v*rr+v+rr)*h8
theorem u2Negc66_zero (x v z rr l:R):(u2Negc66 x v z rr l)=(4*x*z):=by
 unfold u2Negc66
 rw [u2Negc6_zero h8 x v z rr l,u2Negc35_zero h8 x v z rr l] <;> linear_combination (x^2*z+x*v*z)*h8
theorem u2Negc67_zero (x v z rr l:R):(u2Negc67 x v z rr l)=(7):=by
 unfold u2Negc67
 linear_combination (-1)*h8
theorem u2Negc68_zero (x v z rr l:R):(u2Negc68 x v z rr l)=(4*x*z+7):=by
 unfold u2Negc68
 rw [u2Negc66_zero h8 x v z rr l,u2Negc67_zero h8 x v z rr l] <;> ring
theorem u2Negc69_zero (x v z rr l:R):(u2Negc69 x v z rr l)=(4*x*z+6*v+7):=by
 unfold u2Negc69
 rw [u2Negc3_zero h8 x v z rr l,u2Negc68_zero h8 x v z rr l] <;> linear_combination (x*v*z+v)*h8
theorem u2Negc70_zero (x v z rr l:R):(u2Negc70 x v z rr l)=(4*x^2+4*x*v+2*x+2*z):=by
 unfold u2Negc70
 rw [u2Negc6_zero h8 x v z rr l,u2Negc35_zero h8 x v z rr l] <;> ring
theorem u2Negc71_zero (x v z rr l:R):(u2Negc71 x v z rr l)=(4*x^2+2*x+4*v*z+2*z):=by
 unfold u2Negc71
 rw [u2Negc3_zero h8 x v z rr l,u2Negc70_zero h8 x v z rr l] <;> linear_combination (x^2*v+x*v^2+x*v)*h8
theorem u2Negc72_zero (x v z rr l:R):(u2Negc72 x v z rr l)=(4*x^2+4*v^2+4*v*rr+2*v+6*rr+3):=by
 unfold u2Negc72
 rw [u2Negc38_zero h8 x v z rr l,u2Negc44_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v*rr+3*x^2*v+x^2*rr+v^2+v*rr+2*v)*h8
theorem u2Negc73_zero (x v z rr l:R):(u2Negc73 x v z rr l)=(4*x^2+6*rr+3):=by
 unfold u2Negc73
 rw [u2Negc72_zero h8 x v z rr l,u2Negc3_zero h8 x v z rr l] <;> linear_combination (x^2*v+v^3+v^2*rr+v^2+2*v*rr+v)*h8
theorem u2Negc74_zero (x v z rr l:R):(u2Negc74 x v z rr l)=(4*x^2+4*x+4*v*rr+2*v+2*rr+5):=by
 unfold u2Negc74
 rw [u2Negc73_zero h8 x v z rr l,u2Negc9_zero h8 x v z rr l] <;> linear_combination (2*x^3+3*x^2*v+3*x^2+3*x*rr+x+4*v*rr+2*v+5*rr+2)*h8
theorem u2Negc75_zero (x v z rr l:R):(u2Negc75 x v z rr l)=(4*v^2+4*v*rr+4*v*l+6*v+4*rr*l+2*rr+2*l+1):=by
 unfold u2Negc75
 rw [u2Negc8_zero h8 x v z rr l,u2Negc44_zero h8 x v z rr l] <;> linear_combination (v^2*l+v*rr*l+v*l)*h8
theorem u2Negc76_zero (x v z rr l:R):(u2Negc76 x v z rr l)=(4*x+1):=by
 unfold u2Negc76
 rw [u2Negc1_zero h8 x v z rr l] <;> linear_combination (-x-1)*h8
theorem u2Negc77_zero (x v z rr l:R):(u2Negc77 x v z rr l)=(7):=by
 unfold u2Negc77
 rw [u2Negc76_zero h8 x v z rr l,u2Negc1_zero h8 x v z rr l] <;> linear_combination (2*x^2+4*x)*h8
theorem u2Negc78_zero (x v z rr l:R):(u2Negc78 x v z rr l)=(6*v+7):=by
 unfold u2Negc78
 rw [u2Negc77_zero h8 x v z rr l,u2Negc3_zero h8 x v z rr l] <;> linear_combination (v)*h8
theorem u2Negc79_zero (x v z rr l:R):(u2Negc79 x v z rr l)=(4*x^2+4*x+4*v^2+4*v+6*rr+3):=by
 unfold u2Negc79
 rw [u2Negc78_zero h8 x v z rr l,u2Negc74_zero h8 x v z rr l] <;> linear_combination (3*x^2*v+3*x^2+3*x*v+3*x+3*v^2*rr+v^2+5*v*rr+5*v+rr+4)*h8
theorem u2Negc80_zero (x v z rr l:R):(u2Negc80 x v z rr l)=(4*x^2+4*x+4*v^2+4*v+2*rr+5):=by
 unfold u2Negc80
 rw [u2Negc3_zero h8 x v z rr l,u2Negc74_zero h8 x v z rr l] <;> linear_combination (x^2*v+x*v+v^2*rr+v*rr+v)*h8
theorem u2Negc81_zero (x v z rr l:R):(u2Negc81 x v z rr l)=(4*v^2+4*v*rr+4*v*l+2*v+4*rr*l+6*rr+6*l+7):=by
 unfold u2Negc81
 rw [u2Negc75_zero h8 x v z rr l] <;> linear_combination (-v^2-v*rr-v*l-v-rr*l-rr-l-1)*h8
theorem u2Negc82_zero (x v z rr l:R):(u2Negc82 x v z rr l)=(4*x*z+4*rr*l+2*rr+2*l+1):=by
 unfold u2Negc82
 rw [u2Negc81_zero h8 x v z rr l,u2Negc69_zero h8 x v z rr l] <;> linear_combination (2*x*v^2*z+2*x*v*z*rr+2*x*v*z*l+x*v*z+2*x*z*rr*l+3*x*z*rr+3*x*z*l+3*x*z+3*v^3+3*v^2*rr+3*v^2*l+5*v^2+3*v*rr*l+8*v*rr+8*v*l+7*v+3*rr*l+5*rr+5*l+6)*h8
theorem u2Negc83_zero (x v z rr l:R):(u2Negc83 x v z rr l)=(4*x*z+4*x+4*v*rr+4*v*l+6*v+4*rr*l+6*rr+6*l+7):=by
 unfold u2Negc83
 rw [u2Negc82_zero h8 x v z rr l,u2Negc9_zero h8 x v z rr l] <;> linear_combination (2*x^2*z+3*x*v*z+3*x*z+2*x*rr*l+x*rr+x*l+3*v*rr*l+v*rr+v*l+3*rr*l+rr+l)*h8
theorem u2Negc84_zero (x v z rr l:R):(u2Negc84 x v z rr l)=(4*x^2+4*x*z+4*v^2+4*v+4*rr^2+4*rr+6*l+3):=by
 unfold u2Negc84
 rw [u2Negc83_zero h8 x v z rr l,u2Negc74_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3+2*x^2*v*rr+2*x^2*v*l+3*x^2*v+2*x^2*z+2*x^2*rr*l+3*x^2*rr+3*x^2*l+5*x^2+2*x*v*z*rr+x*v*z+4*x*v*rr+2*x*v*l+4*x*v+x*z*rr+2*x*z+2*x*rr*l+4*x*rr+3*x*l+6*x+2*v^2*rr^2+2*v^2*rr*l+4*v^2*rr+v^2*l+v^2+2*v*rr^2*l+4*v*rr^2+5*v*rr*l+9*v*rr+4*v*l+5*v+rr^2*l+rr^2+4*rr*l+5*rr+3*l+4)*h8
theorem u2Negc85_zero (x v z rr l:R):(u2Negc85 x v z rr l)=(4*x*z+4*rr*l+6*rr+6*l+7):=by
 unfold u2Negc85
 rw [u2Negc75_zero h8 x v z rr l,u2Negc69_zero h8 x v z rr l] <;> linear_combination (2*x*v^2*z+2*x*v*z*rr+2*x*v*z*l+3*x*v*z+2*x*z*rr*l+x*z*rr+x*z*l+3*v^3+3*v^2*rr+3*v^2*l+8*v^2+3*v*rr*l+5*v*rr+5*v*l+6*v+3*rr*l+rr+l)*h8
theorem u2Negc86_zero (x v z rr l:R):(u2Negc86 x v z rr l)=(4*x*z+4*v*rr+4*v*l+6*v+4*rr*l+6*rr+6*l+7):=by
 unfold u2Negc86
 rw [u2Negc85_zero h8 x v z rr l,u2Negc3_zero h8 x v z rr l] <;> linear_combination (x*v*z+v*rr*l+v*rr+v*l+v)*h8
theorem u2Negc87_zero (x v z rr l:R):(u2Negc87 x v z rr l)=(4*x^2+4*x*z+4*x+4*v^2+4*v+4*rr^2+4*rr+6*l+3):=by
 unfold u2Negc87
 rw [u2Negc86_zero h8 x v z rr l,u2Negc74_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^2*v*rr+2*x^2*v*l+3*x^2*v+2*x^2*z+2*x^2*rr*l+3*x^2*rr+3*x^2*l+3*x^2+2*x*v*z*rr+x*v*z+2*x*v*rr+2*x*v*l+3*x*v+x*z*rr+2*x*z+2*x*rr*l+3*x*rr+3*x*l+3*x+2*v^2*rr^2+2*v^2*rr*l+4*v^2*rr+v^2*l+v^2+2*v*rr^2*l+4*v*rr^2+5*v*rr*l+9*v*rr+4*v*l+5*v+rr^2*l+rr^2+4*rr*l+5*rr+3*l+4)*h8
theorem u2Negc88_zero (x v z rr l:R):(u2Negc88 x v z rr l)=(2*x+4*v*z+2*z+3):=by
 unfold u2Negc88
 rw [u2Negc38_zero h8 x v z rr l,u2Negc71_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Negc89_zero (x v z rr l:R):(u2Negc89 x v z rr l)=(4*x*v+4*x*rr+4*x*l+2*x+4*v^2+4*v*rr+4*v*l+2*v+4*z*rr+4*z*l+2*z+4*rr*l+6*rr+6*l+3):=by
 unfold u2Negc89
 rw [u2Negc75_zero h8 x v z rr l,u2Negc88_zero h8 x v z rr l] <;> linear_combination (x*v^2+x*v*rr+x*v*l+x*v+x*rr*l+2*v^3*z+2*v^2*z*rr+2*v^2*z*l+4*v^2*z+v^2+2*v*z*rr*l+2*v*z*rr+2*v*z*l+2*v*z+v*rr+v*l+2*v+z*rr*l+rr*l)*h8
theorem u2Negc90_zero (x v z rr l:R):(u2Negc90 x v z rr l)=(4*x*rr+4*x*l+2*x+4*v*z+4*z*rr+4*z*l+6*z+4*rr*l+2*rr+2*l+5):=by
 unfold u2Negc90
 rw [u2Negc89_zero h8 x v z rr l,u2Negc9_zero h8 x v z rr l] <;> linear_combination (2*x^2*v+2*x^2*rr+2*x^2*l+x^2+5*x*v^2+5*x*v*rr+5*x*v*l+6*x*v+2*x*z*rr+2*x*z*l+x*z+2*x*rr*l+6*x*rr+6*x*l+3*x+3*v^3+3*v^2*rr+3*v^2*l+5*v^2+3*v*z*rr+3*v*z*l+v*z+3*v*rr*l+8*v*rr+8*v*l+4*v+3*z*rr+3*z*l+z+3*rr*l+5*rr+5*l+2)*h8
theorem u2Negc91_zero (x v z rr l:R):(u2Negc91 x v z rr l)=(4*x^2+6*x+4*v*z+6*z):=by
 unfold u2Negc91
 rw [u2Negc71_zero h8 x v z rr l] <;> linear_combination (-x^2-x-v*z-z)*h8
theorem u2Negc92_zero (x v z rr l:R):(u2Negc92 x v z rr l)=(6*x+4*v*z+6*z+3):=by
 unfold u2Negc92
 rw [u2Negc38_zero h8 x v z rr l,u2Negc91_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Negc93_zero (x v z rr l:R):(u2Negc93 x v z rr l)=(4*x*v+4*x*rr+4*x*l+6*x+4*v^2+4*v*rr+4*v*l+2*v+4*z*rr+4*z*l+6*z+4*rr*l+6*rr+6*l+3):=by
 unfold u2Negc93
 rw [u2Negc75_zero h8 x v z rr l,u2Negc92_zero h8 x v z rr l] <;> linear_combination (3*x*v^2+3*x*v*rr+3*x*v*l+4*x*v+3*x*rr*l+x*rr+x*l+2*v^3*z+2*v^2*z*rr+2*v^2*z*l+6*v^2*z+v^2+2*v*z*rr*l+4*v*z*rr+4*v*z*l+5*v*z+v*rr+v*l+2*v+3*z*rr*l+z*rr+z*l+rr*l)*h8
theorem u2Negc94_zero (x v z rr l:R):(u2Negc94 x v z rr l)=(4*x*rr+4*x*l+6*x+4*v*z+4*z*rr+4*z*l+6*z+4*rr*l+6*rr+6*l+3):=by
 unfold u2Negc94
 rw [u2Negc93_zero h8 x v z rr l,u2Negc3_zero h8 x v z rr l] <;> linear_combination (x*v^2+x*v*rr+x*v*l+2*x*v+v^3+v^2*rr+v^2*l+v^2+v*z*rr+v*z*l+v*z+v*rr*l+2*v*rr+2*v*l+v)*h8
theorem u2Negc95_zero (x v z rr l:R):(u2Negc95 x v z rr l)=(6*l+7):=by
 unfold u2Negc95
 rw [u2Negc8_zero h8 x v z rr l] <;> linear_combination (-l-1)*h8
theorem u2Negc96_zero (x v z rr l:R):(u2Negc96 x v z rr l)=(4*x^2+4*v^2*l+2*v^2+4*v*l+2*v+4*rr^2*l+6*rr^2+4*rr*l+6*rr+6*l+3):=by
 unfold u2Negc96
 rw [u2Negc95_zero h8 x v z rr l,u2Negc59_zero h8 x v z rr l] <;> linear_combination (3*x^2*l+3*x^2+4*v^2*l+5*v^2+4*v*l+5*v+rr^2*l+rr^2+rr*l+rr+3*l+4)*h8
theorem u2Negc97_zero (x v z rr l:R):(u2Negc97 x v z rr l)=(4*x^2+4*v^3+4*v^2*l+6*v^2+4*v*rr^2+4*v*rr+4*rr^2*l+6*rr^2+4*rr*l+6*rr+6*l+3):=by
 unfold u2Negc97
 rw [u2Negc96_zero h8 x v z rr l,u2Negc3_zero h8 x v z rr l] <;> linear_combination (x^2*v+v^3*l+v^2*l+v*rr^2*l+v*rr^2+v*rr*l+v*rr+2*v*l+v)*h8
theorem u2Negc98_zero (x v z rr l:R):(u2Negc98 x v z rr l)=(4*x^2+4*x+4*v^2*l+2*v^2+4*v*l+2*v+4*rr^2*l+2*rr^2+4*rr*l+2*rr+2*l+5):=by
 unfold u2Negc98
 rw [u2Negc97_zero h8 x v z rr l,u2Negc9_zero h8 x v z rr l] <;> linear_combination (2*x^3+3*x^2*v+3*x^2+2*x*v^3+2*x*v^2*l+3*x*v^2+2*x*v*rr^2+2*x*v*rr+2*x*rr^2*l+3*x*rr^2+2*x*rr*l+3*x*rr+3*x*l+x+3*v^4+3*v^3*l+8*v^3+3*v^2*rr^2+3*v^2*rr+3*v^2*l+5*v^2+3*v*rr^2*l+8*v*rr^2+3*v*rr*l+8*v*rr+4*v*l+2*v+3*rr^2*l+5*rr^2+3*rr*l+5*rr+5*l+2)*h8
theorem u2Negc99_zero (x v z rr l:R):(u2Negc99 x v z rr l)=(4*v^2+4*v+4*rr^2+4*rr+1):=by
 unfold u2Negc99
 rw [u2Negc74_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+4*x^2*v*rr+2*x^2*v+2*x^2*rr+7*x^2+4*x*v*rr+2*x*v+2*x*rr+5*x+2*v^2*rr^2+2*v^2*rr+2*v*rr^2+6*v*rr+2*v+2*rr+3)*h8
theorem u2Negc100_zero (x v z rr l:R):(u2Negc100 x v z rr l)=(4*x^2+4*x+4*v^2*l+6*v^2+4*v*l+6*v+4*rr^2*l+6*rr^2+4*rr*l+6*rr+2*l+5):=by
 unfold u2Negc100
 rw [u2Negc98_zero h8 x v z rr l,u2Negc99_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v+2*x^2*rr^2+2*x^2*rr+2*x*v^2+2*x*v+2*x*rr^2+2*x*rr+2*v^4*l+v^4+4*v^3*l+2*v^3+4*v^2*rr^2*l+2*v^2*rr^2+4*v^2*rr*l+2*v^2*rr+3*v^2*l+3*v^2+4*v*rr^2*l+2*v*rr^2+4*v*rr*l+2*v*rr+v*l+2*v+2*rr^4*l+rr^4+4*rr^3*l+2*rr^3+3*rr^2*l+3*rr^2+rr*l+2*rr)*h8
theorem u2Negc101_zero (x v z rr l:R):(u2Negc101 x v z rr l)=(6*l+7):=by
 unfold u2Negc101
 rw [u2Negc8_zero h8 x v z rr l] <;> linear_combination (-l-1)*h8
theorem u2Negc102_zero (x v z rr l:R):(u2Negc102 x v z rr l)=(4*x^2+4*v^2*l+6*v^2+4*v*l+6*v+4*rr^2*l+2*rr^2+4*rr*l+2*rr+4):=by
 unfold u2Negc102
 rw [u2Negc101_zero h8 x v z rr l,u2Negc65_zero h8 x v z rr l] <;> linear_combination (3*x^2*l+3*x^2+v^2*l+v^2+v*l+v+4*rr^2*l+5*rr^2+4*rr*l+5*rr+3*l+3)*h8
theorem u2Negc103_zero (x v z rr l:R):(u2Negc103 x v z rr l)=(4*x^2+4*v^3+4*v^2*l+2*v^2+4*v*rr^2+4*v*rr+4*v*l+6*v+4*rr^2*l+2*rr^2+4*rr*l+2*rr+4):=by
 unfold u2Negc103
 rw [u2Negc102_zero h8 x v z rr l,u2Negc3_zero h8 x v z rr l] <;> linear_combination (x^2*v+v^3*l+v^3+v^2*l+2*v^2+v*rr^2*l+v*rr*l+v)*h8
theorem u2Negc104_zero (x v z rr l:R):(u2Negc104 x v z rr l)=(4*x^2+4*v^2*rr+4*v^2*l+6*v^2+4*v*rr+4*v*l+6*v+4*rr^3+4*rr^2*l+6*rr^2+4*rr*l+2*rr+4):=by
 unfold u2Negc104
 rw [u2Negc103_zero h8 x v z rr l,u2Negc74_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3+2*x^2*v^3+2*x^2*v^2*l+x^2*v^2+2*x^2*v*rr^2+4*x^2*v*rr+2*x^2*v*l+4*x^2*v+2*x^2*rr^2*l+x^2*rr^2+2*x^2*rr*l+2*x^2*rr+4*x^2+2*x*v^3+2*x*v^2*l+x*v^2+2*x*v*rr^2+2*x*v*rr+2*x*v*l+3*x*v+2*x*rr^2*l+x*rr^2+2*x*rr*l+x*rr+2*x+2*v^4*rr+v^4+2*v^3*rr*l+2*v^3*rr+v^3*l+3*v^3+2*v^2*rr^3+3*v^2*rr^2+3*v^2*rr*l+4*v^2*rr+3*v^2*l+2*v^2+2*v*rr^3*l+2*v*rr^3+3*v*rr^2*l+5*v*rr^2+2*v*rr*l+6*v*rr+2*v*l+4*v+rr^3*l+3*rr^2*l+rr^2+2*rr*l+2*rr+2)*h8
theorem u2Negc105_zero (x v z rr l:R):(u2Negc105 x v z rr l)=(4*v^4+4*v+4*rr^4+4*rr+4*l^2+4*l+1):=by
 unfold u2Negc105
 rw [u2Negc100_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+4*x^2*v^2*l+6*x^2*v^2+4*x^2*v*l+6*x^2*v+4*x^2*rr^2*l+6*x^2*rr^2+4*x^2*rr*l+6*x^2*rr+2*x^2*l+7*x^2+4*x*v^2*l+6*x*v^2+4*x*v*l+6*x*v+4*x*rr^2*l+6*x*rr^2+4*x*rr*l+6*x*rr+2*x*l+5*x+2*v^4*l^2+6*v^4*l+4*v^4+4*v^3*l^2+12*v^3*l+9*v^3+4*v^2*rr^2*l^2+12*v^2*rr^2*l+9*v^2*rr^2+4*v^2*rr*l^2+12*v^2*rr*l+9*v^2*rr+4*v^2*l^2+14*v^2*l+12*v^2+4*v*rr^2*l^2+12*v*rr^2*l+9*v*rr^2+4*v*rr*l^2+12*v*rr*l+9*v*rr+2*v*l^2+8*v*l+7*v+2*rr^4*l^2+6*rr^4*l+4*rr^4+4*rr^3*l^2+12*rr^3*l+9*rr^3+4*rr^2*l^2+14*rr^2*l+12*rr^2+2*rr*l^2+8*rr*l+7*rr+2*l+3)*h8
theorem u2Negc106_zero (x v z rr l:R):(u2Negc106 x v z rr l)=(4*rr^2+4*rr+7):=by
 unfold u2Negc106
 rw [u2Negc79_zero h8 x v z rr l,u2Negc80_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+4*x^2*v^2+4*x^2*v+4*x^2*rr+6*x^2+4*x*v^2+4*x*v+4*x*rr+4*x+2*v^4+4*v^3+4*v^2*rr+6*v^2+4*v*rr+4*v+rr^2+4*rr+1)*h8
theorem u2Negc107_zero (x v z rr l:R):(u2Negc107 x v z rr l)=(4*x^2+4*v^2*rr+4*v^2*l+2*v^2+4*v*rr+4*v*l+2*v+4*rr^3+4*rr^2*l+2*rr^2+4*rr*l+6*rr+4):=by
 unfold u2Negc107
 rw [u2Negc106_zero h8 x v z rr l,u2Negc104_zero h8 x v z rr l] <;> linear_combination (2*x^2*rr^2+2*x^2*rr+3*x^2+2*v^2*rr^3+2*v^2*rr^2*l+5*v^2*rr^2+2*v^2*rr*l+6*v^2*rr+3*v^2*l+5*v^2+2*v*rr^3+2*v*rr^2*l+5*v*rr^2+2*v*rr*l+6*v*rr+3*v*l+5*v+2*rr^5+2*rr^4*l+5*rr^4+4*rr^3*l+7*rr^3+5*rr^2*l+8*rr^2+3*rr*l+3*rr+3)*h8
theorem u2Negc108_zero (x v z rr l:R):(u2Negc108 x v z rr l)=(4*v^4+4*v^2+4*rr^4+4*rr^2):=by
 unfold u2Negc108
 rw [u2Negc107_zero h8 x v z rr l,u2Negc104_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^2*v^2*rr+4*x^2*v^2*l+4*x^2*v^2+4*x^2*v*rr+4*x^2*v*l+4*x^2*v+4*x^2*rr^3+4*x^2*rr^2*l+4*x^2*rr^2+4*x^2*rr*l+4*x^2*rr+4*x^2+2*v^4*rr^2+4*v^4*rr*l+4*v^4*rr+2*v^4*l^2+4*v^4*l+v^4+4*v^3*rr^2+8*v^3*rr*l+8*v^3*rr+4*v^3*l^2+8*v^3*l+3*v^3+4*v^2*rr^4+8*v^2*rr^3*l+8*v^2*rr^3+4*v^2*rr^2*l^2+12*v^2*rr^2*l+9*v^2*rr^2+4*v^2*rr*l^2+12*v^2*rr*l+13*v^2*rr+2*v^2*l^2+8*v^2*l+5*v^2+4*v*rr^4+8*v*rr^3*l+8*v*rr^3+4*v*rr^2*l^2+12*v*rr^2*l+7*v*rr^2+4*v*rr*l^2+8*v*rr*l+9*v*rr+4*v*l+4*v+2*rr^6+4*rr^5*l+4*rr^5+2*rr^4*l^2+8*rr^4*l+5*rr^4+4*rr^3*l^2+8*rr^3*l+9*rr^3+2*rr^2*l^2+8*rr^2*l+5*rr^2+4*rr*l+4*rr+2)*h8
theorem u2Negc109_zero (x v z rr l:R):(u2Negc109 x v z rr l)=(4*v^2+4*v+4*rr^2+4*rr+4*l^2+4*l+1):=by
 unfold u2Negc109
 rw [u2Negc105_zero h8 x v z rr l,u2Negc108_zero h8 x v z rr l] <;> linear_combination (v^4+rr^4)*h8
theorem u2Negc110_zero (x v z rr l:R):(u2Negc110 x v z rr l)=(4*v^2+4*v+4*rr^2+4*rr+1):=by
 unfold u2Negc110
 rw [u2Negc74_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+4*x^2*v*rr+2*x^2*v+2*x^2*rr+7*x^2+4*x*v*rr+2*x*v+2*x*rr+5*x+2*v^2*rr^2+2*v^2*rr+2*v*rr^2+6*v*rr+2*v+2*rr+3)*h8
theorem u2Negc111_zero (x v z rr l:R):(u2Negc111 x v z rr l)=(4*x^2+4*x+4*v^2+4*v*rr+6*v+4*rr^2+6*rr+5):=by
 unfold u2Negc111
 rw [u2Negc110_zero h8 x v z rr l,u2Negc74_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v+2*x^2*rr^2+2*x^2*rr+2*x*v^2+2*x*v+2*x*rr^2+2*x*rr+2*v^3*rr+v^3+3*v^2*rr+3*v^2+2*v*rr^3+3*v*rr^2+2*v*rr+2*v+rr^3+3*rr^2+2*rr)*h8
theorem u2Negc112_zero (x v z rr l:R):(u2Negc112 x v z rr l)=(4*x^3+4*x^2*rr+2*x^2+4*x*v^2+4*x*v+4*x*rr^2+6*x*rr+x):=by
 unfold u2Negc112
 rw [u2Negc34_zero h8 x v z rr l,u2Negc111_zero h8 x v z rr l] <;> linear_combination (2*x^4*v+3*x^4+2*x^3*v^2+5*x^3*v+5*x^3+2*x^2*v^3+2*x^2*v^2*rr+8*x^2*v^2+2*x^2*v*rr^2+6*x^2*v*rr+10*x^2*v+3*x^2*rr^2+4*x^2*rr+6*x^2+2*x*v^4+2*x*v^3*rr+6*x*v^3+2*x*v^2*rr^2+6*x*v^2*rr+9*x*v^2+3*x*v*rr^2+7*x*v*rr+7*x*v+2*x*rr^2+3*x*rr+3*x)*h8
theorem u2Negc113_zero (x v z rr l:R):(u2Negc113 x v z rr l)=(4*x^2+4*x*rr+6*x):=by
 unfold u2Negc113
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (3*x^3+3*x^2*rr+x^2+3*x*v^2+3*x*v+3*x*rr^2+4*x*rr)*h8
theorem u2Negc114_zero (x v z rr l:R):(u2Negc114 x v z rr l)=(4*x^2+4*x*v+4*x*rr+6*x):=by
 unfold u2Negc114
 rw [u2Negc113_zero h8 x v z rr l,u2Negc3_zero h8 x v z rr l] <;> linear_combination (x^2*v+x*v*rr+x*v)*h8
theorem u2Negc115_zero (x v z rr l:R):(u2Negc115 x v z rr l)=(4*x^2+6*x):=by
 unfold u2Negc115
 rw [u2Negc114_zero h8 x v z rr l,u2Negc74_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*v+2*x^3*rr+5*x^3+2*x^2*v*rr+3*x^2*v+3*x^2*rr+5*x^2+2*x*v^2*rr+x*v^2+2*x*v*rr^2+5*x*v*rr+4*x*v+x*rr^2+4*x*rr+3*x)*h8
theorem u2Negc116_zero (x v z rr l:R):(u2Negc116 x v z rr l)=(4*x^2+4*x*v+4*x*rr+4*x*l+6*x):=by
 unfold u2Negc116
 rw [u2Negc115_zero h8 x v z rr l,u2Negc75_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v*rr+2*x^2*v*l+3*x^2*v+2*x^2*rr*l+x^2*rr+x^2*l+3*x*v^2+3*x*v*rr+3*x*v*l+4*x*v+3*x*rr*l+x*rr+x*l)*h8
theorem u2Negc117_zero (x v z rr l:R):(u2Negc117 x v z rr l)=(4*x^2+6*x):=by
 unfold u2Negc117
 rw [u2Negc116_zero h8 x v z rr l,u2Negc75_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v*rr+2*x^2*v*l+3*x^2*v+2*x^2*rr*l+x^2*rr+x^2*l+2*x*v^3+4*x*v^2*rr+4*x*v^2*l+6*x*v^2+2*x*v*rr^2+6*x*v*rr*l+7*x*v*rr+2*x*v*l^2+7*x*v*l+5*x*v+2*x*rr^2*l+x*rr^2+2*x*rr*l^2+5*x*rr*l+2*x*rr+x*l^2+2*x*l)*h8
theorem u2Negc118_zero (x v z rr l:R):(u2Negc118 x v z rr l)=(4*x^2+4*x*v+2*x):=by
 unfold u2Negc118
 rw [u2Negc117_zero h8 x v z rr l,u2Negc9_zero h8 x v z rr l] <;> linear_combination (2*x^3+3*x^2*v+6*x^2+4*x*v+5*x)*h8
theorem u2Negc119_zero (x v z rr l:R):(u2Negc119 x v z rr l)=(4*x^2+6*x):=by
 unfold u2Negc119
 rw [u2Negc118_zero h8 x v z rr l,u2Negc9_zero h8 x v z rr l] <;> linear_combination (2*x^3+5*x^2*v+4*x^2+3*x*v^2+5*x*v+x)*h8
theorem u2Negc120_zero (x v z rr l:R):(u2Negc120 x v z rr l)=(4*x^2+2*x):=by
 unfold u2Negc120
 rw [u2Negc119_zero h8 x v z rr l,u2Negc38_zero h8 x v z rr l] <;> linear_combination (2*x^4+3*x^3+x^2+2*x)*h8
theorem u2Negc121_zero (x v z rr l:R):(u2Negc121 x v z rr l)=(4*x^2+4*x*z):=by
 unfold u2Negc121
 rw [u2Negc120_zero h8 x v z rr l,u2Negc71_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3+2*x^2*v*z+x^2*z+x*v*z)*h8
theorem u2Negc122_zero (x v z rr l:R):(u2Negc122 x v z rr l)=(4*x^2+4*x*z):=by
 unfold u2Negc122
 rw [u2Negc121_zero h8 x v z rr l] <;> linear_combination (-x^2-x*z)*h8
theorem u2Negc123_zero (x v z rr l:R):(u2Negc123 x v z rr l)=(4*x^2+4*x*z+4*v^2+4*v+4*rr^2+4*rr+4*l^2+4*l+1):=by
 unfold u2Negc123
 rw [u2Negc109_zero h8 x v z rr l,u2Negc122_zero h8 x v z rr l] <;> ring
theorem u2Negc124_zero (x v z rr l:R):(u2Negc124 x v z rr l)=(4*v^2+4*v+1):=by
 unfold u2Negc124
 rw [u2Negc9_zero h8 x v z rr l] <;> linear_combination (2*x^2+6*x*v+7*x+4*v^2+10*v+6)*h8
theorem u2Negc125_zero (x v z rr l:R):(u2Negc125 x v z rr l)=(4*x+4*v^2+2*v+7):=by
 unfold u2Negc125
 rw [u2Negc124_zero h8 x v z rr l,u2Negc9_zero h8 x v z rr l] <;> linear_combination (2*x*v^2+2*x*v+3*v^3+6*v^2+4*v)*h8
theorem u2Negc126_zero (x v z rr l:R):(u2Negc126 x v z rr l)=(4*x+4*v^2+2*v+3):=by
 unfold u2Negc126
 rw [u2Negc125_zero h8 x v z rr l] <;> linear_combination (-2*x-2*v^2-v-3)*h8
theorem u2Negc127_zero (x v z rr l:R):(u2Negc127 x v z rr l)=(4*v^2+4*v+4*rr^2+4*rr+1):=by
 unfold u2Negc127
 rw [u2Negc74_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+4*x^2*v*rr+2*x^2*v+2*x^2*rr+7*x^2+4*x*v*rr+2*x*v+2*x*rr+5*x+2*v^2*rr^2+2*v^2*rr+2*v*rr^2+6*v*rr+2*v+2*rr+3)*h8
theorem u2Negc128_zero (x v z rr l:R):(u2Negc128 x v z rr l)=(4*x^2+4*x+4*v^2+4*v*rr+6*v+4*rr^2+6*rr+5):=by
 unfold u2Negc128
 rw [u2Negc127_zero h8 x v z rr l,u2Negc74_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v+2*x^2*rr^2+2*x^2*rr+2*x*v^2+2*x*v+2*x*rr^2+2*x*rr+2*v^3*rr+v^3+3*v^2*rr+3*v^2+2*v*rr^3+3*v*rr^2+2*v*rr+2*v+rr^3+3*rr^2+2*rr)*h8
theorem u2Negc129_zero (x v z rr l:R):(u2Negc129 x v z rr l)=(4*x^2+4*v^2+4*v+4*rr^2+2*rr+7):=by
 unfold u2Negc129
 rw [u2Negc126_zero h8 x v z rr l,u2Negc128_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*v^2+x^2*v+3*x^2+4*x*v^2+2*x*v*rr+4*x*v+2*x*rr^2+3*x*rr+4*x+2*v^4+2*v^3*rr+4*v^3+2*v^2*rr^2+4*v^2*rr+5*v^2+v*rr^2+3*v*rr+3*v+rr^2+2*rr+1)*h8
theorem u2Negc130_zero (x v z rr l:R):(u2Negc130 x v z rr l)=(4*x^2+4*v*l+6*v+6*l+7):=by
 unfold u2Negc130
 rw [u2Negc129_zero h8 x v z rr l,u2Negc75_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v*rr+2*x^2*v*l+3*x^2*v+2*x^2*rr*l+x^2*rr+x^2*l+2*v^4+2*v^3*rr+2*v^3*l+5*v^3+2*v^2*rr^2+2*v^2*rr*l+4*v^2*rr+3*v^2*l+7*v^2+2*v*rr^3+2*v*rr^2*l+4*v*rr^2+3*v*rr*l+6*v*rr+4*v*l+5*v+2*rr^3*l+rr^3+2*rr^2*l+rr^2+4*rr*l+2*rr+l)*h8
theorem u2Negc131_zero (x v z rr l:R):(u2Negc131 x v z rr l)=(4*x^2+6*rr+4*l^2+4*l+7):=by
 unfold u2Negc131
 rw [u2Negc130_zero h8 x v z rr l,u2Negc75_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v*rr+2*x^2*v*l+3*x^2*v+2*x^2*rr*l+x^2*rr+x^2*l+2*v^3*l+3*v^3+2*v^2*rr*l+3*v^2*rr+2*v^2*l^2+9*v^2*l+8*v^2+2*v*rr*l^2+7*v*rr*l+5*v*rr+4*v*l^2+10*v*l+6*v+3*rr*l^2+5*rr*l+rr+l^2+2*l)*h8
theorem u2Negc132_zero (x v z rr l:R):(u2Negc132 x v z rr l)=(4*x^2+4*x*z+4*v*rr+2*v+2*rr+4*l^2+4*l+1):=by
 unfold u2Negc132
 rw [u2Negc131_zero h8 x v z rr l,u2Negc69_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+3*x^2*v+3*x^2+3*x*z*rr+2*x*z*l^2+2*x*z*l+3*x*z+4*v*rr+3*v*l^2+3*v*l+5*v+5*rr+3*l^2+3*l+6)*h8
theorem u2Negc133_zero (x v z rr l:R):(u2Negc133 x v z rr l)=(4*x^2+4*x*z+4*v^2+4*v+2*rr+4*l^2+4*l+1):=by
 unfold u2Negc133
 rw [u2Negc132_zero h8 x v z rr l,u2Negc3_zero h8 x v z rr l] <;> linear_combination (x^2*v+x*v*z+v^2*rr+v*rr+v*l^2+v*l)*h8
theorem u2Negc134_zero (x v z rr l:R):(u2Negc134 x v z rr l)=(4*x*z+4*v^2+4*v+6*rr+4*l^2+4*l+3):=by
 unfold u2Negc134
 rw [u2Negc133_zero h8 x v z rr l,u2Negc38_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*z+2*x^2*v^2+2*x^2*v+x^2*rr+2*x^2*l^2+2*x^2*l+2*x^2+x*z+v^2+v+l^2+l)*h8
theorem u2Negc135_zero (x v z rr l:R):(u2Negc135 x v z rr l)=(4*x^2+4*x+4*v^2+4*v+2*rr+5):=by
 unfold u2Negc135
 rw [u2Negc79_zero h8 x v z rr l] <;> linear_combination (-x^2-x-v^2-v-rr-1)*h8
theorem u2Negc136_zero (x v z rr l:R):(u2Negc136 x v z rr l)=(4*x^2+4*x*l+2*x+4*v^2+4*v*z+4*v+4*z*l+6*z+4*rr^2+4*rr+6*l+7):=by
 unfold u2Negc136
 rw [u2Negc135_zero h8 x v z rr l,u2Negc94_zero h8 x v z rr l] <;> linear_combination (2*x^3*rr+2*x^3*l+3*x^3+2*x^2*v*z+2*x^2*z*rr+2*x^2*z*l+3*x^2*z+2*x^2*rr*l+5*x^2*rr+5*x^2*l+4*x^2+2*x*v^2*rr+2*x*v^2*l+3*x*v^2+2*x*v*z+2*x*v*rr+2*x*v*l+3*x*v+2*x*z*rr+2*x*z*l+3*x*z+x*rr^2+3*x*rr*l+7*x*rr+5*x*l+5*x+2*v^3*z+2*v^2*z*rr+2*v^2*z*l+5*v^2*z+2*v^2*rr*l+3*v^2*rr+3*v^2*l+v^2+3*v*z*rr+2*v*z*l+5*v*z+2*v*rr*l+3*v*rr+3*v*l+v+z*rr^2+z*rr*l+4*z*rr+2*z*l+3*z+rr^2*l+rr^2+4*rr*l+4*rr+3*l+1)*h8
theorem u2Negc137_zero (x v z rr l:R):(u2Negc137 x v z rr l)=(4*x*z+4*x*l+2*x+4*v*z+4*z*l+6*z+4*l^2+2*l+7):=by
 unfold u2Negc137
 rw [u2Negc136_zero h8 x v z rr l,u2Negc123_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*z+2*x^3*l+x^3+4*x^2*v^2+2*x^2*v*z+4*x^2*v+4*x^2*z*l+4*x^2*z+4*x^2*rr^2+4*x^2*rr+2*x^2*l^2+5*x^2*l+4*x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+2*x*v*z^2+2*x*v*z+2*x*v*l+x*v+2*x*z^2*l+3*x*z^2+2*x*z*rr^2+2*x*z*rr+3*x*z*l+3*x*z+2*x*rr^2*l+x*rr^2+2*x*rr*l+x*rr+2*x*l^3+3*x*l^2+x*l+2*v^4+2*v^3*z+4*v^3+2*v^2*z*l+5*v^2*z+4*v^2*rr^2+4*v^2*rr+2*v^2*l^2+5*v^2*l+6*v^2+2*v*z*rr^2+2*v*z*rr+2*v*z*l^2+4*v*z*l+3*v*z+4*v*rr^2+4*v*rr+2*v*l^2+5*v*l+4*v+2*z*rr^2*l+3*z*rr^2+2*z*rr*l+3*z*rr+2*z*l^3+5*z*l^2+3*z*l+2*rr^4+4*rr^3+2*rr^2*l^2+5*rr^2*l+6*rr^2+2*rr*l^2+5*rr*l+4*rr+3*l^3+6*l^2+4*l)*h8
theorem u2Negc138_zero (x v z rr l:R):(u2Negc138 x v z rr l)=(4*x^2+4*rr^2+4*rr*l+6*rr+4*l^2+6*l+1):=by
 unfold u2Negc138
 rw [u2Negc134_zero h8 x v z rr l,u2Negc84_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^2*v^2+2*x^2*v+2*x^2*z^2+3*x^2*rr+2*x^2*l^2+2*x^2*l+x^2+4*x*v^2*z+4*x*v*z+2*x*z*rr^2+5*x*z*rr+2*x*z*l^2+5*x*z*l+3*x*z+2*v^4+4*v^3+2*v^2*rr^2+5*v^2*rr+2*v^2*l^2+5*v^2*l+5*v^2+2*v*rr^2+5*v*rr+2*v*l^2+5*v*l+3*v+3*rr^3+2*rr^2*l^2+2*rr^2*l+4*rr^2+2*rr*l^2+6*rr*l+3*rr+3*l^3+4*l^2+3*l+1)*h8
theorem u2Negc139_zero (x v z rr l:R):(u2Negc139 x v z rr l)=(4*x*z+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z*l+2*z+4*rr^2+4*rr+4*l^2+2*l+7):=by
 unfold u2Negc139
 rw [u2Negc134_zero h8 x v z rr l,u2Negc90_zero h8 x v z rr l] <;> linear_combination (2*x^2*z*rr+2*x^2*z*l+x^2*z+2*x*v^2*rr+2*x*v^2*l+x*v^2+2*x*v*z^2+2*x*v*rr+2*x*v*l+x*v+2*x*z^2*rr+2*x*z^2*l+3*x*z^2+2*x*z*rr*l+x*z*rr+x*z*l+2*x*z+3*x*rr^2+2*x*rr*l^2+5*x*rr*l+3*x*rr+2*x*l^3+3*x*l^2+2*x*l+2*v^3*z+2*v^2*z*rr+2*v^2*z*l+5*v^2*z+2*v^2*rr*l+v^2*rr+v^2*l+2*v^2+5*v*z*rr+2*v*z*l^2+4*v*z*l+4*v*z+2*v*rr*l+v*rr+v*l+2*v+3*z*rr^2+2*z*rr*l^2+5*z*rr*l+6*z*rr+2*z*l^3+5*z*l^2+4*z*l+2*z+3*rr^2*l+rr^2+2*rr*l^3+3*rr*l^2+4*rr*l+4*rr+l^3+3*l^2+3*l+1)*h8
theorem u2Negc140_zero (x v z rr l:R):(u2Negc140 x v z rr l)=(4*x^2+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z*l+6*z+4*rr^2+4*rr+2*l+1):=by
 unfold u2Negc140
 rw [u2Negc80_zero h8 x v z rr l,u2Negc90_zero h8 x v z rr l] <;> linear_combination (2*x^3*rr+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*rr+2*x^2*z*l+3*x^2*z+2*x^2*rr*l+3*x^2*rr+3*x^2*l+3*x^2+2*x*v^2*rr+2*x*v^2*l+x*v^2+2*x*v*z+2*x*v*rr+2*x*v*l+x*v+2*x*z*rr+2*x*z*l+3*x*z+x*rr^2+3*x*rr*l+4*x*rr+3*x*l+3*x+2*v^3*z+2*v^2*z*rr+2*v^2*z*l+5*v^2*z+2*v^2*rr*l+v^2*rr+v^2*l+2*v^2+3*v*z*rr+2*v*z*l+5*v*z+2*v*rr*l+v*rr+v*l+2*v+z*rr^2+z*rr*l+4*z*rr+2*z*l+3*z+rr^2*l+3*rr*l+2*rr+l+3)*h8
theorem u2Negc141_zero (x v z rr l:R):(u2Negc141 x v z rr l)=(4*x*z+4*x*l+6*x+4*v*z+4*z*l+6*z+4*l^2+6*l+1):=by
 unfold u2Negc141
 rw [u2Negc140_zero h8 x v z rr l,u2Negc123_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*z+2*x^3*l+3*x^3+4*x^2*v^2+2*x^2*v*z+4*x^2*v+4*x^2*z*l+6*x^2*z+4*x^2*rr^2+4*x^2*rr+2*x^2*l^2+3*x^2*l+x^2+2*x*v^2*z+2*x*v^2*l+3*x*v^2+2*x*v*z^2+2*x*v*z+2*x*v*l+3*x*v+2*x*z^2*l+3*x*z^2+2*x*z*rr^2+2*x*z*rr+x*z*l+2*x*rr^2*l+3*x*rr^2+2*x*rr*l+3*x*rr+2*x*l^3+5*x*l^2+3*x*l+2*v^4+2*v^3*z+4*v^3+2*v^2*z*l+5*v^2*z+4*v^2*rr^2+4*v^2*rr+2*v^2*l^2+3*v^2*l+3*v^2+2*v*z*rr^2+2*v*z*rr+2*v*z*l^2+4*v*z*l+3*v*z+4*v*rr^2+4*v*rr+2*v*l^2+3*v*l+v+2*z*rr^2*l+3*z*rr^2+2*z*rr*l+3*z*rr+2*z*l^3+5*z*l^2+3*z*l+2*rr^4+4*rr^3+2*rr^2*l^2+3*rr^2*l+3*rr^2+2*rr*l^2+3*rr*l+rr+l^3+l^2)*h8
theorem u2Negc142_zero (x v z rr l:R):(u2Negc142 x v z rr l)=(4*x^2+4*x+4*rr^2+4*rr*l+6*rr+4*l^2+6*l+1):=by
 unfold u2Negc142
 rw [u2Negc134_zero h8 x v z rr l,u2Negc87_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^2*v^2+2*x^2*v+2*x^2*z^2+2*x^2*z+3*x^2*rr+2*x^2*l^2+2*x^2*l+x^2+4*x*v^2*z+2*x*v^2+4*x*v*z+2*x*v+2*x*z*rr^2+5*x*z*rr+2*x*z*l^2+5*x*z*l+3*x*z+3*x*rr+2*x*l^2+2*x*l+x+2*v^4+4*v^3+2*v^2*rr^2+5*v^2*rr+2*v^2*l^2+5*v^2*l+5*v^2+2*v*rr^2+5*v*rr+2*v*l^2+5*v*l+3*v+3*rr^3+2*rr^2*l^2+2*rr^2*l+4*rr^2+2*rr*l^2+6*rr*l+3*rr+3*l^3+4*l^2+3*l+1)*h8
theorem u2Negc143_zero (x v z rr l:R):(u2Negc143 x v z rr l)=(4*x*z+4*x*l+2*x+4*v^2+4*v*z+4*v+4*z*l+2*z+4*rr^2+4*rr+4*l^2+6*l+1):=by
 unfold u2Negc143
 rw [u2Negc134_zero h8 x v z rr l,u2Negc94_zero h8 x v z rr l] <;> linear_combination (2*x^2*z*rr+2*x^2*z*l+3*x^2*z+2*x*v^2*rr+2*x*v^2*l+3*x*v^2+2*x*v*z^2+2*x*v*rr+2*x*v*l+3*x*v+2*x*z^2*rr+2*x*z^2*l+3*x*z^2+2*x*z*rr*l+3*x*z*rr+3*x*z*l+x*z+3*x*rr^2+2*x*rr*l^2+5*x*rr*l+6*x*rr+2*x*l^3+5*x*l^2+4*x*l+2*x+2*v^3*z+2*v^2*z*rr+2*v^2*z*l+5*v^2*z+2*v^2*rr*l+3*v^2*rr+3*v^2*l+v^2+5*v*z*rr+2*v*z*l^2+4*v*z*l+4*v*z+2*v*rr*l+3*v*rr+3*v*l+v+3*z*rr^2+2*z*rr*l^2+5*z*rr*l+6*z*rr+2*z*l^3+5*z*l^2+4*z*l+2*z+3*rr^2*l+4*rr^2+2*rr*l^3+5*rr*l^2+9*rr*l+4*rr+3*l^3+4*l^2+3*l+1)*h8
theorem u2Negc144_zero (x v z rr l:R):(u2Negc144 x v z rr l)=(4*x^2+4*x+4*z^2+4*z+4*l^2+4*l+1):=by
 unfold u2Negc144
 rw [u2Negc137_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+2*x^2*z+2*x^2*l^2+2*x^2*l+4*x*v*z^2+4*x*v*z*l+2*x*v*z+4*x*z^2*l+6*x*z^2+8*x*z*l^2+10*x*z*l+10*x*z+4*x*l^3+4*x*l^2+8*x*l+3*x+2*v^2*z^2+4*v*z^2*l+6*v*z^2+4*v*z*l^2+2*v*z*l+7*v*z+2*z^2*l^2+6*z^2*l+4*z^2+4*z*l^3+8*z*l^2+10*z*l+10*z+2*l^4+2*l^3+7*l^2+3*l+6)*h8
theorem u2Negc145_zero (x v z rr l:R):(u2Negc145 x v z rr l)=(4*x^2+4*x*z+4*x*l+6*x+4*v*z+4*z^2+4*z*l+2*z+6*l+7):=by
 unfold u2Negc145
 rw [u2Negc144_zero h8 x v z rr l,u2Negc137_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*l+5*x^2*z+2*x^2*l^2+3*x^2*l+4*x^2+2*x*v*z+2*x*z^3+2*x*z^2*l+3*x*z^2+2*x*z*l^2+6*x*z*l+4*x*z+2*x*l^3+5*x*l^2+2*x*l+3*x+2*v*z^3+2*v*z^2+2*v*z*l^2+2*v*z*l+2*z^3*l+3*z^3+2*z^2*l^2+3*z^2*l+6*z^2+2*z*l^3+7*z*l^2+4*z*l+4*z+2*l^4+3*l^3+5*l^2+3*l)*h8
theorem u2Negc146_zero (x v z rr l:R):(u2Negc146 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Negc146
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (x^3+x^2*rr+x*v^2+x*v+x*rr^2+x*rr)*h8
theorem u2Negc147_zero (x v z rr l:R):(u2Negc147 x v z rr l)=(4*rr^2+4*rr+4*l^2+4*l+1):=by
 unfold u2Negc147
 rw [u2Negc138_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^2*rr^2+4*x^2*rr*l+6*x^2*rr+4*x^2*l^2+6*x^2*l+x^2+2*rr^4+4*rr^3*l+6*rr^3+6*rr^2*l^2+12*rr^2*l+5*rr^2+4*rr*l^3+12*rr*l^2+10*rr*l+rr+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Negc148_zero (x v z rr l:R):(u2Negc148 x v z rr l)=(4*x^2+4*rr*l+2*rr+2*l+1):=by
 unfold u2Negc148
 rw [u2Negc147_zero h8 x v z rr l,u2Negc138_zero h8 x v z rr l] <;> linear_combination (2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+2*x^2*l+2*rr^4+2*rr^3*l+5*rr^3+4*rr^2*l^2+7*rr^2*l+4*rr^2+2*rr*l^3+7*rr*l^2+6*rr*l+rr+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Negc149_zero (x v z rr l:R):(u2Negc149 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Negc149
 rw [u2Negc146_zero h8 x v z rr l,u2Negc148_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+x^3+2*x^2*rr*l+x^2*rr+x^2*l+2*x*rr^2*l+x*rr^2+2*x*rr*l+x*rr)*h8
theorem u2Negc150_zero (x v z rr l:R):(u2Negc150 x v z rr l)=(4*x*z+4*v*z+4*z^2+4*z*l+2*z+6*l+7):=by
 unfold u2Negc150
 rw [u2Negc145_zero h8 x v z rr l,u2Negc149_zero h8 x v z rr l] <;> linear_combination (x^2+x*l+x)*h8
theorem u2Negc151_zero (x v z rr l:R):(u2Negc151 x v z rr l)=(4*x):=by
 unfold u2Negc151
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*rr+x^2+2*x*v^2+2*x*v+2*x*rr^2+3*x*rr)*h8
theorem u2Negc152_zero (x v z rr l:R):(u2Negc152 x v z rr l)=(4*x^2):=by
 unfold u2Negc152
 rw [u2Negc151_zero h8 x v z rr l,u2Negc112_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+x^3+2*x^2*v^2+2*x^2*v+2*x^2*rr^2+3*x^2*rr)*h8
theorem u2Negc153_zero (x v z rr l:R):(u2Negc153 x v z rr l)=(4*x^2+4*x+4*z^2+4*z+4*l^2+4*l+1):=by
 unfold u2Negc153
 rw [u2Negc139_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+6*x^2*z+2*x^2*l^2+6*x^2*l+4*x^2+4*x*v^2*z+4*x*v^2*l+6*x*v^2+4*x*v*z^2+4*x*v*z*l+10*x*v*z+4*x*v*l+6*x*v+4*x*z^2*l+2*x*z^2+4*x*z*rr^2+4*x*z*rr+8*x*z*l^2+10*x*z*l+10*x*z+4*x*rr^2*l+6*x*rr^2+4*x*rr*l+6*x*rr+4*x*l^3+8*x*l^2+10*x*l+10*x+2*v^4+4*v^3*z+4*v^3+2*v^2*z^2+4*v^2*z*l+6*v^2*z+4*v^2*rr^2+4*v^2*rr+4*v^2*l^2+2*v^2*l+9*v^2+4*v*z^2*l+2*v*z^2+4*v*z*rr^2+4*v*z*rr+4*v*z*l^2+6*v*z*l+9*v*z+4*v*rr^2+4*v*rr+4*v*l^2+2*v*l+7*v+2*z^2*l^2+2*z^2*l+4*z*rr^2*l+2*z*rr^2+4*z*rr*l+2*z*rr+4*z*l^3+4*z*l^2+8*z*l+3*z+2*rr^4+4*rr^3+4*rr^2*l^2+2*rr^2*l+9*rr^2+4*rr*l^2+2*rr*l+7*rr+2*l^4+2*l^3+7*l^2+3*l+6)*h8
theorem u2Negc154_zero (x v z rr l:R):(u2Negc154 x v z rr l)=(4*x^2+4*x*z+4*x*l+2*x+4*v^2+4*v*z+4*v+4*z^2+4*z*l+6*z+4*rr^2+4*rr+6*l+7):=by
 unfold u2Negc154
 rw [u2Negc153_zero h8 x v z rr l,u2Negc139_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+3*x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+3*x^2*l+6*x^2+2*x*v^2+2*x*v*z+2*x*v+2*x*z^3+2*x*z^2*l+5*x*z^2+2*x*z*l^2+6*x*z*l+4*x*z+2*x*rr^2+2*x*rr+2*x*l^3+7*x*l^2+4*x*l+4*x+2*v^2*z^2+2*v^2*z+2*v^2*l^2+2*v^2*l+2*v*z^3+4*v*z^2+2*v*z*l^2+2*v*z*l+2*v*z+2*v*l^2+2*v*l+2*z^3*l+z^3+2*z^2*rr^2+2*z^2*rr+2*z^2*l^2+3*z^2*l+4*z^2+2*z*rr^2+2*z*rr+2*z*l^3+5*z*l^2+2*z*l+3*z+2*rr^2*l^2+2*rr^2*l+2*rr*l^2+2*rr*l+2*l^4+3*l^3+5*l^2+3*l)*h8
theorem u2Negc155_zero (x v z rr l:R):(u2Negc155 x v z rr l)=(4*x^2):=by
 unfold u2Negc155
 rw [u2Negc152_zero h8 x v z rr l,u2Negc154_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*z+2*x^3*l+x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z^2+2*x^2*z*l+3*x^2*z+2*x^2*rr^2+2*x^2*rr+3*x^2*l+3*x^2)*h8
theorem u2Negc156_zero (x v z rr l:R):(u2Negc156 x v z rr l)=(4*x^2+4*x*z+4*v*z+4*z^2+4*z*l+2*z+6*l+7):=by
 unfold u2Negc156
 rw [u2Negc150_zero h8 x v z rr l,u2Negc155_zero h8 x v z rr l] <;> ring
theorem u2Negc157_zero (x v z rr l:R):(u2Negc157 x v z rr l)=(4*x^2+4*x*rr+6*x):=by
 unfold u2Negc157
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (3*x^3+3*x^2*rr+x^2+3*x*v^2+3*x*v+3*x*rr^2+4*x*rr)*h8
theorem u2Negc158_zero (x v z rr l:R):(u2Negc158 x v z rr l)=(4*x*z+4*x*rr+4*x*l+2*x):=by
 unfold u2Negc158
 rw [u2Negc157_zero h8 x v z rr l,u2Negc137_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*rr+2*x^2*z*l+6*x^2*z+2*x^2*rr*l+x^2*rr+2*x^2*l^2+4*x^2*l+5*x^2+2*x*v*z*rr+3*x*v*z+2*x*z*rr*l+3*x*z*rr+3*x*z*l+4*x*z+2*x*rr*l^2+x*rr*l+3*x*rr+3*x*l^2+x*l+5*x)*h8
theorem u2Negc159_zero (x v z rr l:R):(u2Negc159 x v z rr l)=(4*x*z+2*x):=by
 unfold u2Negc159
 rw [u2Negc158_zero h8 x v z rr l,u2Negc138_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*rr+2*x^3*l+x^3+2*x*z*rr^2+2*x*z*rr*l+3*x*z*rr+2*x*z*l^2+3*x*z*l+2*x*rr^3+4*x*rr^2*l+4*x*rr^2+4*x*rr*l^2+7*x*rr*l+2*x*rr+2*x*l^3+4*x*l^2+2*x*l)*h8
theorem u2Negc160_zero (x v z rr l:R):(u2Negc160 x v z rr l)=(4*x^2+4*x*l+6*x):=by
 unfold u2Negc160
 rw [u2Negc159_zero h8 x v z rr l,u2Negc139_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+2*x^2*z*l+4*x^2*z+x^2*l+x^2+2*x*v^2*z+x*v^2+2*x*v*z^2+3*x*v*z+x*v+2*x*z^2*l+x*z^2+2*x*z*rr^2+2*x*z*rr+2*x*z*l^2+2*x*z*l+4*x*z+x*rr^2+x*rr+x*l^2+x)*h8
theorem u2Negc161_zero (x v z rr l:R):(u2Negc161 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Negc161
 rw [u2Negc160_zero h8 x v z rr l] <;> linear_combination (-x^2-x*l-x)*h8
theorem u2Negc162_zero (x v z rr l:R):(u2Negc162 x v z rr l)=(4*x*z+4*x*l+2*x+4*v*z+4*z^2+4*z*l+2*z+6*l+7):=by
 unfold u2Negc162
 rw [u2Negc156_zero h8 x v z rr l,u2Negc161_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Negc163_zero (x v z rr l:R):(u2Negc163 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z^2+4*z*rr+4*z*l+2*z+4*rr*l+6*rr+6*l+3):=by
 unfold u2Negc163
 rw [u2Negc80_zero h8 x v z rr l,u2Negc162_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*l+3*x^2*z+5*x^2*l+4*x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z+2*x*v*l+x*v+2*x*z^2+x*z*rr+2*x*z*l+3*x*z+x*rr*l+5*x*l+4*x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+3*v^2*z+3*v^2*l+3*v^2+2*v*z^2+v*z*rr+2*v*z*l+3*v*z+3*v*l+3*v+z^2*rr+2*z^2+z*rr*l+2*z*l+z+rr*l+rr+3*l+4)*h8
theorem u2Negc164_zero (x v z rr l:R):(u2Negc164 x v z rr l)=(4*x^2+4*x+4*z^2+4*z+4*l^2+4*l+1):=by
 unfold u2Negc164
 rw [u2Negc141_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+6*x^2*z+2*x^2*l^2+6*x^2*l+4*x^2+4*x*v*z^2+4*x*v*z*l+6*x*v*z+4*x*z^2*l+6*x*z^2+8*x*z*l^2+18*x*z*l+10*x*z+4*x*l^3+12*x*l^2+10*x*l+x+2*v^2*z^2+4*v*z^2*l+6*v*z^2+4*v*z*l^2+6*v*z*l+v*z+2*z^2*l^2+6*z^2*l+4*z^2+4*z*l^3+12*z*l^2+10*z*l+z+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Negc165_zero (x v z rr l:R):(u2Negc165 x v z rr l)=(4*x^2+4*x*z+4*x*l+6*x+4*v*z+4*z^2+4*z*l+2*z+6*l+7):=by
 unfold u2Negc165
 rw [u2Negc164_zero h8 x v z rr l,u2Negc137_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*l+5*x^2*z+2*x^2*l^2+3*x^2*l+4*x^2+2*x*v*z+2*x*z^3+2*x*z^2*l+3*x*z^2+2*x*z*l^2+6*x*z*l+4*x*z+2*x*l^3+5*x*l^2+2*x*l+3*x+2*v*z^3+2*v*z^2+2*v*z*l^2+2*v*z*l+2*z^3*l+3*z^3+2*z^2*l^2+3*z^2*l+6*z^2+2*z*l^3+7*z*l^2+4*z*l+4*z+2*l^4+3*l^3+5*l^2+3*l)*h8
theorem u2Negc166_zero (x v z rr l:R):(u2Negc166 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Negc166
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (x^3+x^2*rr+x*v^2+x*v+x*rr^2+x*rr)*h8
theorem u2Negc167_zero (x v z rr l:R):(u2Negc167 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Negc167
 rw [u2Negc166_zero h8 x v z rr l,u2Negc142_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+3*x^3+2*x^2*rr^2+2*x^2*rr*l+5*x^2*rr+2*x^2*l^2+3*x^2*l+x^2+2*x*rr^3+2*x*rr^2*l+4*x*rr^2+2*x*rr*l^2+4*x*rr*l+2*x*rr+x*l^2+x*l)*h8
theorem u2Negc168_zero (x v z rr l:R):(u2Negc168 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Negc168
 rw [u2Negc167_zero h8 x v z rr l,u2Negc142_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*l+3*x^3+2*x^2*rr^2+2*x^2*rr*l+3*x^2*rr+2*x^2*l^2+5*x^2*l+x^2+2*x*rr^2*l+x*rr^2+2*x*rr*l^2+4*x*rr*l+x*rr+2*x*l^3+4*x*l^2+2*x*l)*h8
theorem u2Negc169_zero (x v z rr l:R):(u2Negc169 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Negc169
 rw [u2Negc168_zero h8 x v z rr l,u2Negc138_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+x^3+2*x^2*rr^2+2*x^2*rr*l+3*x^2*rr+2*x^2*l^2+3*x^2*l+2*x*rr^3+2*x*rr^2*l+4*x*rr^2+2*x*rr*l^2+4*x*rr*l+2*x*rr+x*l^2+x*l)*h8
theorem u2Negc170_zero (x v z rr l:R):(u2Negc170 x v z rr l)=(4*x*z+4*v*z+4*z^2+4*z*l+2*z+6*l+7):=by
 unfold u2Negc170
 rw [u2Negc165_zero h8 x v z rr l,u2Negc169_zero h8 x v z rr l] <;> linear_combination (x^2+x*l+x)*h8
theorem u2Negc171_zero (x v z rr l:R):(u2Negc171 x v z rr l)=(4*x):=by
 unfold u2Negc171
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*rr+x^2+2*x*v^2+2*x*v+2*x*rr^2+3*x*rr)*h8
theorem u2Negc172_zero (x v z rr l:R):(u2Negc172 x v z rr l)=(4*x^2):=by
 unfold u2Negc172
 rw [u2Negc171_zero h8 x v z rr l,u2Negc112_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+x^3+2*x^2*v^2+2*x^2*v+2*x^2*rr^2+3*x^2*rr)*h8
theorem u2Negc173_zero (x v z rr l:R):(u2Negc173 x v z rr l)=(4*x^2):=by
 unfold u2Negc173
 rw [u2Negc172_zero h8 x v z rr l,u2Negc143_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+3*x^2*l)*h8
theorem u2Negc174_zero (x v z rr l:R):(u2Negc174 x v z rr l)=(4*x^2):=by
 unfold u2Negc174
 rw [u2Negc173_zero h8 x v z rr l,u2Negc143_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+3*x^2*l)*h8
theorem u2Negc175_zero (x v z rr l:R):(u2Negc175 x v z rr l)=(4*x^2):=by
 unfold u2Negc175
 rw [u2Negc174_zero h8 x v z rr l,u2Negc139_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+x^2*l+3*x^2)*h8
theorem u2Negc176_zero (x v z rr l:R):(u2Negc176 x v z rr l)=(4*x^2+4*x*z+4*v*z+4*z^2+4*z*l+2*z+6*l+7):=by
 unfold u2Negc176
 rw [u2Negc170_zero h8 x v z rr l,u2Negc175_zero h8 x v z rr l] <;> ring
theorem u2Negc177_zero (x v z rr l:R):(u2Negc177 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Negc177
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (x^3+x^2*rr+x*v^2+x*v+x*rr^2+x*rr)*h8
theorem u2Negc178_zero (x v z rr l:R):(u2Negc178 x v z rr l)=(4*x^2+4*x*z+4*x*rr+2*x+4*v*z+4*z*rr+6*z+4*rr^2+6*rr+4*l^2+4*l+1):=by
 unfold u2Negc178
 rw [u2Negc141_zero h8 x v z rr l,u2Negc142_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v*z+2*x^2*z*l+5*x^2*z+2*x^2*l^2+5*x^2*l+3*x^2+2*x*v*z+2*x*z*rr^2+2*x*z*rr*l+3*x*z*rr+2*x*z*l^2+5*x*z*l+3*x*z+2*x*rr^2*l+3*x*rr^2+2*x*rr*l^2+6*x*rr*l+4*x*rr+2*x*l^3+8*x*l^2+8*x*l+x+2*v*z*rr^2+2*v*z*rr*l+3*v*z*rr+2*v*z*l^2+3*v*z*l+2*z*rr^2*l+3*z*rr^2+2*z*rr*l^2+6*z*rr*l+4*z*rr+2*z*l^3+6*z*l^2+5*z*l+2*rr^2*l^2+3*rr^2*l+2*rr*l^3+6*rr*l^2+5*rr*l+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Negc179_zero (x v z rr l:R):(u2Negc179 x v z rr l)=(4*x+4*v^2+4*v+4*z^2+4*z+4*rr*l+6*rr+6*l+7):=by
 unfold u2Negc179
 rw [u2Negc178_zero h8 x v z rr l,u2Negc139_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z^2+2*x^2*z*rr+4*x^2*z*l+5*x^2*z+2*x^2*rr^2+2*x^2*rr*l+5*x^2*rr+2*x^2*l^2+2*x^2*l+5*x^2+2*x*v^2*z+2*x*v^2*rr+x*v^2+4*x*v*z^2+2*x*v*z*rr+2*x*v*z*l+6*x*v*z+2*x*v*rr+x*v+2*x*z^2*rr+2*x*z^2*l+4*x*z^2+4*x*z*rr^2+4*x*z*rr*l+9*x*z*rr+4*x*z*l^2+7*x*z*l+9*x*z+2*x*rr^3+2*x*rr^2*l+6*x*rr^2+2*x*rr*l^2+4*x*rr*l+9*x*rr+2*x*l^3+6*x*l^2+4*x*l+2*x+2*v^3*z+2*v^2*z^2+2*v^2*z*rr+5*v^2*z+2*v^2*rr^2+3*v^2*rr+2*v^2*l^2+2*v^2*l+2*v*z^2*rr+2*v*z^2*l+4*v*z^2+4*v*z*rr^2+7*v*z*rr+4*v*z*l^2+3*v*z*l+7*v*z+2*v*rr^2+3*v*rr+2*v*l^2+2*v*l+2*z^2*rr*l+z^2*rr+3*z^2*l+z^2+2*z*rr^3+2*z*rr^2*l+6*z*rr^2+2*z*rr*l^2+4*z*rr*l+8*z*rr+2*z*l^3+6*z*l^2+3*z*l+5*z+2*rr^4+5*rr^3+4*rr^2*l^2+3*rr^2*l+7*rr^2+5*rr*l^2+3*rr*l+5*rr+2*l^4+3*l^3+5*l^2+3*l)*h8
theorem u2Negc180_zero (x v z rr l:R):(u2Negc180 x v z rr l)=(4*x^2+4*v^2+4*v+4*z^2+4*rr^2+4*rr+4*l^2+4*l+1):=by
 unfold u2Negc180
 rw [u2Negc141_zero h8 x v z rr l,u2Negc143_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+4*x^2*z+2*x^2*l^2+4*x^2*l+x^2+2*x*v^2*z+2*x*v^2*l+3*x*v^2+4*x*v*z^2+4*x*v*z*l+6*x*v*z+2*x*v*l+3*x*v+4*x*z^2*l+4*x*z^2+2*x*z*rr^2+2*x*z*rr+8*x*z*l^2+14*x*z*l+4*x*z+2*x*rr^2*l+3*x*rr^2+2*x*rr*l+3*x*rr+4*x*l^3+10*x*l^2+7*x*l+x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+5*v^2*z+2*v^2*l^2+3*v^2*l+4*v*z^2*l+4*v*z^2+2*v*z*rr^2+2*v*z*rr+4*v*z*l^2+8*v*z*l+4*v*z+2*v*l^2+3*v*l+2*z^2*l^2+4*z^2*l+z^2+2*z*rr^2*l+3*z*rr^2+2*z*rr*l+3*z*rr+4*z*l^3+10*z*l^2+7*z*l+z+2*rr^2*l^2+3*rr^2*l+2*rr*l^2+3*rr*l+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Negc181_zero (x v z rr l:R):(u2Negc181 x v z rr l)=(4*v^2+4*v+4*z^2+4*rr*l+2*rr+2*l+1):=by
 unfold u2Negc181
 rw [u2Negc180_zero h8 x v z rr l,u2Negc138_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^2*v^2+2*x^2*v+2*x^2*z^2+4*x^2*rr^2+2*x^2*rr*l+5*x^2*rr+4*x^2*l^2+5*x^2*l+x^2+2*v^2*rr^2+2*v^2*rr*l+3*v^2*rr+2*v^2*l^2+3*v^2*l+2*v*rr^2+2*v*rr*l+3*v*rr+2*v*l^2+3*v*l+2*z^2*rr^2+2*z^2*rr*l+3*z^2*rr+2*z^2*l^2+3*z^2*l+2*rr^4+2*rr^3*l+5*rr^3+4*rr^2*l^2+7*rr^2*l+4*rr^2+2*rr*l^3+7*rr*l^2+6*rr*l+rr+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Negc182_zero (x v z rr l:R):(u2Negc182 x v z rr l)=(4*x+4*z):=by
 unfold u2Negc182
 rw [u2Negc179_zero h8 x v z rr l,u2Negc181_zero h8 x v z rr l] <;> linear_combination (v^2+v+z^2+rr*l+rr+l+1)*h8
theorem u2Negc183_zero (x v z rr l:R):(u2Negc183 x v z rr l)=(4*x^2+4*x*z+4*x*rr+6*x+4*v^2+4*v*z+4*v+4*z*rr+2*z+2*rr+4*l^2+4*l+1):=by
 unfold u2Negc183
 rw [u2Negc142_zero h8 x v z rr l,u2Negc143_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+3*x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+5*x^2*l+x^2+2*x*v^2+2*x*v*z+2*x*v+2*x*z*rr^2+2*x*z*rr*l+3*x*z*rr+2*x*z*l^2+5*x*z*l+x*z+2*x*rr^2*l+3*x*rr^2+2*x*rr*l^2+4*x*rr*l+3*x*rr+2*x*l^3+6*x*l^2+5*x*l+2*v^2*rr^2+2*v^2*rr*l+3*v^2*rr+2*v^2*l^2+3*v^2*l+2*v*z*rr^2+2*v*z*rr*l+3*v*z*rr+2*v*z*l^2+3*v*z*l+2*v*rr^2+2*v*rr*l+3*v*rr+2*v*l^2+3*v*l+2*z*rr^2*l+z*rr^2+2*z*rr*l^2+4*z*rr*l+z*rr+2*z*l^3+4*z*l^2+2*z*l+2*rr^4+2*rr^3*l+5*rr^3+4*rr^2*l^2+8*rr^2*l+4*rr^2+2*rr*l^3+8*rr*l^2+8*rr*l+rr+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Negc184_zero (x v z rr l:R):(u2Negc184 x v z rr l)=(4*x+4*v^2+4*v+4*z^2+4*z+4*rr*l+6*rr+6*l+7):=by
 unfold u2Negc184
 rw [u2Negc183_zero h8 x v z rr l,u2Negc137_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*rr+4*x^2*z*l+7*x^2*z+2*x^2*rr*l+x^2*rr+2*x^2*l^2+4*x^2*l+5*x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z^2+2*x*v*z*rr+2*x*v*z*l+6*x*v*z+2*x*v*l+x*v+2*x*z^2*rr+2*x*z^2*l+4*x*z^2+4*x*z*rr*l+5*x*z*rr+4*x*z*l^2+7*x*z*l+9*x*z+2*x*rr*l^2+2*x*rr*l+4*x*rr+2*x*l^3+6*x*l^2+3*x*l+5*x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+5*v^2*z+2*v^2*l^2+v^2*l+3*v^2+2*v*z^2*rr+2*v*z^2*l+4*v*z^2+v*z*rr+4*v*z*l^2+5*v*z*l+7*v*z+2*v*l^2+v*l+3*v+2*z^2*rr*l+3*z^2*rr+z^2*l+z^2+2*z*rr*l^2+2*z*rr*l+5*z*rr+2*z*l^3+6*z*l^2+4*z*l+2*z+rr*l^2+rr+2*l^4+3*l^3+5*l^2+3*l)*h8
theorem u2Negc185_zero (x v z rr l:R):(u2Negc185 x v z rr l)=(4*v^2+4*v+4*z^2+4*rr*l+6*rr+6*l+7):=by
 unfold u2Negc185
 rw [u2Negc182_zero h8 x v z rr l,u2Negc184_zero h8 x v z rr l] <;> linear_combination (x+z)*h8
theorem u2Negc186_zero (x v z rr l:R):(u2Negc186 x v z rr l)=(4*x^2+4*x*l+6*x):=by
 unfold u2Negc186
 rw [u2Negc177_zero h8 x v z rr l,u2Negc185_zero h8 x v z rr l] <;> linear_combination (2*x^2*v^2+2*x^2*v+2*x^2*z^2+2*x^2*rr*l+3*x^2*rr+3*x^2*l+3*x^2+2*x*v^2*rr+x*v^2+2*x*v*rr+x*v+2*x*z^2*rr+x*z^2+2*x*rr^2*l+3*x*rr^2+4*x*rr*l+5*x*rr+x*l+x)*h8
theorem u2Negc187_zero (x v z rr l:R):(u2Negc187 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Negc187
 rw [u2Negc186_zero h8 x v z rr l] <;> linear_combination (-x^2-x*l-x)*h8
theorem u2Negc188_zero (x v z rr l:R):(u2Negc188 x v z rr l)=(4*x*z+4*x*l+2*x+4*v*z+4*z^2+4*z*l+2*z+6*l+7):=by
 unfold u2Negc188
 rw [u2Negc176_zero h8 x v z rr l,u2Negc187_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Negc189_zero (x v z rr l:R):(u2Negc189 x v z rr l)=(4*x*z+4*x*l+6*x+4*v*z+4*z^2+4*z*l+6*z+2*l+5):=by
 unfold u2Negc189
 rw [u2Negc188_zero h8 x v z rr l] <;> linear_combination (x*z+x*l+v*z+z^2+z*l+2*l+2)*h8
theorem u2Negc190_zero (x v z rr l:R):(u2Negc190 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z^2+4*z*rr+4*z*l+2*z+4*rr*l+6*rr+6*l+7):=by
 unfold u2Negc190
 rw [u2Negc79_zero h8 x v z rr l,u2Negc189_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*l+5*x^2*z+3*x^2*l+5*x^2+2*x*v^2*z+2*x*v^2*l+3*x*v^2+4*x*v*z+2*x*v*l+3*x*v+2*x*z^2+3*x*z*rr+2*x*z*l+4*x*z+3*x*rr*l+4*x*rr+2*x*l+4*x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+5*v^2*z+v^2*l+2*v^2+2*v*z^2+3*v*z*rr+2*v*z*l+4*v*z+v*l+2*v+3*z^2*rr+z^2+3*z*rr*l+4*z*rr+z*l+2*z+rr*l+3*rr+1)*h8
theorem u2Negc191_zero (x v z rr l:R):(u2Negc191 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+2*x+4*v^2+4*v*z+4*v+4*z^2+4*z*rr+4*z*l+6*z+4*rr*l+2*rr+2*l+1):=by
 unfold u2Negc191
 rw [u2Negc190_zero h8 x v z rr l] <;> linear_combination (-x^2-x*z-x*rr-x*l-x-v^2-v*z-v-z^2-z*rr-z*l-z-rr*l-rr-l-1)*h8
theorem u2Negc192_zero (x v z rr l:R):(u2Negc192 x v z rr l)=(4):=by
 unfold u2Negc192
 rw [u2Negc163_zero h8 x v z rr l,u2Negc191_zero h8 x v z rr l] <;> linear_combination (x^2+x*z+x*rr+x*l+x+v^2+v*z+v+z^2+z*rr+z*l+z+rr*l+rr+l)*h8
theorem u2Negc193_zero (x v z rr l:R):(u2Negc193 x v z rr l)=(4*x^2+4*x+4*z^2+4*z+4*l^2+4*l+1):=by
 unfold u2Negc193
 rw [u2Negc137_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+2*x^2*z+2*x^2*l^2+2*x^2*l+4*x*v*z^2+4*x*v*z*l+2*x*v*z+4*x*z^2*l+6*x*z^2+8*x*z*l^2+10*x*z*l+10*x*z+4*x*l^3+4*x*l^2+8*x*l+3*x+2*v^2*z^2+4*v*z^2*l+6*v*z^2+4*v*z*l^2+2*v*z*l+7*v*z+2*z^2*l^2+6*z^2*l+4*z^2+4*z*l^3+8*z*l^2+10*z*l+10*z+2*l^4+2*l^3+7*l^2+3*l+6)*h8
theorem u2Negc194_zero (x v z rr l:R):(u2Negc194 x v z rr l)=(4*x^2+4*x*z+4*x*l+2*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Negc194
 rw [u2Negc193_zero h8 x v z rr l,u2Negc141_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v*z+2*x^2*z*l+5*x^2*z+2*x^2*l^2+5*x^2*l+3*x^2+2*x*v*z+2*x*z^3+2*x*z^2*l+5*x*z^2+2*x*z*l^2+6*x*z*l+6*x*z+2*x*l^3+7*x*l^2+6*x*l+x+2*v*z^3+2*v*z^2+2*v*z*l^2+2*v*z*l+2*z^3*l+3*z^3+2*z^2*l^2+5*z^2*l+3*z^2+2*z*l^3+7*z*l^2+6*z*l+z+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Negc195_zero (x v z rr l:R):(u2Negc195 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Negc195
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (x^3+x^2*rr+x*v^2+x*v+x*rr^2+x*rr)*h8
theorem u2Negc196_zero (x v z rr l:R):(u2Negc196 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Negc196
 rw [u2Negc195_zero h8 x v z rr l,u2Negc138_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+x^3+2*x^2*rr^2+2*x^2*rr*l+3*x^2*rr+2*x^2*l^2+3*x^2*l+2*x*rr^3+2*x*rr^2*l+4*x*rr^2+2*x*rr*l^2+4*x*rr*l+2*x*rr+x*l^2+x*l)*h8
theorem u2Negc197_zero (x v z rr l:R):(u2Negc197 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Negc197
 rw [u2Negc196_zero h8 x v z rr l,u2Negc138_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*l+x^3+2*x^2*rr^2+2*x^2*rr*l+3*x^2*rr+2*x^2*l^2+3*x^2*l+2*x*rr^2*l+x*rr^2+2*x*rr*l^2+4*x*rr*l+x*rr+2*x*l^3+4*x*l^2+2*x*l)*h8
theorem u2Negc198_zero (x v z rr l:R):(u2Negc198 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Negc198
 rw [u2Negc197_zero h8 x v z rr l,u2Negc142_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+3*x^3+2*x^2*rr^2+2*x^2*rr*l+5*x^2*rr+2*x^2*l^2+3*x^2*l+x^2+2*x*rr^3+2*x*rr^2*l+4*x*rr^2+2*x*rr*l^2+4*x*rr*l+2*x*rr+x*l^2+x*l)*h8
theorem u2Negc199_zero (x v z rr l:R):(u2Negc199 x v z rr l)=(4*x*z+4*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Negc199
 rw [u2Negc194_zero h8 x v z rr l,u2Negc198_zero h8 x v z rr l] <;> linear_combination (x^2+x*l)*h8
theorem u2Negc200_zero (x v z rr l:R):(u2Negc200 x v z rr l)=(4*x):=by
 unfold u2Negc200
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*rr+x^2+2*x*v^2+2*x*v+2*x*rr^2+3*x*rr)*h8
theorem u2Negc201_zero (x v z rr l:R):(u2Negc201 x v z rr l)=(4*x^2):=by
 unfold u2Negc201
 rw [u2Negc200_zero h8 x v z rr l,u2Negc112_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+x^3+2*x^2*v^2+2*x^2*v+2*x^2*rr^2+3*x^2*rr)*h8
theorem u2Negc202_zero (x v z rr l:R):(u2Negc202 x v z rr l)=(4*x^2):=by
 unfold u2Negc202
 rw [u2Negc201_zero h8 x v z rr l,u2Negc139_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+x^2*l+3*x^2)*h8
theorem u2Negc203_zero (x v z rr l:R):(u2Negc203 x v z rr l)=(4*x^2):=by
 unfold u2Negc203
 rw [u2Negc202_zero h8 x v z rr l,u2Negc139_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+x^2*l+3*x^2)*h8
theorem u2Negc204_zero (x v z rr l:R):(u2Negc204 x v z rr l)=(4*x^2):=by
 unfold u2Negc204
 rw [u2Negc203_zero h8 x v z rr l,u2Negc143_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+3*x^2*l)*h8
theorem u2Negc205_zero (x v z rr l:R):(u2Negc205 x v z rr l)=(4*x^2+4*x*z+4*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Negc205
 rw [u2Negc199_zero h8 x v z rr l,u2Negc204_zero h8 x v z rr l] <;> ring
theorem u2Negc206_zero (x v z rr l:R):(u2Negc206 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Negc206
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (x^3+x^2*rr+x*v^2+x*v+x*rr^2+x*rr)*h8
theorem u2Negc207_zero (x v z rr l:R):(u2Negc207 x v z rr l)=(4*x^2+4*x*z+4*x*rr+2*x+4*v*z+4*z*rr+6*z+4*rr^2+2*rr+4*l^2+4*l+7):=by
 unfold u2Negc207
 rw [u2Negc137_zero h8 x v z rr l,u2Negc138_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*l+3*x^2*z+2*x^2*l^2+x^2*l+3*x^2+2*x*z*rr^2+2*x*z*rr*l+3*x*z*rr+2*x*z*l^2+3*x*z*l+2*x*rr^2*l+x*rr^2+2*x*rr*l^2+4*x*rr*l+x*rr+2*x*l^3+4*x*l^2+2*x*l+2*v*z*rr^2+2*v*z*rr*l+3*v*z*rr+2*v*z*l^2+3*v*z*l+2*z*rr^2*l+3*z*rr^2+2*z*rr*l^2+6*z*rr*l+4*z*rr+2*z*l^3+6*z*l^2+5*z*l+2*rr^2*l^2+rr^2*l+3*rr^2+2*rr*l^3+4*rr*l^2+5*rr*l+5*rr+2*l^4+4*l^3+5*l^2+5*l)*h8
theorem u2Negc208_zero (x v z rr l:R):(u2Negc208 x v z rr l)=(4*v^2+4*v+4*z^2+4*z+4*rr*l+6*rr+6*l+7):=by
 unfold u2Negc208
 rw [u2Negc207_zero h8 x v z rr l,u2Negc143_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z^2+2*x^2*z*rr+4*x^2*z*l+3*x^2*z+2*x^2*rr^2+2*x^2*rr*l+3*x^2*rr+2*x^2*l^2+4*x^2*l+x^2+2*x*v^2*z+2*x*v^2*rr+x*v^2+4*x*v*z^2+2*x*v*z*rr+2*x*v*z*l+4*x*v*z+2*x*v*rr+x*v+2*x*z^2*rr+2*x*z^2*l+4*x*z^2+4*x*z*rr^2+4*x*z*rr*l+5*x*z*rr+4*x*z*l^2+9*x*z*l+6*x*z+2*x*rr^3+2*x*rr^2*l+4*x*rr^2+2*x*rr*l^2+4*x*rr*l+2*x*rr+2*x*l^3+4*x*l^2+6*x*l+2*x+2*v^3*z+2*v^2*z^2+2*v^2*z*rr+5*v^2*z+2*v^2*rr^2+v^2*rr+2*v^2*l^2+2*v^2*l+3*v^2+2*v*z^2*rr+2*v*z^2*l+4*v*z^2+4*v*z*rr^2+5*v*z*rr+4*v*z*l^2+5*v*z*l+7*v*z+2*v*rr^2+v*rr+2*v*l^2+2*v*l+3*v+2*z^2*rr*l+z^2*rr+3*z^2*l+z^2+2*z*rr^3+2*z*rr^2*l+6*z*rr^2+2*z*rr*l^2+4*z*rr*l+4*z*rr+2*z*l^3+6*z*l^2+9*z*l+2*z+2*rr^4+3*rr^3+4*rr^2*l^2+5*rr^2*l+5*rr^2+3*rr*l^2+3*rr*l+3*rr+2*l^4+5*l^3+7*l^2+5*l)*h8
theorem u2Negc209_zero (x v z rr l:R):(u2Negc209 x v z rr l)=(4*x^2+4*v^2+4*v+4*z^2+4*rr^2+4*rr+4*l^2+4*l+1):=by
 unfold u2Negc209
 rw [u2Negc137_zero h8 x v z rr l,u2Negc139_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+4*x^2*z+2*x^2*l^2+4*x^2*l+x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z^2+4*x*v*z*l+6*x*v*z+2*x*v*l+x*v+4*x*z^2*l+4*x*z^2+2*x*z*rr^2+2*x*z*rr+8*x*z*l^2+10*x*z*l+12*x*z+2*x*rr^2*l+x*rr^2+2*x*rr*l+x*rr+4*x*l^3+6*x*l^2+9*x*l+7*x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+5*v^2*z+2*v^2*l^2+v^2*l+3*v^2+4*v*z^2*l+4*v*z^2+2*v*z*rr^2+2*v*z*rr+4*v*z*l^2+4*v*z*l+10*v*z+2*v*l^2+v*l+3*v+2*z^2*l^2+4*z^2*l+z^2+2*z*rr^2*l+3*z*rr^2+2*z*rr*l+3*z*rr+4*z*l^3+6*z*l^2+9*z*l+7*z+2*rr^2*l^2+rr^2*l+3*rr^2+2*rr*l^2+rr*l+3*rr+2*l^4+2*l^3+7*l^2+3*l+6)*h8
theorem u2Negc210_zero (x v z rr l:R):(u2Negc210 x v z rr l)=(4*x+4*v^2+4*v+4*z^2+4*rr*l+2*rr+2*l+1):=by
 unfold u2Negc210
 rw [u2Negc209_zero h8 x v z rr l,u2Negc142_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3+2*x^2*v^2+2*x^2*v+2*x^2*z^2+4*x^2*rr^2+2*x^2*rr*l+5*x^2*rr+4*x^2*l^2+5*x^2*l+x^2+2*x*v^2+2*x*v+2*x*z^2+2*x*rr^2+2*x*rr+2*x*l^2+2*x*l+2*v^2*rr^2+2*v^2*rr*l+3*v^2*rr+2*v^2*l^2+3*v^2*l+2*v*rr^2+2*v*rr*l+3*v*rr+2*v*l^2+3*v*l+2*z^2*rr^2+2*z^2*rr*l+3*z^2*rr+2*z^2*l^2+3*z^2*l+2*rr^4+2*rr^3*l+5*rr^3+4*rr^2*l^2+7*rr^2*l+4*rr^2+2*rr*l^3+7*rr*l^2+6*rr*l+rr+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Negc211_zero (x v z rr l:R):(u2Negc211 x v z rr l)=(4*x+4*z):=by
 unfold u2Negc211
 rw [u2Negc208_zero h8 x v z rr l,u2Negc210_zero h8 x v z rr l] <;> linear_combination (v^2+v+z^2+rr*l+rr+l+1)*h8
theorem u2Negc212_zero (x v z rr l:R):(u2Negc212 x v z rr l)=(4*x^2+4*x*z+4*x*rr+6*x+4*v^2+4*v*z+4*v+4*z*rr+2*z+6*rr+4*l^2+4*l+7):=by
 unfold u2Negc212
 rw [u2Negc138_zero h8 x v z rr l,u2Negc139_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+x^2*l+3*x^2+2*x*z*rr^2+2*x*z*rr*l+3*x*z*rr+2*x*z*l^2+3*x*z*l+2*x*rr^2*l+3*x*rr^2+2*x*rr*l^2+6*x*rr*l+4*x*rr+2*x*l^3+6*x*l^2+5*x*l+2*v^2*rr^2+2*v^2*rr*l+3*v^2*rr+2*v^2*l^2+3*v^2*l+2*v*z*rr^2+2*v*z*rr*l+3*v*z*rr+2*v*z*l^2+3*v*z*l+2*v*rr^2+2*v*rr*l+3*v*rr+2*v*l^2+3*v*l+2*z*rr^2*l+z*rr^2+2*z*rr*l^2+4*z*rr*l+z*rr+2*z*l^3+4*z*l^2+2*z*l+2*rr^4+2*rr^3*l+5*rr^3+4*rr^2*l^2+6*rr^2*l+7*rr^2+2*rr*l^3+6*rr*l^2+8*rr*l+5*rr+2*l^4+4*l^3+5*l^2+5*l)*h8
theorem u2Negc213_zero (x v z rr l:R):(u2Negc213 x v z rr l)=(4*v^2+4*v+4*z^2+4*z+4*rr*l+6*rr+6*l+7):=by
 unfold u2Negc213
 rw [u2Negc212_zero h8 x v z rr l,u2Negc141_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*rr+4*x^2*z*l+9*x^2*z+2*x^2*rr*l+3*x^2*rr+2*x^2*l^2+6*x^2*l+5*x^2+2*x*v^2*z+2*x*v^2*l+3*x*v^2+4*x*v*z^2+2*x*v*z*rr+2*x*v*z*l+8*x*v*z+2*x*v*l+3*x*v+2*x*z^2*rr+2*x*z^2*l+4*x*z^2+4*x*z*rr*l+9*x*z*rr+4*x*z*l^2+9*x*z*l+10*x*z+2*x*rr*l^2+6*x*rr*l+5*x*rr+2*x*l^3+8*x*l^2+11*x*l+6*x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+5*v^2*z+2*v^2*l^2+3*v^2*l+2*v*z^2*rr+2*v*z^2*l+4*v*z^2+3*v*z*rr+4*v*z*l^2+7*v*z*l+7*v*z+2*v*l^2+3*v*l+2*z^2*rr*l+3*z^2*rr+z^2*l+z^2+2*z*rr*l^2+6*z*rr*l+5*z*rr+2*z*l^3+6*z*l^2+8*z*l+5*z+3*rr*l^2+4*rr*l+2*l^4+5*l^3+7*l^2+5*l)*h8
theorem u2Negc214_zero (x v z rr l:R):(u2Negc214 x v z rr l)=(4*x+4*v^2+4*v+4*z^2+4*rr*l+6*rr+6*l+7):=by
 unfold u2Negc214
 rw [u2Negc211_zero h8 x v z rr l,u2Negc213_zero h8 x v z rr l] <;> linear_combination (z)*h8
theorem u2Negc215_zero (x v z rr l:R):(u2Negc215 x v z rr l)=(4*x^2+4*x*l+6*x):=by
 unfold u2Negc215
 rw [u2Negc206_zero h8 x v z rr l,u2Negc214_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*v^2+2*x^2*v+2*x^2*z^2+2*x^2*rr*l+5*x^2*rr+3*x^2*l+4*x^2+2*x*v^2*rr+x*v^2+2*x*v*rr+x*v+2*x*z^2*rr+x*z^2+2*x*rr^2*l+3*x*rr^2+4*x*rr*l+5*x*rr+x*l+x)*h8
theorem u2Negc216_zero (x v z rr l:R):(u2Negc216 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Negc216
 rw [u2Negc215_zero h8 x v z rr l] <;> linear_combination (-x^2-x*l-x)*h8
theorem u2Negc217_zero (x v z rr l:R):(u2Negc217 x v z rr l)=(4*x*z+4*x*l+6*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Negc217
 rw [u2Negc205_zero h8 x v z rr l,u2Negc216_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Negc218_zero (x v z rr l:R):(u2Negc218 x v z rr l)=(4*x*z+4*x*l+2*x+4*v*z+4*z^2+4*z*l+6*z+6*l+3):=by
 unfold u2Negc218
 rw [u2Negc217_zero h8 x v z rr l] <;> linear_combination (x*z+x*l+2*x+v*z+z^2+z*l)*h8
theorem u2Negc219_zero (x v z rr l:R):(u2Negc219 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z^2+4*z*rr+4*z*l+6*z+4*rr*l+6*rr+6*l+7):=by
 unfold u2Negc219
 rw [u2Negc80_zero h8 x v z rr l,u2Negc218_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*l+5*x^2*z+5*x^2*l+2*x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z+2*x*v*l+x*v+2*x*z^2+x*z*rr+2*x*z*l+5*x*z+x*rr*l+5*x*l+2*x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+5*v^2*z+3*v^2*l+v^2+2*v*z^2+v*z*rr+2*v*z*l+5*v*z+3*v*l+v+z^2*rr+2*z^2+z*rr*l+z*rr+2*z*l+3*z+rr*l+3*l+1)*h8
theorem u2Negc220_zero (x v z rr l:R):(u2Negc220 x v z rr l)=(4*x^2+4*x+4*z^2+4*z+4*l^2+4*l+1):=by
 unfold u2Negc220
 rw [u2Negc141_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+6*x^2*z+2*x^2*l^2+6*x^2*l+4*x^2+4*x*v*z^2+4*x*v*z*l+6*x*v*z+4*x*z^2*l+6*x*z^2+8*x*z*l^2+18*x*z*l+10*x*z+4*x*l^3+12*x*l^2+10*x*l+x+2*v^2*z^2+4*v*z^2*l+6*v*z^2+4*v*z*l^2+6*v*z*l+v*z+2*z^2*l^2+6*z^2*l+4*z^2+4*z*l^3+12*z*l^2+10*z*l+z+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Negc221_zero (x v z rr l:R):(u2Negc221 x v z rr l)=(4*x^2+4*x*z+4*x*l+2*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Negc221
 rw [u2Negc220_zero h8 x v z rr l,u2Negc141_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v*z+2*x^2*z*l+5*x^2*z+2*x^2*l^2+5*x^2*l+3*x^2+2*x*v*z+2*x*z^3+2*x*z^2*l+5*x*z^2+2*x*z*l^2+6*x*z*l+6*x*z+2*x*l^3+7*x*l^2+6*x*l+x+2*v*z^3+2*v*z^2+2*v*z*l^2+2*v*z*l+2*z^3*l+3*z^3+2*z^2*l^2+5*z^2*l+3*z^2+2*z*l^3+7*z*l^2+6*z*l+z+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Negc222_zero (x v z rr l:R):(u2Negc222 x v z rr l)=(4*x^2+4*x*rr+2*x):=by
 unfold u2Negc222
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (x^3+x^2*rr+x*v^2+x*v+x*rr^2+x*rr)*h8
theorem u2Negc223_zero (x v z rr l:R):(u2Negc223 x v z rr l)=(4*rr^2+4*rr+4*l^2+4*l+1):=by
 unfold u2Negc223
 rw [u2Negc142_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+4*x^2*rr^2+4*x^2*rr*l+6*x^2*rr+4*x^2*l^2+6*x^2*l+3*x^2+4*x*rr^2+4*x*rr*l+6*x*rr+4*x*l^2+6*x*l+x+2*rr^4+4*rr^3*l+6*rr^3+6*rr^2*l^2+12*rr^2*l+5*rr^2+4*rr*l^3+12*rr*l^2+10*rr*l+rr+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Negc224_zero (x v z rr l:R):(u2Negc224 x v z rr l)=(4*x^2+4*x+4*rr*l+2*rr+2*l+1):=by
 unfold u2Negc224
 rw [u2Negc223_zero h8 x v z rr l,u2Negc142_zero h8 x v z rr l] <;> linear_combination (2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+2*x^2*l+2*x*rr^2+2*x*rr+2*x*l^2+2*x*l+2*rr^4+2*rr^3*l+5*rr^3+4*rr^2*l^2+7*rr^2*l+4*rr^2+2*rr*l^3+7*rr*l^2+6*rr*l+rr+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Negc225_zero (x v z rr l:R):(u2Negc225 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Negc225
 rw [u2Negc222_zero h8 x v z rr l,u2Negc224_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+3*x^3+2*x^2*rr*l+3*x^2*rr+x^2*l+x^2+2*x*rr^2*l+x*rr^2+2*x*rr*l+x*rr)*h8
theorem u2Negc226_zero (x v z rr l:R):(u2Negc226 x v z rr l)=(4*x*z+4*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Negc226
 rw [u2Negc221_zero h8 x v z rr l,u2Negc225_zero h8 x v z rr l] <;> linear_combination (x^2+x*l)*h8
theorem u2Negc227_zero (x v z rr l:R):(u2Negc227 x v z rr l)=(4*x):=by
 unfold u2Negc227
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*rr+x^2+2*x*v^2+2*x*v+2*x*rr^2+3*x*rr)*h8
theorem u2Negc228_zero (x v z rr l:R):(u2Negc228 x v z rr l)=(4*x^2):=by
 unfold u2Negc228
 rw [u2Negc227_zero h8 x v z rr l,u2Negc112_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*rr+x^3+2*x^2*v^2+2*x^2*v+2*x^2*rr^2+3*x^2*rr)*h8
theorem u2Negc229_zero (x v z rr l:R):(u2Negc229 x v z rr l)=(4*x^2+4*x+4*z^2+4*z+4*l^2+4*l+1):=by
 unfold u2Negc229
 rw [u2Negc143_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x^2*z*l+2*x^2*z+2*x^2*l^2+2*x^2*l+4*x*v^2*z+4*x*v^2*l+2*x*v^2+4*x*v*z^2+4*x*v*z*l+6*x*v*z+4*x*v*l+2*x*v+4*x*z^2*l+2*x*z^2+4*x*z*rr^2+4*x*z*rr+8*x*z*l^2+10*x*z*l+2*x*z+4*x*rr^2*l+2*x*rr^2+4*x*rr*l+2*x*rr+4*x*l^3+8*x*l^2+4*x*l+2*v^4+4*v^3*z+4*v^3+2*v^2*z^2+4*v^2*z*l+6*v^2*z+4*v^2*rr^2+4*v^2*rr+4*v^2*l^2+6*v^2*l+3*v^2+4*v*z^2*l+2*v*z^2+4*v*z*rr^2+4*v*z*rr+4*v*z*l^2+10*v*z*l+3*v*z+4*v*rr^2+4*v*rr+4*v*l^2+6*v*l+v+2*z^2*l^2+2*z^2*l+4*z*rr^2*l+2*z*rr^2+4*z*rr*l+2*z*rr+4*z*l^3+8*z*l^2+4*z*l+2*rr^4+4*rr^3+4*rr^2*l^2+6*rr^2*l+3*rr^2+4*rr*l^2+6*rr*l+rr+2*l^4+6*l^3+5*l^2+l)*h8
theorem u2Negc230_zero (x v z rr l:R):(u2Negc230 x v z rr l)=(4*x^2+4*x*z+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z^2+4*z*l+6*z+4*rr^2+4*rr+2*l+1):=by
 unfold u2Negc230
 rw [u2Negc229_zero h8 x v z rr l,u2Negc143_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z*l+3*x^2*z+2*x^2*rr^2+2*x^2*rr+2*x^2*l^2+5*x^2*l+x^2+2*x*v^2+2*x*v*z+2*x*v+2*x*z^3+2*x*z^2*l+3*x*z^2+2*x*z*l^2+6*x*z*l+2*x*z+2*x*rr^2+2*x*rr+2*x*l^3+5*x*l^2+4*x*l+2*v^2*z^2+2*v^2*z+2*v^2*l^2+2*v^2*l+2*v*z^3+4*v*z^2+2*v*z*l^2+2*v*z*l+2*v*z+2*v*l^2+2*v*l+2*z^3*l+z^3+2*z^2*rr^2+2*z^2*rr+2*z^2*l^2+5*z^2*l+z^2+2*z*rr^2+2*z*rr+2*z*l^3+5*z*l^2+4*z*l+2*rr^2*l^2+2*rr^2*l+2*rr*l^2+2*rr*l+2*l^4+5*l^3+4*l^2+l)*h8
theorem u2Negc231_zero (x v z rr l:R):(u2Negc231 x v z rr l)=(4*x^2):=by
 unfold u2Negc231
 rw [u2Negc228_zero h8 x v z rr l,u2Negc230_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3*z+2*x^3*l+3*x^3+2*x^2*v^2+2*x^2*v*z+2*x^2*v+2*x^2*z^2+2*x^2*z*l+3*x^2*z+2*x^2*rr^2+2*x^2*rr+x^2*l)*h8
theorem u2Negc232_zero (x v z rr l:R):(u2Negc232 x v z rr l)=(4*x^2+4*x*z+4*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Negc232
 rw [u2Negc226_zero h8 x v z rr l,u2Negc231_zero h8 x v z rr l] <;> ring
theorem u2Negc233_zero (x v z rr l:R):(u2Negc233 x v z rr l)=(4*x^2+4*x*rr+6*x):=by
 unfold u2Negc233
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (3*x^3+3*x^2*rr+x^2+3*x*v^2+3*x*v+3*x*rr^2+4*x*rr)*h8
theorem u2Negc234_zero (x v z rr l:R):(u2Negc234 x v z rr l)=(4*x*z+4*x*rr+4*x*l+6*x):=by
 unfold u2Negc234
 rw [u2Negc233_zero h8 x v z rr l,u2Negc141_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v*z+2*x^2*z*rr+2*x^2*z*l+6*x^2*z+2*x^2*rr*l+3*x^2*rr+2*x^2*l^2+6*x^2*l+5*x^2+2*x*v*z*rr+3*x*v*z+2*x*z*rr*l+3*x*z*rr+3*x*z*l+4*x*z+2*x*rr*l^2+3*x*rr*l+3*x*l^2+4*x*l)*h8
theorem u2Negc235_zero (x v z rr l:R):(u2Negc235 x v z rr l)=(4*x*z+6*x):=by
 unfold u2Negc235
 rw [u2Negc234_zero h8 x v z rr l,u2Negc142_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*rr+2*x^3*l+3*x^3+2*x^2*z+2*x^2*rr+2*x^2*l+3*x^2+2*x*z*rr^2+2*x*z*rr*l+3*x*z*rr+2*x*z*l^2+3*x*z*l+2*x*rr^3+4*x*rr^2*l+6*x*rr^2+4*x*rr*l^2+9*x*rr*l+5*x*rr+2*x*l^3+6*x*l^2+5*x*l)*h8
theorem u2Negc236_zero (x v z rr l:R):(u2Negc236 x v z rr l)=(4*x^2+4*x*l+6*x):=by
 unfold u2Negc236
 rw [u2Negc235_zero h8 x v z rr l,u2Negc143_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+2*x^2*z*l+4*x^2*z+3*x^2*l+x^2+2*x*v^2*z+3*x*v^2+2*x*v*z^2+5*x*v*z+3*x*v+2*x*z^2*l+x*z^2+2*x*z*rr^2+2*x*z*rr+2*x*z*l^2+6*x*z*l+2*x*z+3*x*rr^2+3*x*rr+3*x*l^2+4*x*l)*h8
theorem u2Negc237_zero (x v z rr l:R):(u2Negc237 x v z rr l)=(4*x^2+4*x*l+2*x):=by
 unfold u2Negc237
 rw [u2Negc236_zero h8 x v z rr l] <;> linear_combination (-x^2-x*l-x)*h8
theorem u2Negc238_zero (x v z rr l:R):(u2Negc238 x v z rr l)=(4*x*z+4*x*l+6*x+4*v*z+4*z^2+4*z*l+2*z+2*l+1):=by
 unfold u2Negc238
 rw [u2Negc232_zero h8 x v z rr l,u2Negc237_zero h8 x v z rr l] <;> linear_combination (x^2)*h8
theorem u2Negc239_zero (x v z rr l:R):(u2Negc239 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z^2+4*z*rr+4*z*l+6*z+4*rr*l+6*rr+6*l+3):=by
 unfold u2Negc239
 rw [u2Negc79_zero h8 x v z rr l,u2Negc238_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*l+3*x^2*z+3*x^2*l+3*x^2+2*x*v^2*z+2*x*v^2*l+3*x*v^2+4*x*v*z+2*x*v*l+3*x*v+2*x*z^2+3*x*z*rr+2*x*z*l+2*x*z+3*x*rr*l+4*x*rr+2*x*l+2*x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+3*v^2*z+v^2*l+2*v*z^2+3*v*z*rr+2*v*z*l+2*v*z+v*l+3*z^2*rr+z^2+3*z*rr*l+z*rr+z*l+rr*l)*h8
theorem u2Negc240_zero (x v z rr l:R):(u2Negc240 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+2*x+4*v^2+4*v*z+4*v+4*z^2+4*z*rr+4*z*l+2*z+4*rr*l+2*rr+2*l+5):=by
 unfold u2Negc240
 rw [u2Negc239_zero h8 x v z rr l] <;> linear_combination (-x^2-x*z-x*rr-x*l-x-v^2-v*z-v-z^2-z*rr-z*l-z-rr*l-rr-l-1)*h8
theorem u2Negc241_zero (x v z rr l:R):(u2Negc241 x v z rr l)=(4):=by
 unfold u2Negc241
 rw [u2Negc219_zero h8 x v z rr l,u2Negc240_zero h8 x v z rr l] <;> linear_combination (x^2+x*z+x*rr+x*l+x+v^2+v*z+v+z^2+z*rr+z*l+z+rr*l+rr+l+1)*h8
theorem u2Negc242_zero (x v z rr l:R):(u2Negc242 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z*rr+4*z*l+6*z+4*rr*l+6*rr+4*l^2+2*l+3):=by
 unfold u2Negc242
 rw [u2Negc80_zero h8 x v z rr l,u2Negc137_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z*l+5*x^2*z+2*x^2*l^2+3*x^2*l+4*x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z+2*x*v*l+x*v+x*z*rr+2*x*z*l+5*x*z+x*rr*l+2*x*l^2+3*x*l+4*x+2*v^3*z+2*v^2*z*l+5*v^2*z+2*v^2*l^2+v^2*l+3*v^2+v*z*rr+2*v*z*l+5*v*z+2*v*l^2+v*l+3*v+z*rr*l+z*rr+2*z*l+3*z+rr*l^2+rr+2*l^2+l+4)*h8
theorem u2Negc243_zero (x v z rr l:R):(u2Negc243 x v z rr l)=(4*v^2+4*v+4*z^2+4*z+2*rr+4*l^2+4*l+5):=by
 unfold u2Negc243
 rw [u2Negc242_zero h8 x v z rr l,u2Negc137_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*rr+6*x^2*z*l+7*x^2*z+2*x^2*rr*l+x^2*rr+4*x^2*l^2+5*x^2*l+5*x^2+2*x*v^2*z+2*x*v^2*l+x*v^2+4*x*v*z^2+2*x*v*z*rr+4*x*v*z*l+6*x*v*z+2*x*v*l+x*v+2*x*z^2*rr+4*x*z^2*l+6*x*z^2+6*x*z*rr*l+7*x*z*rr+8*x*z*l^2+12*x*z*l+11*x*z+4*x*rr*l^2+5*x*rr*l+5*x*rr+4*x*l^3+6*x*l^2+7*x*l+6*x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+5*v^2*z+2*v^2*l^2+v^2*l+3*v^2+2*v*z^2*rr+4*v*z^2*l+6*v*z^2+2*v*z*rr*l+3*v*z*rr+4*v*z*l^2+4*v*z*l+8*v*z+2*v*l^2+v*l+3*v+2*z^2*rr*l+3*z^2*rr+2*z^2*l^2+6*z^2*l+4*z^2+4*z*rr*l^2+7*z*rr*l+8*z*rr+4*z*l^3+8*z*l^2+8*z*l+7*z+2*rr*l^3+4*rr*l^2+5*rr*l+5*rr+2*l^4+2*l^3+5*l^2+2*l+2)*h8
theorem u2Negc244_zero (x v z rr l:R):(u2Negc244 x v z rr l)=(4*x^2+4*x*z+4*x*rr+4*x*l+6*x+4*v^2+4*v*z+4*v+4*z*rr+4*z*l+2*z+4*rr*l+6*rr+4*l^2+2*l+3):=by
 unfold u2Negc244
 rw [u2Negc79_zero h8 x v z rr l,u2Negc141_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v*z+2*x^2*z*l+5*x^2*z+2*x^2*l^2+5*x^2*l+3*x^2+2*x*v^2*z+2*x*v^2*l+3*x*v^2+4*x*v*z+2*x*v*l+3*x*v+3*x*z*rr+2*x*z*l+4*x*z+3*x*rr*l+4*x*rr+2*x*l^2+4*x*l+2*x+2*v^3*z+2*v^2*z*l+5*v^2*z+2*v^2*l^2+3*v^2*l+3*v*z*rr+2*v*z*l+4*v*z+2*v*l^2+3*v*l+3*z*rr*l+4*z*rr+z*l+2*z+3*rr*l^2+4*rr*l+l^2+2*l)*h8
theorem u2Negc245_zero (x v z rr l:R):(u2Negc245 x v z rr l)=(4*v^2+4*v+4*z^2+4*z+6*rr+4*l^2+4*l+3):=by
 unfold u2Negc245
 rw [u2Negc244_zero h8 x v z rr l,u2Negc141_zero h8 x v z rr l] <;> linear_combination (2*x^3*z+2*x^3*l+3*x^3+2*x^2*v*z+2*x^2*z^2+2*x^2*z*rr+6*x^2*z*l+9*x^2*z+2*x^2*rr*l+3*x^2*rr+4*x^2*l^2+9*x^2*l+5*x^2+2*x*v^2*z+2*x*v^2*l+3*x*v^2+4*x*v*z^2+2*x*v*z*rr+4*x*v*z*l+8*x*v*z+2*x*v*l+3*x*v+2*x*z^2*rr+4*x*z^2*l+4*x*z^2+6*x*z*rr*l+9*x*z*rr+8*x*z*l^2+14*x*z*l+8*x*z+4*x*rr*l^2+9*x*rr*l+5*x*rr+4*x*l^3+10*x*l^2+8*x*l+3*x+2*v^3*z+2*v^2*z^2+2*v^2*z*l+5*v^2*z+2*v^2*l^2+3*v^2*l+2*v*z^2*rr+4*v*z^2*l+4*v*z^2+2*v*z*rr*l+3*v*z*rr+4*v*z*l^2+6*v*z*l+5*v*z+2*v*l^2+3*v*l+2*z^2*rr*l+3*z^2*rr+2*z^2*l^2+4*z^2*l+z^2+4*z*rr*l^2+9*z*rr*l+5*z*rr+4*z*l^3+8*z*l^2+5*z*l+2*z+2*rr*l^3+6*rr*l^2+5*rr*l+2*l^4+4*l^3+3*l^2+2*l)*h8
theorem u2Negc246_zero (x v z rr l:R):(u2Negc246 x v z rr l)=0:=by
 unfold u2Negc246
 rw [u2Negc243_zero h8 x v z rr l,u2Negc245_zero h8 x v z rr l] <;> linear_combination (v^2+v+z^2+z+rr+l^2+l+1)*h8
theorem u2Negc247_zero (x v z rr l:R):(u2Negc247 x v z rr l)=(4*x):=by
 unfold u2Negc247
 rw [u2Negc112_zero h8 x v z rr l] <;> linear_combination (2*x^3+2*x^2*rr+x^2+2*x*v^2+2*x*v+2*x*rr^2+3*x*rr)*h8
theorem u2Negc248_zero (x v z rr l:R):(u2Negc248 x v z rr l)=(4*x+4*v^2+4*v+4*l^2+6*l+5):=by
 unfold u2Negc248
 rw [u2Negc80_zero h8 x v z rr l,u2Negc138_zero h8 x v z rr l] <;> linear_combination (2*x^4+2*x^3+2*x^2*v^2+2*x^2*v+2*x^2*rr^2+2*x^2*rr*l+4*x^2*rr+2*x^2*l^2+3*x^2*l+3*x^2+2*x*rr^2+2*x*rr*l+3*x*rr+2*x*l^2+3*x*l+2*v^2*rr^2+2*v^2*rr*l+3*v^2*rr+2*v^2*l^2+3*v^2*l+2*v*rr^2+2*v*rr*l+3*v*rr+2*v*l^2+3*v*l+rr^3+rr^2*l+4*rr^2+rr*l^2+4*rr*l+4*rr+2*l^2+3*l)*h8
theorem u2Negc249_zero (x v z rr l:R):(u2Negc249 x v z rr l)=(4*x*z+2*x+4*v*z+2*z+4*rr^2+4*rr+4*l^2+4*l+3):=by
 unfold u2Negc249
 rw [u2Negc248_zero h8 x v z rr l,u2Negc139_zero h8 x v z rr l] <;> linear_combination (2*x^2*z+2*x^2*l+3*x^2+2*x*v^2*z+2*x*v^2*l+5*x*v^2+4*x*v*z+2*x*v*l+5*x*v+2*x*z*l^2+5*x*z*l+3*x*z+2*x*rr^2+2*x*rr+2*x*l^3+8*x*l^2+8*x*l+7*x+2*v^4+2*v^3*z+4*v^3+2*v^2*z*l+3*v^2*z+2*v^2*rr^2+2*v^2*rr+4*v^2*l^2+4*v^2*l+8*v^2+2*v*z*l^2+5*v*z*l+3*v*z+2*v*rr^2+2*v*rr+4*v*l^2+4*v*l+6*v+2*z*l^3+4*z*l^2+4*z*l+z+2*rr^2*l^2+3*rr^2*l+2*rr^2+2*rr*l^2+3*rr*l+2*rr+2*l^4+4*l^3+7*l^2+6*l+4)*h8
theorem u2Negc250_zero (x v z rr l:R):(u2Negc250 x v z rr l)=(4*v^2+4*v+4*l^2+2*l+3):=by
 unfold u2Negc250
 rw [u2Negc79_zero h8 x v z rr l,u2Negc142_zero h8 x v z rr l] <;> linear_combination (2*x^4+4*x^3+2*x^2*v^2+2*x^2*v+2*x^2*rr^2+2*x^2*rr*l+6*x^2*rr+2*x^2*l^2+3*x^2*l+4*x^2+2*x*v^2+2*x*v+2*x*rr^2+2*x*rr*l+6*x*rr+2*x*l^2+3*x*l+2*x+2*v^2*rr^2+2*v^2*rr*l+3*v^2*rr+2*v^2*l^2+3*v^2*l+2*v*rr^2+2*v*rr*l+3*v*rr+2*v*l^2+3*v*l+3*rr^3+3*rr^2*l+6*rr^2+3*rr*l^2+6*rr*l+3*rr+l^2+2*l)*h8
theorem u2Negc251_zero (x v z rr l:R):(u2Negc251 x v z rr l)=(4*x*z+6*x+4*v*z+6*z+4*rr^2+4*rr+4*l^2+4*l+3):=by
 unfold u2Negc251
 rw [u2Negc250_zero h8 x v z rr l,u2Negc143_zero h8 x v z rr l] <;> linear_combination (2*x*v^2*z+2*x*v^2*l+x*v^2+2*x*v*z+2*x*v*l+x*v+2*x*z*l^2+x*z*l+x*z+2*x*l^3+2*x*l^2+2*x*l+2*v^4+2*v^3*z+4*v^3+2*v^2*z*l+3*v^2*z+2*v^2*rr^2+2*v^2*rr+4*v^2*l^2+4*v^2*l+4*v^2+2*v*z*l^2+3*v*z*l+2*v*z+2*v*rr^2+2*v*rr+4*v*l^2+4*v*l+2*v+2*z*l^3+2*z*l^2+2*z*l+2*rr^2*l^2+rr^2*l+rr^2+2*rr*l^2+rr*l+rr+2*l^4+4*l^3+3*l^2+2*l)*h8
theorem u2Negc252_zero (x v z rr l:R):(u2Negc252 x v z rr l)=(6):=by
 unfold u2Negc252
 rw [u2Negc249_zero h8 x v z rr l,u2Negc251_zero h8 x v z rr l] <;> linear_combination (x*z+x+v*z+z+rr^2+rr+l^2+l)*h8
theorem u2Negc253_zero (x v z rr l:R):(u2Negc253 x v z rr l)=0:=by
 unfold u2Negc253
 rw [u2Negc247_zero h8 x v z rr l,u2Negc252_zero h8 x v z rr l] <;> linear_combination (3*x)*h8
theorem u2Negc254_zero (x v z rr l:R):(u2Negc254 x v z rr l)=0:=by
 unfold u2Negc254
 rw [u2Negc246_zero h8 x v z rr l,u2Negc253_zero h8 x v z rr l] <;> ring
theorem u2Negc255_zero (x v z rr l:R):(u2Negc255 x v z rr l)=(4):=by
 unfold u2Negc255
 rw [u2Negc241_zero h8 x v z rr l,u2Negc100_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2*l+3*v^2+2*v*l+3*v+2*rr^2*l+3*rr^2+2*rr*l+3*rr+l+2)*h8
theorem u2Negc256_zero (x v z rr l:R):(u2Negc256 x v z rr l)=(4):=by
 unfold u2Negc256
 rw [u2Negc80_zero h8 x v z rr l,u2Negc192_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2+2*v+rr+2)*h8
theorem u2Negc257_zero (x v z rr l:R):(u2Negc257 x v z rr l)=0:=by
 unfold u2Negc257
 rw [u2Negc256_zero h8 x v z rr l,u2Negc104_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*v^2*rr+2*v^2*l+3*v^2+2*v*rr+2*v*l+3*v+2*rr^3+2*rr^2*l+3*rr^2+2*rr*l+rr+2)*h8
theorem u2Negc258_zero (x v z rr l:R):(u2Negc258 x v z rr l)=0:=by
 unfold u2Negc258
 rw [u2Negc257_zero h8 x v z rr l] <;> ring
theorem u2Negc259_zero (x v z rr l:R):(u2Negc259 x v z rr l)=(4):=by
 unfold u2Negc259
 rw [u2Negc255_zero h8 x v z rr l,u2Negc258_zero h8 x v z rr l] <;> ring
theorem u2Negc260_zero (x v z rr l:R):(u2Negc260 x v z rr l)=(4):=by
 unfold u2Negc260
 rw [u2Negc259_zero h8 x v z rr l] <;> linear_combination (-2)*h8
theorem u2Negc261_zero (x v z rr l:R):(u2Negc261 x v z rr l)=(4):=by
 unfold u2Negc261
 rw [u2Negc192_zero h8 x v z rr l,u2Negc100_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2*l+3*v^2+2*v*l+3*v+2*rr^2*l+3*rr^2+2*rr*l+3*rr+l+2)*h8
theorem u2Negc262_zero (x v z rr l:R):(u2Negc262 x v z rr l)=(4):=by
 unfold u2Negc262
 rw [u2Negc79_zero h8 x v z rr l,u2Negc241_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2+2*v+3*rr+1)*h8
theorem u2Negc263_zero (x v z rr l:R):(u2Negc263 x v z rr l)=0:=by
 unfold u2Negc263
 rw [u2Negc262_zero h8 x v z rr l,u2Negc104_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*v^2*rr+2*v^2*l+3*v^2+2*v*rr+2*v*l+3*v+2*rr^3+2*rr^2*l+3*rr^2+2*rr*l+rr+2)*h8
theorem u2Negc264_zero (x v z rr l:R):(u2Negc264 x v z rr l)=(4):=by
 unfold u2Negc264
 rw [u2Negc261_zero h8 x v z rr l,u2Negc263_zero h8 x v z rr l] <;> ring
theorem u2Negc265_zero (x v z rr l:R):(u2Negc265 x v z rr l)=(4):=by
 unfold u2Negc265
 rw [u2Negc264_zero h8 x v z rr l] <;> linear_combination (-2)*h8
theorem u2Negc266_zero (x v z rr l:R):(u2Negc266 x v z rr l)=(4*rr^2+4*rr+1):=by
 unfold u2Negc266
 rw [u2Negc134_zero h8 x v z rr l] <;> linear_combination (2*x^2*z^2+4*x*v^2*z+4*x*v*z+6*x*z*rr+4*x*z*l^2+4*x*z*l+3*x*z+2*v^4+4*v^3+6*v^2*rr+4*v^2*l^2+4*v^2*l+5*v^2+6*v*rr+4*v*l^2+4*v*l+3*v+4*rr^2+6*rr*l^2+6*rr*l+4*rr+2*l^4+4*l^3+5*l^2+3*l+1)*h8
theorem u2Negc267_zero (x v z rr l:R):(u2Negc267 x v z rr l)=(4*x*z+4*v^2+4*v+4*rr^2+2*rr+4*l^2+4*l+3):=by
 unfold u2Negc267
 rw [u2Negc266_zero h8 x v z rr l,u2Negc134_zero h8 x v z rr l] <;> linear_combination (2*x*z*rr^2+2*x*z*rr+2*v^2*rr^2+2*v^2*rr+2*v*rr^2+2*v*rr+3*rr^3+2*rr^2*l^2+2*rr^2*l+4*rr^2+2*rr*l^2+2*rr*l+2*rr)*h8
theorem u2Negc268_zero (x v z rr l:R):(u2Negc268 x v z rr l)=(4):=by
 unfold u2Negc268
 rw [u2Negc267_zero h8 x v z rr l] <;> linear_combination (2*x*z+2*v^2+2*v+2*rr^2+rr+2*l^2+2*l+1)*h8
theorem u2Negc269_zero (x v z rr l:R):(u2Negc269 x v z rr l)=(4):=by
 unfold u2Negc269
 rw [u2Negc268_zero h8 x v z rr l,u2Negc109_zero h8 x v z rr l] <;> linear_combination (2*v^2+2*v+2*rr^2+2*rr+2*l^2+2*l)*h8
theorem u2Negc270_zero (x v z rr l:R):(u2Negc270 x v z rr l)=(4):=by
 unfold u2Negc270
 rw [u2Negc269_zero h8 x v z rr l,u2Negc109_zero h8 x v z rr l] <;> linear_combination (2*v^2+2*v+2*rr^2+2*rr+2*l^2+2*l)*h8
theorem u2Negc271_zero (x v z rr l:R):(u2Negc271 x v z rr l)=(4):=by
 unfold u2Negc271
 rw [u2Negc270_zero h8 x v z rr l,u2Negc79_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2+2*v+3*rr+1)*h8
theorem u2Negc272_zero (x v z rr l:R):(u2Negc272 x v z rr l)=0:=by
 unfold u2Negc272
 rw [u2Negc271_zero h8 x v z rr l,u2Negc260_zero h8 x v z rr l] <;> linear_combination (1)*h8
theorem u2Negc273_zero (x v z rr l:R):(u2Negc273 x v z rr l)=(4):=by
 unfold u2Negc273
 rw [u2Negc270_zero h8 x v z rr l,u2Negc80_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2+2*v+rr+2)*h8
theorem u2Negc274_zero (x v z rr l:R):(u2Negc274 x v z rr l)=0:=by
 unfold u2Negc274
 rw [u2Negc273_zero h8 x v z rr l,u2Negc265_zero h8 x v z rr l] <;> linear_combination (1)*h8
theorem u2Negc275_zero (x v z rr l:R):(u2Negc275 x v z rr l)=(4):=by
 unfold u2Negc275
 rw [u2Negc270_zero h8 x v z rr l,u2Negc79_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2+2*v+3*rr+1)*h8
theorem u2Negc276_zero (x v z rr l:R):(u2Negc276 x v z rr l)=(4):=by
 unfold u2Negc276
 rw [u2Negc260_zero h8 x v z rr l] <;> linear_combination (-1)*h8
theorem u2Negc277_zero (x v z rr l:R):(u2Negc277 x v z rr l)=0:=by
 unfold u2Negc277
 rw [u2Negc275_zero h8 x v z rr l,u2Negc276_zero h8 x v z rr l] <;> linear_combination (1)*h8
theorem u2Negc278_zero (x v z rr l:R):(u2Negc278 x v z rr l)=(4):=by
 unfold u2Negc278
 rw [u2Negc270_zero h8 x v z rr l,u2Negc80_zero h8 x v z rr l] <;> linear_combination (2*x^2+2*x+2*v^2+2*v+rr+2)*h8
theorem u2Negc279_zero (x v z rr l:R):(u2Negc279 x v z rr l)=(4):=by
 unfold u2Negc279
 rw [u2Negc265_zero h8 x v z rr l] <;> linear_combination (-1)*h8
theorem u2Negc280_zero (x v z rr l:R):(u2Negc280 x v z rr l)=0:=by
 unfold u2Negc280
 rw [u2Negc278_zero h8 x v z rr l,u2Negc279_zero h8 x v z rr l] <;> linear_combination (1)*h8
theorem u2Negc281_zero (x v z rr l:R):(u2Negc281 x v z rr l)=(4*rr+6):=by
 unfold u2Negc281
 rw [u2Negc134_zero h8 x v z rr l] <;> linear_combination (-3*x*z-3*v^2-3*v-5*rr-3*l^2-3*l-3)*h8
theorem u2Negc282_zero (x v z rr l:R):(u2Negc282 x v z rr l)=(4*rr+6):=by
 unfold u2Negc282
 rw [u2Negc281_zero h8 x v z rr l,u2Negc109_zero h8 x v z rr l] <;> linear_combination (2*v^2*rr+3*v^2+2*v*rr+3*v+2*rr^3+5*rr^2+2*rr*l^2+2*rr*l+3*rr+3*l^2+3*l)*h8
theorem u2Negc283_zero (x v z rr l:R):(u2Negc283 x v z rr l)=0:=by
 unfold u2Negc283
 rw [u2Negc282_zero h8 x v z rr l,u2Negc254_zero h8 x v z rr l] <;> ring
theorem unit2DAGNeg_zero (x v z rr l:R):unit2DAGNeg x v z rr l=0:=by
 unfold unit2DAGNeg
 funext i
 fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,Pi.zero_apply,u2Negc272_zero h8 x v z rr l,u2Negc274_zero h8 x v z rr l,u2Negc277_zero h8 x v z rr l,u2Negc280_zero h8 x v z rr l,u2Negc283_zero h8 x v z rr l] <;> rfl
#print axioms unit2DAGNeg_zero
end AtlasD6SevenActual

