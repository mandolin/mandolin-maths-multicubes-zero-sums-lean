import D6SourceSevenUnit2DAGNeg
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
theorem unit2Neg_S_source (x v z rr l:R):u2Negc1 x v z rr l=(-1)+4*x:=by
 simp only [u2Negc0,u2Negc1] <;> ring
theorem unit2Neg_V0_source (x v z rr l:R):u2Negc3 x v z rr l=1+2*v:=by
 simp only [u2Negc2,u2Negc3] <;> ring
theorem unit2Neg_r_source (x v z rr l:R):u2Negc5 x v z rr l=1+2*rr:=by
 simp only [u2Negc4,u2Negc5] <;> ring
theorem unit2Neg_Z_source (x v z rr l:R):u2Negc6 x v z rr l=2*z:=by
 simp only [u2Negc6] <;> ring
theorem unit2Neg_u_source (x v z rr l:R):u2Negc8 x v z rr l=1+2*l:=by
 simp only [u2Negc7,u2Negc8] <;> ring
theorem unit2Neg_j_source (x v z rr l:R):u2Negc9 x v z rr l=(u2Negc1 x v z rr l)*(u2Negc3 x v z rr l):=by
 simp only [u2Negc9] <;> ring
theorem unit2Neg_d1_source (x v z rr l:R):u2Negc34 x v z rr l=(3*(-1)*x+30*x^2+160*(-1)*x^3+480*x^4+768*(-1)*x^5+512*x^6)*(u2Negc3 x v z rr l)^3:=by
 simp only [u2Negc10,u2Negc11,u2Negc12,u2Negc13,u2Negc14,u2Negc15,u2Negc16,u2Negc17,u2Negc18,u2Negc19,u2Negc20,u2Negc21,u2Negc22,u2Negc23,u2Negc24,u2Negc25,u2Negc26,u2Negc27,u2Negc28,u2Negc29,u2Negc30,u2Negc31,u2Negc32,u2Negc33,u2Negc34] <;> ring
theorem unit2Neg_d_source (x v z rr l:R):u2Negc35 x v z rr l=2*(u2Negc34 x v z rr l):=by
 simp only [u2Negc35] <;> ring
theorem unit2Neg_A_source (x v z rr l:R):u2Negc38 x v z rr l=3*(1+(u2Negc35 x v z rr l)*(u2Negc35 x v z rr l)):=by
 simp only [u2Negc36,u2Negc37,u2Negc38] <;> ring
theorem unit2Neg_A1_source (x v z rr l:R):u2Negc41 x v z rr l=1+6*(u2Negc34 x v z rr l)*(u2Negc34 x v z rr l):=by
 simp only [u2Negc39,u2Negc40,u2Negc41] <;> ring
theorem unit2Neg_W_source (x v z rr l:R):u2Negc44 x v z rr l=(u2Negc3 x v z rr l)^3*(u2Negc5 x v z rr l):=by
 simp only [u2Negc42,u2Negc43,u2Negc44] <;> ring
theorem unit2Neg_W1_source (x v z rr l:R):u2Negc52 x v z rr l=v*((u2Negc3 x v z rr l)*(u2Negc3 x v z rr l)+(u2Negc3 x v z rr l)+1)+(u2Negc3 x v z rr l)^3*rr:=by
 simp only [u2Negc45,u2Negc46,u2Negc47,u2Negc48,u2Negc49,u2Negc50,u2Negc51,u2Negc52] <;> ring
theorem unit2Neg_T_source (x v z rr l:R):u2Negc59 x v z rr l=1+2*((u2Negc41 x v z rr l)+(u2Negc41 x v z rr l)^2+(u2Negc52 x v z rr l)+(u2Negc52 x v z rr l)^2):=by
 simp only [u2Negc53,u2Negc54,u2Negc55,u2Negc56,u2Negc57,u2Negc58,u2Negc59] <;> ring
theorem unit2Neg_H_source (x v z rr l:R):u2Negc65 x v z rr l=2*((u2Negc41 x v z rr l)-(u2Negc52 x v z rr l))*(1+(u2Negc41 x v z rr l)+(u2Negc52 x v z rr l)):=by
 simp only [u2Negc60,u2Negc61,u2Negc62,u2Negc63,u2Negc64,u2Negc65] <;> ring
theorem unit2Neg_B0_source (x v z rr l:R):u2Negc69 x v z rr l=(u2Negc3 x v z rr l)*((u2Negc6 x v z rr l)*(u2Negc35 x v z rr l)-1):=by
 simp only [u2Negc66,u2Negc67,u2Negc68,u2Negc69] <;> ring
theorem unit2Neg_L_source (x v z rr l:R):u2Negc71 x v z rr l=(u2Negc3 x v z rr l)*((u2Negc6 x v z rr l)+(u2Negc35 x v z rr l)):=by
 simp only [u2Negc70,u2Negc71] <;> ring
theorem unit2Neg_D_source (x v z rr l:R):u2Negc74 x v z rr l=(u2Negc38 x v z rr l)*(u2Negc44 x v z rr l)*(u2Negc3 x v z rr l)*(u2Negc9 x v z rr l):=by
 simp only [u2Negc72,u2Negc73,u2Negc74] <;> ring
theorem unit2Neg_w_source (x v z rr l:R):u2Negc75 x v z rr l=(u2Negc8 x v z rr l)*(u2Negc44 x v z rr l):=by
 simp only [u2Negc75] <;> ring
theorem unit2Neg_U_source (x v z rr l:R):u2Negc79 x v z rr l=-(u2Negc1 x v z rr l)*(u2Negc1 x v z rr l)*(u2Negc3 x v z rr l)*(u2Negc74 x v z rr l):=by
 simp only [u2Negc76,u2Negc77,u2Negc78,u2Negc79] <;> ring
theorem unit2Neg_V_source (x v z rr l:R):u2Negc80 x v z rr l=(u2Negc3 x v z rr l)*(u2Negc74 x v z rr l):=by
 simp only [u2Negc80] <;> ring
theorem unit2Neg_a_source (x v z rr l:R):u2Negc84 x v z rr l=-(u2Negc75 x v z rr l)*(u2Negc69 x v z rr l)*(u2Negc9 x v z rr l)*(u2Negc74 x v z rr l):=by
 simp only [u2Negc81,u2Negc82,u2Negc83,u2Negc84] <;> ring
theorem unit2Neg_b_source (x v z rr l:R):u2Negc87 x v z rr l=(u2Negc75 x v z rr l)*(u2Negc69 x v z rr l)*(u2Negc3 x v z rr l)*(u2Negc74 x v z rr l):=by
 simp only [u2Negc85,u2Negc86,u2Negc87] <;> ring
theorem unit2Neg_e_source (x v z rr l:R):u2Negc90 x v z rr l=(u2Negc75 x v z rr l)*((u2Negc38 x v z rr l)+(u2Negc71 x v z rr l))*(u2Negc9 x v z rr l):=by
 simp only [u2Negc88,u2Negc89,u2Negc90] <;> ring
theorem unit2Neg_s_source (x v z rr l:R):u2Negc94 x v z rr l=(u2Negc75 x v z rr l)*((u2Negc38 x v z rr l)-(u2Negc71 x v z rr l))*(u2Negc3 x v z rr l):=by
 simp only [u2Negc91,u2Negc92,u2Negc93,u2Negc94] <;> ring
theorem unit2Neg_t_source (x v z rr l:R):u2Negc100 x v z rr l=-(u2Negc8 x v z rr l)*(u2Negc59 x v z rr l)*(u2Negc3 x v z rr l)*(u2Negc9 x v z rr l)*(u2Negc74 x v z rr l)^2:=by
 simp only [u2Negc95,u2Negc96,u2Negc97,u2Negc98,u2Negc99,u2Negc100] <;> ring
theorem unit2Neg_h_source (x v z rr l:R):u2Negc104 x v z rr l=-(u2Negc8 x v z rr l)*(u2Negc65 x v z rr l)*(u2Negc3 x v z rr l)*(u2Negc74 x v z rr l):=by
 simp only [u2Negc101,u2Negc102,u2Negc103,u2Negc104] <;> ring
theorem unit2Neg_m_source (x v z rr l:R):u2Negc109 x v z rr l=(u2Negc100 x v z rr l)*(u2Negc100 x v z rr l)+(u2Negc79 x v z rr l)*(u2Negc80 x v z rr l)*(u2Negc104 x v z rr l)*(u2Negc104 x v z rr l):=by
 simp only [u2Negc105,u2Negc106,u2Negc107,u2Negc108,u2Negc109] <;> ring
theorem unit2Neg_delta_source (x v z rr l:R):u2Negc112 x v z rr l=(u2Negc34 x v z rr l)*(u2Negc74 x v z rr l)^3:=by
 simp only [u2Negc110,u2Negc111,u2Negc112] <;> ring
theorem unit2Neg_L16_source (x v z rr l:R):u2Negc123 x v z rr l=(u2Negc109 x v z rr l)-6*(u2Negc112 x v z rr l)*(u2Negc3 x v z rr l)*(u2Negc74 x v z rr l)*(u2Negc75 x v z rr l)*(u2Negc75 x v z rr l)*(u2Negc9 x v z rr l)*(u2Negc9 x v z rr l)*(u2Negc38 x v z rr l)*(u2Negc71 x v z rr l):=by
 simp only [u2Negc113,u2Negc114,u2Negc115,u2Negc116,u2Negc117,u2Negc118,u2Negc119,u2Negc120,u2Negc121,u2Negc122,u2Negc123] <;> ring
theorem unit2Neg_D16_source (x v z rr l:R):u2Negc134 x v z rr l=-3*(u2Negc9 x v z rr l)^3*(u2Negc74 x v z rr l)^3*(u2Negc75 x v z rr l)*(u2Negc75 x v z rr l)*(u2Negc69 x v z rr l)*(u2Negc3 x v z rr l)*(u2Negc38 x v z rr l):=by
 simp only [u2Negc124,u2Negc125,u2Negc126,u2Negc127,u2Negc128,u2Negc129,u2Negc130,u2Negc131,u2Negc132,u2Negc133,u2Negc134] <;> ring
theorem unit2Neg_fa_source (x v z rr l:R):u2Negc137 x v z rr l=-(u2Negc79 x v z rr l)*(u2Negc94 x v z rr l)*(u2Negc123 x v z rr l):=by
 simp only [u2Negc135,u2Negc136,u2Negc137] <;> ring
theorem unit2Neg_fb_source (x v z rr l:R):u2Negc138 x v z rr l=(u2Negc134 x v z rr l)*(u2Negc84 x v z rr l):=by
 simp only [u2Negc138] <;> ring
theorem unit2Neg_fe_source (x v z rr l:R):u2Negc139 x v z rr l=(u2Negc134 x v z rr l)*(u2Negc90 x v z rr l):=by
 simp only [u2Negc139] <;> ring
theorem unit2Neg_ga_source (x v z rr l:R):u2Negc141 x v z rr l=(u2Negc80 x v z rr l)*(u2Negc90 x v z rr l)*(u2Negc123 x v z rr l):=by
 simp only [u2Negc140,u2Negc141] <;> ring
theorem unit2Neg_gb_source (x v z rr l:R):u2Negc142 x v z rr l=(u2Negc134 x v z rr l)*(u2Negc87 x v z rr l):=by
 simp only [u2Negc142] <;> ring
theorem unit2Neg_ge_source (x v z rr l:R):u2Negc143 x v z rr l=(u2Negc134 x v z rr l)*(u2Negc94 x v z rr l):=by
 simp only [u2Negc143] <;> ring
#print axioms unit2Neg_D16_source
#print axioms unit2Neg_L16_source
#print axioms unit2Neg_d1_source
end AtlasD6SevenActual

