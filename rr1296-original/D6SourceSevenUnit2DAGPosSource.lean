import D6SourceSevenUnit2DAGPos
set_option linter.all false
namespace AtlasD6SevenActual
variable {R:Type*}[CommRing R]
theorem unit2Pos_S_source (x v z rr l:R):u2Posc1 x v z rr l=1+4*x:=by
 simp only [u2Posc0,u2Posc1] <;> ring
theorem unit2Pos_V0_source (x v z rr l:R):u2Posc3 x v z rr l=1+2*v:=by
 simp only [u2Posc2,u2Posc3] <;> ring
theorem unit2Pos_r_source (x v z rr l:R):u2Posc5 x v z rr l=1+2*rr:=by
 simp only [u2Posc4,u2Posc5] <;> ring
theorem unit2Pos_Z_source (x v z rr l:R):u2Posc6 x v z rr l=2*z:=by
 simp only [u2Posc6] <;> ring
theorem unit2Pos_u_source (x v z rr l:R):u2Posc8 x v z rr l=1+2*l:=by
 simp only [u2Posc7,u2Posc8] <;> ring
theorem unit2Pos_j_source (x v z rr l:R):u2Posc9 x v z rr l=(u2Posc1 x v z rr l)*(u2Posc3 x v z rr l):=by
 simp only [u2Posc9] <;> ring
theorem unit2Pos_d1_source (x v z rr l:R):u2Posc34 x v z rr l=(3*1*x+30*x^2+160*1*x^3+480*x^4+768*1*x^5+512*x^6)*(u2Posc3 x v z rr l)^3:=by
 simp only [u2Posc10,u2Posc11,u2Posc12,u2Posc13,u2Posc14,u2Posc15,u2Posc16,u2Posc17,u2Posc18,u2Posc19,u2Posc20,u2Posc21,u2Posc22,u2Posc23,u2Posc24,u2Posc25,u2Posc26,u2Posc27,u2Posc28,u2Posc29,u2Posc30,u2Posc31,u2Posc32,u2Posc33,u2Posc34] <;> ring
theorem unit2Pos_d_source (x v z rr l:R):u2Posc35 x v z rr l=2*(u2Posc34 x v z rr l):=by
 simp only [u2Posc35] <;> ring
theorem unit2Pos_A_source (x v z rr l:R):u2Posc38 x v z rr l=3*(1+(u2Posc35 x v z rr l)*(u2Posc35 x v z rr l)):=by
 simp only [u2Posc36,u2Posc37,u2Posc38] <;> ring
theorem unit2Pos_A1_source (x v z rr l:R):u2Posc41 x v z rr l=1+6*(u2Posc34 x v z rr l)*(u2Posc34 x v z rr l):=by
 simp only [u2Posc39,u2Posc40,u2Posc41] <;> ring
theorem unit2Pos_W_source (x v z rr l:R):u2Posc44 x v z rr l=(u2Posc3 x v z rr l)^3*(u2Posc5 x v z rr l):=by
 simp only [u2Posc42,u2Posc43,u2Posc44] <;> ring
theorem unit2Pos_W1_source (x v z rr l:R):u2Posc52 x v z rr l=v*((u2Posc3 x v z rr l)*(u2Posc3 x v z rr l)+(u2Posc3 x v z rr l)+1)+(u2Posc3 x v z rr l)^3*rr:=by
 simp only [u2Posc45,u2Posc46,u2Posc47,u2Posc48,u2Posc49,u2Posc50,u2Posc51,u2Posc52] <;> ring
theorem unit2Pos_T_source (x v z rr l:R):u2Posc59 x v z rr l=1+2*((u2Posc41 x v z rr l)+(u2Posc41 x v z rr l)^2+(u2Posc52 x v z rr l)+(u2Posc52 x v z rr l)^2):=by
 simp only [u2Posc53,u2Posc54,u2Posc55,u2Posc56,u2Posc57,u2Posc58,u2Posc59] <;> ring
theorem unit2Pos_H_source (x v z rr l:R):u2Posc65 x v z rr l=2*((u2Posc41 x v z rr l)-(u2Posc52 x v z rr l))*(1+(u2Posc41 x v z rr l)+(u2Posc52 x v z rr l)):=by
 simp only [u2Posc60,u2Posc61,u2Posc62,u2Posc63,u2Posc64,u2Posc65] <;> ring
theorem unit2Pos_B0_source (x v z rr l:R):u2Posc69 x v z rr l=(u2Posc3 x v z rr l)*((u2Posc6 x v z rr l)*(u2Posc35 x v z rr l)-1):=by
 simp only [u2Posc66,u2Posc67,u2Posc68,u2Posc69] <;> ring
theorem unit2Pos_L_source (x v z rr l:R):u2Posc71 x v z rr l=(u2Posc3 x v z rr l)*((u2Posc6 x v z rr l)+(u2Posc35 x v z rr l)):=by
 simp only [u2Posc70,u2Posc71] <;> ring
theorem unit2Pos_D_source (x v z rr l:R):u2Posc74 x v z rr l=(u2Posc38 x v z rr l)*(u2Posc44 x v z rr l)*(u2Posc3 x v z rr l)*(u2Posc9 x v z rr l):=by
 simp only [u2Posc72,u2Posc73,u2Posc74] <;> ring
theorem unit2Pos_w_source (x v z rr l:R):u2Posc75 x v z rr l=(u2Posc8 x v z rr l)*(u2Posc44 x v z rr l):=by
 simp only [u2Posc75] <;> ring
theorem unit2Pos_U_source (x v z rr l:R):u2Posc79 x v z rr l=-(u2Posc1 x v z rr l)*(u2Posc1 x v z rr l)*(u2Posc3 x v z rr l)*(u2Posc74 x v z rr l):=by
 simp only [u2Posc76,u2Posc77,u2Posc78,u2Posc79] <;> ring
theorem unit2Pos_V_source (x v z rr l:R):u2Posc80 x v z rr l=(u2Posc3 x v z rr l)*(u2Posc74 x v z rr l):=by
 simp only [u2Posc80] <;> ring
theorem unit2Pos_a_source (x v z rr l:R):u2Posc84 x v z rr l=-(u2Posc75 x v z rr l)*(u2Posc69 x v z rr l)*(u2Posc9 x v z rr l)*(u2Posc74 x v z rr l):=by
 simp only [u2Posc81,u2Posc82,u2Posc83,u2Posc84] <;> ring
theorem unit2Pos_b_source (x v z rr l:R):u2Posc87 x v z rr l=(u2Posc75 x v z rr l)*(u2Posc69 x v z rr l)*(u2Posc3 x v z rr l)*(u2Posc74 x v z rr l):=by
 simp only [u2Posc85,u2Posc86,u2Posc87] <;> ring
theorem unit2Pos_e_source (x v z rr l:R):u2Posc90 x v z rr l=(u2Posc75 x v z rr l)*((u2Posc38 x v z rr l)+(u2Posc71 x v z rr l))*(u2Posc9 x v z rr l):=by
 simp only [u2Posc88,u2Posc89,u2Posc90] <;> ring
theorem unit2Pos_s_source (x v z rr l:R):u2Posc94 x v z rr l=(u2Posc75 x v z rr l)*((u2Posc38 x v z rr l)-(u2Posc71 x v z rr l))*(u2Posc3 x v z rr l):=by
 simp only [u2Posc91,u2Posc92,u2Posc93,u2Posc94] <;> ring
theorem unit2Pos_t_source (x v z rr l:R):u2Posc100 x v z rr l=-(u2Posc8 x v z rr l)*(u2Posc59 x v z rr l)*(u2Posc3 x v z rr l)*(u2Posc9 x v z rr l)*(u2Posc74 x v z rr l)^2:=by
 simp only [u2Posc95,u2Posc96,u2Posc97,u2Posc98,u2Posc99,u2Posc100] <;> ring
theorem unit2Pos_h_source (x v z rr l:R):u2Posc104 x v z rr l=-(u2Posc8 x v z rr l)*(u2Posc65 x v z rr l)*(u2Posc3 x v z rr l)*(u2Posc74 x v z rr l):=by
 simp only [u2Posc101,u2Posc102,u2Posc103,u2Posc104] <;> ring
theorem unit2Pos_m_source (x v z rr l:R):u2Posc109 x v z rr l=(u2Posc100 x v z rr l)*(u2Posc100 x v z rr l)+(u2Posc79 x v z rr l)*(u2Posc80 x v z rr l)*(u2Posc104 x v z rr l)*(u2Posc104 x v z rr l):=by
 simp only [u2Posc105,u2Posc106,u2Posc107,u2Posc108,u2Posc109] <;> ring
theorem unit2Pos_delta_source (x v z rr l:R):u2Posc112 x v z rr l=(u2Posc34 x v z rr l)*(u2Posc74 x v z rr l)^3:=by
 simp only [u2Posc110,u2Posc111,u2Posc112] <;> ring
theorem unit2Pos_L16_source (x v z rr l:R):u2Posc123 x v z rr l=(u2Posc109 x v z rr l)-6*(u2Posc112 x v z rr l)*(u2Posc3 x v z rr l)*(u2Posc74 x v z rr l)*(u2Posc75 x v z rr l)*(u2Posc75 x v z rr l)*(u2Posc9 x v z rr l)*(u2Posc9 x v z rr l)*(u2Posc38 x v z rr l)*(u2Posc71 x v z rr l):=by
 simp only [u2Posc113,u2Posc114,u2Posc115,u2Posc116,u2Posc117,u2Posc118,u2Posc119,u2Posc120,u2Posc121,u2Posc122,u2Posc123] <;> ring
theorem unit2Pos_D16_source (x v z rr l:R):u2Posc134 x v z rr l=-3*(u2Posc9 x v z rr l)^3*(u2Posc74 x v z rr l)^3*(u2Posc75 x v z rr l)*(u2Posc75 x v z rr l)*(u2Posc69 x v z rr l)*(u2Posc3 x v z rr l)*(u2Posc38 x v z rr l):=by
 simp only [u2Posc124,u2Posc125,u2Posc126,u2Posc127,u2Posc128,u2Posc129,u2Posc130,u2Posc131,u2Posc132,u2Posc133,u2Posc134] <;> ring
theorem unit2Pos_fa_source (x v z rr l:R):u2Posc137 x v z rr l=-(u2Posc79 x v z rr l)*(u2Posc94 x v z rr l)*(u2Posc123 x v z rr l):=by
 simp only [u2Posc135,u2Posc136,u2Posc137] <;> ring
theorem unit2Pos_fb_source (x v z rr l:R):u2Posc138 x v z rr l=(u2Posc134 x v z rr l)*(u2Posc84 x v z rr l):=by
 simp only [u2Posc138] <;> ring
theorem unit2Pos_fe_source (x v z rr l:R):u2Posc139 x v z rr l=(u2Posc134 x v z rr l)*(u2Posc90 x v z rr l):=by
 simp only [u2Posc139] <;> ring
theorem unit2Pos_ga_source (x v z rr l:R):u2Posc141 x v z rr l=(u2Posc80 x v z rr l)*(u2Posc90 x v z rr l)*(u2Posc123 x v z rr l):=by
 simp only [u2Posc140,u2Posc141] <;> ring
theorem unit2Pos_gb_source (x v z rr l:R):u2Posc142 x v z rr l=(u2Posc134 x v z rr l)*(u2Posc87 x v z rr l):=by
 simp only [u2Posc142] <;> ring
theorem unit2Pos_ge_source (x v z rr l:R):u2Posc143 x v z rr l=(u2Posc134 x v z rr l)*(u2Posc94 x v z rr l):=by
 simp only [u2Posc143] <;> ring
#print axioms unit2Pos_D16_source
#print axioms unit2Pos_L16_source
#print axioms unit2Pos_d1_source
end AtlasD6SevenActual

