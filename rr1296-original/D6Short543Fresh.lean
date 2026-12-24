import D6Direct543Data
import D6Direct543Source
import D6Short543Anchor
import D6Short543Coeff
import D6Short543Col0
import D6Short543Cols1
import D6Short543Cols3
import D6Short543Cols5
import D6Short543Cols7
import D6Short543Cols9
import D6Short543Cols11
import D6Short543Cols13
import D6Short543Cols15
import D6Short543Cols17
import D6Short543Cols19
import D6Short543Cols21
import D6Short543Cols23
import D6Short543All
import D6Direct543Free
import D6Direct543LCM
import D6Direct543LCMAll
import D6Short543Kernel
import D6Short543Small
import D6Short543Cancel
import D6Short543Normalized
import D6RankListShortCore
import D6RankListInverseCore
import D6Short543Reusable
import D6Short543ReusableCoeff
import D6Short543Cache20
import D6RankListPermutationCore
#print axioms D6Direct543Data.residual_slim_eq
#print axioms D6Direct543Source.label543_flags
#print axioms D6Direct543Source.label543_trits
#print axioms D6Direct543Source.label543_back
#print axioms D6Direct543Source.label543_n
#print axioms D6Direct543Source.label543_rowCount
#print axioms D6Direct543Source.label543_colCount
#print axioms D6Direct543Source.rowDescriptors_source
#print axioms D6Direct543Source.monomials_source
#print axioms D6Direct543Source.denom_source
#print axioms D6Direct543Source.denom_nonzero
#print axioms D6Direct543Source.fast_col1
#print axioms D6Direct543Source.fast_col0
#print axioms D6Direct543Source.fast_col
#print axioms D6Direct543Source.weight_source
#print axioms D6Direct543Source.perm_range
#print axioms D6Direct543Source.perm_invol
#print axioms D6Direct543Source.desc_old
#print axioms D6Direct543Source.sourceRow_old
#print axioms D6Direct543Source.rows_old
#print axioms D6Direct543Source.old525_lookup_source
#print axioms D6Direct543Source.source_old
#print axioms D6Direct543Source.desc_new
#print axioms D6Direct543Source.sourceRow_new
#print axioms D6Direct543Source.rows_new
#print axioms D6Direct543Source.rowAt_source
#print axioms D6Short543Anchor.actual_update
#print axioms D6Short543Anchor.old_left
#print axioms D6Short543Anchor.old_right
#print axioms D6Short543Coeff.ev_scale
#print axioms D6Short543Coeff.ev_pad
#print axioms D6Short543Coeff.vfull_exact
#print axioms D6Short543Coeff.dot_vfull
#print axioms D6Short543Coeff.ev_j0
#print axioms D6Short543Coeff.wfull_exact
#print axioms D6Short543Coeff.dot_wfull
#print axioms D6Short543Coeff.ev_j1
#print axioms D6Short543Coeff.xfull_exact
#print axioms D6Short543Coeff.dot_xfull
#print axioms D6Short543Coeff.ev_j2
#print axioms D6Short543Coeff.yfull_exact
#print axioms D6Short543Coeff.dot_yfull
#print axioms D6Short543Coeff.ev_j3
#print axioms D6Short543Checks.j0_0
#print axioms D6Short543Checks.j1_0
#print axioms D6Short543Checks.j2_0
#print axioms D6Short543Checks.j3_0
#print axioms D6Short543Checks.cross0
#print axioms D6Short543Checks.j0_1
#print axioms D6Short543Checks.j1_1
#print axioms D6Short543Checks.j2_1
#print axioms D6Short543Checks.j3_1
#print axioms D6Short543Checks.cross1
#print axioms D6Short543Checks.j0_2
#print axioms D6Short543Checks.j1_2
#print axioms D6Short543Checks.j2_2
#print axioms D6Short543Checks.j3_2
#print axioms D6Short543Checks.cross2
#print axioms D6Short543Checks.j0_3
#print axioms D6Short543Checks.j1_3
#print axioms D6Short543Checks.j2_3
#print axioms D6Short543Checks.j3_3
#print axioms D6Short543Checks.cross3
#print axioms D6Short543Checks.j0_4
#print axioms D6Short543Checks.j1_4
#print axioms D6Short543Checks.j2_4
#print axioms D6Short543Checks.j3_4
#print axioms D6Short543Checks.cross4
#print axioms D6Short543Checks.j0_5
#print axioms D6Short543Checks.j1_5
#print axioms D6Short543Checks.j2_5
#print axioms D6Short543Checks.j3_5
#print axioms D6Short543Checks.cross5
#print axioms D6Short543Checks.j0_6
#print axioms D6Short543Checks.j1_6
#print axioms D6Short543Checks.j2_6
#print axioms D6Short543Checks.j3_6
#print axioms D6Short543Checks.cross6
#print axioms D6Short543Checks.j0_7
#print axioms D6Short543Checks.j1_7
#print axioms D6Short543Checks.j2_7
#print axioms D6Short543Checks.j3_7
#print axioms D6Short543Checks.cross7
#print axioms D6Short543Checks.j0_8
#print axioms D6Short543Checks.j1_8
#print axioms D6Short543Checks.j2_8
#print axioms D6Short543Checks.j3_8
#print axioms D6Short543Checks.cross8
#print axioms D6Short543Checks.j0_9
#print axioms D6Short543Checks.j1_9
#print axioms D6Short543Checks.j2_9
#print axioms D6Short543Checks.j3_9
#print axioms D6Short543Checks.cross9
#print axioms D6Short543Checks.j0_10
#print axioms D6Short543Checks.j1_10
#print axioms D6Short543Checks.j2_10
#print axioms D6Short543Checks.j3_10
#print axioms D6Short543Checks.cross10
#print axioms D6Short543Checks.j0_11
#print axioms D6Short543Checks.j1_11
#print axioms D6Short543Checks.j2_11
#print axioms D6Short543Checks.j3_11
#print axioms D6Short543Checks.cross11
#print axioms D6Short543Checks.j0_12
#print axioms D6Short543Checks.j1_12
#print axioms D6Short543Checks.j2_12
#print axioms D6Short543Checks.j3_12
#print axioms D6Short543Checks.cross12
#print axioms D6Short543Checks.j0_13
#print axioms D6Short543Checks.j1_13
#print axioms D6Short543Checks.j2_13
#print axioms D6Short543Checks.j3_13
#print axioms D6Short543Checks.cross13
#print axioms D6Short543Checks.j0_14
#print axioms D6Short543Checks.j1_14
#print axioms D6Short543Checks.j2_14
#print axioms D6Short543Checks.j3_14
#print axioms D6Short543Checks.cross14
#print axioms D6Short543Checks.j0_15
#print axioms D6Short543Checks.j1_15
#print axioms D6Short543Checks.j2_15
#print axioms D6Short543Checks.j3_15
#print axioms D6Short543Checks.cross15
#print axioms D6Short543Checks.j0_16
#print axioms D6Short543Checks.j1_16
#print axioms D6Short543Checks.j2_16
#print axioms D6Short543Checks.j3_16
#print axioms D6Short543Checks.cross16
#print axioms D6Short543Checks.j0_17
#print axioms D6Short543Checks.j1_17
#print axioms D6Short543Checks.j2_17
#print axioms D6Short543Checks.j3_17
#print axioms D6Short543Checks.cross17
#print axioms D6Short543Checks.j0_18
#print axioms D6Short543Checks.j1_18
#print axioms D6Short543Checks.j2_18
#print axioms D6Short543Checks.j3_18
#print axioms D6Short543Checks.cross18
#print axioms D6Short543Checks.j0_19
#print axioms D6Short543Checks.j1_19
#print axioms D6Short543Checks.j2_19
#print axioms D6Short543Checks.j3_19
#print axioms D6Short543Checks.cross19
#print axioms D6Short543Checks.j0_20
#print axioms D6Short543Checks.j1_20
#print axioms D6Short543Checks.j2_20
#print axioms D6Short543Checks.j3_20
#print axioms D6Short543Checks.cross20
#print axioms D6Short543Checks.j0_21
#print axioms D6Short543Checks.j1_21
#print axioms D6Short543Checks.j2_21
#print axioms D6Short543Checks.j3_21
#print axioms D6Short543Checks.cross21
#print axioms D6Short543Checks.j0_22
#print axioms D6Short543Checks.j1_22
#print axioms D6Short543Checks.j2_22
#print axioms D6Short543Checks.j3_22
#print axioms D6Short543Checks.cross22
#print axioms D6Short543Checks.j0_23
#print axioms D6Short543Checks.j1_23
#print axioms D6Short543Checks.j2_23
#print axioms D6Short543Checks.j3_23
#print axioms D6Short543Checks.cross23
#print axioms D6Short543All.j0_all
#print axioms D6Short543All.j1_all
#print axioms D6Short543All.j2_all
#print axioms D6Short543All.j3_all
#print axioms D6Short543All.cross_all
#print axioms D6Direct543Free.lookup_filter
#print axioms D6Direct543Free.actual_free_filter
#print axioms D6Direct543Free.scale_value
#print axioms D6Direct543Free.free_block
#print axioms D6Direct543LCM.cert0
#print axioms D6Direct543LCM.cert1
#print axioms D6Direct543LCM.cert2
#print axioms D6Direct543LCM.cert3
#print axioms D6Direct543LCM.cert4
#print axioms D6Direct543LCM.cert5
#print axioms D6Direct543LCM.cert6
#print axioms D6Direct543LCM.cert7
#print axioms D6Direct543LCM.cert8
#print axioms D6Direct543LCM.cert9
#print axioms D6Direct543LCM.cert10
#print axioms D6Direct543LCM.cert11
#print axioms D6Direct543LCM.cert12
#print axioms D6Direct543LCM.cert13
#print axioms D6Direct543LCM.cert14
#print axioms D6Direct543LCM.cert15
#print axioms D6Direct543LCM.cert16
#print axioms D6Direct543LCM.cert17
#print axioms D6Direct543LCM.cert18
#print axioms D6Direct543LCM.cert19
#print axioms D6Direct543LCM.cert20
#print axioms D6Direct543LCM.cert21
#print axioms D6Direct543LCM.cert22
#print axioms D6Direct543LCM.cert23
#print axioms D6Direct543LCMAll.lc_positive
#print axioms D6Direct543LCMAll.minimal_lc
#print axioms D6Short543Kernel.old_kernel
#print axioms D6Short543Kernel.eval_cross
#print axioms D6Short543Kernel.old_scale_cancel
#print axioms D6Short543Kernel.actual_kernel
#print axioms D6Short543Kernel.actual_source_kernel
#print axioms D6Short543Kernel.physical_free_eval
#print axioms D6Short543Small.B_exact
#print axioms D6Short543Small.small_left_exact
#print axioms D6Short543Small.small_right_exact
#print axioms D6Short543Small.B_eval
#print axioms D6Short543Small.small_left
#print axioms D6Short543Cancel.actual_new_cancel
#print axioms D6Short543Cancel.source_kernel_cancel
#print axioms D6Short543Normalized.normalized_reference543_field
#print axioms D6RankListShortCore.dot_sum_right
#print axioms D6RankListShortCore.updateList_dot
#print axioms D6RankListShortCore.kernel_of_list_short
#print axioms D6RankListShortCore.left_list_relation
#print axioms D6RankListShortCore.small_list_equation
#print axioms D6RankListShortCore.smallB_dot
#print axioms D6RankListShortCore.new_cancel_of_small_left
#print axioms D6RankListInverseCore.sum_delta
#print axioms D6RankListInverseCore.update_old_col
#print axioms D6RankListInverseCore.small_right_corr
#print axioms D6RankListInverseCore.newInv_right
#print axioms D6RankListInverseCore.inverse_left_of_unique
#print axioms D6Short543Reusable.actual_updateList
#print axioms D6Short543Reusable.BS_eq
#print axioms D6Short543Reusable.small_right
#print axioms D6Short543Reusable.SB_right
#print axioms D6Short543Reusable.reusable_right
#print axioms D6Short543Reusable.reusable_left
#print axioms D6Short543ReusableCoeff.ev_vcI
#print axioms D6Short543ReusableCoeff.ev_corrI
#print axioms D6Short543ReusableCoeff.reusableCI_eval
#print axioms D6Short543ReusableCoeff.reusableDI_eval
#print axioms D6Short543Cache20.vc15
#print axioms D6Short543Cache20.vc16
#print axioms D6Short543Cache20.vc17
#print axioms D6Short543Cache20.vc18
#print axioms D6Short543Cache20.co15
#print axioms D6Short543Cache20.co16
#print axioms D6Short543Cache20.co17
#print axioms D6Short543Cache20.co18
#print axioms D6Short543Cache20.column20_exact
#print axioms D6Short543Cache20.actual_column20
#print axioms D6RankListPermutationCore.perm_right
#print axioms D6RankListPermutationCore.perm_left
#print axioms D6RankListPermutationCore.inverse_move
#print axioms D6RankListPermutationCore.move_injective
#print axioms D6RankListPermutationCore.move_bound
#print axioms D6RankListPermutationCore.actual544_perm
#print axioms D6RankListPermutationCore.actual544_values