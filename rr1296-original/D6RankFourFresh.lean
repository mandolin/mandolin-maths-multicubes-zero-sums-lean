import D6RankFourCore
import D6Direct540Data
import D6Direct540Source
import D6Direct540NewRow13
import D6Direct540NewRow14
import D6Direct540NewRow15
import D6Direct540NewRow16
import D6Direct540SourceAll
import D6RankFour540
import D6RankFour540Det1
import D6RankFour540Det2
import D6Direct540Row0
import D6Direct540Row1
import D6Direct540Row2
import D6Direct540Row3
import D6Direct540Row4
import D6Direct540Row5
import D6Direct540Row6
import D6Direct540Row7
import D6Direct540Row8
import D6Direct540Row9
import D6Direct540Row10
import D6Direct540Row11
import D6Direct540Row12
import D6Direct540Row13
import D6Direct540Row14
import D6Direct540Row15
import D6Direct540Row16
import D6Direct540Row17
import D6Direct540All
import D6Direct540DenseKernel
import D6Direct540Free
import D6Direct540LCM
import D6Direct540LCMAll
import D6RankFour540Base
import D6RankFour540Normalized
import D6RankFour540Kernel
import D6RankFour540Transport
#print axioms D6RankFourCore.inverseFour_left
#print axioms D6RankFourCore.inverseFour_right
#print axioms D6Direct540Data.residual_slim_eq
#print axioms D6Direct540Source.label540_flags
#print axioms D6Direct540Source.label540_trits
#print axioms D6Direct540Source.label540_back
#print axioms D6Direct540Source.label540_n
#print axioms D6Direct540Source.label540_rowCount
#print axioms D6Direct540Source.label540_colCount
#print axioms D6Direct540Source.rowDescriptors_source
#print axioms D6Direct540Source.monomials_source
#print axioms D6Direct540Source.denom_source
#print axioms D6Direct540Source.denom_nonzero
#print axioms D6Direct540Source.fast_col1
#print axioms D6Direct540Source.fast_col0
#print axioms D6Direct540Source.fast_col
#print axioms D6Direct540Source.weight_source
#print axioms D6Direct540Source.perm_range
#print axioms D6Direct540Source.perm_invol
#print axioms D6Direct540Source.desc_old
#print axioms D6Direct540Source.sourceRow_old
#print axioms D6Direct540Source.old_rows_same
#print axioms D6Direct540Source.old522_lookup_source
#print axioms D6Direct540Source.source_old
#print axioms D6Direct540Source.source_new
#print axioms D6Direct540NewRows.raw13
#print axioms D6Direct540NewRows.raw14
#print axioms D6Direct540NewRows.raw15
#print axioms D6Direct540NewRows.raw16
#print axioms D6Direct540SourceAll.rowAt_source
#print axioms D6RankFour540.actual_update
#print axioms D6RankFour540.old_right
#print axioms D6RankFour540.old_left
#print axioms D6RankFour540.scale_product
#print axioms D6RankFour540.actual_left
#print axioms D6RankFour540.actual_right
#print axioms D6RankFour540Det1.b11_exact
#print axioms D6RankFour540Det1.b12_exact
#print axioms D6RankFour540Det1.b21_exact
#print axioms D6RankFour540Det1.b22_exact
#print axioms D6RankFour540Det1.det1_exact
#print axioms D6RankFour540Det1.norm1_exact
#print axioms D6RankFour540Det1.det1_eval
#print axioms D6RankFour540Det1.det1_nonzero
#print axioms D6RankFour540Det1.d1_eval
#print axioms D6RankFour540Det1.C1_eval
#print axioms D6RankFour540Det2.V14_exact
#print axioms D6RankFour540Det2.W14_exact
#print axioms D6RankFour540Det2.V16_exact
#print axioms D6RankFour540Det2.W16_exact
#print axioms D6RankFour540Det2.C1short14
#print axioms D6RankFour540Det2.C1short16
#print axioms D6RankFour540Det2.b11J_exact
#print axioms D6RankFour540Det2.b12J_exact
#print axioms D6RankFour540Det2.b21J_exact
#print axioms D6RankFour540Det2.b22J_exact
#print axioms D6RankFour540Det2.det2_exact
#print axioms D6RankFour540Det2.norm2_exact
#print axioms D6RankFour540Det2.det2_eval
#print axioms D6RankFour540Det2.det2_nonzero
#print axioms D6Direct540Proofs.row0
#print axioms D6Direct540Proofs.row1
#print axioms D6Direct540Proofs.row2
#print axioms D6Direct540Proofs.row3
#print axioms D6Direct540Proofs.row4
#print axioms D6Direct540Proofs.row5
#print axioms D6Direct540Proofs.row6
#print axioms D6Direct540Proofs.row7
#print axioms D6Direct540Proofs.row8
#print axioms D6Direct540Proofs.row9
#print axioms D6Direct540Proofs.row10
#print axioms D6Direct540Proofs.row11
#print axioms D6Direct540Proofs.row12
#print axioms D6Direct540Proofs.row13
#print axioms D6Direct540Proofs.row14
#print axioms D6Direct540Proofs.row15
#print axioms D6Direct540Proofs.row16
#print axioms D6Direct540Proofs.row17
#print axioms D6Direct540Checks.direct540_all
#print axioms D6Direct540DenseKernel.support_rows
#print axioms D6Direct540DenseKernel.actual_dense_kernel
#print axioms D6Direct540Free.lookup_filter
#print axioms D6Direct540Free.actual_free_filter
#print axioms D6Direct540Free.scale_value
#print axioms D6Direct540Free.free_block
#print axioms D6Direct540LCM.cert0
#print axioms D6Direct540LCM.cert1
#print axioms D6Direct540LCM.cert2
#print axioms D6Direct540LCM.cert3
#print axioms D6Direct540LCM.cert4
#print axioms D6Direct540LCM.cert5
#print axioms D6Direct540LCM.cert6
#print axioms D6Direct540LCM.cert7
#print axioms D6Direct540LCM.cert8
#print axioms D6Direct540LCM.cert9
#print axioms D6Direct540LCM.cert10
#print axioms D6Direct540LCM.cert11
#print axioms D6Direct540LCM.cert12
#print axioms D6Direct540LCM.cert13
#print axioms D6Direct540LCM.cert14
#print axioms D6Direct540LCM.cert15
#print axioms D6Direct540LCM.cert16
#print axioms D6Direct540LCM.cert17
#print axioms D6Direct540LCM.cert18
#print axioms D6Direct540LCM.cert19
#print axioms D6Direct540LCM.cert20
#print axioms D6Direct540LCM.cert21
#print axioms D6Direct540LCM.cert22
#print axioms D6Direct540LCM.cert23
#print axioms D6Direct540LCMAll.lc_positive
#print axioms D6Direct540LCMAll.minimal_lc
#print axioms D6RankFour540Base.newA_source
#print axioms D6RankFour540Base.source_kernel_cancel
#print axioms D6RankFour540Base.physical_free_eval
#print axioms D6RankFour540Base.field_scale_cancel
#print axioms D6RankFour540Normalized.actual_physical_kernel
#print axioms D6RankFour540Normalized.compare_physical_normalized
#print axioms D6RankFour540Normalized.normalized_reference_exact
#print axioms D6RankFour540Normalized.normalized_reference540_field
#print axioms D6RankFour540Kernel.dot_pad
#print axioms D6RankFour540Kernel.old_kernel
#print axioms D6RankFour540Kernel.first_kernel
#print axioms D6RankFour540Kernel.second_kernel
#print axioms D6RankFour540Kernel.free1
#print axioms D6RankFour540Kernel.free2
#print axioms D6RankFour540Kernel.source_second_kernel
#print axioms D6RankFour540Kernel.physical0_free
#print axioms D6RankFour540Kernel.updated_free540
#print axioms D6RankFour540Kernel.cross_scale540
#print axioms D6RankFour540Transport.oldLC_nonzero
#print axioms D6RankFour540Transport.source_kernel540_of_cross