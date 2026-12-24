import D6Direct541Data
import D6Direct541Source
import D6RankFour541
import D6RankFour541Det1
import D6RankFour541Det2
import D6Direct541Row0
import D6Direct541Row1
import D6Direct541Row2
import D6Direct541Row3
import D6Direct541Row4
import D6Direct541Row5
import D6Direct541Row6
import D6Direct541Row7
import D6Direct541Row8
import D6Direct541Row9
import D6Direct541Row10
import D6Direct541Row11
import D6Direct541Row12
import D6Direct541Row13
import D6Direct541Row14
import D6Direct541Row15
import D6Direct541Row16
import D6Direct541Row17
import D6Direct541All
import D6Direct541DenseKernel
import D6Direct541Free
import D6Direct541LCM
import D6Direct541LCMAll
import D6RankFour541Base
import D6RankFour541Normalized
import D6RankFour541Kernel
import D6RankFour541Transport
import D6RankFourShortCore
#print axioms D6Direct541Data.residual_slim_eq
#print axioms D6Direct541Source.label541_flags
#print axioms D6Direct541Source.label541_trits
#print axioms D6Direct541Source.label541_back
#print axioms D6Direct541Source.label541_n
#print axioms D6Direct541Source.label541_rowCount
#print axioms D6Direct541Source.label541_colCount
#print axioms D6Direct541Source.rowDescriptors_source
#print axioms D6Direct541Source.monomials_source
#print axioms D6Direct541Source.denom_source
#print axioms D6Direct541Source.denom_nonzero
#print axioms D6Direct541Source.fast_col1
#print axioms D6Direct541Source.fast_col0
#print axioms D6Direct541Source.fast_col
#print axioms D6Direct541Source.weight_source
#print axioms D6Direct541Source.perm_range
#print axioms D6Direct541Source.perm_invol
#print axioms D6Direct541Source.desc_old540
#print axioms D6Direct541Source.sourceRow_old540
#print axioms D6Direct541Source.rows_old540
#print axioms D6Direct541Source.rows_old523
#print axioms D6Direct541Source.rowAt_source
#print axioms D6RankFour541.actual_update
#print axioms D6RankFour541.old_right
#print axioms D6RankFour541.old_left
#print axioms D6RankFour541.scale_product
#print axioms D6RankFour541.actual_left
#print axioms D6RankFour541.actual_right
#print axioms D6RankFour541Det1.b11_exact
#print axioms D6RankFour541Det1.b12_exact
#print axioms D6RankFour541Det1.b21_exact
#print axioms D6RankFour541Det1.b22_exact
#print axioms D6RankFour541Det1.det1_exact
#print axioms D6RankFour541Det1.norm1_exact
#print axioms D6RankFour541Det1.det1_eval
#print axioms D6RankFour541Det1.det1_nonzero
#print axioms D6RankFour541Det1.d1_eval
#print axioms D6RankFour541Det1.C1_eval
#print axioms D6RankFour541Det2.V14_exact
#print axioms D6RankFour541Det2.W14_exact
#print axioms D6RankFour541Det2.V16_exact
#print axioms D6RankFour541Det2.W16_exact
#print axioms D6RankFour541Det2.C1short14
#print axioms D6RankFour541Det2.C1short16
#print axioms D6RankFour541Det2.b11J_exact
#print axioms D6RankFour541Det2.b12J_exact
#print axioms D6RankFour541Det2.b21J_exact
#print axioms D6RankFour541Det2.b22J_exact
#print axioms D6RankFour541Det2.det2_exact
#print axioms D6RankFour541Det2.norm2_exact
#print axioms D6RankFour541Det2.det2_eval
#print axioms D6RankFour541Det2.det2_nonzero
#print axioms D6Direct541Proofs.row0
#print axioms D6Direct541Proofs.row1
#print axioms D6Direct541Proofs.row2
#print axioms D6Direct541Proofs.row3
#print axioms D6Direct541Proofs.row4
#print axioms D6Direct541Proofs.row5
#print axioms D6Direct541Proofs.row6
#print axioms D6Direct541Proofs.row7
#print axioms D6Direct541Proofs.row8
#print axioms D6Direct541Proofs.row9
#print axioms D6Direct541Proofs.row10
#print axioms D6Direct541Proofs.row11
#print axioms D6Direct541Proofs.row12
#print axioms D6Direct541Proofs.row13
#print axioms D6Direct541Proofs.row14
#print axioms D6Direct541Proofs.row15
#print axioms D6Direct541Proofs.row16
#print axioms D6Direct541Proofs.row17
#print axioms D6Direct541Checks.direct541_all
#print axioms D6Direct541DenseKernel.support_rows
#print axioms D6Direct541DenseKernel.actual_dense_kernel
#print axioms D6Direct541Free.lookup_filter
#print axioms D6Direct541Free.actual_free_filter
#print axioms D6Direct541Free.scale_value
#print axioms D6Direct541Free.free_block
#print axioms D6Direct541LCM.cert0
#print axioms D6Direct541LCM.cert1
#print axioms D6Direct541LCM.cert2
#print axioms D6Direct541LCM.cert3
#print axioms D6Direct541LCM.cert4
#print axioms D6Direct541LCM.cert5
#print axioms D6Direct541LCM.cert6
#print axioms D6Direct541LCM.cert7
#print axioms D6Direct541LCM.cert8
#print axioms D6Direct541LCM.cert9
#print axioms D6Direct541LCM.cert10
#print axioms D6Direct541LCM.cert11
#print axioms D6Direct541LCM.cert12
#print axioms D6Direct541LCM.cert13
#print axioms D6Direct541LCM.cert14
#print axioms D6Direct541LCM.cert15
#print axioms D6Direct541LCM.cert16
#print axioms D6Direct541LCM.cert17
#print axioms D6Direct541LCM.cert18
#print axioms D6Direct541LCM.cert19
#print axioms D6Direct541LCM.cert20
#print axioms D6Direct541LCM.cert21
#print axioms D6Direct541LCM.cert22
#print axioms D6Direct541LCM.cert23
#print axioms D6Direct541LCMAll.lc_positive
#print axioms D6Direct541LCMAll.minimal_lc
#print axioms D6RankFour541Base.newA_source
#print axioms D6RankFour541Base.source_kernel_cancel
#print axioms D6RankFour541Base.physical_free_eval
#print axioms D6RankFour541Base.field_scale_cancel
#print axioms D6RankFour541Normalized.actual_physical_kernel
#print axioms D6RankFour541Normalized.compare_physical_normalized
#print axioms D6RankFour541Normalized.normalized_reference_exact
#print axioms D6RankFour541Normalized.normalized_reference541_field
#print axioms D6RankFour541Kernel.dot_pad
#print axioms D6RankFour541Kernel.old_kernel
#print axioms D6RankFour541Kernel.first_kernel
#print axioms D6RankFour541Kernel.second_kernel
#print axioms D6RankFour541Kernel.free1
#print axioms D6RankFour541Kernel.free2
#print axioms D6RankFour541Kernel.source_second_kernel
#print axioms D6RankFour541Kernel.physical0_free
#print axioms D6RankFour541Kernel.updated_free541
#print axioms D6RankFour541Kernel.cross_scale541
#print axioms D6RankFour541Transport.oldLC_nonzero
#print axioms D6RankFour541Transport.source_kernel541_of_cross
#print axioms D6RankFourShortCore.kernel_of_four_short