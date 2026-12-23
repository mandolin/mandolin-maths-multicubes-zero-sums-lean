import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Constructions
import Multicubes.RR1296SixCover
import Multicubes.RR1296AggregateGroup01
import Multicubes.RR1296AggregateGroup02
import Multicubes.RR1296AggregateGroup03
import Multicubes.RR1296AggregateGroup04
import Multicubes.RR1296AggregateGroup05
import Multicubes.RR1296AggregateGroup06
import Multicubes.RR1296AggregateGroup07
import Multicubes.RR1296AggregateGroup08
import Multicubes.RR1296AggregateGroup09
import Multicubes.RR1296AggregateGroup10
import Multicubes.RR1296AggregateGroup11
import Multicubes.RR1296AggregateGroup12
import Multicubes.RR1296AggregateGroup13
import Multicubes.RR1296AggregateGroup14
import Multicubes.RR1296AggregateGroup15
import Multicubes.RR1296AggregateGroup16
import Multicubes.RR1296AggregateGroup17
import Multicubes.RR1296AggregateGroup18
import Multicubes.RR1296AggregateGroup19
import Multicubes.RR1296AggregateGroup20
import Multicubes.RR1296AggregateGroup21
import Multicubes.RR1296AggregateGroup22
import Multicubes.RR1296AggregateGroup23
import Multicubes.RR1296AggregateGroup24
import Multicubes.RR1296AggregateGroup25
import Multicubes.RR1296AggregateGroup26
import Multicubes.RR1296AggregateGroup27
import Multicubes.RR1296AggregateGroup28
import Multicubes.RR1296AggregateGroup29
import Multicubes.RR1296AggregateGroup30
import Multicubes.RR1296AggregateGroup31
import Multicubes.RR1296AggregateGroup32
import Multicubes.RR1296AggregateGroup33
import Multicubes.RR1296AggregateGroup34
import Multicubes.RR1296AggregateGroup35
import Multicubes.RR1296AggregateGroup36
import Multicubes.RR1296AggregateGroup37
import Multicubes.RR1296AggregateGroup38
import Multicubes.RR1296AggregateGroup39
import Multicubes.RR1296AggregateGroup40
import Multicubes.RR1296AggregateGroup41
import Multicubes.RR1296AggregateGroup42
import Multicubes.RR1296AggregateGroup43
import Multicubes.RR1296AggregateGroup44
import Multicubes.RR1296AggregateGroup45
import Multicubes.RR1296AggregateGroup46
import Multicubes.RR1296AggregateGroup47
import Multicubes.RR1296AggregateGroup48
import Multicubes.RR1296AggregateGroup49
import Multicubes.RR1296AggregateGroup50
import Multicubes.RR1296AggregateGroup51
import Multicubes.RR1296AggregateGroup52
import Multicubes.RR1296AggregateGroup53
namespace Multicubes
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rrAllPivotBlocks (q : Fin 54) (r : Fin 24) :
    rrHasSamplePivot (rrIndexedLabel ⟨q.val * 24 + r.val, by have hq := q.isLt; have hr := r.isLt; omega⟩) := by
  fin_cases q
  · simpa only [Fin.val_mk, zero_mul, zero_add] using rrFirst24Indexed r
  · exact rrAggGroup01 r
  · exact rrAggGroup02 r
  · exact rrAggGroup03 r
  · exact rrAggGroup04 r
  · exact rrAggGroup05 r
  · exact rrAggGroup06 r
  · exact rrAggGroup07 r
  · exact rrAggGroup08 r
  · exact rrAggGroup09 r
  · exact rrAggGroup10 r
  · exact rrAggGroup11 r
  · exact rrAggGroup12 r
  · exact rrAggGroup13 r
  · exact rrAggGroup14 r
  · exact rrAggGroup15 r
  · exact rrAggGroup16 r
  · exact rrAggGroup17 r
  · exact rrAggGroup18 r
  · exact rrAggGroup19 r
  · exact rrAggGroup20 r
  · exact rrAggGroup21 r
  · exact rrAggGroup22 r
  · exact rrAggGroup23 r
  · exact rrAggGroup24 r
  · exact rrAggGroup25 r
  · exact rrAggGroup26 r
  · exact rrAggGroup27 r
  · exact rrAggGroup28 r
  · exact rrAggGroup29 r
  · exact rrAggGroup30 r
  · exact rrAggGroup31 r
  · exact rrAggGroup32 r
  · exact rrAggGroup33 r
  · exact rrAggGroup34 r
  · exact rrAggGroup35 r
  · exact rrAggGroup36 r
  · exact rrAggGroup37 r
  · exact rrAggGroup38 r
  · exact rrAggGroup39 r
  · exact rrAggGroup40 r
  · exact rrAggGroup41 r
  · exact rrAggGroup42 r
  · exact rrAggGroup43 r
  · exact rrAggGroup44 r
  · exact rrAggGroup45 r
  · exact rrAggGroup46 r
  · exact rrAggGroup47 r
  · exact rrAggGroup48 r
  · exact rrAggGroup49 r
  · exact rrAggGroup50 r
  · exact rrAggGroup51 r
  · exact rrAggGroup52 r
  · exact rrAggGroup53 r
theorem rrAllIndexedPivots (k : Fin 1296) : rrHasSamplePivot (rrIndexedLabel k) := by
  let q : Fin 54 := ⟨k.val / 24, by have h := k.isLt; omega⟩
  let r : Fin 24 := ⟨k.val % 24, Nat.mod_lt _ (by decide)⟩
  have hk : k = ⟨q.val * 24 + r.val, by have hq := q.isLt; have hr := r.isLt; omega⟩ := by
    apply Fin.ext; dsimp [q, r]; omega
  rw [hk]
  exact rrAllPivotBlocks q r
theorem rrAllSamplePivots : ∀ b : RRLabel, rrHasSamplePivot b :=
  rrAllLabels_of_indexed _ rrAllIndexedPivots
#print axioms rrAllSamplePivots

/-- The actual leading columns, in the original formula order. -/
def rrLeadingCols (b : RRLabel) : Fin (rrRowCount (rrN b)) → Fin (rrColumnCount (rrN b)) :=
  fun j => ⟨j.val, by have hj := j.isLt; unfold rrRowCount at hj; unfold rrColumnCount; omega⟩
def rrLeadingPivotNonzero (b : RRLabel) : Prop :=
  (rrSamplePivot b (rrLeadingCols b)).det ≠ 0
theorem rrLeadingBlock00 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨0+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrZeroChartPivot_det
  · exact rrLinkedDet0001
  · exact rrLinkedDet0002
  · exact rrLinkedDet0003
  · exact rrLinkedDet0004
  · exact rrLinkedDet0005
  · exact rrLinkedDet0006
  · exact rrLinkedDet0007
  · exact rrLinkedDet0008
  · exact rrLinkedDet0009
  · exact rrLinkedDet0010
  · exact rrLinkedDet0011
  · exact rrLinkedDet0012
  · exact rrLinkedDet0013
  · exact rrLinkedDet0014
  · exact rrLinkedDet0015
  · exact rrLinkedDet0016
  · exact rrLinkedDet0017
  · exact rrLinkedDet0018
  · exact rrLinkedDet0019
  · exact rrLinkedDet0020
  · exact rrLinkedDet0021
  · exact rrLinkedDet0022
  · exact rrLinkedDet0023
theorem rrLeadingBlock01 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨24+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0024
  · exact rrAggDet0025
  · exact rrAggDet0026
  · exact rrAggDet0027
  · exact rrAggDet0028
  · exact rrAggDet0029
  · exact rrAggDet0030
  · exact rrAggDet0031
  · exact rrAggDet0032
  · exact rrAggDet0033
  · exact rrAggDet0034
  · exact rrAggDet0035
  · exact rrAggDet0036
  · exact rrAggDet0037
  · exact rrAggDet0038
  · exact rrAggDet0039
  · exact rrAggDet0040
  · exact rrAggDet0041
  · exact rrAggDet0042
  · exact rrAggDet0043
  · exact rrAggDet0044
  · exact rrAggDet0045
  · exact rrAggDet0046
  · exact rrAggDet0047
theorem rrLeadingBlock02 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨48+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0048
  · exact rrAggDet0049
  · exact rrAggDet0050
  · exact rrAggDet0051
  · exact rrAggDet0052
  · exact rrAggDet0053
  · exact rrAggDet0054
  · exact rrAggDet0055
  · exact rrAggDet0056
  · exact rrAggDet0057
  · exact rrAggDet0058
  · exact rrAggDet0059
  · exact rrAggDet0060
  · exact rrAggDet0061
  · exact rrAggDet0062
  · exact rrAggDet0063
  · exact rrAggDet0064
  · exact rrAggDet0065
  · exact rrAggDet0066
  · exact rrAggDet0067
  · exact rrAggDet0068
  · exact rrAggDet0069
  · exact rrAggDet0070
  · exact rrAggDet0071
theorem rrLeadingBlock03 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨72+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0072
  · exact rrAggDet0073
  · exact rrAggDet0074
  · exact rrAggDet0075
  · exact rrAggDet0076
  · exact rrAggDet0077
  · exact rrAggDet0078
  · exact rrAggDet0079
  · exact rrAggDet0080
  · exact rrAggDet0081
  · exact rrAggDet0082
  · exact rrAggDet0083
  · exact rrAggDet0084
  · exact rrAggDet0085
  · exact rrAggDet0086
  · exact rrAggDet0087
  · exact rrAggDet0088
  · exact rrAggDet0089
  · exact rrAggDet0090
  · exact rrAggDet0091
  · exact rrAggDet0092
  · exact rrAggDet0093
  · exact rrAggDet0094
  · exact rrAggDet0095
theorem rrLeadingBlock04 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨96+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0096
  · exact rrAggDet0097
  · exact rrAggDet0098
  · exact rrAggDet0099
  · exact rrAggDet0100
  · exact rrAggDet0101
  · exact rrAggDet0102
  · exact rrAggDet0103
  · exact rrAggDet0104
  · exact rrAggDet0105
  · exact rrAggDet0106
  · exact rrAggDet0107
  · exact rrAggDet0108
  · exact rrAggDet0109
  · exact rrAggDet0110
  · exact rrAggDet0111
  · exact rrAggDet0112
  · exact rrAggDet0113
  · exact rrAggDet0114
  · exact rrAggDet0115
  · exact rrAggDet0116
  · exact rrAggDet0117
  · exact rrAggDet0118
  · exact rrAggDet0119
theorem rrLeadingBlock05 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨120+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0120
  · exact rrAggDet0121
  · exact rrAggDet0122
  · exact rrAggDet0123
  · exact rrAggDet0124
  · exact rrAggDet0125
  · exact rrAggDet0126
  · exact rrAggDet0127
  · exact rrAggDet0128
  · exact rrAggDet0129
  · exact rrAggDet0130
  · exact rrAggDet0131
  · exact rrAggDet0132
  · exact rrAggDet0133
  · exact rrAggDet0134
  · exact rrAggDet0135
  · exact rrAggDet0136
  · exact rrAggDet0137
  · exact rrAggDet0138
  · exact rrAggDet0139
  · exact rrAggDet0140
  · exact rrAggDet0141
  · exact rrAggDet0142
  · exact rrAggDet0143
theorem rrLeadingBlock06 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨144+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0144
  · exact rrAggDet0145
  · exact rrAggDet0146
  · exact rrAggDet0147
  · exact rrAggDet0148
  · exact rrAggDet0149
  · exact rrAggDet0150
  · exact rrAggDet0151
  · exact rrAggDet0152
  · exact rrAggDet0153
  · exact rrAggDet0154
  · exact rrAggDet0155
  · exact rrAggDet0156
  · exact rrAggDet0157
  · exact rrAggDet0158
  · exact rrAggDet0159
  · exact rrAggDet0160
  · exact rrAggDet0161
  · exact rrAggDet0162
  · exact rrAggDet0163
  · exact rrAggDet0164
  · exact rrAggDet0165
  · exact rrAggDet0166
  · exact rrAggDet0167
theorem rrLeadingBlock07 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨168+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0168
  · exact rrAggDet0169
  · exact rrAggDet0170
  · exact rrAggDet0171
  · exact rrAggDet0172
  · exact rrAggDet0173
  · exact rrAggDet0174
  · exact rrAggDet0175
  · exact rrAggDet0176
  · exact rrAggDet0177
  · exact rrAggDet0178
  · exact rrAggDet0179
  · exact rrAggDet0180
  · exact rrAggDet0181
  · exact rrAggDet0182
  · exact rrAggDet0183
  · exact rrAggDet0184
  · exact rrAggDet0185
  · exact rrAggDet0186
  · exact rrAggDet0187
  · exact rrAggDet0188
  · exact rrAggDet0189
  · exact rrAggDet0190
  · exact rrAggDet0191
theorem rrLeadingBlock08 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨192+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0192
  · exact rrAggDet0193
  · exact rrAggDet0194
  · exact rrAggDet0195
  · exact rrAggDet0196
  · exact rrAggDet0197
  · exact rrAggDet0198
  · exact rrAggDet0199
  · exact rrAggDet0200
  · exact rrAggDet0201
  · exact rrAggDet0202
  · exact rrAggDet0203
  · exact rrAggDet0204
  · exact rrAggDet0205
  · exact rrAggDet0206
  · exact rrAggDet0207
  · exact rrAggDet0208
  · exact rrAggDet0209
  · exact rrAggDet0210
  · exact rrAggDet0211
  · exact rrAggDet0212
  · exact rrAggDet0213
  · exact rrAggDet0214
  · exact rrAggDet0215
theorem rrLeadingBlock09 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨216+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0216
  · exact rrAggDet0217
  · exact rrAggDet0218
  · exact rrAggDet0219
  · exact rrAggDet0220
  · exact rrAggDet0221
  · exact rrAggDet0222
  · exact rrAggDet0223
  · exact rrAggDet0224
  · exact rrAggDet0225
  · exact rrAggDet0226
  · exact rrAggDet0227
  · exact rrAggDet0228
  · exact rrAggDet0229
  · exact rrAggDet0230
  · exact rrAggDet0231
  · exact rrAggDet0232
  · exact rrAggDet0233
  · exact rrAggDet0234
  · exact rrAggDet0235
  · exact rrAggDet0236
  · exact rrAggDet0237
  · exact rrAggDet0238
  · exact rrAggDet0239
theorem rrLeadingBlock10 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨240+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0240
  · exact rrAggDet0241
  · exact rrAggDet0242
  · exact rrAggDet0243
  · exact rrAggDet0244
  · exact rrAggDet0245
  · exact rrAggDet0246
  · exact rrAggDet0247
  · exact rrAggDet0248
  · exact rrAggDet0249
  · exact rrAggDet0250
  · exact rrAggDet0251
  · exact rrAggDet0252
  · exact rrAggDet0253
  · exact rrAggDet0254
  · exact rrAggDet0255
  · exact rrAggDet0256
  · exact rrAggDet0257
  · exact rrAggDet0258
  · exact rrAggDet0259
  · exact rrAggDet0260
  · exact rrAggDet0261
  · exact rrAggDet0262
  · exact rrAggDet0263
theorem rrLeadingBlock11 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨264+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0264
  · exact rrAggDet0265
  · exact rrAggDet0266
  · exact rrAggDet0267
  · exact rrAggDet0268
  · exact rrAggDet0269
  · exact rrAggDet0270
  · exact rrAggDet0271
  · exact rrAggDet0272
  · exact rrAggDet0273
  · exact rrAggDet0274
  · exact rrAggDet0275
  · exact rrAggDet0276
  · exact rrAggDet0277
  · exact rrAggDet0278
  · exact rrAggDet0279
  · exact rrAggDet0280
  · exact rrAggDet0281
  · exact rrAggDet0282
  · exact rrAggDet0283
  · exact rrAggDet0284
  · exact rrAggDet0285
  · exact rrAggDet0286
  · exact rrAggDet0287
theorem rrLeadingBlock12 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨288+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0288
  · exact rrAggDet0289
  · exact rrAggDet0290
  · exact rrAggDet0291
  · exact rrAggDet0292
  · exact rrAggDet0293
  · exact rrAggDet0294
  · exact rrAggDet0295
  · exact rrAggDet0296
  · exact rrAggDet0297
  · exact rrAggDet0298
  · exact rrAggDet0299
  · exact rrAggDet0300
  · exact rrAggDet0301
  · exact rrAggDet0302
  · exact rrAggDet0303
  · exact rrAggDet0304
  · exact rrAggDet0305
  · exact rrAggDet0306
  · exact rrAggDet0307
  · exact rrAggDet0308
  · exact rrAggDet0309
  · exact rrAggDet0310
  · exact rrAggDet0311
theorem rrLeadingBlock13 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨312+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0312
  · exact rrAggDet0313
  · exact rrAggDet0314
  · exact rrAggDet0315
  · exact rrAggDet0316
  · exact rrAggDet0317
  · exact rrAggDet0318
  · exact rrAggDet0319
  · exact rrAggDet0320
  · exact rrAggDet0321
  · exact rrAggDet0322
  · exact rrAggDet0323
  · exact rrAggDet0324
  · exact rrAggDet0325
  · exact rrAggDet0326
  · exact rrAggDet0327
  · exact rrAggDet0328
  · exact rrAggDet0329
  · exact rrAggDet0330
  · exact rrAggDet0331
  · exact rrAggDet0332
  · exact rrAggDet0333
  · exact rrAggDet0334
  · exact rrAggDet0335
theorem rrLeadingBlock14 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨336+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0336
  · exact rrAggDet0337
  · exact rrAggDet0338
  · exact rrAggDet0339
  · exact rrAggDet0340
  · exact rrAggDet0341
  · exact rrAggDet0342
  · exact rrAggDet0343
  · exact rrAggDet0344
  · exact rrAggDet0345
  · exact rrAggDet0346
  · exact rrAggDet0347
  · exact rrAggDet0348
  · exact rrAggDet0349
  · exact rrAggDet0350
  · exact rrAggDet0351
  · exact rrAggDet0352
  · exact rrAggDet0353
  · exact rrAggDet0354
  · exact rrAggDet0355
  · exact rrAggDet0356
  · exact rrAggDet0357
  · exact rrAggDet0358
  · exact rrAggDet0359
theorem rrLeadingBlock15 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨360+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0360
  · exact rrAggDet0361
  · exact rrAggDet0362
  · exact rrAggDet0363
  · exact rrAggDet0364
  · exact rrAggDet0365
  · exact rrAggDet0366
  · exact rrAggDet0367
  · exact rrAggDet0368
  · exact rrAggDet0369
  · exact rrAggDet0370
  · exact rrAggDet0371
  · exact rrAggDet0372
  · exact rrAggDet0373
  · exact rrAggDet0374
  · exact rrAggDet0375
  · exact rrAggDet0376
  · exact rrAggDet0377
  · exact rrAggDet0378
  · exact rrAggDet0379
  · exact rrAggDet0380
  · exact rrAggDet0381
  · exact rrAggDet0382
  · exact rrAggDet0383
theorem rrLeadingBlock16 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨384+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0384
  · exact rrAggDet0385
  · exact rrAggDet0386
  · exact rrAggDet0387
  · exact rrAggDet0388
  · exact rrAggDet0389
  · exact rrAggDet0390
  · exact rrAggDet0391
  · exact rrAggDet0392
  · exact rrAggDet0393
  · exact rrAggDet0394
  · exact rrAggDet0395
  · exact rrAggDet0396
  · exact rrAggDet0397
  · exact rrAggDet0398
  · exact rrAggDet0399
  · exact rrAggDet0400
  · exact rrAggDet0401
  · exact rrAggDet0402
  · exact rrAggDet0403
  · exact rrAggDet0404
  · exact rrAggDet0405
  · exact rrAggDet0406
  · exact rrAggDet0407
theorem rrLeadingBlock17 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨408+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0408
  · exact rrAggDet0409
  · exact rrAggDet0410
  · exact rrAggDet0411
  · exact rrAggDet0412
  · exact rrAggDet0413
  · exact rrAggDet0414
  · exact rrAggDet0415
  · exact rrAggDet0416
  · exact rrAggDet0417
  · exact rrAggDet0418
  · exact rrAggDet0419
  · exact rrAggDet0420
  · exact rrAggDet0421
  · exact rrAggDet0422
  · exact rrAggDet0423
  · exact rrAggDet0424
  · exact rrAggDet0425
  · exact rrAggDet0426
  · exact rrAggDet0427
  · exact rrAggDet0428
  · exact rrAggDet0429
  · exact rrAggDet0430
  · exact rrAggDet0431
theorem rrLeadingBlock18 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨432+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0432
  · exact rrAggDet0433
  · exact rrAggDet0434
  · exact rrAggDet0435
  · exact rrAggDet0436
  · exact rrAggDet0437
  · exact rrAggDet0438
  · exact rrAggDet0439
  · exact rrAggDet0440
  · exact rrAggDet0441
  · exact rrAggDet0442
  · exact rrAggDet0443
  · exact rrAggDet0444
  · exact rrAggDet0445
  · exact rrAggDet0446
  · exact rrAggDet0447
  · exact rrAggDet0448
  · exact rrAggDet0449
  · exact rrAggDet0450
  · exact rrAggDet0451
  · exact rrAggDet0452
  · exact rrAggDet0453
  · exact rrAggDet0454
  · exact rrAggDet0455
theorem rrLeadingBlock19 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨456+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0456
  · exact rrAggDet0457
  · exact rrAggDet0458
  · exact rrAggDet0459
  · exact rrAggDet0460
  · exact rrAggDet0461
  · exact rrAggDet0462
  · exact rrAggDet0463
  · exact rrAggDet0464
  · exact rrAggDet0465
  · exact rrAggDet0466
  · exact rrAggDet0467
  · exact rrAggDet0468
  · exact rrAggDet0469
  · exact rrAggDet0470
  · exact rrAggDet0471
  · exact rrAggDet0472
  · exact rrAggDet0473
  · exact rrAggDet0474
  · exact rrAggDet0475
  · exact rrAggDet0476
  · exact rrAggDet0477
  · exact rrAggDet0478
  · exact rrAggDet0479
theorem rrLeadingBlock20 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨480+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0480
  · exact rrAggDet0481
  · exact rrAggDet0482
  · exact rrAggDet0483
  · exact rrAggDet0484
  · exact rrAggDet0485
  · exact rrAggDet0486
  · exact rrAggDet0487
  · exact rrAggDet0488
  · exact rrAggDet0489
  · exact rrAggDet0490
  · exact rrAggDet0491
  · exact rrAggDet0492
  · exact rrAggDet0493
  · exact rrAggDet0494
  · exact rrAggDet0495
  · exact rrAggDet0496
  · exact rrAggDet0497
  · exact rrAggDet0498
  · exact rrAggDet0499
  · exact rrAggDet0500
  · exact rrAggDet0501
  · exact rrAggDet0502
  · exact rrAggDet0503
theorem rrLeadingBlock21 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨504+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0504
  · exact rrAggDet0505
  · exact rrAggDet0506
  · exact rrAggDet0507
  · exact rrAggDet0508
  · exact rrAggDet0509
  · exact rrAggDet0510
  · exact rrAggDet0511
  · exact rrAggDet0512
  · exact rrAggDet0513
  · exact rrAggDet0514
  · exact rrAggDet0515
  · exact rrAggDet0516
  · exact rrAggDet0517
  · exact rrAggDet0518
  · exact rrAggDet0519
  · exact rrAggDet0520
  · exact rrAggDet0521
  · exact rrAggDet0522
  · exact rrAggDet0523
  · exact rrAggDet0524
  · exact rrAggDet0525
  · exact rrAggDet0526
  · exact rrAggDet0527
theorem rrLeadingBlock22 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨528+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0528
  · exact rrAggDet0529
  · exact rrAggDet0530
  · exact rrAggDet0531
  · exact rrAggDet0532
  · exact rrAggDet0533
  · exact rrAggDet0534
  · exact rrAggDet0535
  · exact rrAggDet0536
  · exact rrAggDet0537
  · exact rrAggDet0538
  · exact rrAggDet0539
  · exact rrAggDet0540
  · exact rrAggDet0541
  · exact rrAggDet0542
  · exact rrAggDet0543
  · exact rrAggDet0544
  · exact rrAggDet0545
  · exact rrAggDet0546
  · exact rrAggDet0547
  · exact rrAggDet0548
  · exact rrAggDet0549
  · exact rrAggDet0550
  · exact rrAggDet0551
theorem rrLeadingBlock23 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨552+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0552
  · exact rrAggDet0553
  · exact rrAggDet0554
  · exact rrAggDet0555
  · exact rrAggDet0556
  · exact rrAggDet0557
  · exact rrAggDet0558
  · exact rrAggDet0559
  · exact rrAggDet0560
  · exact rrAggDet0561
  · exact rrAggDet0562
  · exact rrAggDet0563
  · exact rrAggDet0564
  · exact rrAggDet0565
  · exact rrAggDet0566
  · exact rrAggDet0567
  · exact rrAggDet0568
  · exact rrAggDet0569
  · exact rrAggDet0570
  · exact rrAggDet0571
  · exact rrAggDet0572
  · exact rrAggDet0573
  · exact rrAggDet0574
  · exact rrAggDet0575
theorem rrLeadingBlock24 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨576+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0576
  · exact rrAggDet0577
  · exact rrAggDet0578
  · exact rrAggDet0579
  · exact rrAggDet0580
  · exact rrAggDet0581
  · exact rrAggDet0582
  · exact rrAggDet0583
  · exact rrAggDet0584
  · exact rrAggDet0585
  · exact rrAggDet0586
  · exact rrAggDet0587
  · exact rrAggDet0588
  · exact rrAggDet0589
  · exact rrAggDet0590
  · exact rrAggDet0591
  · exact rrAggDet0592
  · exact rrAggDet0593
  · exact rrAggDet0594
  · exact rrAggDet0595
  · exact rrAggDet0596
  · exact rrAggDet0597
  · exact rrAggDet0598
  · exact rrAggDet0599
theorem rrLeadingBlock25 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨600+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0600
  · exact rrAggDet0601
  · exact rrAggDet0602
  · exact rrAggDet0603
  · exact rrAggDet0604
  · exact rrAggDet0605
  · exact rrAggDet0606
  · exact rrAggDet0607
  · exact rrAggDet0608
  · exact rrAggDet0609
  · exact rrAggDet0610
  · exact rrAggDet0611
  · exact rrAggDet0612
  · exact rrAggDet0613
  · exact rrAggDet0614
  · exact rrAggDet0615
  · exact rrAggDet0616
  · exact rrAggDet0617
  · exact rrAggDet0618
  · exact rrAggDet0619
  · exact rrAggDet0620
  · exact rrAggDet0621
  · exact rrAggDet0622
  · exact rrAggDet0623
theorem rrLeadingBlock26 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨624+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0624
  · exact rrAggDet0625
  · exact rrAggDet0626
  · exact rrAggDet0627
  · exact rrAggDet0628
  · exact rrAggDet0629
  · exact rrAggDet0630
  · exact rrAggDet0631
  · exact rrAggDet0632
  · exact rrAggDet0633
  · exact rrAggDet0634
  · exact rrAggDet0635
  · exact rrAggDet0636
  · exact rrAggDet0637
  · exact rrAggDet0638
  · exact rrAggDet0639
  · exact rrAggDet0640
  · exact rrAggDet0641
  · exact rrAggDet0642
  · exact rrAggDet0643
  · exact rrAggDet0644
  · exact rrAggDet0645
  · exact rrAggDet0646
  · exact rrAggDet0647
theorem rrLeadingBlock27 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨648+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0648
  · exact rrAggDet0649
  · exact rrAggDet0650
  · exact rrAggDet0651
  · exact rrAggDet0652
  · exact rrAggDet0653
  · exact rrAggDet0654
  · exact rrAggDet0655
  · exact rrAggDet0656
  · exact rrAggDet0657
  · exact rrAggDet0658
  · exact rrAggDet0659
  · exact rrAggDet0660
  · exact rrAggDet0661
  · exact rrAggDet0662
  · exact rrAggDet0663
  · exact rrAggDet0664
  · exact rrAggDet0665
  · exact rrAggDet0666
  · exact rrAggDet0667
  · exact rrAggDet0668
  · exact rrAggDet0669
  · exact rrAggDet0670
  · exact rrAggDet0671
theorem rrLeadingBlock28 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨672+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0672
  · exact rrAggDet0673
  · exact rrAggDet0674
  · exact rrAggDet0675
  · exact rrAggDet0676
  · exact rrAggDet0677
  · exact rrAggDet0678
  · exact rrAggDet0679
  · exact rrAggDet0680
  · exact rrAggDet0681
  · exact rrAggDet0682
  · exact rrAggDet0683
  · exact rrAggDet0684
  · exact rrAggDet0685
  · exact rrAggDet0686
  · exact rrAggDet0687
  · exact rrAggDet0688
  · exact rrAggDet0689
  · exact rrAggDet0690
  · exact rrAggDet0691
  · exact rrAggDet0692
  · exact rrAggDet0693
  · exact rrAggDet0694
  · exact rrAggDet0695
theorem rrLeadingBlock29 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨696+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0696
  · exact rrAggDet0697
  · exact rrAggDet0698
  · exact rrAggDet0699
  · exact rrAggDet0700
  · exact rrAggDet0701
  · exact rrAggDet0702
  · exact rrAggDet0703
  · exact rrAggDet0704
  · exact rrAggDet0705
  · exact rrAggDet0706
  · exact rrAggDet0707
  · exact rrAggDet0708
  · exact rrAggDet0709
  · exact rrAggDet0710
  · exact rrAggDet0711
  · exact rrAggDet0712
  · exact rrAggDet0713
  · exact rrAggDet0714
  · exact rrAggDet0715
  · exact rrAggDet0716
  · exact rrAggDet0717
  · exact rrAggDet0718
  · exact rrAggDet0719
theorem rrLeadingBlock30 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨720+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0720
  · exact rrAggDet0721
  · exact rrAggDet0722
  · exact rrAggDet0723
  · exact rrAggDet0724
  · exact rrAggDet0725
  · exact rrAggDet0726
  · exact rrAggDet0727
  · exact rrAggDet0728
  · exact rrAggDet0729
  · exact rrAggDet0730
  · exact rrAggDet0731
  · exact rrAggDet0732
  · exact rrAggDet0733
  · exact rrAggDet0734
  · exact rrAggDet0735
  · exact rrAggDet0736
  · exact rrAggDet0737
  · exact rrAggDet0738
  · exact rrAggDet0739
  · exact rrAggDet0740
  · exact rrAggDet0741
  · exact rrAggDet0742
  · exact rrAggDet0743
theorem rrLeadingBlock31 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨744+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0744
  · exact rrAggDet0745
  · exact rrAggDet0746
  · exact rrAggDet0747
  · exact rrAggDet0748
  · exact rrAggDet0749
  · exact rrAggDet0750
  · exact rrAggDet0751
  · exact rrAggDet0752
  · exact rrAggDet0753
  · exact rrAggDet0754
  · exact rrAggDet0755
  · exact rrAggDet0756
  · exact rrAggDet0757
  · exact rrAggDet0758
  · exact rrAggDet0759
  · exact rrAggDet0760
  · exact rrAggDet0761
  · exact rrAggDet0762
  · exact rrAggDet0763
  · exact rrAggDet0764
  · exact rrAggDet0765
  · exact rrAggDet0766
  · exact rrAggDet0767
theorem rrLeadingBlock32 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨768+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0768
  · exact rrAggDet0769
  · exact rrAggDet0770
  · exact rrAggDet0771
  · exact rrAggDet0772
  · exact rrAggDet0773
  · exact rrAggDet0774
  · exact rrAggDet0775
  · exact rrAggDet0776
  · exact rrAggDet0777
  · exact rrAggDet0778
  · exact rrAggDet0779
  · exact rrAggDet0780
  · exact rrAggDet0781
  · exact rrAggDet0782
  · exact rrAggDet0783
  · exact rrAggDet0784
  · exact rrAggDet0785
  · exact rrAggDet0786
  · exact rrAggDet0787
  · exact rrAggDet0788
  · exact rrAggDet0789
  · exact rrAggDet0790
  · exact rrAggDet0791
theorem rrLeadingBlock33 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨792+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0792
  · exact rrAggDet0793
  · exact rrAggDet0794
  · exact rrAggDet0795
  · exact rrAggDet0796
  · exact rrAggDet0797
  · exact rrAggDet0798
  · exact rrAggDet0799
  · exact rrAggDet0800
  · exact rrAggDet0801
  · exact rrAggDet0802
  · exact rrAggDet0803
  · exact rrAggDet0804
  · exact rrAggDet0805
  · exact rrAggDet0806
  · exact rrAggDet0807
  · exact rrAggDet0808
  · exact rrAggDet0809
  · exact rrAggDet0810
  · exact rrAggDet0811
  · exact rrAggDet0812
  · exact rrAggDet0813
  · exact rrAggDet0814
  · exact rrAggDet0815
theorem rrLeadingBlock34 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨816+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0816
  · exact rrAggDet0817
  · exact rrAggDet0818
  · exact rrAggDet0819
  · exact rrAggDet0820
  · exact rrAggDet0821
  · exact rrAggDet0822
  · exact rrAggDet0823
  · exact rrAggDet0824
  · exact rrAggDet0825
  · exact rrAggDet0826
  · exact rrAggDet0827
  · exact rrAggDet0828
  · exact rrAggDet0829
  · exact rrAggDet0830
  · exact rrAggDet0831
  · exact rrAggDet0832
  · exact rrAggDet0833
  · exact rrAggDet0834
  · exact rrAggDet0835
  · exact rrAggDet0836
  · exact rrAggDet0837
  · exact rrAggDet0838
  · exact rrAggDet0839
theorem rrLeadingBlock35 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨840+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0840
  · exact rrAggDet0841
  · exact rrAggDet0842
  · exact rrAggDet0843
  · exact rrAggDet0844
  · exact rrAggDet0845
  · exact rrAggDet0846
  · exact rrAggDet0847
  · exact rrAggDet0848
  · exact rrAggDet0849
  · exact rrAggDet0850
  · exact rrAggDet0851
  · exact rrAggDet0852
  · exact rrAggDet0853
  · exact rrAggDet0854
  · exact rrAggDet0855
  · exact rrAggDet0856
  · exact rrAggDet0857
  · exact rrAggDet0858
  · exact rrAggDet0859
  · exact rrAggDet0860
  · exact rrAggDet0861
  · exact rrAggDet0862
  · exact rrAggDet0863
theorem rrLeadingBlock36 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨864+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0864
  · exact rrAggDet0865
  · exact rrAggDet0866
  · exact rrAggDet0867
  · exact rrAggDet0868
  · exact rrAggDet0869
  · exact rrAggDet0870
  · exact rrAggDet0871
  · exact rrAggDet0872
  · exact rrAggDet0873
  · exact rrAggDet0874
  · exact rrAggDet0875
  · exact rrAggDet0876
  · exact rrAggDet0877
  · exact rrAggDet0878
  · exact rrAggDet0879
  · exact rrAggDet0880
  · exact rrAggDet0881
  · exact rrAggDet0882
  · exact rrAggDet0883
  · exact rrAggDet0884
  · exact rrAggDet0885
  · exact rrAggDet0886
  · exact rrAggDet0887
theorem rrLeadingBlock37 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨888+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0888
  · exact rrAggDet0889
  · exact rrAggDet0890
  · exact rrAggDet0891
  · exact rrAggDet0892
  · exact rrAggDet0893
  · exact rrAggDet0894
  · exact rrAggDet0895
  · exact rrAggDet0896
  · exact rrAggDet0897
  · exact rrAggDet0898
  · exact rrAggDet0899
  · exact rrAggDet0900
  · exact rrAggDet0901
  · exact rrAggDet0902
  · exact rrAggDet0903
  · exact rrAggDet0904
  · exact rrAggDet0905
  · exact rrAggDet0906
  · exact rrAggDet0907
  · exact rrAggDet0908
  · exact rrAggDet0909
  · exact rrAggDet0910
  · exact rrAggDet0911
theorem rrLeadingBlock38 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨912+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0912
  · exact rrAggDet0913
  · exact rrAggDet0914
  · exact rrAggDet0915
  · exact rrAggDet0916
  · exact rrAggDet0917
  · exact rrAggDet0918
  · exact rrAggDet0919
  · exact rrAggDet0920
  · exact rrAggDet0921
  · exact rrAggDet0922
  · exact rrAggDet0923
  · exact rrAggDet0924
  · exact rrAggDet0925
  · exact rrAggDet0926
  · exact rrAggDet0927
  · exact rrAggDet0928
  · exact rrAggDet0929
  · exact rrAggDet0930
  · exact rrAggDet0931
  · exact rrAggDet0932
  · exact rrAggDet0933
  · exact rrAggDet0934
  · exact rrAggDet0935
theorem rrLeadingBlock39 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨936+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0936
  · exact rrAggDet0937
  · exact rrAggDet0938
  · exact rrAggDet0939
  · exact rrAggDet0940
  · exact rrAggDet0941
  · exact rrAggDet0942
  · exact rrAggDet0943
  · exact rrAggDet0944
  · exact rrAggDet0945
  · exact rrAggDet0946
  · exact rrAggDet0947
  · exact rrAggDet0948
  · exact rrAggDet0949
  · exact rrAggDet0950
  · exact rrAggDet0951
  · exact rrAggDet0952
  · exact rrAggDet0953
  · exact rrAggDet0954
  · exact rrAggDet0955
  · exact rrAggDet0956
  · exact rrAggDet0957
  · exact rrAggDet0958
  · exact rrAggDet0959
theorem rrLeadingBlock40 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨960+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0960
  · exact rrAggDet0961
  · exact rrAggDet0962
  · exact rrAggDet0963
  · exact rrAggDet0964
  · exact rrAggDet0965
  · exact rrAggDet0966
  · exact rrAggDet0967
  · exact rrAggDet0968
  · exact rrAggDet0969
  · exact rrAggDet0970
  · exact rrAggDet0971
  · exact rrAggDet0972
  · exact rrAggDet0973
  · exact rrAggDet0974
  · exact rrAggDet0975
  · exact rrAggDet0976
  · exact rrAggDet0977
  · exact rrAggDet0978
  · exact rrAggDet0979
  · exact rrAggDet0980
  · exact rrAggDet0981
  · exact rrAggDet0982
  · exact rrAggDet0983
theorem rrLeadingBlock41 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨984+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet0984
  · exact rrAggDet0985
  · exact rrAggDet0986
  · exact rrAggDet0987
  · exact rrAggDet0988
  · exact rrAggDet0989
  · exact rrAggDet0990
  · exact rrAggDet0991
  · exact rrAggDet0992
  · exact rrAggDet0993
  · exact rrAggDet0994
  · exact rrAggDet0995
  · exact rrAggDet0996
  · exact rrAggDet0997
  · exact rrAggDet0998
  · exact rrAggDet0999
  · exact rrAggDet1000
  · exact rrAggDet1001
  · exact rrAggDet1002
  · exact rrAggDet1003
  · exact rrAggDet1004
  · exact rrAggDet1005
  · exact rrAggDet1006
  · exact rrAggDet1007
theorem rrLeadingBlock42 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨1008+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet1008
  · exact rrAggDet1009
  · exact rrAggDet1010
  · exact rrAggDet1011
  · exact rrAggDet1012
  · exact rrAggDet1013
  · exact rrAggDet1014
  · exact rrAggDet1015
  · exact rrAggDet1016
  · exact rrAggDet1017
  · exact rrAggDet1018
  · exact rrAggDet1019
  · exact rrAggDet1020
  · exact rrAggDet1021
  · exact rrAggDet1022
  · exact rrAggDet1023
  · exact rrAggDet1024
  · exact rrAggDet1025
  · exact rrAggDet1026
  · exact rrAggDet1027
  · exact rrAggDet1028
  · exact rrAggDet1029
  · exact rrAggDet1030
  · exact rrAggDet1031
theorem rrLeadingBlock43 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨1032+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet1032
  · exact rrAggDet1033
  · exact rrAggDet1034
  · exact rrAggDet1035
  · exact rrAggDet1036
  · exact rrAggDet1037
  · exact rrAggDet1038
  · exact rrAggDet1039
  · exact rrAggDet1040
  · exact rrAggDet1041
  · exact rrAggDet1042
  · exact rrAggDet1043
  · exact rrAggDet1044
  · exact rrAggDet1045
  · exact rrAggDet1046
  · exact rrAggDet1047
  · exact rrAggDet1048
  · exact rrAggDet1049
  · exact rrAggDet1050
  · exact rrAggDet1051
  · exact rrAggDet1052
  · exact rrAggDet1053
  · exact rrAggDet1054
  · exact rrAggDet1055
theorem rrLeadingBlock44 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨1056+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet1056
  · exact rrAggDet1057
  · exact rrAggDet1058
  · exact rrAggDet1059
  · exact rrAggDet1060
  · exact rrAggDet1061
  · exact rrAggDet1062
  · exact rrAggDet1063
  · exact rrAggDet1064
  · exact rrAggDet1065
  · exact rrAggDet1066
  · exact rrAggDet1067
  · exact rrAggDet1068
  · exact rrAggDet1069
  · exact rrAggDet1070
  · exact rrAggDet1071
  · exact rrAggDet1072
  · exact rrAggDet1073
  · exact rrAggDet1074
  · exact rrAggDet1075
  · exact rrAggDet1076
  · exact rrAggDet1077
  · exact rrAggDet1078
  · exact rrAggDet1079
theorem rrLeadingBlock45 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨1080+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet1080
  · exact rrAggDet1081
  · exact rrAggDet1082
  · exact rrAggDet1083
  · exact rrAggDet1084
  · exact rrAggDet1085
  · exact rrAggDet1086
  · exact rrAggDet1087
  · exact rrAggDet1088
  · exact rrAggDet1089
  · exact rrAggDet1090
  · exact rrAggDet1091
  · exact rrAggDet1092
  · exact rrAggDet1093
  · exact rrAggDet1094
  · exact rrAggDet1095
  · exact rrAggDet1096
  · exact rrAggDet1097
  · exact rrAggDet1098
  · exact rrAggDet1099
  · exact rrAggDet1100
  · exact rrAggDet1101
  · exact rrAggDet1102
  · exact rrAggDet1103
theorem rrLeadingBlock46 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨1104+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet1104
  · exact rrAggDet1105
  · exact rrAggDet1106
  · exact rrAggDet1107
  · exact rrAggDet1108
  · exact rrAggDet1109
  · exact rrAggDet1110
  · exact rrAggDet1111
  · exact rrAggDet1112
  · exact rrAggDet1113
  · exact rrAggDet1114
  · exact rrAggDet1115
  · exact rrAggDet1116
  · exact rrAggDet1117
  · exact rrAggDet1118
  · exact rrAggDet1119
  · exact rrAggDet1120
  · exact rrAggDet1121
  · exact rrAggDet1122
  · exact rrAggDet1123
  · exact rrAggDet1124
  · exact rrAggDet1125
  · exact rrAggDet1126
  · exact rrAggDet1127
theorem rrLeadingBlock47 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨1128+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet1128
  · exact rrAggDet1129
  · exact rrAggDet1130
  · exact rrAggDet1131
  · exact rrAggDet1132
  · exact rrAggDet1133
  · exact rrAggDet1134
  · exact rrAggDet1135
  · exact rrAggDet1136
  · exact rrAggDet1137
  · exact rrAggDet1138
  · exact rrAggDet1139
  · exact rrAggDet1140
  · exact rrAggDet1141
  · exact rrAggDet1142
  · exact rrAggDet1143
  · exact rrAggDet1144
  · exact rrAggDet1145
  · exact rrAggDet1146
  · exact rrAggDet1147
  · exact rrAggDet1148
  · exact rrAggDet1149
  · exact rrAggDet1150
  · exact rrAggDet1151
theorem rrLeadingBlock48 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨1152+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet1152
  · exact rrAggDet1153
  · exact rrAggDet1154
  · exact rrAggDet1155
  · exact rrAggDet1156
  · exact rrAggDet1157
  · exact rrAggDet1158
  · exact rrAggDet1159
  · exact rrAggDet1160
  · exact rrAggDet1161
  · exact rrAggDet1162
  · exact rrAggDet1163
  · exact rrAggDet1164
  · exact rrAggDet1165
  · exact rrAggDet1166
  · exact rrAggDet1167
  · exact rrAggDet1168
  · exact rrAggDet1169
  · exact rrAggDet1170
  · exact rrAggDet1171
  · exact rrAggDet1172
  · exact rrAggDet1173
  · exact rrAggDet1174
  · exact rrAggDet1175
theorem rrLeadingBlock49 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨1176+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet1176
  · exact rrAggDet1177
  · exact rrAggDet1178
  · exact rrAggDet1179
  · exact rrAggDet1180
  · exact rrAggDet1181
  · exact rrAggDet1182
  · exact rrAggDet1183
  · exact rrAggDet1184
  · exact rrAggDet1185
  · exact rrAggDet1186
  · exact rrAggDet1187
  · exact rrAggDet1188
  · exact rrAggDet1189
  · exact rrAggDet1190
  · exact rrAggDet1191
  · exact rrAggDet1192
  · exact rrAggDet1193
  · exact rrAggDet1194
  · exact rrAggDet1195
  · exact rrAggDet1196
  · exact rrAggDet1197
  · exact rrAggDet1198
  · exact rrAggDet1199
theorem rrLeadingBlock50 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨1200+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet1200
  · exact rrAggDet1201
  · exact rrAggDet1202
  · exact rrAggDet1203
  · exact rrAggDet1204
  · exact rrAggDet1205
  · exact rrAggDet1206
  · exact rrAggDet1207
  · exact rrAggDet1208
  · exact rrAggDet1209
  · exact rrAggDet1210
  · exact rrAggDet1211
  · exact rrAggDet1212
  · exact rrAggDet1213
  · exact rrAggDet1214
  · exact rrAggDet1215
  · exact rrAggDet1216
  · exact rrAggDet1217
  · exact rrAggDet1218
  · exact rrAggDet1219
  · exact rrAggDet1220
  · exact rrAggDet1221
  · exact rrAggDet1222
  · exact rrAggDet1223
theorem rrLeadingBlock51 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨1224+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet1224
  · exact rrAggDet1225
  · exact rrAggDet1226
  · exact rrAggDet1227
  · exact rrAggDet1228
  · exact rrAggDet1229
  · exact rrAggDet1230
  · exact rrAggDet1231
  · exact rrAggDet1232
  · exact rrAggDet1233
  · exact rrAggDet1234
  · exact rrAggDet1235
  · exact rrAggDet1236
  · exact rrAggDet1237
  · exact rrAggDet1238
  · exact rrAggDet1239
  · exact rrAggDet1240
  · exact rrAggDet1241
  · exact rrAggDet1242
  · exact rrAggDet1243
  · exact rrAggDet1244
  · exact rrAggDet1245
  · exact rrAggDet1246
  · exact rrAggDet1247
theorem rrLeadingBlock52 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨1248+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet1248
  · exact rrAggDet1249
  · exact rrAggDet1250
  · exact rrAggDet1251
  · exact rrAggDet1252
  · exact rrAggDet1253
  · exact rrAggDet1254
  · exact rrAggDet1255
  · exact rrAggDet1256
  · exact rrAggDet1257
  · exact rrAggDet1258
  · exact rrAggDet1259
  · exact rrAggDet1260
  · exact rrAggDet1261
  · exact rrAggDet1262
  · exact rrAggDet1263
  · exact rrAggDet1264
  · exact rrAggDet1265
  · exact rrAggDet1266
  · exact rrAggDet1267
  · exact rrAggDet1268
  · exact rrAggDet1269
  · exact rrAggDet1270
  · exact rrAggDet1271
theorem rrLeadingBlock53 (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨1272+r.val, by have h := r.isLt; omega⟩) := by
  fin_cases r
  · exact rrAggDet1272
  · exact rrAggDet1273
  · exact rrAggDet1274
  · exact rrAggDet1275
  · exact rrAggDet1276
  · exact rrAggDet1277
  · exact rrAggDet1278
  · exact rrAggDet1279
  · exact rrAggDet1280
  · exact rrAggDet1281
  · exact rrAggDet1282
  · exact rrAggDet1283
  · exact rrAggDet1284
  · exact rrAggDet1285
  · exact rrAggDet1286
  · exact rrAggDet1287
  · exact rrAggDet1288
  · exact rrAggDet1289
  · exact rrAggDet1290
  · exact rrAggDet1291
  · exact rrAggDet1292
  · exact rrAggDet1293
  · exact rrAggDet1294
  · exact rrAggDet1295
theorem rrAllLeadingBlocks (q : Fin 54) (r : Fin 24) :
    rrLeadingPivotNonzero (rrIndexedLabel ⟨q.val * 24 + r.val, by have hq := q.isLt; have hr := r.isLt; omega⟩) := by
  fin_cases q
  · exact rrLeadingBlock00 r
  · exact rrLeadingBlock01 r
  · exact rrLeadingBlock02 r
  · exact rrLeadingBlock03 r
  · exact rrLeadingBlock04 r
  · exact rrLeadingBlock05 r
  · exact rrLeadingBlock06 r
  · exact rrLeadingBlock07 r
  · exact rrLeadingBlock08 r
  · exact rrLeadingBlock09 r
  · exact rrLeadingBlock10 r
  · exact rrLeadingBlock11 r
  · exact rrLeadingBlock12 r
  · exact rrLeadingBlock13 r
  · exact rrLeadingBlock14 r
  · exact rrLeadingBlock15 r
  · exact rrLeadingBlock16 r
  · exact rrLeadingBlock17 r
  · exact rrLeadingBlock18 r
  · exact rrLeadingBlock19 r
  · exact rrLeadingBlock20 r
  · exact rrLeadingBlock21 r
  · exact rrLeadingBlock22 r
  · exact rrLeadingBlock23 r
  · exact rrLeadingBlock24 r
  · exact rrLeadingBlock25 r
  · exact rrLeadingBlock26 r
  · exact rrLeadingBlock27 r
  · exact rrLeadingBlock28 r
  · exact rrLeadingBlock29 r
  · exact rrLeadingBlock30 r
  · exact rrLeadingBlock31 r
  · exact rrLeadingBlock32 r
  · exact rrLeadingBlock33 r
  · exact rrLeadingBlock34 r
  · exact rrLeadingBlock35 r
  · exact rrLeadingBlock36 r
  · exact rrLeadingBlock37 r
  · exact rrLeadingBlock38 r
  · exact rrLeadingBlock39 r
  · exact rrLeadingBlock40 r
  · exact rrLeadingBlock41 r
  · exact rrLeadingBlock42 r
  · exact rrLeadingBlock43 r
  · exact rrLeadingBlock44 r
  · exact rrLeadingBlock45 r
  · exact rrLeadingBlock46 r
  · exact rrLeadingBlock47 r
  · exact rrLeadingBlock48 r
  · exact rrLeadingBlock49 r
  · exact rrLeadingBlock50 r
  · exact rrLeadingBlock51 r
  · exact rrLeadingBlock52 r
  · exact rrLeadingBlock53 r
theorem rrAllIndexedLeading (k : Fin 1296) : rrLeadingPivotNonzero (rrIndexedLabel k) := by
  let q : Fin 54 := ⟨k.val / 24, by have h := k.isLt; omega⟩
  let r : Fin 24 := ⟨k.val % 24, Nat.mod_lt _ (by decide)⟩
  have hk : k = ⟨q.val * 24 + r.val, by have hq := q.isLt; have hr := r.isLt; omega⟩ := by
    apply Fin.ext; dsimp [q, r]; omega
  rw [hk]
  exact rrAllLeadingBlocks q r
theorem rrAllLeadingPivots : ∀ b : RRLabel, rrLeadingPivotNonzero b :=
  rrAllLabels_of_indexed _ rrAllIndexedLeading
#print axioms rrAllLeadingPivots


theorem rrLeadingTransfer {R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* RRField) (g : R →+* K) (hg : Function.Injective g)
    (b : RRLabel)
    (A : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) R)
    (T : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) K)
    (d : K)
    (hs : f.mapMatrix A = rrSamplePivot b (rrLeadingCols b))
    (hc : g.mapMatrix A = d • T) : T.det ≠ 0 := by
  have hm := rrAllLeadingPivots b
  unfold rrLeadingPivotNonzero at hm
  have ha : A.det ≠ 0 := by
    intro hz
    apply hm
    rw [← hs, ← f.map_det, hz, map_zero]
  have hn : g A.det ≠ 0 := by
    intro hz
    apply ha
    apply hg
    simpa using hz
  intro hz
  apply hn
  rw [g.map_det, hc, Matrix.det_smul, hz, mul_zero]

#print axioms rrLeadingTransfer


/-- Concrete complex realization of the fixed leading minor, conditional
on the integral lift of the actual chart. -/
theorem rrComplexLeadingTransfer (b : RRLabel)
    (A : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) RRIntegralRing)
    (T : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) ℂ)
    (d : ℂ)
    (hs : rrQuotientEval.mapMatrix A = rrSamplePivot b (rrLeadingCols b))
    (hc : rrComplexEmbedding.mapMatrix A = d • T) : T.det ≠ 0 :=
  rrLeadingTransfer rrQuotientEval rrComplexEmbedding rrComplexEmbedding_injective b A T d hs hc

#print axioms rrComplexLeadingTransfer


private theorem rrEntryPrime : Nat.Prime 100049 := by norm_num
local instance : Fact (Nat.Prime 100049) := ⟨rrEntryPrime⟩

/-- A common fraction of the integral ring realizes a complex entry and
its finite-field reduction. The denominator must survive both maps. -/
def rrEntryLift (z : ℂ) (w : RRField) : Prop :=
  ∃ a d : RRIntegralRing,
    rrComplexEmbedding d ≠ 0 ∧ rrQuotientEval d ≠ 0 ∧
    rrComplexEmbedding a = rrComplexEmbedding d * z ∧
    rrQuotientEval a = rrQuotientEval d * w

theorem rrEntryLift_integral (a : RRIntegralRing) :
    rrEntryLift (rrComplexEmbedding a) (rrQuotientEval a) := by
  refine ⟨a, 1, ?_, ?_, ?_, ?_⟩ <;> simp

theorem rrEntryLift_add {z t : ℂ} {w v : RRField}
    (h : rrEntryLift z w) (k : rrEntryLift t v) :
    rrEntryLift (z+t) (w+v) := by
  obtain ⟨a,d,hd,hd',ha,ha'⟩ := h
  obtain ⟨b,e,he,he',hb,hb'⟩ := k
  refine ⟨a*e+b*d,d*e,?_,?_,?_,?_⟩
  · simpa only [map_mul] using mul_ne_zero hd he
  · simpa only [map_mul] using mul_ne_zero hd' he'
  · simp only [map_add, map_mul, ha, hb]
    ring
  · simp only [map_add, map_mul, ha', hb']
    ring

theorem rrEntryLift_mul {z t : ℂ} {w v : RRField}
    (h : rrEntryLift z w) (k : rrEntryLift t v) :
    rrEntryLift (z*t) (w*v) := by
  obtain ⟨a,d,hd,hd',ha,ha'⟩ := h
  obtain ⟨b,e,he,he',hb,hb'⟩ := k
  refine ⟨a*b,d*e,?_,?_,?_,?_⟩
  · simpa only [map_mul] using mul_ne_zero hd he
  · simpa only [map_mul] using mul_ne_zero hd' he'
  · simp only [map_mul, ha, hb]
    ring
  · simp only [map_mul, ha', hb']
    ring

#print axioms rrEntryLift_add
#print axioms rrEntryLift_mul


theorem rrEntryLift_neg {z : ℂ} {w : RRField} (h : rrEntryLift z w) :
    rrEntryLift (-z) (-w) := by
  obtain ⟨a,d,hd,hd',ha,ha'⟩ := h
  refine ⟨-a,d,hd,hd',?_,?_⟩
  · simp only [map_neg, ha, mul_neg]
  · simp only [map_neg, ha', mul_neg]

theorem rrEntryLift_sub {z t : ℂ} {w v : RRField}
    (h : rrEntryLift z w) (k : rrEntryLift t v) :
    rrEntryLift (z-t) (w-v) := by
  simpa only [sub_eq_add_neg] using rrEntryLift_add h (rrEntryLift_neg k)

theorem rrEntryLift_pow {z : ℂ} {w : RRField} (h : rrEntryLift z w)
    (n : ℕ) : rrEntryLift (z^n) (w^n) := by
  induction n with
  | zero =>
    simpa using rrEntryLift_integral (1 : RRIntegralRing)
  | succ n ih =>
    simpa only [pow_succ] using rrEntryLift_mul ih h

theorem rrEntryLift_inv {z : ℂ} {w : RRField}
    (h : rrEntryLift z w) (hz : z ≠ 0) (hw : w ≠ 0) :
    rrEntryLift z⁻¹ w⁻¹ := by
  obtain ⟨a,d,hd,hd',ha,ha'⟩ := h
  refine ⟨d,a,?_,?_,?_,?_⟩
  · rw [ha]
    exact mul_ne_zero hd hz
  · rw [ha']
    exact mul_ne_zero hd' hw
  · rw [ha, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  · rw [ha', mul_assoc, mul_inv_cancel₀ hw, mul_one]

#print axioms rrEntryLift_inv
#print axioms rrEntryLift_pow


theorem rrTwoStep_lift {p q : ℂ} {P Q : RRField}
    {v : Fin 2 → ℂ} {w : Fin 2 → RRField}
    (hp : rrEntryLift p P) (hq : rrEntryLift q Q)
    (hv : ∀ j, rrEntryLift (v j) (w j)) (j : Fin 2) :
    rrEntryLift (rrTwoStep p q v j) (rrTwoStep P Q w j) := by
  fin_cases j
  · exact rrEntryLift_mul (rrEntryLift_neg hq) (hv 1)
  · exact rrEntryLift_sub (hv 0) (rrEntryLift_mul hp (hv 1))

theorem rrTwoIter_lift {p q : ℂ} {P Q : RRField}
    {v : Fin 2 → ℂ} {w : Fin 2 → RRField}
    (hp : rrEntryLift p P) (hq : rrEntryLift q Q)
    (hv : ∀ j, rrEntryLift (v j) (w j)) (n : ℕ) :
    ∀ j, rrEntryLift (rrTwoIter p q v n j) (rrTwoIter P Q w n j) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact rrTwoStep_lift hp hq ih

theorem rrFourStep_lift {d v : Fin 4 → ℂ} {D w : Fin 4 → RRField}
    (hd : ∀ j, rrEntryLift (d j) (D j))
    (hv : ∀ j, rrEntryLift (v j) (w j)) (j : Fin 4) :
    rrEntryLift (rrFourStep d v j) (rrFourStep D w j) := by
  fin_cases j
  · exact rrEntryLift_mul (rrEntryLift_neg (hd 0)) (hv 3)
  · exact rrEntryLift_sub (hv 0) (rrEntryLift_mul (hd 1) (hv 3))
  · exact rrEntryLift_sub (hv 1) (rrEntryLift_mul (hd 2) (hv 3))
  · exact rrEntryLift_sub (hv 2) (rrEntryLift_mul (hd 3) (hv 3))

theorem rrFourIter_lift {d v : Fin 4 → ℂ} {D w : Fin 4 → RRField}
    (hd : ∀ j, rrEntryLift (d j) (D j))
    (hv : ∀ j, rrEntryLift (v j) (w j)) (n : ℕ) :
    ∀ j, rrEntryLift (rrFourIter d v n j) (rrFourIter D w n j) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact rrFourStep_lift hd ih

theorem rrSixStep_lift {c d : ℂ} {C D : RRField}
    {v : Fin 6 → ℂ} {w : Fin 6 → RRField}
    (hc : rrEntryLift c C) (hd : rrEntryLift d D)
    (hv : ∀ j, rrEntryLift (v j) (w j)) (j : Fin 6) :
    rrEntryLift (rrSixStep c d v j) (rrSixStep C D w j) := by
  fin_cases j
  · exact rrEntryLift_mul (rrEntryLift_neg hd) (hv 5)
  · exact hv 0
  · exact hv 1
  · exact rrEntryLift_sub (hv 2) (rrEntryLift_mul hc (hv 5))
  · exact hv 3
  · exact hv 4

theorem rrSixIter_lift {c d : ℂ} {C D : RRField}
    {v : Fin 6 → ℂ} {w : Fin 6 → RRField}
    (hc : rrEntryLift c C) (hd : rrEntryLift d D)
    (hv : ∀ j, rrEntryLift (v j) (w j)) (n : ℕ) :
    ∀ j, rrEntryLift (rrSixIter c d v n j) (rrSixIter C D w n j) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact rrSixStep_lift hc hd ih

#print axioms rrTwoIter_lift
#print axioms rrFourIter_lift
#print axioms rrSixIter_lift


theorem rrEntryLift_zero : rrEntryLift 0 0 := by
  simpa using rrEntryLift_integral (0 : RRIntegralRing)

theorem rrEntryLift_one : rrEntryLift 1 1 := by
  simpa using rrEntryLift_integral (1 : RRIntegralRing)

theorem rrEntryLift_sum {I : Type*} (s : Finset I)
    (z : I → ℂ) (w : I → RRField)
    (h : ∀ j ∈ s, rrEntryLift (z j) (w j)) :
    rrEntryLift (∑ j ∈ s, z j) (∑ j ∈ s, w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rrEntryLift_zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact rrEntryLift_add (h j (Finset.mem_insert_self _ _))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem rrFourMul_lift {d v t : Fin 4 → ℂ} {D w T : Fin 4 → RRField}
    (hd : ∀ j, rrEntryLift (d j) (D j))
    (hv : ∀ j, rrEntryLift (v j) (w j))
    (ht : ∀ j, rrEntryLift (t j) (T j)) (h : Fin 4) :
    rrEntryLift (rrFourMul d v t h) (rrFourMul D w T h) := by
  unfold rrFourMul
  apply rrEntryLift_sum
  intro j _
  exact rrEntryLift_mul (ht j) (rrFourIter_lift hd hv j.val h)

theorem rrFourPow_lift {d v : Fin 4 → ℂ} {D w : Fin 4 → RRField}
    (hd : ∀ j, rrEntryLift (d j) (D j))
    (hv : ∀ j, rrEntryLift (v j) (w j)) (n : ℕ) :
    ∀ j, rrEntryLift (rrFourPow d v n j) (rrFourPow D w n j) := by
  induction n with
  | zero =>
    intro j
    fin_cases j
    · exact rrEntryLift_one
    · exact rrEntryLift_zero
    · exact rrEntryLift_zero
    · exact rrEntryLift_zero
  | succ n ih => exact rrFourMul_lift hd ih hv

theorem rrSixMul_lift {c d : ℂ} {C D : RRField}
    {v t : Fin 6 → ℂ} {w T : Fin 6 → RRField}
    (hc : rrEntryLift c C) (hd : rrEntryLift d D)
    (hv : ∀ j, rrEntryLift (v j) (w j))
    (ht : ∀ j, rrEntryLift (t j) (T j)) (h : Fin 6) :
    rrEntryLift (rrSixMul c d v t h) (rrSixMul C D w T h) := by
  unfold rrSixMul
  apply rrEntryLift_sum
  intro j _
  exact rrEntryLift_mul (ht j) (rrSixIter_lift hc hd hv j.val h)

theorem rrSixPow_lift {c d : ℂ} {C D : RRField}
    {v : Fin 6 → ℂ} {w : Fin 6 → RRField}
    (hc : rrEntryLift c C) (hd : rrEntryLift d D)
    (hv : ∀ j, rrEntryLift (v j) (w j)) (n : ℕ) :
    ∀ j, rrEntryLift (rrSixPow c d v n j) (rrSixPow C D w n j) := by
  induction n with
  | zero =>
    intro j
    fin_cases j
    · exact rrEntryLift_one
    · exact rrEntryLift_zero
    · exact rrEntryLift_zero
    · exact rrEntryLift_zero
    · exact rrEntryLift_zero
    · exact rrEntryLift_zero
  | succ n ih => exact rrSixMul_lift hc hd ih hv

#print axioms rrFourPow_lift
#print axioms rrSixPow_lift


theorem rrEntryLift_nat (n : ℕ) : rrEntryLift (n : ℂ) (n : RRField) := by
  simpa using rrEntryLift_integral (n : RRIntegralRing)

theorem rrEntryLift_two : rrEntryLift (2 : ℂ) (2 : RRField) := by
  simpa using rrEntryLift_nat 2

theorem rrEntryLift_half : rrEntryLift (2 : ℂ)⁻¹ (2 : RRField)⁻¹ :=
  rrEntryLift_inv rrEntryLift_two (by norm_num) (by decide)

theorem rrEntryLift_divTwo {z : ℂ} {w : RRField} (h : rrEntryLift z w) :
    rrEntryLift (z/2) (w/2) := by
  simpa only [div_eq_mul_inv] using rrEntryLift_mul h rrEntryLift_half

theorem rrFourJetD_lift {u m : ℂ} {U M : RRField}
    (hu : rrEntryLift u U) (hm : rrEntryLift m M) (j : Fin 4) :
    rrEntryLift (rrFourJetD u m j) (rrFourJetD U M j) := by
  have h2 := rrEntryLift_pow hu 2
  have hh := rrEntryLift_divTwo h2
  fin_cases j
  · exact hh
  · exact rrEntryLift_mul hm (rrEntryLift_add (rrEntryLift_add rrEntryLift_one hu) hh)
  · exact rrEntryLift_mul (rrEntryLift_pow hm 2)
      (rrEntryLift_add (rrEntryLift_add rrEntryLift_two hu) hh)
  · exact rrEntryLift_mul (rrEntryLift_pow hm 3) (rrEntryLift_add hu h2)

theorem rrFourJetZ_lift {u m : ℂ} {U M : RRField}
    (hu : rrEntryLift u U) (hm : rrEntryLift m M) (j : Fin 4) :
    rrEntryLift (rrFourJetZ u m j) (rrFourJetZ U M j) := by
  have h2 := rrEntryLift_pow hu 2
  have hh := rrEntryLift_divTwo h2
  have h3 : rrEntryLift (3 : ℂ) (3 : RRField) := by simpa using rrEntryLift_nat 3
  have ht := rrEntryLift_divTwo (rrEntryLift_mul h3 hu)
  fin_cases j
  · exact rrEntryLift_sub (rrEntryLift_sub (rrEntryLift_neg rrEntryLift_one)
      (rrEntryLift_divTwo hu)) hh
  · exact rrEntryLift_mul hm (rrEntryLift_sub
      (rrEntryLift_sub (rrEntryLift_neg rrEntryLift_two) ht) h2)
  · exact rrEntryLift_mul (rrEntryLift_pow hm 2) (rrEntryLift_sub
      (rrEntryLift_sub (rrEntryLift_neg rrEntryLift_one) ht) h2)
  · exact rrEntryLift_mul (rrEntryLift_pow hm 3)
      (rrEntryLift_sub (rrEntryLift_neg rrEntryLift_one) hh)

theorem rrFourMonomialCoeff_lift {d z : Fin 4 → ℂ} {D Z : Fin 4 → RRField}
    (hd : ∀ j, rrEntryLift (d j) (D j))
    (hz : ∀ j, rrEntryLift (z j) (Z j)) (a b : ℕ) (h : Fin 4) :
    rrEntryLift (rrFourMonomialCoeff d z a b h)
      (rrFourMonomialCoeff D Z a b h) :=
  rrFourIter_lift hd (rrFourPow_lift hd hz b) a h

#print axioms rrFourJetD_lift
#print axioms rrFourJetZ_lift
#print axioms rrFourMonomialCoeff_lift


set_option maxHeartbeats 400000
set_option maxRecDepth 2048

theorem rrQuarticComputable_lift {u : ℂ} {U : RRField}
    (hu : rrEntryLift u U) (g h a b : ℕ) :
    rrEntryLift (rrQuarticComputable u g h a b)
      (rrQuarticComputable U g h a b) := by
  let m : ℂ := if g = 6 then 1 else -1
  let M : RRField := if g = 6 then 1 else -1
  have hm : rrEntryLift m M := by
    dsimp [m, M]
    split_ifs
    · exact rrEntryLift_one
    · exact rrEntryLift_neg rrEntryLift_one
  have hd := rrFourJetD_lift hu hm
  have hz := rrFourJetZ_lift hu hm
  by_cases h4 : h < 4
  · simp only [rrQuarticComputable, dif_pos h4]
    exact rrFourMonomialCoeff_lift hd hz a b _
  · by_cases hr : h-4 < 4
    · simp only [rrQuarticComputable, dif_neg h4, dif_pos hr]
      exact rrEntryLift_add
        (rrEntryLift_mul (rrEntryLift_mul rrEntryLift_two (rrEntryLift_nat a))
          (rrFourMonomialCoeff_lift hd hz (a-1) (b+2) _))
        (rrEntryLift_mul (rrEntryLift_nat b)
          (rrFourMonomialCoeff_lift hd hz (a+5) (b-1) _))
    · simp only [rrQuarticComputable, dif_neg h4, dif_neg hr]
      exact rrEntryLift_zero

#print axioms rrQuarticComputable_lift


theorem rrWeierstrassComputable_lift {u i : ℂ} {U I : RRField}
    (hu : rrEntryLift u U) (hi : rrEntryLift i I) (g h a b : ℕ) :
    rrEntryLift (rrWeierstrassComputable u i g h a b)
      (rrWeierstrassComputable U I g h a b) := by
  have hc := rrEntryLift_divTwo (rrEntryLift_mul (rrEntryLift_pow hu 2) hi)
  have hp : rrEntryLift (if g = 2 then 0 else u^2*i/2)
      (if g = 2 then 0 else U^2*I/2) := by
    split_ifs
    · exact rrEntryLift_zero
    · exact hc
  have hq : rrEntryLift (if g = 2 then -((u^2*i/2)^2) else (u^2*i/2)^2)
      (if g = 2 then -((U^2*I/2)^2) else (U^2*I/2)^2) := by
    split_ifs
    · exact rrEntryLift_neg (rrEntryLift_pow hc 2)
    · exact rrEntryLift_pow hc 2
  have hv : ∀ j : Fin 2, rrEntryLift ((![1,0] : Fin 2 → ℂ) j)
      ((![1,0] : Fin 2 → RRField) j) := by
    intro j
    fin_cases j
    · exact rrEntryLift_one
    · exact rrEntryLift_zero
  by_cases he : h/2 = (a+b)%3
  · simp only [rrWeierstrassComputable, if_pos he]
    exact rrEntryLift_mul (rrEntryLift_pow rrEntryLift_two ((a+b)/3))
      (rrTwoIter_lift hp hq hv (3*((a+b)/3)+b) _)
  · simp only [rrWeierstrassComputable, if_neg he]
    exact rrEntryLift_zero

#print axioms rrWeierstrassComputable_lift


theorem rrSimpleJet_lift {u : ℂ} {U : RRField}
    (hu : rrEntryLift u U) (g h a b : ℕ) :
    rrEntryLift (rrSimpleJet u g h a b) (rrSimpleJet U g h a b) := by
  by_cases hg0 : g = 0
  · by_cases ha : a = h
    · simpa only [rrSimpleJet, if_pos hg0, if_pos ha] using
        rrEntryLift_pow (rrEntryLift_divTwo (rrEntryLift_neg hu)) b
    · simp only [rrSimpleJet, if_pos hg0, if_neg ha]
      exact rrEntryLift_zero
  · by_cases hg1 : g = 1
    · by_cases ha : 23-a-2*b = h
      · simpa only [rrSimpleJet, if_neg hg0, if_pos hg1, if_pos ha] using
          rrEntryLift_pow (rrEntryLift_divTwo hu) b
      · simp only [rrSimpleJet, if_neg hg0, if_pos hg1, if_neg ha]
        exact rrEntryLift_zero
    · by_cases hg4 : g = 4
      · by_cases hb : b = h
        · simpa only [rrSimpleJet, if_neg hg0, if_neg hg1, if_pos hg4, if_pos hb] using
            rrEntryLift_pow (rrEntryLift_neg rrEntryLift_one) a
        · simp only [rrSimpleJet, if_neg hg0, if_neg hg1, if_pos hg4, if_neg hb]
          exact rrEntryLift_zero
      · by_cases hg5 : g = 5
        · simp only [rrSimpleJet, if_neg hg0, if_neg hg1, if_neg hg4, if_pos hg5]
          split_ifs <;> first | exact rrEntryLift_zero | exact rrEntryLift_one | exact rrEntryLift_neg rrEntryLift_one
        · simp only [rrSimpleJet, if_neg hg0, if_neg hg1, if_neg hg4, if_neg hg5]
          split_ifs <;> first | exact rrEntryLift_zero | exact rrEntryLift_one

theorem rrFixedComputable_lift {u i : ℂ} {U I : RRField}
    (hu : rrEntryLift u U) (hi : rrEntryLift i I) (g h a b : ℕ) :
    rrEntryLift (rrFixedComputable u i g h a b)
      (rrFixedComputable U I g h a b) := by
  by_cases hg : g = 2 ∨ g = 3
  · simpa only [rrFixedComputable, if_pos hg] using
      rrWeierstrassComputable_lift hu hi g h a b
  · by_cases hq : g = 6 ∨ g = 7
    · simpa only [rrFixedComputable, if_neg hg, if_pos hq] using
        rrQuarticComputable_lift hu g h a b
    · simpa only [rrFixedComputable, if_neg hg, if_neg hq] using
        rrSimpleJet_lift hu g h a b

theorem rrFixedJet_lift {u i : ℂ} {U I : RRField}
    (hu : rrEntryLift u U) (hi : rrEntryLift i I) (g h a b : ℕ)
    (hh : h < 8) :
    rrEntryLift (rrFixedJet u i g h a b) (rrFixedJet U I g h a b) := by
  rw [rrFixedComputable_eq u i g h a b hh, rrFixedComputable_eq U I g h a b hh]
  exact rrFixedComputable_lift hu hi g h a b

#print axioms rrSimpleJet_lift
#print axioms rrFixedComputable_lift
#print axioms rrFixedJet_lift


theorem rrEntryLift_div {z t : ℂ} {w v : RRField}
    (h : rrEntryLift z w) (k : rrEntryLift t v) (ht : t ≠ 0) (hv : v ≠ 0) :
    rrEntryLift (z/t) (w/v) := by
  simpa only [div_eq_mul_inv] using rrEntryLift_mul h (rrEntryLift_inv k ht hv)

theorem rrVariableFirstCoeff_lift {x y : ℂ} {X Y : RRField}
    (hx : rrEntryLift x X) (hy : rrEntryLift y Y) (h a b : ℕ) :
    rrEntryLift (rrVariableFirstCoeff x y h a b)
      (rrVariableFirstCoeff X Y h a b) := by
  by_cases hh : a % 3 = h
  · simpa only [rrVariableFirstCoeff, if_pos hh] using
      rrEntryLift_mul (rrEntryLift_pow (rrEntryLift_neg hy) (a/3)) (rrEntryLift_pow hx b)
  · simp only [rrVariableFirstCoeff, if_neg hh]
    exact rrEntryLift_zero

theorem rrVariableSecondCoeff_lift {x y : ℂ} {X Y : RRField}
    (hx : rrEntryLift x X) (hy : rrEntryLift y Y)
    (hy0 : y ≠ 0) (hY0 : Y ≠ 0) (h a b : ℕ) :
    rrEntryLift (rrVariableSecondCoeff x y h a b)
      (rrVariableSecondCoeff X Y h a b) :=
  rrVariableFirstCoeff_lift (rrEntryLift_neg hx) (rrEntryLift_inv hy hy0 hY0) h (a+2*b) b

theorem rrSixBottomVec_lift {c d : ℂ} {C D : RRField}
    (hc : rrEntryLift c C) (hd : rrEntryLift d D) (j : Fin 6) :
    rrEntryLift (rrSixBottomVec c d j) (rrSixBottomVec C D j) := by
  have h4 : rrEntryLift (4 : ℂ) (4 : RRField) := by simpa using rrEntryLift_nat 4
  have hdiv : ∀ {z : ℂ} {w : RRField}, rrEntryLift z w → rrEntryLift (z/4) (w/4) :=
    fun h => rrEntryLift_div h h4 (by norm_num) (by decide)
  fin_cases j
  · exact hdiv (rrEntryLift_sub (rrEntryLift_neg hd) rrEntryLift_one)
  · exact rrEntryLift_zero
  · exact rrEntryLift_zero
  · exact hdiv (rrEntryLift_neg hc)
  · exact rrEntryLift_zero
  · exact rrEntryLift_zero

theorem rrSixInverseVec_lift {c d : ℂ} {C D : RRField}
    (hc : rrEntryLift c C) (hd : rrEntryLift d D)
    (hd0 : d ≠ 0) (hD0 : D ≠ 0) (j : Fin 6) :
    rrEntryLift (rrSixInverseVec c d j) (rrSixInverseVec C D j) := by
  have hi := rrEntryLift_neg (rrEntryLift_inv hd hd0 hD0)
  fin_cases j
  · exact rrEntryLift_zero
  · exact rrEntryLift_mul hi hc
  · exact rrEntryLift_zero
  · exact rrEntryLift_zero
  · exact hi
  · exact rrEntryLift_zero

theorem rrSixZVec_lift {c d k : ℂ} {C D K : RRField}
    (hc : rrEntryLift c C) (hd : rrEntryLift d D) (hk : rrEntryLift k K)
    (hd0 : d ≠ 0) (hD0 : D ≠ 0) (j : Fin 6) :
    rrEntryLift (rrSixZVec c d k j) (rrSixZVec C D K j) := by
  have hs : ∀ i : Fin 6, rrEntryLift ((![k,0,0,0,0,0] : Fin 6 → ℂ) i)
      ((![K,0,0,0,0,0] : Fin 6 → RRField) i) := by
    intro i
    fin_cases i
    · exact hk
    · exact rrEntryLift_zero
    · exact rrEntryLift_zero
    · exact rrEntryLift_zero
    · exact rrEntryLift_zero
    · exact rrEntryLift_zero
  exact rrSixMul_lift hc hd hs
    (rrSixMul_lift hc hd (rrSixBottomVec_lift hc hd)
      (rrSixInverseVec_lift hc hd hd0 hD0)) j

theorem rrSixVariableCoeff_lift {c d k : ℂ} {C D K : RRField}
    (hc : rrEntryLift c C) (hd : rrEntryLift d D) (hk : rrEntryLift k K)
    (hd0 : d ≠ 0) (hD0 : D ≠ 0) (h : Fin 6) (a b : ℕ) :
    rrEntryLift (rrSixVariableCoeff c d k h a b)
      (rrSixVariableCoeff C D K h a b) :=
  rrSixIter_lift hc hd (rrSixPow_lift hc hd (rrSixZVec_lift hc hd hk hd0 hD0) b) a h

#print axioms rrVariableFirstCoeff_lift
#print axioms rrVariableSecondCoeff_lift
#print axioms rrSixVariableCoeff_lift


/-- The actual active chart denominators, on both realizations. -/
def rrActiveUnits {K : Type*} [Field K] (x y : Fin 4 → K) : Prop :=
  y 1 ≠ 0 ∧ x 2 ≠ 0 ∧ 2+y 3 ≠ 0 ∧ 2-y 3 ≠ 0

theorem rrVariableCoeffComputable_lift
    {x y : Fin 4 → ℂ} {X Y : Fin 4 → RRField}
    (hx : ∀ j, rrEntryLift (x j) (X j))
    (hy : ∀ j, rrEntryLift (y j) (Y j))
    (hu : rrActiveUnits x y) (hU : rrActiveUnits X Y)
    (g : Fin 4) (h a b : ℕ) :
    rrEntryLift (rrVariableCoeffComputable x y g h a b)
      (rrVariableCoeffComputable X Y g h a b) := by
  obtain ⟨hy1,hx2,hyp,hym⟩ := hu
  obtain ⟨hY1,hX2,hYp,hYm⟩ := hU
  by_cases hg0 : g.val = 0
  · simpa only [rrVariableCoeffComputable, if_pos hg0] using
      rrVariableFirstCoeff_lift (hx 0) (hy 0) h a b
  · by_cases hg1 : g.val = 1
    · simpa only [rrVariableCoeffComputable, if_neg hg0, if_pos hg1] using
        rrVariableSecondCoeff_lift (hx 1) (hy 1) hy1 hY1 h a b
    · by_cases hh : h < 6
      · by_cases hg2 : g.val = 2
        · simp only [rrVariableCoeffComputable, if_neg hg0, if_neg hg1, dif_pos hh, if_pos hg2]
          exact rrSixVariableCoeff_lift (rrEntryLift_mul rrEntryLift_two (hy 2))
            rrEntryLift_one (rrEntryLift_inv (hx 2) hx2 hX2)
            one_ne_zero one_ne_zero ⟨h,hh⟩ a b
        · simp only [rrVariableCoeffComputable, if_neg hg0, if_neg hg1, dif_pos hh, if_neg hg2]
          exact rrSixVariableCoeff_lift rrEntryLift_zero
            (rrEntryLift_div (rrEntryLift_sub rrEntryLift_two (hy 3))
              (rrEntryLift_add rrEntryLift_two (hy 3)) hyp hYp)
            (hx 3) (div_ne_zero hym hyp) (div_ne_zero hYm hYp) ⟨h,hh⟩ a b
      · simp only [rrVariableCoeffComputable, if_neg hg0, if_neg hg1, dif_neg hh]
        exact rrEntryLift_zero

theorem rrChartEntryComputable_lift {u i : ℂ} {U I : RRField}
    {x y : Fin 4 → ℂ} {X Y : Fin 4 → RRField}
    (hu : rrEntryLift u U) (hi : rrEntryLift i I)
    (hx : ∀ j, rrEntryLift (x j) (X j))
    (hy : ∀ j, rrEntryLift (y j) (Y j))
    (ha : rrActiveUnits x y) (hA : rrActiveUnits X Y)
    (n : ℕ) (r m : ℕ × ℕ) :
    rrEntryLift (rrChartEntryComputable u i x y n r m)
      (rrChartEntryComputable U I X Y n r m) := by
  by_cases hf : r.1 < 9
  · simp only [rrChartEntryComputable, if_pos hf]
    exact rrFixedComputable_lift hu hi r.1 r.2 _ m.2
  · by_cases hv : r.1-9 < 4
    · simp only [rrChartEntryComputable, if_neg hf, dif_pos hv]
      exact rrVariableCoeffComputable_lift hx hy ha hA ⟨r.1-9,hv⟩ r.2 m.1 m.2
    · simp only [rrChartEntryComputable, if_neg hf, dif_neg hv]
      exact rrEntryLift_zero

theorem rrChartMatrixComputable_lift {u i : ℂ} {U I : RRField}
    {x y : Fin 4 → ℂ} {X Y : Fin 4 → RRField}
    (hu : rrEntryLift u U) (hi : rrEntryLift i I)
    (hx : ∀ j, rrEntryLift (x j) (X j))
    (hy : ∀ j, rrEntryLift (y j) (Y j))
    (ha : rrActiveUnits x y) (hA : rrActiveUnits X Y)
    (b : RRLabel) (r : Fin (rrRowCount (rrN b)))
    (j : Fin (rrColumnCount (rrN b))) :
    rrEntryLift (rrChartMatrixComputable u i x y b r j)
      (rrChartMatrixComputable U I X Y b r j) :=
  rrChartEntryComputable_lift hu hi hx hy ha hA (rrN b)
    ((rrChartRows b).getD r.val (0,0)) ((rrMonomials (rrN b)).getD j.val (0,0))

#print axioms rrVariableCoeffComputable_lift
#print axioms rrChartMatrixComputable_lift


/-- A zero complex lift necessarily reduces to zero in the sample field. -/
theorem rrEntryLift_zero_left {z : ℂ} {w : RRField}
    (h : rrEntryLift z w) (hz : z = 0) : w = 0 := by
  obtain ⟨a,d,hd,hd',ha,ha'⟩ := h
  have ha0 : rrComplexEmbedding a = 0 := by rw [ha,hz,mul_zero]
  have ha1 := (rrComplexEmbedding_eq_zero a).mp ha0
  have hh : rrQuotientEval d * w = 0 := by
    rw [← ha',ha1,map_zero]
  exact (mul_eq_zero.mp hh).resolve_left hd'

/-- Finite products preserve common fraction lifts. -/
theorem rrEntryLift_prod {J : Type*} (s : Finset J)
    (z : J → ℂ) (w : J → RRField)
    (h : ∀ j ∈ s, rrEntryLift (z j) (w j)) :
    rrEntryLift (∏ j ∈ s, z j) (∏ j ∈ s, w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rrEntryLift_one
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact rrEntryLift_mul (h j (Finset.mem_insert_self _ _))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

/-- Determinants preserve the common fraction relation directly,
without choosing a global clearing denominator. -/
theorem rrEntryLift_det {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin n) RRField)
    (h : ∀ r j, rrEntryLift (A r j) (B r j)) :
    rrEntryLift A.det B.det := by
  classical
  rw [Matrix.det_apply, Matrix.det_apply]
  apply rrEntryLift_sum
  intro σ _
  change rrEntryLift ((Equiv.Perm.sign σ : ℤ) • (∏ j, A (σ j) j))
    ((Equiv.Perm.sign σ : ℤ) • (∏ j, B (σ j) j))
  rw [zsmul_eq_mul, zsmul_eq_mul]
  apply rrEntryLift_mul
  · simpa using rrEntryLift_integral
      ((↑(Equiv.Perm.sign σ) : ℤ) : RRIntegralRing)
  · apply rrEntryLift_prod
    intro j _
    exact h (σ j) j

theorem rrActualLeading_det_of_lifts
    {u i : ℂ} {x y : Fin 4 → ℂ}
    (hu : rrEntryLift u 42704) (hi : rrEntryLift i 17682)
    (hx : ∀ j, rrEntryLift (x j) (rrPoints j).1)
    (hy : ∀ j, rrEntryLift (y j) (rrPoints j).2)
    (ha : rrActiveUnits x y)
    (hA : rrActiveUnits (fun j => (rrPoints j).1) (fun j => (rrPoints j).2))
    (b : RRLabel) :
    Matrix.det (fun r j => rrChartMatrixComputable u i x y b r (rrLeadingCols b j) :
      Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) ℂ) ≠ 0 := by
  intro hz
  have hh := rrEntryLift_det
    (fun r j => rrChartMatrixComputable u i x y b r (rrLeadingCols b j))
    (rrSamplePivot b (rrLeadingCols b))
    (fun r j => rrChartMatrixComputable_lift hu hi hx hy ha hA b r (rrLeadingCols b j))
  exact rrAllLeadingPivots b (rrEntryLift_zero_left hh hz)

#print axioms rrEntryLift_det
#print axioms rrActualLeading_det_of_lifts


theorem rrSampleActiveUnits :
    rrActiveUnits (fun j => (rrPoints j).1) (fun j => (rrPoints j).2) := by
  unfold rrActiveUnits
  decide

theorem rrEntryLift_nonzero_of_sample {z : ℂ} {w : RRField}
    (h : rrEntryLift z w) (hw : w ≠ 0) : z ≠ 0 := by
  intro hz
  exact hw (rrEntryLift_zero_left h hz)

#print axioms rrSampleActiveUnits
#print axioms rrEntryLift_nonzero_of_sample


theorem rrActiveUnits_of_sample_lifts {x y : Fin 4 → ℂ}
    (hx : ∀ j, rrEntryLift (x j) (rrPoints j).1)
    (hy : ∀ j, rrEntryLift (y j) (rrPoints j).2) :
    rrActiveUnits x y := by
  obtain ⟨h1,h2,h3,h4⟩ := rrSampleActiveUnits
  exact ⟨rrEntryLift_nonzero_of_sample (hy 1) h1,
    rrEntryLift_nonzero_of_sample (hx 2) h2,
    rrEntryLift_nonzero_of_sample (rrEntryLift_add rrEntryLift_two (hy 3)) h3,
    rrEntryLift_nonzero_of_sample (rrEntryLift_sub rrEntryLift_two (hy 3)) h4⟩

theorem rrActualLeading_det_of_coordinate_lifts
    {u i : ℂ} {x y : Fin 4 → ℂ}
    (hu : rrEntryLift u 42704) (hi : rrEntryLift i 17682)
    (hx : ∀ j, rrEntryLift (x j) (rrPoints j).1)
    (hy : ∀ j, rrEntryLift (y j) (rrPoints j).2)
    (b : RRLabel) :
    Matrix.det (fun r j => rrChartMatrixComputable u i x y b r (rrLeadingCols b j) :
      Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) ℂ) ≠ 0 :=
  rrActualLeading_det_of_lifts hu hi hx hy (rrActiveUnits_of_sample_lifts hx hy)
    rrSampleActiveUnits b

#print axioms rrActualLeading_det_of_coordinate_lifts


theorem rrRootLift : rrEntryLift (rrRealRoot : ℂ) 42704 := by
  simpa [rrComplexEmbedding, rrU, rrTargetMap_mk, rrTargetEval,
    rrQuotientEval_mk, rrIntegralEval] using rrEntryLift_integral rrU

theorem rrImaginaryLift : rrEntryLift Complex.I 17682 := by
  simpa [rrComplexEmbedding, rrI, rrTargetMap_mk, rrTargetEval,
    rrQuotientEval_mk, rrIntegralEval] using rrEntryLift_integral rrI

/-- The actual characteristic-zero matrix, with fixed constants discharged.
The active points must still be supplied by a valid geometric lift. -/
theorem rrActualLeading_det_of_active_lifts
    {x y : Fin 4 → ℂ}
    (hx : ∀ j, rrEntryLift (x j) (rrPoints j).1)
    (hy : ∀ j, rrEntryLift (y j) (rrPoints j).2)
    (b : RRLabel) :
    Matrix.det (fun r j => rrChartMatrix (rrRealRoot : ℂ) Complex.I x y b r
      (rrLeadingCols b j) :
      Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) ℂ) ≠ 0 := by
  rw [rrChartMatrixComputable_eq]
  exact rrActualLeading_det_of_coordinate_lifts rrRootLift rrImaginaryLift hx hy b

#print axioms rrRootLift
#print axioms rrImaginaryLift
#print axioms rrActualLeading_det_of_active_lifts


/-- Integer representatives give a common nonzero pivot witness for the
ambient affine coordinate space. This does not impose the elliptic equations. -/
def rrAmbientX (j : Fin 4) : ℂ := ((rrPoints j).1.val : ℂ)
def rrAmbientY (j : Fin 4) : ℂ := ((rrPoints j).2.val : ℂ)

theorem rrAmbientX_lift (j : Fin 4) :
    rrEntryLift (rrAmbientX j) (rrPoints j).1 := by
  unfold rrAmbientX
  simpa using rrEntryLift_nat (rrPoints j).1.val

theorem rrAmbientY_lift (j : Fin 4) :
    rrEntryLift (rrAmbientY j) (rrPoints j).2 := by
  unfold rrAmbientY
  simpa using rrEntryLift_nat (rrPoints j).2.val

theorem rrAmbient_allLeading :
    ∀ b : RRLabel,
    Matrix.det (fun r j => rrChartMatrix (rrRealRoot : ℂ) Complex.I
      rrAmbientX rrAmbientY b r (rrLeadingCols b j) :
      Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) ℂ) ≠ 0 :=
  rrActualLeading_det_of_active_lifts rrAmbientX_lift rrAmbientY_lift

/-- A joint witness on the elliptic locus is strictly stronger than an
ambient witness. Record the actual geometric equations for the next stage. -/
def rrEllipticLocus {K : Type*} [Field K] (x y : Fin 4 → K) : Prop :=
  ∀ j : Fin 4, let k : K := if j.val < 3 then 4 else 1
    (k*y j)^2 = (k*x j)^3 + (if j.val < 3 then 16 else 4)

theorem rrSampleEllipticLocus :
    rrEllipticLocus (fun j => (rrPoints j).1) (fun j => (rrPoints j).2) := by
  unfold rrEllipticLocus
  decide

#print axioms rrAmbient_allLeading
#print axioms rrSampleEllipticLocus


/-- Extension-ring version of the verified matrix transfer. -/
def rrExtendedLift {R : Type*} [CommRing R] (f : R →+* ℂ) (g : R →+* RRField)
    (z : ℂ) (w : RRField) : Prop :=
  ∃ a d : R, f d ≠ 0 ∧ g d ≠ 0 ∧ f a = f d * z ∧ g a = g d * w

section ExtendedLift
variable {R : Type*} [CommRing R] {f : R →+* ℂ} {g : R →+* RRField}
local notation "rrRel" => rrExtendedLift f g

theorem rrEntryLift_integral_ext (a : R) :
    rrRel (f a) (g a) := by
  refine ⟨a, 1, ?_, ?_, ?_, ?_⟩ <;> simp

theorem rrEntryLift_add_ext {z t : ℂ} {w v : RRField}
    (h : rrRel z w) (k : rrRel t v) :
    rrRel (z+t) (w+v) := by
  obtain ⟨a,d,hd,hd',ha,ha'⟩ := h
  obtain ⟨b,e,he,he',hb,hb'⟩ := k
  refine ⟨a*e+b*d,d*e,?_,?_,?_,?_⟩
  · simpa only [map_mul] using mul_ne_zero hd he
  · simpa only [map_mul] using mul_ne_zero hd' he'
  · simp only [map_add, map_mul, ha, hb]
    ring
  · simp only [map_add, map_mul, ha', hb']
    ring

theorem rrEntryLift_mul_ext {z t : ℂ} {w v : RRField}
    (h : rrRel z w) (k : rrRel t v) :
    rrRel (z*t) (w*v) := by
  obtain ⟨a,d,hd,hd',ha,ha'⟩ := h
  obtain ⟨b,e,he,he',hb,hb'⟩ := k
  refine ⟨a*b,d*e,?_,?_,?_,?_⟩
  · simpa only [map_mul] using mul_ne_zero hd he
  · simpa only [map_mul] using mul_ne_zero hd' he'
  · simp only [map_mul, ha, hb]
    ring
  · simp only [map_mul, ha', hb']
    ring





theorem rrEntryLift_neg_ext {z : ℂ} {w : RRField} (h : rrRel z w) :
    rrRel (-z) (-w) := by
  obtain ⟨a,d,hd,hd',ha,ha'⟩ := h
  refine ⟨-a,d,hd,hd',?_,?_⟩
  · simp only [map_neg, ha, mul_neg]
  · simp only [map_neg, ha', mul_neg]

theorem rrEntryLift_sub_ext {z t : ℂ} {w v : RRField}
    (h : rrRel z w) (k : rrRel t v) :
    rrRel (z-t) (w-v) := by
  simpa only [sub_eq_add_neg] using rrEntryLift_add_ext h (rrEntryLift_neg_ext k)

theorem rrEntryLift_pow_ext {z : ℂ} {w : RRField} (h : rrRel z w)
    (n : ℕ) : rrRel (z^n) (w^n) := by
  induction n with
  | zero =>
    simpa using rrEntryLift_integral_ext (1 : R)
  | succ n ih =>
    simpa only [pow_succ] using rrEntryLift_mul_ext ih h

theorem rrEntryLift_inv_ext {z : ℂ} {w : RRField}
    (h : rrRel z w) (hz : z ≠ 0) (hw : w ≠ 0) :
    rrRel z⁻¹ w⁻¹ := by
  obtain ⟨a,d,hd,hd',ha,ha'⟩ := h
  refine ⟨d,a,?_,?_,?_,?_⟩
  · rw [ha]
    exact mul_ne_zero hd hz
  · rw [ha']
    exact mul_ne_zero hd' hw
  · rw [ha, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  · rw [ha', mul_assoc, mul_inv_cancel₀ hw, mul_one]





theorem rrTwoStep_lift_ext {p q : ℂ} {P Q : RRField}
    {v : Fin 2 → ℂ} {w : Fin 2 → RRField}
    (hp : rrRel p P) (hq : rrRel q Q)
    (hv : ∀ j, rrRel (v j) (w j)) (j : Fin 2) :
    rrRel (rrTwoStep p q v j) (rrTwoStep P Q w j) := by
  fin_cases j
  · exact rrEntryLift_mul_ext (rrEntryLift_neg_ext hq) (hv 1)
  · exact rrEntryLift_sub_ext (hv 0) (rrEntryLift_mul_ext hp (hv 1))

theorem rrTwoIter_lift_ext {p q : ℂ} {P Q : RRField}
    {v : Fin 2 → ℂ} {w : Fin 2 → RRField}
    (hp : rrRel p P) (hq : rrRel q Q)
    (hv : ∀ j, rrRel (v j) (w j)) (n : ℕ) :
    ∀ j, rrRel (rrTwoIter p q v n j) (rrTwoIter P Q w n j) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact rrTwoStep_lift_ext hp hq ih

theorem rrFourStep_lift_ext {d v : Fin 4 → ℂ} {D w : Fin 4 → RRField}
    (hd : ∀ j, rrRel (d j) (D j))
    (hv : ∀ j, rrRel (v j) (w j)) (j : Fin 4) :
    rrRel (rrFourStep d v j) (rrFourStep D w j) := by
  fin_cases j
  · exact rrEntryLift_mul_ext (rrEntryLift_neg_ext (hd 0)) (hv 3)
  · exact rrEntryLift_sub_ext (hv 0) (rrEntryLift_mul_ext (hd 1) (hv 3))
  · exact rrEntryLift_sub_ext (hv 1) (rrEntryLift_mul_ext (hd 2) (hv 3))
  · exact rrEntryLift_sub_ext (hv 2) (rrEntryLift_mul_ext (hd 3) (hv 3))

theorem rrFourIter_lift_ext {d v : Fin 4 → ℂ} {D w : Fin 4 → RRField}
    (hd : ∀ j, rrRel (d j) (D j))
    (hv : ∀ j, rrRel (v j) (w j)) (n : ℕ) :
    ∀ j, rrRel (rrFourIter d v n j) (rrFourIter D w n j) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact rrFourStep_lift_ext hd ih

theorem rrSixStep_lift_ext {c d : ℂ} {C D : RRField}
    {v : Fin 6 → ℂ} {w : Fin 6 → RRField}
    (hc : rrRel c C) (hd : rrRel d D)
    (hv : ∀ j, rrRel (v j) (w j)) (j : Fin 6) :
    rrRel (rrSixStep c d v j) (rrSixStep C D w j) := by
  fin_cases j
  · exact rrEntryLift_mul_ext (rrEntryLift_neg_ext hd) (hv 5)
  · exact hv 0
  · exact hv 1
  · exact rrEntryLift_sub_ext (hv 2) (rrEntryLift_mul_ext hc (hv 5))
  · exact hv 3
  · exact hv 4

theorem rrSixIter_lift_ext {c d : ℂ} {C D : RRField}
    {v : Fin 6 → ℂ} {w : Fin 6 → RRField}
    (hc : rrRel c C) (hd : rrRel d D)
    (hv : ∀ j, rrRel (v j) (w j)) (n : ℕ) :
    ∀ j, rrRel (rrSixIter c d v n j) (rrSixIter C D w n j) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact rrSixStep_lift_ext hc hd ih






theorem rrEntryLift_zero_ext : rrRel 0 0 := by
  simpa using rrEntryLift_integral_ext (0 : R)

theorem rrEntryLift_one_ext : rrRel 1 1 := by
  simpa using rrEntryLift_integral_ext (1 : R)

theorem rrEntryLift_sum_ext {I : Type*} (s : Finset I)
    (z : I → ℂ) (w : I → RRField)
    (h : ∀ j ∈ s, rrRel (z j) (w j)) :
    rrRel (∑ j ∈ s, z j) (∑ j ∈ s, w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rrEntryLift_zero_ext
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact rrEntryLift_add_ext (h j (Finset.mem_insert_self _ _))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem rrFourMul_lift_ext {d v t : Fin 4 → ℂ} {D w T : Fin 4 → RRField}
    (hd : ∀ j, rrRel (d j) (D j))
    (hv : ∀ j, rrRel (v j) (w j))
    (ht : ∀ j, rrRel (t j) (T j)) (h : Fin 4) :
    rrRel (rrFourMul d v t h) (rrFourMul D w T h) := by
  unfold rrFourMul
  apply rrEntryLift_sum_ext
  intro j _
  exact rrEntryLift_mul_ext (ht j) (rrFourIter_lift_ext hd hv j.val h)

theorem rrFourPow_lift_ext {d v : Fin 4 → ℂ} {D w : Fin 4 → RRField}
    (hd : ∀ j, rrRel (d j) (D j))
    (hv : ∀ j, rrRel (v j) (w j)) (n : ℕ) :
    ∀ j, rrRel (rrFourPow d v n j) (rrFourPow D w n j) := by
  induction n with
  | zero =>
    intro j
    fin_cases j
    · exact rrEntryLift_one_ext
    · exact rrEntryLift_zero_ext
    · exact rrEntryLift_zero_ext
    · exact rrEntryLift_zero_ext
  | succ n ih => exact rrFourMul_lift_ext hd ih hv

theorem rrSixMul_lift_ext {c d : ℂ} {C D : RRField}
    {v t : Fin 6 → ℂ} {w T : Fin 6 → RRField}
    (hc : rrRel c C) (hd : rrRel d D)
    (hv : ∀ j, rrRel (v j) (w j))
    (ht : ∀ j, rrRel (t j) (T j)) (h : Fin 6) :
    rrRel (rrSixMul c d v t h) (rrSixMul C D w T h) := by
  unfold rrSixMul
  apply rrEntryLift_sum_ext
  intro j _
  exact rrEntryLift_mul_ext (ht j) (rrSixIter_lift_ext hc hd hv j.val h)

theorem rrSixPow_lift_ext {c d : ℂ} {C D : RRField}
    {v : Fin 6 → ℂ} {w : Fin 6 → RRField}
    (hc : rrRel c C) (hd : rrRel d D)
    (hv : ∀ j, rrRel (v j) (w j)) (n : ℕ) :
    ∀ j, rrRel (rrSixPow c d v n j) (rrSixPow C D w n j) := by
  induction n with
  | zero =>
    intro j
    fin_cases j
    · exact rrEntryLift_one_ext
    · exact rrEntryLift_zero_ext
    · exact rrEntryLift_zero_ext
    · exact rrEntryLift_zero_ext
    · exact rrEntryLift_zero_ext
    · exact rrEntryLift_zero_ext
  | succ n ih => exact rrSixMul_lift_ext hc hd ih hv





theorem rrEntryLift_nat_ext (n : ℕ) : rrRel (n : ℂ) (n : RRField) := by
  simpa using rrEntryLift_integral_ext (n : R)

theorem rrEntryLift_two_ext : rrRel (2 : ℂ) (2 : RRField) := by
  simpa using rrEntryLift_nat_ext 2

theorem rrEntryLift_half_ext : rrRel (2 : ℂ)⁻¹ (2 : RRField)⁻¹ :=
  rrEntryLift_inv_ext rrEntryLift_two_ext (by norm_num) (by decide)

theorem rrEntryLift_divTwo_ext {z : ℂ} {w : RRField} (h : rrRel z w) :
    rrRel (z/2) (w/2) := by
  simpa only [div_eq_mul_inv] using rrEntryLift_mul_ext h rrEntryLift_half_ext

theorem rrFourJetD_lift_ext {u m : ℂ} {U M : RRField}
    (hu : rrRel u U) (hm : rrRel m M) (j : Fin 4) :
    rrRel (rrFourJetD u m j) (rrFourJetD U M j) := by
  have h2 := rrEntryLift_pow_ext hu 2
  have hh := rrEntryLift_divTwo_ext h2
  fin_cases j
  · exact hh
  · exact rrEntryLift_mul_ext hm (rrEntryLift_add_ext (rrEntryLift_add_ext rrEntryLift_one_ext hu) hh)
  · exact rrEntryLift_mul_ext (rrEntryLift_pow_ext hm 2)
      (rrEntryLift_add_ext (rrEntryLift_add_ext rrEntryLift_two_ext hu) hh)
  · exact rrEntryLift_mul_ext (rrEntryLift_pow_ext hm 3) (rrEntryLift_add_ext hu h2)

theorem rrFourJetZ_lift_ext {u m : ℂ} {U M : RRField}
    (hu : rrRel u U) (hm : rrRel m M) (j : Fin 4) :
    rrRel (rrFourJetZ u m j) (rrFourJetZ U M j) := by
  have h2 := rrEntryLift_pow_ext hu 2
  have hh := rrEntryLift_divTwo_ext h2
  have h3 : rrRel (3 : ℂ) (3 : RRField) := by simpa using rrEntryLift_nat_ext 3
  have ht := rrEntryLift_divTwo_ext (rrEntryLift_mul_ext h3 hu)
  fin_cases j
  · exact rrEntryLift_sub_ext (rrEntryLift_sub_ext (rrEntryLift_neg_ext rrEntryLift_one_ext)
      (rrEntryLift_divTwo_ext hu)) hh
  · exact rrEntryLift_mul_ext hm (rrEntryLift_sub_ext
      (rrEntryLift_sub_ext (rrEntryLift_neg_ext rrEntryLift_two_ext) ht) h2)
  · exact rrEntryLift_mul_ext (rrEntryLift_pow_ext hm 2) (rrEntryLift_sub_ext
      (rrEntryLift_sub_ext (rrEntryLift_neg_ext rrEntryLift_one_ext) ht) h2)
  · exact rrEntryLift_mul_ext (rrEntryLift_pow_ext hm 3)
      (rrEntryLift_sub_ext (rrEntryLift_neg_ext rrEntryLift_one_ext) hh)

theorem rrFourMonomialCoeff_lift_ext {d z : Fin 4 → ℂ} {D Z : Fin 4 → RRField}
    (hd : ∀ j, rrRel (d j) (D j))
    (hz : ∀ j, rrRel (z j) (Z j)) (a b : ℕ) (h : Fin 4) :
    rrRel (rrFourMonomialCoeff d z a b h)
      (rrFourMonomialCoeff D Z a b h) :=
  rrFourIter_lift_ext hd (rrFourPow_lift_ext hd hz b) a h






set_option maxHeartbeats 400000
set_option maxRecDepth 2048

theorem rrQuarticComputable_lift_ext {u : ℂ} {U : RRField}
    (hu : rrRel u U) (g h a b : ℕ) :
    rrRel (rrQuarticComputable u g h a b)
      (rrQuarticComputable U g h a b) := by
  let m : ℂ := if g = 6 then 1 else -1
  let M : RRField := if g = 6 then 1 else -1
  have hm : rrRel m M := by
    dsimp [m, M]
    split_ifs
    · exact rrEntryLift_one_ext
    · exact rrEntryLift_neg_ext rrEntryLift_one_ext
  have hd := rrFourJetD_lift_ext hu hm
  have hz := rrFourJetZ_lift_ext hu hm
  by_cases h4 : h < 4
  · simp only [rrQuarticComputable, dif_pos h4]
    exact rrFourMonomialCoeff_lift_ext hd hz a b _
  · by_cases hr : h-4 < 4
    · simp only [rrQuarticComputable, dif_neg h4, dif_pos hr]
      exact rrEntryLift_add_ext
        (rrEntryLift_mul_ext (rrEntryLift_mul_ext rrEntryLift_two_ext (rrEntryLift_nat_ext a))
          (rrFourMonomialCoeff_lift_ext hd hz (a-1) (b+2) _))
        (rrEntryLift_mul_ext (rrEntryLift_nat_ext b)
          (rrFourMonomialCoeff_lift_ext hd hz (a+5) (b-1) _))
    · simp only [rrQuarticComputable, dif_neg h4, dif_neg hr]
      exact rrEntryLift_zero_ext




theorem rrWeierstrassComputable_lift_ext {u i : ℂ} {U I : RRField}
    (hu : rrRel u U) (hi : rrRel i I) (g h a b : ℕ) :
    rrRel (rrWeierstrassComputable u i g h a b)
      (rrWeierstrassComputable U I g h a b) := by
  have hc := rrEntryLift_divTwo_ext (rrEntryLift_mul_ext (rrEntryLift_pow_ext hu 2) hi)
  have hp : rrRel (if g = 2 then 0 else u^2*i/2)
      (if g = 2 then 0 else U^2*I/2) := by
    split_ifs
    · exact rrEntryLift_zero_ext
    · exact hc
  have hq : rrRel (if g = 2 then -((u^2*i/2)^2) else (u^2*i/2)^2)
      (if g = 2 then -((U^2*I/2)^2) else (U^2*I/2)^2) := by
    split_ifs
    · exact rrEntryLift_neg_ext (rrEntryLift_pow_ext hc 2)
    · exact rrEntryLift_pow_ext hc 2
  have hv : ∀ j : Fin 2, rrRel ((![1,0] : Fin 2 → ℂ) j)
      ((![1,0] : Fin 2 → RRField) j) := by
    intro j
    fin_cases j
    · exact rrEntryLift_one_ext
    · exact rrEntryLift_zero_ext
  by_cases he : h/2 = (a+b)%3
  · simp only [rrWeierstrassComputable, if_pos he]
    exact rrEntryLift_mul_ext (rrEntryLift_pow_ext rrEntryLift_two_ext ((a+b)/3))
      (rrTwoIter_lift_ext hp hq hv (3*((a+b)/3)+b) _)
  · simp only [rrWeierstrassComputable, if_neg he]
    exact rrEntryLift_zero_ext




theorem rrSimpleJet_lift_ext {u : ℂ} {U : RRField}
    (hu : rrRel u U) (g h a b : ℕ) :
    rrRel (rrSimpleJet u g h a b) (rrSimpleJet U g h a b) := by
  by_cases hg0 : g = 0
  · by_cases ha : a = h
    · simpa only [rrSimpleJet, if_pos hg0, if_pos ha] using
        rrEntryLift_pow_ext (rrEntryLift_divTwo_ext (rrEntryLift_neg_ext hu)) b
    · simp only [rrSimpleJet, if_pos hg0, if_neg ha]
      exact rrEntryLift_zero_ext
  · by_cases hg1 : g = 1
    · by_cases ha : 23-a-2*b = h
      · simpa only [rrSimpleJet, if_neg hg0, if_pos hg1, if_pos ha] using
          rrEntryLift_pow_ext (rrEntryLift_divTwo_ext hu) b
      · simp only [rrSimpleJet, if_neg hg0, if_pos hg1, if_neg ha]
        exact rrEntryLift_zero_ext
    · by_cases hg4 : g = 4
      · by_cases hb : b = h
        · simpa only [rrSimpleJet, if_neg hg0, if_neg hg1, if_pos hg4, if_pos hb] using
            rrEntryLift_pow_ext (rrEntryLift_neg_ext rrEntryLift_one_ext) a
        · simp only [rrSimpleJet, if_neg hg0, if_neg hg1, if_pos hg4, if_neg hb]
          exact rrEntryLift_zero_ext
      · by_cases hg5 : g = 5
        · simp only [rrSimpleJet, if_neg hg0, if_neg hg1, if_neg hg4, if_pos hg5]
          split_ifs <;> first | exact rrEntryLift_zero_ext | exact rrEntryLift_one_ext | exact rrEntryLift_neg_ext rrEntryLift_one_ext
        · simp only [rrSimpleJet, if_neg hg0, if_neg hg1, if_neg hg4, if_neg hg5]
          split_ifs <;> first | exact rrEntryLift_zero_ext | exact rrEntryLift_one_ext

theorem rrFixedComputable_lift_ext {u i : ℂ} {U I : RRField}
    (hu : rrRel u U) (hi : rrRel i I) (g h a b : ℕ) :
    rrRel (rrFixedComputable u i g h a b)
      (rrFixedComputable U I g h a b) := by
  by_cases hg : g = 2 ∨ g = 3
  · simpa only [rrFixedComputable, if_pos hg] using
      rrWeierstrassComputable_lift_ext hu hi g h a b
  · by_cases hq : g = 6 ∨ g = 7
    · simpa only [rrFixedComputable, if_neg hg, if_pos hq] using
        rrQuarticComputable_lift_ext hu g h a b
    · simpa only [rrFixedComputable, if_neg hg, if_neg hq] using
        rrSimpleJet_lift_ext hu g h a b

theorem rrFixedJet_lift_ext {u i : ℂ} {U I : RRField}
    (hu : rrRel u U) (hi : rrRel i I) (g h a b : ℕ)
    (hh : h < 8) :
    rrRel (rrFixedJet u i g h a b) (rrFixedJet U I g h a b) := by
  rw [rrFixedComputable_eq u i g h a b hh, rrFixedComputable_eq U I g h a b hh]
  exact rrFixedComputable_lift_ext hu hi g h a b






theorem rrEntryLift_div_ext {z t : ℂ} {w v : RRField}
    (h : rrRel z w) (k : rrRel t v) (ht : t ≠ 0) (hv : v ≠ 0) :
    rrRel (z/t) (w/v) := by
  simpa only [div_eq_mul_inv] using rrEntryLift_mul_ext h (rrEntryLift_inv_ext k ht hv)

theorem rrVariableFirstCoeff_lift_ext {x y : ℂ} {X Y : RRField}
    (hx : rrRel x X) (hy : rrRel y Y) (h a b : ℕ) :
    rrRel (rrVariableFirstCoeff x y h a b)
      (rrVariableFirstCoeff X Y h a b) := by
  by_cases hh : a % 3 = h
  · simpa only [rrVariableFirstCoeff, if_pos hh] using
      rrEntryLift_mul_ext (rrEntryLift_pow_ext (rrEntryLift_neg_ext hy) (a/3)) (rrEntryLift_pow_ext hx b)
  · simp only [rrVariableFirstCoeff, if_neg hh]
    exact rrEntryLift_zero_ext

theorem rrVariableSecondCoeff_lift_ext {x y : ℂ} {X Y : RRField}
    (hx : rrRel x X) (hy : rrRel y Y)
    (hy0 : y ≠ 0) (hY0 : Y ≠ 0) (h a b : ℕ) :
    rrRel (rrVariableSecondCoeff x y h a b)
      (rrVariableSecondCoeff X Y h a b) :=
  rrVariableFirstCoeff_lift_ext (rrEntryLift_neg_ext hx) (rrEntryLift_inv_ext hy hy0 hY0) h (a+2*b) b

theorem rrSixBottomVec_lift_ext {c d : ℂ} {C D : RRField}
    (hc : rrRel c C) (hd : rrRel d D) (j : Fin 6) :
    rrRel (rrSixBottomVec c d j) (rrSixBottomVec C D j) := by
  have h4 : rrRel (4 : ℂ) (4 : RRField) := by simpa using rrEntryLift_nat_ext 4
  have hdiv : ∀ {z : ℂ} {w : RRField}, rrRel z w → rrRel (z/4) (w/4) :=
    fun h => rrEntryLift_div_ext h h4 (by norm_num) (by decide)
  fin_cases j
  · exact hdiv (rrEntryLift_sub_ext (rrEntryLift_neg_ext hd) rrEntryLift_one_ext)
  · exact rrEntryLift_zero_ext
  · exact rrEntryLift_zero_ext
  · exact hdiv (rrEntryLift_neg_ext hc)
  · exact rrEntryLift_zero_ext
  · exact rrEntryLift_zero_ext

theorem rrSixInverseVec_lift_ext {c d : ℂ} {C D : RRField}
    (hc : rrRel c C) (hd : rrRel d D)
    (hd0 : d ≠ 0) (hD0 : D ≠ 0) (j : Fin 6) :
    rrRel (rrSixInverseVec c d j) (rrSixInverseVec C D j) := by
  have hi := rrEntryLift_neg_ext (rrEntryLift_inv_ext hd hd0 hD0)
  fin_cases j
  · exact rrEntryLift_zero_ext
  · exact rrEntryLift_mul_ext hi hc
  · exact rrEntryLift_zero_ext
  · exact rrEntryLift_zero_ext
  · exact hi
  · exact rrEntryLift_zero_ext

theorem rrSixZVec_lift_ext {c d k : ℂ} {C D K : RRField}
    (hc : rrRel c C) (hd : rrRel d D) (hk : rrRel k K)
    (hd0 : d ≠ 0) (hD0 : D ≠ 0) (j : Fin 6) :
    rrRel (rrSixZVec c d k j) (rrSixZVec C D K j) := by
  have hs : ∀ i : Fin 6, rrRel ((![k,0,0,0,0,0] : Fin 6 → ℂ) i)
      ((![K,0,0,0,0,0] : Fin 6 → RRField) i) := by
    intro i
    fin_cases i
    · exact hk
    · exact rrEntryLift_zero_ext
    · exact rrEntryLift_zero_ext
    · exact rrEntryLift_zero_ext
    · exact rrEntryLift_zero_ext
    · exact rrEntryLift_zero_ext
  exact rrSixMul_lift_ext hc hd hs
    (rrSixMul_lift_ext hc hd (rrSixBottomVec_lift_ext hc hd)
      (rrSixInverseVec_lift_ext hc hd hd0 hD0)) j

theorem rrSixVariableCoeff_lift_ext {c d k : ℂ} {C D K : RRField}
    (hc : rrRel c C) (hd : rrRel d D) (hk : rrRel k K)
    (hd0 : d ≠ 0) (hD0 : D ≠ 0) (h : Fin 6) (a b : ℕ) :
    rrRel (rrSixVariableCoeff c d k h a b)
      (rrSixVariableCoeff C D K h a b) :=
  rrSixIter_lift_ext hc hd (rrSixPow_lift_ext hc hd (rrSixZVec_lift_ext hc hd hk hd0 hD0) b) a h






/-- The actual active chart denominators, on both realizations. -/
theorem rrVariableCoeffComputable_lift_ext
    {x y : Fin 4 → ℂ} {X Y : Fin 4 → RRField}
    (hx : ∀ j, rrRel (x j) (X j))
    (hy : ∀ j, rrRel (y j) (Y j))
    (hu : rrActiveUnits x y) (hU : rrActiveUnits X Y)
    (g : Fin 4) (h a b : ℕ) :
    rrRel (rrVariableCoeffComputable x y g h a b)
      (rrVariableCoeffComputable X Y g h a b) := by
  obtain ⟨hy1,hx2,hyp,hym⟩ := hu
  obtain ⟨hY1,hX2,hYp,hYm⟩ := hU
  by_cases hg0 : g.val = 0
  · simpa only [rrVariableCoeffComputable, if_pos hg0] using
      rrVariableFirstCoeff_lift_ext (hx 0) (hy 0) h a b
  · by_cases hg1 : g.val = 1
    · simpa only [rrVariableCoeffComputable, if_neg hg0, if_pos hg1] using
        rrVariableSecondCoeff_lift_ext (hx 1) (hy 1) hy1 hY1 h a b
    · by_cases hh : h < 6
      · by_cases hg2 : g.val = 2
        · simp only [rrVariableCoeffComputable, if_neg hg0, if_neg hg1, dif_pos hh, if_pos hg2]
          exact rrSixVariableCoeff_lift_ext (rrEntryLift_mul_ext rrEntryLift_two_ext (hy 2))
            rrEntryLift_one_ext (rrEntryLift_inv_ext (hx 2) hx2 hX2)
            one_ne_zero one_ne_zero ⟨h,hh⟩ a b
        · simp only [rrVariableCoeffComputable, if_neg hg0, if_neg hg1, dif_pos hh, if_neg hg2]
          exact rrSixVariableCoeff_lift_ext rrEntryLift_zero_ext
            (rrEntryLift_div_ext (rrEntryLift_sub_ext rrEntryLift_two_ext (hy 3))
              (rrEntryLift_add_ext rrEntryLift_two_ext (hy 3)) hyp hYp)
            (hx 3) (div_ne_zero hym hyp) (div_ne_zero hYm hYp) ⟨h,hh⟩ a b
      · simp only [rrVariableCoeffComputable, if_neg hg0, if_neg hg1, dif_neg hh]
        exact rrEntryLift_zero_ext

theorem rrChartEntryComputable_lift_ext {u i : ℂ} {U I : RRField}
    {x y : Fin 4 → ℂ} {X Y : Fin 4 → RRField}
    (hu : rrRel u U) (hi : rrRel i I)
    (hx : ∀ j, rrRel (x j) (X j))
    (hy : ∀ j, rrRel (y j) (Y j))
    (ha : rrActiveUnits x y) (hA : rrActiveUnits X Y)
    (n : ℕ) (r m : ℕ × ℕ) :
    rrRel (rrChartEntryComputable u i x y n r m)
      (rrChartEntryComputable U I X Y n r m) := by
  by_cases hf : r.1 < 9
  · simp only [rrChartEntryComputable, if_pos hf]
    exact rrFixedComputable_lift_ext hu hi r.1 r.2 _ m.2
  · by_cases hv : r.1-9 < 4
    · simp only [rrChartEntryComputable, if_neg hf, dif_pos hv]
      exact rrVariableCoeffComputable_lift_ext hx hy ha hA ⟨r.1-9,hv⟩ r.2 m.1 m.2
    · simp only [rrChartEntryComputable, if_neg hf, dif_neg hv]
      exact rrEntryLift_zero_ext

theorem rrChartMatrixComputable_lift_ext {u i : ℂ} {U I : RRField}
    {x y : Fin 4 → ℂ} {X Y : Fin 4 → RRField}
    (hu : rrRel u U) (hi : rrRel i I)
    (hx : ∀ j, rrRel (x j) (X j))
    (hy : ∀ j, rrRel (y j) (Y j))
    (ha : rrActiveUnits x y) (hA : rrActiveUnits X Y)
    (b : RRLabel) (r : Fin (rrRowCount (rrN b)))
    (j : Fin (rrColumnCount (rrN b))) :
    rrRel (rrChartMatrixComputable u i x y b r j)
      (rrChartMatrixComputable U I X Y b r j) :=
  rrChartEntryComputable_lift_ext hu hi hx hy ha hA (rrN b)
    ((rrChartRows b).getD r.val (0,0)) ((rrMonomials (rrN b)).getD j.val (0,0))





/-- A zero complex lift necessarily reduces to zero in the sample field. -/
theorem rrEntryLift_zero_left_ext (hf : Function.Injective f) {z : ℂ} {w : RRField}
    (h : rrRel z w) (hz : z = 0) : w = 0 := by
  obtain ⟨a,d,hd,hd',ha,ha'⟩ := h
  have ha0 : f a = 0 := by rw [ha,hz,mul_zero]
  have ha1 : a = 0 := hf (by simpa using ha0)
  have hh : g d * w = 0 := by
    rw [← ha',ha1,map_zero]
  exact (mul_eq_zero.mp hh).resolve_left hd'

/-- Finite products preserve common fraction lifts. -/
theorem rrEntryLift_prod_ext {J : Type*} (s : Finset J)
    (z : J → ℂ) (w : J → RRField)
    (h : ∀ j ∈ s, rrRel (z j) (w j)) :
    rrRel (∏ j ∈ s, z j) (∏ j ∈ s, w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rrEntryLift_one_ext
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact rrEntryLift_mul_ext (h j (Finset.mem_insert_self _ _))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

/-- Determinants preserve the common fraction relation directly,
without choosing a global clearing denominator. -/
theorem rrEntryLift_det_ext {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin n) RRField)
    (h : ∀ r j, rrRel (A r j) (B r j)) :
    rrRel A.det B.det := by
  classical
  rw [Matrix.det_apply, Matrix.det_apply]
  apply rrEntryLift_sum_ext
  intro σ _
  change rrRel ((Equiv.Perm.sign σ : ℤ) • (∏ j, A (σ j) j))
    ((Equiv.Perm.sign σ : ℤ) • (∏ j, B (σ j) j))
  rw [zsmul_eq_mul, zsmul_eq_mul]
  apply rrEntryLift_mul_ext
  · simpa using rrEntryLift_integral_ext
      ((↑(Equiv.Perm.sign σ) : ℤ) : R)
  · apply rrEntryLift_prod_ext
    intro j _
    exact h (σ j) j

theorem rrActualLeading_det_of_lifts_ext (hf : Function.Injective f)
    {u i : ℂ} {x y : Fin 4 → ℂ}
    (hu : rrRel u 42704) (hi : rrRel i 17682)
    (hx : ∀ j, rrRel (x j) (rrPoints j).1)
    (hy : ∀ j, rrRel (y j) (rrPoints j).2)
    (ha : rrActiveUnits x y)
    (hA : rrActiveUnits (fun j => (rrPoints j).1) (fun j => (rrPoints j).2))
    (b : RRLabel) :
    Matrix.det (fun r j => rrChartMatrixComputable u i x y b r (rrLeadingCols b j) :
      Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) ℂ) ≠ 0 := by
  intro hz
  have hh := rrEntryLift_det_ext
    (fun r j => rrChartMatrixComputable u i x y b r (rrLeadingCols b j))
    (rrSamplePivot b (rrLeadingCols b))
    (fun r j => rrChartMatrixComputable_lift_ext hu hi hx hy ha hA b r (rrLeadingCols b j))
  exact rrAllLeadingPivots b (rrEntryLift_zero_left_ext hf hh hz)





theorem rrEntryLift_nonzero_of_sample_ext (hf : Function.Injective f) {z : ℂ} {w : RRField}
    (h : rrRel z w) (hw : w ≠ 0) : z ≠ 0 := by
  intro hz
  exact hw (rrEntryLift_zero_left_ext hf h hz)





theorem rrActiveUnits_of_sample_lifts_ext (hf : Function.Injective f) {x y : Fin 4 → ℂ}
    (hx : ∀ j, rrRel (x j) (rrPoints j).1)
    (hy : ∀ j, rrRel (y j) (rrPoints j).2) :
    rrActiveUnits x y := by
  obtain ⟨h1,h2,h3,h4⟩ := rrSampleActiveUnits
  exact ⟨rrEntryLift_nonzero_of_sample_ext hf (hy 1) h1,
    rrEntryLift_nonzero_of_sample_ext hf (hx 2) h2,
    rrEntryLift_nonzero_of_sample_ext hf (rrEntryLift_add_ext rrEntryLift_two_ext (hy 3)) h3,
    rrEntryLift_nonzero_of_sample_ext hf (rrEntryLift_sub_ext rrEntryLift_two_ext (hy 3)) h4⟩

theorem rrActualLeading_det_of_coordinate_lifts_ext (hf : Function.Injective f)
    {u i : ℂ} {x y : Fin 4 → ℂ}
    (hu : rrRel u 42704) (hi : rrRel i 17682)
    (hx : ∀ j, rrRel (x j) (rrPoints j).1)
    (hy : ∀ j, rrRel (y j) (rrPoints j).2)
    (b : RRLabel) :
    Matrix.det (fun r j => rrChartMatrixComputable u i x y b r (rrLeadingCols b j) :
      Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) ℂ) ≠ 0 :=
  rrActualLeading_det_of_lifts_ext hf hu hi hx hy (rrActiveUnits_of_sample_lifts_ext hf hx hy)
    rrSampleActiveUnits b





end ExtendedLift
#print axioms rrActualLeading_det_of_coordinate_lifts_ext


/-- A concrete integral model suffices: all generators are mapped by the
same two ring homomorphisms, and the elliptic equations hold in the model. -/
theorem rrEllipticWitness_of_model {R : Type*} [CommRing R]
    (f : R →+* ℂ) (g : R →+* RRField) (hf : Function.Injective f)
    (u i : R) (x y : Fin 4 → R)
    (hu : f u = (rrRealRoot : ℂ)) (hi : f i = Complex.I)
    (hU : g u = 42704) (hI : g i = 17682)
    (hx : ∀ j, g (x j) = (rrPoints j).1)
    (hy : ∀ j, g (y j) = (rrPoints j).2)
    (he : ∀ j : Fin 4, let k : R := if j.val < 3 then 4 else 1
      (k*y j)^2 = (k*x j)^3 + (if j.val < 3 then 16 else 4)) :
    ∃ X Y : Fin 4 → ℂ, rrEllipticLocus X Y ∧
      rrActiveUnits X Y ∧ ∀ b : RRLabel,
      Matrix.det (fun r j => rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b r
        (rrLeadingCols b j) :
        Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) ℂ) ≠ 0 := by
  have hux : rrExtendedLift f g (rrRealRoot : ℂ) 42704 := by
    rw [← hu, ← hU]
    exact rrEntryLift_integral_ext u
  have hix : rrExtendedLift f g Complex.I 17682 := by
    rw [← hi, ← hI]
    exact rrEntryLift_integral_ext i
  have hxx : ∀ j, rrExtendedLift f g (f (x j)) (rrPoints j).1 := by
    intro j
    rw [← hx j]
    exact rrEntryLift_integral_ext (x j)
  have hyy : ∀ j, rrExtendedLift f g (f (y j)) (rrPoints j).2 := by
    intro j
    rw [← hy j]
    exact rrEntryLift_integral_ext (y j)
  refine ⟨fun j => f (x j), fun j => f (y j), ?_, ?_, ?_⟩
  · intro j
    have hj := congrArg f (he j)
    by_cases h : j.val < 3
    · simpa only [if_pos h, map_add, map_mul, map_pow, map_ofNat] using hj
    · simpa only [if_neg h, map_add, map_mul, map_pow, map_one, map_ofNat] using hj
  · exact rrActiveUnits_of_sample_lifts_ext hf hxx hyy
  · intro b
    rw [rrChartMatrixComputable_eq]
    exact rrActualLeading_det_of_coordinate_lifts_ext hf hux hix hxx hyy b

#print axioms rrEllipticWitness_of_model


/-- Fix the x-coordinates at their integer representatives. The four
remaining generators satisfy monic quadratic equations over the integers. -/
def rrLiftXNat : Fin 4 → ℕ := ![17361,18572,16047,32783]
def rrLiftRadicand (j : Fin 4) : ℕ :=
  if j.val < 3 then 4*(rrLiftXNat j)^3+1 else (rrLiftXNat j)^3+4

theorem rrLiftXNat_sample (j : Fin 4) :
    (rrLiftXNat j : RRField) = (rrPoints j).1 := by
  fin_cases j <;> decide

theorem rrLiftRadicand_sample (j : Fin 4) :
    ((rrPoints j).2)^2 = (rrLiftRadicand j : RRField) := by
  fin_cases j <;> decide

theorem rrLiftRadicand_positive (j : Fin 4) : 0 < rrLiftRadicand j := by
  fin_cases j <;> decide

theorem rrLiftRadicand_values :
    rrLiftRadicand 0 = 20930721667525 ∧
    rrLiftRadicand 1 = 25623356340993 ∧
    rrLiftRadicand 2 = 16528808543293 ∧
    rrLiftRadicand 3 = 35232712592691 := by decide

/-- The reduced integral model needs only four square roots in addition
to the two already fixed base generators. -/
theorem rrEllipticWitness_of_quadratic_model {R : Type*} [CommRing R]
    (f : R →+* ℂ) (g : R →+* RRField) (hf : Function.Injective f)
    (u i : R) (y : Fin 4 → R)
    (hu : f u = (rrRealRoot : ℂ)) (hi : f i = Complex.I)
    (hU : g u = 42704) (hI : g i = 17682)
    (hy : ∀ j, g (y j) = (rrPoints j).2)
    (hs : ∀ j, (y j)^2 = (rrLiftRadicand j : R)) :
    ∃ X Y : Fin 4 → ℂ, rrEllipticLocus X Y ∧
      rrActiveUnits X Y ∧ ∀ b : RRLabel,
      Matrix.det (fun r j => rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b r
        (rrLeadingCols b j) :
        Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) ℂ) ≠ 0 := by
  apply rrEllipticWitness_of_model f g hf u i
    (fun j => (rrLiftXNat j : R)) y hu hi hU hI
  · intro j
    simpa using rrLiftXNat_sample j
  · exact hy
  · intro j
    have hj := hs j
    by_cases h : j.val < 3
    · simp only [rrLiftRadicand, if_pos h, Nat.cast_add, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hj
      simp only [if_pos h]
      rw [mul_pow, hj]
      ring
    · simp only [rrLiftRadicand, if_neg h, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat] at hj
      simpa only [if_neg h, one_mul] using hj

#print axioms rrLiftRadicand_sample
#print axioms rrEllipticWitness_of_quadratic_model


/-- Private prime witnesses for the four independent quadratic classes.
Each selected prime occurs exactly once in its own radicand and does
not divide any of the other three radicands. -/
def rrQuadraticPrime : Fin 4 → ℕ := ![41, 496471, 107, 227]

theorem rrQuadraticPrime_prime (j : Fin 4) : Nat.Prime (rrQuadraticPrime j) := by
  fin_cases j <;> norm_num [rrQuadraticPrime, Matrix.cons_val_zero, Matrix.cons_val_succ]

theorem rrQuadraticPrime_dvd (j : Fin 4) :
    rrQuadraticPrime j ∣ rrLiftRadicand j := by
  fin_cases j <;> norm_num [rrQuadraticPrime, rrLiftRadicand, rrLiftXNat, Nat.dvd_iff_mod_eq_zero]

theorem rrQuadraticPrime_sq_not_dvd (j : Fin 4) :
    ¬ rrQuadraticPrime j ^ 2 ∣ rrLiftRadicand j := by
  fin_cases j <;> norm_num [rrQuadraticPrime, rrLiftRadicand, rrLiftXNat, Nat.dvd_iff_mod_eq_zero]

theorem rrQuadraticPrime_other (j k : Fin 4) (h : j ≠ k) :
    ¬ rrQuadraticPrime j ∣ rrLiftRadicand k := by
  fin_cases j <;> fin_cases k <;> norm_num [rrQuadraticPrime, rrLiftRadicand, rrLiftXNat, Nat.dvd_iff_mod_eq_zero] at *

theorem rrQuadraticPrime_base (j : Fin 4) :
    ¬ rrQuadraticPrime j ∣ 2 ∧ ¬ rrQuadraticPrime j ∣ 3 := by
  fin_cases j <;> norm_num [rrQuadraticPrime, rrLiftRadicand, rrLiftXNat, Nat.dvd_iff_mod_eq_zero]

#print axioms rrQuadraticPrime_prime
#print axioms rrQuadraticPrime_other
#print axioms rrQuadraticPrime_sq_not_dvd


theorem rrQuadraticPrime_not_dvd_prod (j : Fin 4) (s : Finset (Fin 4))
    (hj : j ∉ s) : ¬ rrQuadraticPrime j ∣ ∏ k ∈ s, rrLiftRadicand k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (rrQuadraticPrime_prime j).not_dvd_one
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk]
    intro hd
    have hjk : j ≠ k := fun e => hj (e ▸ Finset.mem_insert_self k s)
    rcases (rrQuadraticPrime_prime j).dvd_mul.mp hd with h | h
    · exact rrQuadraticPrime_other j k hjk h
    · exact ih (fun hm => hj (Finset.mem_insert_of_mem hm)) h

#print axioms rrQuadraticPrime_not_dvd_prod


theorem rrQuadraticSubset_not_square (s : Finset (Fin 4)) (hs : s.Nonempty)
    (m : ℕ) : (∏ k ∈ s, rrLiftRadicand k) ≠ m^2 := by
  classical
  obtain ⟨j,hj⟩ := hs
  have hp := rrQuadraticPrime_prime j
  have he : (∏ k ∈ s, rrLiftRadicand k) =
      rrLiftRadicand j * ∏ k ∈ s.erase j, rrLiftRadicand k := by
    rw [← Finset.prod_insert (Finset.notMem_erase j s), Finset.insert_erase hj]
  intro h
  have hd : rrQuadraticPrime j ∣ m^2 := by
    rw [← h, he]
    exact dvd_mul_of_dvd_left (rrQuadraticPrime_dvd j) _
  have hm : rrQuadraticPrime j ∣ m := by
    rw [pow_two] at hd
    exact (hp.dvd_mul.mp hd).elim id id
  obtain ⟨a,ha⟩ := rrQuadraticPrime_dvd j
  obtain ⟨b,hb⟩ := hm
  have hp0 := hp.ne_zero
  have hc : a * (∏ k ∈ s.erase j, rrLiftRadicand k) =
      rrQuadraticPrime j * b^2 := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      rrQuadraticPrime j * (a * ∏ k ∈ s.erase j, rrLiftRadicand k) =
          ∏ k ∈ s, rrLiftRadicand k := by rw [he,ha]; ring
      _ = m^2 := h
      _ = rrQuadraticPrime j * (rrQuadraticPrime j * b^2) := by rw [hb]; ring
  have hd' : rrQuadraticPrime j ∣ a * ∏ k ∈ s.erase j, rrLiftRadicand k := by
    rw [hc]
    exact dvd_mul_right _ _
  rcases hp.dvd_mul.mp hd' with h1 | h2
  · obtain ⟨c,hc'⟩ := h1
    apply rrQuadraticPrime_sq_not_dvd j
    refine ⟨c, ?_⟩
    rw [ha,hc']
    ring
  · exact rrQuadraticPrime_not_dvd_prod j (s.erase j) (Finset.notMem_erase j s) h2

#print axioms rrQuadraticSubset_not_square


/-- A rational square equal to a natural number has a natural square root.
Use the reduced numerator and denominator rather than a factorization search. -/
theorem rrNatSquare_of_ratSquare (n : ℕ) (q : ℚ)
    (h : (n : ℚ) = q^2) : ∃ m : ℕ, n = m^2 := by
  have hd : (q^2).den = 1 := by rw [← h]; simp
  have hd2 : q.den^2 = 1 := by simpa using hd
  have hd1 : q.den = 1 := by nlinarith
  have hq : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).mp hd1
  have hi : (n : ℤ) = q.num^2 := by
    exact_mod_cast (show (n : ℚ) = (q.num : ℚ)^2 by rw [hq]; exact h)
  refine ⟨q.num.natAbs, ?_⟩
  simpa [Int.natAbs_pow] using congrArg Int.natAbs hi

theorem rrQuadraticSubset_not_rat_square (s : Finset (Fin 4))
    (hs : s.Nonempty) (q : ℚ) :
    ((∏ k ∈ s, rrLiftRadicand k : ℕ) : ℚ) ≠ q^2 := by
  intro h
  obtain ⟨m,hm⟩ := rrNatSquare_of_ratSquare _ q h
  exact rrQuadraticSubset_not_square s hs m hm

/-- The imaginary generator adds an independent negative square class. -/
theorem rrQuadraticSubset_negative_not_rat_square (s : Finset (Fin 4))
    (q : ℚ) : -((∏ k ∈ s, rrLiftRadicand k : ℕ) : ℚ) ≠ q^2 := by
  have hp : 0 < ∏ k ∈ s, rrLiftRadicand k :=
    Finset.prod_pos (fun k _ => rrLiftRadicand_positive k)
  have hp' : (0 : ℚ) < ((∏ k ∈ s, rrLiftRadicand k : ℕ) : ℚ) := by exact_mod_cast hp
  intro h
  nlinarith [sq_nonneg q]

#print axioms rrQuadraticSubset_not_rat_square
#print axioms rrQuadraticSubset_negative_not_rat_square


/-- A quadratic descent step: if a square in a quadratic extension is
in the base field, its mixed coefficient vanishes. -/
theorem rrQuadraticSquareDescent {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (r : L) (d a b c : K)
    (hTwo : (2 : K) ≠ 0)
    (hr : r^2 = f d) (hind : ∀ t : K, r ≠ f t)
    (h : (f a + f b * r)^2 = f c) :
    c = a^2 ∨ c = d*b^2 := by
  have hm : f (2*a*b)*r = f (c-a^2-d*b^2) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    calc
      2 * f a * f b * r =
          (f a + f b*r)^2 - (f a)^2 - (f b)^2*r^2 := by ring
      _ = f c - (f a)^2 - (f b)^2*f d := by rw [h,hr]
      _ = f c - (f a)^2 - f d*(f b)^2 := by ring
  have hab : 2*a*b = 0 := by
    by_contra hn
    have hn' : f (2*a*b) ≠ 0 := fun hz => hn (f.injective (by simpa using hz))
    apply hind ((c-a^2-d*b^2)/(2*a*b))
    rw [map_div₀]
    exact (eq_div_iff hn').2 (by simpa [mul_comm] using hm)
  rcases mul_eq_zero.mp hab with ha | hb
  · have ha' : a = 0 := (mul_eq_zero.mp ha).resolve_left hTwo
    right
    apply f.injective
    simp only [ha', map_zero, zero_add, map_mul, map_pow] at h ⊢
    rw [mul_pow,hr] at h
    simpa [mul_comm] using h.symm
  · left
    apply f.injective
    simpa [hb] using h.symm

#print axioms rrQuadraticSquareDescent


/-- Square-class exclusion propagates across one quadratic step.
The hypotheses express the two-dimensional spanning property and
exclusion of both possible descended square classes. -/
theorem rrQuadraticExcludeNext {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (r : L) (d c : K)
    (hTwo : (2 : K) ≠ 0)
    (hr : r^2 = f d) (hind : ∀ t : K, r ≠ f t)
    (hspan : ∀ z : L, ∃ a b : K, z = f a + f b*r)
    (hc : ∀ a : K, c ≠ a^2)
    (hcd : ∀ b : K, c ≠ d*b^2) :
    ∀ z : L, f c ≠ z^2 := by
  intro z hz
  obtain ⟨a,b,hab⟩ := hspan z
  have hh : (f a + f b*r)^2 = f c := by rw [← hab]; exact hz.symm
  rcases rrQuadraticSquareDescent f r d a b c hTwo hr hind hh with h | h
  · exact hc a h
  · exact hcd b h

/-- Multiplication by the nonzero radicand converts the second
exclusion into the ordinary nonsquare condition. -/
theorem rrQuadraticExcludeNext_mul {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (r : L) (d c : K)
    (hTwo : (2 : K) ≠ 0)
    (hr : r^2 = f d) (hind : ∀ t : K, r ≠ f t)
    (hspan : ∀ z : L, ∃ a b : K, z = f a + f b*r)
    (hc : ∀ a : K, c ≠ a^2)
    (hcd : ∀ b : K, c*d ≠ b^2) :
    ∀ z : L, f c ≠ z^2 := by
  apply rrQuadraticExcludeNext f r d c hTwo hr hind hspan hc
  intro b hb
  apply hcd (d*b)
  rw [hb]
  ring

#print axioms rrQuadraticExcludeNext
#print axioms rrQuadraticExcludeNext_mul


/-- A monic quadratic quotient, with both specialization maps constructed
by the universal property of adjoining a root. -/
noncomputable def rrQuadraticPolynomial {R : Type*} [CommRing R] (d : R) :
    Polynomial R := Polynomial.X^2 - Polynomial.C d

theorem rrQuadraticPolynomial_eval {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : R) (r : S) (h : r^2 = f d) :
    (rrQuadraticPolynomial d).eval₂ f r = 0 := by
  simp [rrQuadraticPolynomial, h]

noncomputable def rrQuadraticAdjoinMap {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : R) (r : S) (h : r^2 = f d) :
    AdjoinRoot (rrQuadraticPolynomial d) →+* S :=
  AdjoinRoot.lift f r (rrQuadraticPolynomial_eval f d r h)

theorem rrQuadraticAdjoinMap_root {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : R) (r : S) (h : r^2 = f d) :
    rrQuadraticAdjoinMap f d r h (AdjoinRoot.root (rrQuadraticPolynomial d)) = r := by
  simp [rrQuadraticAdjoinMap]

theorem rrQuadraticAdjoinMap_of {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : R) (r : S) (h : r^2 = f d) (a : R) :
    rrQuadraticAdjoinMap f d r h (AdjoinRoot.of (rrQuadraticPolynomial d) a) = f a := by
  simp [rrQuadraticAdjoinMap]

theorem rrQuadraticAdjoin_root_sq {R : Type*} [CommRing R] (d : R) :
    (AdjoinRoot.root (rrQuadraticPolynomial d))^2 =
      AdjoinRoot.of (rrQuadraticPolynomial d) d := by
  have h : AdjoinRoot.mk (rrQuadraticPolynomial d) (rrQuadraticPolynomial d) = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk (rrQuadraticPolynomial d) (Polynomial.X^2 - Polynomial.C d) = 0 at h
  rw [map_sub, map_pow] at h
  exact sub_eq_zero.mp h

#print axioms rrQuadraticAdjoinMap_root
#print axioms rrQuadraticAdjoinMap_of
#print axioms rrQuadraticAdjoin_root_sq


/-- A quadratic quotient map is injective once its two-term normal form
and independence of the new root over the coefficient fraction field
are established. -/
theorem rrQuadraticAdjoinMap_injective_of_span {R K L : Type*}
    [CommRing R] [Field K] [Field L]
    (e : R →+* K) (f : K →+* L) (he : Function.Injective e)
    (d : R) (r : L) (hr : r^2 = (f.comp e) d)
    (hind : ∀ t : K, r ≠ f t)
    (hspan : ∀ z : AdjoinRoot (rrQuadraticPolynomial d), ∃ a b : R,
      z = AdjoinRoot.of (rrQuadraticPolynomial d) a +
        AdjoinRoot.of (rrQuadraticPolynomial d) b * AdjoinRoot.root (rrQuadraticPolynomial d)) :
    Function.Injective (rrQuadraticAdjoinMap (f.comp e) d r hr) := by
  let g := rrQuadraticAdjoinMap (f.comp e) d r hr
  have hz : ∀ z, g z = 0 → z = 0 := by
    intro z h
    obtain ⟨a,b,hab⟩ := hspan z
    have hh : f (e a) + f (e b)*r = 0 := by
      simpa only [g, hab, map_add, map_mul, rrQuadraticAdjoinMap_of,
        rrQuadraticAdjoinMap_root, RingHom.comp_apply] using h
    have hb : b = 0 := by
      by_contra hn
      have hbn : f (e b) ≠ 0 := fun h0 => hn (he (f.injective (by simpa using h0)))
      apply hind (-(e a)/(e b))
      rw [map_div₀, map_neg]
      apply (eq_div_iff hbn).2
      linear_combination hh
    have ha : a = 0 := by
      apply he
      apply f.injective
      simpa [hb] using hh
    simp [hab,ha,hb]
  intro x y h
  apply sub_eq_zero.mp
  apply hz
  simpa only [map_sub, sub_eq_zero] using h

#print axioms rrQuadraticAdjoinMap_injective_of_span


theorem rrQuadraticAdjoin_span {R : Type*} [CommRing R] [Nontrivial R] (d : R) :
    ∀ z : AdjoinRoot (rrQuadraticPolynomial d), ∃ a b : R,
      z = AdjoinRoot.of (rrQuadraticPolynomial d) a +
        AdjoinRoot.of (rrQuadraticPolynomial d) b * AdjoinRoot.root (rrQuadraticPolynomial d) := by
  classical
  have hm : (rrQuadraticPolynomial d).Monic := by
    unfold rrQuadraticPolynomial
    monicity <;> norm_num
  have hn : (rrQuadraticPolynomial d).natDegree = 2 := by
    unfold rrQuadraticPolynomial
    compute_degree <;> simp
  intro z
  let B := AdjoinRoot.powerBasisAux' hm
  let c := B.repr z
  have h := AdjoinRoot.powerBasisAux'_repr_symm_apply hm c
  have hz : B.repr.symm c = z := B.repr.symm_apply_apply z
  rw [hz] at h
  let e : Fin 2 ≃ Fin (rrQuadraticPolynomial d).natDegree := finCongr hn.symm
  refine ⟨c (e 0), c (e 1), ?_⟩
  rw [h, ← e.sum_comp]
  rw [Fin.sum_univ_two]
  have h0 : (e 0).val = 0 := rfl
  have h1 : (e 1).val = 1 := rfl
  rw [h0, h1]
  rw [Polynomial.monomial_zero_left, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one,
    map_add, map_mul]
  rfl

#print axioms rrQuadraticAdjoin_span


theorem rrQuadraticAdjoinMap_injective {R K L : Type*}
    [CommRing R] [Nontrivial R] [Field K] [Field L]
    (e : R →+* K) (f : K →+* L) (he : Function.Injective e)
    (d : R) (r : L) (hr : r^2 = (f.comp e) d)
    (hind : ∀ t : K, r ≠ f t) :
    Function.Injective (rrQuadraticAdjoinMap (f.comp e) d r hr) :=
  rrQuadraticAdjoinMap_injective_of_span e f he d r hr hind
    (rrQuadraticAdjoin_span d)

#print axioms rrQuadraticAdjoinMap_injective


/-- Concrete integral radical tower, with the original base generators
retained through each of the four monic quadratic quotients. -/
abbrev RRQuad0 := RRIntegralRing

noncomputable def rrQuadPoly1 : Polynomial RRQuad0 :=
  rrQuadraticPolynomial (rrLiftRadicand 0 : RRQuad0)
abbrev RRQuad1 := AdjoinRoot rrQuadPoly1
noncomputable def rrQuadOf1 : RRQuad0 →+* RRQuad1 := AdjoinRoot.of rrQuadPoly1
noncomputable def rrQuadEval1 : RRQuad1 →+* RRField :=
  rrQuadraticAdjoinMap rrQuotientEval
    (rrLiftRadicand 0 : RRQuad0) (rrPoints 0).2 (by
      rw [map_natCast]
      exact rrLiftRadicand_sample 0)
theorem rrQuadEval1_root :
    rrQuadEval1 (AdjoinRoot.root rrQuadPoly1) = (rrPoints 0).2 := by
  exact rrQuadraticAdjoinMap_root _ _ _ _
theorem rrQuadEval1_of (a : RRQuad0) :
    rrQuadEval1 (rrQuadOf1 a) = rrQuotientEval a := by
  exact rrQuadraticAdjoinMap_of _ _ _ _ _

noncomputable def rrQuadPoly2 : Polynomial RRQuad1 :=
  rrQuadraticPolynomial (rrLiftRadicand 1 : RRQuad1)
abbrev RRQuad2 := AdjoinRoot rrQuadPoly2
noncomputable def rrQuadOf2 : RRQuad1 →+* RRQuad2 := AdjoinRoot.of rrQuadPoly2
noncomputable def rrQuadEval2 : RRQuad2 →+* RRField :=
  rrQuadraticAdjoinMap rrQuadEval1
    (rrLiftRadicand 1 : RRQuad1) (rrPoints 1).2 (by
      rw [map_natCast]
      exact rrLiftRadicand_sample 1)
theorem rrQuadEval2_root :
    rrQuadEval2 (AdjoinRoot.root rrQuadPoly2) = (rrPoints 1).2 := by
  exact rrQuadraticAdjoinMap_root _ _ _ _
theorem rrQuadEval2_of (a : RRQuad1) :
    rrQuadEval2 (rrQuadOf2 a) = rrQuadEval1 a := by
  exact rrQuadraticAdjoinMap_of _ _ _ _ _

noncomputable def rrQuadPoly3 : Polynomial RRQuad2 :=
  rrQuadraticPolynomial (rrLiftRadicand 2 : RRQuad2)
abbrev RRQuad3 := AdjoinRoot rrQuadPoly3
noncomputable def rrQuadOf3 : RRQuad2 →+* RRQuad3 := AdjoinRoot.of rrQuadPoly3
noncomputable def rrQuadEval3 : RRQuad3 →+* RRField :=
  rrQuadraticAdjoinMap rrQuadEval2
    (rrLiftRadicand 2 : RRQuad2) (rrPoints 2).2 (by
      rw [map_natCast]
      exact rrLiftRadicand_sample 2)
theorem rrQuadEval3_root :
    rrQuadEval3 (AdjoinRoot.root rrQuadPoly3) = (rrPoints 2).2 := by
  exact rrQuadraticAdjoinMap_root _ _ _ _
theorem rrQuadEval3_of (a : RRQuad2) :
    rrQuadEval3 (rrQuadOf3 a) = rrQuadEval2 a := by
  exact rrQuadraticAdjoinMap_of _ _ _ _ _

noncomputable def rrQuadPoly4 : Polynomial RRQuad3 :=
  rrQuadraticPolynomial (rrLiftRadicand 3 : RRQuad3)
abbrev RRQuad4 := AdjoinRoot rrQuadPoly4
noncomputable def rrQuadOf4 : RRQuad3 →+* RRQuad4 := AdjoinRoot.of rrQuadPoly4
noncomputable def rrQuadEval4 : RRQuad4 →+* RRField :=
  rrQuadraticAdjoinMap rrQuadEval3
    (rrLiftRadicand 3 : RRQuad3) (rrPoints 3).2 (by
      rw [map_natCast]
      exact rrLiftRadicand_sample 3)
theorem rrQuadEval4_root :
    rrQuadEval4 (AdjoinRoot.root rrQuadPoly4) = (rrPoints 3).2 := by
  exact rrQuadraticAdjoinMap_root _ _ _ _
theorem rrQuadEval4_of (a : RRQuad3) :
    rrQuadEval4 (rrQuadOf4 a) = rrQuadEval3 a := by
  exact rrQuadraticAdjoinMap_of _ _ _ _ _

noncomputable def rrQuadY : Fin 4 → RRQuad4 :=
  ![rrQuadOf4 (rrQuadOf3 (rrQuadOf2 (AdjoinRoot.root rrQuadPoly1))),
    rrQuadOf4 (rrQuadOf3 (AdjoinRoot.root rrQuadPoly2)),
    rrQuadOf4 (AdjoinRoot.root rrQuadPoly3), AdjoinRoot.root rrQuadPoly4]

theorem rrQuadY_sample (j : Fin 4) :
    rrQuadEval4 (rrQuadY j) = (rrPoints j).2 := by
  fin_cases j <;> simp [rrQuadY, rrQuadEval4_of, rrQuadEval3_of, rrQuadEval2_of,
    rrQuadEval1_root, rrQuadEval2_root, rrQuadEval3_root, rrQuadEval4_root]

#print axioms rrQuadY_sample


noncomputable def rrQuadComplexRoot (j : Fin 4) : ℂ :=
  (Real.sqrt (rrLiftRadicand j : ℝ) : ℂ)

theorem rrQuadComplexRoot_sq (j : Fin 4) :
    rrQuadComplexRoot j ^ 2 = (rrLiftRadicand j : ℂ) := by
  unfold rrQuadComplexRoot
  exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ (rrLiftRadicand j : ℝ) by positivity)

noncomputable def rrQuadComplex1 : RRQuad1 →+* ℂ :=
  rrQuadraticAdjoinMap rrComplexEmbedding
    (rrLiftRadicand 0 : RRQuad0) (rrQuadComplexRoot 0) (by
      rw [map_natCast]
      exact rrQuadComplexRoot_sq 0)
theorem rrQuadComplex1_root :
    rrQuadComplex1 (AdjoinRoot.root rrQuadPoly1) = rrQuadComplexRoot 0 := by
  exact rrQuadraticAdjoinMap_root _ _ _ _
theorem rrQuadComplex1_of (a : RRQuad0) :
    rrQuadComplex1 (rrQuadOf1 a) = rrComplexEmbedding a := by
  exact rrQuadraticAdjoinMap_of _ _ _ _ _

noncomputable def rrQuadComplex2 : RRQuad2 →+* ℂ :=
  rrQuadraticAdjoinMap rrQuadComplex1
    (rrLiftRadicand 1 : RRQuad1) (rrQuadComplexRoot 1) (by
      rw [map_natCast]
      exact rrQuadComplexRoot_sq 1)
theorem rrQuadComplex2_root :
    rrQuadComplex2 (AdjoinRoot.root rrQuadPoly2) = rrQuadComplexRoot 1 := by
  exact rrQuadraticAdjoinMap_root _ _ _ _
theorem rrQuadComplex2_of (a : RRQuad1) :
    rrQuadComplex2 (rrQuadOf2 a) = rrQuadComplex1 a := by
  exact rrQuadraticAdjoinMap_of _ _ _ _ _

noncomputable def rrQuadComplex3 : RRQuad3 →+* ℂ :=
  rrQuadraticAdjoinMap rrQuadComplex2
    (rrLiftRadicand 2 : RRQuad2) (rrQuadComplexRoot 2) (by
      rw [map_natCast]
      exact rrQuadComplexRoot_sq 2)
theorem rrQuadComplex3_root :
    rrQuadComplex3 (AdjoinRoot.root rrQuadPoly3) = rrQuadComplexRoot 2 := by
  exact rrQuadraticAdjoinMap_root _ _ _ _
theorem rrQuadComplex3_of (a : RRQuad2) :
    rrQuadComplex3 (rrQuadOf3 a) = rrQuadComplex2 a := by
  exact rrQuadraticAdjoinMap_of _ _ _ _ _

noncomputable def rrQuadComplex4 : RRQuad4 →+* ℂ :=
  rrQuadraticAdjoinMap rrQuadComplex3
    (rrLiftRadicand 3 : RRQuad3) (rrQuadComplexRoot 3) (by
      rw [map_natCast]
      exact rrQuadComplexRoot_sq 3)
theorem rrQuadComplex4_root :
    rrQuadComplex4 (AdjoinRoot.root rrQuadPoly4) = rrQuadComplexRoot 3 := by
  exact rrQuadraticAdjoinMap_root _ _ _ _
theorem rrQuadComplex4_of (a : RRQuad3) :
    rrQuadComplex4 (rrQuadOf4 a) = rrQuadComplex3 a := by
  exact rrQuadraticAdjoinMap_of _ _ _ _ _

theorem rrQuadY_complex (j : Fin 4) :
    rrQuadComplex4 (rrQuadY j) = rrQuadComplexRoot j := by
  fin_cases j <;> simp [rrQuadY, rrQuadComplex4_of, rrQuadComplex3_of,
    rrQuadComplex2_of, rrQuadComplex1_root, rrQuadComplex2_root,
    rrQuadComplex3_root, rrQuadComplex4_root]

theorem rrQuadY_sq (j : Fin 4) :
    rrQuadY j ^ 2 = (rrLiftRadicand j : RRQuad4) := by
  have h1 := rrQuadraticAdjoin_root_sq (rrLiftRadicand 0 : RRQuad0)
  have h2 := rrQuadraticAdjoin_root_sq (rrLiftRadicand 1 : RRQuad1)
  have h3 := rrQuadraticAdjoin_root_sq (rrLiftRadicand 2 : RRQuad2)
  have h4 := rrQuadraticAdjoin_root_sq (rrLiftRadicand 3 : RRQuad3)
  fin_cases j
  · simpa [rrQuadY, rrQuadOf2, rrQuadOf3, rrQuadOf4, rrQuadPoly1, ← map_pow] using
      congrArg (fun a => rrQuadOf4 (rrQuadOf3 (rrQuadOf2 a))) h1
  · simpa [rrQuadY, rrQuadOf3, rrQuadOf4, rrQuadPoly2, ← map_pow] using
      congrArg (fun a => rrQuadOf4 (rrQuadOf3 a)) h2
  · simpa [rrQuadY, rrQuadOf4, rrQuadPoly3, ← map_pow] using congrArg rrQuadOf4 h3
  · simpa [rrQuadY, rrQuadPoly4] using h4

#print axioms rrQuadY_complex
#print axioms rrQuadY_sq


/-- Work inside complex subfields, avoiding a separate fraction-field
construction for each integral quotient. -/
theorem rrQuadraticComplex_injective_of_subfield {R : Type*}
    [CommRing R] [Nontrivial R] (f : R →+* ℂ)
    (hf : Function.Injective f) (K : Subfield ℂ)
    (hK : ∀ a : R, f a ∈ K)
    (d : R) (r : ℂ) (hr : r^2 = f d) (hind : r ∉ K) :
    Function.Injective (rrQuadraticAdjoinMap f d r hr) := by
  let e : R →+* K := f.codRestrict K hK
  have he : Function.Injective e := by
    intro a b h
    exact hf (congrArg Subtype.val h)
  have hh : ∀ t : K, r ≠ K.subtype t := by
    intro t ht
    exact hind (ht ▸ t.property)
  exact rrQuadraticAdjoinMap_injective e K.subtype he d r hr hh

/-- The actual integral tower is injective if the successive radicals
are excluded from subfields containing the preceding integral images. -/
theorem rrQuadComplex4_injective_of_subfields
    (K0 K1 K2 K3 : Subfield ℂ)
    (h0 : ∀ a : RRQuad0, rrComplexEmbedding a ∈ K0)
    (h1 : ∀ a : RRQuad1, rrQuadComplex1 a ∈ K1)
    (h2 : ∀ a : RRQuad2, rrQuadComplex2 a ∈ K2)
    (h3 : ∀ a : RRQuad3, rrQuadComplex3 a ∈ K3)
    (n0 : rrQuadComplexRoot 0 ∉ K0)
    (n1 : rrQuadComplexRoot 1 ∉ K1)
    (n2 : rrQuadComplexRoot 2 ∉ K2)
    (n3 : rrQuadComplexRoot 3 ∉ K3) :
    Function.Injective rrQuadComplex4 := by
  letI : Nontrivial RRQuad0 := rrComplexEmbedding.domain_nontrivial
  letI : Nontrivial RRQuad1 := rrQuadComplex1.domain_nontrivial
  letI : Nontrivial RRQuad2 := rrQuadComplex2.domain_nontrivial
  letI : Nontrivial RRQuad3 := rrQuadComplex3.domain_nontrivial
  have i1 : Function.Injective rrQuadComplex1 :=
    rrQuadraticComplex_injective_of_subfield rrComplexEmbedding
      rrComplexEmbedding_injective K0 h0 _ _ _ n0
  have i2 : Function.Injective rrQuadComplex2 :=
    rrQuadraticComplex_injective_of_subfield rrQuadComplex1 i1 K1 h1 _ _ _ n1
  have i3 : Function.Injective rrQuadComplex3 :=
    rrQuadraticComplex_injective_of_subfield rrQuadComplex2 i2 K2 h2 _ _ _ n2
  exact rrQuadraticComplex_injective_of_subfield rrQuadComplex3 i3 K3 h3 _ _ _ n3

#print axioms rrQuadComplex4_injective_of_subfields


/-- Once the concrete complex map is injective, the actual integral tower
supplies the geometric witness without further coordinate assumptions. -/
theorem rrEllipticWitness_of_quad_injective
    (hf : Function.Injective rrQuadComplex4) :
    ∃ X Y : Fin 4 → ℂ, rrEllipticLocus X Y ∧
      rrActiveUnits X Y ∧ ∀ b : RRLabel,
      Matrix.det (fun r j => rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b r
        (rrLeadingCols b j) :
        Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) ℂ) ≠ 0 := by
  let lift : RRQuad0 → RRQuad4 := fun a => rrQuadOf4 (rrQuadOf3 (rrQuadOf2 (rrQuadOf1 a)))
  have hc (a : RRQuad0) : rrQuadComplex4 (lift a) = rrComplexEmbedding a := by
    simp only [lift, rrQuadComplex4_of, rrQuadComplex3_of, rrQuadComplex2_of, rrQuadComplex1_of]
  have hs (a : RRQuad0) : rrQuadEval4 (lift a) = rrQuotientEval a := by
    simp only [lift, rrQuadEval4_of, rrQuadEval3_of, rrQuadEval2_of, rrQuadEval1_of]
  apply rrEllipticWitness_of_quadratic_model rrQuadComplex4 rrQuadEval4 hf
    (lift rrU) (lift rrI) rrQuadY
  · rw [hc]
    simp [rrComplexEmbedding, rrU, rrTargetMap_mk, rrTargetEval]
  · rw [hc]
    simp [rrComplexEmbedding, rrI, rrTargetMap_mk, rrTargetEval]
  · rw [hs]
    simp [rrU, rrQuotientEval_mk, rrIntegralEval]
  · rw [hs]
    simp [rrI, rrQuotientEval_mk, rrIntegralEval]
  · exact rrQuadY_sample
  · exact rrQuadY_sq

#print axioms rrEllipticWitness_of_quad_injective


/-- Odd-degree extensions cannot acquire a square root of a nonsquare
from the base field. This separates the cubic generator from the
multiquadratic square-class calculation. -/
theorem rrOddDegree_square_exclusion {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L]
    (hodd : ¬ 2 ∣ Module.finrank K L) (d : K)
    (hd : ∀ a : K, d ≠ a^2) (z : L) :
    algebraMap K L d ≠ z^2 := by
  intro hz
  let p : Polynomial K := Polynomial.X^2 - Polynomial.C d
  have hp : p.Monic := by
    dsimp [p]
    monicity <;> norm_num
  have hdeg : p.natDegree = 2 := by
    dsimp [p]
    compute_degree <;> simp
  have hroot : Polynomial.aeval z p = 0 := by
    simp [p, ← hz]
  have hint : IsIntegral K z := ⟨p,hp,hroot⟩
  have hle : (minpoly K z).natDegree ≤ 2 := by
    rw [← hdeg]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K z hroot) hp.ne_zero
  have hpos : 0 < (minpoly K z).natDegree := minpoly.natDegree_pos hint
  have hnot : (minpoly K z).natDegree ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.mp h1
    apply hd a
    apply (algebraMap K L).injective
    rw [map_pow, ha, hz]
  have htwo : (minpoly K z).natDegree = 2 := by omega
  apply hodd
  rw [← htwo]
  exact minpoly.degree_dvd hint

#print axioms rrOddDegree_square_exclusion


/-- The actual real cubic field inside the complex numbers. -/
noncomputable def rrCubicField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ({(rrRealRoot : ℂ)} : Set ℂ)

theorem rrCubicField_root_mem : (rrRealRoot : ℂ) ∈ rrCubicField := by
  exact IntermediateField.mem_adjoin_simple_self ℚ (rrRealRoot : ℂ)

theorem rrCubicField_integral : IsIntegral ℚ (rrRealRoot : ℂ) := by
  refine ⟨Polynomial.X^3 - Polynomial.C (2 : ℚ), ?_, ?_⟩
  · monicity <;> norm_num
  · have h : (rrRealRoot : ℂ)^3 = 2 := by exact_mod_cast rrRealRoot_cube
    simp [h]

#print axioms rrCubicField_root_mem
#print axioms rrCubicField_integral


theorem rrCubicField_finrank : Module.finrank ℚ rrCubicField = 3 := by
  unfold rrCubicField
  rw [IntermediateField.adjoin.finrank rrCubicField_integral]
  exact rrCubic_minpoly_degree (rrRealRoot : ℂ)
    (by exact_mod_cast rrRealRoot_cube) rrCubic_irreducible

theorem rrCubicField_square_exclusion (d : ℚ) (hd : ∀ a : ℚ, d ≠ a^2)
    (z : rrCubicField) : algebraMap ℚ rrCubicField d ≠ z^2 := by
  letI : FiniteDimensional ℚ rrCubicField :=
    IntermediateField.adjoin.finiteDimensional rrCubicField_integral
  apply rrOddDegree_square_exclusion
  · rw [rrCubicField_finrank]
    norm_num
  · exact hd

#print axioms rrCubicField_finrank
#print axioms rrCubicField_square_exclusion


/-- Concrete successive simple extensions inside C. -/
noncomputable def rrFieldI : IntermediateField rrCubicField ℂ :=
  IntermediateField.adjoin rrCubicField ({Complex.I} : Set ℂ)
theorem rrFieldI_mem : Complex.I ∈ rrFieldI :=
  IntermediateField.mem_adjoin_simple_self rrCubicField Complex.I

noncomputable def rrFieldQ1 : IntermediateField rrFieldI ℂ :=
  IntermediateField.adjoin rrFieldI ({rrQuadComplexRoot 0} : Set ℂ)
theorem rrFieldQ1_mem : rrQuadComplexRoot 0 ∈ rrFieldQ1 :=
  IntermediateField.mem_adjoin_simple_self rrFieldI (rrQuadComplexRoot 0)

noncomputable def rrFieldQ2 : IntermediateField rrFieldQ1 ℂ :=
  IntermediateField.adjoin rrFieldQ1 ({rrQuadComplexRoot 1} : Set ℂ)
theorem rrFieldQ2_mem : rrQuadComplexRoot 1 ∈ rrFieldQ2 :=
  IntermediateField.mem_adjoin_simple_self rrFieldQ1 (rrQuadComplexRoot 1)

noncomputable def rrFieldQ3 : IntermediateField rrFieldQ2 ℂ :=
  IntermediateField.adjoin rrFieldQ2 ({rrQuadComplexRoot 2} : Set ℂ)
theorem rrFieldQ3_mem : rrQuadComplexRoot 2 ∈ rrFieldQ3 :=
  IntermediateField.mem_adjoin_simple_self rrFieldQ2 (rrQuadComplexRoot 2)

noncomputable def rrFieldQ4 : IntermediateField rrFieldQ3 ℂ :=
  IntermediateField.adjoin rrFieldQ3 ({rrQuadComplexRoot 3} : Set ℂ)
theorem rrFieldQ4_mem : rrQuadComplexRoot 3 ∈ rrFieldQ4 :=
  IntermediateField.mem_adjoin_simple_self rrFieldQ3 (rrQuadComplexRoot 3)

/-- The simple extension by a root of a quadratic has a two-term
normal form whenever the root is not in the base field. -/
theorem rrSimpleQuadratic_span {K L : Type*} [Field K] [Field L] [Algebra K L]
    (r : L) (d : K) (hr : r^2 = algebraMap K L d)
    (hind : ∀ a : K, r ≠ algebraMap K L a)
    (z : IntermediateField.adjoin K ({r} : Set L)) :
    ∃ a b : K, z = algebraMap K _ a +
      algebraMap K _ b * IntermediateField.AdjoinSimple.gen K r := by
  let p : Polynomial K := Polynomial.X^2 - Polynomial.C d
  have hm : p.Monic := by dsimp [p]; monicity <;> norm_num
  have hd : p.natDegree = 2 := by dsimp [p]; compute_degree <;> simp
  have hz : Polynomial.aeval r p = 0 := by simp [p, hr]
  have hi : IsIntegral K r := ⟨p,hm,hz⟩
  have hle : (minpoly K r).natDegree ≤ 2 := by
    rw [← hd]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K r hz) hm.ne_zero
  have hpos := minpoly.natDegree_pos hi
  have hn : (minpoly K r).natDegree ≠ 1 := by
    intro h
    obtain ⟨a,ha⟩ := minpoly.natDegree_eq_one_iff.mp h
    exact hind a ha.symm
  have htwo : (minpoly K r).natDegree = 2 := by omega
  let B := IntermediateField.adjoin.powerBasis hi
  have hdim : B.dim = 2 := htwo
  let e : Fin 2 ≃ Fin B.dim := finCongr hdim.symm
  have h := B.basis.sum_repr z
  rw [← e.sum_comp, Fin.sum_univ_two] at h
  refine ⟨B.basis.repr z (e 0), B.basis.repr z (e 1), ?_⟩
  simp only [B.basis_eq_pow, Algebra.smul_def] at h
  have h0 : (e 0).val = 0 := rfl
  have h1 : (e 1).val = 1 := rfl
  rw [h0,h1,pow_zero,pow_one,mul_one] at h
  exact h.symm

#print axioms rrFieldI_mem
#print axioms rrFieldQ4_mem
#print axioms rrSimpleQuadratic_span


/-- Apply square-class exclusion directly in the actual simple extension. -/
theorem rrSimpleQuadratic_exclude {K L : Type*} [Field K] [Field L]
    [Algebra K L] [CharZero K]
    (r : L) (d c : K) (hr : r^2 = algebraMap K L d)
    (hd : ∀ a : K, d ≠ a^2)
    (hc : ∀ a : K, c ≠ a^2)
    (hcd : ∀ a : K, c*d ≠ a^2) :
    ∀ z : IntermediateField.adjoin K ({r} : Set L),
      algebraMap K _ c ≠ z^2 := by
  let E := IntermediateField.adjoin K ({r} : Set L)
  let t : E := IntermediateField.AdjoinSimple.gen K r
  have hind : ∀ a : K, r ≠ algebraMap K L a := by
    intro a ha
    apply hd a
    apply (algebraMap K L).injective
    rw [map_pow, ← ha, hr]
  have ht : t^2 = algebraMap K E d := by
    apply Subtype.ext
    exact hr
  have hn : ∀ a : K, t ≠ algebraMap K E a := by
    intro a ha
    exact hind a (congrArg Subtype.val ha)
  exact rrQuadraticExcludeNext_mul (algebraMap K E) t d c
    (by norm_num) ht hn (rrSimpleQuadratic_span r d hr hind) hc hcd

#print axioms rrSimpleQuadratic_exclude


/-- Rational square exclusions propagate through each concrete radical field. -/
theorem rrSimpleQuadratic_rat_exclude {K : Type*} [Field K] [CharZero K]
    [Algebra K ℂ] (r : ℂ) (d c : ℚ)
    (hr : r^2 = algebraMap K ℂ (d : K))
    (hd : ∀ a : K, (d : K) ≠ a^2)
    (hc : ∀ a : K, (c : K) ≠ a^2)
    (hcd : ∀ a : K, ((c*d : ℚ) : K) ≠ a^2)
    (z : IntermediateField.adjoin K ({r} : Set ℂ)) :
    (c : IntermediateField.adjoin K ({r} : Set ℂ)) ≠ z^2 := by
  have h := rrSimpleQuadratic_exclude r (d : K) (c : K) hr hd hc
    (by simpa only [Rat.cast_mul] using hcd) z
  simpa only [map_ratCast] using h

theorem rrCubicField_rat_exclude (c : ℚ) (hc : ∀ a : ℚ, c ≠ a^2)
    (z : rrCubicField) : (c : rrCubicField) ≠ z^2 := by
  simpa only [map_ratCast] using rrCubicField_square_exclusion c hc z

theorem rrClass0_1 (z : rrCubicField) : ((-1 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square (∅ : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_2 (z : rrCubicField) : ((20930721667525 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({0} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_3 (z : rrCubicField) : ((-20930721667525 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({0} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_4 (z : rrCubicField) : ((25623356340993 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({1} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_5 (z : rrCubicField) : ((-25623356340993 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({1} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_6 (z : rrCubicField) : ((536315339761136287474352325 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({0,1} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_7 (z : rrCubicField) : ((-536315339761136287474352325 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({0,1} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_8 (z : rrCubicField) : ((16528808543293 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({2} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_9 (z : rrCubicField) : ((-16528808543293 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({2} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_10 (z : rrCubicField) : ((345959891115475127114659825 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({0,2} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_11 (z : rrCubicField) : ((-345959891115475127114659825 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({0,2} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_12 (z : rrCubicField) : ((423523551196845962911109949 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({1,2} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_13 (z : rrCubicField) : ((-423523551196845962911109949 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({1,2} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_14 (z : rrCubicField) : ((8864653569742957442343391535081897706225 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({0,1,2} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_15 (z : rrCubicField) : ((-8864653569742957442343391535081897706225 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({0,1,2} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_16 (z : rrCubicField) : ((35232712592691 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({3} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_17 (z : rrCubicField) : ((-35232712592691 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({3} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_18 (z : rrCubicField) : ((737446100869518433647059775 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({0,3} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_19 (z : rrCubicField) : ((-737446100869518433647059775 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({0,3} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_20 (z : rrCubicField) : ((902780349622312856115482163 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({1,3} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_21 (z : rrCubicField) : ((-902780349622312856115482163 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({1,3} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_22 (z : rrCubicField) : ((18895844224855538647700690212716753856575 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({0,1,3} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_23 (z : rrCubicField) : ((-18895844224855538647700690212716753856575 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({0,1,3} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_24 (z : rrCubicField) : ((582354760905457864948871463 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({2,3} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_25 (z : rrCubicField) : ((-582354760905457864948871463 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({2,3} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_26 (z : rrCubicField) : ((12189105412270207721916269156910246339075 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({0,2,3} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_27 (z : rrCubicField) : ((-12189105412270207721916269156910246339075 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({0,2,3} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_28 (z : rrCubicField) : ((14921883555554326202019649037200354782759 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({1,2,3} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_29 (z : rrCubicField) : ((-14921883555554326202019649037200354782759 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({1,2,3} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_30 (z : rrCubicField) : ((312325791456525922498864508518725470616111065600201475 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_not_rat_square ({0,1,2,3} : Finset (Fin 4)) (by simp) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass0_31 (z : rrCubicField) : ((-312325791456525922498864508518725470616111065600201475 : ℚ) : rrCubicField) ≠ z^2 := by
  apply rrCubicField_rat_exclude
  intro a
  have h := rrQuadraticSubset_negative_not_rat_square ({0,1,2,3} : Finset (Fin 4)) a
  simpa [rrLiftRadicand, rrLiftXNat, Finset.prod_insert, Finset.prod_singleton] using h

theorem rrClass1_2 (z : rrFieldI) : ((20930721667525 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (20930721667525 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_2
  · convert rrClass0_3 using 1 <;> norm_num

theorem rrClass1_4 (z : rrFieldI) : ((25623356340993 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (25623356340993 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_4
  · convert rrClass0_5 using 1 <;> norm_num

theorem rrClass1_6 (z : rrFieldI) : ((536315339761136287474352325 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (536315339761136287474352325 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_6
  · convert rrClass0_7 using 1 <;> norm_num

theorem rrClass1_8 (z : rrFieldI) : ((16528808543293 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (16528808543293 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_8
  · convert rrClass0_9 using 1 <;> norm_num

theorem rrClass1_10 (z : rrFieldI) : ((345959891115475127114659825 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (345959891115475127114659825 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_10
  · convert rrClass0_11 using 1 <;> norm_num

theorem rrClass1_12 (z : rrFieldI) : ((423523551196845962911109949 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (423523551196845962911109949 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_12
  · convert rrClass0_13 using 1 <;> norm_num

theorem rrClass1_14 (z : rrFieldI) : ((8864653569742957442343391535081897706225 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (8864653569742957442343391535081897706225 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_14
  · convert rrClass0_15 using 1 <;> norm_num

theorem rrClass1_16 (z : rrFieldI) : ((35232712592691 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (35232712592691 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_16
  · convert rrClass0_17 using 1 <;> norm_num

theorem rrClass1_18 (z : rrFieldI) : ((737446100869518433647059775 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (737446100869518433647059775 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_18
  · convert rrClass0_19 using 1 <;> norm_num

theorem rrClass1_20 (z : rrFieldI) : ((902780349622312856115482163 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (902780349622312856115482163 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_20
  · convert rrClass0_21 using 1 <;> norm_num

theorem rrClass1_22 (z : rrFieldI) : ((18895844224855538647700690212716753856575 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (18895844224855538647700690212716753856575 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_22
  · convert rrClass0_23 using 1 <;> norm_num

theorem rrClass1_24 (z : rrFieldI) : ((582354760905457864948871463 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (582354760905457864948871463 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_24
  · convert rrClass0_25 using 1 <;> norm_num

theorem rrClass1_26 (z : rrFieldI) : ((12189105412270207721916269156910246339075 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (12189105412270207721916269156910246339075 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_26
  · convert rrClass0_27 using 1 <;> norm_num

theorem rrClass1_28 (z : rrFieldI) : ((14921883555554326202019649037200354782759 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (14921883555554326202019649037200354782759 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_28
  · convert rrClass0_29 using 1 <;> norm_num

theorem rrClass1_30 (z : rrFieldI) : ((312325791456525922498864508518725470616111065600201475 : ℚ) : rrFieldI) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (Complex.I) (-1 : ℚ) (312325791456525922498864508518725470616111065600201475 : ℚ)
  · simpa using Complex.I_sq
  · exact rrClass0_1
  · exact rrClass0_30
  · convert rrClass0_31 using 1 <;> norm_num

theorem rrClass2_4 (z : rrFieldQ1) : ((25623356340993 : ℚ) : rrFieldQ1) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (rrQuadComplexRoot 0) (20930721667525 : ℚ) (25623356340993 : ℚ)
  · simpa [rrLiftRadicand, rrLiftXNat] using rrQuadComplexRoot_sq 0
  · exact rrClass1_2
  · exact rrClass1_4
  · convert rrClass1_6 using 1 <;> norm_num

theorem rrClass2_8 (z : rrFieldQ1) : ((16528808543293 : ℚ) : rrFieldQ1) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (rrQuadComplexRoot 0) (20930721667525 : ℚ) (16528808543293 : ℚ)
  · simpa [rrLiftRadicand, rrLiftXNat] using rrQuadComplexRoot_sq 0
  · exact rrClass1_2
  · exact rrClass1_8
  · convert rrClass1_10 using 1 <;> norm_num

theorem rrClass2_12 (z : rrFieldQ1) : ((423523551196845962911109949 : ℚ) : rrFieldQ1) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (rrQuadComplexRoot 0) (20930721667525 : ℚ) (423523551196845962911109949 : ℚ)
  · simpa [rrLiftRadicand, rrLiftXNat] using rrQuadComplexRoot_sq 0
  · exact rrClass1_2
  · exact rrClass1_12
  · convert rrClass1_14 using 1 <;> norm_num

theorem rrClass2_16 (z : rrFieldQ1) : ((35232712592691 : ℚ) : rrFieldQ1) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (rrQuadComplexRoot 0) (20930721667525 : ℚ) (35232712592691 : ℚ)
  · simpa [rrLiftRadicand, rrLiftXNat] using rrQuadComplexRoot_sq 0
  · exact rrClass1_2
  · exact rrClass1_16
  · convert rrClass1_18 using 1 <;> norm_num

theorem rrClass2_20 (z : rrFieldQ1) : ((902780349622312856115482163 : ℚ) : rrFieldQ1) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (rrQuadComplexRoot 0) (20930721667525 : ℚ) (902780349622312856115482163 : ℚ)
  · simpa [rrLiftRadicand, rrLiftXNat] using rrQuadComplexRoot_sq 0
  · exact rrClass1_2
  · exact rrClass1_20
  · convert rrClass1_22 using 1 <;> norm_num

theorem rrClass2_24 (z : rrFieldQ1) : ((582354760905457864948871463 : ℚ) : rrFieldQ1) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (rrQuadComplexRoot 0) (20930721667525 : ℚ) (582354760905457864948871463 : ℚ)
  · simpa [rrLiftRadicand, rrLiftXNat] using rrQuadComplexRoot_sq 0
  · exact rrClass1_2
  · exact rrClass1_24
  · convert rrClass1_26 using 1 <;> norm_num

theorem rrClass2_28 (z : rrFieldQ1) : ((14921883555554326202019649037200354782759 : ℚ) : rrFieldQ1) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (rrQuadComplexRoot 0) (20930721667525 : ℚ) (14921883555554326202019649037200354782759 : ℚ)
  · simpa [rrLiftRadicand, rrLiftXNat] using rrQuadComplexRoot_sq 0
  · exact rrClass1_2
  · exact rrClass1_28
  · convert rrClass1_30 using 1 <;> norm_num

theorem rrClass3_8 (z : rrFieldQ2) : ((16528808543293 : ℚ) : rrFieldQ2) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (rrQuadComplexRoot 1) (25623356340993 : ℚ) (16528808543293 : ℚ)
  · simpa [rrLiftRadicand, rrLiftXNat] using rrQuadComplexRoot_sq 1
  · exact rrClass2_4
  · exact rrClass2_8
  · convert rrClass2_12 using 1 <;> norm_num

theorem rrClass3_16 (z : rrFieldQ2) : ((35232712592691 : ℚ) : rrFieldQ2) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (rrQuadComplexRoot 1) (25623356340993 : ℚ) (35232712592691 : ℚ)
  · simpa [rrLiftRadicand, rrLiftXNat] using rrQuadComplexRoot_sq 1
  · exact rrClass2_4
  · exact rrClass2_16
  · convert rrClass2_20 using 1 <;> norm_num

theorem rrClass3_24 (z : rrFieldQ2) : ((582354760905457864948871463 : ℚ) : rrFieldQ2) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (rrQuadComplexRoot 1) (25623356340993 : ℚ) (582354760905457864948871463 : ℚ)
  · simpa [rrLiftRadicand, rrLiftXNat] using rrQuadComplexRoot_sq 1
  · exact rrClass2_4
  · exact rrClass2_24
  · convert rrClass2_28 using 1 <;> norm_num

theorem rrClass4_16 (z : rrFieldQ3) : ((35232712592691 : ℚ) : rrFieldQ3) ≠ z^2 := by
  apply rrSimpleQuadratic_rat_exclude (rrQuadComplexRoot 2) (16528808543293 : ℚ) (35232712592691 : ℚ)
  · simpa [rrLiftRadicand, rrLiftXNat] using rrQuadComplexRoot_sq 2
  · exact rrClass3_8
  · exact rrClass3_16
  · convert rrClass3_24 using 1 <;> norm_num

#print axioms rrClass4_16


theorem rrBase_image_mem (a : RRQuad0) : rrComplexEmbedding a ∈ rrFieldI.toSubfield := by
  have hu : (rrRealRoot : ℂ) ∈ rrFieldI.toSubfield :=
    rrFieldI.algebraMap_mem ⟨_, rrCubicField_root_mem⟩
  have hi : Complex.I ∈ rrFieldI.toSubfield := rrFieldI_mem
  obtain ⟨A,B,C,D,E,F,rfl⟩ := rrSix_surjective a
  unfold rrComplexEmbedding
  rw [rrTargetMap_six_explicit]
  exact rrFieldI.toSubfield.add_mem
    (rrFieldI.toSubfield.add_mem
      (rrFieldI.toSubfield.add_mem
        (rrFieldI.toSubfield.add_mem
          (rrFieldI.toSubfield.add_mem (rrFieldI.toSubfield.intCast_mem A)
            (rrFieldI.toSubfield.mul_mem (rrFieldI.toSubfield.intCast_mem B) hu))
          (rrFieldI.toSubfield.mul_mem (rrFieldI.toSubfield.intCast_mem C)
            (rrFieldI.toSubfield.pow_mem hu 2)))
        (rrFieldI.toSubfield.mul_mem (rrFieldI.toSubfield.intCast_mem D) hi))
      (rrFieldI.toSubfield.mul_mem
        (rrFieldI.toSubfield.mul_mem (rrFieldI.toSubfield.intCast_mem E) hu) hi))
    (rrFieldI.toSubfield.mul_mem
      (rrFieldI.toSubfield.mul_mem (rrFieldI.toSubfield.intCast_mem F)
        (rrFieldI.toSubfield.pow_mem hu 2)) hi)

theorem rrQuadImage1 (z : RRQuad1) : rrQuadComplex1 z ∈ rrFieldQ1.toSubfield := by
  letI : Nontrivial RRQuad0 := rrComplexEmbedding.domain_nontrivial
  obtain ⟨a,b,h⟩ := rrQuadraticAdjoin_span (rrLiftRadicand 0 : RRQuad0) z
  change z = rrQuadOf1 a + rrQuadOf1 b * AdjoinRoot.root rrQuadPoly1 at h
  rw [h, map_add, map_mul, rrQuadComplex1_of, rrQuadComplex1_of, rrQuadComplex1_root]
  have ha : rrComplexEmbedding a ∈ rrFieldQ1.toSubfield :=
    rrFieldQ1.algebraMap_mem (⟨_, rrBase_image_mem a⟩ : rrFieldI)
  have hb : rrComplexEmbedding b ∈ rrFieldQ1.toSubfield :=
    rrFieldQ1.algebraMap_mem (⟨_, rrBase_image_mem b⟩ : rrFieldI)
  exact rrFieldQ1.toSubfield.add_mem ha
    (rrFieldQ1.toSubfield.mul_mem hb rrFieldQ1_mem)

theorem rrQuadImage2 (z : RRQuad2) : rrQuadComplex2 z ∈ rrFieldQ2.toSubfield := by
  letI : Nontrivial RRQuad1 := rrQuadComplex1.domain_nontrivial
  obtain ⟨a,b,h⟩ := rrQuadraticAdjoin_span (rrLiftRadicand 1 : RRQuad1) z
  change z = rrQuadOf2 a + rrQuadOf2 b * AdjoinRoot.root rrQuadPoly2 at h
  rw [h, map_add, map_mul, rrQuadComplex2_of, rrQuadComplex2_of, rrQuadComplex2_root]
  have ha : rrQuadComplex1 a ∈ rrFieldQ2.toSubfield :=
    rrFieldQ2.algebraMap_mem (⟨_, rrQuadImage1 a⟩ : rrFieldQ1)
  have hb : rrQuadComplex1 b ∈ rrFieldQ2.toSubfield :=
    rrFieldQ2.algebraMap_mem (⟨_, rrQuadImage1 b⟩ : rrFieldQ1)
  exact rrFieldQ2.toSubfield.add_mem ha
    (rrFieldQ2.toSubfield.mul_mem hb rrFieldQ2_mem)

theorem rrQuadImage3 (z : RRQuad3) : rrQuadComplex3 z ∈ rrFieldQ3.toSubfield := by
  letI : Nontrivial RRQuad2 := rrQuadComplex2.domain_nontrivial
  obtain ⟨a,b,h⟩ := rrQuadraticAdjoin_span (rrLiftRadicand 2 : RRQuad2) z
  change z = rrQuadOf3 a + rrQuadOf3 b * AdjoinRoot.root rrQuadPoly3 at h
  rw [h, map_add, map_mul, rrQuadComplex3_of, rrQuadComplex3_of, rrQuadComplex3_root]
  have ha : rrQuadComplex2 a ∈ rrFieldQ3.toSubfield :=
    rrFieldQ3.algebraMap_mem (⟨_, rrQuadImage2 a⟩ : rrFieldQ2)
  have hb : rrQuadComplex2 b ∈ rrFieldQ3.toSubfield :=
    rrFieldQ3.algebraMap_mem (⟨_, rrQuadImage2 b⟩ : rrFieldQ2)
  exact rrFieldQ3.toSubfield.add_mem ha
    (rrFieldQ3.toSubfield.mul_mem hb rrFieldQ3_mem)

theorem rrQuadRoot_excluded0 : rrQuadComplexRoot 0 ∉ rrFieldI.toSubfield := by
  intro h
  let z : rrFieldI := ⟨_,h⟩
  apply rrClass1_2 z
  apply Subtype.ext
  change (((20930721667525 : ℚ) : rrFieldI) : ℂ) = rrQuadComplexRoot 0 ^ 2
  rw [rrQuadComplexRoot_sq, rrLiftRadicand_values.1]
  change (((20930721667525 : ℚ) : rrFieldI) : ℂ) = _
  change (algebraMap rrFieldI ℂ) ((20930721667525 : ℚ) : rrFieldI) = (20930721667525 : ℂ)
  rw [map_ratCast]
  first | exact Rat.cast_natCast (α := ℂ) 20930721667525 | exact Rat.cast_ofNat (α := ℂ) 20930721667525 | norm_cast

theorem rrQuadRoot_excluded1 : rrQuadComplexRoot 1 ∉ rrFieldQ1.toSubfield := by
  intro h
  let z : rrFieldQ1 := ⟨_,h⟩
  apply rrClass2_4 z
  apply Subtype.ext
  change (((25623356340993 : ℚ) : rrFieldQ1) : ℂ) = rrQuadComplexRoot 1 ^ 2
  rw [rrQuadComplexRoot_sq, rrLiftRadicand_values.2.1]
  change (((25623356340993 : ℚ) : rrFieldQ1) : ℂ) = _
  change (algebraMap rrFieldQ1 ℂ) ((25623356340993 : ℚ) : rrFieldQ1) = (25623356340993 : ℂ)
  rw [map_ratCast]
  first | exact Rat.cast_natCast (α := ℂ) 25623356340993 | exact Rat.cast_ofNat (α := ℂ) 25623356340993 | norm_cast

theorem rrQuadRoot_excluded2 : rrQuadComplexRoot 2 ∉ rrFieldQ2.toSubfield := by
  intro h
  let z : rrFieldQ2 := ⟨_,h⟩
  apply rrClass3_8 z
  apply Subtype.ext
  change (((16528808543293 : ℚ) : rrFieldQ2) : ℂ) = rrQuadComplexRoot 2 ^ 2
  rw [rrQuadComplexRoot_sq, rrLiftRadicand_values.2.2.1]
  change (((16528808543293 : ℚ) : rrFieldQ2) : ℂ) = _
  change (algebraMap rrFieldQ2 ℂ) ((16528808543293 : ℚ) : rrFieldQ2) = (16528808543293 : ℂ)
  rw [map_ratCast]
  first | exact Rat.cast_natCast (α := ℂ) 16528808543293 | exact Rat.cast_ofNat (α := ℂ) 16528808543293 | norm_cast

theorem rrQuadRoot_excluded3 : rrQuadComplexRoot 3 ∉ rrFieldQ3.toSubfield := by
  intro h
  let z : rrFieldQ3 := ⟨_,h⟩
  apply rrClass4_16 z
  apply Subtype.ext
  change (((35232712592691 : ℚ) : rrFieldQ3) : ℂ) = rrQuadComplexRoot 3 ^ 2
  rw [rrQuadComplexRoot_sq, rrLiftRadicand_values.2.2.2]
  change (((35232712592691 : ℚ) : rrFieldQ3) : ℂ) = _
  change (algebraMap rrFieldQ3 ℂ) ((35232712592691 : ℚ) : rrFieldQ3) = (35232712592691 : ℂ)
  rw [map_ratCast]
  first | exact Rat.cast_natCast (α := ℂ) 35232712592691 | exact Rat.cast_ofNat (α := ℂ) 35232712592691 | norm_cast

theorem rrQuadComplex4_injective : Function.Injective rrQuadComplex4 :=
  rrQuadComplex4_injective_of_subfields rrFieldI.toSubfield rrFieldQ1.toSubfield
    rrFieldQ2.toSubfield rrFieldQ3.toSubfield rrBase_image_mem rrQuadImage1
    rrQuadImage2 rrQuadImage3 rrQuadRoot_excluded0 rrQuadRoot_excluded1
    rrQuadRoot_excluded2 rrQuadRoot_excluded3

theorem rrEllipticWitness :
    ∃ X Y : Fin 4 → ℂ, rrEllipticLocus X Y ∧
      rrActiveUnits X Y ∧ ∀ b : RRLabel,
      Matrix.det (fun r j => rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b r
        (rrLeadingCols b j) :
        Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) ℂ) ≠ 0 :=
  rrEllipticWitness_of_quad_injective rrQuadComplex4_injective

#print axioms rrQuadComplex4_injective
#print axioms rrEllipticWitness


/-- Exact determinant-scaled parametrization of a split kernel, over any field. -/
noncomputable def rrSplitKernelEquiv {K : Type*} [Field K] {m k : Type*}
    [Fintype m] [DecidableEq m] [Fintype k]
    (A : Matrix m m K) (B : Matrix m k K) (h : A.det ≠ 0) :
    (k → K) ≃ { p : (m → K) × (k → K) // A.mulVec p.1 + B.mulVec p.2 = 0 } where
  toFun t := ⟨pivotBlock A B t, pivotBlock_kernel A B t⟩
  invFun p := A.det⁻¹ • p.val.2
  left_inv t := by
    change A.det⁻¹ • (A.det • t) = t
    simp [smul_smul, inv_mul_cancel₀ h]
  right_inv p := by
    apply Subtype.ext
    obtain ⟨⟨x,y⟩,hp⟩ := p
    change pivotBlock A B (A.det⁻¹ • y) = (x,y)
    have hr := pivotBlock_scaled_recovery A B x y hp
    have hs : pivotBlock A B (A.det⁻¹ • y) =
        (A.det⁻¹ • (pivotBlock A B y).1, A.det⁻¹ • (pivotBlock A B y).2) := by
      simp [pivotBlock, pivotVector_adjugate, Matrix.mulVec_smul, smul_smul, mul_comm,
        smul_neg]
    rw [hs,hr]
    simp [smul_smul, inv_mul_cancel₀ h]

#print axioms rrSplitKernelEquiv


/-- The six free columns, in their original increasing order. -/
def rrFreeCols (b : RRLabel) : Fin 6 → Fin (rrColumnCount (rrN b)) :=
  fun j => ⟨rrRowCount (rrN b) + j.val, by
    have hj := j.isLt
    unfold rrRowCount rrColumnCount
    have hn : 6 ≤ rrN b := by unfold rrN; omega
    omega⟩

def rrChartLeading {K : Type*} (b : RRLabel)
    (M : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K) :
    Matrix (Fin (rrRowCount (rrN b))) (Fin (rrRowCount (rrN b))) K :=
  fun r j => M r (rrLeadingCols b j)

def rrChartFree {K : Type*} (b : RRLabel)
    (M : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K) :
    Matrix (Fin (rrRowCount (rrN b))) (Fin 6) K :=
  fun r j => M r (rrFreeCols b j)

noncomputable def rrSampleSixEquiv (b : RRLabel) :
    (Fin 6 → RRField) ≃
      {p : (Fin (rrRowCount (rrN b)) → RRField) × (Fin 6 → RRField) //
        (rrChartLeading b (rrSampleChart b)).mulVec p.1 +
        (rrChartFree b (rrSampleChart b)).mulVec p.2 = 0} :=
  rrSplitKernelEquiv _ _ (rrAllLeadingPivots b)

/-- A single legal elliptic witness supports all 1296 six-parameter split kernels. -/
theorem rrEllipticSixEquiv :
    ∃ X Y : Fin 4 → ℂ, rrEllipticLocus X Y ∧ rrActiveUnits X Y ∧
      ∀ b : RRLabel, Nonempty
        ((Fin 6 → ℂ) ≃
          {p : (Fin (rrRowCount (rrN b)) → ℂ) × (Fin 6 → ℂ) //
            (rrChartLeading b (rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b)).mulVec p.1 +
            (rrChartFree b (rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b)).mulVec p.2 = 0}) := by
  obtain ⟨X,Y,hE,hU,hD⟩ := rrEllipticWitness
  exact ⟨X,Y,hE,hU,fun b => ⟨rrSplitKernelEquiv _ _ (hD b)⟩⟩

#print axioms rrSampleSixEquiv
#print axioms rrEllipticSixEquiv


theorem rrColumnCount_split (b : RRLabel) :
    rrRowCount (rrN b) + 6 = rrColumnCount (rrN b) := by
  unfold rrRowCount rrColumnCount
  have hn : 6 ≤ rrN b := by unfold rrN; omega
  omega

def rrColumnEquiv (b : RRLabel) :
    Fin (rrRowCount (rrN b)) ⊕ Fin 6 ≃ Fin (rrColumnCount (rrN b)) :=
  finSumFinEquiv.trans (finCongr (rrColumnCount_split b))

theorem rrColumnEquiv_left (b : RRLabel) (j : Fin (rrRowCount (rrN b))) :
    rrColumnEquiv b (Sum.inl j) = rrLeadingCols b j := by
  apply Fin.ext
  rfl

theorem rrColumnEquiv_right (b : RRLabel) (j : Fin 6) :
    rrColumnEquiv b (Sum.inr j) = rrFreeCols b j := by
  apply Fin.ext
  rfl

theorem rrFull_mulVec_split {K : Type*} [Field K] (b : RRLabel)
    (M : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K)
    (v : Fin (rrColumnCount (rrN b)) → K) :
    M.mulVec v =
      (rrChartLeading b M).mulVec (v ∘ rrLeadingCols b) +
      (rrChartFree b M).mulVec (v ∘ rrFreeCols b) := by
  funext r
  change (∑ j, M r j * v j) =
    (∑ j, M r (rrLeadingCols b j) * v (rrLeadingCols b j)) +
    (∑ j, M r (rrFreeCols b j) * v (rrFreeCols b j))
  rw [← (rrColumnEquiv b).sum_comp, Fintype.sum_sum_type]
  simp only [rrColumnEquiv_left, rrColumnEquiv_right]

noncomputable def rrFullKernelEquiv {K : Type*} [Field K] (b : RRLabel)
    (M : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K)
    (h : (rrChartLeading b M).det ≠ 0) :
    (Fin 6 → K) ≃ {v : Fin (rrColumnCount (rrN b)) → K // M.mulVec v = 0} :=
  (rrSplitKernelEquiv _ _ h).trans {
    toFun := fun p => ⟨fun j => Sum.elim p.val.1 p.val.2 ((rrColumnEquiv b).symm j), by
      rw [rrFull_mulVec_split]
      have hL : (fun j => Sum.elim p.val.1 p.val.2 ((rrColumnEquiv b).symm j)) ∘
          rrLeadingCols b = p.val.1 := by
        funext j
        change Sum.elim p.val.1 p.val.2 ((rrColumnEquiv b).symm (rrLeadingCols b j)) = _
        rw [← rrColumnEquiv_left, Equiv.symm_apply_apply]
        rfl
      have hR : (fun j => Sum.elim p.val.1 p.val.2 ((rrColumnEquiv b).symm j)) ∘
          rrFreeCols b = p.val.2 := by
        funext j
        change Sum.elim p.val.1 p.val.2 ((rrColumnEquiv b).symm (rrFreeCols b j)) = _
        rw [← rrColumnEquiv_right, Equiv.symm_apply_apply]
        rfl
      rw [hL,hR]
      exact p.property⟩
    invFun := fun v => ⟨(v.val ∘ rrLeadingCols b, v.val ∘ rrFreeCols b),
      (rrFull_mulVec_split b M v.val).symm.trans v.property⟩
    left_inv := by
      intro p
      apply Subtype.ext
      apply Prod.ext
      · funext j
        change Sum.elim p.val.1 p.val.2 ((rrColumnEquiv b).symm (rrLeadingCols b j)) = _
        rw [← rrColumnEquiv_left, Equiv.symm_apply_apply]
        rfl
      · funext j
        change Sum.elim p.val.1 p.val.2 ((rrColumnEquiv b).symm (rrFreeCols b j)) = _
        rw [← rrColumnEquiv_right, Equiv.symm_apply_apply]
        rfl
    right_inv := by
      intro v
      apply Subtype.ext
      funext j
      obtain ⟨s,rfl⟩ := (rrColumnEquiv b).surjective j
      change Sum.elim (v.val ∘ rrLeadingCols b) (v.val ∘ rrFreeCols b)
        ((rrColumnEquiv b).symm (rrColumnEquiv b s)) = v.val (rrColumnEquiv b s)
      rw [Equiv.symm_apply_apply]
      cases s with
      | inl a => rw [rrColumnEquiv_left]; rfl
      | inr a => rw [rrColumnEquiv_right]; rfl
  }

noncomputable def rrSampleFullEquiv (b : RRLabel) :=
  rrFullKernelEquiv b (rrSampleChart b) (rrAllLeadingPivots b)

theorem rrEllipticFullEquiv :
    ∃ X Y : Fin 4 → ℂ, rrEllipticLocus X Y ∧ rrActiveUnits X Y ∧
      ∀ b : RRLabel, Nonempty ((Fin 6 → ℂ) ≃
        {v : Fin (rrColumnCount (rrN b)) → ℂ //
          (rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b).mulVec v = 0}) := by
  obtain ⟨X,Y,hE,hU,hD⟩ := rrEllipticWitness
  exact ⟨X,Y,hE,hU,fun b => ⟨rrFullKernelEquiv b _ (hD b)⟩⟩

#print axioms rrSampleFullEquiv
#print axioms rrEllipticFullEquiv


/-- The original-order kernel as an actual submodule. -/
def rrKernelSubmodule {K : Type*} [Field K] (b : RRLabel)
    (M : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K) :
    Submodule K (Fin (rrColumnCount (rrN b)) → K) where
  carrier := {v | M.mulVec v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change M.mulVec x = 0 at hx
    change M.mulVec y = 0 at hy
    change M.mulVec (x+y) = 0
    rw [Matrix.mulVec_add, hx, hy, add_zero]
  smul_mem' := by
    intro a x hx
    change M.mulVec x = 0 at hx
    change M.mulVec (a • x) = 0
    rw [Matrix.mulVec_smul, hx, smul_zero]

/-- Exact recovery from the six original free coordinates is linear. -/
noncomputable def rrKernelRecoveryLinear {K : Type*} [Field K] (b : RRLabel)
    (M : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K) :
    rrKernelSubmodule b M →ₗ[K] (Fin 6 → K) where
  toFun v := (rrChartLeading b M).det⁻¹ • (v.val ∘ rrFreeCols b)
  map_add' x y := by
    funext j
    change (rrChartLeading b M).det⁻¹ * (x.val (rrFreeCols b j) + y.val (rrFreeCols b j)) = _
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, mul_add]
  map_smul' a x := by
    funext j
    change (rrChartLeading b M).det⁻¹ * (a * x.val (rrFreeCols b j)) = _
    simp [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    ring

noncomputable def rrFullKernelLinearEquiv {K : Type*} [Field K] (b : RRLabel)
    (M : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K)
    (h : (rrChartLeading b M).det ≠ 0) :
    (Fin 6 → K) ≃ₗ[K] rrKernelSubmodule b M := by
  let e := rrFullKernelEquiv b M h
  have he : Function.Bijective (rrKernelRecoveryLinear b M) := by
    change Function.Bijective (fun v : rrKernelSubmodule b M => e.symm ⟨v.val,v.property⟩)
    exact e.symm.bijective
  exact (LinearEquiv.ofBijective (rrKernelRecoveryLinear b M) he).symm

theorem rrEllipticLinearEquiv :
    ∃ X Y : Fin 4 → ℂ, rrEllipticLocus X Y ∧ rrActiveUnits X Y ∧
      ∀ b : RRLabel, Nonempty ((Fin 6 → ℂ) ≃ₗ[ℂ]
        rrKernelSubmodule b (rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b)) := by
  obtain ⟨X,Y,hE,hU,hD⟩ := rrEllipticWitness
  exact ⟨X,Y,hE,hU,fun b => ⟨rrFullKernelLinearEquiv b _ (hD b)⟩⟩

#print axioms rrFullKernelLinearEquiv
#print axioms rrEllipticLinearEquiv


/-- D12-C: the six basis vectors in original free-column order. -/
noncomputable def rrFullKernelBasis {K : Type*} [Field K] (b : RRLabel)
    (M : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K)
    (h : (rrChartLeading b M).det ≠ 0) : Module.Basis (Fin 6) K (rrKernelSubmodule b M) :=
  Module.Basis.ofEquivFun (rrFullKernelLinearEquiv b M h).symm

theorem rrFullKernelFinrank {K : Type*} [Field K] (b : RRLabel)
    (M : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K)
    (h : (rrChartLeading b M).det ≠ 0) :
    Module.finrank K (rrKernelSubmodule b M) = 6 := by
  rw [Module.finrank_eq_card_basis (rrFullKernelBasis b M h)]
  simp

/-- Each ordered basis vector is the image of the corresponding standard unit vector. -/
theorem rrFullKernelBasis_apply {K : Type*} [Field K] (b : RRLabel)
    (M : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K)
    (h : (rrChartLeading b M).det ≠ 0) (i : Fin 6) :
    rrFullKernelBasis b M h i = rrFullKernelLinearEquiv b M h (Pi.single i 1) := by
  simp [rrFullKernelBasis]

/-- Coefficients are recovered exactly from the original free columns, with
    the same determinant normalization as the verified split-kernel map. -/
theorem rrFullKernelBasisRecovery {K : Type*} [Field K] (b : RRLabel)
    (M : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K)
    (h : (rrChartLeading b M).det ≠ 0)
    (v : rrKernelSubmodule b M) (i : Fin 6) :
    (rrFullKernelBasis b M h).repr v i =
      (rrChartLeading b M).det⁻¹ * v.val (rrFreeCols b i) := by
  rw [rrFullKernelBasis, Module.Basis.ofEquivFun_repr_apply]
  rfl

theorem rrFullKernelBasisReconstruct {K : Type*} [Field K] (b : RRLabel)
    (M : Matrix (Fin (rrRowCount (rrN b))) (Fin (rrColumnCount (rrN b))) K)
    (h : (rrChartLeading b M).det ≠ 0) (v : rrKernelSubmodule b M) :
    (∑ i : Fin 6, ((rrChartLeading b M).det⁻¹ * v.val (rrFreeCols b i)) •
      rrFullKernelBasis b M h i) = v := by
  simpa only [rrFullKernelBasisRecovery] using (rrFullKernelBasis b M h).sum_repr v

/-- One and the same legal elliptic witness supports the ordered bases and
    six-dimensional kernels for every label. -/
theorem rrEllipticKernelFinrank :
    ∃ X Y : Fin 4 → ℂ, rrEllipticLocus X Y ∧ rrActiveUnits X Y ∧
      ∀ b : RRLabel,
        Module.finrank ℂ
          (rrKernelSubmodule b (rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b)) = 6 := by
  obtain ⟨X,Y,hE,hU,hD⟩ := rrEllipticWitness
  exact ⟨X,Y,hE,hU,fun b => rrFullKernelFinrank b _ (hD b)⟩

theorem rrEllipticOrderedKernelBasis :
    ∃ X Y : Fin 4 → ℂ, rrEllipticLocus X Y ∧ rrActiveUnits X Y ∧
      ∀ b : RRLabel, ∃ B : Module.Basis (Fin 6) ℂ
          (rrKernelSubmodule b (rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b)),
        Module.finrank ℂ
          (rrKernelSubmodule b (rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b)) = 6 ∧
        ∀ (v : rrKernelSubmodule b (rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b))
          (i : Fin 6),
          B.repr v i =
            (rrChartLeading b (rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b)).det⁻¹ *
              v.val (rrFreeCols b i) := by
  obtain ⟨X,Y,hE,hU,hD⟩ := rrEllipticWitness
  refine ⟨X,Y,hE,hU,fun b => ?_⟩
  let M := rrChartMatrix (rrRealRoot : ℂ) Complex.I X Y b
  have hM : (rrChartLeading b M).det ≠ 0 := hD b
  refine ⟨rrFullKernelBasis b M hM, rrFullKernelFinrank b M hM, ?_⟩
  intro v i
  exact rrFullKernelBasisRecovery b M hM v i

#print axioms rrFullKernelBasis
#print axioms rrFullKernelFinrank
#print axioms rrFullKernelBasis_apply
#print axioms rrFullKernelBasisRecovery
#print axioms rrFullKernelBasisReconstruct
#print axioms rrEllipticKernelFinrank
#print axioms rrEllipticOrderedKernelBasis

end Multicubes
