module

public import AtlasK4PhaseProjection0
public import AtlasK4PhaseProjection1
public import AtlasK4PhaseProjection2
public import AtlasK4PhaseProjection3
public import AtlasK4PhaseProjection4
public import AtlasK4PhaseProjection5
public import AtlasK4PhaseProjection6

public import AtlasK4PhasePackInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace AtlasK4Phase202
open AtlasPackedDot AtlasK4PhasePacking Matrix

theorem projected_coefficients (i : Fin n) : ∀ j : Fin n,
    digit radix (cn j) (n-1-i.val) = fastPhaseSum i j := by
  fin_cases i
  · exact proj0
  · exact proj1
  · exact proj2
  · exact proj3
  · exact proj4
  · exact proj5
  · exact proj6
  · exact proj7
  · exact proj8
  · exact proj9
  · exact proj10
  · exact proj11
  · exact proj12
  · exact proj13
  · exact proj14
  · exact proj15
  · exact proj16
  · exact proj17
  · exact proj18
  · exact proj19
  · exact proj20
  · exact proj21
  · exact proj22
  · exact proj23
  · exact proj24
  · exact proj25
  · exact proj26
  · exact proj27
  · exact proj28
  · exact proj29
  · exact proj30
  · exact proj31
  · exact proj32
  · exact proj33
  · exact proj34
  · exact proj35
  · exact proj36
  · exact proj37
  · exact proj38
  · exact proj39
  · exact proj40
  · exact proj41
  · exact proj42
  · exact proj43
  · exact proj44
  · exact proj45
  · exact proj46
  · exact proj47
  · exact proj48
  · exact proj49
  · exact proj50
  · exact proj51
  · exact proj52
  · exact proj53
  · exact proj54
  · exact proj55
  · exact proj56
  · exact proj57
  · exact proj58
  · exact proj59
  · exact proj60
  · exact proj61
  · exact proj62
  · exact proj63
  · exact proj64
  · exact proj65
  · exact proj66
  · exact proj67
  · exact proj68
  · exact proj69
  · exact proj70
  · exact proj71
  · exact proj72
  · exact proj73
  · exact proj74
  · exact proj75
  · exact proj76
  · exact proj77
  · exact proj78
  · exact proj79
  · exact proj80
  · exact proj81
  · exact proj82
  · exact proj83
  · exact proj84
  · exact proj85
  · exact proj86
  · exact proj87
  · exact proj88
  · exact proj89
  · exact proj90
  · exact proj91
  · exact proj92
  · exact proj93
  · exact proj94
  · exact proj95
  · exact proj96
  · exact proj97
  · exact proj98
  · exact proj99
  · exact proj100
  · exact proj101
  · exact proj102
  · exact proj103
  · exact proj104
  · exact proj105
  · exact proj106
  · exact proj107
  · exact proj108
  · exact proj109
  · exact proj110
  · exact proj111
  · exact proj112
  · exact proj113
  · exact proj114
  · exact proj115
  · exact proj116
  · exact proj117
  · exact proj118
  · exact proj119
  · exact proj120
  · exact proj121
  · exact proj122
  · exact proj123
  · exact proj124
  · exact proj125
  · exact proj126
  · exact proj127
  · exact proj128
  · exact proj129
  · exact proj130
  · exact proj131
  · exact proj132
  · exact proj133
  · exact proj134
  · exact proj135
  · exact proj136
  · exact proj137
  · exact proj138
  · exact proj139
  · exact proj140
  · exact proj141
  · exact proj142
  · exact proj143
  · exact proj144
  · exact proj145
  · exact proj146
  · exact proj147
  · exact proj148
  · exact proj149
  · exact proj150
  · exact proj151
  · exact proj152
  · exact proj153
  · exact proj154
  · exact proj155
  · exact proj156
  · exact proj157
  · exact proj158
  · exact proj159
  · exact proj160
  · exact proj161
  · exact proj162
  · exact proj163
  · exact proj164
  · exact proj165
  · exact proj166
  · exact proj167
  · exact proj168
  · exact proj169
  · exact proj170
  · exact proj171
  · exact proj172
  · exact proj173
  · exact proj174
  · exact proj175
  · exact proj176
  · exact proj177
  · exact proj178
  · exact proj179
  · exact proj180
  · exact proj181
  · exact proj182
  · exact proj183
  · exact proj184
  · exact proj185
  · exact proj186
  · exact proj187
  · exact proj188
  · exact proj189
  · exact proj190
  · exact proj191
  · exact proj192
  · exact proj193
  · exact proj194
  · exact proj195
  · exact proj196
  · exact proj197
  · exact proj198
  · exact proj199
  · exact proj200
  · exact proj201

theorem actual_phase202_inverse :
    T * actualPhaseSpecialization (ZMod 101) 36 = 1 := by
  have eq : Q = actualPhaseSpecialization (ZMod 101) 36 := by
    apply Matrix.ext
    intro i j
    rw [actual_fast_phase]
    exact congrArg (fun x : ℕ => (x : ZMod 101)) (projected_coefficients i j)
  rw [← eq, packed_inverse]

theorem actual_phase202_nonsingular :
    (actualPhaseSpecialization (ZMod 101) 36).det ≠ 0 := by
  intro h
  have e := congrArg Matrix.det actual_phase202_inverse
  rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at e
  exact (show (0 : ZMod 101) ≠ 1 by decide) e

#print axioms actual_phase202_inverse
#print axioms actual_phase202_nonsingular
end AtlasK4Phase202
