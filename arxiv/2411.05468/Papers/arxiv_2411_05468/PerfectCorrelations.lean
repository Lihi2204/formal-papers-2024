module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Hofer-Szabó, Szilárd Szalay,
   "Noncommuting common causes revisited", arXiv:2411.05468 (v1),
   https://arxiv.org/abs/2411.05468v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05468.TwoQubitFamilies

/-!
# Perfect Correlations: General, Discrete Finite, and Two-Qubit Theory

Formalizes Section 5.1 (`\label{sec:CCSperfcorr.theory}`: Proposition 14
`\label{prop:classmaxodet}`, and `\label{eq:2x2perfcorrABstate.gen}` /
`\label{eq:2x2perfcorrABstate.pure}`) of Gábor Hofer-Szabó and Szilárd Szalay,
*Noncommuting common causes revisited* (`arXiv:2411.05468v1`).

## Source correspondence
* `2025_NoncommutingCCS.tex` (`arXiv:2411.05468v1`):
  `\label{sec:CCSperfcorr.theory}`.

## Formalization Notes
None in this module.
-/

public section

open scoped ComplexOrder InnerProductSpace TensorProduct

namespace Papers.arxiv_2411_05468

section GeneralPerfectCorrelationAlgebra

variable {N : Type*} [CStarAlgebra N] [PartialOrder N]

/-- Marginal, complement, and correlation identities (`\label{eq:perfcorr}`, L1540–1549). -/
theorem phi_eq_of_isPerfectlyCorrelated {φ : N →ₚ[ℂ] ℂ} (hφ : IsQuantumState φ) {A B : N}
    (hperf : IsPerfectlyCorrelated φ A B) :
    φ A = φ (A * B) ∧ φ B = φ (A * B) ∧ φ (1 - A) = φ ((1 - A) * (1 - B)) ∧
      φ (1 - B) = φ ((1 - A) * (1 - B)) ∧ φ ((1 - A) * (1 - B)) = 1 - φ (A * B) ∧
      corrDelta φ A B = φ (A * B) * (1 - φ (A * B)) := by
  rcases isPerfectlyCorrelated_iff.mp hperf with ⟨hA, hB⟩
  rcases isPerfectlyCorrelated_iff_offDiag_eq_zero.mp hperf with ⟨h01, h10⟩
  have h1A : φ (1 - A) = φ ((1 - A) * (1 - B)) := by
    nth_rw 1 [show 1 - A = (1 - A) * B + (1 - A) * (1 - B) by noncomm_ring]
    rw [map_add, h10, zero_add]
  have h1B : φ (1 - B) = φ ((1 - A) * (1 - B)) := by
    nth_rw 1 [show 1 - B = A * (1 - B) + (1 - A) * (1 - B) by noncomm_ring]
    rw [map_add, h01, zero_add]
  exact ⟨hA.symm, hB.symm, h1A, h1B, by rw [← h1A, map_sub, isQuantumState_iff.mp hφ, hA],
    by rw [corrDelta_apply, ← hA, ← hB]; ring⟩

/-- Perfect anticorrelation (`\label{eq:perfanticorr}`, L1554–1563) identities and `corrDelta`. -/
theorem phi_eq_of_isPerfectlyAnticorrelated {φ : N →ₚ[ℂ] ℂ} (hφ : IsQuantumState φ) {A B : N}
    (hanti : IsPerfectlyAnticorrelated φ A B) :
    φ (A * B) = 0 ∧ φ ((1 - A) * (1 - B)) = 0 ∧ φ A = φ (A * (1 - B)) ∧
      φ (1 - B) = φ (A * (1 - B)) ∧ φ (1 - A) = φ ((1 - A) * B) ∧ φ B = φ ((1 - A) * B) ∧
      corrDelta φ A B = -φ (A * (1 - B)) * (1 - φ (A * (1 - B))) := by
  have hperf := isPerfectlyAnticorrelated_iff_isPerfectlyCorrelated_neg.mp hanti
  rcases isPerfectlyCorrelated_iff_offDiag_eq_zero.mp hperf with ⟨h00, h11⟩
  rcases phi_eq_of_isPerfectlyCorrelated hφ hperf with ⟨hA, hB', h1A, h1B, h10, -⟩
  rw [sub_sub_cancel] at h00 h1A h1B h10
  exact ⟨h00, h11, hA, hB', h1A, h1B,
    by rw [corrDelta_eq_balanced hφ, h00, zero_mul, zero_sub, h10]; ring⟩

end GeneralPerfectCorrelationAlgebra

section GeneralPerfectCorrelation

variable {N : Type*} [CStarAlgebra N] [PartialOrder N] [StarOrderedRing N]

/-- Range `[0, 1/4]` of `corrDelta` for perfectly correlated commuting projections (`L1548`). -/
theorem corrDelta_mem_Icc_of_isPerfectlyCorrelated {φ : N →ₚ[ℂ] ℂ} (hφ : IsQuantumState φ)
    {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B)
    (hperf : IsPerfectlyCorrelated φ A B) :
    corrDelta φ A B = φ (A * B) * φ ((1 - A) * (1 - B)) ∧
      0 ≤ corrDelta φ A B ∧ corrDelta φ A B ≤ (1 / 4 : ℂ) := by
  rcases isPerfectlyCorrelated_iff_offDiag_eq_zero.mp hperf with ⟨h01, -⟩
  have hbal : corrDelta φ A B = φ (A * B) * φ ((1 - A) * (1 - B)) := by
    rw [corrDelta_eq_balanced hφ, h01, zero_mul, sub_zero]
  have h11 := jointAtom_11 A B ▸ state_proj_nonneg φ (isStarProjection_jointAtom hA hB hAB (1, 1))
  exact ⟨hbal, hbal ▸ mul_nonneg (state_proj_nonneg φ (hA.mul hB hAB)) h11,
    (corrDelta_bounds hφ hA hB hAB).2⟩

/-- Off-diagonal characterization of perfect anticorrelation (`\label{eq:perfanticorr}`, L1564). -/
theorem isPerfectlyAnticorrelated_iff_sum_offDiag_eq_one {φ : N →ₚ[ℂ] ℂ} (hφ : IsQuantumState φ)
    {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B) :
    IsPerfectlyAnticorrelated φ A B ↔ φ (A * (1 - B) + (1 - A) * B) = 1 := by
  rw [isPerfectlyAnticorrelated_iff_isPerfectlyCorrelated_neg,
    isPerfectlyCorrelated_iff_sum_diag_eq_one hφ hA hB.one_sub
      ((Commute.one_right A).sub_right hAB), sub_sub_cancel]

/-- Maximally anticorrelated events are perfectly anticorrelated (`L1560`). -/
theorem IsMaximallyAnticorrelated.isPerfectlyAnticorrelated {φ : N →ₚ[ℂ] ℂ} (hφ : IsQuantumState φ)
    {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B)
    (hmax : IsMaximallyAnticorrelated φ A B) : IsPerfectlyAnticorrelated φ A B := by
  rcases (isMaximallyAnticorrelated_iff_atoms hφ hA hB hAB).mp hmax with ⟨h01, h10⟩
  rw [isPerfectlyAnticorrelated_iff_sum_offDiag_eq_one hφ hA hB hAB, map_add, h01, h10]; norm_num

/-- For a weakly commuting partition, the sum of `φ (C k * X * C k)` over positive-weight causes
equals `φ X` for every joint atom `X ∈ jointAtomSet A B`. -/
lemma sum_pos_corners_of_isWeaklyCommuting {K : Type*} [Fintype K] {φ : N →ₚ[ℂ] ℂ}
    {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B) {C : K → N}
    (hpart : IsPartition C) (hwcomm : IsWeaklyCommuting φ A B C) {X : N}
    (hX : X ∈ jointAtomSet A B) :
    (∑ k ∈ Finset.univ.filter (fun k ↦ φ (C k) ≠ 0), φ (C k * X * C k)) = φ X := by
  classical
  rcases isPartition_iff.mp hpart with ⟨hproj, -, hsum⟩
  have hXD := (weaklyCommuting_zero_sum_mul_eq_zero hA hB hAB hpart hwcomm X hX).2
  have hsplit : X = X * (∑ k with φ (C k) ≠ 0, C k) + X * (∑ k with φ (C k) = 0, C k) := by
    rw [← mul_add, add_comm,
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ φ (C k) = 0), hsum, mul_one]
  have h1 : (∑ k with φ (C k) ≠ 0, φ (X * C k)) = φ X := by
    have h := congrArg φ hsplit; rw [map_add, hXD, add_zero, Finset.mul_sum, map_sum] at h
    exact h.symm
  refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans h1
  rw [← (isWeaklyCommuting_iff_jointAtom.mp hwcomm k (Finset.mem_filter.mp hk).2 X hX).eq,
    mul_assoc, (hproj k).isIdempotentElem.eq]

/-- Proposition 14: any weakly commuting CCS of perfectly correlated
events `A, B` is deterministic. -/
theorem isDeterministicCCS_of_isPerfectlyCorrelated_of_isWeaklyCommuting {K : Type*} [Fintype K]
    {φ : N →ₚ[ℂ] ℂ} {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B)
    (hAB : Commute A B) {C : K → N} (hperf : IsPerfectlyCorrelated φ A B) (hccs : IsCCS φ A B C)
    (hwcomm : IsWeaklyCommuting φ A B C) : IsDeterministicCCS φ A B C := by
  classical
  rcases isCCS_iff.mp hccs with ⟨hpart, hscr⟩
  have hproj := (isPartition_iff.mp hpart).1
  rcases isPerfectlyCorrelated_iff_offDiag_eq_zero.mp hperf with ⟨h01, h10⟩
  have hcz {X : N} (hX : X ∈ jointAtomSet A B) (h0 : φ X = 0) {k : K} (hk : φ (C k) ≠ 0) :
      φ (C k * X * C k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ map_nonneg φ
      ((hproj j).isSelfAdjoint.conjugate_nonneg
        (proj_nonneg (isStarProjection_of_mem_jointAtomSet hA hB hAB hX)))).mp
      ((sum_pos_corners_of_isWeaklyCommuting hA hB hAB hpart hwcomm hX).trans h0)
      k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  rw [isDeterministicCCS_iff]; intro k hk
  have hAk : condProb φ (C k) A = condProb φ (C k) (A * B) := by
    rw [condProb_apply, condProb_apply,
      show C k * A * C k = C k * (A * B) * C k + C k * (A * (1 - B)) * C k by noncomm_ring,
      map_add, hcz (mem_jointAtomSet_iff.mpr (.inr (.inl rfl))) h01 hk, add_zero]
  have hBk : condProb φ (C k) B = condProb φ (C k) (A * B) := by
    rw [condProb_apply, condProb_apply,
      show C k * B * C k = C k * (A * B) * C k + C k * ((1 - A) * B) * C k by noncomm_ring,
      map_add, hcz (mem_jointAtomSet_iff.mpr (.inr (.inr (.inl rfl)))) h10 hk, add_zero]
  have hsq : condProb φ (C k) (A * B) * (condProb φ (C k) (A * B) - 1) = 0 := by
    have hs := hscr k hk; rw [hAk, hBk] at hs; linear_combination -hs
  exact (mul_eq_zero.mp hsq).elim (fun hz ↦ ⟨.inl (hAk.trans hz), .inl (hBk.trans hz)⟩)
    (fun h1 ↦ ⟨.inr (hAk.trans (sub_eq_zero.mp h1)), .inr (hBk.trans (sub_eq_zero.mp h1))⟩)

/-- Classical consequence (`L1506–1507`, `L1600`): in a commutative star-ordered $C^*$-algebra,
every CCS of perfectly correlated projections is deterministic. -/
theorem isDeterministicCCS_of_isPerfectlyCorrelated_comm [IsMulCommutative N] {K : Type*}
    [Fintype K] {φ : N →ₚ[ℂ] ℂ} {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B)
    {C : K → N} (hperf : IsPerfectlyCorrelated φ A B) (hccs : IsCCS φ A B C) :
    IsDeterministicCCS φ A B C :=
  isDeterministicCCS_of_isPerfectlyCorrelated_of_isWeaklyCommuting hA hB (mul_comm' A B) hperf hccs
    (isWeaklyCommuting_iff.mpr fun k _ ↦ ⟨mul_comm' A (C k), mul_comm' B (C k)⟩)

end GeneralPerfectCorrelation

section DiscreteFinitePerfectCorrelation

/-- Even-parity event `AB + A^\perp B^\perp`. -/
def perfCorrProj {N : Type*} [CStarAlgebra N] (A B : N) : N := A * B + (1 - A) * (1 - B)

lemma perfCorrProj_def {N : Type*} [CStarAlgebra N] (A B : N) :
    perfCorrProj A B = A * B + (1 - A) * (1 - B) := by rfl

@[simp, grind =] lemma perfCorrProj_apply {N : Type*} [CStarAlgebra N] (A B : N) :
    perfCorrProj A B = A * B + (1 - A) * (1 - B) := by rfl

/-- Complement `1 - perfCorrProj A B = AB^\perp + A^\perp B`. -/
theorem one_sub_perfCorrProj {N : Type*} [CStarAlgebra N] (A B : N) :
    1 - perfCorrProj A B = A * (1 - B) + (1 - A) * B := by rw [perfCorrProj_apply]; noncomm_ring

/-- When `A` and `B` are commuting projections, `perfCorrProj A B` is a projection. -/
theorem isStarProjection_perfCorrProj {N : Type*} [CStarAlgebra N] [PartialOrder N]
    [StarOrderedRing N] {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B)
    (hAB : Commute A B) : IsStarProjection (perfCorrProj A B) := by
  rcases isPartition_iff.mp
    (isPartition_of_sum_eq_one (isStarProjection_jointAtom hA hB hAB) (sum_jointAtom A B)) with
    ⟨hproj, horth, -⟩
  simpa [perfCorrProj_apply] using (hproj (0, 0)).add (hproj (1, 1)) (horth (by decide))

private lemma perfCorrProj_mul_offDiag {N : Type*} [CStarAlgebra N] [PartialOrder N]
    [StarOrderedRing N] {A B : N} (hA : IsStarProjection A) (hB : IsStarProjection B)
    (hAB : Commute A B) :
    perfCorrProj A B * (A * (1 - B)) = 0 ∧ perfCorrProj A B * ((1 - A) * B) = 0 ∧
      (A * (1 - B)) * perfCorrProj A B = 0 ∧ ((1 - A) * B) * perfCorrProj A B = 0 := by
  have horth := (isPartition_iff.mp
    (isPartition_of_sum_eq_one (isStarProjection_jointAtom hA hB hAB) (sum_jointAtom A B))).2.1
  have h1 := @horth (0, 0) (0, 1) (by decide); have h2 := @horth (1, 1) (0, 1) (by decide)
  have h3 := @horth (0, 0) (1, 0) (by decide); have h4 := @horth (1, 1) (1, 0) (by decide)
  have h5 := @horth (0, 1) (0, 0) (by decide); have h6 := @horth (0, 1) (1, 1) (by decide)
  have h7 := @horth (1, 0) (0, 0) (by decide); have h8 := @horth (1, 0) (1, 1) (by decide)
  simp only [jointAtom_00, jointAtom_01, jointAtom_10, jointAtom_11] at *
  exact ⟨by rw [perfCorrProj_apply, add_mul, h1, h2, add_zero],
    by rw [perfCorrProj_apply, add_mul, h3, h4, add_zero],
    by rw [perfCorrProj_apply, mul_add, h5, h6, add_zero],
    by rw [perfCorrProj_apply, mul_add, h7, h8, add_zero]⟩

private lemma cpx_norm_sq_nonneg {E : Type*} [SeminormedAddCommGroup E] (v : E) :
    (0 : ℂ) ≤ ‖v‖ ^ 2 := by
  rw [← Complex.ofReal_pow]; exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, (Complex.ofReal_im _).symm⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- Discrete-finite density-operator characterization. -/
theorem isPerfectlyCorrelated_densityState_iff {ρ A B : H →L[ℂ] H} (hρ : 0 ≤ ρ)
    (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B) :
    IsPerfectlyCorrelated (densityState ρ hρ) A B ↔
      perfCorrProj A B * ρ * perfCorrProj A B = ρ := by
  let P := perfCorrProj A B; have hP := isStarProjection_perfCorrProj hA hB hAB
  rcases perfCorrProj_mul_offDiag hA hB hAB with ⟨hP01, hP10, -, -⟩
  rw [isPerfectlyCorrelated_iff_offDiag_eq_zero]; refine ⟨fun ⟨hz1, hz2⟩ ↦ ?_, fun hPρ ↦ ?_⟩
  · have htr0 : (ρ * (1 - P)).toLinearMap.trace ℂ H = 0 := by
      rw [← densityState_apply ρ hρ (1 - P), one_sub_perfCorrProj, map_add, hz1, hz2, add_zero]
    rcases ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hρ) with ⟨m, u, rfl⟩
    have hsum_norm : ∑ i : Fin m, (‖(1 - P) (u i)‖ ^ 2 : ℂ) = 0 := by
      have hlin : ((∑ i : Fin m, InnerProductSpace.rankOne ℂ (u i) (u i)) * (1 - P)).toLinearMap =
          ∑ i : Fin m, (projVec (u i) * (1 - P)).toLinearMap := by
        rw [Finset.sum_mul]; ext z; simp [projVec_def]
      rw [hlin, map_sum] at htr0
      exact (Finset.sum_congr rfl fun i _ ↦ by
        rw [trace_projVec_mul, ← pureState_apply, pureState_proj_eq_norm_sq hP.one_sub]).trans htr0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ cpx_norm_sq_nonneg _).mp hsum_norm
    change P * (∑ i : Fin m, InnerProductSpace.rankOne ℂ (u i) (u i)) * P = _
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hall i (Finset.mem_univ i); norm_cast at hi
    have hPu : P (u i) = u i :=
      (sub_eq_zero.mp (by simpa [sub_apply] using norm_eq_zero.mp (sq_eq_zero_iff.mp hi))).symm
    ext z
    have hPz : ⟪u i, P z⟫_ℂ = ⟪u i, z⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left P z (u i), ← ContinuousLinearMap.star_eq_adjoint,
        hP.isSelfAdjoint.star_eq, hPu]
    change P (InnerProductSpace.rankOne ℂ (u i) (u i) (P z)) =
      InnerProductSpace.rankOne ℂ (u i) (u i) z
    rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, map_smul, hPu, hPz]
  · simp [densityState_apply, show ρ * (A * (1 - B)) = 0 by rw [← hPρ, mul_assoc, hP01, mul_zero],
      show ρ * ((1 - A) * B) = 0 by rw [← hPρ, mul_assoc, hP10, mul_zero]]

/-- Discrete-finite pure-state characterization. -/
theorem isPerfectlyCorrelated_pureState_iff {ψ : H} {A B : H →L[ℂ] H}
    (hA : IsStarProjection A) (hB : IsStarProjection B) (hAB : Commute A B) :
    IsPerfectlyCorrelated (pureState ψ) A B ↔ perfCorrProj A B ψ = ψ := by
  have h01_proj := jointAtom_01 A B ▸ isStarProjection_jointAtom hA hB hAB (0, 1)
  have h10_proj := jointAtom_10 A B ▸ isStarProjection_jointAtom hA hB hAB (1, 0)
  rcases perfCorrProj_mul_offDiag hA hB hAB with ⟨-, -, h01P, h10P⟩
  rw [isPerfectlyCorrelated_iff_offDiag_eq_zero, pureState_proj_eq_norm_sq h01_proj,
    pureState_proj_eq_norm_sq h10_proj]; norm_cast; simp only [sq_eq_zero_iff, norm_eq_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hPψ ↦
    ⟨by nth_rw 1 [← hPψ]; change ((A * (1 - B)) * perfCorrProj A B) ψ = 0; rw [h01P, zero_apply],
     by nth_rw 1 [← hPψ]; change (((1 - A) * B) * perfCorrProj A B) ψ = 0; rw [h10P, zero_apply]⟩⟩
  have hsub : (1 - perfCorrProj A B) ψ = 0 := by
    rw [one_sub_perfCorrProj, add_apply, h1, h2, add_zero]
  exact (sub_eq_zero.mp (by simpa [sub_apply] using hsub)).symm

end DiscreteFinitePerfectCorrelation

section TwoQubitPerfectCorrelation

/-- On `TwoQubitSpace`, `perfCorrProj stdEventA stdEventB = |00⟩⟨00| + |11⟩⟨11|`. -/
theorem perfCorrProj_stdEvents : perfCorrProj stdEventA stdEventB =
    projVec (stdTwoQubitBasis (0, 0)) + projVec (stdTwoQubitBasis (1, 1)) := by
  rw [perfCorrProj_apply, ← jointAtom_00, ← jointAtom_11, stdEventA_def, stdEventB_def,
    jointAtom_twoQubitEvents, jointAtom_twoQubitEvents, ← stdTwoQubitBasis_def]

/-- Computational basis vectors `stdTwoQubitBasis (i, j)` expressed via `mkTwoQubitVec`. -/
lemma stdBasis_eq_mkTwoQubitVec :
    stdTwoQubitBasis (0, 0) = mkTwoQubitVec 1 0 0 0 ∧
      stdTwoQubitBasis (0, 1) = mkTwoQubitVec 0 1 0 0 ∧
      stdTwoQubitBasis (1, 0) = mkTwoQubitVec 0 0 1 0 ∧
      stdTwoQubitBasis (1, 1) = mkTwoQubitVec 0 0 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mkTwoQubitVec_def, twoQubitVec_def]

private lemma rankOne_stdBasis_00_11_mk (a00 a01 a10 a11 : ℂ) :
    projVec (stdTwoQubitBasis (0, 0)) (mkTwoQubitVec a00 a01 a10 a11) = mkTwoQubitVec a00 0 0 0 ∧
      projVec (stdTwoQubitBasis (1, 1)) (mkTwoQubitVec a00 a01 a10 a11) = mkTwoQubitVec 0 0 0 a11 ∧
      InnerProductSpace.rankOne ℂ (stdTwoQubitBasis (0, 0)) (stdTwoQubitBasis (1, 1))
        (mkTwoQubitVec a00 a01 a10 a11) = mkTwoQubitVec a11 0 0 0 ∧
      InnerProductSpace.rankOne ℂ (stdTwoQubitBasis (1, 1)) (stdTwoQubitBasis (0, 0))
        (mkTwoQubitVec a00 a01 a10 a11) = mkTwoQubitVec 0 0 0 a00 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [projVec_apply, InnerProductSpace.rankOne_apply,
    mkTwoQubitVec_def, twoQubitVec_def, inner_add_right, inner_smul_right,
    stdQubitBasis.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
    stdQubitBasis.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]

private lemma projVec_mk_00_11 (x y a d : ℂ) :
    projVec (mkTwoQubitVec x 0 0 y) (mkTwoQubitVec a 0 0 d) =
      mkTwoQubitVec ((star x * a + star y * d) * x) 0 0 ((star x * a + star y * d) * y) := by
  rw [projVec_apply, mkTwoQubitVec_def x, mkTwoQubitVec_def a, inner_twoQubitVec,
    ← mkTwoQubitVec_def, smul_mkTwoQubitVec]; simp

private lemma eq_of_perfCorrProj_stdEvents {S T : TwoQubitSpace →L[ℂ] TwoQubitSpace}
    (hS : ∀ a b : ℂ, S (mkTwoQubitVec 0 a b 0) = 0) (hT : ∀ a b : ℂ, T (mkTwoQubitVec 0 a b 0) = 0)
    (h00 : S (mkTwoQubitVec 1 0 0 0) = T (mkTwoQubitVec 1 0 0 0))
    (h11 : S (mkTwoQubitVec 0 0 0 1) = T (mkTwoQubitVec 0 0 0 1)) : S = T := by
  ext v; rw [eq_twoQubitVec stdQubitBasis stdQubitBasis v, ← mkTwoQubitVec_def]
  have hdec (a b c d : ℂ) : mkTwoQubitVec a b c d =
      a • mkTwoQubitVec 1 0 0 0 + mkTwoQubitVec 0 b c 0 + d • mkTwoQubitVec 0 0 0 1 := by
    simp only [smul_mkTwoQubitVec, add_mkTwoQubitVec, mul_one, mul_zero, add_zero, zero_add]
  rw [hdec, map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
    hS, hT, h00, h11]

/-- Two-qubit density operator family. -/
noncomputable def perfCorrBlochDensity (r₁ r₂ r₃ : ℝ) : TwoQubitSpace →L[ℂ] TwoQubitSpace :=
  (((1 + r₃) / 2 : ℝ) : ℂ) • projVec (stdTwoQubitBasis (0, 0)) +
    ((r₁ - Complex.I * r₂) / 2) •
      InnerProductSpace.rankOne ℂ (stdTwoQubitBasis (0, 0)) (stdTwoQubitBasis (1, 1)) +
    ((r₁ + Complex.I * r₂) / 2) •
      InnerProductSpace.rankOne ℂ (stdTwoQubitBasis (1, 1)) (stdTwoQubitBasis (0, 0)) +
    (((1 - r₃) / 2 : ℝ) : ℂ) • projVec (stdTwoQubitBasis (1, 1))

lemma perfCorrBlochDensity_def (r₁ r₂ r₃ : ℝ) : perfCorrBlochDensity r₁ r₂ r₃ =
    (((1 + r₃) / 2 : ℝ) : ℂ) • projVec (stdTwoQubitBasis (0, 0)) +
      ((r₁ - Complex.I * r₂) / 2) •
        InnerProductSpace.rankOne ℂ (stdTwoQubitBasis (0, 0)) (stdTwoQubitBasis (1, 1)) +
      ((r₁ + Complex.I * r₂) / 2) •
        InnerProductSpace.rankOne ℂ (stdTwoQubitBasis (1, 1)) (stdTwoQubitBasis (0, 0)) +
      (((1 - r₃) / 2 : ℝ) : ℂ) • projVec (stdTwoQubitBasis (1, 1)) := by rfl

/-- Action of `perfCorrBlochDensity r₁ r₂ r₃` on `mkTwoQubitVec c00 c01 c10 c11`. -/
theorem perfCorrBlochDensity_mkTwoQubitVec (r₁ r₂ r₃ : ℝ) (c00 c01 c10 c11 : ℂ) :
    perfCorrBlochDensity r₁ r₂ r₃ (mkTwoQubitVec c00 c01 c10 c11) = mkTwoQubitVec
      ((((1 + r₃) / 2 : ℝ) : ℂ) * c00 + ((r₁ - Complex.I * r₂) / 2) * c11) 0 0
      (((r₁ + Complex.I * r₂) / 2) * c00 + (((1 - r₃) / 2 : ℝ) : ℂ) * c11) := by
  rcases rankOne_stdBasis_00_11_mk c00 c01 c10 c11 with ⟨h00, h11, h01, h10⟩
  rw [perfCorrBlochDensity_def]; simp only [add_apply, smul_apply, h00, h11, h01, h10,
    smul_mkTwoQubitVec, add_mkTwoQubitVec, mul_zero, add_zero, zero_add]

/-- Diagonal and coherence matrix entries of `perfCorrBlochDensity r₁ r₂ r₃` on `|00⟩`, `|11⟩`. -/
lemma perfCorrBlochDensity_entries (r₁ r₂ r₃ : ℝ) :
    ⟪stdTwoQubitBasis (0, 0), perfCorrBlochDensity r₁ r₂ r₃ (stdTwoQubitBasis (0, 0))⟫_ℂ =
        (((1 + r₃) / 2 : ℝ) : ℂ) ∧
      ⟪stdTwoQubitBasis (1, 1), perfCorrBlochDensity r₁ r₂ r₃ (stdTwoQubitBasis (1, 1))⟫_ℂ =
        (((1 - r₃) / 2 : ℝ) : ℂ) ∧
      ⟪stdTwoQubitBasis (0, 0), perfCorrBlochDensity r₁ r₂ r₃ (stdTwoQubitBasis (1, 1))⟫_ℂ =
        ((r₁ - Complex.I * r₂) / 2) := by
  rw [stdBasis_eq_mkTwoQubitVec.1, stdBasis_eq_mkTwoQubitVec.2.2.2,
    perfCorrBlochDensity_mkTwoQubitVec, perfCorrBlochDensity_mkTwoQubitVec]
  simp [inner_twoQubitVec]

private lemma perfCorrBlochDensity_eq_sum_projVec {r₁ r₂ r₃ : ℝ}
    (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) (hpos : 0 < 1 + r₃) :
    let s := Real.sqrt ((1 + r₃) / 2)
    let t := Real.sqrt ((1 - r₁ ^ 2 - r₂ ^ 2 - r₃ ^ 2) / (2 * (1 + r₃)))
    perfCorrBlochDensity r₁ r₂ r₃ =
      projVec (mkTwoQubitVec s 0 0 (((r₁ + Complex.I * r₂) / (2 * s)))) +
        projVec (mkTwoQubitVec 0 0 0 t) := by
  intro s t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs_sq : (s : ℂ) * (s : ℂ) = (((1 + r₃) / 2 : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (1 + r₃) / 2)
  have ht_sq : (t : ℂ) * (t : ℂ) = (((1 - r₁ ^ 2 - r₂ ^ 2 - r₃ ^ 2) / (2 * (1 + r₃)) : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (div_nonneg (by linarith) (by linarith))
  refine eq_of_perfCorrProj_stdEvents
    (fun a b ↦ by
      rw [perfCorrBlochDensity_mkTwoQubitVec]; simp [mkTwoQubitVec_def, twoQubitVec_def])
    (fun a b ↦ by simp [add_apply, projVec_apply, inner_twoQubitVec]) ?_ ?_
  · rw [perfCorrBlochDensity_mkTwoQubitVec, add_apply, projVec_mk_00_11, projVec_mk_00_11,
      add_mkTwoQubitVec]
    simp only [mul_one, mul_zero, zero_mul, add_zero, RCLike.star_def, Complex.conj_ofReal,
      map_zero, hs_sq]
    congr 1; field_simp [hs_ne]
  · rw [perfCorrBlochDensity_mkTwoQubitVec, add_apply, projVec_mk_00_11, projVec_mk_00_11,
      add_mkTwoQubitVec]
    simp only [mul_one, mul_zero, add_zero, zero_add, RCLike.star_def, map_div₀, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_zero, ht_sq]
    congr 1
    · field_simp [hs_ne]; ring
    · have hI : ((r₁ : ℂ) + -Complex.I * r₂) * (r₁ + Complex.I * r₂) = r₁ ^ 2 + r₂ ^ 2 := by
        linear_combination -(r₂ : ℂ) ^ 2 * Complex.I_sq
      have h1r3 : (1 + (r₃ : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
      have hss : 4 * ((s : ℂ) * (s : ℂ)) = 2 * (1 + r₃) := by rw [hs_sq]; push_cast; ring
      rw [div_mul_div_comm, hI, show (2 * (s : ℂ)) * (2 * s) = 4 * (s * s) by ring, hss]
      push_cast; field_simp [h1r3]; ring

/-- Whenever `r₁² + r₂² + r₃² ≤ 1`, `perfCorrBlochDensity r₁ r₂ r₃` is a density operator. -/
theorem isDensityOperator_perfCorrBlochDensity {r₁ r₂ r₃ : ℝ}
    (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) : IsDensityOperator (perfCorrBlochDensity r₁ r₂ r₃) := by
  rw [isDensityOperator_iff]; refine ⟨?_, ?_⟩
  · by_cases hr3 : 1 + r₃ = 0
    · have heq : perfCorrBlochDensity r₁ r₂ r₃ = projVec (mkTwoQubitVec 0 0 0 1) := by
        rw [show r₁ = 0 by nlinarith, show r₂ = 0 by nlinarith, show r₃ = -1 by linarith]
        refine eq_of_perfCorrProj_stdEvents
          (fun a b ↦ by
            rw [perfCorrBlochDensity_mkTwoQubitVec]; simp [mkTwoQubitVec_def, twoQubitVec_def])
          (fun a b ↦ by simp [projVec_apply, inner_twoQubitVec]) ?_ ?_ <;>
          (rw [perfCorrBlochDensity_mkTwoQubitVec, projVec_mk_00_11];
           simp [mkTwoQubitVec_def, twoQubitVec_def])
      exact heq ▸ projVec_nonneg _
    · rw [perfCorrBlochDensity_eq_sum_projVec hr
        (lt_of_le_of_ne (by nlinarith [sq_nonneg r₁, sq_nonneg r₂]) (Ne.symm hr3))]
      exact add_nonneg (projVec_nonneg _) (projVec_nonneg _)
  · let tr := (LinearMap.trace ℂ TwoQubitSpace).comp (ContinuousLinearMap.coeLM ℂ)
    change tr (perfCorrBlochDensity r₁ r₂ r₃) = 1
    rw [perfCorrBlochDensity_def, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [tr, LinearMap.comp_apply, ContinuousLinearMap.coeLM_apply, projVec_def,
      InnerProductSpace.trace_rankOne, stdTwoQubitBasis.inner_eq_one,
      stdTwoQubitBasis.inner_eq_zero (by decide : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 0)),
      stdTwoQubitBasis.inner_eq_zero (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 1)),
      smul_eq_mul, mul_one, mul_zero, add_zero]; push_cast; ring

/-- Every `perfCorrBlochDensity r₁ r₂ r₃` (`r₁² + r₂² + r₃² ≤ 1`) gives perfect correlation. -/
theorem isPerfectlyCorrelated_perfCorrBlochDensity {r₁ r₂ r₃ : ℝ}
    (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) : IsPerfectlyCorrelated
      (densityState (perfCorrBlochDensity r₁ r₂ r₃)
        (isDensityOperator_perfCorrBlochDensity hr).nonneg) stdEventA stdEventB := by
  rw [isPerfectlyCorrelated_iff_offDiag_eq_zero, ← jointAtom_01, ← jointAtom_10, stdEventA_def,
    stdEventB_def, jointAtom_twoQubitEvents, jointAtom_twoQubitEvents, ← stdTwoQubitBasis_def,
    densityState_projVec, densityState_projVec, stdBasis_eq_mkTwoQubitVec.2.1,
    stdBasis_eq_mkTwoQubitVec.2.2.1, perfCorrBlochDensity_mkTwoQubitVec,
    perfCorrBlochDensity_mkTwoQubitVec]
  simp [inner_twoQubitVec]

/-- Joint, marginal, and correlation formulas (`L1632–1633`) for `perfCorrBlochDensity`. -/
theorem densityState_perfCorrBlochDensity_atoms {r₁ r₂ r₃ : ℝ}
    (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) :
    let φ := densityState (perfCorrBlochDensity r₁ r₂ r₃)
      (isDensityOperator_perfCorrBlochDensity hr).nonneg
    φ (stdEventA * stdEventB) = (((1 + r₃) / 2 : ℝ) : ℂ) ∧
      φ stdEventA = (((1 + r₃) / 2 : ℝ) : ℂ) ∧ φ stdEventB = (((1 + r₃) / 2 : ℝ) : ℂ) ∧
      corrDelta φ stdEventA stdEventB = (((1 - r₃ ^ 2) / 4 : ℝ) : ℂ) := by
  intro φ
  have hAB : φ (stdEventA * stdEventB) = (((1 + r₃) / 2 : ℝ) : ℂ) := by
    dsimp [φ]; rw [← jointAtom_00, stdEventA_def, stdEventB_def, jointAtom_twoQubitEvents,
      ← stdTwoQubitBasis_def, densityState_projVec, (perfCorrBlochDensity_entries r₁ r₂ r₃).1]
  rcases phi_eq_of_isPerfectlyCorrelated
    (isQuantumState_densityState (isDensityOperator_perfCorrBlochDensity hr))
    (isPerfectlyCorrelated_perfCorrBlochDensity hr) with ⟨hA, hB, -, -, -, hcorr⟩
  exact ⟨hAB, hA.trans hAB, hB.trans hAB, by rw [hcorr, hAB]; push_cast; ring⟩

/-- `stdEventA` and `stdEventB` are correlated in `perfCorrBlochDensity` iff `-1 < r₃ ∧ r₃ < 1`. -/
theorem isCorrelated_perfCorrBlochDensity_iff {r₁ r₂ r₃ : ℝ} (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) :
    IsCorrelated (densityState (perfCorrBlochDensity r₁ r₂ r₃)
      (isDensityOperator_perfCorrBlochDensity hr).nonneg) stdEventA stdEventB ↔
      -1 < r₃ ∧ r₃ < 1 := by
  rw [isCorrelated_iff_corrDelta_ne_zero, (densityState_perfCorrBlochDensity_atoms hr).2.2.2,
    ne_eq, ← Complex.ofReal_zero, Complex.ofReal_inj]
  refine ⟨fun hne ↦ ?_, fun ⟨_, _⟩ hEq ↦ by nlinarith⟩
  have hlt : r₃ ^ 2 < 1 :=
    lt_of_le_of_ne (by nlinarith [sq_nonneg r₁, sq_nonneg r₂]) (fun hEq ↦ hne (by linarith))
  exact ⟨by nlinarith, by nlinarith⟩

/-- `stdEventA` and `stdEventB` are maximally correlated in `perfCorrBlochDensity` iff `r₃ = 0`. -/
theorem isMaximallyCorrelated_perfCorrBlochDensity_iff {r₁ r₂ r₃ : ℝ}
    (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) : IsMaximallyCorrelated
      (densityState (perfCorrBlochDensity r₁ r₂ r₃)
        (isDensityOperator_perfCorrBlochDensity hr).nonneg) stdEventA stdEventB ↔ r₃ = 0 := by
  rw [isMaximallyCorrelated_iff, (densityState_perfCorrBlochDensity_atoms hr).2.2.2,
    show (1 / 4 : ℂ) = (((1 / 4 : ℝ) : ℂ)) by push_cast; ring, Complex.ofReal_inj]
  exact ⟨fun h ↦ sq_eq_zero_iff.mp (by linarith), fun h ↦ by rw [h]; norm_num⟩

/-- Completeness and uniqueness of `\label{eq:2x2perfcorrABstate.gen}` (`L1621–1631`). -/
theorem existsUnique_perfCorrBlochDensity_of_isPerfectlyCorrelated
    {ρ : TwoQubitSpace →L[ℂ] TwoQubitSpace} (hρ : IsDensityOperator ρ)
    (hperf : IsPerfectlyCorrelated (densityState ρ hρ.nonneg) stdEventA stdEventB) :
    ∃! r : ℝ × ℝ × ℝ,
      r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2 ≤ 1 ∧ ρ = perfCorrBlochDensity r.1 r.2.1 r.2.2 := by
  let e00 := stdTwoQubitBasis (0, 0); let e11 := stdTwoQubitBasis (1, 1)
  let P := perfCorrProj stdEventA stdEventB; let φ := densityState ρ hρ.nonneg
  have he00 : e00 = mkTwoQubitVec 1 0 0 0 := stdBasis_eq_mkTwoQubitVec.1
  have he11 : e11 = mkTwoQubitVec 0 0 0 1 := stdBasis_eq_mkTwoQubitVec.2.2.2
  have hPρ : P * ρ * P = ρ := (isPerfectlyCorrelated_densityState_iff hρ.nonneg
    isStarProjection_stdEventA isStarProjection_stdEventB commute_stdEvents).mp hperf
  have hp00_eq : ⟪e00, ρ e00⟫_ℂ = (((⟪e00, ρ e00⟫_ℂ).re : ℝ) : ℂ) := densityState_projVec ρ
    hρ.nonneg e00 ▸ state_proj_eq_re φ (isStarProjection_projVec (stdTwoQubitBasis.norm_eq_one _))
  have hp11_eq : ⟪e11, ρ e11⟫_ℂ = (((⟪e11, ρ e11⟫_ℂ).re : ℝ) : ℂ) := densityState_projVec ρ
    hρ.nonneg e11 ▸ state_proj_eq_re φ (isStarProjection_projVec (stdTwoQubitBasis.norm_eq_one _))
  have hp_sum : (⟪e00, ρ e00⟫_ℂ).re + (⟪e11, ρ e11⟫_ℂ).re = 1 := by
    have hdiag := (isPerfectlyCorrelated_iff_sum_diag_eq_one (isQuantumState_densityState hρ)
      isStarProjection_stdEventA isStarProjection_stdEventB commute_stdEvents).mp hperf
    rw [← perfCorrProj_apply, perfCorrProj_stdEvents, map_add, densityState_projVec,
      densityState_projVec] at hdiag; exact by simpa [e00, e11] using congrArg Complex.re hdiag
  let z : ℂ := ⟪e00, ρ e11⟫_ℂ
  have hz_conj : ⟪e11, ρ e00⟫_ℂ = star z := by
    rw [← ContinuousLinearMap.adjoint_inner_left ρ e00 e11, ← ContinuousLinearMap.star_eq_adjoint,
      (IsSelfAdjoint.of_nonneg hρ.nonneg).star_eq]; exact (inner_conj_symm (ρ e11) e00).symm
  let r₁ : ℝ := 2 * z.re; let r₂ : ℝ := -2 * z.im
  let r₃ : ℝ := (⟪e00, ρ e00⟫_ℂ).re - (⟪e11, ρ e11⟫_ℂ).re
  have hP_vec (x : TwoQubitSpace) : P x =
      ⟪e00, x⟫_ℂ • mkTwoQubitVec 1 0 0 0 + ⟪e11, x⟫_ℂ • mkTwoQubitVec 0 0 0 1 := by
    dsimp [P]; rw [perfCorrProj_stdEvents, add_apply, projVec_apply, projVec_apply, ← he00, ← he11]
  have hρ_eq : ρ = perfCorrBlochDensity r₁ r₂ r₃ := by
    refine eq_of_perfCorrProj_stdEvents
      (fun a b ↦ by
        rw [← hPρ]; change P (ρ (P (mkTwoQubitVec 0 a b 0))) = 0
        have h0 : P (mkTwoQubitVec 0 a b 0) = 0 := by
          dsimp [P]; rw [perfCorrProj_stdEvents, add_apply, (rankOne_stdBasis_00_11_mk 0 a b 0).1,
            (rankOne_stdBasis_00_11_mk 0 a b 0).2.1, add_mkTwoQubitVec]
          simp [mkTwoQubitVec_def, twoQubitVec_def]
        rw [h0, map_zero, map_zero])
      (fun a b ↦ by
        rw [perfCorrBlochDensity_mkTwoQubitVec]; simp [mkTwoQubitVec_def, twoQubitVec_def]) ?_ ?_
    · nth_rw 1 [← he00]; rw [← hPρ]; change P (ρ (P e00)) = _
      have hPe00 : P e00 = e00 := by
        rw [hP_vec e00, stdTwoQubitBasis.inner_eq_one,
          stdTwoQubitBasis.inner_eq_zero (by decide : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 0)),
          one_smul, zero_smul, add_zero, ← he00]
      rw [hPe00, hP_vec (ρ e00), hp00_eq, hz_conj, smul_mkTwoQubitVec, smul_mkTwoQubitVec,
        add_mkTwoQubitVec, perfCorrBlochDensity_mkTwoQubitVec]
      simp only [mul_one, mul_zero, add_zero, zero_add]; congr 1
      · norm_cast; dsimp [r₃]; linarith
      · apply Complex.ext <;> simp [r₁, r₂, Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
    · nth_rw 1 [← he11]; rw [← hPρ]; change P (ρ (P e11)) = _
      have hPe11 : P e11 = e11 := by
        rw [hP_vec e11, stdTwoQubitBasis.inner_eq_one,
          stdTwoQubitBasis.inner_eq_zero (by decide : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 1)),
          zero_smul, one_smul, zero_add, ← he11]
      rw [hPe11, hP_vec (ρ e11), hp11_eq, smul_mkTwoQubitVec, smul_mkTwoQubitVec,
        add_mkTwoQubitVec, perfCorrBlochDensity_mkTwoQubitVec]
      simp only [mul_one, mul_zero, add_zero, zero_add]; congr 1
      · apply Complex.ext <;> simp [z, r₁, r₂, Complex.div_ofNat_re, Complex.div_ofNat_im]
      · norm_cast; dsimp [r₃]; linarith
  have hr_ball : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1 := by
    have hquad (x w : ℂ) : 0 ≤ ((1 + r₃) / 2) * (x.re ^ 2 + x.im ^ 2) +
        ((1 - r₃) / 2) * (w.re ^ 2 + w.im ^ 2) + r₁ * (x.re * w.re + x.im * w.im) +
        r₂ * (x.re * w.im - x.im * w.re) := by
      have hre := (Complex.nonneg_iff.mp (densityState_projVec ρ hρ.nonneg (mkTwoQubitVec x 0 0 w) ▸
        map_nonneg φ (projVec_nonneg (mkTwoQubitVec x 0 0 w)))).1
      rw [hρ_eq, perfCorrBlochDensity_mkTwoQubitVec, mkTwoQubitVec_def, mkTwoQubitVec_def,
        inner_twoQubitVec] at hre; convert hre using 1
      simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
    by_cases h1r3 : 1 + r₃ = 0
    · by_contra! hgt; have hr12_pos : 0 < r₁ ^ 2 + r₂ ^ 2 := by nlinarith
      let c : ℝ := -2 / (r₁ ^ 2 + r₂ ^ 2)
      have hq := hquad ((c * r₁ : ℝ) + Complex.I * (-c * r₂ : ℝ)) 1
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        h1r3, zero_div, zero_mul, zero_add, add_zero, one_pow, mul_one, mul_zero, sub_zero] at hq
      have : r₁ * (c * r₁) + r₂ * (-(-c * r₂)) = -2 := by dsimp [c]; field_simp [hr12_pos.ne']; ring
      have := densityState_projVec ρ hρ.nonneg e11 ▸
        state_proj_re_nonneg φ (isStarProjection_projVec (stdTwoQubitBasis.norm_eq_one (1, 1)))
      linarith
    · have hp00_ge := densityState_projVec ρ hρ.nonneg e00 ▸
        state_proj_re_nonneg φ (isStarProjection_projVec (stdTwoQubitBasis.norm_eq_one (0, 0)))
      have hpos : 0 < 1 + r₃ := lt_of_le_of_ne (by linarith) (Ne.symm h1r3)
      have hq := hquad ((-r₁ : ℝ) + Complex.I * (r₂ : ℝ)) ((1 + r₃ : ℝ))
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, add_zero,
        zero_add, sub_zero] at hq; nlinarith
  refine ⟨(r₁, r₂, r₃), ⟨hr_ball, hρ_eq⟩, fun ⟨r₁', r₂', r₃'⟩ ⟨_, hEq⟩ ↦ ?_⟩
  have hEq' := hρ_eq.symm.trans hEq
  have hc00 := congrArg (fun T : TwoQubitSpace →L[ℂ] TwoQubitSpace ↦ (⟪e00, T e00⟫_ℂ).re) hEq'
  have hc01 := congrArg (fun T : TwoQubitSpace →L[ℂ] TwoQubitSpace ↦ ⟪e00, T e11⟫_ℂ) hEq'
  simp only [e00, e11, (perfCorrBlochDensity_entries r₁ r₂ r₃).1,
    (perfCorrBlochDensity_entries r₁' r₂' r₃').1, (perfCorrBlochDensity_entries r₁ r₂ r₃).2.2,
    (perfCorrBlochDensity_entries r₁' r₂' r₃').2.2, Complex.ofReal_re] at hc00 hc01
  have hr1_eq : r₁' = r₁ := by
    have := congrArg Complex.re hc01; simp [Complex.div_ofNat_re] at this; linarith
  have hr2_eq : r₂' = r₂ := by
    have := congrArg Complex.im hc01; simp [Complex.div_ofNat_im] at this; linarith
  exact Prod.ext hr1_eq (Prod.ext hr2_eq (by linarith))

/-- Pure-state vector family `|ψ⟩ = x |00⟩ + y |11|`. -/
noncomputable def perfCorrPureVec (x y : ℂ) : TwoQubitSpace := mkTwoQubitVec x 0 0 y

lemma perfCorrPureVec_def (x y : ℂ) : perfCorrPureVec x y = mkTwoQubitVec x 0 0 y := by rfl

/-- `perfCorrPureVec x y` has unit norm iff `‖x‖² + ‖y‖² = 1`. -/
theorem norm_perfCorrPureVec_eq_one_iff (x y : ℂ) :
    ‖perfCorrPureVec x y‖ = 1 ↔ ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
  have hsq : ‖perfCorrPureVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [perfCorrPureVec_def, mkTwoQubitVec_def, norm_sq_twoQubitVec]; simp
  exact ⟨fun h ↦ by rw [← hsq, h, one_pow],
    fun h ↦ by nlinarith [norm_nonneg (perfCorrPureVec x y)]⟩

/-- Every `perfCorrPureVec x y` gives perfect correlation for `stdEventA` and `stdEventB`. -/
theorem isPerfectlyCorrelated_perfCorrPureVec (x y : ℂ) :
    IsPerfectlyCorrelated (pureState (perfCorrPureVec x y)) stdEventA stdEventB := by
  rw [isPerfectlyCorrelated_pureState_iff isStarProjection_stdEventA isStarProjection_stdEventB
    commute_stdEvents, perfCorrProj_stdEvents, perfCorrPureVec_def, add_apply,
    (rankOne_stdBasis_00_11_mk x 0 0 y).1, (rankOne_stdBasis_00_11_mk x 0 0 y).2.1,
    add_mkTwoQubitVec]; simp

/-- Completeness of `\label{eq:2x2perfcorrABstate.pure}` (`L1636–1641`) for unit pure states. -/
theorem eq_perfCorrPureVec_iff {ψ : TwoQubitSpace} (hψ : ‖ψ‖ = 1) :
    IsPerfectlyCorrelated (pureState ψ) stdEventA stdEventB ↔
      ∃ x y : ℂ, ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 ∧ ψ = perfCorrPureVec x y := by
  refine ⟨fun hperf ↦ ?_, fun ⟨x, y, _, hEq⟩ ↦ hEq ▸ isPerfectlyCorrelated_perfCorrPureVec x y⟩
  have hPψ := (isPerfectlyCorrelated_pureState_iff isStarProjection_stdEventA
    isStarProjection_stdEventB commute_stdEvents).mp hperf
  let x : ℂ := ⟪stdTwoQubitBasis (0, 0), ψ⟫_ℂ; let y : ℂ := ⟪stdTwoQubitBasis (1, 1), ψ⟫_ℂ
  have hψ_eq : ψ = perfCorrPureVec x y := by
    rw [← hPψ, perfCorrProj_stdEvents, add_apply, projVec_apply, projVec_apply]
    dsimp [x, y]
    rw [stdBasis_eq_mkTwoQubitVec.1, stdBasis_eq_mkTwoQubitVec.2.2.2, smul_mkTwoQubitVec,
      smul_mkTwoQubitVec, add_mkTwoQubitVec]
    simp [perfCorrPureVec_def]
  exact ⟨x, y, (norm_perfCorrPureVec_eq_one_iff x y).mp (hψ_eq ▸ hψ), hψ_eq⟩

/-- Joint, marginal, correlation, and maximal-correlation formulas (`L1642–1643`). -/
theorem pureState_perfCorrPureVec_atoms {x y : ℂ} (hxy : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1) :
    let φ := pureState (perfCorrPureVec x y)
    φ (stdEventA * stdEventB) = (‖x‖ ^ 2 : ℂ) ∧ φ stdEventA = (‖x‖ ^ 2 : ℂ) ∧
      φ stdEventB = (‖x‖ ^ 2 : ℂ) ∧
      corrDelta φ stdEventA stdEventB = ((‖x‖ ^ 2 * ‖y‖ ^ 2 : ℝ) : ℂ) ∧
      (IsMaximallyCorrelated φ stdEventA stdEventB ↔ ‖x‖ ^ 2 = 1 / 2 ∧ ‖y‖ ^ 2 = 1 / 2) := by
  intro φ
  have hAB : φ (stdEventA * stdEventB) = (‖x‖ ^ 2 : ℂ) := by
    dsimp [φ]; rw [← jointAtom_00, stdEventA_def, stdEventB_def, jointAtom_twoQubitEvents,
      pureState_apply, inner_projVec_twoQubitBasis, perfCorrPureVec_def, mkTwoQubitVec_def,
      inner_basis_twoQubitVec_00]
  rcases phi_eq_of_isPerfectlyCorrelated
    (isQuantumState_pureState ((norm_perfCorrPureVec_eq_one_iff x y).mpr hxy))
    (isPerfectlyCorrelated_perfCorrPureVec x y) with ⟨hA, hB, -, -, -, hcorr⟩
  have hy : 1 - (‖x‖ ^ 2 : ℂ) = (‖y‖ ^ 2 : ℂ) := by norm_cast; linarith
  have hcEq : corrDelta φ stdEventA stdEventB = ((‖x‖ ^ 2 * ‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [hcorr, hAB, hy]; push_cast; ring
  refine ⟨hAB, hA.trans hAB, hB.trans hAB, hcEq, ?_⟩
  rw [isMaximallyCorrelated_iff, hcEq, show (1 / 4 : ℂ) = (((1 / 4 : ℝ) : ℂ)) by push_cast; ring,
    Complex.ofReal_inj]
  exact ⟨fun hm ↦ ⟨by nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2)],
    by nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖y‖ ^ 2)]⟩, fun ⟨hx, hy'⟩ ↦ by rw [hx, hy']; norm_num⟩

/-- Purity characterization (`L1634`): `perfCorrBlochDensity` is pure iff `r₁² + r₂² + r₃² = 1`. -/
theorem exists_unit_pure_eq_perfCorrBlochDensity_iff {r₁ r₂ r₃ : ℝ}
    (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) :
    (∃ ψ : TwoQubitSpace, ‖ψ‖ = 1 ∧ perfCorrBlochDensity r₁ r₂ r₃ = projVec ψ) ↔
      r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 = 1 := by
  constructor
  · rintro ⟨ψ, hψ, hEq⟩
    have hc := congrArg (fun T : TwoQubitSpace →L[ℂ] TwoQubitSpace ↦
      ⟪stdQubitBasis 0 ⊗ₜ[ℂ] stdQubitBasis 0, T (mkTwoQubitVec 1 0 0 0)⟫_ℂ)
      ((hEq ▸ isStarProjection_projVec hψ).isIdempotentElem.eq)
    change ⟪_, perfCorrBlochDensity r₁ r₂ r₃ (perfCorrBlochDensity r₁ r₂ r₃ _)⟫_ℂ = _ at hc
    rw [perfCorrBlochDensity_mkTwoQubitVec, perfCorrBlochDensity_mkTwoQubitVec, mkTwoQubitVec_def,
      mkTwoQubitVec_def, inner_basis_twoQubitVec_00, inner_basis_twoQubitVec_00] at hc
    have hc' : ((r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 - 1 : ℝ) : ℂ) = 0 := by
      push_cast at hc ⊢; linear_combination 4 * hc + (r₂ : ℂ) ^ 2 * Complex.I_sq
    linarith [Complex.ofReal_eq_zero.mp hc']
  · intro h1; by_cases hr3 : 1 + r₃ = 0
    · refine ⟨perfCorrPureVec 0 1, (norm_perfCorrPureVec_eq_one_iff 0 1).mpr (by norm_num), ?_⟩
      rw [show r₁ = 0 by nlinarith, show r₂ = 0 by nlinarith, show r₃ = -1 by linarith,
        perfCorrPureVec_def]
      refine eq_of_perfCorrProj_stdEvents
        (fun a b ↦ by
          rw [perfCorrBlochDensity_mkTwoQubitVec]; simp [mkTwoQubitVec_def, twoQubitVec_def])
        (fun a b ↦ by simp [projVec_apply, inner_twoQubitVec]) ?_ ?_ <;>
        (rw [perfCorrBlochDensity_mkTwoQubitVec, projVec_mk_00_11];
         simp [mkTwoQubitVec_def, twoQubitVec_def])
    · have hpos : 0 < 1 + r₃ :=
        lt_of_le_of_ne (by nlinarith [sq_nonneg r₁, sq_nonneg r₂]) (Ne.symm hr3)
      let s := Real.sqrt ((1 + r₃) / 2)
      refine ⟨perfCorrPureVec s ((r₁ + Complex.I * r₂) / (2 * s)), ?_, ?_⟩
      · have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
        have hre_im : ‖(r₁ : ℂ) + Complex.I * r₂‖ ^ 2 = r₁ ^ 2 + r₂ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
        rw [norm_perfCorrPureVec_eq_one_iff, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
          norm_div, div_pow, hre_im, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hs_pos.le, mul_pow, Real.sq_sqrt (by linarith)]
        field_simp [hpos.ne']; nlinarith
      · have h := perfCorrBlochDensity_eq_sum_projVec hr hpos; dsimp only at h
        rw [show Real.sqrt ((1 - r₁ ^ 2 - r₂ ^ 2 - r₃ ^ 2) / (2 * (1 + r₃))) = 0 by
            rw [show 1 - r₁ ^ 2 - r₂ ^ 2 - r₃ ^ 2 = 0 by linarith, zero_div, Real.sqrt_zero],
          Complex.ofReal_zero,
          show mkTwoQubitVec 0 0 0 0 = 0 by simp [mkTwoQubitVec_def, twoQubitVec_def],
          show projVec (0 : TwoQubitSpace) = 0 by simp [projVec_def], add_zero] at h; exact h

end TwoQubitPerfectCorrelation

end Papers.arxiv_2411_05468
