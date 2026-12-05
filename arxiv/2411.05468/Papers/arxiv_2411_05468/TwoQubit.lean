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

public import Papers.arxiv_2411_05468.Bipartite

/-!
# Two-Qubit Theory of Noncommuting Common Cause Systems

This module formalizes Section 2.3 two-qubit theory of Gábor Hofer-Szabó
and Szilárd Szalay, *Noncommuting common causes revisited* (`arXiv:2411.05468v1`):
* canonical two-qubit computational bases (`twoQubitBasis`), local projections `\label{eq:2x2AB}`,
  Boolean joint atoms `\label{eq:2x2ABsubalg}`, and diagonal commutativity
  `\label{eq:2x2commutCCS}`;
* Lemma 7, amplitude and probability determinants (`ampDet`,
  `probDet`), Lemma 8, the diagonal-unitary twist method (`diagPhaseOp`),
  and Lemma 9.

## Main declarations

* `Papers.arxiv_2411_05468.twoQubitBasis`, `Papers.arxiv_2411_05468.twoQubitVec`,
  `Papers.arxiv_2411_05468.twoQubitLeftEvent`, `Papers.arxiv_2411_05468.twoQubitRightEvent`,
  `Papers.arxiv_2411_05468.jointAtom_twoQubitEvents`,
  `Papers.arxiv_2411_05468.commute_twoQubitEvents_iff_diagonal`.
* `Papers.arxiv_2411_05468.condProb_twoQubit_pureState_left`,
  `Papers.arxiv_2411_05468.condProb_twoQubit_pureState_right`,
  `Papers.arxiv_2411_05468.condProb_twoQubit_atomic_left`,
  `Papers.arxiv_2411_05468.condProb_twoQubit_atomic_right`.
* `Papers.arxiv_2411_05468.ampDet`, `Papers.arxiv_2411_05468.probDet`,
  `Papers.arxiv_2411_05468.isDecomposable_iff_ampDet_eq_zero`,
  `Papers.arxiv_2411_05468.condCorrDelta_twoQubit_atomic`,
  `Papers.arxiv_2411_05468.isCCS_twoQubit_atomic_iff_probDet`,
  `Papers.arxiv_2411_05468.diagPhaseOp`,
  `Papers.arxiv_2411_05468.corrDelta_twoQubit_pureState`,
  `Papers.arxiv_2411_05468.not_isCorrelated_twoQubit_pureState_iff_probDet_eq_zero`.

## Source correspondence

* `2025_NoncommutingCCS.tex` (`arXiv:2411.05468v1`):
  `\label{sec:prob.2x2}`.

## Formalization Notes

None in this module.
-/

public section

open scoped ComplexOrder InnerProductSpace TensorProduct

namespace Papers.arxiv_2411_05468

section TwoQubitBasisBasic

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Computational basis `{|00⟩, |01⟩, |10⟩, |11⟩}` on `H₁ ⊗[ℂ] H₂`. -/
noncomputable def twoQubitBasis (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) :
    OrthonormalBasis (Fin 2 × Fin 2) ℂ (H₁ ⊗[ℂ] H₂) :=
  b₁.tensorProduct b₂

@[simp]
lemma twoQubitBasis_apply (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (ij : Fin 2 × Fin 2) :
    twoQubitBasis b₁ b₂ ij = b₁ ij.1 ⊗ₜ[ℂ] b₂ ij.2 := by
  rw [twoQubitBasis, OrthonormalBasis.tensorProduct_apply']

/-- Explicit 4-amplitude linear combination `c00 |00⟩ + c01 |01⟩ + c10 |10⟩ + c11 |11⟩`. -/
noncomputable def twoQubitVec (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (c00 c01 c10 c11 : ℂ) : H₁ ⊗[ℂ] H₂ :=
  c00 • (b₁ 0 ⊗ₜ[ℂ] b₂ 0) + c01 • (b₁ 0 ⊗ₜ[ℂ] b₂ 1) +
    c10 • (b₁ 1 ⊗ₜ[ℂ] b₂ 0) + c11 • (b₁ 1 ⊗ₜ[ℂ] b₂ 1)

lemma twoQubitVec_def (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (c00 c01 c10 c11 : ℂ) :
    twoQubitVec b₁ b₂ c00 c01 c10 c11 =
      c00 • (b₁ 0 ⊗ₜ[ℂ] b₂ 0) + c01 • (b₁ 0 ⊗ₜ[ℂ] b₂ 1) +
        c10 • (b₁ 1 ⊗ₜ[ℂ] b₂ 0) + c11 • (b₁ 1 ⊗ₜ[ℂ] b₂ 1) := by rfl

/-- Every vector in `H₁ ⊗[ℂ] H₂` expands into its four computational-basis amplitudes. -/
theorem eq_twoQubitVec (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (v : H₁ ⊗[ℂ] H₂) :
    v = twoQubitVec b₁ b₂ ⟪b₁ 0 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ ⟪b₁ 0 ⊗ₜ[ℂ] b₂ 1, v⟫_ℂ
      ⟪b₁ 1 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ ⟪b₁ 1 ⊗ₜ[ℂ] b₂ 1, v⟫_ℂ := by
  have h := (twoQubitBasis b₁ b₂).sum_repr' v
  rw [Fintype.sum_prod_type] at h
  simp only [Fin.sum_univ_two, twoQubitBasis_apply] at h
  nth_rw 1 [← h]
  rw [twoQubitVec_def]
  abel

@[simp]
theorem inner_basis_twoQubitVec_00 (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (c00 c01 c10 c11 : ℂ) :
    ⟪b₁ 0 ⊗ₜ[ℂ] b₂ 0, twoQubitVec b₁ b₂ c00 c01 c10 c11⟫_ℂ = c00 := by
  rw [twoQubitVec_def]
  simp [inner_add_right, inner_smul_right, TensorProduct.inner_tmul,
    b₁.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
    b₂.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]

@[simp]
theorem inner_basis_twoQubitVec_01 (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (c00 c01 c10 c11 : ℂ) :
    ⟪b₁ 0 ⊗ₜ[ℂ] b₂ 1, twoQubitVec b₁ b₂ c00 c01 c10 c11⟫_ℂ = c01 := by
  rw [twoQubitVec_def]
  simp [inner_add_right, inner_smul_right, TensorProduct.inner_tmul,
    b₁.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
    b₂.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]

@[simp]
theorem inner_basis_twoQubitVec_10 (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (c00 c01 c10 c11 : ℂ) :
    ⟪b₁ 1 ⊗ₜ[ℂ] b₂ 0, twoQubitVec b₁ b₂ c00 c01 c10 c11⟫_ℂ = c10 := by
  rw [twoQubitVec_def]
  simp [inner_add_right, inner_smul_right, TensorProduct.inner_tmul,
    b₁.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0),
    b₂.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]

@[simp]
theorem inner_basis_twoQubitVec_11 (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (c00 c01 c10 c11 : ℂ) :
    ⟪b₁ 1 ⊗ₜ[ℂ] b₂ 1, twoQubitVec b₁ b₂ c00 c01 c10 c11⟫_ℂ = c11 := by
  rw [twoQubitVec_def]
  simp [inner_add_right, inner_smul_right, TensorProduct.inner_tmul,
    b₁.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0),
    b₂.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]

/-- Inner product of two computational-basis expansions `twoQubitVec`. -/
theorem inner_twoQubitVec (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (a00 a01 a10 a11 c00 c01 c10 c11 : ℂ) :
    ⟪twoQubitVec b₁ b₂ a00 a01 a10 a11, twoQubitVec b₁ b₂ c00 c01 c10 c11⟫_ℂ =
      star a00 * c00 + star a01 * c01 + star a10 * c10 + star a11 * c11 := by
  nth_rw 1 [twoQubitVec_def]
  simp [inner_add_left, inner_smul_left]

/-- Squared norm of a computational-basis expansion `twoQubitVec`. -/
theorem norm_sq_twoQubitVec (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (c00 c01 c10 c11 : ℂ) :
    ‖twoQubitVec b₁ b₂ c00 c01 c10 c11‖ ^ 2 =
      ‖c00‖ ^ 2 + ‖c01‖ ^ 2 + ‖c10‖ ^ 2 + ‖c11‖ ^ 2 := by
  have h := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (twoQubitVec b₁ b₂ c00 c01 c10 c11)).symm
  rw [inner_twoQubitVec] at h
  simp only [RCLike.star_def, RCLike.conj_mul] at h
  exact_mod_cast h

/-- Two-qubit left event `A = |0⟩⟨0| ⊗ I`. -/
noncomputable def twoQubitLeftEvent (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (_b₂ : OrthonormalBasis (Fin 2) ℂ H₂) : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂) :=
  bipartiteLeftEvent (H₂ := H₂) (projVec (b₁ 0))

lemma twoQubitLeftEvent_def (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) :
    twoQubitLeftEvent b₁ b₂ = bipartiteLeftEvent (H₂ := H₂) (projVec (b₁ 0)) := by rfl

/-- Two-qubit right event `B = I ⊗ |0⟩⟨0|`. -/
noncomputable def twoQubitRightEvent (_b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂) :=
  bipartiteRightEvent (H₁ := H₁) (projVec (b₂ 0))

lemma twoQubitRightEvent_def (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) :
    twoQubitRightEvent b₁ b₂ = bipartiteRightEvent (H₁ := H₁) (projVec (b₂ 0)) := by rfl

/-- Amplitude determinant `\det_{ij} ⟨ij | v⟩`. -/
noncomputable def ampDet (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (v : H₁ ⊗[ℂ] H₂) : ℂ :=
  ⟪b₁ 0 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ * ⟪b₁ 1 ⊗ₜ[ℂ] b₂ 1, v⟫_ℂ -
    ⟪b₁ 0 ⊗ₜ[ℂ] b₂ 1, v⟫_ℂ * ⟪b₁ 1 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ

lemma ampDet_def (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (v : H₁ ⊗[ℂ] H₂) :
    ampDet b₁ b₂ v =
      ⟪b₁ 0 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ * ⟪b₁ 1 ⊗ₜ[ℂ] b₂ 1, v⟫_ℂ -
        ⟪b₁ 0 ⊗ₜ[ℂ] b₂ 1, v⟫_ℂ * ⟪b₁ 1 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ := by rfl

@[simp]
theorem ampDet_twoQubitVec (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (c00 c01 c10 c11 : ℂ) :
    ampDet b₁ b₂ (twoQubitVec b₁ b₂ c00 c01 c10 c11) = c00 * c11 - c01 * c10 := by
  simp [ampDet_def]

/-- `ampDet` equals the `2 × 2` matrix determinant in `\label{eq:2x2NP}` / `\label{eq:2x2SEP}`. -/
theorem ampDet_eq_det (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (v : H₁ ⊗[ℂ] H₂) :
    ampDet b₁ b₂ v = Matrix.det (Matrix.of fun i j : Fin 2 ↦ ⟪b₁ i ⊗ₜ[ℂ] b₂ j, v⟫_ℂ) := by
  rw [Matrix.det_fin_two, ampDet_def]
  rfl

/-- Probability determinant `\det_{ij} |⟨ij | v⟩|²`. -/
noncomputable def probDet (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (v : H₁ ⊗[ℂ] H₂) : ℝ :=
  ‖⟪b₁ 0 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ‖ ^ 2 * ‖⟪b₁ 1 ⊗ₜ[ℂ] b₂ 1, v⟫_ℂ‖ ^ 2 -
    ‖⟪b₁ 0 ⊗ₜ[ℂ] b₂ 1, v⟫_ℂ‖ ^ 2 * ‖⟪b₁ 1 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ‖ ^ 2

lemma probDet_def (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (v : H₁ ⊗[ℂ] H₂) :
    probDet b₁ b₂ v =
      ‖⟪b₁ 0 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ‖ ^ 2 * ‖⟪b₁ 1 ⊗ₜ[ℂ] b₂ 1, v⟫_ℂ‖ ^ 2 -
        ‖⟪b₁ 0 ⊗ₜ[ℂ] b₂ 1, v⟫_ℂ‖ ^ 2 * ‖⟪b₁ 1 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ‖ ^ 2 := by rfl

@[simp]
theorem probDet_twoQubitVec (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (c00 c01 c10 c11 : ℂ) :
    probDet b₁ b₂ (twoQubitVec b₁ b₂ c00 c01 c10 c11) =
      ‖c00‖ ^ 2 * ‖c11‖ ^ 2 - ‖c01‖ ^ 2 * ‖c10‖ ^ 2 := by
  simp [probDet_def]

/-- `probDet` equals the `2 × 2` matrix determinant in `\label{eq:2x2SCR}` / `\label{eq:2x2COV}`. -/
theorem probDet_eq_det (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (v : H₁ ⊗[ℂ] H₂) :
    probDet b₁ b₂ v = Matrix.det (Matrix.of fun i j : Fin 2 ↦ ‖⟪b₁ i ⊗ₜ[ℂ] b₂ j, v⟫_ℂ‖ ^ 2) := by
  rw [Matrix.det_fin_two, probDet_def]
  rfl

/-- Lemma 8(a) / Lemma 9(a): a two-qubit vector `v` is a
product vector (`TensorProduct.IsDecomposable ℂ v`) iff `ampDet b₁ b₂ v = 0`. -/
theorem isDecomposable_iff_ampDet_eq_zero (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (v : H₁ ⊗[ℂ] H₂) :
    TensorProduct.IsDecomposable ℂ v ↔ ampDet b₁ b₂ v = 0 := by
  rw [TensorProduct.isDecomposable_iff, ampDet_def]
  constructor
  · rintro ⟨α, β, rfl⟩
    simp only [TensorProduct.inner_tmul]
    ring
  · intro hdet
    set c00 := ⟪b₁ 0 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ
    set c01 := ⟪b₁ 0 ⊗ₜ[ℂ] b₂ 1, v⟫_ℂ
    set c10 := ⟪b₁ 1 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ
    set c11 := ⟪b₁ 1 ⊗ₜ[ℂ] b₂ 1, v⟫_ℂ
    have hv : v = twoQubitVec b₁ b₂ c00 c01 c10 c11 := eq_twoQubitVec b₁ b₂ v
    have hmul : c00 * c11 = c01 * c10 := sub_eq_zero.mp hdet
    by_cases h00 : c00 ≠ 0
    · refine ⟨b₁ 0 + (c10 / c00) • b₁ 1, c00 • b₂ 0 + c01 • b₂ 1, ?_⟩
      have h11 : c01 * (c10 / c00) = c11 := by
        rw [mul_div_assoc', ← hmul, mul_div_cancel_left₀ c11 h00]
      rw [hv, twoQubitVec_def]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, smul_add, smul_smul]
      rw [mul_div_cancel₀ c10 h00, h11]
      abel
    · rw [not_ne_iff] at h00
      have h01_10 : c01 * c10 = 0 := by linear_combination -hmul + c11 * h00
      rcases mul_eq_zero.mp h01_10 with h01 | h10
      · refine ⟨b₁ 1, c10 • b₂ 0 + c11 • b₂ 1, ?_⟩
        rw [hv, twoQubitVec_def, h00, h01]
        simp [TensorProduct.tmul_add, TensorProduct.tmul_smul]
      · refine ⟨c01 • b₁ 0 + c11 • b₁ 1, b₂ 1, ?_⟩
        rw [hv, twoQubitVec_def, h00, h10]
        simp [TensorProduct.add_tmul, TensorProduct.smul_tmul']

/-- Decomposition `I = |0⟩⟨0| + |1⟩⟨1|` on a qubit space with orthonormal basis `b`. -/
theorem qubit_one_sub_projVec_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : OrthonormalBasis (Fin 2) ℂ H) :
    1 - projVec (b 0) = projVec (b 1) := by
  have hsum : projVec (b 1) + projVec (b 0) = 1 := by
    ext x
    have h := b.sum_repr' x
    rw [Fin.sum_univ_two, add_comm] at h
    simpa [projVec_apply] using h
  exact sub_eq_of_eq_add hsum.symm

/-- Equation `\label{eq:2x2AB}` (left): `A = |00⟩⟨00| + |01⟩⟨01|`. -/
theorem twoQubitLeftEvent_eq_sum (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) :
    twoQubitLeftEvent b₁ b₂ = projVec (b₁ 0 ⊗ₜ[ℂ] b₂ 0) + projVec (b₁ 0 ⊗ₜ[ℂ] b₂ 1) := by
  have h1 : (ContinuousLinearMap.id ℂ H₂) = projVec (b₂ 0) + projVec (b₂ 1) := by
    rw [← ContinuousLinearMap.one_def, ← qubit_one_sub_projVec_zero b₂, add_sub_cancel]
  rw [twoQubitLeftEvent_def, bipartiteLeftEvent_def, ContinuousLinearMap.rTensor_eq_mapL,
    projVec_tmul, projVec_tmul, ← TensorProduct.mapL_add_right, ← h1]

/-- Equation `\label{eq:2x2AB}` (right): `B = |00⟩⟨00| + |10⟩⟨10|`. -/
theorem twoQubitRightEvent_eq_sum (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) :
    twoQubitRightEvent b₁ b₂ = projVec (b₁ 0 ⊗ₜ[ℂ] b₂ 0) + projVec (b₁ 1 ⊗ₜ[ℂ] b₂ 0) := by
  have h1 : (ContinuousLinearMap.id ℂ H₁) = projVec (b₁ 0) + projVec (b₁ 1) := by
    rw [← ContinuousLinearMap.one_def, ← qubit_one_sub_projVec_zero b₁, add_sub_cancel]
  rw [twoQubitRightEvent_def, bipartiteRightEvent_def, ContinuousLinearMap.lTensor_eq_mapL,
    projVec_tmul, projVec_tmul, ← TensorProduct.mapL_add_left, ← h1]

/-- `twoQubitLeftEvent b₁ b₂` and `twoQubitRightEvent b₁ b₂` commute. -/
theorem commute_twoQubitEvents (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) :
    Commute (twoQubitLeftEvent b₁ b₂) (twoQubitRightEvent b₁ b₂) :=
  commute_bipartiteEvents _ _

/-- Expectation `⟨v | |ij⟩⟨ij| | v⟩ = |⟨ij | v⟩|²`. -/
theorem inner_projVec_twoQubitBasis (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (ij : Fin 2 × Fin 2) (v : H₁ ⊗[ℂ] H₂) :
    ⟪v, projVec (twoQubitBasis b₁ b₂ ij) v⟫_ℂ = (‖⟪b₁ ij.1 ⊗ₜ[ℂ] b₂ ij.2, v⟫_ℂ‖ ^ 2 : ℂ) := by
  rw [projVec_apply, inner_smul_right, twoQubitBasis_apply, ← inner_conj_symm v, mul_comm,
    RCLike.conj_mul]
  rfl

/-- Expectation `⟨v | A | v⟩ = |⟨00 | v⟩|² + |⟨01 | v⟩|²`. -/
theorem inner_twoQubitLeftEvent (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (v : H₁ ⊗[ℂ] H₂) :
    ⟪v, twoQubitLeftEvent b₁ b₂ v⟫_ℂ =
      (‖⟪b₁ 0 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ‖ ^ 2 + ‖⟪b₁ 0 ⊗ₜ[ℂ] b₂ 1, v⟫_ℂ‖ ^ 2 : ℂ) := by
  have h00 := inner_projVec_twoQubitBasis b₁ b₂ (0, 0) v
  have h01 := inner_projVec_twoQubitBasis b₁ b₂ (0, 1) v
  simp only [twoQubitBasis_apply] at h00 h01
  rw [twoQubitLeftEvent_eq_sum, add_apply, inner_add_right, h00, h01]

/-- Expectation `⟨v | B | v⟩ = |⟨00 | v⟩|² + |⟨10 | v⟩|²`. -/
theorem inner_twoQubitRightEvent (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (v : H₁ ⊗[ℂ] H₂) :
    ⟪v, twoQubitRightEvent b₁ b₂ v⟫_ℂ =
      (‖⟪b₁ 0 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ‖ ^ 2 + ‖⟪b₁ 1 ⊗ₜ[ℂ] b₂ 0, v⟫_ℂ‖ ^ 2 : ℂ) := by
  have h00 := inner_projVec_twoQubitBasis b₁ b₂ (0, 0) v
  have h10 := inner_projVec_twoQubitBasis b₁ b₂ (1, 0) v
  simp only [twoQubitBasis_apply] at h00 h10
  rw [twoQubitRightEvent_eq_sum, add_apply, inner_add_right, h00, h10]

/-- Diagonal-unitary operator `V = ∑_{ij} exp(i φ_{ij}) |ij⟩⟨ij|` (`L758–764`). -/
noncomputable def diagPhaseOp (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (φ : Fin 2 × Fin 2 → ℝ) :
    (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂) :=
  ∑ ij, Complex.exp (Complex.I * φ ij) • projVec (twoQubitBasis b₁ b₂ ij)

lemma diagPhaseOp_def (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (φ : Fin 2 × Fin 2 → ℝ) :
    diagPhaseOp b₁ b₂ φ =
      ∑ ij, Complex.exp (Complex.I * φ ij) • projVec (twoQubitBasis b₁ b₂ ij) := by rfl

/-- Twist construction (`L752–764`): applying `diagPhaseOp b₁ b₂ φ` preserves `probDet` and
multiplies the two terms of `ampDet` by `exp(i(φ₀₀ + φ₁₁))` and `exp(i(φ₀₁ + φ₁₀))`. -/
theorem diagPhaseOp_probDet_and_nonproduct (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (φ : Fin 2 × Fin 2 → ℝ) (α : H₁) (β : H₂)
    (hα : ∀ i, ⟪b₁ i, α⟫_ℂ ≠ 0) (hβ : ∀ j, ⟪b₂ j, β⟫_ℂ ≠ 0)
    (hphase : Complex.exp (Complex.I * (φ (0, 0) + φ (1, 1))) ≠
      Complex.exp (Complex.I * (φ (0, 1) + φ (1, 0)))) :
    let γ := diagPhaseOp b₁ b₂ φ (α ⊗ₜ[ℂ] β)
    probDet b₁ b₂ γ = 0 ∧ ¬ TensorProduct.IsDecomposable ℂ γ := by
  have hcoord (i j : Fin 2) :
      ⟪b₁ i ⊗ₜ[ℂ] b₂ j, diagPhaseOp b₁ b₂ φ (α ⊗ₜ[ℂ] β)⟫_ℂ =
        Complex.exp (Complex.I * φ (i, j)) * (⟪b₁ i, α⟫_ℂ * ⟪b₂ j, β⟫_ℂ) := by
    rw [diagPhaseOp_def, sum_apply, inner_sum, Finset.sum_eq_single (i, j)]
    · rw [smul_apply, projVec_apply, inner_smul_right, inner_smul_right, twoQubitBasis_apply]
      dsimp only
      rw [TensorProduct.inner_tmul, TensorProduct.inner_tmul, b₁.inner_eq_one, b₂.inner_eq_one,
        mul_one, mul_one]
    · intro pq _ hpq
      rw [smul_apply, projVec_apply, inner_smul_right, inner_smul_right,
        ← twoQubitBasis_apply b₁ b₂ (i, j), (twoQubitBasis b₁ b₂).inner_eq_zero hpq.symm,
        mul_zero, mul_zero]
    · simp
  intro γ; constructor
  · dsimp [γ]; rw [probDet_def, hcoord, hcoord, hcoord, hcoord]
    simp only [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]; ring
  · rw [isDecomposable_iff_ampDet_eq_zero b₁ b₂, ampDet_def]; dsimp [γ]
    rw [hcoord, hcoord, hcoord, hcoord]
    have hexp1 : Complex.exp (Complex.I * φ (0, 0)) * Complex.exp (Complex.I * φ (1, 1)) =
        Complex.exp (Complex.I * (φ (0, 0) + φ (1, 1))) := by rw [← Complex.exp_add]; ring_nf
    have hexp2 : Complex.exp (Complex.I * φ (0, 1)) * Complex.exp (Complex.I * φ (1, 0)) =
        Complex.exp (Complex.I * (φ (0, 1) + φ (1, 0))) := by rw [← Complex.exp_add]; ring_nf
    have hfactor :
        Complex.exp (Complex.I * φ (0, 0)) * (⟪b₁ 0, α⟫_ℂ * ⟪b₂ 0, β⟫_ℂ) *
            (Complex.exp (Complex.I * φ (1, 1)) * (⟪b₁ 1, α⟫_ℂ * ⟪b₂ 1, β⟫_ℂ)) -
          Complex.exp (Complex.I * φ (0, 1)) * (⟪b₁ 0, α⟫_ℂ * ⟪b₂ 1, β⟫_ℂ) *
            (Complex.exp (Complex.I * φ (1, 0)) * (⟪b₁ 1, α⟫_ℂ * ⟪b₂ 0, β⟫_ℂ)) =
        (Complex.exp (Complex.I * (φ (0, 0) + φ (1, 1))) -
            Complex.exp (Complex.I * (φ (0, 1) + φ (1, 0)))) *
          (⟪b₁ 0, α⟫_ℂ * ⟪b₁ 1, α⟫_ℂ * (⟪b₂ 0, β⟫_ℂ * ⟪b₂ 1, β⟫_ℂ)) := by
      linear_combination (⟪b₁ 0, α⟫_ℂ * ⟪b₁ 1, α⟫_ℂ * (⟪b₂ 0, β⟫_ℂ * ⟪b₂ 1, β⟫_ℂ)) * hexp1 -
        (⟪b₁ 0, α⟫_ℂ * ⟪b₁ 1, α⟫_ℂ * (⟪b₂ 0, β⟫_ℂ * ⟪b₂ 1, β⟫_ℂ)) * hexp2
    rw [hfactor]
    exact mul_ne_zero (sub_ne_zero.mpr hphase)
      (mul_ne_zero (mul_ne_zero (hα 0) (hα 1)) (mul_ne_zero (hβ 0) (hβ 1)))

end TwoQubitBasisBasic

section TwoQubitTheory

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

/-- Equation `\label{eq:2x2ABsubalg}`: the four Boolean atoms `(AB, AB^\perp, A^\perp B,
A^\perp B^\perp)` are the computational-basis rank-one projections `|ij⟩⟨ij|`. -/
@[simp]
theorem jointAtom_twoQubitEvents (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (ij : Fin 2 × Fin 2) :
    jointAtom (twoQubitLeftEvent b₁ b₂) (twoQubitRightEvent b₁ b₂) ij =
      projVec (twoQubitBasis b₁ b₂ ij) := by
  have h1A : 1 - twoQubitLeftEvent b₁ b₂ = bipartiteLeftEvent (H₂ := H₂) (projVec (b₁ 1)) := by
    rw [twoQubitLeftEvent_def, bipartiteLeftEvent_def, bipartiteLeftEvent_def,
      ← ContinuousLinearMap.rTensor_one, ← ContinuousLinearMap.rTensor_sub,
      qubit_one_sub_projVec_zero]
  have h1B : 1 - twoQubitRightEvent b₁ b₂ = bipartiteRightEvent (H₁ := H₁) (projVec (b₂ 1)) := by
    rw [twoQubitRightEvent_def, bipartiteRightEvent_def, bipartiteRightEvent_def,
      ← ContinuousLinearMap.lTensor_one, ← ContinuousLinearMap.lTensor_sub,
      qubit_one_sub_projVec_zero]
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, jointAtom_00, jointAtom_01, jointAtom_10, jointAtom_11,
      h1A, h1B] <;>
    simp [twoQubitLeftEvent_def, twoQubitRightEvent_def, bipartiteLeftEvent_mul_bipartiteRightEvent,
      projVec_tmul]

/-- `twoQubitLeftEvent b₁ b₂` is a self-adjoint projection. -/
theorem isStarProjection_twoQubitLeftEvent
    (b₁ : OrthonormalBasis (Fin 2) ℂ H₁) (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) :
    IsStarProjection (twoQubitLeftEvent b₁ b₂) :=
  have := FiniteDimensional.completeSpace ℂ H₁
  have := FiniteDimensional.completeSpace ℂ H₂
  isStarProjection_bipartiteLeftEvent (isStarProjection_projVec (b₁.norm_eq_one 0))

/-- `twoQubitRightEvent b₁ b₂` is a self-adjoint projection. -/
theorem isStarProjection_twoQubitRightEvent
    (b₁ : OrthonormalBasis (Fin 2) ℂ H₁) (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) :
    IsStarProjection (twoQubitRightEvent b₁ b₂) :=
  have := FiniteDimensional.completeSpace ℂ H₁
  have := FiniteDimensional.completeSpace ℂ H₂
  isStarProjection_bipartiteRightEvent (isStarProjection_projVec (b₂.norm_eq_one 0))

/-- Diagonal commutativity characterization: an operator `T` commutes
with `A` and `B` iff `T` is diagonal in `{|00⟩, |01⟩, |10⟩, |11⟩}`. -/
theorem commute_twoQubitEvents_iff_diagonal (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (T : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) :
    (Commute (twoQubitLeftEvent b₁ b₂) T ∧ Commute (twoQubitRightEvent b₁ b₂) T) ↔
      ∃ c : Fin 2 × Fin 2 → ℂ, T = ∑ ij, c ij • projVec (twoQubitBasis b₁ b₂ ij) := by
  rw [commute_ab_iff_jointAtom]
  rcases isPartition_iff.mp (isAtomicPartition_iff.mp
    (isAtomicPartition_orthonormalBasis (twoQubitBasis b₁ b₂))).1 with ⟨hproj, horth, hsum⟩
  constructor
  · intro hall
    refine ⟨fun ij ↦ ⟪twoQubitBasis b₁ b₂ ij, T (twoQubitBasis b₁ b₂ ij)⟫_ℂ, ?_⟩
    have hcomm (ij : Fin 2 × Fin 2) : Commute (projVec (twoQubitBasis b₁ b₂ ij)) T := by
      apply hall; rw [mem_jointAtomSet_iff]; rcases ij with ⟨i, j⟩; fin_cases i <;> fin_cases j
      · exact .inl (by simpa [Fin.zero_eta] using (jointAtom_twoQubitEvents b₁ b₂ (0, 0)).symm)
      · exact .inr (.inl (by simpa [Fin.zero_eta, Fin.mk_one] using
          (jointAtom_twoQubitEvents b₁ b₂ (0, 1)).symm))
      · exact .inr (.inr (.inl (by simpa [Fin.zero_eta, Fin.mk_one] using
          (jointAtom_twoQubitEvents b₁ b₂ (1, 0)).symm)))
      · exact .inr (.inr (.inr (by simpa [Fin.mk_one] using
          (jointAtom_twoQubitEvents b₁ b₂ (1, 1)).symm)))
    calc T = 1 * T := (one_mul T).symm
      _ = (∑ ij, projVec (twoQubitBasis b₁ b₂ ij)) * T := by rw [hsum]
      _ = ∑ ij, projVec (twoQubitBasis b₁ b₂ ij) * T := Finset.sum_mul _ _ _
      _ = ∑ ij, projVec (twoQubitBasis b₁ b₂ ij) * T * projVec (twoQubitBasis b₁ b₂ ij) :=
            Finset.sum_congr rfl fun ij _ ↦ by
              calc projVec (twoQubitBasis b₁ b₂ ij) * T =
                    (projVec (twoQubitBasis b₁ b₂ ij) * projVec (twoQubitBasis b₁ b₂ ij)) * T := by
                      rw [(hproj ij).isIdempotentElem.eq]
                _ = projVec (twoQubitBasis b₁ b₂ ij) * (projVec (twoQubitBasis b₁ b₂ ij) * T) :=
                      mul_assoc _ _ _
                _ = projVec (twoQubitBasis b₁ b₂ ij) * (T * projVec (twoQubitBasis b₁ b₂ ij)) := by
                      rw [(hcomm ij).eq]
                _ = projVec (twoQubitBasis b₁ b₂ ij) * T * projVec (twoQubitBasis b₁ b₂ ij) :=
                      (mul_assoc _ _ _).symm
      _ = ∑ ij, ⟪twoQubitBasis b₁ b₂ ij, T (twoQubitBasis b₁ b₂ ij)⟫_ℂ •
            projVec (twoQubitBasis b₁ b₂ ij) :=
            Finset.sum_congr rfl fun ij _ ↦ projVec_mul_mul_projVec _ _
  · rintro ⟨c, rfl⟩ X hX
    have hX' : ∃ ij, X = projVec (twoQubitBasis b₁ b₂ ij) := by
      rw [mem_jointAtomSet_iff] at hX; rcases hX with rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), by rw [← jointAtom_00, jointAtom_twoQubitEvents]⟩
      · exact ⟨(0, 1), by rw [← jointAtom_01, jointAtom_twoQubitEvents]⟩
      · exact ⟨(1, 0), by rw [← jointAtom_10, jointAtom_twoQubitEvents]⟩
      · exact ⟨(1, 1), by rw [← jointAtom_11, jointAtom_twoQubitEvents]⟩
    rcases hX' with ⟨ij, rfl⟩
    refine Commute.sum_right _ _ _ fun kl _ ↦ Commute.smul_right ?_ (c kl)
    by_cases hEq : ij = kl
    · subst hEq; exact Commute.refl _
    · rw [commute_iff_eq, horth hEq, horth (Ne.symm hEq)]

/-- Off-diagonal vanishing characterization of `\label{eq:2x2commutCCS}` for rank-one projections
`projVec γ`: `projVec γ` commutes with `A` and `B` iff at most one computational-basis amplitude of
`γ` is nonzero. -/
theorem commute_twoQubitEvents_projVec_iff (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) (γ : H₁ ⊗[ℂ] H₂) :
    (Commute (twoQubitLeftEvent b₁ b₂) (projVec γ) ∧
        Commute (twoQubitRightEvent b₁ b₂) (projVec γ)) ↔
      ∀ ij kl : Fin 2 × Fin 2, ij ≠ kl →
        ⟪b₁ ij.1 ⊗ₜ[ℂ] b₂ ij.2, γ⟫_ℂ = 0 ∨ ⟪b₁ kl.1 ⊗ₜ[ℂ] b₂ kl.2, γ⟫_ℂ = 0 := by
  rw [commute_twoQubitEvents_iff_diagonal]; constructor
  · rintro ⟨c, hc⟩ ij kl hne
    have happ := congrArg (fun T : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂) ↦
      ⟪twoQubitBasis b₁ b₂ ij, T (twoQubitBasis b₁ b₂ kl)⟫_ℂ) hc
    have hRHS : ⟪twoQubitBasis b₁ b₂ ij,
        (∑ pq, c pq • projVec (twoQubitBasis b₁ b₂ pq)) (twoQubitBasis b₁ b₂ kl)⟫_ℂ = 0 := by
      rw [sum_apply, inner_sum]; refine Finset.sum_eq_zero fun pq _ ↦ ?_
      rw [smul_apply, projVec_apply, inner_smul_right, inner_smul_right]
      by_cases hpq : pq = kl
      · subst hpq; rw [(twoQubitBasis b₁ b₂).inner_eq_zero hne, mul_zero, mul_zero]
      · rw [(twoQubitBasis b₁ b₂).inner_eq_zero hpq, zero_mul, mul_zero]
    rw [hRHS, projVec_apply, inner_smul_right, twoQubitBasis_apply, twoQubitBasis_apply,
      ← inner_conj_symm γ, ← RCLike.star_def] at happ
    exact (mul_eq_zero.mp happ).elim (.inr ∘ star_eq_zero.mp) .inl
  · intro horth
    refine ⟨fun ij ↦ ‖⟪b₁ ij.1 ⊗ₜ[ℂ] b₂ ij.2, γ⟫_ℂ‖ ^ 2, ?_⟩
    apply ContinuousLinearMap.coe_inj.mp; refine (twoQubitBasis b₁ b₂).toBasis.ext fun kl ↦ ?_
    apply (twoQubitBasis b₁ b₂).repr.injective; ext ij
    simp only [OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis, sum_apply, inner_sum]
    rw [Finset.sum_eq_single ij]
    · rw [smul_apply, projVec_apply, projVec_apply, inner_smul_right, inner_smul_right,
        inner_smul_right, (twoQubitBasis b₁ b₂).inner_eq_one, mul_one]
      by_cases hij : ij = kl
      · subst hij
        rw [(twoQubitBasis b₁ b₂).inner_eq_one, mul_one, twoQubitBasis_apply,
          ← inner_conj_symm γ, RCLike.conj_mul]; rfl
      · rw [(twoQubitBasis b₁ b₂).inner_eq_zero hij, mul_zero]
        rcases horth ij kl hij with h1 | h2
        · simp [twoQubitBasis_apply, h1]
        · rw [twoQubitBasis_apply, ← inner_conj_symm γ, h2, map_zero, zero_mul]
    · intro pq _ hpq
      rw [smul_apply, projVec_apply, inner_smul_right, inner_smul_right,
        (twoQubitBasis b₁ b₂).inner_eq_zero hpq.symm, mul_zero, mul_zero]
    · simp

/-- Lemma 7, pure left. -/
theorem condProb_twoQubit_pureState_left {K : Type*} [Fintype K]
    (b₁ : OrthonormalBasis (Fin 2) ℂ H₁) (b₂ : OrthonormalBasis (Fin 2) ℂ H₂)
    {C : K → (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} (hC : IsPartition C) (ψ : H₁ ⊗[ℂ] H₂) (k : K) :
    condProb (pureState ψ) (C k) (twoQubitLeftEvent b₁ b₂) =
      (‖⟪b₁ 0 ⊗ₜ[ℂ] b₂ 0, C k ψ⟫_ℂ‖ ^ 2 + ‖⟪b₁ 0 ⊗ₜ[ℂ] b₂ 1, C k ψ⟫_ℂ‖ ^ 2 : ℂ) /
        (‖C k ψ‖ ^ 2 : ℂ) := by rw [condProb_pureState hC ψ k, inner_twoQubitLeftEvent]

/-- Lemma 7, pure right. -/
theorem condProb_twoQubit_pureState_right {K : Type*} [Fintype K]
    (b₁ : OrthonormalBasis (Fin 2) ℂ H₁) (b₂ : OrthonormalBasis (Fin 2) ℂ H₂)
    {C : K → (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} (hC : IsPartition C) (ψ : H₁ ⊗[ℂ] H₂) (k : K) :
    condProb (pureState ψ) (C k) (twoQubitRightEvent b₁ b₂) =
      (‖⟪b₁ 0 ⊗ₜ[ℂ] b₂ 0, C k ψ⟫_ℂ‖ ^ 2 + ‖⟪b₁ 1 ⊗ₜ[ℂ] b₂ 0, C k ψ⟫_ℂ‖ ^ 2 : ℂ) /
        (‖C k ψ‖ ^ 2 : ℂ) := by rw [condProb_pureState hC ψ k, inner_twoQubitRightEvent]

/-- Lemma 7, atomic left. -/
theorem condProb_twoQubit_atomic_left (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) {ρ : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} (hρ : 0 ≤ ρ)
    (γ : H₁ ⊗[ℂ] H₂) (hγ : ⟪γ, ρ γ⟫_ℂ ≠ 0) :
    condProb (densityState ρ hρ) (projVec γ) (twoQubitLeftEvent b₁ b₂) =
      (‖⟪b₁ 0 ⊗ₜ[ℂ] b₂ 0, γ⟫_ℂ‖ ^ 2 + ‖⟪b₁ 0 ⊗ₜ[ℂ] b₂ 1, γ⟫_ℂ‖ ^ 2 : ℂ) := by
  rw [condProb_atomic_densityState hρ γ _ hγ, inner_twoQubitLeftEvent]

/-- Lemma 7, atomic right. -/
theorem condProb_twoQubit_atomic_right (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) {ρ : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} (hρ : 0 ≤ ρ)
    (γ : H₁ ⊗[ℂ] H₂) (hγ : ⟪γ, ρ γ⟫_ℂ ≠ 0) :
    condProb (densityState ρ hρ) (projVec γ) (twoQubitRightEvent b₁ b₂) =
      (‖⟪b₁ 0 ⊗ₜ[ℂ] b₂ 0, γ⟫_ℂ‖ ^ 2 + ‖⟪b₁ 1 ⊗ₜ[ℂ] b₂ 0, γ⟫_ℂ‖ ^ 2 : ℂ) := by
  rw [condProb_atomic_densityState hρ γ _ hγ, inner_twoQubitRightEvent]

/-- Lemma 8(b). -/
theorem condCorrDelta_twoQubit_atomic (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂)
    (φ : ((H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) →ₚ[ℂ] ℂ) {γ : H₁ ⊗[ℂ] H₂}
    (hnorm : ‖γ‖ = 1) (hφ : φ (projVec γ) ≠ 0) :
    condCorrDelta φ (twoQubitLeftEvent b₁ b₂) (twoQubitRightEvent b₁ b₂) (projVec γ) =
      (probDet b₁ b₂ γ : ℂ) := by
  let A := twoQubitLeftEvent b₁ b₂; let B := twoQubitRightEvent b₁ b₂
  rw [condCorrDelta_eq_balanced φ (isStarProjection_projVec hnorm) hφ,
    ← jointAtom_00 A B, ← jointAtom_11 A B, ← jointAtom_01 A B, ← jointAtom_10 A B,
    jointAtom_twoQubitEvents, jointAtom_twoQubitEvents,
    jointAtom_twoQubitEvents, jointAtom_twoQubitEvents,
    condProb_projVec _ _ _ hφ, condProb_projVec _ _ _ hφ,
    condProb_projVec _ _ _ hφ, condProb_projVec _ _ _ hφ,
    inner_projVec_twoQubitBasis, inner_projVec_twoQubitBasis,
    inner_projVec_twoQubitBasis, inner_projVec_twoQubitBasis, probDet_def]
  push_cast; rfl

/-- Lemma 8(b) screening-off equivalence. -/
theorem isCCS_twoQubit_atomic_iff_probDet {K : Type*} [Fintype K]
    (b₁ : OrthonormalBasis (Fin 2) ℂ H₁) (b₂ : OrthonormalBasis (Fin 2) ℂ H₂)
    {φ : ((H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) →ₚ[ℂ] ℂ} {γ : K → H₁ ⊗[ℂ] H₂}
    (hnorm : ∀ k, ‖γ k‖ = 1) :
    IsCCS φ (twoQubitLeftEvent b₁ b₂) (twoQubitRightEvent b₁ b₂) (fun k ↦ projVec (γ k)) ↔
      IsPartition (fun k ↦ projVec (γ k)) ∧
        ∀ k, φ (projVec (γ k)) ≠ 0 → probDet b₁ b₂ (γ k) = 0 := by
  rw [isCCS_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ imp_congr_right fun hφk ↦ ?_
  rw [← sub_eq_zero, ← condCorrDelta_apply, condCorrDelta_twoQubit_atomic b₁ b₂ φ (hnorm k) hφk]
  norm_cast

/-- Weak triviality of a two-qubit atomic partition iff `probDet = 0` for all `k` (`L744–746`). -/
theorem isWeaklyTrivialCCS_twoQubit_projVec_iff {K : Type*} [Fintype K]
    (b₁ : OrthonormalBasis (Fin 2) ℂ H₁) (b₂ : OrthonormalBasis (Fin 2) ℂ H₂)
    {γ : K → H₁ ⊗[ℂ] H₂} (hnorm : ∀ k, ‖γ k‖ = 1)
    (hpart : IsPartition (fun k ↦ projVec (γ k))) :
    IsWeaklyTrivialCCS (twoQubitLeftEvent b₁ b₂) (twoQubitRightEvent b₁ b₂)
        (fun k ↦ projVec (γ k)) ↔
      ∀ k, probDet b₁ b₂ (γ k) = 0 := by
  let A := twoQubitLeftEvent b₁ b₂; let B := twoQubitRightEvent b₁ b₂
  rw [isWeaklyTrivialCCS_projVec_iff_balanced hnorm hpart]
  refine forall_congr' fun k ↦ ?_
  rw [← jointAtom_00 A B, ← jointAtom_11 A B, ← jointAtom_01 A B, ← jointAtom_10 A B,
    jointAtom_twoQubitEvents, jointAtom_twoQubitEvents,
    jointAtom_twoQubitEvents, jointAtom_twoQubitEvents,
    inner_projVec_twoQubitBasis, inner_projVec_twoQubitBasis,
    inner_projVec_twoQubitBasis, inner_projVec_twoQubitBasis, probDet_def, ← sub_eq_zero]
  norm_cast

/-- Lemma 9(b): for any unit pure state vector `ψ`,
`Δ_ψ(A, B) = probDet b₁ b₂ ψ`. -/
theorem corrDelta_twoQubit_pureState (b₁ : OrthonormalBasis (Fin 2) ℂ H₁)
    (b₂ : OrthonormalBasis (Fin 2) ℂ H₂) {ψ : H₁ ⊗[ℂ] H₂} (hψ : ‖ψ‖ = 1) :
    corrDelta (pureState ψ) (twoQubitLeftEvent b₁ b₂) (twoQubitRightEvent b₁ b₂) =
      (probDet b₁ b₂ ψ : ℂ) := by
  let A := twoQubitLeftEvent b₁ b₂; let B := twoQubitRightEvent b₁ b₂
  rw [corrDelta_eq_balanced (isQuantumState_pureState hψ),
    ← jointAtom_00 A B, ← jointAtom_11 A B, ← jointAtom_01 A B, ← jointAtom_10 A B,
    jointAtom_twoQubitEvents, jointAtom_twoQubitEvents,
    jointAtom_twoQubitEvents, jointAtom_twoQubitEvents,
    pureState_apply, pureState_apply, pureState_apply, pureState_apply,
    inner_projVec_twoQubitBasis, inner_projVec_twoQubitBasis,
    inner_projVec_twoQubitBasis, inner_projVec_twoQubitBasis, probDet_def]
  push_cast; rfl

/-- Lemma 9(b) uncorrelatedness equivalence. -/
theorem not_isCorrelated_twoQubit_pureState_iff_probDet_eq_zero
    (b₁ : OrthonormalBasis (Fin 2) ℂ H₁) (b₂ : OrthonormalBasis (Fin 2) ℂ H₂)
    {ψ : H₁ ⊗[ℂ] H₂} (hψ : ‖ψ‖ = 1) :
    ¬ IsCorrelated (pureState ψ) (twoQubitLeftEvent b₁ b₂) (twoQubitRightEvent b₁ b₂) ↔
      probDet b₁ b₂ ψ = 0 := by
  rw [isCorrelated_iff_corrDelta_ne_zero, not_not, corrDelta_twoQubit_pureState b₁ b₂ hψ]
  norm_cast

end TwoQubitTheory

end Papers.arxiv_2411_05468
