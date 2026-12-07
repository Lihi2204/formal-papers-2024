module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v2), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.Perturbative
public import Papers.arxiv_2401_08550.SparseEmbeddings.Antiferro
public import Papers.arxiv_2401_08550.SparseEmbeddings.Band
public import Papers.arxiv_2401_08550.SparseEmbeddings.Circulant
public import Papers.arxiv_2401_08550.SparseEmbeddings.CirculantAntiferro
public import Papers.arxiv_2401_08550.SparseEmbeddings.OneHot

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Shifted Ground-Zero Penalties and Spectral-Gap Data for Sparse Embeddings

Provides zero-ground-energy shifted penalty Hamiltonians (`unaryHpenShift`, `antiferroHpenShift`,
`circUnaryHpenShift`, `circAntiferroHpenShift`) together with orthogonal-subspace Rayleigh spectral
gap bounds (`*_data`), and exact full-space / zero-dimension `IsEmbeddingWith` helper lemmas for
sparse-matrix Hamiltonian embeddings (`append:sparse_matrix`).

## Main declarations

- `Papers.«arxiv-2401.08550».diagonal_penalty_data_of_basisLift`,
  `unaryHpenShift`, `unaryHpenShift_data`, `antiferroHpenShift`, `antiferroHpenShift_data`,
  `circUnaryHpenShift`, `circUnaryHpenShift_data`,
  `circAntiferroHpenShift`, `circAntiferroHpenShift_data`,
  `oneHotHpenGround_data`.
- `Papers.«arxiv-2401.08550».isEmbeddingWith_of_basisLift_card_eq`,
  `isEmbeddingWith_of_basisLift_empty`.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-! ### 1. Shifted Ground-Zero Penalty Operators and Pauli Locality -/

/-- Shifted unary penalty `unaryHpen n + (n - 2) I` with ground-state energy `0` (`n ≥ 2`). -/
def unaryHpenShift (n : ℕ) : QubitOp (n - 1) :=
  if 2 ≤ n then unaryHpen n + (((n : ℝ) - 2 : ℝ) : ℂ) • 1 else 0

theorem unaryHpenShift_def (n : ℕ) :
    unaryHpenShift n = if 2 ≤ n then unaryHpen n + (((n : ℝ) - 2 : ℝ) : ℂ) • 1 else 0 := by
  unfold unaryHpenShift; rfl

theorem hasMaxPauliWeight_unaryHpenShift (n : ℕ) :
    HasMaxPauliWeight 2 (unaryHpenShift n) := by
  rw [unaryHpenShift_def]
  split_ifs
  · exact hasMaxPauliWeight_add (hasMaxPauliWeight_unaryHpen n)
      (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 2))
  · exact hasMaxPauliWeight_zero 2

/-- Shifted antiferromagnetic penalty `antiferroHpen n + (n - 2) I` with ground energy `0`
(`n ≥ 2`). -/
def antiferroHpenShift (n : ℕ) : QubitOp (n - 1) :=
  if 2 ≤ n then antiferroHpen n + (((n : ℝ) - 2 : ℝ) : ℂ) • 1 else 0

theorem antiferroHpenShift_def (n : ℕ) :
    antiferroHpenShift n =
      if 2 ≤ n then antiferroHpen n + (((n : ℝ) - 2 : ℝ) : ℂ) • 1 else 0 := by
  unfold antiferroHpenShift; rfl

theorem hasMaxPauliWeight_antiferroHpenShift (n : ℕ) :
    HasMaxPauliWeight 2 (antiferroHpenShift n) := by
  rw [antiferroHpenShift_def]
  split_ifs
  · exact hasMaxPauliWeight_add (hasMaxPauliWeight_antiferroHpen n)
      (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 2))
  · exact hasMaxPauliWeight_zero 2

/-- Shifted ground-zero circulant unary penalty (`m ≥ 3` has gap `4`; `m = 2` is zero). -/
def circUnaryHpenShift (m : ℕ) : QubitOp m :=
  if 3 ≤ m then circUnaryHpen m + (((m : ℝ) - 2 : ℝ) : ℂ) • 1 else 0

theorem circUnaryHpenShift_def (m : ℕ) :
    circUnaryHpenShift m = if 3 ≤ m then circUnaryHpen m + (((m : ℝ) - 2 : ℝ) : ℂ) • 1 else 0 := by
  unfold circUnaryHpenShift; rfl

theorem hasMaxPauliWeight_circUnaryHpenShift (m : ℕ) :
    HasMaxPauliWeight 2 (circUnaryHpenShift m) := by
  rw [circUnaryHpenShift_def]
  split_ifs
  · exact hasMaxPauliWeight_add (hasMaxPauliWeight_circUnaryHpen m)
      (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 2))
  · exact hasMaxPauliWeight_zero 2

/-- Shifted ground-zero circulant antiferromagnetic penalty (`m ≥ 3` has gap `4`; `m = 2` is zero).
-/
def circAntiferroHpenShift (m : ℕ) : QubitOp m :=
  if 3 ≤ m then circAntiferroHpen m + (((m : ℝ) - 2 : ℝ) : ℂ) • 1 else 0

theorem circAntiferroHpenShift_def (m : ℕ) :
    circAntiferroHpenShift m =
      if 3 ≤ m then circAntiferroHpen m + (((m : ℝ) - 2 : ℝ) : ℂ) • 1 else 0 := by
  unfold circAntiferroHpenShift; rfl

theorem hasMaxPauliWeight_circAntiferroHpenShift (m : ℕ) :
    HasMaxPauliWeight 2 (circAntiferroHpenShift m) := by
  rw [circAntiferroHpenShift_def]
  split_ifs
  · exact hasMaxPauliWeight_add (hasMaxPauliWeight_circAntiferroHpen m)
      (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one 2))
  · exact hasMaxPauliWeight_zero 2

/-! ### 2. Diagonal Penalty Spectral-Gap Builders -/

theorem diagonal_penalty_data_of_basisLift {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {code : ι → QubitBasis q} (hinj : Function.Injective code) {Hpen : QubitOp q}
    (hdiag : ∀ σ τ : QubitBasis q, σ ≠ τ → Hpen σ τ = 0)
    (hreal : ∀ σ : QubitBasis q, (Hpen σ σ).im = 0)
    (hzero : ∀ i : ι, Hpen (code i) (code i) = 0) {lam : ℝ}
    (hgap : ∀ σ : QubitBasis q, σ ∉ Set.range code → lam ≤ (Hpen σ σ).re) :
    let V := basisLift code
    Hpen.IsHermitian ∧ (V * Vᴴ) * Hpen = 0 ∧
      ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
        lam * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen y, y⟫_ℂ := by
  intro V; refine ⟨?_, ?_, fun y hy ↦ ?_⟩
  · ext σ τ; rw [Matrix.conjTranspose_apply, Complex.star_def]; by_cases hst : σ = τ
    · subst hst; exact Complex.conj_eq_iff_re.mpr (Complex.ext rfl (by simp [hreal σ]))
    · simp [hdiag τ σ (Ne.symm hst), hdiag σ τ hst]
  · ext σ τ; rw [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_eq_single τ
      (fun ρ _ hρ ↦ by simp [hdiag ρ τ hρ]) (fun h ↦ absurd (Finset.mem_univ _) h),
      basisLift_proj_apply hinj]
    split_ifs with hc <;> [rcases hc with ⟨rfl, i, hi⟩; simp]; rw [← hi, hzero i, mul_zero]
  · have hy_zero : ∀ i : ι, y (code i) = 0 := fun i ↦ by
      let u : EuclideanSpace ℂ ι := WithLp.toLp 2 (Pi.single i 1)
      have h0 := Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ u) hy
      have hVu : ∀ σ, (Matrix.toEuclideanLin (𝕜 := ℂ) V u) σ = if σ = code i then 1 else 0 :=
        fun σ ↦ by
          change (V *ᵥ u.ofLp) σ = _
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i (fun _ _ hk ↦ by
            simp [u, Pi.single_eq_of_ne hk]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [V, u]
      change ∑ σ : QubitBasis q, y σ * star ((Matrix.toEuclideanLin (𝕜 := ℂ) V u) σ) = 0 at h0
      rw [Finset.sum_eq_single (code i) (fun _ _ hσ ↦ by rw [hVu _]; simp [hσ])
        (fun h ↦ absurd (Finset.mem_univ _) h), hVu (code i)] at h0; simpa using h0
    have hvec : ∀ σ, (Hpen *ᵥ y.ofLp) σ = ((Hpen σ σ).re : ℂ) * y σ := fun σ ↦ by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single σ (fun _ _ hτ ↦ by
        simp [hdiag σ _ (Ne.symm hτ)]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact congrArg (· * y σ) (Complex.ext rfl (by simp [hreal σ]))
    rw [show RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen y, y⟫_ℂ =
        ∑ σ : QubitBasis q, (Hpen σ σ).re * ‖y σ‖ ^ 2 by
      rw [← inner_conj_symm, RCLike.conj_re, EuclideanSpace.inner_eq_star_dotProduct,
        Matrix.ofLp_toEuclideanCLM, dotProduct]
      simp_rw [hvec]; change (∑ σ, ((Hpen σ σ).re : ℂ) * y σ * star (y σ)).re = _
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [mul_assoc, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq], EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun σ _ ↦ (em (σ ∈ Set.range code)).elim
      (fun ⟨i, hi⟩ ↦ by subst hi; simp [hy_zero i])
      (fun hm ↦ mul_le_mul_of_nonneg_right (hgap σ hm) (sq_nonneg _))

lemma shifted_penalty_helper {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {code : ι → QubitBasis q} (hinj : Function.Injective code) {Hpen : QubitOp q} (c₀ lam : ℝ)
    (hdiag : ∀ σ τ : QubitBasis q, σ ≠ τ → Hpen σ τ = 0)
    (hgnd : ∀ i : ι, Hpen (code i) (code i) = (c₀ : ℂ))
    (hexc : ∀ σ ∉ Set.range code, c₀ + lam ≤ (Hpen σ σ).re ∧ (Hpen σ σ).im = 0) :
    let V := basisLift code; let H := Hpen + ((-c₀ : ℝ) : ℂ) • 1
    H.IsHermitian ∧ (V * Vᴴ) * H = 0 ∧
      ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
        lam * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) H y, y⟫_ℂ :=
  diagonal_penalty_data_of_basisLift hinj (fun σ τ h ↦ by simp [h, hdiag σ τ h])
    (fun σ ↦ (em (σ ∈ Set.range code)).elim (fun ⟨i, hi⟩ ↦ by simp [← hi, hgnd i])
      (fun hm ↦ by simp [(hexc σ hm).2])) (fun i ↦ by simp [hgnd i])
    (fun σ hσ ↦ by simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Complex.add_re, Complex.ofReal_re]; linarith [(hexc σ hσ).1])

theorem unaryHpenShift_data {n : ℕ} (hn : 2 ≤ n) :
    (unaryHpenShift n).IsHermitian ∧
    ((unaryIsometry n) * (unaryIsometry n)ᴴ) * unaryHpenShift n = 0 ∧
    ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) (unaryIsometry n)))ᗮ,
      4 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (unaryHpenShift n) y, y⟫_ℂ := by
  rw [show unaryHpenShift n = unaryHpen n + ((-(-(n - 2 : ℝ)) : ℝ) : ℂ) • 1 by
    simp [unaryHpenShift, hn], unaryIsometry_def]
  exact shifted_penalty_helper (unaryCode_injective n) (-(n - 2 : ℝ)) 4
    (fun σ τ h ↦ by rw [unaryHpen_apply hn]; simp [h]) (unaryHpen_ground_energy hn)
    (fun σ h ↦ unaryHpen_excited_energy_ge hn h)

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

theorem antiferroHpenShift_data {n : ℕ} (hn : 2 ≤ n) :
    (antiferroHpenShift n).IsHermitian ∧
    ((antiferroIsometry n) * (antiferroIsometry n)ᴴ) * antiferroHpenShift n = 0 ∧
    ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) (antiferroIsometry n)))ᗮ,
      4 * ‖y‖ ^ 2 ≤
        RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (antiferroHpenShift n) y, y⟫_ℂ := by
  rw [show antiferroHpenShift n = antiferroHpen n + ((-(-(n - 2 : ℝ)) : ℝ) : ℂ) • 1 by
    simp [antiferroHpenShift, hn], antiferroIsometry_def]
  refine shifted_penalty_helper (antiferroCode_injective n) (-(n - 2 : ℝ)) 4 (fun σ τ h ↦ ?_)
    (antiferroHpen_ground_energy hn) (fun σ h ↦ antiferroHpen_excited_energy_ge hn h)
  have hne : σ + antiferroMask n ≠ τ + antiferroMask n := fun eq ↦ h <| by
    have hm : antiferroMask n + antiferroMask n = 0 := funext fun i ↦ zmod2_add_self _
    simpa [add_assoc, hm] using congrArg (· + antiferroMask n) eq
  rw [antiferroHpen_apply_shift, unaryHpen_apply hn]; simp [hne]

theorem circUnaryHpenShift_data {m : ℕ} (hm : 3 ≤ m) :
    (circUnaryHpenShift m).IsHermitian ∧
    ((circUnaryIsometry m) * (circUnaryIsometry m)ᴴ) * circUnaryHpenShift m = 0 ∧
    ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) (circUnaryIsometry m)))ᗮ,
      4 * ‖y‖ ^ 2 ≤
        RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (circUnaryHpenShift m) y, y⟫_ℂ := by
  rw [show circUnaryHpenShift m = circUnaryHpen m + ((-(-(m - 2 : ℝ)) : ℝ) : ℂ) • 1 by
    rw [circUnaryHpenShift_def]; simp [hm], circUnaryIsometry_def]
  exact shifted_penalty_helper (circUnaryCode_injective m) (-(m - 2 : ℝ)) 4
    (fun σ τ h ↦ by rw [circUnaryHpen_apply (by omega)]; simp [h])
    (circUnaryHpen_ground_energy (by omega))
    (fun σ h ↦ circUnaryHpen_excited_energy_ge (by omega) h)

theorem circAntiferroHpenShift_data {m : ℕ} (hm : 3 ≤ m) :
    (circAntiferroHpenShift m).IsHermitian ∧
    ((circAntiferroIsometry m) * (circAntiferroIsometry m)ᴴ) * circAntiferroHpenShift m = 0 ∧
    ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) (circAntiferroIsometry m)))ᗮ,
      4 * ‖y‖ ^ 2 ≤
        RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (circAntiferroHpenShift m) y, y⟫_ℂ := by
  rw [show circAntiferroHpenShift m =
      circAntiferroHpen m + ((-(-(m - 2 : ℝ)) : ℝ) : ℂ) • 1 by
    rw [circAntiferroHpenShift_def]; simp [hm], circAntiferroIsometry_def]
  refine shifted_penalty_helper (circAntiferroCode_injective m) (-(m - 2 : ℝ)) 4 (fun σ τ h ↦ ?_)
    (circAntiferroHpen_ground_energy (by omega))
    (fun σ h ↦ circAntiferroHpen_excited_energy_ge (by omega) h)
  have hne : σ + circAntiferroMask m ≠ τ + circAntiferroMask m := fun eq ↦ h <| by
    have hm1 : circAntiferroMask m + circAntiferroMask m = 0 := funext fun i ↦ by
      simp only [Pi.add_apply, circAntiferroMask_apply, Pi.zero_apply]
      split_ifs <;> decide
    simpa [add_assoc, hm1] using congrArg (· + circAntiferroMask m) eq
  rw [circAntiferroHpen_apply_shift, circUnaryHpen_apply (by omega)]; simp [hne]

theorem oneHotHpenGround_data (n : ℕ) :
    (oneHotHpenGround n).IsHermitian ∧
    ((oneHotIsometry n) * (oneHotIsometry n)ᴴ) * oneHotHpenGround n = 0 ∧
    ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) (oneHotIsometry n)))ᗮ,
      1 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (oneHotHpenGround n) y, y⟫_ℂ := by
  rw [oneHotIsometry_def]
  exact diagonal_penalty_data_of_basisLift (oneHotCode_injective n)
    (fun σ τ h ↦ by rw [oneHotHpenGround_apply]; simp [h])
    (fun σ ↦ by rw [oneHotHpenGround_apply]; simp only [↓reduceIte, sq]; simp [Complex.mul_im])
    (oneHotHpenGround_gap_one n).1 (fun σ hσ ↦ ((oneHotHpenGround_gap_one n).2.1 σ hσ).1)

/-! ### 3. Full-Space and Empty-Index Exact Embedding Helpers -/

/-- When an injective `code : ι → QubitBasis q` spans all of `QubitBasis q`
(`Fintype.card ι = Fintype.card (QubitBasis q)`), `basisLift code` is unitary and any operator
compressing to `A` gives an exact `(q, 0, 0)`-embedding. -/
theorem isEmbeddingWith_of_basisLift_card_eq {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {code : ι → QubitBasis q} (hinj : Function.Injective code)
    (hcard : Fintype.card ι = Fintype.card (QubitBasis q)) {H : QubitOp q} {A : TargetOp ι}
    (hcomp : (basisLift code)ᴴ * H * basisLift code = A) :
    IsEmbeddingWith q 0 0 H A (basisLift code) 1 := by
  have hsurj : Function.Surjective code :=
    ((Fintype.bijective_iff_injective_and_card code).mpr ⟨hinj, hcard⟩).2
  have hP : basisLift code * (basisLift code)ᴴ = 1 := by
    ext σ τ
    rw [basisLift_proj_apply hinj, Matrix.one_apply]
    simp [Set.range_eq_univ.mpr hsurj]
  exact isEmbeddingWith_exact (isIsometry_basisLift hinj) (by
    rw [hP, isBlockDiag_def]; simp) hcomp

/-- When the target index type `ι` is empty (`IsEmpty ι`), any `q`-qubit operator is a trivial
exact `(q, 0, 0)`-embedding via `basisLift code`. -/
theorem isEmbeddingWith_of_basisLift_empty {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] (code : ι → QubitBasis q) (H : QubitOp q) (A : TargetOp ι) :
    IsEmbeddingWith q 0 0 H A (basisLift code) 1 := by
  have hP : basisLift code * (basisLift code)ᴴ = 0 := by
    ext σ τ; simp [Matrix.mul_apply]
  refine isEmbeddingWith_exact (isIsometry_basisLift fun i _ _ ↦ IsEmpty.elim ‹_› i) ?_ ?_
  · rw [hP, isBlockDiag_def]; simp
  · ext i; exact IsEmpty.elim ‹_› i

/-- Existential asymptotic perturbative embedding wrapper for `(g • Hpen + Q)`. -/
theorem pert_asymp_exists {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} (hV : IsIsometry V) {Q Hpen : QubitOp q}
    (hQ : Q.IsHermitian) (hHpen : Hpen.IsHermitian) (hPH : (V * Vᴴ) * Hpen = 0)
    {A : TargetOp ι} (hVA : Vᴴ * Q * V = A) {lam1 : ℝ} (hlam1 : 0 < lam1)
    (hSperp : ∀ y ∈ (LinearMap.range (Matrix.toEuclideanLin (𝕜 := ℂ) V))ᗮ,
      lam1 * ‖y‖ ^ 2 ≤ RCLike.re ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) Hpen y, y⟫_ℂ) :
    ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧ ε ≤ C₂ * ‖(1 - V * Vᴴ) * Q * (V * Vᴴ)‖ / g' ∧
        IsEmbeddingWith q η ε ((g' : ℂ) • Hpen + Q) A V U :=
  let ⟨h1, h2, h3, h4⟩ := perturbative_embedding_asymptotic_with hV hQ hHpen hPH hVA hlam1 hSperp
  ⟨_, _, _, h1, h2, h3, h4⟩

/-- Converts a zero-penalty exact `(q, 0, 0)`-embedding into an asymptotic `IsEmbeddingWith`
family with `g₀ = 1` and `C₁ = C₂ = 0`. -/
theorem pert_asymp_of_exact_zero_pen {q : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix (QubitBasis q) ι ℂ} {Q Hpen : QubitOp q} {A : TargetOp ι}
    (hHpen : Hpen = 0) (hEmb : IsEmbeddingWith q 0 0 Q A V 1) :
    ∃ g₀ C₁ C₂ : ℝ, 0 < g₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ g' : ℝ, g₀ ≤ g' →
      ∃ η ε U, η ≤ C₁ / g' ∧ ε ≤ C₂ * ‖(1 - V * Vᴴ) * Q * (V * Vᴴ)‖ / g' ∧
        IsEmbeddingWith q η ε ((g' : ℂ) • Hpen + Q) A V U := by
  refine ⟨1, 0, 0, zero_lt_one, le_rfl, le_rfl, fun g' _ ↦ ⟨0, 0, 1, by simp, by simp, ?_⟩⟩
  simpa [hHpen] using hEmb

end

end Papers.arxiv_2401_08550
