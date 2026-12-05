module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningchen Ying, Kwunlun Chu, Shingyu Leung,
   "A Constrained Least-Squares Ghost Sample Points (CLS-GSP) Method for Differential Operators
   on Point Clouds", arXiv:2407.06467, https://arxiv.org/abs/2407.06467. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06467.Witnesses

/-!
# Explicit Counterexamples for Section 3.2 Statement Discrepancies

This module constructs self-contained, compiling Lean counterexamples on genuine Euclidean
carriers (`EuclideanSpace ℝ (Fin 1)` and `EuclideanSpace ℝ (Fin 2)` with `iqProfile ∈ C^2[0, ∞)`
and `c₀ = 1`) demonstrating why the additional full-column-rank hypotheses on `[Ψ  P]` and the
preconditioned proof strategy in `WeightScaling.lean` and `Consistency.lean` are necessary:

1. **Unconditioned Lemma 3.2 (, lines 653–664)**: on a 1D configuration
   ($n = d = 1$, $k = 1$, $l = 1$) where **both** `clsPsiMatrix` ($1 \times 1$) and
   `clsSaddleMatrix` ($2 \times 2$) are invertible (full rank) for every $h \ne 0$, the Lagrange
   multiplier component satisfies `w_B(h) = (1 / 2) * h⁻¹ ^ 3`, so `‖w(h)‖` is not `O(h⁻²)` as
   $h \to 0^+$.
2. **Intermediate Pseudoinverse Bound in Lemma 3.2's Proof (lines 691–692, 709–720)**:
   `‖M(h)†‖` is not `O(1)` as $h \to 0^+$, both on the 1D system (where `‖M₁(h)⁻¹‖` grows as
   `Ω(h⁻²)`) and on the full-column-rank 2D witness `witnessSamples2D`, `witnessGhosts2D` (where
   `‖M₂(h)†‖` grows as `Ω(h⁻²)`).
3. **Unconditioned Theorem 3.1 (, lines 594–597)**: on a 1D quadratic
   configuration ($n = d = 1$, $k = 2$, $l = 2$) with $u(z) = z_1^2 \in C^\infty$,
   `Δ_CLS^(h) u(0) = 2 h^2 / (1 + h^2)` while `Δ u(0) = 2`, so `|Δ_CLS^(h) u(0) - Δ u(0)|` does
   not converge to `0` (and is not `O(h^(2 - 1))`) when `[Ψ  P]` lacks full column rank.

## Main declarations

* `erratumSample1D`, `erratumGhost1D`: 1D sample and ghost configurations (`x₁ = 1`, `xHat₁ = 1`).
* `erratum_lemma2_psi_injective`, `erratum_lemma2_saddle_injective`,
  `erratum_lemma2_unconditioned_false`: full rank of both `Ψ` and `M(h)` alongside
  `¬ ∃ C > 0, ∃ δ > 0, ...` for the `O(h⁻²)` weight bound.
* `erratum_lemma2_pinv_not_isBigO_one_1d`, `erratum_lemma2_pinv_not_isBigO_one_witness2d`:
  disproof of `‖M(h)†‖ = O(1)` on both the 1D system and the full-column-rank 2D witness.
* `erratum_thm1_unconditioned_false`: disproof of unconditioned `O(h^(k-1))` consistency when
  `[Ψ  P]` is rank-deficient.

## Source correspondence

`yinchuleu24_NoFormat.tex`:
*  (lines 653–664, 691–692, 709–720).
*  (lines 594–597).

## Formalization Notes

See `README.md#formalization-notes` for detailed documentation.
-/

public section

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2407_06467

section Section3Errata

/-- 1D sample point `x₀ = 1` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def erratumSample1D : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ !₂[1]

/-- 1D ghost point `xHat₀ = 1` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def erratumGhost1D : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ !₂[1]

private def erratumMono1D1 : NonconstMonomial 1 1 :=
  ⟨⟨![1], by decide⟩, by decide⟩

private lemma erratumMono1D1_unique (α : NonconstMonomial 1 1) : α = erratumMono1D1 := by
  ext j
  fin_cases j
  rcases α with ⟨⟨α, hdeg⟩, hne⟩
  have h1 : α 0 ≤ 1 := by simpa using hdeg
  have h0 : α 0 ≠ 0 := fun h ↦ hne (funext fun i ↦ by fin_cases i; exact h)
  dsimp [erratumMono1D1]
  omega

private lemma norm_sub_sq_fin_one (a b : ℝ) :
    ‖(!₂[a] : EuclideanSpace ℝ (Fin 1)) - !₂[b]‖ ^ 2 = (a - b) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fin_one (a : ℝ) :
    ‖(!₂[a] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = a ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs]

private lemma erratum_psi_eq (c₀ : ℝ) :
    clsPsiMatrix iqProfile c₀ erratumSample1D erratumGhost1D 0 0 = 1 - (1 + c₀)⁻¹ := by
  simp [clsPsiMatrix_apply, clsGspBasis_def, radialSqKernel_def, iqProfile_def,
    erratumSample1D, erratumGhost1D, norm_sq_fin_one]

/-- On `(erratumSample1D, erratumGhost1D)` with `iqProfile` and `c₀ = 1`, the $1 \times 1$ matrix
`Ψ` is invertible (full rank `1`). -/
theorem erratum_lemma2_psi_injective {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (clsPsiMatrix iqProfile (1 / h ^ 2)
      (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m)).mulVec := by
  rw [clsPsiMatrix_scaled iqProfile 1 hh erratumSample1D erratumGhost1D]
  intro v₁ v₂ hv
  have h0 := congrFun hv 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, erratum_psi_eq] at h0
  have hhalf : (1 - (1 + (1 : ℝ))⁻¹ : ℝ) = 1 / 2 := by norm_num
  rw [hhalf] at h0
  ext i; obtain rfl := Subsingleton.elim i 0; linarith

private noncomputable def erratumSaddle1DInv (h : ℝ) :
    Matrix (Fin 1 ⊕ NonconstMonomial 1 1) (Fin 1 ⊕ NonconstMonomial 1 1) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ (0 : ℝ))
    (Matrix.of fun _ _ ↦ h⁻¹)
    (Matrix.of fun _ _ ↦ h⁻¹)
    (Matrix.of fun _ _ ↦ -((1 / 2 : ℝ) * (h⁻¹) ^ 2))

private lemma erratumSaddle1D_mul_inv {h : ℝ} (hh : h ≠ 0) :
    clsSaddleMatrix iqProfile (1 / h ^ 2) 1
        (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m) *
      erratumSaddle1DInv h = 1 := by
  rw [clsSaddleMatrix_def, clsPsiMatrix_scaled iqProfile 1 hh erratumSample1D erratumGhost1D,
    erratumSaddle1DInv, Matrix.fromBlocks_multiply]
  ext a b
  rcases a with i | α <;> rcases b with j | β
  · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.of_apply, mul_zero, clsPolyMatrix_apply, zero_add]
    rw [Finset.sum_eq_single erratumMono1D1 (fun γ _ hne ↦ absurd (erratumMono1D1_unique γ) hne)
      (by simp)]
    simp [erratumSample1D, RadialBasis.euclideanMonomial_def, erratumMono1D1, mul_inv_cancel₀ hh]
  · obtain rfl := Subsingleton.elim i 0; obtain rfl := erratumMono1D1_unique β
    rw [Matrix.fromBlocks_apply₁₂, Matrix.one_apply_ne Sum.inl_ne_inr]
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, erratum_psi_eq,
      Matrix.of_apply, clsPolyMatrix_apply]
    rw [Finset.sum_eq_single erratumMono1D1 (fun γ _ hne ↦ absurd (erratumMono1D1_unique γ) hne)
      (by simp)]
    simp only [erratumSample1D, PiLp.smul_apply, smul_eq_mul, mul_one,
      RadialBasis.euclideanMonomial_def, erratumMono1D1, Fin.prod_univ_one,
      Matrix.cons_val_fin_one, pow_one]
    norm_num; field_simp [hh]; ring
  · obtain rfl := erratumMono1D1_unique α; obtain rfl := Subsingleton.elim j 0
    rw [Matrix.fromBlocks_apply₂₁, Matrix.one_apply_ne Sum.inr_ne_inl]
    simp [Matrix.add_apply, Matrix.mul_apply]
  · obtain rfl := erratumMono1D1_unique α; obtain rfl := erratumMono1D1_unique β
    rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.zero_apply, zero_mul, add_zero, clsPolyMatrix_apply]
    simp [erratumGhost1D, RadialBasis.euclideanMonomial_def, erratumMono1D1, mul_inv_cancel₀ hh]

private lemma erratumSaddle1D_inv_mul {h : ℝ} (hh : h ≠ 0) :
    erratumSaddle1DInv h *
      clsSaddleMatrix iqProfile (1 / h ^ 2) 1
        (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m) = 1 := by
  rw [clsSaddleMatrix_def, clsPsiMatrix_scaled iqProfile 1 hh erratumSample1D erratumGhost1D,
    erratumSaddle1DInv, Matrix.fromBlocks_multiply]
  ext a b
  rcases a with i | α <;> rcases b with j | β
  · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply_eq, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.of_apply, zero_mul, Matrix.transpose_apply, clsPolyMatrix_apply,
      zero_add]
    rw [Finset.sum_eq_single erratumMono1D1 (fun γ _ hne ↦ absurd (erratumMono1D1_unique γ) hne)
      (by simp)]
    simp [erratumGhost1D, RadialBasis.euclideanMonomial_def, erratumMono1D1, inv_mul_cancel₀ hh]
  · obtain rfl := Subsingleton.elim i 0; obtain rfl := erratumMono1D1_unique β
    rw [Matrix.fromBlocks_apply₁₂, Matrix.one_apply_ne Sum.inl_ne_inr]
    simp [Matrix.add_apply, Matrix.mul_apply]
  · obtain rfl := erratumMono1D1_unique α; obtain rfl := Subsingleton.elim j 0
    rw [Matrix.fromBlocks_apply₂₁, Matrix.one_apply_ne Sum.inr_ne_inl]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      erratum_psi_eq, Matrix.of_apply, clsPolyMatrix_apply]
    rw [Finset.sum_eq_single erratumMono1D1 (fun γ _ hne ↦ absurd (erratumMono1D1_unique γ) hne)
      (by simp)]
    simp only [erratumGhost1D, PiLp.smul_apply, smul_eq_mul, mul_one,
      RadialBasis.euclideanMonomial_def, erratumMono1D1, Fin.prod_univ_one,
      Matrix.cons_val_fin_one, pow_one]
    norm_num; field_simp [hh]; ring
  · obtain rfl := erratumMono1D1_unique α; obtain rfl := erratumMono1D1_unique β
    rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq]
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.zero_apply, mul_zero, add_zero, clsPolyMatrix_apply]
    simp [erratumSample1D, RadialBasis.euclideanMonomial_def, erratumMono1D1, inv_mul_cancel₀ hh]

/-- On `(erratumSample1D, erratumGhost1D)` with `iqProfile`, `c₀ = 1`, and `k = 1`, the $2 \times 2$
saddle-point matrix `clsSaddleMatrix` is invertible (full rank `2`) for every `h ≠ 0`. -/
theorem erratum_lemma2_saddle_injective {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (clsSaddleMatrix iqProfile (1 / h ^ 2) 1
      (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m)).mulVec := by
  refine Matrix.mulVec_injective_iff_isUnit.mpr ⟨⟨_, erratumSaddle1DInv h,
    erratumSaddle1D_mul_inv hh, erratumSaddle1D_inv_mul hh⟩, rfl⟩

private lemma erratum_laplacian_iqProfile_1d :
    Δ (clsGspBasis iqProfile 1 (erratumGhost1D 0)) 0 = 1 / 2 := by
  rw [laplacian_clsGspBasis_zero contDiffOn_iqProfile zero_le_one (erratumGhost1D 0)]
  have hnorm : ‖erratumGhost1D 0‖ ^ 2 = 1 := by simp [erratumGhost1D, norm_sq_fin_one]
  rw [hnorm, mul_one, mul_one, derivWithin_iqProfile zero_le_one,
    derivWithin_derivWithin_iqProfile zero_le_one]
  norm_num

private lemma erratum_saddle1D_isSymm (h : ℝ) :
    (clsSaddleMatrix iqProfile (1 / h ^ 2) 1
      (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m)).IsSymm := by
  ext a b
  rcases a with i | α <;> rcases b with j | β
  · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
    simp [clsSaddleMatrix_def]
  · obtain rfl := Subsingleton.elim i 0; obtain rfl := erratumMono1D1_unique β
    simp [clsSaddleMatrix_def, clsPolyMatrix_apply, erratumSample1D, erratumGhost1D]
  · obtain rfl := erratumMono1D1_unique α; obtain rfl := Subsingleton.elim j 0
    simp [clsSaddleMatrix_def, clsPolyMatrix_apply, erratumSample1D, erratumGhost1D]
  · obtain rfl := erratumMono1D1_unique α; obtain rfl := erratumMono1D1_unique β
    simp [clsSaddleMatrix_def]

private lemma erratum_saddle1D_pinv_eq {h : ℝ} (hh : h ≠ 0) :
    (clsSaddleMatrix iqProfile (1 / h ^ 2) 1
      (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m)).pinv =
      erratumSaddle1DInv h := by
  have hunit : IsUnit (clsSaddleMatrix iqProfile (1 / h ^ 2) 1
      (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m)) :=
    ⟨⟨_, erratumSaddle1DInv h, erratumSaddle1D_mul_inv hh, erratumSaddle1D_inv_mul hh⟩, rfl⟩
  rw [Matrix.IsUnit.pinv_eq_inv hunit]
  exact Matrix.inv_eq_right_inv (erratumSaddle1D_mul_inv hh)

private lemma erratum_weightsB_1d_eq {h : ℝ} (hh : h ≠ 0) :
    clsLaplacianWeights iqProfile (1 / h ^ 2) 1
        (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m)
        (Sum.inr erratumMono1D1) =
      (1 / 2 : ℝ) * (h⁻¹) ^ 3 := by
  rw [clsLaplacianWeights_def, clsOperatorWeights_def, (erratum_saddle1D_isSymm h).eq,
    erratum_saddle1D_pinv_eq hh]
  have hLψ : Δ (clsGspBasis iqProfile (1 / h ^ 2) (h • erratumGhost1D 0)) 0 =
      (h⁻¹) ^ 2 * (1 / 2 : ℝ) := by
    rw [laplacian_clsGspBasis_zero_scaled contDiffOn_iqProfile zero_le_one hh (erratumGhost1D 0),
      erratum_laplacian_iqProfile_1d]
  have hLP : Δ (RadialBasis.euclideanMonomial 1 erratumMono1D1.1.1) 0 = 0 :=
    RadialBasis.laplacian_euclideanMonomial_zero (d := 1) (α := erratumMono1D1.1.1) (by decide)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
    erratumSaddle1DInv, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, hLψ]
  rw [Finset.sum_eq_single erratumMono1D1 (fun β _ hne ↦ absurd (erratumMono1D1_unique β) hne)
    (by simp), hLP, mul_zero, add_zero]
  ring

/-- **Counterexample 1 (Unconditioned Lemma 3.2, , lines 653–664)**:
Even when `f = iqProfile ∈ C^2[0, ∞)`, `0 ≤ c₀`, and **both** `Ψ` ($1 \times 1$) and `M(h)`
($2 \times 2$) have full rank for every `h ≠ 0`, the full weight vector `w(h)` fails to be
`O(h⁻²)` when `[Ψ  P]` lacks full column rank (`|w_B(h)| = (1 / 2) * h⁻³`). -/
theorem erratum_lemma2_unconditioned_false :
    ¬ (∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      ∀ s : Fin 1 ⊕ NonconstMonomial 1 1,
        |clsLaplacianWeights iqProfile (1 / h ^ 2) 1
          (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m) s| ≤
          C * (h⁻¹) ^ 2) := by
  rintro ⟨C, hC_pos, δ, hδ_pos, hbound⟩
  let h : ℝ := min (δ / 2) (1 / (4 * C))
  have hh_pos : 0 < h := lt_min (half_pos hδ_pos) (by positivity)
  have hh_lt_δ : h < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hh_le_inv : h ≤ 1 / (4 * C) := min_le_right _ _
  have hwB := hbound h ⟨hh_pos, hh_lt_δ⟩ (Sum.inr erratumMono1D1)
  rw [erratum_weightsB_1d_eq hh_pos.ne', abs_of_pos (by positivity)] at hwB
  have h1 : (1 / 2 : ℝ) * h⁻¹ ≤ C := by
    have hmul := mul_le_mul_of_nonneg_right hwB (sq_nonneg h)
    have hpow1 : (1 / 2 : ℝ) * (h⁻¹) ^ 3 * h ^ 2 = (1 / 2 : ℝ) * h⁻¹ := by
      field_simp [hh_pos.ne']
    have hpow2 : C * (h⁻¹) ^ 2 * h ^ 2 = C := by
      field_simp [hh_pos.ne']
    linarith
  have h2 : 4 * C ≤ h⁻¹ :=
    (le_inv_comm₀ (by positivity) hh_pos).mpr (by simpa [one_div] using hh_le_inv)
  linarith

/-- **Counterexample 2a (Intermediate Pseudoinverse Claim in Lemma 3.2, lines 691–692, 709–720)**:
On the 1D system above, `‖M(h)†‖` is not `O(1)` as `h → 0⁺` because the `(inr α, inr α)` entry
of `M(h)†` equals `-(1 / 2) * h⁻²`. -/
theorem erratum_lemma2_pinv_not_isBigO_one_1d :
    ¬ (∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      ∀ a b : Fin 1 ⊕ NonconstMonomial 1 1,
        |(clsSaddleMatrix iqProfile (1 / h ^ 2) 1
          (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m)).pinv a b| ≤ C) := by
  rintro ⟨C, hC_pos, δ, hδ_pos, hbound⟩
  let h : ℝ := min (δ / 2) (1 / Real.sqrt (4 * C))
  have hh_pos : 0 < h := lt_min (half_pos hδ_pos) (by positivity)
  have hh_lt_δ : h < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hsub := hbound h ⟨hh_pos, hh_lt_δ⟩ (Sum.inr erratumMono1D1) (Sum.inr erratumMono1D1)
  rw [erratum_saddle1D_pinv_eq hh_pos.ne'] at hsub
  simp only [erratumSaddle1DInv, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, abs_neg] at hsub
  rw [abs_of_pos (by positivity)] at hsub
  have hsq : h ^ 2 ≤ 1 / (4 * C) := by
    have hle : h ≤ 1 / Real.sqrt (4 * C) := min_le_right _ _
    have hpow := pow_le_pow_left₀ hh_pos.le hle 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hpow
  have hinv : 4 * C ≤ (h⁻¹) ^ 2 := by
    rw [inv_pow, le_inv_comm₀ (by positivity) (sq_pos_of_pos hh_pos), ← one_div]
    exact hsq
  linarith

/-- **Counterexample 2b (Intermediate Pseudoinverse Claim on the Full-Column-Rank 2D Witness)**:
Even when `[Ψ  P]` has full column rank (as on `witnessSamples2D`, `witnessGhosts2D`), `‖M(h)†‖`
is not `O(1)` as `h → 0⁺` because `M(h)† * M(h) = 1` while the polynomial columns of `M(h)`
scale as `O(h²)`, forcing `‖M(h)†‖ = Ω(h⁻²)`. -/
theorem erratum_lemma2_pinv_not_isBigO_one_witness2d :
    ¬ (∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      ∀ (a : Fin 2 ⊕ NonconstMonomial 2 2) (b : Fin 7 ⊕ NonconstMonomial 2 2),
        |(clsSaddleMatrix iqProfile (1 / h ^ 2) 2
          (fun i ↦ h • witnessSamples2D i) (fun m ↦ h • witnessGhosts2D m)).pinv a b| ≤ C) := by
  rintro ⟨C, hC_pos, δ, hδ_pos, hbound⟩
  let α : NonconstMonomial 2 2 := witnessMonomialList 2
  let h : ℝ := min (δ / 2) (1 / Real.sqrt (56 * C))
  have hh_pos : 0 < h := lt_min (half_pos hδ_pos) (by positivity)
  have hh_lt_δ : h < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  let Mh := clsSaddleMatrix iqProfile (1 / h ^ 2) 2
    (fun i ↦ h • witnessSamples2D i) (fun m ↦ h • witnessGhosts2D m)
  have hMh_inj : Function.Injective Mh.mulVec :=
    injective_mulVec_scaledSaddle injective_mulVec_witnessB hh_pos.ne'
  let eα : Fin 2 ⊕ NonconstMonomial 2 2 → ℝ := Pi.single (Sum.inr α) 1
  have hpinv_e : Mh.pinv *ᵥ (Mh *ᵥ eα) = eα := mulVec_pinv_eq_of_injective hMh_inj rfl
  have hMh_e : Mh *ᵥ eα = Sum.elim (fun i ↦ Mh (Sum.inl i) (Sum.inr α)) 0 := by
    ext s
    rcases s with i | β
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, eα]
      rw [Finset.sum_eq_zero (fun m _ ↦ by simp), zero_add,
        Finset.sum_eq_single α
          (fun γ _ hne ↦ by simp [Pi.single_eq_of_ne (fun h ↦ hne (Sum.inr.inj h))])
          (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
    · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inr, Pi.zero_apply, eα]
      rw [Finset.sum_eq_zero (fun m _ ↦ by simp), zero_add,
        Finset.sum_eq_zero (fun γ _ ↦ by simp [Mh, clsSaddleMatrix_def])]
  have h1' : (∑ i : Fin 7, Mh.pinv (Sum.inr α) (Sum.inl i) * Mh (Sum.inl i) (Sum.inr α)) = 1 := by
    have h1 := congrFun hpinv_e (Sum.inr α)
    rw [hMh_e] at h1
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, eα] using h1
  have hdeg : ∑ j : Fin 2, α.1.1 j = 2 := by
    simp [α, witnessMonomialList_two_val, Fin.sum_univ_two]
  have hcol : ∀ i : Fin 7, |Mh (Sum.inl i) (Sum.inr α)| ≤ 4 * h ^ 2 := fun i ↦ by
    simp only [Mh, clsSaddleMatrix_def, Matrix.fromBlocks_apply₁₂,
      clsPolyMatrix_scaled h witnessSamples2D i α, hdeg]
    have hi : |clsPolyMatrix 2 2 witnessSamples2D i α| ≤ 4 := by
      rw [clsPolyMatrix_apply, witnessMonomialList_two_val, witnessSamples2D_def,
        RadialBasis.euclideanMonomial_def]
      fin_cases i <;> simp; norm_num
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hh_pos), mul_comm]
    exact mul_le_mul_of_nonneg_right hi (sq_nonneg h)
  have hsum_le : (1 : ℝ) ≤ 28 * C * h ^ 2 := by
    calc (1 : ℝ) = |∑ i : Fin 7, Mh.pinv (Sum.inr α) (Sum.inl i) * Mh (Sum.inl i) (Sum.inr α)| := by
          rw [h1', abs_one]
      _ ≤ ∑ i : Fin 7, |Mh.pinv (Sum.inr α) (Sum.inl i) * Mh (Sum.inl i) (Sum.inr α)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 7, C * (4 * h ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hbound h ⟨hh_pos, hh_lt_δ⟩ (Sum.inr α) (Sum.inl i)) (hcol i)
            (abs_nonneg _) hC_pos.le
      _ = 28 * C * h ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  have hsq : h ^ 2 ≤ 1 / (56 * C) := by
    have hle : h ≤ 1 / Real.sqrt (56 * C) := min_le_right _ _
    have hpow := pow_le_pow_left₀ hh_pos.le hle 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hpow
  have hle_half : 28 * C * h ^ 2 ≤ 1 / 2 := by
    calc 28 * C * h ^ 2 ≤ 28 * C * (1 / (56 * C)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 / 2 := by
          field_simp [hC_pos.ne']
          norm_num
  linarith

private def erratumMono1D2_1 : NonconstMonomial 1 2 :=
  ⟨⟨![1], by decide⟩, by decide⟩

private def erratumMono1D2_2 : NonconstMonomial 1 2 :=
  ⟨⟨![2], by decide⟩, by decide⟩

private lemma erratumMono1D2_cases (α : NonconstMonomial 1 2) :
    α = erratumMono1D2_1 ∨ α = erratumMono1D2_2 := by
  rcases α with ⟨⟨α, hdeg⟩, hne⟩
  have hle : α 0 ≤ 2 := by simpa using hdeg
  have h0 : α 0 ≠ 0 := fun h ↦ hne (funext fun i ↦ by fin_cases i; exact h)
  have h12 : α 0 = 1 ∨ α 0 = 2 := by omega
  rcases h12 with h1 | h2
  · left; ext j; fin_cases j; exact h1
  · right; ext j; fin_cases j; exact h2

private lemma erratumMono1D2_ne : erratumMono1D2_1 ≠ erratumMono1D2_2 := by
  intro h
  have h0 := congrFun (congrArg Subtype.val (congrArg Subtype.val h)) 0
  simp [erratumMono1D2_1, erratumMono1D2_2] at h0

private noncomputable def erratumSaddle1D2 (h : ℝ) :
    Matrix (Fin 1 ⊕ NonconstMonomial 1 2) (Fin 1 ⊕ NonconstMonomial 1 2) ℝ :=
  clsSaddleMatrix iqProfile (1 / h ^ 2) 2
    (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m)

private lemma erratumSaddle1D2_isSymm (h : ℝ) : (erratumSaddle1D2 h).IsSymm := by
  ext a b
  rcases a with i | α <;> rcases b with j | β
  · fin_cases i; fin_cases j; simp [erratumSaddle1D2, clsSaddleMatrix_def]
  · fin_cases i
    rcases erratumMono1D2_cases β with rfl | rfl <;>
      simp [erratumSaddle1D2, clsSaddleMatrix_def, clsPolyMatrix_apply,
        erratumSample1D, erratumGhost1D]
  · fin_cases j
    rcases erratumMono1D2_cases α with rfl | rfl <;>
      simp [erratumSaddle1D2, clsSaddleMatrix_def, clsPolyMatrix_apply,
        erratumSample1D, erratumGhost1D]
  · rcases erratumMono1D2_cases α with rfl | rfl <;>
      rcases erratumMono1D2_cases β with rfl | rfl <;>
      simp [erratumSaddle1D2, clsSaddleMatrix_def]

private noncomputable def erratumSaddle1D2Pinv (h : ℝ) :
    Matrix (Fin 1 ⊕ NonconstMonomial 1 2) (Fin 1 ⊕ NonconstMonomial 1 2) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ ↦ (0 : ℝ))
    (Matrix.of fun _ β ↦ (if β = erratumMono1D2_1 then 1 else h) / (h * (1 + h ^ 2)))
    (Matrix.of fun α _ ↦ (if α = erratumMono1D2_1 then 1 else h) / (h * (1 + h ^ 2)))
    (Matrix.of fun α β ↦
      -((if α = erratumMono1D2_1 then (1 : ℝ) else h) *
        (if β = erratumMono1D2_1 then (1 : ℝ) else h)) / (2 * h ^ 2 * (1 + h ^ 2) ^ 2))

private lemma erratumSaddle1D2_entry_inl_inl {h : ℝ} (hh : h ≠ 0) :
    erratumSaddle1D2 h (Sum.inl 0) (Sum.inl 0) = 1 / 2 := by
  simp only [erratumSaddle1D2, clsSaddleMatrix_def, Matrix.fromBlocks_apply₁₁,
    clsPsiMatrix_scaled iqProfile 1 hh erratumSample1D erratumGhost1D, erratum_psi_eq]
  norm_num

private lemma erratumSaddle1D2_entry_inl_inr (h : ℝ) (β : NonconstMonomial 1 2) :
    erratumSaddle1D2 h (Sum.inl 0) (Sum.inr β) =
      h * (if β = erratumMono1D2_1 then 1 else h) := by
  rw [erratumSaddle1D2, clsSaddleMatrix_def, Matrix.fromBlocks_apply₁₂,
    clsPolyMatrix_scaled h erratumSample1D 0 β, clsPolyMatrix_apply]
  rcases erratumMono1D2_cases β with rfl | rfl
  · simp only [↓reduceIte]
    simp [erratumMono1D2_1, erratumSample1D, RadialBasis.euclideanMonomial_def]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h erratumMono1D2_ne.symm]
    simp [erratumMono1D2_2, erratumSample1D, RadialBasis.euclideanMonomial_def, sq]

private lemma erratumSaddle1D2_entry_inr_inl (h : ℝ) (α : NonconstMonomial 1 2) :
    erratumSaddle1D2 h (Sum.inr α) (Sum.inl 0) =
      h * (if α = erratumMono1D2_1 then 1 else h) :=
  ((erratumSaddle1D2_isSymm h).apply (Sum.inr α) (Sum.inl 0)).symm.trans
    (erratumSaddle1D2_entry_inl_inr h α)

private lemma erratumSaddle1D2_entry_inr_inr (h : ℝ) (α β : NonconstMonomial 1 2) :
    erratumSaddle1D2 h (Sum.inr α) (Sum.inr β) = 0 := by
  simp [erratumSaddle1D2, clsSaddleMatrix_def]

private lemma erratumSumV_eq (h : ℝ) :
    (∑ γ : NonconstMonomial 1 2,
      (if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
        (if γ = erratumMono1D2_1 then (1 : ℝ) else h)) = 1 + h ^ 2 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ erratumMono1D2_1)]
  have herase : Finset.univ.erase erratumMono1D2_1 = {erratumMono1D2_2} := by
    ext γ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
    rcases erratumMono1D2_cases γ with rfl | rfl
    · simp [erratumMono1D2_ne]
    · simp [erratumMono1D2_ne.symm]
  rw [herase, Finset.sum_singleton]
  simp only [ite_true, erratumMono1D2_ne.symm, ite_false]
  ring

private lemma erratumSaddle1D2_mul_pinv {h : ℝ} (hh : h ≠ 0) (a b : Fin 1 ⊕ NonconstMonomial 1 2) :
    (erratumSaddle1D2 h * erratumSaddle1D2Pinv h) a b =
      match a, b with
      | Sum.inl _, Sum.inl _ => 1
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr α, Sum.inr β =>
        ((if α = erratumMono1D2_1 then (1 : ℝ) else h) *
          (if β = erratumMono1D2_1 then (1 : ℝ) else h)) / (1 + h ^ 2) := by
  have hden1 : h * (1 + h ^ 2) ≠ 0 := mul_ne_zero hh (by positivity)
  have hden2 : 2 * h ^ 2 * (1 + h ^ 2) ^ 2 ≠ 0 := by positivity
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
  rcases a with i | α <;> rcases b with j | β
  · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
    simp only [erratumSaddle1D2Pinv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁,
      Matrix.of_apply, mul_zero, zero_add]
    have hsum : (∑ γ : NonconstMonomial 1 2,
        erratumSaddle1D2 h (Sum.inl 0) (Sum.inr γ) *
          ((if γ = erratumMono1D2_1 then (1 : ℝ) else h) / (h * (1 + h ^ 2)))) =
        (∑ γ : NonconstMonomial 1 2,
          (if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
            (if γ = erratumMono1D2_1 then (1 : ℝ) else h)) / (1 + h ^ 2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [erratumSaddle1D2_entry_inl_inr h γ]
      field_simp [hden1]
    rw [hsum, erratumSumV_eq, div_self (by positivity)]
  · obtain rfl := Subsingleton.elim i 0
    simp only [erratumSaddle1D2Pinv, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply]
    have hsum : (∑ γ : NonconstMonomial 1 2,
        erratumSaddle1D2 h (Sum.inl 0) (Sum.inr γ) *
          (-((if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
            (if β = erratumMono1D2_1 then (1 : ℝ) else h)) /
            (2 * h ^ 2 * (1 + h ^ 2) ^ 2))) =
        -((if β = erratumMono1D2_1 then (1 : ℝ) else h) *
          (∑ γ : NonconstMonomial 1 2,
            (if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
              (if γ = erratumMono1D2_1 then (1 : ℝ) else h))) /
          (2 * h * (1 + h ^ 2) ^ 2) := by
      calc (∑ γ : NonconstMonomial 1 2,
            erratumSaddle1D2 h (Sum.inl 0) (Sum.inr γ) *
              (-((if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
                (if β = erratumMono1D2_1 then (1 : ℝ) else h)) /
                (2 * h ^ 2 * (1 + h ^ 2) ^ 2)))
          = ∑ γ : NonconstMonomial 1 2,
              (-((if β = erratumMono1D2_1 then (1 : ℝ) else h) *
                ((if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
                  (if γ = erratumMono1D2_1 then (1 : ℝ) else h)))) /
                (2 * h * (1 + h ^ 2) ^ 2) := by
            refine Finset.sum_congr rfl fun γ _ ↦ ?_
            rw [erratumSaddle1D2_entry_inl_inr h γ]
            field_simp [hden2]
        _ = -((if β = erratumMono1D2_1 then (1 : ℝ) else h) *
              (∑ γ : NonconstMonomial 1 2,
                (if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
                  (if γ = erratumMono1D2_1 then (1 : ℝ) else h))) /
              (2 * h * (1 + h ^ 2) ^ 2) := by
            rw [← Finset.sum_div, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [erratumSaddle1D2_entry_inl_inl hh, hsum, erratumSumV_eq]
    field_simp [hden1, hden2]
    ring
  · obtain rfl := Subsingleton.elim j 0
    simp [erratumSaddle1D2_entry_inr_inr, erratumSaddle1D2Pinv]
  · simp only [erratumSaddle1D2_entry_inr_inr, zero_mul, Finset.sum_const_zero, add_zero]
    rw [erratumSaddle1D2_entry_inr_inl h α]
    simp only [erratumSaddle1D2Pinv, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    field_simp [hden1]

private lemma erratumSaddle1D2_pinv_eq {h : ℝ} (hh : h ≠ 0) :
    (erratumSaddle1D2 h).pinv = erratumSaddle1D2Pinv h := by
  have hden1 : h * (1 + h ^ 2) ≠ 0 := mul_ne_zero hh (by positivity)
  have hMG := erratumSaddle1D2_mul_pinv hh
  have hGsym : (erratumSaddle1D2Pinv h).IsSymm := by
    ext a b
    rcases a with i | α <;> rcases b with j | β
    · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
      simp [erratumSaddle1D2Pinv]
    · obtain rfl := Subsingleton.elim i 0; simp [erratumSaddle1D2Pinv]
    · obtain rfl := Subsingleton.elim j 0; simp [erratumSaddle1D2Pinv]
    · simp only [erratumSaddle1D2Pinv, Matrix.transpose_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply]
      ring
  have hGM : erratumSaddle1D2Pinv h * erratumSaddle1D2 h =
      erratumSaddle1D2 h * erratumSaddle1D2Pinv h := by
    have hT : erratumSaddle1D2Pinv h * erratumSaddle1D2 h =
        (erratumSaddle1D2 h * erratumSaddle1D2Pinv h)ᵀ := by
      rw [Matrix.transpose_mul, hGsym.eq, (erratumSaddle1D2_isSymm h).eq]
    rw [hT]
    ext a b
    rcases a with i | α <;> rcases b with j | β
    · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
      simp only [Matrix.transpose_apply, hMG]
    · obtain rfl := Subsingleton.elim i 0
      simp only [Matrix.transpose_apply, hMG]
    · obtain rfl := Subsingleton.elim j 0
      simp only [Matrix.transpose_apply, hMG]
    · simp only [Matrix.transpose_apply, hMG]
      ring
  refine (Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩).symm
  · ext a b
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
    rcases a with i | α <;> rcases b with j | β
    · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
      have h0 : (∑ γ : NonconstMonomial 1 2,
          (erratumSaddle1D2 h * erratumSaddle1D2Pinv h) (Sum.inl 0) (Sum.inr γ) *
            erratumSaddle1D2 h (Sum.inr γ) (Sum.inl 0)) = 0 :=
        Finset.sum_eq_zero fun γ _ ↦ by simp [hMG]
      rw [h0, add_zero, hMG (Sum.inl 0) (Sum.inl 0), one_mul]
    · obtain rfl := Subsingleton.elim i 0
      have h0 : (∑ γ : NonconstMonomial 1 2,
          (erratumSaddle1D2 h * erratumSaddle1D2Pinv h) (Sum.inl 0) (Sum.inr γ) *
            erratumSaddle1D2 h (Sum.inr γ) (Sum.inr β)) = 0 :=
        Finset.sum_eq_zero fun γ _ ↦ by simp [hMG]
      rw [h0, add_zero, hMG (Sum.inl 0) (Sum.inl 0), one_mul]
    · obtain rfl := Subsingleton.elim j 0
      have hsum : (∑ γ : NonconstMonomial 1 2,
          (erratumSaddle1D2 h * erratumSaddle1D2Pinv h) (Sum.inr α) (Sum.inr γ) *
            erratumSaddle1D2 h (Sum.inr γ) (Sum.inl 0)) =
          (h * (if α = erratumMono1D2_1 then 1 else h)) *
            ((∑ γ : NonconstMonomial 1 2,
              (if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
                (if γ = erratumMono1D2_1 then (1 : ℝ) else h)) / (1 + h ^ 2)) := by
        calc (∑ γ : NonconstMonomial 1 2,
              (erratumSaddle1D2 h * erratumSaddle1D2Pinv h) (Sum.inr α) (Sum.inr γ) *
                erratumSaddle1D2 h (Sum.inr γ) (Sum.inl 0))
            = ∑ γ : NonconstMonomial 1 2,
                ((h * (if α = erratumMono1D2_1 then 1 else h)) *
                  ((if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
                    (if γ = erratumMono1D2_1 then (1 : ℝ) else h))) / (1 + h ^ 2) := by
              refine Finset.sum_congr rfl fun γ _ ↦ ?_
              rw [hMG (Sum.inr α) (Sum.inr γ), erratumSaddle1D2_entry_inr_inl h γ]
              ring
          _ = (h * (if α = erratumMono1D2_1 then 1 else h)) *
                ((∑ γ : NonconstMonomial 1 2,
                  (if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
                    (if γ = erratumMono1D2_1 then (1 : ℝ) else h)) / (1 + h ^ 2)) := by
              rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
      rw [hMG (Sum.inr α) (Sum.inl 0), zero_mul, zero_add, hsum, erratumSumV_eq,
        div_self (by positivity), mul_one, erratumSaddle1D2_entry_inr_inl h α]
    · simp [hMG, erratumSaddle1D2_entry_inr_inr]
  · rw [hGM]
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
    rcases a with i | α <;> rcases b with j | β
    · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
      have h0 : (∑ γ : NonconstMonomial 1 2,
          (erratumSaddle1D2 h * erratumSaddle1D2Pinv h) (Sum.inl 0) (Sum.inr γ) *
            erratumSaddle1D2Pinv h (Sum.inr γ) (Sum.inl 0)) = 0 :=
        Finset.sum_eq_zero fun γ _ ↦ by simp [hMG]
      rw [h0, add_zero, hMG (Sum.inl 0) (Sum.inl 0), one_mul]
    · obtain rfl := Subsingleton.elim i 0
      have hsum : (∑ γ : NonconstMonomial 1 2,
          (erratumSaddle1D2 h * erratumSaddle1D2Pinv h) (Sum.inl 0) (Sum.inr γ) *
            erratumSaddle1D2Pinv h (Sum.inr γ) (Sum.inr β)) = 0 :=
        Finset.sum_eq_zero fun γ _ ↦ by simp [hMG]
      rw [hsum, add_zero, hMG (Sum.inl 0) (Sum.inl 0), one_mul]
    · obtain rfl := Subsingleton.elim j 0
      have hsum : (∑ γ : NonconstMonomial 1 2,
          (erratumSaddle1D2 h * erratumSaddle1D2Pinv h) (Sum.inr α) (Sum.inr γ) *
            erratumSaddle1D2Pinv h (Sum.inr γ) (Sum.inl 0)) =
          ((if α = erratumMono1D2_1 then (1 : ℝ) else h) / (h * (1 + h ^ 2))) *
            ((∑ γ : NonconstMonomial 1 2,
              (if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
                (if γ = erratumMono1D2_1 then (1 : ℝ) else h)) / (1 + h ^ 2)) := by
        calc (∑ γ : NonconstMonomial 1 2,
              (erratumSaddle1D2 h * erratumSaddle1D2Pinv h) (Sum.inr α) (Sum.inr γ) *
                erratumSaddle1D2Pinv h (Sum.inr γ) (Sum.inl 0))
            = ∑ γ : NonconstMonomial 1 2,
                (((if α = erratumMono1D2_1 then (1 : ℝ) else h) / (h * (1 + h ^ 2))) *
                  ((if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
                    (if γ = erratumMono1D2_1 then (1 : ℝ) else h))) / (1 + h ^ 2) := by
              refine Finset.sum_congr rfl fun γ _ ↦ ?_
              rw [hMG (Sum.inr α) (Sum.inr γ)]
              simp only [erratumSaddle1D2Pinv, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
              ring
          _ = ((if α = erratumMono1D2_1 then (1 : ℝ) else h) / (h * (1 + h ^ 2))) *
                ((∑ γ : NonconstMonomial 1 2,
                  (if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
                    (if γ = erratumMono1D2_1 then (1 : ℝ) else h)) / (1 + h ^ 2)) := by
              rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
      rw [hMG (Sum.inr α) (Sum.inl 0), zero_mul, zero_add, hsum, erratumSumV_eq,
        div_self (by positivity), mul_one]
      simp [erratumSaddle1D2Pinv]
    · have hsum : (∑ γ : NonconstMonomial 1 2,
          (erratumSaddle1D2 h * erratumSaddle1D2Pinv h) (Sum.inr α) (Sum.inr γ) *
            erratumSaddle1D2Pinv h (Sum.inr γ) (Sum.inr β)) =
          erratumSaddle1D2Pinv h (Sum.inr α) (Sum.inr β) *
            ((∑ γ : NonconstMonomial 1 2,
              (if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
                (if γ = erratumMono1D2_1 then (1 : ℝ) else h)) / (1 + h ^ 2)) := by
        calc (∑ γ : NonconstMonomial 1 2,
              (erratumSaddle1D2 h * erratumSaddle1D2Pinv h) (Sum.inr α) (Sum.inr γ) *
                erratumSaddle1D2Pinv h (Sum.inr γ) (Sum.inr β))
            = ∑ γ : NonconstMonomial 1 2,
                (erratumSaddle1D2Pinv h (Sum.inr α) (Sum.inr β) *
                  ((if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
                    (if γ = erratumMono1D2_1 then (1 : ℝ) else h))) / (1 + h ^ 2) := by
              refine Finset.sum_congr rfl fun γ _ ↦ ?_
              rw [hMG (Sum.inr α) (Sum.inr γ)]
              simp only [erratumSaddle1D2Pinv, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
              ring
          _ = erratumSaddle1D2Pinv h (Sum.inr α) (Sum.inr β) *
                ((∑ γ : NonconstMonomial 1 2,
                  (if γ = erratumMono1D2_1 then (1 : ℝ) else h) *
                    (if γ = erratumMono1D2_1 then (1 : ℝ) else h)) / (1 + h ^ 2)) := by
              rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
      rw [hMG (Sum.inr α) (Sum.inl 0), zero_mul, zero_add, hsum, erratumSumV_eq,
        div_self (by positivity), mul_one]
  · ext a b
    rcases a with i | α <;> rcases b with j | β
    · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
      simp only [Matrix.conjTranspose_apply, star_trivial, hMG]
    · obtain rfl := Subsingleton.elim i 0
      simp only [Matrix.conjTranspose_apply, star_trivial, hMG]
    · obtain rfl := Subsingleton.elim j 0
      simp only [Matrix.conjTranspose_apply, star_trivial, hMG]
    · simp only [Matrix.conjTranspose_apply, star_trivial, hMG]
      ring
  · rw [hGM]
    ext a b
    rcases a with i | α <;> rcases b with j | β
    · obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
      simp only [Matrix.conjTranspose_apply, star_trivial, hMG]
    · obtain rfl := Subsingleton.elim i 0
      simp only [Matrix.conjTranspose_apply, star_trivial, hMG]
    · obtain rfl := Subsingleton.elim j 0
      simp only [Matrix.conjTranspose_apply, star_trivial, hMG]
    · simp only [Matrix.conjTranspose_apply, star_trivial, hMG]
      ring

/-- **Counterexample 3 (Unconditioned Theorem 3.1, , lines 594–597)**:
When the full-column-rank hypothesis on `[Ψ  P]` is omitted, Theorem 3.1 fails: on the 1D
quadratic configuration (`n = d = 1`, `k = 2`, `iqProfile ∈ C^2[0, ∞)`, `c₀ = 1`) and
$u(z) = z_1^2 \in C^\infty$, we have $\Delta_{\mathrm{CLS}}^{(h)} u(0) = \frac{2h^2}{1 + h^2}$
while $\Delta u(0) = 2$, so $|\Delta_{\mathrm{CLS}}^{(h)} u(0) - \Delta u(0)| = \frac{2}{1 + h^2}$
is not $O(h^{2-1}) = O(h)$ as $h \to 0^+$. -/
theorem erratum_thm1_unconditioned_false :
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (z 0) ^ 2
    ContDiffAt ℝ 3 u 0 ∧
      ¬ IsConsistentOfOrder
        (fun h ↦ clsLaplacianApprox iqProfile (1 / h ^ 2) 2
          (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m) u)
        (Δ u 0) (2 - 1) := by
  intro u
  have hu_cd : ContDiffAt ℝ 3 u 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := 3)).pow 2 |>.contDiffAt
  refine ⟨hu_cd, ?_⟩
  have hlap_u : Δ u 0 = 2 := by
    have hfun : u = fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 * z 0 := funext fun z ↦ sq (z 0)
    rw [hfun, laplacian_coord_mul_coord_zero 0 0]; simp
  rw [hlap_u, isConsistentOfOrder_iff]
  rintro ⟨C, hC_pos, δ, hδ_pos, hbound⟩
  let h : ℝ := min 1 (min (δ / 2) (1 / (2 * C)))
  have hh_pos : 0 < h := lt_min zero_lt_one (lt_min (half_pos hδ_pos) (by positivity))
  have hh_le_one : h ≤ 1 := min_le_left _ _
  have hh_lt_δ : h < δ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ_pos)
  have hh_le_inv : h ≤ 1 / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hwA : clsLaplacianWeightsA iqProfile (1 / h ^ 2) 2
      (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m) 0 =
      2 / (1 + h ^ 2) := by
    rw [clsLaplacianWeightsA_def, clsWeightsA_def, clsOperatorWeights_def]
    change ((erratumSaddle1D2 h)ᵀ.pinv *ᵥ
      Sum.elim (fun m ↦ Δ (clsGspBasis iqProfile (1 / h ^ 2) (h • erratumGhost1D m)) 0)
        (fun α ↦ Δ (RadialBasis.euclideanMonomial 1 α.1.1) 0)) (Sum.inl 0) =
      2 / (1 + h ^ 2)
    rw [(erratumSaddle1D2_isSymm h).eq, erratumSaddle1D2_pinv_eq hh_pos.ne']
    have hLP1 : Δ (RadialBasis.euclideanMonomial 1 erratumMono1D2_1.1.1) 0 = 0 := by
      rw [laplacian_euclideanMonomial_zero_eq]
      split_ifs with hp
      · obtain ⟨p, hp⟩ := hp
        obtain rfl := Subsingleton.elim p 0
        have := congrFun hp 0
        simp [erratumMono1D2_1] at this
      · rfl
    have hLP2 : Δ (RadialBasis.euclideanMonomial 1 erratumMono1D2_2.1.1) 0 = 2 := by
      rw [laplacian_euclideanMonomial_zero_eq]
      split_ifs with hp
      · rfl
      · exact False.elim (hp ⟨0, funext fun j ↦ by obtain rfl := Subsingleton.elim j 0; rfl⟩)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
      erratumSaddle1D2Pinv, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, zero_add]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ erratumMono1D2_1)]
    have herase : Finset.univ.erase erratumMono1D2_1 = {erratumMono1D2_2} := by
      ext γ
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
      rcases erratumMono1D2_cases γ with rfl | rfl
      · simp [erratumMono1D2_ne]
      · simp [erratumMono1D2_ne.symm]
    rw [herase, Finset.sum_singleton, hLP1, hLP2]
    simp only [ite_true, ite_eq_right_iff.mpr fun h ↦ absurd h erratumMono1D2_ne.symm,
      mul_zero, zero_add]
    field_simp [hh_pos.ne']
  have happrox : clsLaplacianApprox iqProfile (1 / h ^ 2) 2
      (fun i ↦ h • erratumSample1D i) (fun m ↦ h • erratumGhost1D m) u =
      2 * h ^ 2 / (1 + h ^ 2) := by
    rw [clsLaplacianApprox_def, Fin.sum_univ_one, hwA]
    simp only [u, PiLp.smul_apply, smul_eq_mul, erratumSample1D, Matrix.cons_val_zero,
      mul_one, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    ring
  have herr := hbound h ⟨hh_pos, hh_lt_δ⟩
  rw [happrox] at herr
  have hdiff_eq : 2 * h ^ 2 / (1 + h ^ 2) - 2 = -(2 / (1 + h ^ 2)) := by
    field_simp
    ring
  rw [hdiff_eq, abs_neg, abs_of_pos (by positivity)] at herr
  have hden : 1 + h ^ 2 ≤ 2 := by nlinarith
  have hlow : 1 ≤ 2 / (1 + h ^ 2) := (one_le_div (by positivity)).mpr hden
  have hhigh : C * h ≤ 1 / 2 := by
    calc C * h ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hh_le_inv hC_pos.le
      _ = 1 / 2 := by field_simp [hC_pos.ne']
  linarith

end Section3Errata

end Papers.arxiv_2407_06467
