module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Ngoc Hai, Le Dung Muu, Nguyen Van
   Quy, "A bilevel optimization based algorithm for solving a class of price equilibrium models",
   arXiv:2412.18114, https://arxiv.org/abs/2412.18114. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_18114/README.md.
-/

public import Papers.arxiv_2412_18114.BilevelAlgorithm

import Mathlib.Analysis.PSeries

/-!
# Quadratic-Polyhedral Model Instantiation and Step-Size Verification

This module formalizes Section 5 of Nguyen Ngoc Hai, Le Dung Muu, and Nguyen Van Quy,
*A bilevel optimization based algorithm for solving a class of price equilibrium models*
(`arXiv:2412.18114`, `main.tex:399–413`):

1. **Quadratic cost/tax forms and upper-level objective (`main.tex:400–403`)**:
   - `quadForm M x = ∑ i, ∑ j, x i * M i j * x j` and its gradient `quadForm_grad M x`, proved
     `(2 * μ)`-strongly convex (`quadForm_strongConvexOn`) when `M` is symmetric and `μ`-coercive,
     with exact Fréchet gradient `quadForm_hasGradientAt`.
   - `upperObj p₀ p = ‖p - p₀‖ ^ 2`, proved `2`-strongly convex (`upperObj_strongConvexOn`) with
     `2`-Lipschitz gradient `(2 : ℝ) • (p - p₀)` (`upperObj_hasGradientAt`,
     `upperObj_grad_lipschitz`).
   - `linearUtility l x = ⟪l, x⟫_ℝ`, proved concave (`linearUtility_concaveOn`).
2. **Polyhedral strategy set (`main.tex:404`)**:
   `polyhedralStrategySet A b = {x | 0 ≤ x ∧ A x ≤ b}`, proved closed and convex.
3. **Square-root step sizes (`main.tex:406`)**:
   `sqrtStepSeq k = 1 / √(k + 2)` (the 0-indexed counterpart of `1 / √(k + 1)` for `k ≥ 1`),
   verified to satisfy all conditions of `IsValidStepSequences`
   (`isValidStepSequences_sqrtStepSeq`).
4. **Joint intended-domain non-vacuity witness (`section5_joint_nonvacuity`)**:
   a concrete two-dimensional two-sector equilibrium model simultaneously satisfying all
   hypotheses of `excessSupplyMap_isCocoerciveOn`, `lipschitzWith_one_projectedForwardOperator`,
   `mem_fixedPoints_projectedForwardOperator_iff`, `existsUnique_isBOPSol`, and
   `theorem_4_1_convergence`, with explicit strong convergence `p^k → (3, 3)`.

## Main declarations

- `Papers.arxiv_2412_18114.quadForm`,
  `Papers.arxiv_2412_18114.quadForm_grad`,
  `Papers.arxiv_2412_18114.quadForm_strongConvexOn`,
  `Papers.arxiv_2412_18114.quadForm_hasGradientAt`.
- `Papers.arxiv_2412_18114.upperObj`,
  `Papers.arxiv_2412_18114.upperObj_grad`,
  `Papers.arxiv_2412_18114.upperObj_strongConvexOn`,
  `Papers.arxiv_2412_18114.upperObj_hasGradientAt`,
  `Papers.arxiv_2412_18114.upperObj_grad_lipschitz`.
- `Papers.arxiv_2412_18114.linearUtility`,
  `Papers.arxiv_2412_18114.linearUtility_concaveOn`,
  `Papers.arxiv_2412_18114.polyhedralStrategySet`.
- `Papers.arxiv_2412_18114.sqrtStepSeq`,
  `Papers.arxiv_2412_18114.isValidStepSequences_sqrtStepSeq`.
- `Papers.arxiv_2412_18114.section5_joint_nonvacuity`.

## Source correspondence

- `main.tex` (Section 5, lines 399–413):
  - `c(x) = xᵀ C x`, `t(x) = xᵀ B x` (line 400): `quadForm`, `quadForm_strongConvexOn`,
    `quadForm_hasGradientAt`.
  - `u(x) = lᵀ x` (line 400): `linearUtility`, `linearUtility_concaveOn`.
  - `f(p) = ‖p - p⁰‖²` (line 401): `upperObj`, `upperObj_strongConvexOn`,
    `upperObj_hasGradientAt`, `upperObj_grad_lipschitz`.
  - `X = {x ≥ 0 : A x ≤ b}` (line 404): `polyhedralStrategySet`.
  - `λ_k = α_k = 1 / √(k + 1)` for `k ≥ 1` (line 406): `sqrtStepSeq`,
    `isValidStepSequences_sqrtStepSeq`.

## Formalization Notes

None (in 0-indexed `ℕ`, we index `sqrtStepSeq k = 1 / √(k + 2)` so that `α_0 = 1 / √2 < 1`,
matching the 1-indexed paper convention `k ≥ 1`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2412_18114

section QuadraticAndPolyhedralModel

/-- Quadratic form `xᵀ M x = ∑ i, ∑ j, x_i M_{ij} x_j` on `EuclideanSpace ℝ (Fin n)`
(`main.tex:400`). -/
def quadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j

/-- Gradient `2 M x` of the symmetric quadratic form `quadForm M` (`main.tex:400`). -/
noncomputable def quadForm_grad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ 2 * ∑ j : Fin n, M i j * x j)

private lemma quadForm_bilinear_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j) =
      ∑ i : Fin n, ∑ j : Fin n, y i * M i j * x j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : M i j = M j i := by
    have h := congrFun (congrFun hM j) i
    simpa [Matrix.transpose_apply] using h
  rw [hij]
  ring

private lemma quadForm_linear_comb {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (a b : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    quadForm M (a • x + b • y) =
      a ^ 2 * quadForm M x + b ^ 2 * quadForm M y +
        2 * a * b * (∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j) := by
  have hcross := quadForm_bilinear_symm hM x y
  have h1 : quadForm M (a • x + b • y) =
      a ^ 2 * (∑ i : Fin n, ∑ j : Fin n, x i * M i j * x j) +
      b ^ 2 * (∑ i : Fin n, ∑ j : Fin n, y i * M i j * y j) +
      a * b * (∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j) +
      a * b * (∑ i : Fin n, ∑ j : Fin n, y i * M i j * x j) := by
    simp only [quadForm, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, ← hcross]
  dsimp [quadForm]
  ring

/-- Strong convexity of `quadForm M` with modulus `2 * μ` whenever `M` is symmetric and
`μ * ‖v‖ ^ 2 ≤ quadForm M v` for all `v` (`main.tex:403`). -/
theorem quadForm_strongConvexOn {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    {μ : ℝ} (hμ : ∀ v : EuclideanSpace ℝ (Fin n), μ * ‖v‖ ^ 2 ≤ quadForm M v) :
    StrongConvexOn Set.univ (2 * μ) (quadForm M) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb := quadForm_linear_comb hM a b x y
  have hdiff : quadForm M (x - y) =
      quadForm M x + quadForm M y - 2 * (∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j) := by
    have hsub : x - y = (1 : ℝ) • x + (-1 : ℝ) • y := by
      rw [one_smul, neg_one_smul, sub_eq_add_neg]
    rw [hsub, quadForm_linear_comb hM 1 (-1) x y]
    ring
  have hid : quadForm M (a • x + b • y) + a * b * quadForm M (x - y) =
      a * quadForm M x + b * quadForm M y := by
    rw [hcomb, hdiff]
    have ha2 : a ^ 2 + a * b = a := by
      calc a ^ 2 + a * b = a * (a + b) := by ring
        _ = a := by rw [hab, mul_one]
    have hb2 : b ^ 2 + a * b = b := by
      calc b ^ 2 + a * b = b * (a + b) := by ring
        _ = b := by rw [hab, mul_one]
    calc a ^ 2 * quadForm M x + b ^ 2 * quadForm M y +
          2 * a * b * (∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j) +
          a * b * (quadForm M x + quadForm M y -
            2 * (∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j))
        = (a ^ 2 + a * b) * quadForm M x + (b ^ 2 + a * b) * quadForm M y := by ring
      _ = a * quadForm M x + b * quadForm M y := by rw [ha2, hb2]
  have hcoerc := mul_le_mul_of_nonneg_left (hμ (x - y)) (mul_nonneg ha hb)
  have hdiv : (2 * μ) / 2 = μ := by ring
  rw [hdiv]
  linarith

/-- Fréchet gradient of a symmetric quadratic form `quadForm M` (`main.tex:400`). -/
theorem quadForm_hasGradientAt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadForm M) (quadForm_grad M x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
  have hrem : ∀ y : EuclideanSpace ℝ (Fin n),
      quadForm M y - quadForm M x - (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (quadForm_grad M x)) (y - x) = quadForm M (y - x) := by
    intro y
    set h := y - x
    have hy : y = (1 : ℝ) • x + (1 : ℝ) • h := by simp [h]
    rw [hy, quadForm_linear_comb hM 1 1 x h]
    have hinner : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (quadForm_grad M x)) h =
        2 * (∑ i : Fin n, ∑ j : Fin n, x i * M i j * h j) := by
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Finset.sum_comm]
      simp only [quadForm_grad, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hM.apply i j]
      ring
    rw [hinner]
    ring
  set C_M : ℝ := ∑ i : Fin n, ∑ j : Fin n, |M i j|
  have hCM_nn : 0 ≤ C_M := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have hbound : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y - x‖⁻¹ * ‖quadForm M y - quadForm M x -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (quadForm_grad M x)) (y - x)‖ ≤
        C_M * ‖y - x‖ := by
    intro y
    rw [hrem y, Real.norm_eq_abs]
    have hq : |quadForm M (y - x)| ≤ C_M * ‖y - x‖ ^ 2 := by
      dsimp [quadForm, C_M]
      calc |∑ i : Fin n, ∑ j : Fin n, (y - x) i * M i j * (y - x) j|
          ≤ ∑ i : Fin n, |∑ j : Fin n, (y - x) i * M i j * (y - x) j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |(y - x) i * M i j * (y - x) j| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| * ‖y - x‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul]
            have hi : |(y - x) i| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
            have hj : |(y - x) j| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) j
            have h1 : |(y - x) i| * |M i j| * |(y - x) j| ≤
                ‖y - x‖ * |M i j| * ‖y - x‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_right hi (abs_nonneg _)) hj (abs_nonneg _)
                (mul_nonneg (norm_nonneg _) (abs_nonneg _))
            linarith [show ‖y - x‖ * |M i j| * ‖y - x‖ = |M i j| * ‖y - x‖ ^ 2 by ring]
        _ = (∑ i : Fin n, ∑ j : Fin n, |M i j|) * ‖y - x‖ ^ 2 := by
            simp only [← Finset.sum_mul]
    rcases eq_or_ne (y - x) 0 with h0 | hne
    · simp [h0]
    · have hnpos : 0 < ‖y - x‖ := norm_pos_iff.mpr hne
      calc ‖y - x‖⁻¹ * |quadForm M (y - x)|
          ≤ ‖y - x‖⁻¹ * (C_M * ‖y - x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hnpos.le)
        _ = C_M * ‖y - x‖ := by field_simp [hne]
  have hlim_rhs : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ C_M * ‖y - x‖) (𝓝 x) (𝓝 0) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ C_M * ‖y - x‖) := by fun_prop
    simpa using hcont.continuousAt.tendsto (x := x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun y ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) hbound

/-- Upper-level squared-distance objective `f(p) = ‖p - p⁰‖²` (`main.tex:401`). -/
noncomputable def upperObj {n : ℕ} (p₀ p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖p - p₀‖ ^ 2

/-- Gradient `∇f(p) = 2(p - p⁰)` of `upperObj p₀` (`main.tex:401`). -/
def upperObj_grad {n : ℕ} (p₀ p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 : ℝ) • (p - p₀)

/-- `upperObj p₀` is `2`-strongly convex on `Set.univ` (`main.tex:401`). -/
theorem upperObj_strongConvexOn {n : ℕ} (p₀ : EuclideanSpace ℝ (Fin n)) :
    StrongConvexOn Set.univ 2 (upperObj p₀) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [upperObj, smul_eq_mul]
  have hcomb : (a • x + b • y) - p₀ = a • (x - p₀) + b • (y - p₀) := by
    have hp : p₀ = (a + b) • p₀ := by rw [hab, one_smul]
    calc a • x + b • y - p₀ = a • x + b • y - (a • p₀ + b • p₀) := by rw [← add_smul, ← hp]
      _ = a • (x - p₀) + b • (y - p₀) := by rw [smul_sub, smul_sub]; abel
  rw [hcomb, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, mul_pow]
  have hdiff_sq : ‖x - y‖ ^ 2 =
      ‖x - p₀‖ ^ 2 - 2 * inner ℝ (x - p₀) (y - p₀) + ‖y - p₀‖ ^ 2 := by
    have hsub : x - y = (x - p₀) - (y - p₀) := by abel
    rw [hsub, norm_sub_sq_real]
  rw [hdiff_sq]
  have ha2 : a ^ 2 + a * b = a := by
    calc a ^ 2 + a * b = a * (a + b) := by ring
      _ = a := by rw [hab, mul_one]
  have hb2 : b ^ 2 + a * b = b := by
    calc b ^ 2 + a * b = b * (a + b) := by ring
      _ = b := by rw [hab, mul_one]
  have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
  rw [hdiv]
  have hid : a ^ 2 * ‖x - p₀‖ ^ 2 + 2 * (a * (b * inner ℝ (x - p₀) (y - p₀))) +
      b ^ 2 * ‖y - p₀‖ ^ 2 =
      a * ‖x - p₀‖ ^ 2 + b * ‖y - p₀‖ ^ 2 -
        a * b * (1 * (‖x - p₀‖ ^ 2 - 2 * inner ℝ (x - p₀) (y - p₀) + ‖y - p₀‖ ^ 2)) := by
    calc a ^ 2 * ‖x - p₀‖ ^ 2 + 2 * (a * (b * inner ℝ (x - p₀) (y - p₀))) +
          b ^ 2 * ‖y - p₀‖ ^ 2
        = (a ^ 2 + a * b) * ‖x - p₀‖ ^ 2 + (b ^ 2 + a * b) * ‖y - p₀‖ ^ 2 -
            a * b * (1 * (‖x - p₀‖ ^ 2 - 2 * inner ℝ (x - p₀) (y - p₀) + ‖y - p₀‖ ^ 2)) := by
          ring
      _ = a * ‖x - p₀‖ ^ 2 + b * ‖y - p₀‖ ^ 2 -
            a * b * (1 * (‖x - p₀‖ ^ 2 - 2 * inner ℝ (x - p₀) (y - p₀) + ‖y - p₀‖ ^ 2)) := by
          rw [ha2, hb2]
  exact hid.le

/-- Fréchet gradient of `upperObj p₀` (`main.tex:401`). -/
theorem upperObj_hasGradientAt {n : ℕ} (p₀ p : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (upperObj p₀) (upperObj_grad p₀ p) p := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
  have hrem : ∀ y : EuclideanSpace ℝ (Fin n),
      upperObj p₀ y - upperObj p₀ p - (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (upperObj_grad p₀ p)) (y - p) = ‖y - p‖ ^ 2 := by
    intro y
    simp only [upperObj, upperObj_grad, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    have hy : y - p₀ = (p - p₀) + (y - p) := by abel
    rw [hy, norm_add_sq_real]
    ring
  have hbound : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖y - p‖⁻¹ * ‖upperObj p₀ y - upperObj p₀ p -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (upperObj_grad p₀ p)) (y - p)‖ ≤
        ‖y - p‖ := by
    intro y
    rw [hrem y, Real.norm_of_nonneg (sq_nonneg _)]
    rcases eq_or_ne (y - p) 0 with h0 | hne
    · simp [h0]
    · have hnpos : ‖y - p‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      field_simp [hnpos]
      exact le_rfl
  have hlim_rhs : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - p‖) (𝓝 p) (𝓝 0) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - p‖) := by fun_prop
    simpa using hcont.continuousAt.tendsto (x := p)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun y ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) hbound

/-- `upperObj_grad p₀` is `2`-Lipschitz (`main.tex:401`). -/
theorem upperObj_grad_lipschitz {n : ℕ} (p₀ p q : EuclideanSpace ℝ (Fin n)) :
    ‖upperObj_grad p₀ p - upperObj_grad p₀ q‖ ≤ 2 * ‖p - q‖ := by
  have hsub : upperObj_grad p₀ p - upperObj_grad p₀ q = (2 : ℝ) • (p - q) := by
    dsimp [upperObj_grad]; rw [← smul_sub]; congr 1; abel
  rw [hsub, norm_smul, Real.norm_of_nonneg zero_le_two]

/-- Linear consumer utility `u(x) = lᵀ x = ⟪l, x⟫_ℝ` (`main.tex:400`). -/
noncomputable def linearUtility {n : ℕ} (l x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ l x

/-- Concavity of `linearUtility l` on `Set.univ` (`main.tex:400`). -/
theorem linearUtility_concaveOn {n : ℕ} (l : EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ Set.univ (linearUtility l) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [linearUtility, inner_add_right, real_inner_smul_right, smul_eq_mul]
  exact le_rfl

/-- Polyhedral strategy domain `X = {x ∈ ℝⁿ : x ≥ 0 ∧ A x ≤ b}` (`main.tex:404`). -/
def polyhedralStrategySet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∀ i, ∑ j : Fin n, A i j * x j ≤ b i}

/-- `polyhedralStrategySet A b` is convex (`main.tex:404`). -/
theorem convex_polyhedralStrategySet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Convex ℝ (polyhedralStrategySet A b) := by
  intro x hx y hy a b' ha hb' hab
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb' (hy.1 j))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have ha_sum : ∑ j : Fin n, A i j * (a * x j) = a * ∑ j : Fin n, A i j * x j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hb_sum : ∑ j : Fin n, A i j * (b' * y j) = b' * ∑ j : Fin n, A i j * y j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [ha_sum, hb_sum]
    have hbi : b i = a * b i + b' * b i := by linear_combination b i * hab.symm
    nlinarith [hx.2 i, hy.2 i]

/-- `polyhedralStrategySet A b` is closed (`main.tex:404`). -/
theorem isClosed_polyhedralStrategySet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : IsClosed (polyhedralStrategySet A b) := by
  have heq : polyhedralStrategySet A b =
      (⋂ j : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x j}) ∩
        (⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin n) | ∑ j : Fin n, A i j * x j ≤ b i}) := by
    ext x
    simp [polyhedralStrategySet]
  rw [heq]
  refine (isClosed_iInter fun j ↦ ?_).inter (isClosed_iInter fun i ↦ ?_)
  · exact isClosed_le continuous_const ((PiLp.continuous_apply 2 _ j))
  · refine isClosed_le ?_ continuous_const
    fun_prop

end QuadraticAndPolyhedralModel

section SquareRootStepSequences

/-- Square-root step-size sequence `λ_k = α_k = 1 / √(k + 2)` (`main.tex:406`). -/
noncomputable def sqrtStepSeq (k : ℕ) : ℝ :=
  1 / Real.sqrt ((k : ℝ) + 2)

/-- Verification that `sqrtStepSeq` satisfies every hypothesis of `IsValidStepSequences`
(`main.tex:406`). -/
theorem isValidStepSequences_sqrtStepSeq :
    IsValidStepSequences sqrtStepSeq sqrtStepSeq := by
  have hpos : ∀ k : ℕ, 0 < sqrtStepSeq k := fun k ↦ by
    dsimp [sqrtStepSeq]; positivity
  have hlt1 : ∀ k : ℕ, sqrtStepSeq k < 1 := fun k ↦ by
    dsimp [sqrtStepSeq]
    rw [div_lt_one (by positivity)]
    have hgt1 : (1 : ℝ) < (k : ℝ) + 2 := by
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hgt1
  have hanti : Antitone sqrtStepSeq := fun a b hab ↦ by
    dsimp [sqrtStepSeq]
    refine one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt ?_)
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  have htend : Tendsto sqrtStepSeq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 2)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp h1
    exact tendsto_const_nhds.div_atTop h2
  have hnot_sum : ¬ Summable (fun k ↦ sqrtStepSeq k * sqrtStepSeq k) := by
    have heq : (fun k ↦ sqrtStepSeq k * sqrtStepSeq k) = fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ)⁻¹ := by
      ext k
      dsimp [sqrtStepSeq]
      have hnn : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
      rw [one_div_mul_one_div, Real.mul_self_sqrt hnn, one_div]
      push_cast
      rfl
    rw [heq, summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 2]
    exact Real.not_summable_natCast_inv
  have hsum_diff : Summable (fun k ↦ |sqrtStepSeq (k + 1) - sqrtStepSeq k|) := by
    refine summable_of_sum_range_le (c := sqrtStepSeq 0)
      (fun _ ↦ abs_nonneg _) (fun N ↦ ?_)
    have htele : ∀ n : ℕ, ∑ k ∈ Finset.range n, |sqrtStepSeq (k + 1) - sqrtStepSeq k| =
        sqrtStepSeq 0 - sqrtStepSeq n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hle := hanti (Nat.le_succ n)
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
    rw [htele N]
    linarith [hpos N]
  exact ⟨hpos, hlt1, htend, hpos, htend, hnot_sum, hsum_diff, hsum_diff⟩

end SquareRootStepSequences

section JointNonVacuity

/-- **Joint intended-domain non-vacuity witness** (`Section 3–5`): instantiates the full
two-sector price equilibrium model in `ℝ²` (`P = X = ℝ²₊`, `c(x) = t(x) = (1/2)‖x‖²`,
`u(x) = x₁ + x₂`, `M = 0`, `f(p) = ‖p - (3, 3)‖²`, `λ_k = α_k = 1 / √(k + 2)`) and proves
that all hypotheses of `excessSupplyMap_isCocoerciveOn`,
`lipschitzWith_one_projectedForwardOperator`, `mem_fixedPoints_projectedForwardOperator_iff`,
`existsUnique_isBOPSol`, and `theorem_4_1_convergence` are jointly satisfied with
`Fix(T) = {0}`, nontrivial upper-level gradient `∇f(0) = (-6, -6) ≠ 0`, and strong convergence
`bilevelIterates → 0`. -/
theorem section5_joint_nonvacuity :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := nonnegOrthant 2
    let X : Set (EuclideanSpace ℝ (Fin 2)) := nonnegOrthant 2
    let M_mat : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let c : EuclideanSpace ℝ (Fin 2) → ℝ := quadForm M_mat
    let t : EuclideanSpace ℝ (Fin 2) → ℝ := quadForm M_mat
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := linearUtility (WithLp.toLp 2 ![1, 1])
    let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ WithLp.toLp 2 (fun i ↦ max (p i) 0)
    let d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ WithLp.toLp 2 (fun i ↦ max (-p i) 0)
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p ↦ s p - d p
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      projectedForwardOperator P (nonnegOrthant_nonempty 2)
        (isClosed_nonnegOrthant 2).isComplete (convex_nonnegOrthant 2) F (1 / 2)
    let pRef : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 3]
    let pStar : EuclideanSpace ℝ (Fin 2) := 0
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := upperObj pRef
    IsCocoerciveOn Set.univ (1 / 2) F ∧
    LipschitzWith 1 T ∧
    (∀ p, s p ∈ supplySet X c p) ∧
    (∀ p, d p ∈ demandSet X t u 0 p) ∧
    IsBOPSol T f pStar ∧
    Tendsto (bilevelIterates P (nonnegOrthant_nonempty 2) (isClosed_nonnegOrthant 2).isComplete
      (convex_nonnegOrthant 2) T (upperObj_grad pRef) sqrtStepSeq sqrtStepSeq
      (WithLp.toLp 2 ![1, 1])) atTop (𝓝 pStar) := by
  intro P X M_mat c t u s d F T pRef pStar f
  have hM_symm : M_mat.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M_mat]
  have hquad_eq : ∀ x : EuclideanSpace ℝ (Fin 2), quadForm M_mat x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    intro x
    have hnorm_sq : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sq]
    simp only [quadForm, M_mat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, mul_one, mul_zero]
    ring
  have hsc : StrongConvexOn X 1 (quadForm M_mat) := by
    have h := quadForm_strongConvexOn hM_symm (μ := 1 / 2) (fun v ↦ by rw [hquad_eq v])
    norm_num at h
    exact ⟨convex_nonnegOrthant 2, fun x _ y _ a b ha hb hab ↦
      h.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
  have hgrad_eq : ∀ x : EuclideanSpace ℝ (Fin 2), quadForm_grad M_mat x = x := by
    intro x
    ext i
    fin_cases i <;>
      simp [quadForm_grad, M_mat, Fin.sum_univ_two]
  have hgrad : ∀ x ∈ X, HasGradientAt (quadForm M_mat) x x := by
    intro x _
    simpa [hgrad_eq x] using quadForm_hasGradientAt hM_symm x
  have hs_mem : ∀ p, s p ∈ supplySet X c p := by
    intro p
    refine ⟨fun i ↦ le_max_right (p i) 0, fun y hy ↦ ?_⟩
    change inner ℝ p y - quadForm M_mat y ≤ inner ℝ p (s p) - quadForm M_mat (s p)
    rw [hquad_eq y, hquad_eq (s p), PiLp.inner_apply, PiLp.inner_apply,
      EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    have hcomp : ∀ i : Fin 2,
        p.ofLp i * y.ofLp i - 1 / 2 * y.ofLp i ^ 2 ≤
          p.ofLp i * (s p).ofLp i - 1 / 2 * (s p).ofLp i ^ 2 := by
      intro i
      have hyi : 0 ≤ y.ofLp i := hy i
      dsimp [s]
      rcases le_total 0 (p.ofLp i) with hpi | hpi
      · rw [max_eq_left hpi]
        nlinarith [sq_nonneg (y.ofLp i - p.ofLp i)]
      · rw [max_eq_right hpi]
        nlinarith [sq_nonneg (y.ofLp i)]
    linarith [hcomp 0, hcomp 1]
  have hd_mem : ∀ p, d p ∈ demandSet X t u 0 p := by
    intro p
    have hu_nn : ∀ z ∈ X, 0 ≤ u z := by
      intro z hz
      simp only [u, linearUtility, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [hz 0, hz 1]
    refine ⟨⟨fun i ↦ le_max_right (-p i) 0, hu_nn _ (fun i ↦ le_max_right (-p i) 0)⟩,
      fun y hy ↦ ?_⟩
    change inner ℝ p (d p) + quadForm M_mat (d p) ≤ inner ℝ p y + quadForm M_mat y
    rw [hquad_eq y, hquad_eq (d p), PiLp.inner_apply, PiLp.inner_apply,
      EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    have hcomp : ∀ i : Fin 2,
        p.ofLp i * (d p).ofLp i + 1 / 2 * (d p).ofLp i ^ 2 ≤
          p.ofLp i * y.ofLp i + 1 / 2 * y.ofLp i ^ 2 := by
      intro i
      have hyi : 0 ≤ y.ofLp i := hy.1 i
      dsimp [d]
      rcases le_total 0 (-p.ofLp i) with hpi | hpi
      · rw [max_eq_left hpi]
        nlinarith [sq_nonneg (y.ofLp i + p.ofLp i)]
      · rw [max_eq_right hpi]
        nlinarith [sq_nonneg (y.ofLp i)]
    linarith [hcomp 0, hcomp 1]
  have hF_coco : IsCocoerciveOn Set.univ (1 / 2) F := by
    have hu_conc : ConcaveOn ℝ X u :=
      ⟨convex_nonnegOrthant 2, fun x _ y _ a b ha hb hab ↦
        (linearUtility_concaveOn _).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab⟩
    have h := excessSupplyMap_isCocoerciveOn zero_le_one zero_le_one hsc hsc
      hu_conc hgrad hgrad hs_mem hd_mem
    norm_num at h
    exact fun x _ y _ ↦ h x y
  have hT_lip : LipschitzWith 1 T :=
    lipschitzWith_one_projectedForwardOperator P (nonnegOrthant_nonempty 2)
      (isClosed_nonnegOrthant 2).isComplete (convex_nonnegOrthant 2) hF_coco
      (by norm_num) (by norm_num)
  have hF_id : ∀ p : EuclideanSpace ℝ (Fin 2), F p = p := by
    intro p
    ext i
    simp only [F, s, d, PiLp.sub_apply]
    rcases le_total 0 (p.ofLp i) with hpi | hpi
    · rw [max_eq_left hpi, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hpi, max_eq_left (by linarith), zero_sub, neg_neg]
  have hpStarP : pStar ∈ P := fun _ ↦ le_rfl
  have hfix_iff : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ Function.fixedPoints T ↔ p = 0 := by
    intro p
    rw [mem_fixedPoints_projectedForwardOperator_iff P (nonnegOrthant_nonempty 2)
      (isClosed_nonnegOrthant 2).isComplete (convex_nonnegOrthant 2)
      (by norm_num : (0 : ℝ) < 1 / 2)]
    refine ⟨fun ⟨hpP, hvi⟩ ↦ ?_, fun hp0 ↦ ?_⟩
    · have h0 := hvi 0 hpStarP
      rw [hF_id p, zero_sub, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at h0
      exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg p])
    · rw [hp0]
      refine ⟨hpStarP, fun y _ ↦ ?_⟩
      rw [hF_id 0, inner_zero_left]
  have hbop : IsBOPSol T f pStar :=
    ⟨(hfix_iff pStar).mpr rfl, fun p hp ↦ by rw [(hfix_iff p).mp hp]⟩
  have hconv : Tendsto (bilevelIterates P (nonnegOrthant_nonempty 2)
      (isClosed_nonnegOrthant 2).isComplete (convex_nonnegOrthant 2) T (upperObj_grad pRef)
      sqrtStepSeq sqrtStepSeq (WithLp.toLp 2 ![1, 1])) atTop (𝓝 pStar) :=
    theorem_4_1_convergence P (nonnegOrthant_nonempty 2) (isClosed_nonnegOrthant 2).isComplete
      (convex_nonnegOrthant 2) zero_lt_two zero_lt_two hT_lip (upperObj_strongConvexOn pRef)
      (upperObj_hasGradientAt pRef) (upperObj_grad_lipschitz pRef)
      isValidStepSequences_sqrtStepSeq hbop hpStarP
  exact ⟨hF_coco, hT_lip, hs_mem, hd_mem, hbop, hconv⟩

end JointNonVacuity

end Papers.arxiv_2412_18114
