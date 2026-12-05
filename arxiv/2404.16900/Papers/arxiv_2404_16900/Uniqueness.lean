module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Morotti, Davide Evangelista, Andrea
   Sebastiani, Elena Loli Piccolomini, "Space-Variant Total Variation boosted by learning
   techniques in few-view tomographic imaging", arXiv:2404.16900 (v1),
   https://arxiv.org/abs/2404.16900. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16900.Model

/-!
# Uniqueness of the Variational Minimizer

Formalization of the uniqueness theory for underdetermined total variation (TV) and space-variant
weighted TV variational models from `2b_unicita.tex`
(`arXiv:2404.16900v1`), under standard Lean axioms.

## Main declarations

- Midpoint strict-convexity inequality (`prop:disugJ`):
  `Papers.arxiv_2404_16900.fidelity_midpoint`,
  `Papers.arxiv_2404_16900.variationalObj_midpoint_le`,
  `Papers.arxiv_2404_16900.totalVariationObjective_midpoint_le`,
  `Papers.arxiv_2404_16900.weightedObjective_midpoint_le`.
- Kernel membership of minimizer differences (`prop:x1x2InKer`):
  `Papers.arxiv_2404_16900.sub_mem_ker_of_mem_minSet`,
  `Papers.arxiv_2404_16900.sub_mem_ker_of_mem_minSet_totalVariation`,
  `Papers.arxiv_2404_16900.sub_mem_ker_of_mem_minSet_weightedObjective`.
- Equal regularizer value across minimizers (`prop:RUguali`):
  `Papers.arxiv_2404_16900.regularizer_eq_of_ker`,
  `Papers.arxiv_2404_16900.regularizer_eq_of_mem_minSet`,
  `Papers.arxiv_2404_16900.totalVariation_eq_of_mem_minSet`,
  `Papers.arxiv_2404_16900.weightedTV_eq_of_mem_minSet`.
- Dual witness inner-product identity (`prop:norm21scalarprod`):
  `Papers.arxiv_2404_16900.totalVariation_eq_inner_dHat`.
- Flat-gradient subspace (`prop:S1_vectorialspace`):
  `Papers.arxiv_2404_16900.flatIndexSet`,
  `Papers.arxiv_2404_16900.flatSubspace`,
  `Papers.arxiv_2404_16900.mem_flatSubspace_self`.
- Uniqueness theorem (`theo:unicita`) and space-variant weighted corollary (`eq:MinWeighted`):
  `Papers.arxiv_2404_16900.eq_of_mem_minSet_of_dual_cert`,
  `Papers.arxiv_2404_16900.minSet_eq_singleton_of_dual_cert`,
  `Papers.arxiv_2404_16900.weightedObjective_minSet_eq_singleton_of_dual_cert`,
  `Papers.arxiv_2404_16900.weightedObjective_minSet_eq_singleton_of_pos`,
  `Papers.arxiv_2404_16900.existsUnique_mem_minSet_weightedObjective_of_pos`.

## Source correspondence

- `2b_unicita.tex`: `\label{eq:Dhatx_definition1}`,
  `\label{eq:MinWeighted}`

## Formalization Notes

See `README.md#formalization-notes` (Item 1: dual multiplier `z : SinoVec m` in
`theo:unicita` so $\mathbf{K}^T \mathbf{z}$ is well-typed when $m \ne n$). Note also that in
`prop:S1_vectorialspace`, subspace closure follows from $|\mathbf{D}\mathbf{v}|_i = 0 \iff
(\mathbf{D}_h\mathbf{v})_i = 0 \land (\mathbf{D}_v\mathbf{v})_i = 0$, and in `eq:MinWeighted`,
nonnegative/positive weights align $\|\mathbf{W}\mathbf{D}\mathbf{x}\|_{2,1}$ with
$\|\mathbf{w} \odot |\mathbf{D}\mathbf{x}|\|_1$.
-/

public section

namespace Papers.arxiv_2404_16900

open Set
open scoped BigOperators InnerProductSpace

/-! ### 1. Objective Midpoint Inequality, Minimizer Kernel, and Equal Regularizer -/

/-- Convexity of `totalVariation Dh Dv` on `Set.univ`. -/
theorem convexOn_totalVariation {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) :
    ConvexOn ℝ Set.univ (totalVariation Dh Dv) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc
    totalVariation Dh Dv (a • x + b • y)
        ≤ totalVariation Dh Dv (a • x) + totalVariation Dh Dv (b • y) :=
      totalVariation_add_le Dh Dv _ _
    _ = |a| * totalVariation Dh Dv x + |b| * totalVariation Dh Dv y := by
      rw [totalVariation_smul, totalVariation_smul]
    _ = a * totalVariation Dh Dv x + b * totalVariation Dh Dv y := by
      rw [abs_of_nonneg ha, abs_of_nonneg hb]

/-- Convexity of `variationalObj K R lam y` on `Set.univ` for convex `R` and `0 ≤ lam`. -/
theorem convexOn_variationalObj {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    {R : ImageVec n → ℝ} (hR : ConvexOn ℝ Set.univ R)
    {lam : ℝ} (hlam : 0 ≤ lam) (y : SinoVec m) :
    ConvexOn ℝ Set.univ (variationalObj K R lam y) := by
  have hEq : variationalObj K R lam y = fidelity K y + lam • R := by
    ext x
    rw [variationalObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hEq]
  exact (convexOn_fidelity K y).add (hR.smul hlam)

/-- Convexity of `variationalObj K (totalVariation Dh Dv) lam y` on `Set.univ` for `0 ≤ lam`. -/
theorem convexOn_totalVariationObjective {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 ≤ lam) (y : SinoVec m) :
    ConvexOn ℝ Set.univ (variationalObj K (totalVariation Dh Dv) lam y) :=
  convexOn_variationalObj K (convexOn_totalVariation Dh Dv) hlam y

/-- Exact midpoint square-completion identity for the quadratic data fidelity functional. -/
theorem fidelity_midpoint {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (y : SinoVec m) (x₁ x₂ : ImageVec n) :
    fidelity K y ((1 / 2 : ℝ) • (x₁ + x₂)) =
      (1 / 2 : ℝ) * (fidelity K y x₁ + fidelity K y x₂) -
        (1 / 8 : ℝ) * ‖K x₁ - K x₂‖ ^ 2 := by
  let u : SinoVec m := K x₁ - y
  let v : SinoVec m := K x₂ - y
  have hmid : K ((1 / 2 : ℝ) • (x₁ + x₂)) - y = (1 / 2 : ℝ) • (u + v) := by
    rw [map_smul, map_add]
    dsimp only [u, v]
    module
  have huv_sub : u - v = K x₁ - K x₂ := by
    dsimp only [u, v]
    abel
  have hnorm_mid : ‖K ((1 / 2 : ℝ) • (x₁ + x₂)) - y‖ ^ 2 = (1 / 4 : ℝ) * ‖u + v‖ ^ 2 := by
    rw [hmid, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    ring
  have hadd := norm_add_sq_real u v
  have hsub := norm_sub_sq_real u v
  rw [huv_sub] at hsub
  rw [fidelity_def, fidelity_def, fidelity_def, hnorm_mid]
  change (1 / 2 : ℝ) * ((1 / 4 : ℝ) * ‖u + v‖ ^ 2) =
    (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2) -
      (1 / 8 : ℝ) * ‖K x₁ - K x₂‖ ^ 2
  linarith

/-- Midpoint inequality for `variationalObj K R lam y` when `R` is convex and `0 ≤ lam`. -/
theorem variationalObj_midpoint_le {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    {R : ImageVec n → ℝ} (hR : ConvexOn ℝ Set.univ R)
    {lam : ℝ} (hlam : 0 ≤ lam) (y : SinoVec m) (x₁ x₂ : ImageVec n) :
    variationalObj K R lam y ((1 / 2 : ℝ) • (x₁ + x₂)) ≤
      (1 / 2 : ℝ) * (variationalObj K R lam y x₁ + variationalObj K R lam y x₂) -
        (1 / 8 : ℝ) * ‖K x₁ - K x₂‖ ^ 2 := by
  have hconv := hR.2 (mem_univ x₁) (mem_univ x₂)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [← smul_add] at hconv
  have hR_le : lam * R ((1 / 2 : ℝ) • (x₁ + x₂)) ≤
      lam * ((1 / 2 : ℝ) * R x₁ + (1 / 2 : ℝ) * R x₂) :=
    mul_le_mul_of_nonneg_left hconv hlam
  have hfid := fidelity_midpoint K y x₁ x₂
  rw [variationalObj_def, variationalObj_def, variationalObj_def]
  linarith

/-- Midpoint inequality for the isotropic TV objective when `0 ≤ lam`. -/
theorem totalVariationObjective_midpoint_le {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 ≤ lam)
    (y : SinoVec m) (x₁ x₂ : ImageVec n) :
    variationalObj K (totalVariation Dh Dv) lam y ((1 / 2 : ℝ) • (x₁ + x₂)) ≤
      (1 / 2 : ℝ) * (variationalObj K (totalVariation Dh Dv) lam y x₁ +
        variationalObj K (totalVariation Dh Dv) lam y x₂) -
        (1 / 8 : ℝ) * ‖K x₁ - K x₂‖ ^ 2 :=
  variationalObj_midpoint_le K (convexOn_totalVariation Dh Dv) hlam y x₁ x₂

/-- Midpoint inequality for the space-variant weighted TV objective when `0 ≤ lam` and
`∀ i, 0 ≤ w.ofLp i`. -/
theorem weightedObjective_midpoint_le {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i, 0 ≤ w.ofLp i) (y : SinoVec m) (x₁ x₂ : ImageVec n) :
    weightedObjective K Dh Dv lam w y ((1 / 2 : ℝ) • (x₁ + x₂)) ≤
      (1 / 2 : ℝ) * (weightedObjective K Dh Dv lam w y x₁ +
        weightedObjective K Dh Dv lam w y x₂) -
        (1 / 8 : ℝ) * ‖K x₁ - K x₂‖ ^ 2 :=
  variationalObj_midpoint_le K (convexOn_weightedTV Dh Dv hw) hlam y x₁ x₂

/-- The difference of any two minimizers of `variationalObj K R lam y` lies in `ker K`
whenever `R` is convex and `0 ≤ lam`. -/
theorem sub_mem_ker_of_mem_minSet {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    {R : ImageVec n → ℝ} (hR : ConvexOn ℝ Set.univ R)
    {lam : ℝ} (hlam : 0 ≤ lam) (y : SinoVec m) {x₁ x₂ : ImageVec n}
    (hx₁ : x₁ ∈ minSet (variationalObj K R lam y))
    (hx₂ : x₂ ∈ minSet (variationalObj K R lam y)) :
    x₁ - x₂ ∈ LinearMap.ker K.toLinearMap := by
  have hconv : Convex ℝ (minSet (variationalObj K R lam y)) :=
    convex_minSet (convexOn_variationalObj K hR hlam y)
  have hmid : (1 / 2 : ℝ) • (x₁ + x₂) ∈ minSet (variationalObj K R lam y) := by
    rw [smul_add]
    exact hconv hx₁ hx₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq₁₂ := eq_of_mem_minSet hx₁ hx₂
  have heq_mid := eq_of_mem_minSet hmid hx₁
  have hle := variationalObj_midpoint_le K hR hlam y x₁ x₂
  have hsq_le : ‖K x₁ - K x₂‖ ^ 2 ≤ 0 := by linarith
  have hnorm_eq : ‖K x₁ - K x₂‖ = 0 := by
    nlinarith [norm_nonneg (K x₁ - K x₂), sq_nonneg ‖K x₁ - K x₂‖]
  have hsub : K x₁ - K x₂ = 0 := norm_eq_zero.mp hnorm_eq
  rw [LinearMap.mem_ker]
  change K (x₁ - x₂) = 0
  rw [map_sub, hsub]

/-- Any two minimizers of `variationalObj K R lam y` have equal image under `K` when `R` is
convex and `0 ≤ lam`. -/
theorem map_eq_of_mem_minSet {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    {R : ImageVec n → ℝ} (hR : ConvexOn ℝ Set.univ R)
    {lam : ℝ} (hlam : 0 ≤ lam) (y : SinoVec m) {x₁ x₂ : ImageVec n}
    (hx₁ : x₁ ∈ minSet (variationalObj K R lam y))
    (hx₂ : x₂ ∈ minSet (variationalObj K R lam y)) :
    K x₁ = K x₂ := by
  have hker := sub_mem_ker_of_mem_minSet K hR hlam y hx₁ hx₂
  rw [LinearMap.mem_ker] at hker
  change K (x₁ - x₂) = 0 at hker
  rw [map_sub, sub_eq_zero] at hker
  exact hker

/-- The difference of any two isotropic TV minimizers lies in `ker K` when `0 ≤ lam`. -/
theorem sub_mem_ker_of_mem_minSet_totalVariation {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 ≤ lam) (y : SinoVec m)
    {x₁ x₂ : ImageVec n}
    (hx₁ : x₁ ∈ minSet (variationalObj K (totalVariation Dh Dv) lam y))
    (hx₂ : x₂ ∈ minSet (variationalObj K (totalVariation Dh Dv) lam y)) :
    x₁ - x₂ ∈ LinearMap.ker K.toLinearMap :=
  sub_mem_ker_of_mem_minSet K (convexOn_totalVariation Dh Dv) hlam y hx₁ hx₂

/-- The difference of any two weighted TV minimizers lies in `ker K` when `0 ≤ lam` and
`∀ i, 0 ≤ w.ofLp i`. -/
theorem sub_mem_ker_of_mem_minSet_weightedObjective {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ImageVec n} (hw : ∀ i, 0 ≤ w.ofLp i) (y : SinoVec m) {x₁ x₂ : ImageVec n}
    (hx₁ : x₁ ∈ minSet (weightedObjective K Dh Dv lam w y))
    (hx₂ : x₂ ∈ minSet (weightedObjective K Dh Dv lam w y)) :
    x₁ - x₂ ∈ LinearMap.ker K.toLinearMap :=
  sub_mem_ker_of_mem_minSet K (convexOn_weightedTV Dh Dv hw) hlam y hx₁ hx₂

/-- If `lam ≠ 0`, two points with equal objective value and difference in `ker K` have the
same regularizer value. -/
theorem regularizer_eq_of_ker {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (R : ImageVec n → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (y : SinoVec m) {x₁ x₂ : ImageVec n}
    (hJ : variationalObj K R lam y x₁ = variationalObj K R lam y x₂)
    (hK : x₁ - x₂ ∈ LinearMap.ker K.toLinearMap) :
    R x₁ = R x₂ := by
  rw [LinearMap.mem_ker] at hK
  change K (x₁ - x₂) = 0 at hK
  rw [map_sub, sub_eq_zero] at hK
  have hfid : fidelity K y x₁ = fidelity K y x₂ := by
    rw [fidelity_def, fidelity_def, hK]
  rw [variationalObj_def, variationalObj_def, hfid] at hJ
  have hmul : lam * R x₁ = lam * R x₂ := add_left_cancel hJ
  exact mul_left_cancel₀ hlam hmul

/-- Any two minimizers of `variationalObj K R lam y` attain the same regularizer value when
`R` is convex and `0 < lam`. -/
theorem regularizer_eq_of_mem_minSet {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    {R : ImageVec n → ℝ} (hR : ConvexOn ℝ Set.univ R)
    {lam : ℝ} (hlam : 0 < lam) (y : SinoVec m) {x₁ x₂ : ImageVec n}
    (hx₁ : x₁ ∈ minSet (variationalObj K R lam y))
    (hx₂ : x₂ ∈ minSet (variationalObj K R lam y)) :
    R x₁ = R x₂ :=
  regularizer_eq_of_ker K R hlam.ne' y (eq_of_mem_minSet hx₁ hx₂)
    (sub_mem_ker_of_mem_minSet K hR hlam.le y hx₁ hx₂)

/-- Any two isotropic TV minimizers have equal `totalVariation` when `0 < lam`. -/
theorem totalVariation_eq_of_mem_minSet {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 < lam) (y : SinoVec m)
    {x₁ x₂ : ImageVec n}
    (hx₁ : x₁ ∈ minSet (variationalObj K (totalVariation Dh Dv) lam y))
    (hx₂ : x₂ ∈ minSet (variationalObj K (totalVariation Dh Dv) lam y)) :
    totalVariation Dh Dv x₁ = totalVariation Dh Dv x₂ :=
  regularizer_eq_of_mem_minSet K (convexOn_totalVariation Dh Dv) hlam y hx₁ hx₂

/-- Any two weighted TV minimizers have equal `weightedTV` when `0 < lam` and
`∀ i, 0 ≤ w.ofLp i`. -/
theorem weightedTV_eq_of_mem_minSet {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 < lam)
    {w : ImageVec n} (hw : ∀ i, 0 ≤ w.ofLp i) (y : SinoVec m) {x₁ x₂ : ImageVec n}
    (hx₁ : x₁ ∈ minSet (weightedObjective K Dh Dv lam w y))
    (hx₂ : x₂ ∈ minSet (weightedObjective K Dh Dv lam w y)) :
    weightedTV Dh Dv w x₁ = weightedTV Dh Dv w x₂ :=
  regularizer_eq_of_mem_minSet K (convexOn_weightedTV Dh Dv hw) hlam y hx₁ hx₂

/-! ### 2. Dual Subgradient Inner-Product Identity -/

/-- Exact pairing between the dual subgradient witness `dHat Dh Dv x` and `grad2D Dh Dv x` for
every `x : ImageVec n`. -/
theorem totalVariation_eq_inner_dHat {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) :
    totalVariation Dh Dv x = ⟪dHat Dh Dv x, grad2D Dh Dv x⟫_ℝ := by
  symm
  rw [PiLp.inner_apply, Fin.sum_univ_add]
  simp only [RCLike.inner_apply, conj_trivial, dHat_castAdd, dHat_natAdd, grad2D_castAdd,
    grad2D_natAdd]
  rw [← Finset.sum_add_distrib, totalVariation_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (gradMag Dh Dv x).ofLp i = 0
  · have hsq : (gradMag Dh Dv x).ofLp i ^ 2 = (Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 :=
      gradMag_sq Dh Dv x i
    rw [hi] at hsq
    have hdh : (Dh x).ofLp i = 0 := by
      nlinarith [sq_nonneg ((Dh x).ofLp i), sq_nonneg ((Dv x).ofLp i)]
    have hdv : (Dv x).ofLp i = 0 := by
      nlinarith [sq_nonneg ((Dh x).ofLp i), sq_nonneg ((Dv x).ofLp i)]
    simp [hdh, hdv]
  · have hsq : (gradMag Dh Dv x).ofLp i ^ 2 = (Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 :=
      gradMag_sq Dh Dv x i
    simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte]
    field_simp [hi]
    linarith

/-! ### 3. Flat-Gradient Subspace -/

/-- A pixel gradient magnitude vanishes iff both directional differences vanish there. -/
theorem gradMag_apply_eq_zero_iff {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (v : ImageVec n) (i : Fin n) :
    (gradMag Dh Dv v).ofLp i = 0 ↔ (Dh v).ofLp i = 0 ∧ (Dv v).ofLp i = 0 := by
  rw [gradMag_apply, Real.sqrt_eq_zero (by positivity),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]

/-- The flat-gradient index set $\bar{I}(\mathbf{x}_1) =
\{ i \in \mathrm{Fin}\, n \mid |\mathbf{D}\mathbf{x}_1|_i = 0 \}$. -/
noncomputable def flatIndexSet {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x₁ : ImageVec n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ (gradMag Dh Dv x₁).ofLp i = 0

/-- Definitional unfolding of `flatIndexSet`. -/
theorem flatIndexSet_def {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x₁ : ImageVec n) :
    flatIndexSet Dh Dv x₁ =
      (by classical exact Finset.univ.filter fun i ↦ (gradMag Dh Dv x₁).ofLp i = 0) := (rfl)

/-- Membership characterization for `flatIndexSet`. -/
@[simp, grind =]
theorem mem_flatIndexSet_iff {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x₁ : ImageVec n) (i : Fin n) :
    i ∈ flatIndexSet Dh Dv x₁ ↔ (gradMag Dh Dv x₁).ofLp i = 0 := by
  rw [flatIndexSet_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

/-- The flat-gradient subspace $S_1(\mathbf{x}_1) = \{ \mathbf{v} \in \mathbb{R}^n \mid
\forall i \in \bar{I}(\mathbf{x}_1),\, |\mathbf{D}\mathbf{v}|_i = 0 \}$.
Note: closure under linear combinations uses $|\mathbf{D}\mathbf{v}|_i = 0 \iff
(\mathbf{D}_h\mathbf{v})_i = 0 \land (\mathbf{D}_v\mathbf{v})_i = 0$ rather than linearity of
$|\mathbf{D}(\cdot)|_i$. -/
noncomputable def flatSubspace {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x₁ : ImageVec n) : Submodule ℝ (ImageVec n) where
  carrier := {v : ImageVec n | ∀ i ∈ flatIndexSet Dh Dv x₁, (gradMag Dh Dv v).ofLp i = 0}
  zero_mem' := fun i _ ↦ by simp [gradMag_apply]
  add_mem' {v w} hv hw i hi := by
    obtain ⟨hvh, hvv⟩ := (gradMag_apply_eq_zero_iff Dh Dv v i).mp (hv i hi)
    obtain ⟨hwh, hwv⟩ := (gradMag_apply_eq_zero_iff Dh Dv w i).mp (hw i hi)
    rw [gradMag_apply_eq_zero_iff]
    simp [map_add, hvh, hvv, hwh, hwv]
  smul_mem' c {v} hv i hi := by
    obtain ⟨hvh, hvv⟩ := (gradMag_apply_eq_zero_iff Dh Dv v i).mp (hv i hi)
    rw [gradMag_apply_eq_zero_iff]
    simp [map_smul, hvh, hvv]

/-- Carrier unfolding of `flatSubspace`. -/
theorem coe_flatSubspace {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n) (x₁ : ImageVec n) :
    (flatSubspace Dh Dv x₁ : Set (ImageVec n)) =
      {v : ImageVec n | ∀ i ∈ flatIndexSet Dh Dv x₁, (gradMag Dh Dv v).ofLp i = 0} := (rfl)

/-- Membership characterization for `flatSubspace`. -/
@[simp, grind =]
theorem mem_flatSubspace_iff {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x₁ v : ImageVec n) :
    v ∈ flatSubspace Dh Dv x₁ ↔
      ∀ i ∈ flatIndexSet Dh Dv x₁, (gradMag Dh Dv v).ofLp i = 0 := Iff.rfl

/-- Direct membership characterization for `flatSubspace` without `flatIndexSet`. -/
theorem mem_flatSubspace_iff' {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x₁ v : ImageVec n) :
    v ∈ flatSubspace Dh Dv x₁ ↔
      ∀ i : Fin n, (gradMag Dh Dv x₁).ofLp i = 0 → (gradMag Dh Dv v).ofLp i = 0 := by
  simp only [mem_flatSubspace_iff, mem_flatIndexSet_iff]

/-- The reference vector `x₁` lies in its own flat-gradient subspace `flatSubspace Dh Dv x₁`. -/
theorem mem_flatSubspace_self {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x₁ : ImageVec n) :
    x₁ ∈ flatSubspace Dh Dv x₁ := by
  rw [mem_flatSubspace_iff']
  exact fun _ h ↦ h

/-! ### 4. Uniqueness Theorem and Space-Variant Weighted Corollary -/

/-- Blockwise Euclidean norm of the dual witness `dHat Dh Dv x`: it equals `1` where
`|Dx|_i ≠ 0` and `1 / √2` where `|Dx|_i = 0`. -/
theorem norm_dualToBlock_dHat {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (x : ImageVec n) (i : Fin n) :
    ‖(dualToBlock n (dHat Dh Dv x)).ofLp i‖ =
      if (gradMag Dh Dv x).ofLp i ≠ 0 then (1 : ℝ) else 1 / Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]
  simp only [dualToBlock_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, dHat_castAdd, dHat_natAdd]
  split_ifs with hi
  · have hsq : (gradMag Dh Dv x).ofLp i ^ 2 = (Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2 :=
      gradMag_sq Dh Dv x i
    have hsum : ((Dh x).ofLp i / (gradMag Dh Dv x).ofLp i) ^ 2 +
        ((Dv x).ofLp i / (gradMag Dh Dv x).ofLp i) ^ 2 = 1 := by
      field_simp [hi]
      linarith
    rw [hsum, Real.sqrt_one]
  · have hsum : (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 / 2 := by norm_num
    rw [hsum, Real.sqrt_div (by norm_num), Real.sqrt_one]

/-- Pointwise uniqueness for isotropic TV minimizers under a dual-range certificate
`∃ z : SinoVec m, Dᵀ (dHat x₁) = Kᵀ z` and trivial intersection `ker K ⊓ flatSubspace = ⊥`. -/
theorem eq_of_mem_minSet_of_dual_cert {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 < lam) (y : SinoVec m)
    {x₁ x₂ : ImageVec n}
    (hx₁ : x₁ ∈ minSet (variationalObj K (totalVariation Dh Dv) lam y))
    (hi : ∃ z : SinoVec m, (grad2D Dh Dv).adjoint (dHat Dh Dv x₁) = K.adjoint z)
    (hii : LinearMap.ker K.toLinearMap ⊓ flatSubspace Dh Dv x₁ = ⊥)
    (hx₂ : x₂ ∈ minSet (variationalObj K (totalVariation Dh Dv) lam y)) :
    x₂ = x₁ := by
  by_cases hx₂S : x₂ ∈ flatSubspace Dh Dv x₁
  · have hker : x₁ - x₂ ∈ LinearMap.ker K.toLinearMap :=
      sub_mem_ker_of_mem_minSet_totalVariation K Dh Dv hlam.le y hx₁ hx₂
    have hsubS : x₁ - x₂ ∈ flatSubspace Dh Dv x₁ :=
      (flatSubspace Dh Dv x₁).sub_mem (mem_flatSubspace_self Dh Dv x₁) hx₂S
    have hbot : x₁ - x₂ ∈ (⊥ : Submodule ℝ (ImageVec n)) := by
      rw [← hii]
      exact ⟨hker, hsubS⟩
    rw [Submodule.mem_bot, sub_eq_zero] at hbot
    exact hbot.symm
  · exfalso
    rw [mem_flatSubspace_iff] at hx₂S
    push Not at hx₂S
    obtain ⟨i₀, hi₀_flat, hi₀_ne⟩ := hx₂S
    rw [mem_flatIndexSet_iff] at hi₀_flat
    have hi₀_pos : 0 < (gradMag Dh Dv x₂).ofLp i₀ :=
      lt_of_le_of_ne (gradMag_nonneg Dh Dv x₂ i₀) (Ne.symm hi₀_ne)
    obtain ⟨z, hz⟩ := hi
    have hKeq : K x₁ = K x₂ :=
      map_eq_of_mem_minSet K (convexOn_totalVariation Dh Dv) hlam.le y hx₁ hx₂
    have hTV_eq_inner : totalVariation Dh Dv x₁ = ⟪dHat Dh Dv x₁, grad2D Dh Dv x₂⟫_ℝ := by
      calc
        totalVariation Dh Dv x₁
            = ⟪dHat Dh Dv x₁, grad2D Dh Dv x₁⟫_ℝ := totalVariation_eq_inner_dHat Dh Dv x₁
        _ = ⟪(grad2D Dh Dv).adjoint (dHat Dh Dv x₁), x₁⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪K.adjoint z, x₁⟫_ℝ := by rw [hz]
        _ = ⟪z, K x₁⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪z, K x₂⟫_ℝ := by rw [hKeq]
        _ = ⟪K.adjoint z, x₂⟫_ℝ := by rw [ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪(grad2D Dh Dv).adjoint (dHat Dh Dv x₁), x₂⟫_ℝ := by rw [hz]
        _ = ⟪dHat Dh Dv x₁, grad2D Dh Dv x₂⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_left]
    have hinner_sum : ⟪dHat Dh Dv x₁, grad2D Dh Dv x₂⟫_ℝ =
        ∑ i : Fin n, ⟪(dualToBlock n (dHat Dh Dv x₁)).ofLp i,
          (gradBlock Dh Dv x₂).ofLp i⟫_ℝ := by
      rw [← dualToBlock_inner]
      have hgb : dualToBlock n (grad2D Dh Dv x₂) = gradBlock Dh Dv x₂ := rfl
      rw [hgb, PiLp.inner_apply]
    have hcs : ∀ i : Fin n,
        ⟪(dualToBlock n (dHat Dh Dv x₁)).ofLp i, (gradBlock Dh Dv x₂).ofLp i⟫_ℝ ≤
          ‖(dualToBlock n (dHat Dh Dv x₁)).ofLp i‖ * (gradMag Dh Dv x₂).ofLp i := fun i ↦ by
      rw [gradMag_eq_norm_gradBlock]
      exact real_inner_le_norm _ _
    have hnorm_le_one : ∀ i : Fin n, ‖(dualToBlock n (dHat Dh Dv x₁)).ofLp i‖ ≤ 1 := fun i ↦ by
      rw [norm_dualToBlock_dHat]
      split_ifs
      · exact le_rfl
      · have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        exact (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr hsqrt_gt.le
    have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        ‖(dualToBlock n (dHat Dh Dv x₁)).ofLp i‖ * (gradMag Dh Dv x₂).ofLp i ≤
          (gradMag Dh Dv x₂).ofLp i := fun i _ ↦ by
      calc
        ‖(dualToBlock n (dHat Dh Dv x₁)).ofLp i‖ * (gradMag Dh Dv x₂).ofLp i
            ≤ 1 * (gradMag Dh Dv x₂).ofLp i :=
          mul_le_mul_of_nonneg_right (hnorm_le_one i) (gradMag_nonneg Dh Dv x₂ i)
        _ = (gradMag Dh Dv x₂).ofLp i := one_mul _
    have hi₀_lt : ‖(dualToBlock n (dHat Dh Dv x₁)).ofLp i₀‖ * (gradMag Dh Dv x₂).ofLp i₀ <
        (gradMag Dh Dv x₂).ofLp i₀ := by
      have hnorm_i₀ : ‖(dualToBlock n (dHat Dh Dv x₁)).ofLp i₀‖ < 1 := by
        rw [norm_dualToBlock_dHat, ite_eq_right_iff.mpr (fun h ↦ absurd hi₀_flat h)]
        have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        exact (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr hsqrt_gt
      calc
        ‖(dualToBlock n (dHat Dh Dv x₁)).ofLp i₀‖ * (gradMag Dh Dv x₂).ofLp i₀
            < 1 * (gradMag Dh Dv x₂).ofLp i₀ :=
          mul_lt_mul_of_pos_right hnorm_i₀ hi₀_pos
        _ = (gradMag Dh Dv x₂).ofLp i₀ := one_mul _
    have hTV_lt : totalVariation Dh Dv x₁ < totalVariation Dh Dv x₂ := by
      calc
        totalVariation Dh Dv x₁
            = ∑ i : Fin n, ⟪(dualToBlock n (dHat Dh Dv x₁)).ofLp i,
                (gradBlock Dh Dv x₂).ofLp i⟫_ℝ := hTV_eq_inner.trans hinner_sum
        _ ≤ ∑ i : Fin n,
              ‖(dualToBlock n (dHat Dh Dv x₁)).ofLp i‖ * (gradMag Dh Dv x₂).ofLp i :=
          Finset.sum_le_sum fun i _ ↦ hcs i
        _ < ∑ i : Fin n, (gradMag Dh Dv x₂).ofLp i :=
          Finset.sum_lt_sum hterm_le ⟨i₀, Finset.mem_univ i₀, hi₀_lt⟩
        _ = totalVariation Dh Dv x₂ := (totalVariation_eq_sum Dh Dv x₂).symm
    have hTV_eq := totalVariation_eq_of_mem_minSet K Dh Dv hlam y hx₁ hx₂
    linarith

/-- Uniqueness of the isotropic TV minimizer (`minSet = {x₁}`) under the dual-range
certificate and `ker K ⊓ flatSubspace Dh Dv x₁ = ⊥`. -/
theorem minSet_eq_singleton_of_dual_cert {m n : ℕ} (K : ImageVec n →L[ℝ] SinoVec m)
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {lam : ℝ} (hlam : 0 < lam) (y : SinoVec m)
    {x₁ : ImageVec n}
    (hx₁ : x₁ ∈ minSet (variationalObj K (totalVariation Dh Dv) lam y))
    (hi : ∃ z : SinoVec m, (grad2D Dh Dv).adjoint (dHat Dh Dv x₁) = K.adjoint z)
    (hii : LinearMap.ker K.toLinearMap ⊓ flatSubspace Dh Dv x₁ = ⊥) :
    minSet (variationalObj K (totalVariation Dh Dv) lam y) = {x₁} :=
  Set.eq_singleton_iff_unique_mem.mpr
    ⟨hx₁, fun _ hx₂ ↦ eq_of_mem_minSet_of_dual_cert K Dh Dv hlam y hx₁ hi hii hx₂⟩

/-- When weights are nonnegative, `totalVariation (weightedComp w Dh) (weightedComp w Dv)`
equals `weightedTV Dh Dv w`. -/
theorem totalVariation_weightedComp_eq_weightedTV {n : ℕ}
    (Dh Dv : ImageVec n →L[ℝ] ImageVec n) {w : ImageVec n} (hw : ∀ i, 0 ≤ w.ofLp i)
    (x : ImageVec n) :
    totalVariation (weightedComp w Dh) (weightedComp w Dv) x = weightedTV Dh Dv w x := by
  rw [totalVariation_def]
  exact groupL21Norm_weightedGrad_eq_weightedTV Dh Dv hw x

/-- When weights are nonnegative, `weightedObjective` coincides with `variationalObj` using
the weighted gradient operators `(weightedComp w Dh, weightedComp w Dv)`. -/
theorem weightedObjective_eq_variationalObj_weightedComp {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    (lam : ℝ) {w : ImageVec n} (hw : ∀ i, 0 ≤ w.ofLp i) (y : SinoVec m) :
    weightedObjective K Dh Dv lam w y =
      variationalObj K (totalVariation (weightedComp w Dh) (weightedComp w Dv)) lam y := by
  ext x
  rw [weightedObjective_def, variationalObj_def,
    totalVariation_weightedComp_eq_weightedTV Dh Dv hw x]

/-- Pointwise uniqueness for space-variant weighted TV minimizers when weights are
nonnegative, `0 < lam`, and the weighted operator `weightedGrad Dh Dv w` satisfies the
dual-range and trivial-intersection hypotheses. -/
theorem eq_of_mem_minSet_weightedObjective_of_dual_cert {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam : ℝ} (hlam : 0 < lam) {w : ImageVec n} (hw : ∀ i, 0 ≤ w.ofLp i) (y : SinoVec m)
    {x₁ x₂ : ImageVec n}
    (hx₁ : x₁ ∈ minSet (weightedObjective K Dh Dv lam w y))
    (hi : ∃ z : SinoVec m,
      (weightedGrad Dh Dv w).adjoint (dHat (weightedComp w Dh) (weightedComp w Dv) x₁) =
        K.adjoint z)
    (hii : LinearMap.ker K.toLinearMap ⊓
      flatSubspace (weightedComp w Dh) (weightedComp w Dv) x₁ = ⊥)
    (hx₂ : x₂ ∈ minSet (weightedObjective K Dh Dv lam w y)) :
    x₂ = x₁ := by
  rw [weightedObjective_eq_variationalObj_weightedComp K Dh Dv lam hw y] at hx₁ hx₂
  exact eq_of_mem_minSet_of_dual_cert K (weightedComp w Dh) (weightedComp w Dv) hlam y
    hx₁ hi hii hx₂

/-- Uniqueness corollary for the space-variant weighted TV model (`minSet = {x₁}`) when
weights are nonnegative and `0 < lam`. -/
theorem weightedObjective_minSet_eq_singleton_of_dual_cert {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam : ℝ} (hlam : 0 < lam) {w : ImageVec n} (hw : ∀ i, 0 ≤ w.ofLp i) (y : SinoVec m)
    {x₁ : ImageVec n}
    (hx₁ : x₁ ∈ minSet (weightedObjective K Dh Dv lam w y))
    (hi : ∃ z : SinoVec m,
      (weightedGrad Dh Dv w).adjoint (dHat (weightedComp w Dh) (weightedComp w Dv) x₁) =
        K.adjoint z)
    (hii : LinearMap.ker K.toLinearMap ⊓
      flatSubspace (weightedComp w Dh) (weightedComp w Dv) x₁ = ⊥) :
    minSet (weightedObjective K Dh Dv lam w y) = {x₁} :=
  Set.eq_singleton_iff_unique_mem.mpr
    ⟨hx₁, fun _ hx₂ ↦
      eq_of_mem_minSet_weightedObjective_of_dual_cert K Dh Dv hlam hw y hx₁ hi hii hx₂⟩

/-- Coordinatewise gradient magnitude scales by `w_i` when `0 ≤ w_i`. -/
theorem gradMag_weightedComp_of_nonneg {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {w : ImageVec n} (hw : ∀ i, 0 ≤ w.ofLp i) (x : ImageVec n) (i : Fin n) :
    (gradMag (weightedComp w Dh) (weightedComp w Dv) x).ofLp i =
      w.ofLp i * (gradMag Dh Dv x).ofLp i := by
  rw [gradMag_apply, gradMag_apply, weightedComp_apply, weightedComp_apply]
  rw [show (w.ofLp i * (Dh x).ofLp i) ^ 2 + (w.ofLp i * (Dv x).ofLp i) ^ 2 =
      w.ofLp i ^ 2 * ((Dh x).ofLp i ^ 2 + (Dv x).ofLp i ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw i)]

/-- Strictly positive weights preserve the flat-gradient index set `flatIndexSet`. -/
theorem flatIndexSet_weightedComp_eq {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {w : ImageVec n} (hw : ∀ i, 0 < w.ofLp i) (x₁ : ImageVec n) :
    flatIndexSet (weightedComp w Dh) (weightedComp w Dv) x₁ = flatIndexSet Dh Dv x₁ := by
  ext i
  rw [mem_flatIndexSet_iff, mem_flatIndexSet_iff,
    gradMag_weightedComp_of_nonneg Dh Dv (fun j ↦ (hw j).le) x₁ i, mul_eq_zero]
  exact or_iff_right (hw i).ne'

/-- Strictly positive weights preserve the flat-gradient subspace `flatSubspace`. -/
theorem flatSubspace_weightedComp_eq {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {w : ImageVec n} (hw : ∀ i, 0 < w.ofLp i) (x₁ : ImageVec n) :
    flatSubspace (weightedComp w Dh) (weightedComp w Dv) x₁ = flatSubspace Dh Dv x₁ := by
  ext v
  rw [mem_flatSubspace_iff', mem_flatSubspace_iff']
  constructor <;> intro h i hi
  · have hiw : (gradMag (weightedComp w Dh) (weightedComp w Dv) x₁).ofLp i = 0 := by
      rw [gradMag_weightedComp_of_nonneg Dh Dv (fun j ↦ (hw j).le) x₁ i, hi, mul_zero]
    have hv := h i hiw
    rw [gradMag_weightedComp_of_nonneg Dh Dv (fun j ↦ (hw j).le) v i, mul_eq_zero] at hv
    exact hv.resolve_left (hw i).ne'
  · rw [gradMag_weightedComp_of_nonneg Dh Dv (fun j ↦ (hw j).le) x₁ i, mul_eq_zero] at hi
    have hxi : (gradMag Dh Dv x₁).ofLp i = 0 := hi.resolve_left (hw i).ne'
    rw [gradMag_weightedComp_of_nonneg Dh Dv (fun j ↦ (hw j).le) v i, h i hxi, mul_zero]

/-- Strictly positive weights preserve the dual witness vector `dHat`. -/
theorem dHat_weightedComp_eq {n : ℕ} (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {w : ImageVec n} (hw : ∀ i, 0 < w.ofLp i) (x₁ : ImageVec n) :
    dHat (weightedComp w Dh) (weightedComp w Dv) x₁ = dHat Dh Dv x₁ := by
  apply WithLp.ofLp_injective
  funext k
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
  · rw [dHat_castAdd, dHat_castAdd, weightedComp_apply,
      gradMag_weightedComp_of_nonneg Dh Dv (fun j ↦ (hw j).le) x₁ i]
    by_cases hi : (gradMag Dh Dv x₁).ofLp i = 0
    · simp only [hi, mul_zero, ne_eq, not_true_eq_false, ↓reduceIte]
    · have hmul : w.ofLp i * (gradMag Dh Dv x₁).ofLp i ≠ 0 :=
        mul_ne_zero (hw i).ne' hi
      simp only [hi, hmul, ne_eq, not_false_eq_true, ↓reduceIte]
      exact mul_div_mul_left _ _ (hw i).ne'
  · rw [dHat_natAdd, dHat_natAdd, weightedComp_apply,
      gradMag_weightedComp_of_nonneg Dh Dv (fun j ↦ (hw j).le) x₁ i]
    by_cases hi : (gradMag Dh Dv x₁).ofLp i = 0
    · simp only [hi, mul_zero, ne_eq, not_true_eq_false, ↓reduceIte]
    · have hmul : w.ofLp i * (gradMag Dh Dv x₁).ofLp i ≠ 0 :=
        mul_ne_zero (hw i).ne' hi
      simp only [hi, hmul, ne_eq, not_false_eq_true, ↓reduceIte]
      exact mul_div_mul_left _ _ (hw i).ne'

/-- Uniqueness corollary for the space-variant weighted TV model under strictly positive
weights `∀ i, 0 < w.ofLp i`, phrased directly with `flatSubspace Dh Dv x₁` and
`dHat Dh Dv x₁`. -/
theorem weightedObjective_minSet_eq_singleton_of_pos {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam : ℝ} (hlam : 0 < lam) {w : ImageVec n} (hw : ∀ i, 0 < w.ofLp i) (y : SinoVec m)
    {x₁ : ImageVec n}
    (hx₁ : x₁ ∈ minSet (weightedObjective K Dh Dv lam w y))
    (hi : ∃ z : SinoVec m, (weightedGrad Dh Dv w).adjoint (dHat Dh Dv x₁) = K.adjoint z)
    (hii : LinearMap.ker K.toLinearMap ⊓ flatSubspace Dh Dv x₁ = ⊥) :
    minSet (weightedObjective K Dh Dv lam w y) = {x₁} := by
  rw [← dHat_weightedComp_eq Dh Dv hw x₁] at hi
  rw [← flatSubspace_weightedComp_eq Dh Dv hw x₁] at hii
  exact weightedObjective_minSet_eq_singleton_of_dual_cert K Dh Dv hlam
    (fun i ↦ (hw i).le) y hx₁ hi hii

/-- Existence and uniqueness (`∃!`) of the constrained global minimizer of `weightedObjective`
under strictly positive weights `∀ i, 0 < w.ofLp i` and the dual-range and trivial-intersection
hypotheses at `x₁ ∈ minSet`. -/
theorem existsUnique_mem_minSet_weightedObjective_of_pos {m n : ℕ}
    (K : ImageVec n →L[ℝ] SinoVec m) (Dh Dv : ImageVec n →L[ℝ] ImageVec n)
    {lam : ℝ} (hlam : 0 < lam) {w : ImageVec n} (hw : ∀ i, 0 < w.ofLp i) (y : SinoVec m)
    {x₁ : ImageVec n}
    (hx₁ : x₁ ∈ minSet (weightedObjective K Dh Dv lam w y))
    (hi : ∃ z : SinoVec m, (weightedGrad Dh Dv w).adjoint (dHat Dh Dv x₁) = K.adjoint z)
    (hii : LinearMap.ker K.toLinearMap ⊓ flatSubspace Dh Dv x₁ = ⊥) :
    ∃! x : ImageVec n, x ∈ minSet (weightedObjective K Dh Dv lam w y) := by
  have huniq := weightedObjective_minSet_eq_singleton_of_pos K Dh Dv hlam hw y hx₁ hi hii
  exact ⟨x₁, hx₁, fun _ h ↦ (Set.eq_singleton_iff_unique_mem.mp huniq).2 _ h⟩

end Papers.arxiv_2404_16900
