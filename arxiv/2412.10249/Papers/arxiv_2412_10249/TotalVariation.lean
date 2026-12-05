module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Perelli, Carola-Bibiane
   Schonlieb, Matthias J. Ehrhardt, "Stochastic Multiresolution Image Sketching for Inverse
   Imaging Problems", arXiv:2412.10249, https://arxiv.org/abs/2412.10249. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alessandro Perelli, Carola-Bibiane Schönlieb, and Matthias J. Ehrhardt,
"Stochastic Multiresolution Image Sketching for Inverse Imaging Problems",
arXiv:2412.10249 (v1), https://arxiv.org/abs/2412.10249.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv_2412_10249/README.md.
-/

public import Papers.arxiv_2412_10249.Multiresolution
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Convex.Strong

/-!
# Discrete 2D Isotropic Total Variation and PDHG Parameter Schedule

This module formalizes the discrete two-dimensional isotropic total-variation regularizer with
non-negativity constraint, its non-strong convexity, and the primal-dual hybrid gradient (PDHG)
parameter schedule from `arXiv:2412.10249v1` in `namespace Papers.arxiv_2412_10249`.

## Main declarations

* `horizDiffOp`, `vertDiffOp`, `tvSeminorm`, `tvNonnegRegularizer`: discrete forward-difference
  operators, isotropic `ℓ_{1,2}` total-variation seminorm, and non-negativity-constrained TV
  regularizer, with properness (`isProper_tvNonnegRegularizer`), epigraph convexity
  (`convex_epigraph_tvNonnegRegularizer`), lower semicontinuity
  (`lowerSemicontinuous_tvNonnegRegularizer`), and failure of `μ`-strong convexity for every
  `0 < μ` (`not_convex_epigraph_tvNonnegRegularizer_sub_quad`, `not_strongConvexOn_tvSeminorm`).
* `pdhgKappa`, `pdhgSigma`, `pdhgTau`, `pdhgTheta`,
  `pdhgTheta_mul_pdhgSigma_mul_pdhgTau_mul_sq`: optimal PDHG parameter schedule and exact step-size
  product identity `θ σ τ ‖K‖² = ρ²`.

## Source correspondence

Read against `arXiv:2412.10249v1`:

* `Sec4_Simulations_Results.tex`, Section 4.5 (lines 262–265):
  `horizDiffOp`, `vertDiffOp`, `tvSeminorm`, `tvNonnegRegularizer`,
  `isProper_tvNonnegRegularizer`, `convex_epigraph_tvNonnegRegularizer`,
  `lowerSemicontinuous_tvNonnegRegularizer`, `not_convex_epigraph_tvNonnegRegularizer_sub_quad`,
  `not_strongConvexOn_tvSeminorm`.
* `Sec4_Simulations_Results.tex`, Section 5 (lines 411–414):
  `pdhgKappa`, `pdhgSigma`, `pdhgTau`, `pdhgTheta`, `one_lt_pdhgKappa`, `pdhgSigma_pos`,
  `pdhgTau_pos`, `pdhgTheta_mem_Ioo`, `pdhgTheta_mul_pdhgSigma_mul_pdhgTau_mul_sq`,
  `pdhgTheta_mul_pdhgSigma_mul_pdhgTau_mul_sq_lt_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2412_10249

/-! ### Discrete 2D isotropic total variation with non-negativity constraint -/

private def horizDiffLinear (N : ℕ) :
    EuclideanSpace ℝ (Fin (N * N)) →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin N) where
  toFun x := WithLp.toLp 2 fun p ↦
    if hc : p.2.val + 1 < N then
      imageMatricize N x (p.1, ⟨p.2.val + 1, hc⟩) - imageMatricize N x p
    else 0
  map_add' x y := by
    ext p
    simp only [PiLp.add_apply, map_add]
    split_ifs <;> ring
  map_smul' a x := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]
    split_ifs <;> ring

private def vertDiffLinear (N : ℕ) :
    EuclideanSpace ℝ (Fin (N * N)) →ₗ[ℝ] EuclideanSpace ℝ (Fin N × Fin N) where
  toFun x := WithLp.toLp 2 fun p ↦
    if hr : p.1.val + 1 < N then
      imageMatricize N x (⟨p.1.val + 1, hr⟩, p.2) - imageMatricize N x p
    else 0
  map_add' x y := by
    ext p
    simp only [PiLp.add_apply, map_add]
    split_ifs <;> ring
  map_smul' a x := by
    ext p
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]
    split_ifs <;> ring

/-- Discrete horizontal forward-difference operator on vectorized `N × N` images with homogeneous
Neumann (zero-flux) boundary condition at the right edge `p.2 + 1 = N`. -/
def horizDiffOp (N : ℕ) :
    EuclideanSpace ℝ (Fin (N * N)) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin N) :=
  (horizDiffLinear N).toContinuousLinearMap

@[simp, grind =]
theorem horizDiffOp_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin (N * N))) (p : Fin N × Fin N) :
    horizDiffOp N x p =
      if hc : p.2.val + 1 < N then
        imageMatricize N x (p.1, ⟨p.2.val + 1, hc⟩) - imageMatricize N x p
      else 0 := by
  unfold horizDiffOp horizDiffLinear
  rfl

/-- Discrete vertical forward-difference operator on vectorized `N × N` images with homogeneous
Neumann (zero-flux) boundary condition at the bottom edge `p.1 + 1 = N`. -/
def vertDiffOp (N : ℕ) :
    EuclideanSpace ℝ (Fin (N * N)) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin N) :=
  (vertDiffLinear N).toContinuousLinearMap

@[simp, grind =]
theorem vertDiffOp_apply (N : ℕ) (x : EuclideanSpace ℝ (Fin (N * N))) (p : Fin N × Fin N) :
    vertDiffOp N x p =
      if hr : p.1.val + 1 < N then
        imageMatricize N x (⟨p.1.val + 1, hr⟩, p.2) - imageMatricize N x p
      else 0 := by
  unfold vertDiffOp vertDiffLinear
  rfl

/-- Discrete two-dimensional isotropic total-variation seminorm
`‖∇x‖_{1,2} = ∑_{p} √((∇₁ x)_p² + (∇₂ x)_p²)` on vectorized `N × N` images. -/
def tvSeminorm (N : ℕ) (x : EuclideanSpace ℝ (Fin (N * N))) : ℝ :=
  ∑ p : Fin N × Fin N, Real.sqrt ((horizDiffOp N x p) ^ 2 + (vertDiffOp N x p) ^ 2)

/-- Defining pixelwise sum formula for `tvSeminorm`. -/
theorem tvSeminorm_def (N : ℕ) (x : EuclideanSpace ℝ (Fin (N * N))) :
    tvSeminorm N x =
      ∑ p : Fin N × Fin N, Real.sqrt ((horizDiffOp N x p) ^ 2 + (vertDiffOp N x p) ^ 2) := by
  unfold tvSeminorm
  rfl

@[simp, grind =]
theorem tvSeminorm_zero (N : ℕ) : tvSeminorm N 0 = 0 := by
  simp [tvSeminorm]

/-- The isotropic total-variation seminorm is everywhere non-negative. -/
theorem tvSeminorm_nonneg (N : ℕ) (x : EuclideanSpace ℝ (Fin (N * N))) :
    0 ≤ tvSeminorm N x :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

private lemma pixelGrad_norm_eq (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Triangle inequality for the discrete isotropic total-variation seminorm. -/
theorem tvSeminorm_add_le (N : ℕ) (x y : EuclideanSpace ℝ (Fin (N * N))) :
    tvSeminorm N (x + y) ≤ tvSeminorm N x + tvSeminorm N y := by
  rw [tvSeminorm_def, tvSeminorm_def, tvSeminorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  let gx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![horizDiffOp N x p, vertDiffOp N x p]
  let gy : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![horizDiffOp N y p, vertDiffOp N y p]
  have hsum : (WithLp.toLp 2 ![horizDiffOp N (x + y) p, vertDiffOp N (x + y) p] :
      EuclideanSpace ℝ (Fin 2)) = gx + gy := by
    ext idx
    fin_cases idx <;> simp [gx, gy]
  rw [← pixelGrad_norm_eq, ← pixelGrad_norm_eq, ← pixelGrad_norm_eq, hsum]
  exact norm_add_le gx gy

/-- Absolute homogeneity of the discrete isotropic total-variation seminorm. -/
theorem tvSeminorm_smul (N : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin (N * N))) :
    tvSeminorm N (c • x) = |c| * tvSeminorm N x := by
  rw [tvSeminorm_def, tvSeminorm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let gx : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![horizDiffOp N x p, vertDiffOp N x p]
  have hsmul : (WithLp.toLp 2 ![horizDiffOp N (c • x) p, vertDiffOp N (c • x) p] :
      EuclideanSpace ℝ (Fin 2)) = c • gx := by
    ext idx
    fin_cases idx <;> simp [gx]
  rw [← pixelGrad_norm_eq, ← pixelGrad_norm_eq, hsmul, norm_smul, Real.norm_eq_abs]

/-- Continuity of the discrete isotropic total-variation seminorm on
`EuclideanSpace ℝ (Fin (N * N))`. -/
theorem continuous_tvSeminorm (N : ℕ) : Continuous (tvSeminorm N) := by
  unfold tvSeminorm
  refine Finset.induction_on Finset.univ (by simpa using continuous_const) ?_
  intro p s hp ih
  simp_rw [Finset.sum_insert hp]
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin (N * N)) ↦ horizDiffOp N x p :=
    (PiLp.continuous_apply 2 _ p).comp (horizDiffOp N).continuous
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin (N * N)) ↦ vertDiffOp N x p :=
    (PiLp.continuous_apply 2 _ p).comp (vertDiffOp N).continuous
  exact (Real.continuous_sqrt.comp ((h1.pow 2).add (h2.pow 2))).add ih

/-- Every spatially constant vectorized image lies in the kernel of `tvSeminorm N`. -/
theorem tvSeminorm_const (N : ℕ) (c : ℝ) :
    tvSeminorm N (WithLp.toLp 2 fun _ : Fin (N * N) ↦ c) = 0 := by
  rw [tvSeminorm_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hh : horizDiffOp N (WithLp.toLp 2 fun _ : Fin (N * N) ↦ c) p = 0 := by
    rw [horizDiffOp_apply]
    split_ifs <;> simp
  have hv : vertDiffOp N (WithLp.toLp 2 fun _ : Fin (N * N) ↦ c) p = 0 := by
    rw [vertDiffOp_apply]
    split_ifs <;> simp
  simp [hh, hv]

/-- Extended-real isotropic total-variation regularizer with pixelwise non-negativity constraint:
`g(x) = μg * tvSeminorm N x + χ_{≥ 0}(x)`, taking value `⊤` outside the non-negative orthant. -/
def tvNonnegRegularizer (N : ℕ) (μg : ℝ) (x : EuclideanSpace ℝ (Fin (N * N))) : EReal := by
  classical exact
    if ∀ idx : Fin (N * N), 0 ≤ x idx then ((μg * tvSeminorm N x : ℝ) : EReal) else ⊤

/-- Defining `ite` formula for `tvNonnegRegularizer`. -/
theorem tvNonnegRegularizer_def (N : ℕ) (μg : ℝ) (x : EuclideanSpace ℝ (Fin (N * N))) :
    tvNonnegRegularizer N μg x =
      @ite EReal (∀ idx : Fin (N * N), 0 ≤ x idx) (Classical.propDecidable _)
        ((μg * tvSeminorm N x : ℝ) : EReal) ⊤ := by
  unfold tvNonnegRegularizer
  congr

@[simp, grind =]
theorem tvNonnegRegularizer_of_nonneg {N : ℕ} {μg : ℝ} {x : EuclideanSpace ℝ (Fin (N * N))}
    (hx : ∀ idx : Fin (N * N), 0 ≤ x idx) :
    tvNonnegRegularizer N μg x = ((μg * tvSeminorm N x : ℝ) : EReal) := by
  rw [tvNonnegRegularizer_def]
  split_ifs
  rfl

@[simp, grind =]
theorem tvNonnegRegularizer_of_not_nonneg {N : ℕ} {μg : ℝ} {x : EuclideanSpace ℝ (Fin (N * N))}
    (hx : ¬ ∀ idx : Fin (N * N), 0 ≤ x idx) :
    tvNonnegRegularizer N μg x = ⊤ := by
  rw [tvNonnegRegularizer_def]
  split_ifs
  rfl

/-- The non-negativity-constrained total-variation regularizer `tvNonnegRegularizer N μg` is a
proper extended-real functional. -/
theorem isProper_tvNonnegRegularizer (N : ℕ) (μg : ℝ) :
    TauCeti.IsProper (tvNonnegRegularizer N μg) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun x ↦ ?_, 0, ?_⟩
  · by_cases hx : ∀ idx : Fin (N * N), 0 ≤ x idx
    · rw [tvNonnegRegularizer_of_nonneg hx]
      exact EReal.coe_ne_bot _
    · rw [tvNonnegRegularizer_of_not_nonneg hx]
      exact top_ne_bot
  · have h0 : ∀ idx : Fin (N * N), 0 ≤ (0 : EuclideanSpace ℝ (Fin (N * N))) idx := fun _ ↦ le_rfl
    rw [tvNonnegRegularizer_of_nonneg h0]
    exact EReal.coe_ne_top _

/-- For `0 ≤ μg`, `tvNonnegRegularizer N μg` has a convex real epigraph. -/
theorem convex_epigraph_tvNonnegRegularizer (N : ℕ) {μg : ℝ} (hμg : 0 ≤ μg) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin (N * N)) × ℝ | tvNonnegRegularizer N μg p.1 ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hp₁ hp₂ ⊢
  have hx₁ : ∀ idx : Fin (N * N), 0 ≤ p₁.1 idx := by
    by_contra hnot
    rw [tvNonnegRegularizer_of_not_nonneg hnot, top_le_iff] at hp₁
    exact EReal.coe_ne_top _ hp₁
  have hx₂ : ∀ idx : Fin (N * N), 0 ≤ p₂.1 idx := by
    by_contra hnot
    rw [tvNonnegRegularizer_of_not_nonneg hnot, top_le_iff] at hp₂
    exact EReal.coe_ne_top _ hp₂
  rw [tvNonnegRegularizer_of_nonneg hx₁, EReal.coe_le_coe_iff] at hp₁
  rw [tvNonnegRegularizer_of_nonneg hx₂, EReal.coe_le_coe_iff] at hp₂
  have hx_comb : ∀ idx : Fin (N * N), 0 ≤ (a • p₁ + b • p₂).1 idx := fun idx ↦ by
    simp only [Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx₁ idx)) (mul_nonneg hb (hx₂ idx))
  rw [tvNonnegRegularizer_of_nonneg hx_comb]
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    EReal.coe_le_coe_iff]
  have htv : tvSeminorm N (a • p₁.1 + b • p₂.1) ≤
      a * tvSeminorm N p₁.1 + b * tvSeminorm N p₂.1 := by
    calc tvSeminorm N (a • p₁.1 + b • p₂.1)
        ≤ tvSeminorm N (a • p₁.1) + tvSeminorm N (b • p₂.1) := tvSeminorm_add_le N _ _
      _ = a * tvSeminorm N p₁.1 + b * tvSeminorm N p₂.1 := by
          rw [tvSeminorm_smul, tvSeminorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc μg * tvSeminorm N (a • p₁.1 + b • p₂.1)
      ≤ μg * (a * tvSeminorm N p₁.1 + b * tvSeminorm N p₂.1) :=
        mul_le_mul_of_nonneg_left htv hμg
    _ = a * (μg * tvSeminorm N p₁.1) + b * (μg * tvSeminorm N p₂.1) := by ring
    _ ≤ a * p₁.2 + b * p₂.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb)

/-- Lower semicontinuity of `tvNonnegRegularizer N μg` on `EuclideanSpace ℝ (Fin (N * N))`. -/
theorem lowerSemicontinuous_tvNonnegRegularizer (N : ℕ) (μg : ℝ) :
    LowerSemicontinuous (tvNonnegRegularizer N μg) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  have hΩ_closed : IsClosed {x : EuclideanSpace ℝ (Fin (N * N)) | ∀ idx, 0 ≤ x idx} := by
    have hEq : {x : EuclideanSpace ℝ (Fin (N * N)) | ∀ idx, 0 ≤ x idx} =
        ⋂ idx : Fin (N * N), {x | 0 ≤ x idx} := by ext x; simp
    rw [hEq]
    exact isClosed_iInter fun idx ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ idx)
  have hu_cont : Continuous fun x : EuclideanSpace ℝ (Fin (N * N)) ↦ μg * tvSeminorm N x :=
    continuous_const.mul (continuous_tvSeminorm N)
  intro y
  induction y using EReal.rec with
  | bot =>
    have hEmpty : tvNonnegRegularizer N μg ⁻¹' Set.Iic ⊥ = ∅ := by
      ext x
      simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      exact (isProper_tvNonnegRegularizer N μg).ne_bot x
    rw [hEmpty]
    exact isClosed_empty
  | top =>
    have hUniv : tvNonnegRegularizer N μg ⁻¹' Set.Iic ⊤ = Set.univ := by
      ext x
      simp
    rw [hUniv]
    exact isClosed_univ
  | coe r =>
    have hInter : tvNonnegRegularizer N μg ⁻¹' Set.Iic (r : EReal) =
        {x | ∀ idx, 0 ≤ x idx} ∩ {x | μg * tvSeminorm N x ≤ r} := by
      ext x
      simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
      by_cases hx : ∀ idx, 0 ≤ x idx
      · rw [tvNonnegRegularizer_of_nonneg hx, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
      · rw [tvNonnegRegularizer_of_not_nonneg hx]
        simp [hx]
    rw [hInter]
    exact hΩ_closed.inter (isClosed_le hu_cont continuous_const)

/-- For any nonempty grid (`[NeZero N]`) and any positive modulus `0 < μ`, subtracting the
quadratic `(μ / 2) ‖x‖²` from `tvNonnegRegularizer N μg` destroys epigraph convexity: `TV + χ_{≥ 0}`
is flat along the ray of non-negative constant images and hence is not `μ`-strongly convex. -/
theorem not_convex_epigraph_tvNonnegRegularizer_sub_quad (N : ℕ) [NeZero N] (μg : ℝ) {μ : ℝ}
    (hμ : 0 < μ) :
    ¬ Convex ℝ {p : EuclideanSpace ℝ (Fin (N * N)) × ℝ |
      tvNonnegRegularizer N μg p.1 - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
  intro hconv
  let ones : EuclideanSpace ℝ (Fin (N * N)) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have h0_nn : ∀ idx : Fin (N * N), 0 ≤ (0 : EuclideanSpace ℝ (Fin (N * N))) idx := fun _ ↦ le_rfl
  have h1_nn : ∀ idx : Fin (N * N), 0 ≤ ones idx := fun _ ↦ zero_le_one
  have hhalf_nn : ∀ idx : Fin (N * N), 0 ≤ ((2⁻¹ : ℝ) • ones) idx := fun _ ↦ by
    simp only [ones, PiLp.smul_apply, smul_eq_mul]
    norm_num
  have hp₀ : ((0 : EuclideanSpace ℝ (Fin (N * N))), (0 : ℝ)) ∈
      {p : EuclideanSpace ℝ (Fin (N * N)) × ℝ |
        tvNonnegRegularizer N μg p.1 - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    rw [mem_ofPred_eq]
    dsimp only
    rw [tvNonnegRegularizer_of_nonneg h0_nn, tvSeminorm_zero, mul_zero, norm_zero]
    norm_num
  have hp₁ : (ones, -(μ / 2 * ‖ones‖ ^ 2)) ∈
      {p : EuclideanSpace ℝ (Fin (N * N)) × ℝ |
        tvNonnegRegularizer N μg p.1 - ((μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    rw [mem_ofPred_eq]
    dsimp only
    rw [tvNonnegRegularizer_of_nonneg h1_nn, tvSeminorm_const, mul_zero, EReal.coe_zero,
      zero_sub, ← EReal.coe_neg]
  have hmid := hconv hp₀ hp₁ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num)
  rw [mem_ofPred_eq] at hmid
  have hfst : ((2⁻¹ : ℝ) • ((0 : EuclideanSpace ℝ (Fin (N * N))), (0 : ℝ)) +
      (2⁻¹ : ℝ) • (ones, -(μ / 2 * ‖ones‖ ^ 2))).1 = (2⁻¹ : ℝ) • ones := by
    simp
  have hsnd : ((2⁻¹ : ℝ) • ((0 : EuclideanSpace ℝ (Fin (N * N))), (0 : ℝ)) +
      (2⁻¹ : ℝ) • (ones, -(μ / 2 * ‖ones‖ ^ 2))).2 = -(μ / 4 * ‖ones‖ ^ 2) := by
    simp
    ring
  rw [hfst, hsnd] at hmid
  have htv_half : tvSeminorm N ((2⁻¹ : ℝ) • ones) = 0 := by
    rw [tvSeminorm_smul, tvSeminorm_const, mul_zero]
  rw [tvNonnegRegularizer_of_nonneg hhalf_nn, htv_half, mul_zero, EReal.coe_zero, zero_sub,
    ← EReal.coe_neg, EReal.coe_le_coe_iff] at hmid
  have hnorm_half : ‖(2⁻¹ : ℝ) • ones‖ ^ 2 = 4⁻¹ * ‖ones‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    norm_num
    ring
  have hones_ne : ones ≠ 0 := by
    intro hzero
    have hidx : 0 < N * N := Nat.mul_pos (NeZero.pos N) (NeZero.pos N)
    have heval := congrArg (fun v : EuclideanSpace ℝ (Fin (N * N)) ↦ v ⟨0, hidx⟩) hzero
    simp [ones] at heval
  have hones_pos : 0 < ‖ones‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hones_ne)
  rw [hnorm_half] at hmid
  nlinarith

/-- Real-valued counterpart on the non-negative orthant: for `[NeZero N]` and `0 < μ`, the
functional `x ↦ μg * tvSeminorm N x` is not `μ`-strongly convex on `{x | ∀ idx, 0 ≤ x idx}`. -/
theorem not_strongConvexOn_tvSeminorm (N : ℕ) [NeZero N] (μg : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ¬ StrongConvexOn {x : EuclideanSpace ℝ (Fin (N * N)) | ∀ idx, 0 ≤ x idx} μ
      (fun x ↦ μg * tvSeminorm N x) := by
  intro hsc
  let ones : EuclideanSpace ℝ (Fin (N * N)) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin (N * N))) ∈ {x | ∀ idx, 0 ≤ x idx} := fun _ ↦ le_rfl
  have h1_mem : ones ∈ {x | ∀ idx, 0 ≤ x idx} := fun _ ↦ zero_le_one
  have hineq := hsc.2 h0_mem h1_mem (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    (by norm_num)
  simp only [smul_zero, zero_add, smul_eq_mul, tvSeminorm_zero, mul_zero, zero_sub, norm_neg]
    at hineq
  rw [tvSeminorm_smul, tvSeminorm_const (N := N) 1, mul_zero, mul_zero]
    at hineq
  have hones_ne : ones ≠ 0 := by
    intro hzero
    have hidx : 0 < N * N := Nat.mul_pos (NeZero.pos N) (NeZero.pos N)
    have heval := congrArg (fun v : EuclideanSpace ℝ (Fin (N * N)) ↦ v ⟨0, hidx⟩) hzero
    simp [ones] at heval
  have hones_pos : 0 < ‖ones‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hones_ne)
  nlinarith

/-! ### PDHG optimal parameter schedule -/

/-- Condition-like parameter `κ = √(1 + normK ^ 2 / (μ * ρ ^ 2))` in the accelerated PDHG
step-size schedule for `μ`-strongly convex regularization. -/
def pdhgKappa (normK μ ρ : ℝ) : ℝ :=
  Real.sqrt (1 + normK ^ 2 / (μ * ρ ^ 2))

/-- Defining formula for `pdhgKappa`. -/
theorem pdhgKappa_def (normK μ ρ : ℝ) :
    pdhgKappa normK μ ρ = Real.sqrt (1 + normK ^ 2 / (μ * ρ ^ 2)) := by
  unfold pdhgKappa
  rfl

/-- Dual step-size parameter `σ = (pdhgKappa normK μ ρ - 1)⁻¹` in the PDHG schedule. -/
def pdhgSigma (normK μ ρ : ℝ) : ℝ :=
  (pdhgKappa normK μ ρ - 1)⁻¹

/-- Defining formula for `pdhgSigma`. -/
theorem pdhgSigma_def (normK μ ρ : ℝ) :
    pdhgSigma normK μ ρ = (pdhgKappa normK μ ρ - 1)⁻¹ := by
  unfold pdhgSigma
  rfl

/-- Primal step-size parameter `τ = ((pdhgKappa normK μ ρ - 1) * μ)⁻¹` in the PDHG schedule. -/
def pdhgTau (normK μ ρ : ℝ) : ℝ :=
  ((pdhgKappa normK μ ρ - 1) * μ)⁻¹

/-- Defining formula for `pdhgTau`. -/
theorem pdhgTau_def (normK μ ρ : ℝ) :
    pdhgTau normK μ ρ = ((pdhgKappa normK μ ρ - 1) * μ)⁻¹ := by
  unfold pdhgTau
  rfl

/-- Extrapolation parameter `θ = 1 - 2 / (1 + pdhgKappa normK μ ρ)` in the PDHG schedule. -/
def pdhgTheta (normK μ ρ : ℝ) : ℝ :=
  1 - 2 / (1 + pdhgKappa normK μ ρ)

/-- Defining formula for `pdhgTheta`. -/
theorem pdhgTheta_def (normK μ ρ : ℝ) :
    pdhgTheta normK μ ρ = 1 - 2 / (1 + pdhgKappa normK μ ρ) := by
  unfold pdhgTheta
  rfl

/-- For `0 < normK`, `0 < μ`, and `0 < ρ`, `pdhgKappa normK μ ρ` is strictly greater than `1`. -/
theorem one_lt_pdhgKappa {normK μ ρ : ℝ} (hK : 0 < normK) (hμ : 0 < μ) (hρ : 0 < ρ) :
    1 < pdhgKappa normK μ ρ := by
  rw [pdhgKappa_def]
  have hquot : 0 < normK ^ 2 / (μ * ρ ^ 2) := by positivity
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- Positivity of the dual PDHG step size `pdhgSigma` for `0 < normK`, `0 < μ`, and `0 < ρ`. -/
theorem pdhgSigma_pos {normK μ ρ : ℝ} (hK : 0 < normK) (hμ : 0 < μ) (hρ : 0 < ρ) :
    0 < pdhgSigma normK μ ρ := by
  rw [pdhgSigma_def, inv_pos, sub_pos]
  exact one_lt_pdhgKappa hK hμ hρ

/-- Positivity of the primal PDHG step size `pdhgTau` for `0 < normK`, `0 < μ`, and `0 < ρ`. -/
theorem pdhgTau_pos {normK μ ρ : ℝ} (hK : 0 < normK) (hμ : 0 < μ) (hρ : 0 < ρ) :
    0 < pdhgTau normK μ ρ := by
  rw [pdhgTau_def, inv_pos]
  exact mul_pos (sub_pos.mpr (one_lt_pdhgKappa hK hμ hρ)) hμ

/-- For `0 < normK`, `0 < μ`, and `0 < ρ`, the PDHG extrapolation factor `pdhgTheta` lies strictly
in `(0, 1)`. -/
theorem pdhgTheta_mem_Ioo {normK μ ρ : ℝ} (hK : 0 < normK) (hμ : 0 < μ) (hρ : 0 < ρ) :
    pdhgTheta normK μ ρ ∈ Set.Ioo 0 1 := by
  have hκ : 1 < pdhgKappa normK μ ρ := one_lt_pdhgKappa hK hμ hρ
  have hden : 0 < 1 + pdhgKappa normK μ ρ := by linarith
  rw [pdhgTheta_def, Set.mem_Ioo]
  constructor
  · rw [sub_pos, div_lt_one hden]
    linarith
  · have hdiv : 0 < 2 / (1 + pdhgKappa normK μ ρ) := by positivity
    linarith

/-- Exact PDHG step-size product identity: for `0 < normK`, `0 < μ`, and `0 < ρ`,
`pdhgTheta * pdhgSigma * pdhgTau * normK ^ 2 = ρ ^ 2`. -/
theorem pdhgTheta_mul_pdhgSigma_mul_pdhgTau_mul_sq {normK μ ρ : ℝ} (hK : 0 < normK)
    (hμ : 0 < μ) (hρ : 0 < ρ) :
    pdhgTheta normK μ ρ * pdhgSigma normK μ ρ * pdhgTau normK μ ρ * normK ^ 2 = ρ ^ 2 := by
  set κ := pdhgKappa normK μ ρ
  have hκ_gt : 1 < κ := one_lt_pdhgKappa hK hμ hρ
  have hκ_sub_ne : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ_gt.ne'
  have hκ_add_ne : 1 + κ ≠ 0 := by linarith
  have hκ2_sub_ne : κ ^ 2 - 1 ≠ 0 := by nlinarith
  have hκ_sq : κ ^ 2 = 1 + normK ^ 2 / (μ * ρ ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hκ_sq_sub : (κ ^ 2 - 1) * μ = normK ^ 2 / ρ ^ 2 := by
    rw [hκ_sq, add_sub_cancel_left]
    field_simp
  rw [pdhgTheta_def, pdhgSigma_def, pdhgTau_def]
  have htheta : 1 - 2 / (1 + κ) = (κ - 1) / (1 + κ) := by
    field_simp
    ring
  rw [htheta]
  have hprod : (κ - 1) / (1 + κ) * (κ - 1)⁻¹ * ((κ - 1) * μ)⁻¹ = ((κ ^ 2 - 1) * μ)⁻¹ := by
    field_simp [hκ_sub_ne, hκ_add_ne, hκ2_sub_ne]
    ring
  rw [hprod, hκ_sq_sub]
  field_simp

/-- When `ρ ∈ Set.Ioo 0 1`, `0 < normK`, and `0 < μ`, the PDHG product
`pdhgTheta * pdhgSigma * pdhgTau * normK ^ 2` equals `ρ ^ 2` and is strictly less than `1`. -/
theorem pdhgTheta_mul_pdhgSigma_mul_pdhgTau_mul_sq_lt_one {normK μ ρ : ℝ} (hK : 0 < normK)
    (hμ : 0 < μ) (hρ : ρ ∈ Set.Ioo 0 1) :
    pdhgTheta normK μ ρ * pdhgSigma normK μ ρ * pdhgTau normK μ ρ * normK ^ 2 < 1 := by
  rw [pdhgTheta_mul_pdhgSigma_mul_pdhgTau_mul_sq hK hμ hρ.1]
  nlinarith [hρ.1, hρ.2]

end Papers.arxiv_2412_10249

end

end
