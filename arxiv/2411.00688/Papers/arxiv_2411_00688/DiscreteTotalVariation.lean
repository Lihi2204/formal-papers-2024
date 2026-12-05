module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Papoutsellis, Zeljko Kereta, and
   Kostas Papafitsoros, "Why do we regularise in every iteration for imaging inverse problems?",
   arXiv:2411.00688 (staged 2024-11-01), https://arxiv.org/abs/2411.00688. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   algorithms, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete 2D Total Variation, Neumann Finite Differences, and Dual Ball Projection

This module formalizes the discrete 2D imaging spaces, Neumann finite-difference gradient and
divergence operators, isotropic total variation, dual $\ell_{2,\infty}$ feasibility ball, and
pixelwise projection operator from Evangelos Papoutsellis, Zeljko Kereta, and Kostas Papafitsoros,
*Why do we regularise in every iteration for imaging inverse problems?* (`arXiv:2411.00688`).

## Main declarations

- `ImagingInverse.ImageSpace`, `ImagingInverse.DualFieldSpace`, `ImagingInverse.constImage`:
  Euclidean 2D image space, dual vector-field space, and constant images.
- `ImagingInverse.gradNeumannFun`, `ImagingInverse.gradNeumann`,
  `ImagingInverse.gradNeumann_apply_dy`, `ImagingInverse.gradNeumann_apply_dx`: 2D forward
  finite-difference gradient $\mathbf{D} = (\mathbf{D}_y, \mathbf{D}_x)$ with Neumann boundaries.
- `ImagingInverse.norm_gradNeumann_apply_sq_le_eight`,
  `ImagingInverse.norm_gradNeumann_sq_le_eight`, `ImagingInverse.norm_gradNeumann_sq_lt_eight`,
  `ImagingInverse.norm_gradNeumann_le_sqrt_eight`,
  `ImagingInverse.checkerboardImage`, `ImagingInverse.norm_checkerboardImage_sq`,
  `ImagingInverse.norm_gradNeumann_checkerboardImage_sq`,
  `ImagingInverse.eight_sub_le_norm_gradNeumann_sq`, `ImagingInverse.tendsto_norm_gradNeumann_sq`:
  operator norm bound $\|\mathbf{D}\|^2 < 8$ and checkerboard sharpness $8 - 4/m - 4/n \to 8$.
- `ImagingInverse.gradNeumann_eq_zero_iff_const`: kernel characterization on nonempty grids.
- `ImagingInverse.divNeumann`, `ImagingInverse.inner_gradNeumann_eq_neg_inner_divNeumann`,
  `ImagingInverse.inner_divNeumann_eq_neg_inner_gradNeumann`,
  `ImagingInverse.norm_divNeumann_apply_sq_le_eight`, `ImagingInverse.divNeumann_apply`: discrete
  divergence $\mathbf{div} = -\mathbf{D}^T$, adjoint identities, norm bound, and pixel formula.
- `ImagingInverse.isoTV`, `ImagingInverse.isoTV_eq_sum_sqrt`, `ImagingInverse.isoTV_smul`,
  `ImagingInverse.convexOn_isoTV`, `ImagingInverse.continuous_isoTV`,
  `ImagingInverse.isoTV_eq_zero_iff_const`: isotropic total variation regularizer.
- `ImagingInverse.dualBall`, `ImagingInverse.convex_dualBall`, `ImagingInverse.isClosed_dualBall`,
  `ImagingInverse.isCompact_dualBall`, `ImagingInverse.zero_mem_dualBall`,
  `ImagingInverse.isProper_erealIndicator_dualBall`,
  `ImagingInverse.convex_epigraph_erealIndicator_dualBall`,
  `ImagingInverse.lowerSemicontinuous_erealIndicator_dualBall`,
  `ImagingInverse.inner_gradNeumann_le_mul_isoTV`,
  `ImagingInverse.exists_mem_dualBall_inner_gradNeumann_eq_mul_isoTV`,
  `ImagingInverse.mul_isoTV_eq_sSup_dualBall`: dual $\ell_{2,\infty}$ ball and dual TV identity.
- `ImagingInverse.projL2InfBall`, `ImagingInverse.mem_dualBall_projL2InfBall`,
  `ImagingInverse.projL2InfBall_of_mem`, `ImagingInverse.projL2InfBall_eq_self_iff`,
  `ImagingInverse.projL2InfBall_idempotent`, `ImagingInverse.inner_sub_projL2InfBall_nonpos`,
  `ImagingInverse.norm_projL2InfBall_sub_le`, `ImagingInverse.continuous_projL2InfBall`,
  `ImagingInverse.proximalMap_erealIndicator_dualBall_eq_projL2InfBall`: pixelwise dual-ball
  projection and exact proximal identification $\mathcal{P}_C = \mathrm{prox}_{\iota_C}$.
- `ImagingInverse.literalGlobalProjC`, `ImagingInverse.benchmarkImage2x2`: literal Eq. (7)
  formula and concrete $2 \times 2$ non-constant image benchmark.

## Source correspondence

Read against `arxiv_version.tex` (`arXiv:2411.00688`):

- `\label{mainTV}` (lines 262–270): `ImagingInverse.gradNeumann`, `ImagingInverse.isoTV`,
  `ImagingInverse.isoTV_eq_sum_sqrt`.
- `\label{eq:dual_TV}` and lines 276–283, 327: `ImagingInverse.divNeumann`,
  `ImagingInverse.norm_gradNeumann_sq_le_eight`, `ImagingInverse.norm_gradNeumann_sq_lt_eight`,
  `ImagingInverse.norm_divNeumann_apply_sq_le_eight`.
- `\label{eq:projection_c}` (lines 285–290): `ImagingInverse.dualBall`,
  `ImagingInverse.projL2InfBall`,
  `ImagingInverse.proximalMap_erealIndicator_dualBall_eq_projL2InfBall`,
  `ImagingInverse.literalGlobalProjC`.

## Formalization Notes

In Eq. (7) (`\label{eq:projection_c}`, line 286 of `arxiv_version.tex`), the projection onto
$C = \{\|\mathbf{q}\|_{2,\infty} \le \alpha\}$ is written globally as
$\mathbf{x} / \max\{\alpha, \|\mathbf{x}\|_2\}$ rather than the pixelwise projection
$\mathbf{x}_{i,j} / \max\{1, \|\mathbf{x}_{i,j}\|_2 / \alpha\}$
(`ImagingInverse.projL2InfBall`, equivalent to `TauCeti.projClosedBall 0 α` at each pixel when
`0 ≤ α`). Both maps are formalized here (`ImagingInverse.projL2InfBall` and
`ImagingInverse.literalGlobalProjC`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace ImagingInverse

/-! ### 1. Canonical 2D image and dual vector-field carriers -/

/-- The canonical 2D grayscale image space of size `m × n` with the Euclidean `ℓ²` inner product. -/
abbrev ImageSpace (m n : ℕ) := EuclideanSpace ℝ (Fin m × Fin n)

/-- The canonical dual vector-field space of size `m × n` with 2D Euclidean vectors per pixel. -/
abbrev DualFieldSpace (m n : ℕ) :=
  PiLp 2 (fun _ : Fin m × Fin n ↦ EuclideanSpace ℝ (Fin 2))

/-- Constant `m × n` image with value `c` at every pixel. -/
def constImage (m n : ℕ) (c : ℝ) : ImageSpace m n :=
  WithLp.toLp 2 (fun _ : Fin m × Fin n ↦ c)

/-- Definitional formula for `constImage`. -/
theorem constImage_def (m n : ℕ) (c : ℝ) :
    constImage m n c = WithLp.toLp 2 (fun _ : Fin m × Fin n ↦ c) := rfl

/-- Pixel evaluation of `constImage`. -/
@[simp, grind =]
theorem constImage_apply {m n : ℕ} (c : ℝ) (p : Fin m × Fin n) :
    constImage m n c p = c := rfl

/-! ### 2. 2D Neumann finite-difference gradient and operator norm bound -/

/-- Forward 2D finite-difference gradient `(D_y u, D_x u)` under homogeneous Neumann boundary
conditions. -/
def gradNeumannFun (m n : ℕ) (u : ImageSpace m n) : DualFieldSpace m n :=
  WithLp.toLp 2 fun p : Fin m × Fin n ↦
    WithLp.toLp 2 ![
      if h : p.1.1 + 1 < m then u (⟨p.1.1 + 1, h⟩, p.2) - u p else 0,
      if h : p.2.1 + 1 < n then u (p.1, ⟨p.2.1 + 1, h⟩) - u p else 0]

/-- Definitional formula for `gradNeumannFun`. -/
theorem gradNeumannFun_def (m n : ℕ) (u : ImageSpace m n) :
    gradNeumannFun m n u =
      WithLp.toLp 2 fun p : Fin m × Fin n ↦
        WithLp.toLp 2 ![
          if h : p.1.1 + 1 < m then u (⟨p.1.1 + 1, h⟩, p.2) - u p else 0,
          if h : p.2.1 + 1 < n then u (p.1, ⟨p.2.1 + 1, h⟩) - u p else 0] := rfl

/-- Vertical finite-difference component `(D_y u)_{i,j}` of `gradNeumannFun`. -/
@[simp, grind =]
theorem gradNeumannFun_apply_dy {m n : ℕ} (u : ImageSpace m n) (p : Fin m × Fin n) :
    gradNeumannFun m n u p 0 =
      if h : p.1.1 + 1 < m then u (⟨p.1.1 + 1, h⟩, p.2) - u p else 0 := rfl

/-- Horizontal finite-difference component `(D_x u)_{i,j}` of `gradNeumannFun`. -/
@[simp, grind =]
theorem gradNeumannFun_apply_dx {m n : ℕ} (u : ImageSpace m n) (p : Fin m × Fin n) :
    gradNeumannFun m n u p 1 =
      if h : p.2.1 + 1 < n then u (p.1, ⟨p.2.1 + 1, h⟩) - u p else 0 := rfl

private lemma sum_fin_shift_sq_le {k : ℕ} (f : Fin k → ℝ) :
    ∑ i : Fin k, (if h : i.1 + 1 < k then f ⟨i.1 + 1, h⟩ else 0) ^ 2 ≤
      ∑ i : Fin k, f i ^ 2 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have hlast : ¬ ((Fin.last k).1 + 1 < k + 1) := by simp
    simp only [Fin.val_castSucc, hlast, ↓reduceDIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have hsub :
        ∑ i : Fin k, (if h : i.1 + 1 < k + 1 then f ⟨i.1 + 1, h⟩ else 0) ^ 2 =
          ∑ i : Fin k, f i.succ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hi : i.1 + 1 < k + 1 := Nat.succ_lt_succ i.isLt
        rw [dite_eq_left hi]
        rfl
    rw [hsub]
    exact le_add_of_nonneg_left (sq_nonneg (f 0))

private lemma sum_fin_diff_sq_le {k : ℕ} (f : Fin k → ℝ) :
    ∑ i : Fin k, (if h : i.1 + 1 < k then f ⟨i.1 + 1, h⟩ - f i else 0) ^ 2 ≤
      4 * ∑ i : Fin k, f i ^ 2 := by
  have hpoint : ∀ i : Fin k,
      (if h : i.1 + 1 < k then f ⟨i.1 + 1, h⟩ - f i else 0) ^ 2 ≤
        2 * (if h : i.1 + 1 < k then f ⟨i.1 + 1, h⟩ else 0) ^ 2 + 2 * f i ^ 2 := fun i ↦ by
    by_cases h : i.1 + 1 < k
    · simp only [h, ↓reduceDIte]
      nlinarith [sq_nonneg (f ⟨i.1 + 1, h⟩ + f i)]
    · simp only [h, ↓reduceDIte]
      nlinarith [sq_nonneg (f i)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpoint i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith [sum_fin_shift_sq_le f]

private lemma norm_gradNeumannFun_apply_sq_le_eight {m n : ℕ} (u : ImageSpace m n) :
    ‖gradNeumannFun m n u‖ ^ 2 ≤ 8 * ‖u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hpixel : ∀ p : Fin m × Fin n,
      ‖gradNeumannFun m n u p‖ ^ 2 =
        gradNeumannFun m n u p 0 ^ 2 + gradNeumannFun m n u p 1 ^ 2 := fun p ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp_rw [hpixel, Finset.sum_add_distrib]
  have hdy : ∑ p : Fin m × Fin n, gradNeumannFun m n u p 0 ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [gradNeumannFun_apply_dy] using sum_fin_diff_sq_le (fun i ↦ u (i, j))
  have hdx : ∑ p : Fin m × Fin n, gradNeumannFun m n u p 1 ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
    rw [Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [gradNeumannFun_apply_dx] using sum_fin_diff_sq_le (fun j ↦ u (i, j))
  linarith

/-- Additivity of `gradNeumannFun`. -/
theorem gradNeumannFun_add {m n : ℕ} (u v : ImageSpace m n) :
    gradNeumannFun m n (u + v) = gradNeumannFun m n u + gradNeumannFun m n v := by
  refine PiLp.ext fun p ↦ PiLp.ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, gradNeumannFun_apply_dy]; split_ifs <;> ring
  · simp only [PiLp.add_apply, gradNeumannFun_apply_dx]; split_ifs <;> ring

/-- Real scalar homogeneity of `gradNeumannFun`. -/
theorem gradNeumannFun_smul {m n : ℕ} (c : ℝ) (u : ImageSpace m n) :
    gradNeumannFun m n (c • u) = c • gradNeumannFun m n u := by
  refine PiLp.ext fun p ↦ PiLp.ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, gradNeumannFun_apply_dy]; split_ifs <;> ring
  · simp only [PiLp.smul_apply, smul_eq_mul, gradNeumannFun_apply_dx]; split_ifs <;> ring

/-- The 2D Neumann finite-difference gradient `D = (D_y, D_x)` as a continuous linear map
`ImageSpace m n →L[ℝ] DualFieldSpace m n`. -/
def gradNeumann (m n : ℕ) : ImageSpace m n →L[ℝ] DualFieldSpace m n where
  toFun := gradNeumannFun m n
  map_add' := gradNeumannFun_add
  map_smul' := gradNeumannFun_smul
  cont := by
    let L : ImageSpace m n →ₗ[ℝ] DualFieldSpace m n :=
      { toFun := gradNeumannFun m n
        map_add' := gradNeumannFun_add
        map_smul' := gradNeumannFun_smul }
    exact (L.mkContinuous (Real.sqrt 8) fun u ↦ by
      have hsq : ‖gradNeumannFun m n u‖ ^ 2 ≤ (Real.sqrt 8 * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        exact norm_gradNeumannFun_apply_sq_le_eight u
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq).continuous

/-- Underlying function equality for `gradNeumann`. -/
theorem gradNeumann_def (m n : ℕ) (u : ImageSpace m n) :
    gradNeumann m n u = gradNeumannFun m n u := rfl

/-- Vertical finite-difference component `(D_y u)_{i,j}` of `gradNeumann`. -/
@[simp, grind =]
theorem gradNeumann_apply_dy {m n : ℕ} (u : ImageSpace m n) (p : Fin m × Fin n) :
    gradNeumann m n u p 0 =
      if h : p.1.1 + 1 < m then u (⟨p.1.1 + 1, h⟩, p.2) - u p else 0 := rfl

/-- Horizontal finite-difference component `(D_x u)_{i,j}` of `gradNeumann`. -/
@[simp, grind =]
theorem gradNeumann_apply_dx {m n : ℕ} (u : ImageSpace m n) (p : Fin m × Fin n) :
    gradNeumann m n u p 1 =
      if h : p.2.1 + 1 < n then u (p.1, ⟨p.2.1 + 1, h⟩) - u p else 0 := rfl

/-- Pointwise quadratic operator-norm bound `‖gradNeumann m n u‖ ^ 2 ≤ 8 * ‖u‖ ^ 2`. -/
theorem norm_gradNeumann_apply_sq_le_eight {m n : ℕ} (u : ImageSpace m n) :
    ‖gradNeumann m n u‖ ^ 2 ≤ 8 * ‖u‖ ^ 2 := norm_gradNeumannFun_apply_sq_le_eight u

/-- Operator-norm bound `‖gradNeumann m n‖ ≤ Real.sqrt 8`. -/
theorem norm_gradNeumann_le_sqrt_eight (m n : ℕ) : ‖gradNeumann m n‖ ≤ Real.sqrt 8 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 8) fun u ↦ by
    have hsq : ‖gradNeumann m n u‖ ^ 2 ≤ (Real.sqrt 8 * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact norm_gradNeumann_apply_sq_le_eight u
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Squared operator-norm bound `‖gradNeumann m n‖ ^ 2 ≤ 8`. -/
theorem norm_gradNeumann_sq_le_eight (m n : ℕ) : ‖gradNeumann m n‖ ^ 2 ≤ 8 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg (gradNeumann m n))
    (norm_gradNeumann_le_sqrt_eight m n) 2
  simpa only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] using hsq

private lemma sum_fin_diff_sq_strict_gap {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℝ) :
    (∑ i : Fin k, (if h : i.1 + 1 < k then f ⟨i.1 + 1, h⟩ - f i else 0) ^ 2) +
      (2 * f ⟨0, hk⟩ ^ 2 + 2 * f ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ^ 2 +
        ∑ i : Fin k, (if h : i.1 + 1 < k then f ⟨i.1 + 1, h⟩ + f i else 0) ^ 2) =
      4 * ∑ i : Fin k, f i ^ 2 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  have hcombine :
      (∑ i : Fin (k' + 1),
          (if h : i.1 + 1 < k' + 1 then f ⟨i.1 + 1, h⟩ - f i else 0) ^ 2) +
        (∑ i : Fin (k' + 1),
          (if h : i.1 + 1 < k' + 1 then f ⟨i.1 + 1, h⟩ + f i else 0) ^ 2) =
        2 * (∑ i : Fin k', f i.succ ^ 2) + 2 * (∑ i : Fin k', f i.castSucc ^ 2) := by
    rw [← Finset.sum_add_distrib, Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last k').1 + 1 < k' + 1) := by simp
    simp only [Fin.val_castSucc, hlast, ↓reduceDIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have hterm (i : Fin k') :
        (if h : i.1 + 1 < k' + 1 then f ⟨i.1 + 1, h⟩ - f i.castSucc else 0) ^ 2 +
          (if h : i.1 + 1 < k' + 1 then f ⟨i.1 + 1, h⟩ + f i.castSucc else 0) ^ 2 =
          2 * f i.succ ^ 2 + 2 * f i.castSucc ^ 2 := by
      have hi : i.1 + 1 < k' + 1 := Nat.succ_lt_succ i.isLt
      rw [dite_eq_left hi, dite_eq_left hi]
      have hsucc : (⟨i.1 + 1, hi⟩ : Fin (k' + 1)) = i.succ := rfl
      rw [hsucc]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : f ⟨0, hk⟩ ^ 2 + ∑ i : Fin k', f i.succ ^ 2 = ∑ i : Fin (k' + 1), f i ^ 2 := by
    rw [Fin.sum_univ_succ]; rfl
  have h2 : (∑ i : Fin k', f i.castSucc ^ 2) +
      f ⟨k' + 1 - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ^ 2 = ∑ i : Fin (k' + 1), f i ^ 2 := by
    rw [Fin.sum_univ_castSucc]; rfl
  linarith

private lemma sum_fin_diff_sq_lt_of_ne_zero {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℝ} (hf : f ≠ 0) :
    ∑ i : Fin k, (if h : i.1 + 1 < k then f ⟨i.1 + 1, h⟩ - f i else 0) ^ 2 <
      4 * ∑ i : Fin k, f i ^ 2 := by
  refine lt_of_le_of_ne (sum_fin_diff_sq_le f) fun heq ↦ hf (funext fun r ↦ ?_)
  have hgap := sum_fin_diff_sq_strict_gap hk f
  have hsum_nn : 0 ≤ ∑ i : Fin k, (if h : i.1 + 1 < k then f ⟨i.1 + 1, h⟩ + f i else 0) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h0_sq : f ⟨0, hk⟩ ^ 2 = 0 := by nlinarith [sq_nonneg (f ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)]
  have h0 : f ⟨0, hk⟩ = 0 := sq_eq_zero_iff.1 h0_sq
  have hsum0 : ∑ i : Fin k, (if h : i.1 + 1 < k then f ⟨i.1 + 1, h⟩ + f i else 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (f ⟨0, hk⟩), sq_nonneg (f ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum0
  have hstep : ∀ i : Fin k, ∀ hi : i.1 + 1 < k, f ⟨i.1 + 1, hi⟩ = -f i := fun i hi ↦ by
    have hsq := hsum0 i (Finset.mem_univ i)
    rw [dite_eq_left hi, sq_eq_zero_iff] at hsq
    linarith
  have hall : ∀ m : ℕ, ∀ hm : m < k, f ⟨m, hm⟩ = 0 := by
    intro m
    induction m with
    | zero => intro _; exact h0
    | succ m ih =>
      intro hm
      have hm' : m < k := Nat.lt_of_succ_lt hm
      rw [hstep ⟨m, hm'⟩ hm, ih hm', neg_zero]
  exact hall r.1 r.isLt

private lemma norm_gradNeumann_apply_sq_lt_eight {m n : ℕ} {u : ImageSpace m n} (hu : u ≠ 0) :
    ‖gradNeumann m n u‖ ^ 2 < 8 * ‖u‖ ^ 2 := by
  have hex : ∃ p₀ : Fin m × Fin n, u p₀ ≠ 0 := by
    by_contra! hzero; exact hu (by ext p; exact hzero p)
  obtain ⟨⟨i₀, j₀⟩, hu_p₀⟩ := hex
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i₀.isLt)
  have hcol_ne : (fun i : Fin m ↦ u (i, j₀)) ≠ 0 := fun h ↦
    hu_p₀ (congrArg (fun f : Fin m → ℝ ↦ f i₀) h)
  rw [PiLp.norm_sq_eq_of_L2]
  have hpixel (p : Fin m × Fin n) :
      ‖gradNeumann m n u p‖ ^ 2 = gradNeumann m n u p 0 ^ 2 + gradNeumann m n u p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp_rw [hpixel, Finset.sum_add_distrib]
  have hdy : ∑ p : Fin m × Fin n, gradNeumann m n u p 0 ^ 2 < 4 * ‖u‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type_right,
      Finset.mul_sum]
    refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · simpa only [gradNeumann_apply_dy] using sum_fin_diff_sq_le (fun i ↦ u (i, j))
    · simpa only [gradNeumann_apply_dy] using sum_fin_diff_sq_lt_of_ne_zero hm hcol_ne
  have hdx : ∑ p : Fin m × Fin n, gradNeumann m n u p 1 ^ 2 ≤ 4 * ‖u‖ ^ 2 := by
    rw [Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [gradNeumann_apply_dx] using sum_fin_diff_sq_le (fun j ↦ u (i, j))
  linarith

/-- Strict operator-norm bound `‖gradNeumann m n‖ ^ 2 < 8` on every finite grid `(m, n)`. -/
theorem norm_gradNeumann_sq_lt_eight (m n : ℕ) : ‖gradNeumann m n‖ ^ 2 < 8 := by
  by_cases hsub : Subsingleton (ImageSpace m n)
  · have hz : gradNeumann m n = 0 := by
      ext u p; simp [Subsingleton.elim u 0]
    rw [hz, norm_zero, zero_pow two_ne_zero]; norm_num
  · have hnt : Nontrivial (ImageSpace m n) := not_subsingleton_iff_nontrivial.1 hsub
    obtain ⟨u₁, hu₁⟩ := exists_ne (0 : ImageSpace m n)
    have hu₁_pos : 0 < ‖u₁‖ := norm_pos_iff.2 hu₁
    let u₀ : ImageSpace m n := (‖u₁‖)⁻¹ • u₁
    have hu₀_mem : u₀ ∈ Metric.sphere (0 : ImageSpace m n) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, u₀, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hu₁_pos.le), inv_mul_cancel₀ hu₁_pos.ne']
    obtain ⟨uMax, huMax_mem, huMax_max⟩ :=
      (isCompact_sphere (0 : ImageSpace m n) 1).exists_isMaxOn ⟨u₀, hu₀_mem⟩
        (gradNeumann m n).continuous.norm.continuousOn
    have huMax_norm : ‖uMax‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using huMax_mem
    have huMax_ne : uMax ≠ 0 := by
      intro h0; rw [h0, norm_zero] at huMax_norm; norm_num at huMax_norm
    have hop : ‖gradNeumann m n‖ ≤ ‖gradNeumann m n uMax‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ by
        by_cases hu : u = 0
        · subst hu; simp
        · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
          let w : ImageSpace m n := (‖u‖)⁻¹ • u
          have hw_mem : w ∈ Metric.sphere (0 : ImageSpace m n) 1 := by
            simp only [Metric.mem_sphere, dist_zero_right, w, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
          have hle := isMaxOn_iff.1 huMax_max w hw_mem
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le)] at hle
          have hmul := mul_le_mul_of_nonneg_right hle hu_pos.le
          rwa [inv_mul_eq_div, div_mul_cancel₀ _ hu_pos.ne'] at hmul
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
    have hlt := norm_gradNeumann_apply_sq_lt_eight huMax_ne
    rw [huMax_norm, one_pow, mul_one] at hlt
    exact hsq.trans_lt hlt

/-- Checkerboard image `(-1) ^ (i + j)` on an `m × n` grid. -/
def checkerboardImage (m n : ℕ) : ImageSpace m n :=
  WithLp.toLp 2 (fun p : Fin m × Fin n ↦ (-1 : ℝ) ^ (p.1.1 + p.2.1))

/-- Definitional formula for `checkerboardImage`. -/
theorem checkerboardImage_def (m n : ℕ) :
    checkerboardImage m n =
      WithLp.toLp 2 (fun p : Fin m × Fin n ↦ (-1 : ℝ) ^ (p.1.1 + p.2.1)) := rfl

/-- Pixel evaluation of `checkerboardImage`. -/
@[simp, grind =]
theorem checkerboardImage_apply {m n : ℕ} (p : Fin m × Fin n) :
    checkerboardImage m n p = (-1 : ℝ) ^ (p.1.1 + p.2.1) := rfl

/-- Squared Euclidean norm of `checkerboardImage m n` equals `m * n`. -/
theorem norm_checkerboardImage_sq (m n : ℕ) : ‖checkerboardImage m n‖ ^ 2 = (m : ℝ) * n := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hunit : ∀ p : Fin m × Fin n, checkerboardImage m n p ^ 2 = 1 := fun p ↦ by
    rw [checkerboardImage_apply, ← pow_mul, mul_comm, pow_mul]; norm_num
  simp_rw [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul]

private lemma sum_fin_checkerboard_diff_sq {k : ℕ} (hk : 1 ≤ k) (c : ℕ) :
    ∑ i : Fin k,
        (if _h : i.1 + 1 < k then
            (-1 : ℝ) ^ (i.1 + 1 + c) - (-1 : ℝ) ^ (i.1 + c) else 0) ^ 2 =
      4 * ((k : ℝ) - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last k').1 + 1 < k' + 1) := by simp
  simp only [Fin.val_castSucc, hlast, ↓reduceDIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  have hterm : ∀ i : Fin k',
      (if _h : i.1 + 1 < k' + 1 then
          (-1 : ℝ) ^ (i.1 + 1 + c) - (-1 : ℝ) ^ (i.1 + c) else 0) ^ 2 = 4 := fun i ↦ by
    have hi : i.1 + 1 < k' + 1 := Nat.succ_lt_succ i.isLt
    simp only [hi, ↓reduceDIte]
    have hpow : (-1 : ℝ) ^ (i.1 + 1 + c) - (-1 : ℝ) ^ (i.1 + c) =
        (-2 : ℝ) * (-1 : ℝ) ^ (i.1 + c) := by
      rw [show i.1 + 1 + c = (i.1 + c) + 1 by omega, pow_succ]; ring
    rw [hpow, mul_pow, ← pow_mul, mul_comm (i.1 + c) 2, pow_mul]; norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Exact squared gradient norm of `checkerboardImage m n` for `2 ≤ m` and `2 ≤ n`:
`‖gradNeumann m n (checkerboardImage m n)‖ ^ 2 = 4 * (2 * m * n - m - n)`. -/
theorem norm_gradNeumann_checkerboardImage_sq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ‖gradNeumann m n (checkerboardImage m n)‖ ^ 2 = 4 * (2 * (m : ℝ) * n - m - n) := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hpixel : ∀ p : Fin m × Fin n, ‖gradNeumann m n (checkerboardImage m n) p‖ ^ 2 =
      gradNeumann m n (checkerboardImage m n) p 0 ^ 2 +
        gradNeumann m n (checkerboardImage m n) p 1 ^ 2 := fun p ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp_rw [hpixel, Finset.sum_add_distrib]
  have hdy : ∑ p : Fin m × Fin n, gradNeumann m n (checkerboardImage m n) p 0 ^ 2 =
      4 * ((m : ℝ) - 1) * n := by
    rw [Fintype.sum_prod_type_right]
    have hrow : ∀ j : Fin n,
        ∑ i : Fin m, gradNeumann m n (checkerboardImage m n) (i, j) 0 ^ 2 =
          4 * ((m : ℝ) - 1) := fun j ↦ by
      simp only [gradNeumann_apply_dy, checkerboardImage_apply]
      simpa only [Nat.add_assoc] using sum_fin_checkerboard_diff_sq (by omega : 1 ≤ m) j.1
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hdx :
      ∑ p : Fin m × Fin n, gradNeumann m n (checkerboardImage m n) p 1 ^ 2 =
        4 * (m : ℝ) * ((n : ℝ) - 1) := by
    rw [Fintype.sum_prod_type]
    have hcol : ∀ i : Fin m,
        ∑ j : Fin n, gradNeumann m n (checkerboardImage m n) (i, j) 1 ^ 2 =
          4 * ((n : ℝ) - 1) := fun i ↦ by
      simp only [gradNeumann_apply_dx, checkerboardImage_apply]
      have hcomm (a : ℕ) : (-1 : ℝ) ^ (i.1 + a) = (-1 : ℝ) ^ (a + i.1) := by rw [add_comm]
      simp_rw [hcomm]
      exact sum_fin_checkerboard_diff_sq (by omega : 1 ≤ n) i.1
    simp_rw [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hdy, hdx]
  ring

/-- Lower bound `8 - 4 / m - 4 / n ≤ ‖gradNeumann m n‖ ^ 2` on `m ≥ 2, n ≥ 2`, showing asymptotic
sharpness of the constant `8`. -/
theorem eight_sub_le_norm_gradNeumann_sq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    8 - 4 / (m : ℝ) - 4 / (n : ℝ) ≤ ‖gradNeumann m n‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hmn_pos : (0 : ℝ) < (m : ℝ) * n := mul_pos hm_pos hn_pos
  have hop := (gradNeumann m n).le_opNorm (checkerboardImage m n)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [mul_pow, norm_gradNeumann_checkerboardImage_sq hm hn, norm_checkerboardImage_sq] at hsq
  have hdiv : 4 * (2 * (m : ℝ) * n - m - n) / ((m : ℝ) * n) ≤ ‖gradNeumann m n‖ ^ 2 :=
    (div_le_iff₀ hmn_pos).2 hsq
  have hid : 4 * (2 * (m : ℝ) * n - m - n) / ((m : ℝ) * n) =
      8 - 4 / (m : ℝ) - 4 / (n : ℝ) := by
    field_simp
    ring
  rwa [hid] at hdiv

/-- Asymptotic sharpness of `‖gradNeumann m n‖ ^ 2 ≤ 8`: on square grids `m × m`,
`‖gradNeumann m m‖ ^ 2 → 8` as `m → ∞`. -/
theorem tendsto_norm_gradNeumann_sq :
    Tendsto (fun m : ℕ ↦ ‖gradNeumann m m‖ ^ 2) atTop (𝓝 8) := by
  have hlow : Tendsto (fun m : ℕ ↦ (8 : ℝ) - 4 / (m : ℝ) - 4 / (m : ℝ)) atTop (𝓝 8) := by
    have hlim : Tendsto (fun m : ℕ ↦ (8 : ℝ) - 4 / (m : ℝ) - 4 / (m : ℝ)) atTop (𝓝 (8 - 0 - 0)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa only [sub_zero] using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    exact eight_sub_le_norm_gradNeumann_sq hm hm
  · exact Eventually.of_forall fun m ↦ norm_gradNeumann_sq_le_eight m m

/-- Kernel characterization of `gradNeumann`: on any nonempty grid (`0 < m`, `0 < n`),
`gradNeumann m n u = 0` if and only if `u` is constant. -/
theorem gradNeumann_eq_zero_iff_const {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (u : ImageSpace m n) :
    gradNeumann m n u = 0 ↔ ∃ c : ℝ, u = constImage m n c := by
  constructor
  · intro hzero
    have hy : ∀ (k : ℕ) (hk : k < m) (j : Fin n),
        u (⟨k, hk⟩, j) = u (⟨0, hm⟩, j) := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro hk j
        have hk' : k < m := Nat.lt_of_succ_lt hk
        have hdiff : gradNeumann m n u (⟨k, hk'⟩, j) 0 = 0 := by
          rw [hzero]
          rfl
        rw [gradNeumann_apply_dy, dite_eq_left hk] at hdiff
        exact (sub_eq_zero.1 hdiff).trans (ih hk' j)
    have hx : ∀ (l : ℕ) (hl : l < n),
        u (⟨0, hm⟩, ⟨l, hl⟩) = u (⟨0, hm⟩, ⟨0, hn⟩) := by
      intro l
      induction l with
      | zero => intro _; rfl
      | succ l ih =>
        intro hl
        have hl' : l < n := Nat.lt_of_succ_lt hl
        have hdiff : gradNeumann m n u (⟨0, hm⟩, ⟨l, hl'⟩) 1 = 0 := by
          rw [hzero]
          rfl
        rw [gradNeumann_apply_dx, dite_eq_left hl] at hdiff
        exact (sub_eq_zero.1 hdiff).trans (ih hl')
    refine ⟨u (⟨0, hm⟩, ⟨0, hn⟩), ?_⟩
    ext ⟨i, j⟩
    rw [constImage_apply]
    exact (hy i.1 i.isLt j).trans (hx j.1 j.isLt)
  · rintro ⟨c, rfl⟩
    refine PiLp.ext fun p ↦ PiLp.ext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [gradNeumann_apply_dy, constImage_apply, PiLp.zero_apply]
      split_ifs <;> ring
    · simp only [gradNeumann_apply_dx, constImage_apply, PiLp.zero_apply]
      split_ifs <;> ring

/-! ### 3. Discrete Neumann divergence `div = -D^T` -/

/-- The discrete divergence operator `div = -D^T : DualFieldSpace m n →L[ℝ] ImageSpace m n`. -/
def divNeumann (m n : ℕ) : DualFieldSpace m n →L[ℝ] ImageSpace m n :=
  -(gradNeumann m n).adjoint

/-- Definitional formula for `divNeumann`. -/
theorem divNeumann_def (m n : ℕ) : divNeumann m n = -(gradNeumann m n).adjoint := rfl

/-- Discrete integration-by-parts identity `⟪D u, q⟫ = -⟪u, div q⟫`. -/
theorem inner_gradNeumann_eq_neg_inner_divNeumann {m n : ℕ} (u : ImageSpace m n)
    (q : DualFieldSpace m n) : ⟪gradNeumann m n u, q⟫ = -⟪u, divNeumann m n q⟫ := by
  rw [divNeumann_def, FunLike.coe_neg, Pi.neg_apply, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right, neg_neg]

/-- Discrete integration-by-parts identity `⟪div q, u⟫ = -⟪q, D u⟫`. -/
theorem inner_divNeumann_eq_neg_inner_gradNeumann {m n : ℕ} (q : DualFieldSpace m n)
    (u : ImageSpace m n) : ⟪divNeumann m n q, u⟫ = -⟪q, gradNeumann m n u⟫ := by
  calc
    ⟪divNeumann m n q, u⟫ = ⟪u, divNeumann m n q⟫ := real_inner_comm _ _
    _ = -⟪gradNeumann m n u, q⟫ := by linarith [inner_gradNeumann_eq_neg_inner_divNeumann u q]
    _ = -⟪q, gradNeumann m n u⟫ := by rw [real_inner_comm]

/-- Operator-norm bound `‖divNeumann m n‖ ≤ Real.sqrt 8`. -/
theorem norm_divNeumann_le_sqrt_eight (m n : ℕ) : ‖divNeumann m n‖ ≤ Real.sqrt 8 := by
  rw [divNeumann_def, norm_neg, LinearIsometryEquiv.norm_map]
  exact norm_gradNeumann_le_sqrt_eight m n

/-- Squared operator-norm bound `‖divNeumann m n‖ ^ 2 ≤ 8`. -/
theorem norm_divNeumann_sq_le_eight (m n : ℕ) : ‖divNeumann m n‖ ^ 2 ≤ 8 := by
  rw [divNeumann_def, norm_neg, LinearIsometryEquiv.norm_map]
  exact norm_gradNeumann_sq_le_eight m n

/-- Pointwise quadratic norm bound `‖divNeumann m n q‖ ^ 2 ≤ 8 * ‖q‖ ^ 2`. -/
theorem norm_divNeumann_apply_sq_le_eight {m n : ℕ} (q : DualFieldSpace m n) :
    ‖divNeumann m n q‖ ^ 2 ≤ 8 * ‖q‖ ^ 2 := by
  have hle : ‖divNeumann m n q‖ ≤ Real.sqrt 8 * ‖q‖ :=
    ((divNeumann m n).le_opNorm q).trans
      (mul_le_mul_of_nonneg_right (norm_divNeumann_le_sqrt_eight m n) (norm_nonneg q))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  simpa only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] using hsq

private lemma sum_fin_gradDiff_mul {k : ℕ} (i₀ : Fin k) (w : Fin k → ℝ) :
    ∑ i : Fin k,
        (if h : i.1 + 1 < k then
            (if (⟨i.1 + 1, h⟩ : Fin k) = i₀ then (1 : ℝ) else 0) -
              (if i = i₀ then 1 else 0)
          else 0) * w i =
      (if 0 < i₀.1 then w ⟨i₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i₀.isLt⟩ else 0) -
        (if i₀.1 + 1 < k then w i₀ else 0) := by
  have hsplit : ∀ i : Fin k,
      (if h : i.1 + 1 < k then
          (if (⟨i.1 + 1, h⟩ : Fin k) = i₀ then (1 : ℝ) else 0) -
            (if i = i₀ then 1 else 0)
        else 0) * w i =
        (if h : i.1 + 1 < k then
            if (⟨i.1 + 1, h⟩ : Fin k) = i₀ then w i else 0 else 0) -
          (if i.1 + 1 < k then if i = i₀ then w i else 0 else 0) := fun i ↦ by
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hleft :
      ∑ i : Fin k,
          (if h : i.1 + 1 < k then if (⟨i.1 + 1, h⟩ : Fin k) = i₀ then w i else 0 else 0) =
        if 0 < i₀.1 then
          w ⟨i₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i₀.isLt⟩ else 0 := by
    by_cases h0 : 0 < i₀.1
    · simp only [h0, ↓reduceIte]
      let p₀ : Fin k := ⟨i₀.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i₀.isLt⟩
      rw [Finset.sum_eq_single p₀]
      · have hp : p₀.1 + 1 < k := by have := i₀.isLt; dsimp only [p₀]; omega
        have heq : (⟨p₀.1 + 1, hp⟩ : Fin k) = i₀ := Fin.ext (by dsimp only [p₀]; omega)
        simp only [hp, ↓reduceDIte, heq, ↓reduceIte]; rfl
      · intro i _ hip
        by_cases hi : i.1 + 1 < k
        · have hne : (⟨i.1 + 1, hi⟩ : Fin k) ≠ i₀ := fun heq ↦ hip <| Fin.ext <| by
            have := congrArg Fin.val heq; dsimp only [p₀] at *; omega
          simp [hi, hne]
        · simp [hi]
      · intro hmem; exact absurd (Finset.mem_univ p₀) hmem
    · simp only [h0, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i.1 + 1 < k
      · have hne : (⟨i.1 + 1, hi⟩ : Fin k) ≠ i₀ := fun heq ↦ by
          have := congrArg Fin.val heq; dsimp only at this; omega
        simp [hi, hne]
      · simp [hi]
  have hright :
      ∑ i : Fin k, (if i.1 + 1 < k then if i = i₀ then w i else 0 else 0) =
        if i₀.1 + 1 < k then w i₀ else 0 := by
    rw [Finset.sum_eq_single i₀]
    · by_cases hi : i₀.1 + 1 < k <;> simp [hi]
    · intro i _ hi0
      by_cases hi : i.1 + 1 < k <;> simp [hi, hi0]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  rw [hleft, hright]

/-- Explicit pixel formula for the discrete divergence `divNeumann = -D^T`. -/
theorem divNeumann_apply {m n : ℕ} (q : DualFieldSpace m n) (p : Fin m × Fin n) :
    divNeumann m n q p =
      ((if p.1.1 + 1 < m then q p 0 else 0) -
        (if 0 < p.1.1 then
          q (⟨p.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩, p.2) 0 else 0)) +
      ((if p.2.1 + 1 < n then q p 1 else 0) -
        (if 0 < p.2.1 then
          q (p.1, ⟨p.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩) 1 else 0)) := by
  let e : ImageSpace m n := WithLp.toLp 2 (fun p' : Fin m × Fin n ↦ if p' = p then (1 : ℝ) else 0)
  have he_inner : ⟪e, divNeumann m n q⟫ = divNeumann m n q p := by
    rw [PiLp.inner_apply, Finset.sum_eq_single p]
    · simp [e]
    · intro p' _ hp'; simp [e, hp']
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [← he_inner, ← neg_neg ⟪e, divNeumann m n q⟫, ← inner_gradNeumann_eq_neg_inner_divNeumann,
    PiLp.inner_apply]
  have hpixel : ∀ p' : Fin m × Fin n,
      ⟪gradNeumann m n e p', q p'⟫ =
        gradNeumann m n e p' 0 * q p' 0 + gradNeumann m n e p' 1 * q p' 1 := fun p' ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, mul_comm]
  simp_rw [hpixel, Finset.sum_add_distrib]
  have hdy :
      ∑ p' : Fin m × Fin n, gradNeumann m n e p' 0 * q p' 0 =
        (if 0 < p.1.1 then
            q (⟨p.1.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.1.isLt⟩, p.2) 0 else 0) -
          (if p.1.1 + 1 < m then q p 0 else 0) := by
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single p.2]
    · have hprod : ∀ a : Fin m, ((a, p.2) = p) ↔ a = p.1 := fun a ↦ by
        rcases p with ⟨p1, p2⟩; simp
      have hmatch : ∀ i : Fin m,
          gradNeumann m n e (i, p.2) 0 * q (i, p.2) 0 =
            (if h : i.1 + 1 < m then
                (if (⟨i.1 + 1, h⟩ : Fin m) = p.1 then (1 : ℝ) else 0) -
                  (if i = p.1 then 1 else 0)
              else 0) * q (i, p.2) 0 := fun i ↦ by
        simp only [gradNeumann_apply_dy, e, hprod]
      simp_rw [hmatch]
      simpa using sum_fin_gradDiff_mul p.1 (fun i ↦ q (i, p.2) 0)
    · intro j _ hjp
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne (a : Fin m) : (a, j) ≠ p := fun h ↦ hjp (congrArg Prod.snd h)
      simp [gradNeumann_apply_dy, e, hne]
    · intro hp2; exact absurd (Finset.mem_univ p.2) hp2
  have hdx :
      ∑ p' : Fin m × Fin n, gradNeumann m n e p' 1 * q p' 1 =
        (if 0 < p.2.1 then
            q (p.1, ⟨p.2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2.isLt⟩) 1 else 0) -
          (if p.2.1 + 1 < n then q p 1 else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p.1]
    · have hprod : ∀ b : Fin n, ((p.1, b) = p) ↔ b = p.2 := fun b ↦ by
        rcases p with ⟨p1, p2⟩; simp
      have hmatch : ∀ j : Fin n,
          gradNeumann m n e (p.1, j) 1 * q (p.1, j) 1 =
            (if h : j.1 + 1 < n then
                (if (⟨j.1 + 1, h⟩ : Fin n) = p.2 then (1 : ℝ) else 0) -
                  (if j = p.2 then 1 else 0)
              else 0) * q (p.1, j) 1 := fun j ↦ by
        simp only [gradNeumann_apply_dx, e, hprod]
      simp_rw [hmatch]
      simpa using sum_fin_gradDiff_mul p.2 (fun j ↦ q (p.1, j) 1)
    · intro i _ hip
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne (b : Fin n) : (i, b) ≠ p := fun h ↦ hip (congrArg Prod.fst h)
      simp [gradNeumann_apply_dx, e, hne]
    · intro hp1; exact absurd (Finset.mem_univ p.1) hp1
  rw [hdy, hdx]
  ring

/-! ### 4. Isotropic total variation and dual `ℓ_{2,∞}` ball -/

/-- Discrete isotropic total variation `TV(u) = ‖D u‖_{2,1}` on `m × n` images. -/
def isoTV (m n : ℕ) (u : ImageSpace m n) : ℝ :=
  Optimization.weightedGroupL21 1 (gradNeumann m n u)

/-- Definitional formula for `isoTV`. -/
theorem isoTV_def (m n : ℕ) (u : ImageSpace m n) :
    isoTV m n u = Optimization.weightedGroupL21 1 (gradNeumann m n u) := rfl

/-- Explicit sum-of-square-roots formula for isotropic total variation:
`TV(u) = ∑ p, √((D_y u p) ^ 2 + (D_x u p) ^ 2)`. -/
theorem isoTV_eq_sum_sqrt {m n : ℕ} (u : ImageSpace m n) :
    isoTV m n u = ∑ p : Fin m × Fin n,
      Real.sqrt (gradNeumann m n u p 0 ^ 2 + gradNeumann m n u p 1 ^ 2) := by
  rw [isoTV_def, Optimization.weightedGroupL21_def, one_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `isoTV m n u` is always nonnegative. -/
theorem isoTV_nonneg {m n : ℕ} (u : ImageSpace m n) : 0 ≤ isoTV m n u :=
  Optimization.weightedGroupL21_nonneg zero_le_one (gradNeumann m n u)

/-- Isotropic total variation vanishes on the zero image. -/
@[simp, grind =]
theorem isoTV_zero (m n : ℕ) : isoTV m n 0 = 0 := by
  rw [isoTV_def, map_zero, Optimization.weightedGroupL21_zero]

/-- Positive homogeneity of isotropic total variation: `isoTV m n (c • u) = |c| * isoTV m n u`. -/
theorem isoTV_smul {m n : ℕ} (c : ℝ) (u : ImageSpace m n) :
    isoTV m n (c • u) = |c| * isoTV m n u := by
  rw [isoTV_def, isoTV_def, map_smul, Optimization.weightedGroupL21_def,
    Optimization.weightedGroupL21_def, one_mul, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [WithLp.ofLp_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]

/-- Negation invariance of isotropic total variation. -/
@[simp, grind =]
theorem isoTV_neg {m n : ℕ} (u : ImageSpace m n) : isoTV m n (-u) = isoTV m n u := by
  rw [isoTV_def, isoTV_def, map_neg, Optimization.weightedGroupL21_neg]

/-- `isoTV m n` is convex on `Set.univ`. -/
theorem convexOn_isoTV (m n : ℕ) : ConvexOn ℝ Set.univ (isoTV m n) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [isoTV_def, map_add, map_smul, smul_eq_mul]
  exact (Optimization.convexOn_weightedGroupL21 zero_le_one).2
    (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- `isoTV m n` is continuous on `ImageSpace m n`. -/
@[continuity, fun_prop]
theorem continuous_isoTV (m n : ℕ) : Continuous (isoTV m n) :=
  (Optimization.continuous_weightedGroupL21 1).comp (gradNeumann m n).continuous

/-- On any nonempty grid (`0 < m`, `0 < n`), `isoTV m n u = 0` iff `u` is constant. -/
theorem isoTV_eq_zero_iff_const {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (u : ImageSpace m n) :
    isoTV m n u = 0 ↔ ∃ c : ℝ, u = constImage m n c := by
  rw [← gradNeumann_eq_zero_iff_const hm hn u, isoTV_def, Optimization.weightedGroupL21_def,
    one_mul, Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ norm_nonneg _)]
  simp only [Finset.mem_univ, norm_eq_zero, forall_true_left]
  exact ⟨fun h ↦ by ext p; simp [h p], fun h p ↦ by rw [h]; rfl⟩

/-- Dual `ℓ_{2,∞}` closed ball `C = {q : DualFieldSpace m n | ∀ p, ‖q p‖ ≤ α}`. -/
def dualBall (m n : ℕ) (α : ℝ) : Set (DualFieldSpace m n) :=
  {q | ∀ p, ‖q p‖ ≤ α}

/-- Definitional formula for `dualBall`. -/
theorem dualBall_def (m n : ℕ) (α : ℝ) :
    dualBall m n α = {q : DualFieldSpace m n | ∀ p, ‖q p‖ ≤ α} := rfl

/-- Membership characterization for `dualBall`. -/
@[simp, grind =]
theorem mem_dualBall_iff {m n : ℕ} {α : ℝ} {q : DualFieldSpace m n} :
    q ∈ dualBall m n α ↔ ∀ p, ‖q p‖ ≤ α := Iff.rfl

/-- `dualBall m n α` is convex. -/
theorem convex_dualBall (m n : ℕ) (α : ℝ) : Convex ℝ (dualBall m n α) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab p
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply]
  calc
    ‖a • q₁ p + b • q₂ p‖ ≤ ‖a • q₁ p‖ + ‖b • q₂ p‖ := norm_add_le _ _
    _ = a * ‖q₁ p‖ + b * ‖q₂ p‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * α + b * α := add_le_add (mul_le_mul_of_nonneg_left (hq₁ p) ha)
        (mul_le_mul_of_nonneg_left (hq₂ p) hb)
    _ = α := by rw [← add_mul, hab, one_mul]

/-- `dualBall m n α` is closed. -/
theorem isClosed_dualBall (m n : ℕ) (α : ℝ) : IsClosed (dualBall m n α) := by
  have heq :
      dualBall m n α = ⋂ p : Fin m × Fin n, (fun q : DualFieldSpace m n ↦ ‖q p‖) ⁻¹' Iic α := by
    ext q
    simp [mem_dualBall_iff]
  rw [heq]
  refine isClosed_iInter fun p ↦ isClosed_Iic.preimage ?_
  exact continuous_norm.comp ((continuous_apply p).comp (PiLp.continuous_ofLp 2 _))

/-- `dualBall m n α` is compact. -/
theorem isCompact_dualBall (m n : ℕ) (α : ℝ) : IsCompact (dualBall m n α) := by
  let R := Real.sqrt ((m : ℝ) * n) * max α 0
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : DualFieldSpace m n) R)
    (isClosed_dualBall m n α) fun q hq ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖q‖ ^ 2 ≤ R ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ p : Fin m × Fin n, ‖q p‖ ^ 2 ≤ (max α 0) ^ 2 := fun p ↦
      pow_le_pow_left₀ (norm_nonneg _) ((hq p).trans (le_max_left α 0)) 2
    calc
      ∑ p : Fin m × Fin n, ‖q p‖ ^ 2 ≤ ∑ _p : Fin m × Fin n, (max α 0) ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ hterm p
      _ = ((m : ℝ) * n) * (max α 0) ^ 2 := by simp
      _ = R ^ 2 := by
          dsimp only [R]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (le_max_right α 0))).mp hsq

/-- Zero belongs to `dualBall m n α` whenever `0 ≤ α`. -/
theorem zero_mem_dualBall {m n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    (0 : DualFieldSpace m n) ∈ dualBall m n α :=
  fun _ ↦ by simpa using hα

/-- Properness of the indicator functional `ι_{dualBall m n α}` for `0 ≤ α`. -/
theorem isProper_erealIndicator_dualBall {m n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    TauCeti.IsProper (TauCeti.erealIndicator (dualBall m n α)) :=
  TauCeti.isProper_erealIndicator_iff.2 ⟨0, zero_mem_dualBall hα⟩

/-- Epigraph convexity of `ι_{dualBall m n α}`. -/
theorem convex_epigraph_erealIndicator_dualBall (m n : ℕ) (α : ℝ) :
    Convex ℝ {p : DualFieldSpace m n × ℝ | TauCeti.erealIndicator (dualBall m n α) p.1 ≤ p.2} :=
  TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_dualBall m n α)

/-- Lower semicontinuity of `ι_{dualBall m n α}`. -/
theorem lowerSemicontinuous_erealIndicator_dualBall (m n : ℕ) (α : ℝ) :
    LowerSemicontinuous (TauCeti.erealIndicator (dualBall m n α)) :=
  TauCeti.lowerSemicontinuous_erealIndicator_iff.2 (isClosed_dualBall m n α)

/-- Dual pairing upper bound: for `q ∈ dualBall m n α`, `⟪D u, q⟫ ≤ α * TV(u)`. -/
theorem inner_gradNeumann_le_mul_isoTV {m n : ℕ} {α : ℝ} (u : ImageSpace m n)
    {q : DualFieldSpace m n} (hq : q ∈ dualBall m n α) :
    ⟪gradNeumann m n u, q⟫ ≤ α * isoTV m n u := by
  rw [PiLp.inner_apply, isoTV_def, Optimization.weightedGroupL21_def, one_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  calc
    ⟪gradNeumann m n u p, q p⟫ ≤ ‖gradNeumann m n u p‖ * ‖q p‖ := real_inner_le_norm _ _
    _ ≤ ‖gradNeumann m n u p‖ * α := mul_le_mul_of_nonneg_left (hq p) (norm_nonneg _)
    _ = α * ‖gradNeumann m n u p‖ := mul_comm _ _

/-- Dual attainment for `0 ≤ α`: there exists `q ∈ dualBall m n α` with `⟪D u, q⟫ = α * TV(u)`. -/
theorem exists_mem_dualBall_inner_gradNeumann_eq_mul_isoTV {m n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (u : ImageSpace m n) :
    ∃ q ∈ dualBall m n α, ⟪gradNeumann m n u, q⟫ = α * isoTV m n u := by
  classical
  let q : DualFieldSpace m n := WithLp.toLp 2 fun p : Fin m × Fin n ↦
    if gradNeumann m n u p = 0 then 0 else (α / ‖gradNeumann m n u p‖) • gradNeumann m n u p
  refine ⟨q, fun p ↦ ?_, ?_⟩
  · by_cases hp : gradNeumann m n u p = 0
    · simpa [q, hp] using hα
    · have hpos : 0 < ‖gradNeumann m n u p‖ := norm_pos_iff.2 hp
      simp only [q, hp, ↓reduceIte, norm_smul, Real.norm_of_nonneg (div_nonneg hα hpos.le),
        div_mul_cancel₀ _ hpos.ne', le_rfl]
  · rw [PiLp.inner_apply, isoTV_def, Optimization.weightedGroupL21_def, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : gradNeumann m n u p = 0
    · simp [q, hp]
    · have hpos : 0 < ‖gradNeumann m n u p‖ := norm_pos_iff.2 hp
      simp only [q, hp, ↓reduceIte, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hpos.ne']

/-- Dual supremum representation of isotropic total variation for `0 ≤ α`:
`α * TV(u) = sup_{q ∈ dualBall m n α} ⟪D u, q⟫`. -/
theorem mul_isoTV_eq_sSup_dualBall {m n : ℕ} {α : ℝ} (hα : 0 ≤ α) (u : ImageSpace m n) :
    α * isoTV m n u = sSup ((fun q ↦ ⟪gradNeumann m n u, q⟫) '' dualBall m n α) := by
  obtain ⟨qStar, hqStar_mem, hqStar_eq⟩ := exists_mem_dualBall_inner_gradNeumann_eq_mul_isoTV hα u
  have hne : ((fun q ↦ ⟪gradNeumann m n u, q⟫) '' dualBall m n α).Nonempty :=
    ⟨⟪gradNeumann m n u, qStar⟫, qStar, hqStar_mem, rfl⟩
  have hbdd : BddAbove ((fun q ↦ ⟪gradNeumann m n u, q⟫) '' dualBall m n α) :=
    ⟨α * isoTV m n u, by rintro _ ⟨q, hq, rfl⟩; exact inner_gradNeumann_le_mul_isoTV u hq⟩
  refine le_antisymm ?_ (csSup_le hne ?_)
  · rw [← hqStar_eq]
    exact le_csSup hbdd ⟨qStar, hqStar_mem, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact inner_gradNeumann_le_mul_isoTV u hq

/-! ### 5. Pixelwise dual-ball projection and proximal identification -/

/-- Pixelwise Euclidean projection onto the dual ball `dualBall m n α`. -/
def projL2InfBall {m n : ℕ} (α : ℝ) (q : DualFieldSpace m n) : DualFieldSpace m n :=
  WithLp.toLp 2 (fun p ↦ TauCeti.projClosedBall 0 α (q p))

/-- Definitional formula for `projL2InfBall`. -/
theorem projL2InfBall_def {m n : ℕ} (α : ℝ) (q : DualFieldSpace m n) :
    projL2InfBall α q = WithLp.toLp 2 (fun p ↦ TauCeti.projClosedBall 0 α (q p)) := rfl

/-- Pixel evaluation of `projL2InfBall`. -/
@[simp, grind =]
theorem projL2InfBall_apply {m n : ℕ} (α : ℝ) (q : DualFieldSpace m n) (p : Fin m × Fin n) :
    projL2InfBall α q p = TauCeti.projClosedBall 0 α (q p) := rfl

/-- Projecting the zero dual vector field returns zero. -/
@[simp, grind =]
theorem projL2InfBall_zero {m n : ℕ} (α : ℝ) :
    projL2InfBall α (0 : DualFieldSpace m n) = 0 := by
  ext p; simp

/-- Projecting onto `dualBall m n 0` returns zero. -/
@[simp, grind =]
theorem projL2InfBall_zero_radius {m n : ℕ} (q : DualFieldSpace m n) :
    projL2InfBall 0 q = 0 := by
  ext p; simp

/-- For `0 ≤ α`, `projL2InfBall α q` lies in `dualBall m n α`. -/
theorem mem_dualBall_projL2InfBall {m n : ℕ} {α : ℝ} (hα : 0 ≤ α) (q : DualFieldSpace m n) :
    projL2InfBall α q ∈ dualBall m n α := by
  intro p
  rw [projL2InfBall_apply]
  simpa only [sub_zero] using
    TauCeti.norm_projClosedBall_sub_le (c := (0 : EuclideanSpace ℝ (Fin 2))) hα (q p)

/-- `projL2InfBall α` fixes every dual field already in `dualBall m n α`. -/
theorem projL2InfBall_of_mem {m n : ℕ} {α : ℝ} {q : DualFieldSpace m n}
    (hq : q ∈ dualBall m n α) : projL2InfBall α q = q := by
  refine PiLp.ext fun p ↦ ?_
  rw [projL2InfBall_apply]
  exact TauCeti.projClosedBall_of_norm_sub_le (c := (0 : EuclideanSpace ℝ (Fin 2)))
    (by simpa only [sub_zero] using hq p)

/-- For `0 ≤ α`, `projL2InfBall α q = q` iff `q ∈ dualBall m n α`. -/
theorem projL2InfBall_eq_self_iff {m n : ℕ} {α : ℝ} (hα : 0 ≤ α) {q : DualFieldSpace m n} :
    projL2InfBall α q = q ↔ q ∈ dualBall m n α :=
  ⟨fun h ↦ h ▸ mem_dualBall_projL2InfBall hα q, projL2InfBall_of_mem⟩

/-- For `0 ≤ α`, `projL2InfBall α` is idempotent. -/
@[simp, grind =]
theorem projL2InfBall_idempotent {m n : ℕ} {α : ℝ} (hα : 0 ≤ α) (q : DualFieldSpace m n) :
    projL2InfBall α (projL2InfBall α q) = projL2InfBall α q :=
  projL2InfBall_of_mem (mem_dualBall_projL2InfBall hα q)

/-- Variational inequality characterizing `projL2InfBall`: for every `r ∈ dualBall m n α`,
`⟪q - projL2InfBall α q, r - projL2InfBall α q⟫ ≤ 0`. -/
theorem inner_sub_projL2InfBall_nonpos {m n : ℕ} (α : ℝ) (q : DualFieldSpace m n)
    {r : DualFieldSpace m n} (hr : r ∈ dualBall m n α) :
    ⟪q - projL2InfBall α q, r - projL2InfBall α q⟫ ≤ 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun p _ ↦ ?_
  have hrp : r p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) α :=
    mem_closedBall_zero_iff.2 (hr p)
  exact TauCeti.inner_sub_projClosedBall_nonpos 0 α (q p) hrp

/-- Firm Pythagorean decrease of `projL2InfBall α` toward any `r ∈ dualBall m n α`. -/
theorem norm_projL2InfBall_sub_sq_add_norm_sq_le {m n : ℕ} (α : ℝ) (q : DualFieldSpace m n)
    {r : DualFieldSpace m n} (hr : r ∈ dualBall m n α) :
    ‖projL2InfBall α q - r‖ ^ 2 + ‖q - projL2InfBall α q‖ ^ 2 ≤ ‖q - r‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hrp : r p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) α :=
    mem_closedBall_zero_iff.2 (hr p)
  exact TauCeti.norm_projClosedBall_sub_sq_add_norm_sq_le 0 α (q p) hrp

/-- Nonexpansiveness of `projL2InfBall α` toward any `r ∈ dualBall m n α`. -/
theorem norm_projL2InfBall_sub_le_norm_sub {m n : ℕ} (α : ℝ) (q : DualFieldSpace m n)
    {r : DualFieldSpace m n} (hr : r ∈ dualBall m n α) :
    ‖projL2InfBall α q - r‖ ≤ ‖q - r‖ := by
  have hsq : ‖projL2InfBall α q - r‖ ^ 2 ≤ ‖q - r‖ ^ 2 := by
    linarith [norm_projL2InfBall_sub_sq_add_norm_sq_le α q hr,
      sq_nonneg ‖q - projL2InfBall α q‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Global 1-Lipschitz nonexpansiveness of `projL2InfBall α` for `0 ≤ α`. -/
theorem norm_projL2InfBall_sub_le {m n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (q₁ q₂ : DualFieldSpace m n) :
    ‖projL2InfBall α q₁ - projL2InfBall α q₂‖ ≤ ‖q₁ - q₂‖ := by
  have hsq : ‖projL2InfBall α q₁ - projL2InfBall α q₂‖ ^ 2 ≤ ‖q₁ - q₂‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    exact pow_le_pow_left₀ (norm_nonneg _)
      (TauCeti.norm_projClosedBall_sub_projClosedBall_le 0 hα (q₁ p) (q₂ p)) 2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Continuity of `projL2InfBall α` for `0 ≤ α`. -/
theorem continuous_projL2InfBall {m n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    Continuous (projL2InfBall (m := m) (n := n) α) := by
  have hlip : LipschitzWith 1 (projL2InfBall (m := m) (n := n) α) :=
    LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using norm_projL2InfBall_sub_le hα q₁ q₂
  exact hlip.continuous

/-- **Proximal identification**: for `0 ≤ α` and `0 < τ`, the Hilbert proximal operator of the
indicator functional `ι_{dualBall m n α}` equals `projL2InfBall α`. -/
theorem proximalMap_erealIndicator_dualBall_eq_projL2InfBall {m n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {τ : ℝ≥0} (hτ : 0 < τ) (q : DualFieldSpace m n) :
    TauCeti.proximalMap (TauCeti.erealIndicator (dualBall m n α)) τ q = projL2InfBall α q := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let φ : DualFieldSpace m n → EReal := TauCeti.erealIndicator (dualBall m n α)
  let p : DualFieldSpace m n := projL2InfBall α q
  have hφ : TauCeti.IsProper φ := isProper_erealIndicator_dualBall hα
  have hconv : Convex ℝ {r : DualFieldSpace m n × ℝ | φ r.1 ≤ r.2} :=
    convex_epigraph_erealIndicator_dualBall m n α
  have hlsc : LowerSemicontinuous φ := lowerSemicontinuous_erealIndicator_dualBall m n α
  have hp_mem : p ∈ dualBall m n α := mem_dualBall_projL2InfBall hα q
  have hsub : ((τ : ℝ)⁻¹ • (q - p)) ∈
      TauCeti.subdifferential (innerₗ (DualFieldSpace m n)) φ p := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨TauCeti.erealIndicator_ne_bot _ _, ?_, fun r ↦ ?_⟩
    · rw [ne_eq, TauCeti.erealIndicator_eq_top_iff, not_not]
      exact hp_mem
    · by_cases hr : r ∈ dualBall m n α
      · rw [show φ p = 0 from TauCeti.erealIndicator_of_mem hp_mem,
          show φ r = 0 from TauCeti.erealIndicator_of_mem hr, zero_add,
          innerₗ_apply_apply, real_inner_smul_right, real_inner_comm,
          ← EReal.coe_zero, EReal.coe_le_coe_iff]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hτ_pos.le)
          (inner_sub_projL2InfBall_nonpos α q hr)
      · rw [show φ r = ⊤ from TauCeti.erealIndicator_of_notMem hr]
        exact le_top
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hτ).2
    ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hτ).2 hsub)).symm

/-- Global-norm radial rescaling `x ↦ (max α ‖x‖)⁻¹ • x`, contrasting with the pixelwise
projection `projL2InfBall α`. -/
def literalGlobalProjC {m n : ℕ} (α : ℝ) (x : DualFieldSpace m n) : DualFieldSpace m n :=
  (max α ‖x‖)⁻¹ • x

/-- Definitional formula for `literalGlobalProjC`. -/
theorem literalGlobalProjC_def {m n : ℕ} (α : ℝ) (x : DualFieldSpace m n) :
    literalGlobalProjC α x = (max α ‖x‖)⁻¹ • x := rfl

/-- Pixel evaluation of `literalGlobalProjC`. -/
@[simp, grind =]
theorem literalGlobalProjC_apply {m n : ℕ} (α : ℝ) (x : DualFieldSpace m n) (p : Fin m × Fin n) :
    literalGlobalProjC α x p = (max α ‖x‖)⁻¹ • x p := rfl

/-- `literalGlobalProjC α` sends zero to zero. -/
@[simp, grind =]
theorem literalGlobalProjC_zero {m n : ℕ} (α : ℝ) :
    literalGlobalProjC α (0 : DualFieldSpace m n) = 0 := by
  simp [literalGlobalProjC_def]

/-! ### 6. Concrete `2 × 2` image benchmark -/

/-- Concrete non-constant `2 × 2` image `[[0, 4], [3, 0]]` attaining integer isotropic TV `12` via a
`3-4-5` Pythagorean corner at `(0, 0)`. -/
def benchmarkImage2x2 : ImageSpace 2 2 :=
  WithLp.toLp 2 fun p : Fin 2 × Fin 2 ↦
    match p with | (0, 0) => 0 | (0, 1) => 4 | (1, 0) => 3 | (1, 1) => 0

/-- Pixel evaluation of `benchmarkImage2x2`. -/
@[simp, grind =]
theorem benchmarkImage2x2_apply (p : Fin 2 × Fin 2) :
    benchmarkImage2x2 p =
      match p with | (0, 0) => 0 | (0, 1) => 4 | (1, 0) => 3 | (1, 1) => 0 := rfl

/-- `benchmarkImage2x2` has nonzero Neumann gradient (hence is non-constant). -/
theorem gradNeumann_benchmarkImage2x2_ne_zero : gradNeumann 2 2 benchmarkImage2x2 ≠ 0 := by
  intro h
  have h00 : gradNeumann 2 2 benchmarkImage2x2 (0, 0) 0 = 0 := by rw [h]; rfl
  norm_num [gradNeumann_apply_dy] at h00

/-- Exact isotropic total variation of `benchmarkImage2x2`: `isoTV 2 2 benchmarkImage2x2 = 12`. -/
theorem isoTV_benchmarkImage2x2 : isoTV 2 2 benchmarkImage2x2 = 12 := by
  rw [isoTV_eq_sum_sqrt, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [gradNeumann_apply_dy, gradNeumann_apply_dx, benchmarkImage2x2_apply]
  norm_num
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Concrete dual-ball projection check on `gradNeumann 2 2 benchmarkImage2x2` at radius `α = 4`:
the projected field lies in `dualBall 2 2 4`, differs from the unprojected gradient at `(0, 0)`
where its norm saturates `4`, and fixes pixel `(0, 1)` where the norm already equals `4`. -/
theorem projL2InfBall_benchmarkImage2x2 :
    projL2InfBall 4 (gradNeumann 2 2 benchmarkImage2x2) ∈ dualBall 2 2 4 ∧
      projL2InfBall 4 (gradNeumann 2 2 benchmarkImage2x2) ≠ gradNeumann 2 2 benchmarkImage2x2 ∧
      ‖projL2InfBall 4 (gradNeumann 2 2 benchmarkImage2x2) (0, 0)‖ = 4 ∧
      projL2InfBall 4 (gradNeumann 2 2 benchmarkImage2x2) (0, 1) =
        gradNeumann 2 2 benchmarkImage2x2 (0, 1) := by
  have hα : (0 : ℝ) ≤ 4 := by norm_num
  have hg00 : ‖gradNeumann 2 2 benchmarkImage2x2 (0, 0)‖ = 5 := by
    have hsq : ‖gradNeumann 2 2 benchmarkImage2x2 (0, 0)‖ ^ 2 = 25 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [gradNeumann_apply_dy, gradNeumann_apply_dx]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, show (25 : ℝ) = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hg01 : ‖gradNeumann 2 2 benchmarkImage2x2 (0, 1)‖ = 4 := by
    have hsq : ‖gradNeumann 2 2 benchmarkImage2x2 (0, 1)‖ ^ 2 = 16 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [gradNeumann_apply_dy, gradNeumann_apply_dx]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, show (16 : ℝ) = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨mem_dualBall_projL2InfBall hα _, fun heq ↦ ?_, ?_, ?_⟩
  · have hle := (projL2InfBall_eq_self_iff hα).1 heq (0, 0); linarith [hg00]
  · rw [projL2InfBall_apply,
      TauCeti.projClosedBall_of_lt_norm_sub (by rw [sub_zero, hg00]; norm_num),
      zero_add, sub_zero, hg00, norm_smul, Real.norm_of_nonneg (by norm_num), hg00]
    norm_num
  · rw [projL2InfBall_apply]
    exact TauCeti.projClosedBall_of_norm_sub_le (by rw [sub_zero, hg01])

end ImagingInverse

end
