module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Stefan Kindermann, Elena
   Resmerita, Luminita Vese, "Applications of multiscale hierarchical decomposition to blind
   deconvolution", arXiv:2409.08734, https://arxiv.org/abs/2409.08734. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.RectangularDFT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2409_08734.PointwiseAnalysis

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Two-Dimensional MHDM Formulation and Zero-Frequency Mean Constraints

This module formalizes under standard Lean axioms Section 4.1 (*Discretization and
Implementation*, lines 474–506) of Wolf, Kindermann, Resmerita, and Vese, *Applications of
multiscale hierarchical decomposition to blind deconvolution* (`arXiv:2409.08734v1`).

## Main declarations

* `discreteWeight`, `discreteSobolevNormSq`: discrete $m \times n$ Fourier Bessel Sobolev weight
  $\Delta_{i,j}$ and squared discrete $H^r$ norm (`discreteWeight_zero`, `one_le_discreteWeight`,
  `discreteWeight_neg`, `discreteSobolevNormSq_zero_order`, `discreteSobolevNormSq_sub_le`).
* `discreteConv2D`, `dft2D_discreteConv2D`, `discreteSpatialObj`, `discreteFourierObj`:
  two-dimensional circular convolution on $\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$,
  its `ZMod.dft2D` convolution identity, and the 2D Parseval equivalence between the spatial and
  frequency-wise MHDM step objectives (`discreteSpatialObj_eq_inv_mul_discreteFourierObj`,
  `discreteSpatialObj_eq_inv_mul_sum_pointwiseObj`, `discreteSpatialObj_le_of_isPointwiseMin`).
* `discreteInitialU`, `discreteInitialK`, `isPointwiseMin_discreteInitial`: closed-form discrete
  $n = 0$ Burger–Scherzer Fourier updates and global pointwise optimality.
* `discreteStepU`, `discreteStepK`, `discreteCumU`, `discreteCumK`, `discreteStep_step_properties`,
  `discreteStep_hermitian`: discrete $n \ge 1$ increment selection, global pointwise optimality,
  non-negativity of $\hat k^{(n)}_{i,j}$, root characterization via `repairedQuintic`, and
  Hermitian conjugate symmetry.
* `discreteMeanImageConstraint`, `discreteMeanKernelConstraint`,
  `discrete_mean_constraints_iff_zero_freq`, `discrete_zero_freq_increment_iff`: equivalence
  between spatial mean preservation and the zero-frequency update rule at $(0, 0)$.
* `sampleKernel2x2`, `sampleImage2x2`, `discrete_witness_two_by_two`: concrete `[NeZero m]`
  `[NeZero n]` witness on $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$.

## Source correspondence

* Discrete Bessel Sobolev weight and norm (`ex_article.tex`, Section 4.1, lines 475–480):
  `discreteWeight`, `discreteWeight_zero`, `one_le_discreteWeight`, `discreteWeight_pos`,
  `discreteWeight_neg`, `discreteSobolevNormSq`, `discreteSobolevNormSq_nonneg`,
  `discreteSobolevNormSq_zero`, `discreteSobolevNormSq_zero_order`, `discreteSobolevNormSq_sub_le`.
* Discrete 2D MHDM step objective (`ex_article.tex`, Section 4.1, eq. (4.1), lines 481–483):
  `discreteConv2D`, `dft2D_discreteConv2D`, `discreteSpatialObj`, `discreteFourierObj`,
  `discreteSpatialObj_eq_inv_mul_discreteFourierObj`,
  `discreteSpatialObj_eq_inv_mul_sum_pointwiseObj`, `discreteSpatialObj_le_of_isPointwiseMin`.
* Discrete $n = 0$ Burger–Scherzer updates (`ex_article.tex`, Section 4.1, lines 484–488):
  `discreteInitialU`, `discreteInitialK`, `discreteInitialU_eq_burgerScherzerU`,
  `discreteInitialK_eq_burgerScherzerK`, `isPointwiseMin_discreteInitial`.
* Discrete $n \ge 1$ quintic root selection (`ex_article.tex`, Section 4.1, lines 489–493):
  `discreteStepU`, `discreteStepK`, `discreteCumU`, `discreteCumK`, `discreteStep_step_properties`,
  `discreteStep_hermitian`.
* Discrete mean constraints and zero-frequency updates (`ex_article.tex`, Section 4.1,
  lines 493–506): `discreteMeanImageConstraint`, `discreteMeanKernelConstraint`,
  `discrete_mean_constraints_iff_zero_freq`, `discrete_zero_freq_increment_iff`.

## Formalization Notes

None (in lines 494–496 of `ex_article.tex`, $1$-based matrix indices $(1,1)$ correspond to $(0,0)$
in `ZMod m × ZMod n`, and $f^{(n)}_{i,j}$ / $\hat k_{i,1} = 1$ denote the fixed datum $f_{i,j}$
and zero-frequency entry $\hat k_{1,1} = 1$).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_08734

open scoped BigOperators

/-! ### 1. Discrete Bessel Sobolev weight and norm -/

/-- Discrete $m \times n$ Fourier Bessel Sobolev weight $\Delta_{i,j}$ on
$\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (Section 4.1). -/
def discreteWeight (m n : ℕ) (p : ZMod m × ZMod n) : ℝ :=
  1 + 2 * (m : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * (p.1.val : ℝ) / (m : ℝ))) +
    2 * (n : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * (p.2.val : ℝ) / (n : ℝ)))

theorem discreteWeight_def (m n : ℕ) :
    discreteWeight m n = fun p : ZMod m × ZMod n ↦
      1 + 2 * (m : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * (p.1.val : ℝ) / (m : ℝ))) +
        2 * (n : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * (p.2.val : ℝ) / (n : ℝ))) := by
  rfl

@[simp, grind =]
theorem discreteWeight_apply (m n : ℕ) (p : ZMod m × ZMod n) :
    discreteWeight m n p =
      1 + 2 * (m : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * (p.1.val : ℝ) / (m : ℝ))) +
        2 * (n : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * (p.2.val : ℝ) / (n : ℝ))) := by
  rfl

theorem discreteWeight_zero (m n : ℕ) : discreteWeight m n 0 = 1 := by
  simp [discreteWeight]

theorem one_le_discreteWeight (m n : ℕ) (p : ZMod m × ZMod n) : 1 ≤ discreteWeight m n p := by
  have hc1 : 0 ≤ 1 - Real.cos (2 * Real.pi * (p.1.val : ℝ) / (m : ℝ)) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  have hc2 : 0 ≤ 1 - Real.cos (2 * Real.pi * (p.2.val : ℝ) / (n : ℝ)) :=
    sub_nonneg.mpr (Real.cos_le_one _)
  have ht1 : 0 ≤ 2 * (m : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * (p.1.val : ℝ) / (m : ℝ))) := by
    positivity
  have ht2 : 0 ≤ 2 * (n : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * (p.2.val : ℝ) / (n : ℝ))) := by
    positivity
  rw [discreteWeight_apply]
  linarith

theorem discreteWeight_pos (m n : ℕ) (p : ZMod m × ZMod n) : 0 < discreteWeight m n p :=
  lt_of_lt_of_le zero_lt_one (one_le_discreteWeight m n p)

private theorem discreteWeight_term_neg (N : ℕ) (x : ZMod N) :
    2 * (N : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * ((-x).val : ℝ) / (N : ℝ))) =
      2 * (N : ℝ) ^ 2 * (1 - Real.cos (2 * Real.pi * (x.val : ℝ) / (N : ℝ))) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have : NeZero N := ⟨hN⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hx_pos : 0 < x.val := by
        by_contra h0
        have hv0 : x.val = 0 := Nat.eq_zero_of_not_pos h0
        exact hx ((ZMod.val_eq_zero x).mp hv0)
      have hx_lt : x.val < N := ZMod.val_lt x
      have hneg_cast : ((N - x.val : ℕ) : ZMod N) = -x := by
        rw [Nat.cast_sub hx_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      have hneg_val : (-x).val = N - x.val := by
        rw [← hneg_cast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hang : 2 * Real.pi * ((-x).val : ℝ) / (N : ℝ) =
          -(2 * Real.pi * (x.val : ℝ) / (N : ℝ) - 2 * Real.pi) := by
        rw [hneg_val, Nat.cast_sub hx_lt.le]
        field_simp [hN_ne]
        ring
      rw [hang, Real.cos_neg, Real.cos_sub_two_pi]

theorem discreteWeight_neg (m n : ℕ) (p : ZMod m × ZMod n) :
    discreteWeight m n (-p) = discreteWeight m n p := by
  simp only [discreteWeight_apply, Prod.fst_neg, Prod.snd_neg, discreteWeight_term_neg]

/-- Squared discrete $H^r$ Bessel Sobolev norm
$\|u\|_{H^r}^2 = \sum_{p} \Delta_p^r |\hat u_p|^2$ on
$\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (Section 4.1). -/
def discreteSobolevNormSq {m n : ℕ} [NeZero m] [NeZero n] (r : ℝ)
    (u : ZMod m × ZMod n → ℝ) : ℝ :=
  ∑ p : ZMod m × ZMod n, discreteWeight m n p ^ r * ‖ZMod.dft2D (fun q ↦ (u q : ℂ)) p‖ ^ 2

theorem discreteSobolevNormSq_def {m n : ℕ} [NeZero m] [NeZero n] (r : ℝ) :
    discreteSobolevNormSq r = fun u : ZMod m × ZMod n → ℝ ↦
      ∑ p : ZMod m × ZMod n, discreteWeight m n p ^ r * ‖ZMod.dft2D (fun q ↦ (u q : ℂ)) p‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem discreteSobolevNormSq_apply {m n : ℕ} [NeZero m] [NeZero n] (r : ℝ)
    (u : ZMod m × ZMod n → ℝ) :
    discreteSobolevNormSq r u =
      ∑ p : ZMod m × ZMod n, discreteWeight m n p ^ r * ‖ZMod.dft2D (fun q ↦ (u q : ℂ)) p‖ ^ 2 := by
  rfl

theorem discreteSobolevNormSq_nonneg {m n : ℕ} [NeZero m] [NeZero n] (r : ℝ)
    (u : ZMod m × ZMod n → ℝ) : 0 ≤ discreteSobolevNormSq r u := by
  rw [discreteSobolevNormSq_apply]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  have hw : 0 ≤ discreteWeight m n p ^ r :=
    (Real.rpow_pos_of_pos (discreteWeight_pos m n p) r).le
  positivity

theorem discreteSobolevNormSq_zero {m n : ℕ} [NeZero m] [NeZero n] (r : ℝ) :
    discreteSobolevNormSq r (0 : ZMod m × ZMod n → ℝ) = 0 := by
  have h0 : (fun q : ZMod m × ZMod n ↦ (((0 : ZMod m × ZMod n → ℝ) q : ℝ) : ℂ)) = 0 := by
    ext q; simp
  rw [discreteSobolevNormSq_apply, h0, ZMod.dft2D_zero]
  simp

theorem discreteSobolevNormSq_zero_order {m n : ℕ} [NeZero m] [NeZero n]
    (u : ZMod m × ZMod n → ℝ) :
    discreteSobolevNormSq (0 : ℝ) u = (m * n : ℝ) * ∑ p : ZMod m × ZMod n, (u p) ^ 2 := by
  rw [discreteSobolevNormSq_apply]
  simp only [Real.rpow_zero, one_mul]
  rw [ZMod.sum_norm_dft2D_sq_eq (fun q ↦ (u q : ℂ))]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem discreteSobolevNormSq_sub_le {m n : ℕ} [NeZero m] [NeZero n] (r : ℝ)
    (u₁ u₂ : ZMod m × ZMod n → ℝ) :
    discreteSobolevNormSq r (u₁ - u₂) ≤
      2 * (discreteSobolevNormSq r u₁ + discreteSobolevNormSq r u₂) := by
  have hdft_sub : ZMod.dft2D (fun q : ZMod m × ZMod n ↦ (((u₁ - u₂) q : ℝ) : ℂ)) =
      ZMod.dft2D (fun q ↦ (u₁ q : ℂ)) - ZMod.dft2D (fun q ↦ (u₂ q : ℂ)) := by
    have hfun : (fun q : ZMod m × ZMod n ↦ (((u₁ - u₂) q : ℝ) : ℂ)) =
        (fun q ↦ (u₁ q : ℂ)) - (fun q ↦ (u₂ q : ℂ)) := by
      ext q; simp
    rw [hfun, map_sub]
  rw [discreteSobolevNormSq_apply, discreteSobolevNormSq_apply, discreteSobolevNormSq_apply,
    hdft_sub, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hw : 0 ≤ discreteWeight m n p ^ r :=
    (Real.rpow_pos_of_pos (discreteWeight_pos m n p) r).le
  have hnorm : ‖(ZMod.dft2D (fun q ↦ (u₁ q : ℂ)) - ZMod.dft2D (fun q ↦ (u₂ q : ℂ))) p‖ ^ 2 ≤
      2 * (‖ZMod.dft2D (fun q ↦ (u₁ q : ℂ)) p‖ ^ 2 +
        ‖ZMod.dft2D (fun q ↦ (u₂ q : ℂ)) p‖ ^ 2) := by
    rw [Pi.sub_apply]
    have htri := norm_sub_le (ZMod.dft2D (fun q ↦ (u₁ q : ℂ)) p)
      (ZMod.dft2D (fun q ↦ (u₂ q : ℂ)) p)
    have hnonneg : 0 ≤ ‖ZMod.dft2D (fun q ↦ (u₁ q : ℂ)) p - ZMod.dft2D (fun q ↦ (u₂ q : ℂ)) p‖ :=
      norm_nonneg _
    nlinarith [sq_nonneg (‖ZMod.dft2D (fun q ↦ (u₁ q : ℂ)) p‖ -
      ‖ZMod.dft2D (fun q ↦ (u₂ q : ℂ)) p‖)]
  calc discreteWeight m n p ^ r *
        ‖(ZMod.dft2D (fun q ↦ (u₁ q : ℂ)) - ZMod.dft2D (fun q ↦ (u₂ q : ℂ))) p‖ ^ 2
      ≤ discreteWeight m n p ^ r *
          (2 * (‖ZMod.dft2D (fun q ↦ (u₁ q : ℂ)) p‖ ^ 2 +
            ‖ZMod.dft2D (fun q ↦ (u₂ q : ℂ)) p‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm hw
    _ = 2 * (discreteWeight m n p ^ r * ‖ZMod.dft2D (fun q ↦ (u₁ q : ℂ)) p‖ ^ 2 +
          discreteWeight m n p ^ r * ‖ZMod.dft2D (fun q ↦ (u₂ q : ℂ)) p‖ ^ 2) := by
        ring

/-! ### 2. 2D circular convolution and 2D DFT Plancherel–convolution equivalence -/

/-- Two-dimensional periodic (circular) convolution on
$\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$. -/
def discreteConv2D {m n : ℕ} [NeZero m] [NeZero n] (k u : ZMod m × ZMod n → ℝ)
    (p : ZMod m × ZMod n) : ℝ :=
  ∑ q : ZMod m × ZMod n, k q * u (p - q)

theorem discreteConv2D_def {m n : ℕ} [NeZero m] [NeZero n] (k u : ZMod m × ZMod n → ℝ) :
    discreteConv2D k u = fun p : ZMod m × ZMod n ↦ ∑ q : ZMod m × ZMod n, k q * u (p - q) := by
  rfl

@[simp, grind =]
theorem discreteConv2D_apply {m n : ℕ} [NeZero m] [NeZero n] (k u : ZMod m × ZMod n → ℝ)
    (p : ZMod m × ZMod n) :
    discreteConv2D k u p = ∑ q : ZMod m × ZMod n, k q * u (p - q) := by
  rfl

/-- Two-dimensional discrete Fourier convolution theorem: `ZMod.dft2D` maps `discreteConv2D k u`
to the pointwise product of `ZMod.dft2D k` and `ZMod.dft2D u`. -/
theorem dft2D_discreteConv2D {m n : ℕ} [NeZero m] [NeZero n]
    (k u : ZMod m × ZMod n → ℝ) (q : ZMod m × ZMod n) :
    ZMod.dft2D (fun p ↦ (discreteConv2D k u p : ℂ)) q =
      ZMod.dft2D (fun p ↦ (k p : ℂ)) q * ZMod.dft2D (fun p ↦ (u p : ℂ)) q := by
  simp only [ZMod.dft2D_apply, discreteConv2D_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    smul_eq_mul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight r) _ _ fun p ↦ ?_
  simp only [Equiv.subRight_apply, Prod.fst_sub, Prod.snd_sub]
  have h1 : -(p.1 * q.1) = -((p.1 - r.1) * q.1) + -(r.1 * q.1) := by ring
  have h2 : -(p.2 * q.2) = -((p.2 - r.2) * q.2) + -(r.2 * q.2) := by ring
  rw [h1, h2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  ring

/-- Spatial discrete MHDM step objective on
$\mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (Section 4.1, eq. (4.1)). -/
def discreteSpatialObj {m n : ℕ} [NeZero m] [NeZero n] (r s lam mu : ℝ)
    (f uPrev kPrev u k : ZMod m × ZMod n → ℝ) : ℝ :=
  (∑ p : ZMod m × ZMod n, (discreteConv2D (k + kPrev) (u + uPrev) p - f p) ^ 2) +
    (m * n : ℝ)⁻¹ * (lam * discreteSobolevNormSq r u + mu * discreteSobolevNormSq s k)

theorem discreteSpatialObj_def {m n : ℕ} [NeZero m] [NeZero n] (r s lam mu : ℝ)
    (f uPrev kPrev u k : ZMod m × ZMod n → ℝ) :
    discreteSpatialObj r s lam mu f uPrev kPrev u k =
      (∑ p : ZMod m × ZMod n, (discreteConv2D (k + kPrev) (u + uPrev) p - f p) ^ 2) +
        (m * n : ℝ)⁻¹ * (lam * discreteSobolevNormSq r u + mu * discreteSobolevNormSq s k) := by
  rfl

@[simp, grind =]
theorem discreteSpatialObj_apply {m n : ℕ} [NeZero m] [NeZero n] (r s lam mu : ℝ)
    (f uPrev kPrev u k : ZMod m × ZMod n → ℝ) :
    discreteSpatialObj r s lam mu f uPrev kPrev u k =
      (∑ p : ZMod m × ZMod n, (discreteConv2D (k + kPrev) (u + uPrev) p - f p) ^ 2) +
        (m * n : ℝ)⁻¹ * (lam * discreteSobolevNormSq r u + mu * discreteSobolevNormSq s k) := by
  rfl

/-- Frequency-space discrete MHDM step objective summing `pointwiseObj` across all discrete
frequencies $q \in \mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (eq. (4.1)). -/
def discreteFourierObj {m n : ℕ} [NeZero m] [NeZero n] (r s lam mu : ℝ)
    (fHat uHatPrev kHatPrev uHat kHat : ZMod m × ZMod n → ℂ) : ℝ :=
  ∑ q : ZMod m × ZMod n,
    pointwiseObj (lam * discreteWeight m n q ^ r) (mu * discreteWeight m n q ^ s)
      (uHatPrev q) (kHatPrev q) (fHat q) (uHat q) (kHat q)

theorem discreteFourierObj_def {m n : ℕ} [NeZero m] [NeZero n] (r s lam mu : ℝ)
    (fHat uHatPrev kHatPrev uHat kHat : ZMod m × ZMod n → ℂ) :
    discreteFourierObj r s lam mu fHat uHatPrev kHatPrev uHat kHat =
      ∑ q : ZMod m × ZMod n,
        pointwiseObj (lam * discreteWeight m n q ^ r) (mu * discreteWeight m n q ^ s)
          (uHatPrev q) (kHatPrev q) (fHat q) (uHat q) (kHat q) := by
  rfl

@[simp, grind =]
theorem discreteFourierObj_apply {m n : ℕ} [NeZero m] [NeZero n] (r s lam mu : ℝ)
    (fHat uHatPrev kHatPrev uHat kHat : ZMod m × ZMod n → ℂ) :
    discreteFourierObj r s lam mu fHat uHatPrev kHatPrev uHat kHat =
      ∑ q : ZMod m × ZMod n,
        pointwiseObj (lam * discreteWeight m n q ^ r) (mu * discreteWeight m n q ^ s)
          (uHatPrev q) (kHatPrev q) (fHat q) (uHat q) (kHat q) := by
  rfl

private theorem dft2D_residual_apply {m n : ℕ} [NeZero m] [NeZero n]
    (f uPrev kPrev u k : ZMod m × ZMod n → ℝ) (q : ZMod m × ZMod n) :
    ZMod.dft2D (fun p ↦ ((discreteConv2D (k + kPrev) (u + uPrev) p - f p : ℝ) : ℂ)) q =
      (ZMod.dft2D (fun p ↦ (u p : ℂ)) q + ZMod.dft2D (fun p ↦ (uPrev p : ℂ)) q) *
          (ZMod.dft2D (fun p ↦ (k p : ℂ)) q + ZMod.dft2D (fun p ↦ (kPrev p : ℂ)) q) -
        ZMod.dft2D (fun p ↦ (f p : ℂ)) q := by
  have hfun : (fun p : ZMod m × ZMod n ↦
      ((discreteConv2D (k + kPrev) (u + uPrev) p - f p : ℝ) : ℂ)) =
      (fun p ↦ (discreteConv2D (k + kPrev) (u + uPrev) p : ℂ)) - (fun p ↦ (f p : ℂ)) := by
    ext p; simp
  have hk_add : (fun p : ZMod m × ZMod n ↦ (((k + kPrev) p : ℝ) : ℂ)) =
      (fun p ↦ (k p : ℂ)) + (fun p ↦ (kPrev p : ℂ)) := by
    ext p; simp
  have hu_add : (fun p : ZMod m × ZMod n ↦ (((u + uPrev) p : ℝ) : ℂ)) =
      (fun p ↦ (u p : ℂ)) + (fun p ↦ (uPrev p : ℂ)) := by
    ext p; simp
  rw [hfun, map_sub, Pi.sub_apply, dft2D_discreteConv2D, hk_add, hu_add, map_add, map_add,
    Pi.add_apply, Pi.add_apply]
  ring

/-- Two-dimensional Parseval equivalence between `discreteSpatialObj` and `discreteFourierObj`
(eq. (4.1)). -/
theorem discreteSpatialObj_eq_inv_mul_discreteFourierObj {m n : ℕ} [NeZero m] [NeZero n]
    (r s lam mu : ℝ) (f uPrev kPrev u k : ZMod m × ZMod n → ℝ) :
    discreteSpatialObj r s lam mu f uPrev kPrev u k =
      (m * n : ℝ)⁻¹ * discreteFourierObj r s lam mu
        (ZMod.dft2D fun p ↦ (f p : ℂ))
        (ZMod.dft2D fun p ↦ (uPrev p : ℂ))
        (ZMod.dft2D fun p ↦ (kPrev p : ℂ))
        (ZMod.dft2D fun p ↦ (u p : ℂ))
        (ZMod.dft2D fun p ↦ (k p : ℂ)) := by
  have hmn_ne : (m * n : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne m)) (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hparseval := ZMod.sum_norm_dft2D_sq_eq
    (fun p : ZMod m × ZMod n ↦ ((discreteConv2D (k + kPrev) (u + uPrev) p - f p : ℝ) : ℂ))
  have hfid : ∑ p : ZMod m × ZMod n, (discreteConv2D (k + kPrev) (u + uPrev) p - f p) ^ 2 =
      (m * n : ℝ)⁻¹ * ∑ q : ZMod m × ZMod n,
        ‖(ZMod.dft2D (fun p ↦ (u p : ℂ)) q + ZMod.dft2D (fun p ↦ (uPrev p : ℂ)) q) *
            (ZMod.dft2D (fun p ↦ (k p : ℂ)) q + ZMod.dft2D (fun p ↦ (kPrev p : ℂ)) q) -
          ZMod.dft2D (fun p ↦ (f p : ℂ)) q‖ ^ 2 := by
    have hnorm_sum : ∑ p : ZMod m × ZMod n,
        ‖((discreteConv2D (k + kPrev) (u + uPrev) p - f p : ℝ) : ℂ)‖ ^ 2 =
        ∑ p : ZMod m × ZMod n, (discreteConv2D (k + kPrev) (u + uPrev) p - f p) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← hnorm_sum, ← inv_mul_cancel_left₀ hmn_ne (∑ p : ZMod m × ZMod n,
      ‖((discreteConv2D (k + kPrev) (u + uPrev) p - f p : ℝ) : ℂ)‖ ^ 2), ← hparseval]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [dft2D_residual_apply]
  rw [discreteSpatialObj_apply, hfid, discreteSobolevNormSq_apply, discreteSobolevNormSq_apply,
    discreteFourierObj_apply, ← mul_add, Finset.mul_sum, Finset.mul_sum]
  simp_rw [pointwiseObj_def, Finset.sum_add_distrib, mul_assoc]
  rw [add_assoc]

/-- Expanded `pointwiseObj` form of the 2D Parseval identity for `discreteSpatialObj`. -/
theorem discreteSpatialObj_eq_inv_mul_sum_pointwiseObj {m n : ℕ} [NeZero m] [NeZero n]
    (r s lam mu : ℝ) (f uPrev kPrev u k : ZMod m × ZMod n → ℝ) :
    discreteSpatialObj r s lam mu f uPrev kPrev u k =
      (m * n : ℝ)⁻¹ * ∑ q : ZMod m × ZMod n,
        pointwiseObj (lam * discreteWeight m n q ^ r) (mu * discreteWeight m n q ^ s)
          (ZMod.dft2D (fun p ↦ (uPrev p : ℂ)) q)
          (ZMod.dft2D (fun p ↦ (kPrev p : ℂ)) q)
          (ZMod.dft2D (fun p ↦ (f p : ℂ)) q)
          (ZMod.dft2D (fun p ↦ (u p : ℂ)) q)
          (ZMod.dft2D (fun p ↦ (k p : ℂ)) q) := by
  rw [discreteSpatialObj_eq_inv_mul_discreteFourierObj, discreteFourierObj_apply]

/-- Frequency-by-frequency global minimality implies global minimality of `discreteSpatialObj`. -/
theorem discreteSpatialObj_le_of_isPointwiseMin {m n : ℕ} [NeZero m] [NeZero n]
    {r s lam mu : ℝ} {f uPrev kPrev u k u' k' : ZMod m × ZMod n → ℝ}
    (hmin : ∀ q : ZMod m × ZMod n,
      IsPointwiseMin (lam * discreteWeight m n q ^ r) (mu * discreteWeight m n q ^ s)
        (ZMod.dft2D (fun p ↦ (uPrev p : ℂ)) q)
        (ZMod.dft2D (fun p ↦ (kPrev p : ℂ)) q)
        (ZMod.dft2D (fun p ↦ (f p : ℂ)) q)
        (ZMod.dft2D (fun p ↦ (u p : ℂ)) q)
        (ZMod.dft2D (fun p ↦ (k p : ℂ)) q)) :
    discreteSpatialObj r s lam mu f uPrev kPrev u k ≤
      discreteSpatialObj r s lam mu f uPrev kPrev u' k' := by
  rw [discreteSpatialObj_eq_inv_mul_sum_pointwiseObj,
    discreteSpatialObj_eq_inv_mul_sum_pointwiseObj]
  have hmn_pos : 0 < (m * n : ℝ)⁻¹ :=
    inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos m)) (Nat.cast_pos.mpr (NeZero.pos n)))
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_) hmn_pos.le
  exact (isPointwiseMin_def _ _ _ _ _ _ _).mp (hmin q) _ _

/-! ### 3. Discrete $n = 0$ Burger–Scherzer updates -/

/-- Closed-form discrete $n = 0$ Burger–Scherzer image Fourier update $\hat u^{(0)}_p$
(Section 4.1). -/
def discreteInitialU {m n : ℕ} (r s lam₀ mu₀ : ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (p : ZMod m × ZMod n) : ℂ :=
  complexSgn (fHat p) *
    (Real.sqrt (posPart (Real.sqrt (mu₀ / lam₀ * discreteWeight m n p ^ (s - r)) * ‖fHat p‖ -
      mu₀ * discreteWeight m n p ^ s)) : ℂ)

theorem discreteInitialU_def {m n : ℕ} (r s lam₀ mu₀ : ℝ) (fHat : ZMod m × ZMod n → ℂ) :
    discreteInitialU r s lam₀ mu₀ fHat = fun p : ZMod m × ZMod n ↦
      complexSgn (fHat p) *
        (Real.sqrt (posPart (Real.sqrt (mu₀ / lam₀ * discreteWeight m n p ^ (s - r)) * ‖fHat p‖ -
          mu₀ * discreteWeight m n p ^ s)) : ℂ) := by
  rfl

@[simp, grind =]
theorem discreteInitialU_apply {m n : ℕ} (r s lam₀ mu₀ : ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (p : ZMod m × ZMod n) :
    discreteInitialU r s lam₀ mu₀ fHat p =
      complexSgn (fHat p) *
        (Real.sqrt (posPart (Real.sqrt (mu₀ / lam₀ * discreteWeight m n p ^ (s - r)) * ‖fHat p‖ -
          mu₀ * discreteWeight m n p ^ s)) : ℂ) := by
  rfl

/-- Closed-form discrete $n = 0$ Burger–Scherzer kernel Fourier update $\hat k^{(0)}_p$
(Section 4.1). -/
def discreteInitialK {m n : ℕ} (r s lam₀ mu₀ : ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (p : ZMod m × ZMod n) : ℂ :=
  (Real.sqrt (posPart (Real.sqrt (lam₀ / mu₀ * discreteWeight m n p ^ (r - s)) * ‖fHat p‖ -
    lam₀ * discreteWeight m n p ^ r)) : ℂ)

theorem discreteInitialK_def {m n : ℕ} (r s lam₀ mu₀ : ℝ) (fHat : ZMod m × ZMod n → ℂ) :
    discreteInitialK r s lam₀ mu₀ fHat = fun p : ZMod m × ZMod n ↦
      (Real.sqrt (posPart (Real.sqrt (lam₀ / mu₀ * discreteWeight m n p ^ (r - s)) * ‖fHat p‖ -
        lam₀ * discreteWeight m n p ^ r)) : ℂ) := by
  rfl

@[simp, grind =]
theorem discreteInitialK_apply {m n : ℕ} (r s lam₀ mu₀ : ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (p : ZMod m × ZMod n) :
    discreteInitialK r s lam₀ mu₀ fHat p =
      (Real.sqrt (posPart (Real.sqrt (lam₀ / mu₀ * discreteWeight m n p ^ (r - s)) * ‖fHat p‖ -
        lam₀ * discreteWeight m n p ^ r)) : ℂ) := by
  rfl

theorem discreteInitialU_eq_burgerScherzerU {m n : ℕ} (r s lam₀ mu₀ : ℝ)
    (fHat : ZMod m × ZMod n → ℂ) (p : ZMod m × ZMod n) :
    discreteInitialU r s lam₀ mu₀ fHat p =
      burgerScherzerU (lam₀ * discreteWeight m n p ^ r) (mu₀ * discreteWeight m n p ^ s)
        1 (fHat p) := by
  rw [burgerScherzerU_sobolev_weights (discreteWeight_pos m n p), star_one, one_mul,
    discreteInitialU_apply]

theorem discreteInitialK_eq_burgerScherzerK {m n : ℕ} (r s lam₀ mu₀ : ℝ)
    (fHat : ZMod m × ZMod n → ℂ) (p : ZMod m × ZMod n) :
    discreteInitialK r s lam₀ mu₀ fHat p =
      burgerScherzerK (lam₀ * discreteWeight m n p ^ r) (mu₀ * discreteWeight m n p ^ s)
        1 (fHat p) := by
  rw [burgerScherzerK_sobolev_weights (discreteWeight_pos m n p), complexSgn_one, one_mul,
    discreteInitialK_apply]

theorem discreteInitialK_im {m n : ℕ} (r s lam₀ mu₀ : ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (p : ZMod m × ZMod n) : (discreteInitialK r s lam₀ mu₀ fHat p).im = 0 :=
  Complex.ofReal_im _

theorem discreteInitialK_re_nonneg {m n : ℕ} (r s lam₀ mu₀ : ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (p : ZMod m × ZMod n) : 0 ≤ (discreteInitialK r s lam₀ mu₀ fHat p).re := by
  rw [discreteInitialK_apply, Complex.ofReal_re]
  exact Real.sqrt_nonneg _

/-- Global pointwise optimality of the discrete $n = 0$ Burger–Scherzer updates at every
frequency $p \in \mathbb{Z}/m\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$ (Section 4.1). -/
theorem isPointwiseMin_discreteInitial {m n : ℕ} {r s lam₀ mu₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hmu₀ : 0 < mu₀) (fHat : ZMod m × ZMod n → ℂ) (p : ZMod m × ZMod n) :
    IsPointwiseMin (lam₀ * discreteWeight m n p ^ r) (mu₀ * discreteWeight m n p ^ s)
      0 0 (fHat p)
      (discreteInitialU r s lam₀ mu₀ fHat p) (discreteInitialK r s lam₀ mu₀ fHat p) := by
  rw [discreteInitialU_eq_burgerScherzerU, discreteInitialK_eq_burgerScherzerK]
  exact isPointwiseMin_burgerScherzer
    (mul_pos hlam₀ (Real.rpow_pos_of_pos (discreteWeight_pos m n p) r))
    (mul_pos hmu₀ (Real.rpow_pos_of_pos (discreteWeight_pos m n p) s))
    one_ne_zero (fHat p)

/-! ### 4. Discrete $n \ge 1$ quintic root selection -/

/-- Discrete frequency-wise image increment sequence $\hat u^{(k)}_p$ (Section 4.1). -/
def discreteStepU {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (k : ℕ) (p : ZMod m × ZMod n) : ℂ :=
  pStarSeq (fun i ↦ lam i * discreteWeight m n p ^ r)
    (fun i ↦ mu i * discreteWeight m n p ^ s) (fHat p) k

theorem discreteStepU_def {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ) :
    discreteStepU r s lam mu fHat = fun (k : ℕ) (p : ZMod m × ZMod n) ↦
      pStarSeq (fun i ↦ lam i * discreteWeight m n p ^ r)
        (fun i ↦ mu i * discreteWeight m n p ^ s) (fHat p) k := by
  rfl

@[simp, grind =]
theorem discreteStepU_apply {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (k : ℕ) (p : ZMod m × ZMod n) :
    discreteStepU r s lam mu fHat k p =
      pStarSeq (fun i ↦ lam i * discreteWeight m n p ^ r)
        (fun i ↦ mu i * discreteWeight m n p ^ s) (fHat p) k := by
  rfl

/-- Discrete frequency-wise real kernel increment sequence $\hat k^{(k)}_p$ (Section 4.1). -/
def discreteStepK {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (k : ℕ) (p : ZMod m × ZMod n) : ℝ :=
  qStarSeq (fun i ↦ lam i * discreteWeight m n p ^ r)
    (fun i ↦ mu i * discreteWeight m n p ^ s) (fHat p) k

theorem discreteStepK_def {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ) :
    discreteStepK r s lam mu fHat = fun (k : ℕ) (p : ZMod m × ZMod n) ↦
      qStarSeq (fun i ↦ lam i * discreteWeight m n p ^ r)
        (fun i ↦ mu i * discreteWeight m n p ^ s) (fHat p) k := by
  rfl

@[simp, grind =]
theorem discreteStepK_apply {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (k : ℕ) (p : ZMod m × ZMod n) :
    discreteStepK r s lam mu fHat k p =
      qStarSeq (fun i ↦ lam i * discreteWeight m n p ^ r)
        (fun i ↦ mu i * discreteWeight m n p ^ s) (fHat p) k := by
  rfl

/-- Discrete cumulative image Fourier iterate $\hat U^{(k)}_p = \sum_{i=0}^k \hat u^{(i)}_p$. -/
def discreteCumU {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (k : ℕ) (p : ZMod m × ZMod n) : ℂ :=
  pCumSeq (fun i ↦ lam i * discreteWeight m n p ^ r)
    (fun i ↦ mu i * discreteWeight m n p ^ s) (fHat p) k

theorem discreteCumU_def {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ) :
    discreteCumU r s lam mu fHat = fun (k : ℕ) (p : ZMod m × ZMod n) ↦
      pCumSeq (fun i ↦ lam i * discreteWeight m n p ^ r)
        (fun i ↦ mu i * discreteWeight m n p ^ s) (fHat p) k := by
  rfl

@[simp, grind =]
theorem discreteCumU_apply {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (k : ℕ) (p : ZMod m × ZMod n) :
    discreteCumU r s lam mu fHat k p =
      pCumSeq (fun i ↦ lam i * discreteWeight m n p ^ r)
        (fun i ↦ mu i * discreteWeight m n p ^ s) (fHat p) k := by
  rfl

/-- Discrete cumulative real kernel Fourier iterate
$\hat K^{(k)}_p = \sum_{i=0}^k \hat k^{(i)}_p$. -/
def discreteCumK {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (k : ℕ) (p : ZMod m × ZMod n) : ℝ :=
  qCumSeq (fun i ↦ lam i * discreteWeight m n p ^ r)
    (fun i ↦ mu i * discreteWeight m n p ^ s) (fHat p) k

theorem discreteCumK_def {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ) :
    discreteCumK r s lam mu fHat = fun (k : ℕ) (p : ZMod m × ZMod n) ↦
      qCumSeq (fun i ↦ lam i * discreteWeight m n p ^ r)
        (fun i ↦ mu i * discreteWeight m n p ^ s) (fHat p) k := by
  rfl

@[simp, grind =]
theorem discreteCumK_apply {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (k : ℕ) (p : ZMod m × ZMod n) :
    discreteCumK r s lam mu fHat k p =
      qCumSeq (fun i ↦ lam i * discreteWeight m n p ^ r)
        (fun i ↦ mu i * discreteWeight m n p ^ s) (fHat p) k := by
  rfl

theorem discreteCumU_zero {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (p : ZMod m × ZMod n) :
    discreteCumU r s lam mu fHat 0 p = discreteStepU r s lam mu fHat 0 p := by
  rw [discreteCumU_apply, discreteStepU_apply, pCumSeq_zero]

theorem discreteCumK_zero {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (p : ZMod m × ZMod n) :
    discreteCumK r s lam mu fHat 0 p = discreteStepK r s lam mu fHat 0 p := by
  rw [discreteCumK_apply, discreteStepK_apply, qCumSeq_zero]

theorem discreteStepK_zero_coe {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ)
    (fHat : ZMod m × ZMod n → ℂ) (p : ZMod m × ZMod n) :
    (discreteStepK r s lam mu fHat 0 p : ℂ) = discreteInitialK r s (lam 0) (mu 0) fHat p := by
  rw [discreteStepK_apply, qStarSeq_zero_coe, discreteInitialK_eq_burgerScherzerK]

theorem discreteCumU_succ {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (k : ℕ) (p : ZMod m × ZMod n) :
    discreteCumU r s lam mu fHat (k + 1) p =
      discreteStepU r s lam mu fHat (k + 1) p + discreteCumU r s lam mu fHat k p := by
  rw [discreteCumU_apply, discreteStepU_apply, discreteCumU_apply, pCumSeq_succ]

theorem discreteCumK_succ {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ) (fHat : ZMod m × ZMod n → ℂ)
    (k : ℕ) (p : ZMod m × ZMod n) :
    discreteCumK r s lam mu fHat (k + 1) p =
      discreteStepK r s lam mu fHat (k + 1) p + discreteCumK r s lam mu fHat k p := by
  rw [discreteCumK_apply, discreteStepK_apply, discreteCumK_apply, qCumSeq_succ]

/-- Discrete $n \ge 1$ optimality, kernel non-negativity, quintic root characterization, and
optimal image candidate recovery at each frequency $p$ (Section 4.1, lines 489–493). -/
theorem discreteStep_step_properties {m n : ℕ} {r s : ℝ} {lam mu : ℕ → ℝ}
    (hlam : ∀ k, 0 < lam k) (hmu : ∀ k, 0 < mu k) (fHat : ZMod m × ZMod n → ℂ)
    {step : ℕ} (hstep : 1 ≤ step) (p : ZMod m × ZMod n) :
    let aStep := lam step * discreteWeight m n p ^ r
    let bStep := mu step * discreteWeight m n p ^ s
    let pPrev := discreteCumU r s lam mu fHat (step - 1) p
    let qPrev := discreteCumK r s lam mu fHat (step - 1) p
    let uInc := discreteStepU r s lam mu fHat step p
    let kInc := discreteStepK r s lam mu fHat step p
    IsPointwiseMin aStep bStep pPrev (qPrev : ℂ) (fHat p) uInc (kInc : ℂ) ∧
      0 ≤ kInc ∧
      repairedQuintic aStep bStep qPrev (‖pPrev‖ ^ 2) (‖fHat p‖ ^ 2)
        (fHat p * star pPrev).re kInc = 0 ∧
      uInc = pOptimal aStep pPrev (qPrev : ℂ) (fHat p) (kInc : ℂ) := by
  intro aStep bStep pPrev qPrev uInc kInc
  have ha : ∀ k, 0 < lam k * discreteWeight m n p ^ r := fun k ↦
    mul_pos (hlam k) (Real.rpow_pos_of_pos (discreteWeight_pos m n p) r)
  have hb : ∀ k, 0 < mu k * discreteWeight m n p ^ s := fun k ↦
    mul_pos (hmu k) (Real.rpow_pos_of_pos (discreteWeight_pos m n p) s)
  have hprop := pointwiseIter_properties ha hb (fHat p) step
  have hstep_ne : step ≠ 0 := by omega
  have hmin : IsPointwiseMin aStep bStep pPrev (qPrev : ℂ) (fHat p) uInc (kInc : ℂ) := by
    simpa [aStep, bStep, pPrev, qPrev, uInc, kInc, hstep_ne] using hprop.1
  have hk_nonneg : 0 ≤ kInc := hprop.2.1
  have hopt := firstOrderOpt_of_isPointwiseMin hmin
  have hprev_prop := pointwiseIter_properties ha hb (fHat p) (step - 1)
  have him_prev : (star (fHat p) * pPrev).im = 0 := hprev_prop.2.2.2.2.1
  have hzp : (fHat p * star pPrev).im = 0 := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im] at him_prev ⊢
    linarith
  obtain ⟨hu_opt, hquint⟩ :=
    (firstOrderOpt_iff_repairedQuintic_eq_zero (ha step) pPrev (fHat p) qPrev hzp uInc kInc).mp
      hopt
  exact ⟨hmin, hk_nonneg, hquint, hu_opt⟩

/-- Conjugate symmetry of the discrete frequency increments when
$\hat f(-p) = \overline{\hat f(p)}$, ensuring real-valuedness of the inverse 2D DFT updates
(Section 4.1, line 493). -/
theorem discreteStep_hermitian {m n : ℕ} (r s : ℝ) (lam mu : ℕ → ℝ)
    {fHat : ZMod m × ZMod n → ℂ} (hf_herm : ∀ p, fHat (-p) = star (fHat p))
    (k : ℕ) (p : ZMod m × ZMod n) :
    discreteStepU r s lam mu fHat k (-p) = star (discreteStepU r s lam mu fHat k p) ∧
      discreteStepK r s lam mu fHat k (-p) = discreteStepK r s lam mu fHat k p := by
  have ha_even : (fun i ↦ lam i * discreteWeight m n (-p) ^ r) =
      (fun i ↦ lam i * discreteWeight m n p ^ r) := by
    ext i; rw [discreteWeight_neg]
  have hb_even : (fun i ↦ mu i * discreteWeight m n (-p) ^ s) =
      (fun i ↦ mu i * discreteWeight m n p ^ s) := by
    ext i; rw [discreteWeight_neg]
  refine ⟨?_, ?_⟩
  · rw [discreteStepU_apply, discreteStepU_apply, ha_even, hb_even, hf_herm p, pStarSeq_conj]
  · rw [discreteStepK_apply, discreteStepK_apply, ha_even, hb_even, hf_herm p, qStarSeq_conj]

/-! ### 5. Discrete mean constraints and zero-frequency update rule -/

/-- Discrete image mean preservation constraint $\sum_{p} u_p = \sum_{p} f_p$ (Section 4.1). -/
def discreteMeanImageConstraint {m n : ℕ} [NeZero m] [NeZero n]
    (f u : ZMod m × ZMod n → ℝ) : Prop :=
  ∑ p : ZMod m × ZMod n, u p = ∑ p : ZMod m × ZMod n, f p

theorem discreteMeanImageConstraint_def {m n : ℕ} [NeZero m] [NeZero n]
    (f u : ZMod m × ZMod n → ℝ) :
    discreteMeanImageConstraint f u ↔
      ∑ p : ZMod m × ZMod n, u p = ∑ p : ZMod m × ZMod n, f p :=
  Iff.rfl

/-- Discrete unit-mass kernel constraint $\sum_{p} k_p = 1$ (Section 4.1). -/
def discreteMeanKernelConstraint {m n : ℕ} [NeZero m] [NeZero n]
    (k : ZMod m × ZMod n → ℝ) : Prop :=
  ∑ p : ZMod m × ZMod n, k p = 1

theorem discreteMeanKernelConstraint_def {m n : ℕ} [NeZero m] [NeZero n]
    (k : ZMod m × ZMod n → ℝ) :
    discreteMeanKernelConstraint k ↔ ∑ p : ZMod m × ZMod n, k p = 1 :=
  Iff.rfl

/-- Equivalence between the spatial discrete mean constraints and the zero-frequency DFT
conditions $\hat K(0, 0) = 1$ and $\hat U(0, 0) = \hat f(0, 0)$ (Section 4.1, lines 493–496). -/
theorem discrete_mean_constraints_iff_zero_freq {m n : ℕ} [NeZero m] [NeZero n]
    (f U K : ZMod m × ZMod n → ℝ) :
    discreteMeanKernelConstraint K ∧ discreteMeanImageConstraint f U ↔
      ZMod.dft2D (fun p ↦ (K p : ℂ)) 0 = 1 ∧
        ZMod.dft2D (fun p ↦ (U p : ℂ)) 0 = ZMod.dft2D (fun p ↦ (f p : ℂ)) 0 := by
  simp only [discreteMeanKernelConstraint_def, discreteMeanImageConstraint_def,
    ZMod.dft2D_apply_zero, ← Complex.ofReal_sum]
  rw [← Complex.ofReal_one, Complex.ofReal_inj, Complex.ofReal_inj]

private theorem seq_partial_sum_eq_const_iff {α : Type*} [AddCommGroup α]
    (g : ℕ → α) (c : α) :
    (∀ step : ℕ, ∑ i ∈ Finset.range (step + 1), g i = c) ↔
      (∀ step : ℕ, g step = if step = 0 then c else 0) := by
  constructor
  · intro h step
    cases step with
    | zero => simpa using h 0
    | succ step =>
      have h1 := h (step + 1)
      rw [Finset.sum_range_succ, h step] at h1
      have h2 : c + g (step + 1) = c + 0 := by simpa [add_zero] using h1
      simpa using add_left_cancel h2
  · intro h step
    induction step with
    | zero => simp [h 0]
    | succ step ih =>
      rw [Finset.sum_range_succ, ih, h (step + 1)]
      simp

/-- Equivalence between cumulative discrete mean preservation for all steps $n \ge 0$ and the
zero-frequency increment update rule $\hat k^{(n)}(0, 0) = \mathbf{1}_{n=0}$,
$\hat u^{(n)}(0, 0) = \hat f(0, 0)\mathbf{1}_{n=0}$ (Section 4.1, lines 496–506). -/
theorem discrete_zero_freq_increment_iff {m n : ℕ} [NeZero m] [NeZero n]
    (f : ZMod m × ZMod n → ℝ) (k u : ℕ → ZMod m × ZMod n → ℝ) :
    (∀ step : ℕ,
      discreteMeanKernelConstraint (∑ i ∈ Finset.range (step + 1), k i) ∧
        discreteMeanImageConstraint f (∑ i ∈ Finset.range (step + 1), u i)) ↔
    (∀ step : ℕ,
      ZMod.dft2D (fun p ↦ (k step p : ℂ)) 0 = (if step = 0 then 1 else 0) ∧
        ZMod.dft2D (fun p ↦ (u step p : ℂ)) 0 =
          (if step = 0 then ZMod.dft2D (fun p ↦ (f p : ℂ)) 0 else 0)) := by
  simp_rw [discrete_mean_constraints_iff_zero_freq]
  have hk_sum (step : ℕ) :
      ZMod.dft2D (fun p ↦ (((∑ i ∈ Finset.range (step + 1), k i) p : ℝ) : ℂ)) 0 =
        ∑ i ∈ Finset.range (step + 1), ZMod.dft2D (fun p ↦ (k i p : ℂ)) 0 := by
    simp only [ZMod.dft2D_apply_zero, Finset.sum_apply, Complex.ofReal_sum]
    exact Finset.sum_comm
  have hu_sum (step : ℕ) :
      ZMod.dft2D (fun p ↦ (((∑ i ∈ Finset.range (step + 1), u i) p : ℝ) : ℂ)) 0 =
        ∑ i ∈ Finset.range (step + 1), ZMod.dft2D (fun p ↦ (u i p : ℂ)) 0 := by
    simp only [ZMod.dft2D_apply_zero, Finset.sum_apply, Complex.ofReal_sum]
    exact Finset.sum_comm
  simp_rw [hk_sum, hu_sum, forall_and]
  rw [seq_partial_sum_eq_const_iff _ (1 : ℂ),
    seq_partial_sum_eq_const_iff _ (ZMod.dft2D (fun p ↦ (f p : ℂ)) 0)]

/-! ### 6. Concrete `[NeZero m] [NeZero n]` witness on `ZMod 2 × ZMod 2` -/

/-- Sample non-Dirac unit-mass discrete kernel on $\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$. -/
def sampleKernel2x2 (p : ZMod 2 × ZMod 2) : ℝ :=
  if p = (0, 0) then 3 / 4 else if p = (1, 0) then 1 / 4 else 0

theorem sampleKernel2x2_def :
    sampleKernel2x2 = fun p : ZMod 2 × ZMod 2 ↦
      if p = (0, 0) then 3 / 4 else if p = (1, 0) then 1 / 4 else 0 := by
  rfl

@[simp, grind =]
theorem sampleKernel2x2_apply (p : ZMod 2 × ZMod 2) :
    sampleKernel2x2 p = if p = (0, 0) then 3 / 4 else if p = (1, 0) then 1 / 4 else 0 := by
  rfl

/-- Sample non-constant discrete image on $\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$. -/
def sampleImage2x2 (p : ZMod 2 × ZMod 2) : ℝ :=
  if p = (0, 0) then 2 else if p = (0, 1) then 2 else 0

theorem sampleImage2x2_def :
    sampleImage2x2 = fun p : ZMod 2 × ZMod 2 ↦
      if p = (0, 0) then 2 else if p = (0, 1) then 2 else 0 := by
  rfl

@[simp, grind =]
theorem sampleImage2x2_apply (p : ZMod 2 × ZMod 2) :
    sampleImage2x2 p = if p = (0, 0) then 2 else if p = (0, 1) then 2 else 0 := by
  rfl

private theorem stdAddChar_zmod2_one :
    (ZMod.stdAddChar (1 : ZMod 2) : ℂ) = -1 := by
  have hcoe : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := rfl
  rw [hcoe, ZMod.stdAddChar_coe]
  have harg : 2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

private theorem stdAddChar_zmod2_neg_one :
    (ZMod.stdAddChar (-1 : ZMod 2) : ℂ) = -1 := by
  have hneg : (-1 : ZMod 2) = (1 : ZMod 2) := by decide
  rw [hneg, stdAddChar_zmod2_one]

private theorem univ_zmod2_eq : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

private theorem zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

private theorem zmod2_val_one : ((1 : ZMod 2).val : ℝ) = 1 := by
  have h : (1 : ZMod 2).val = 1 := by decide
  exact (congrArg (Nat.cast : ℕ → ℝ) h).trans Nat.cast_one

private theorem zmod2_val_zero : ((0 : ZMod 2).val : ℝ) = 0 := by
  have h : (0 : ZMod 2).val = 0 := by decide
  exact (congrArg (Nat.cast : ℕ → ℝ) h).trans Nat.cast_zero

private theorem dft2D_sampleKernel2x2_one_zero :
    ZMod.dft2D (fun p ↦ (sampleKernel2x2 p : ℂ)) (1, 0) = 1 / 2 := by
  rw [ZMod.dft2D_apply, Fintype.sum_prod_type, univ_zmod2_eq]
  simp only [Finset.sum_pair zmod2_zero_ne_one, sampleKernel2x2_apply]
  norm_num [stdAddChar_zmod2_neg_one]

private theorem dft2D_sampleImage2x2_vals :
    ZMod.dft2D (fun p ↦ (sampleImage2x2 p : ℂ)) (0, 0) = 4 ∧
      ZMod.dft2D (fun p ↦ (sampleImage2x2 p : ℂ)) (1, 0) = 4 ∧
      ZMod.dft2D (fun p ↦ (sampleImage2x2 p : ℂ)) (0, 1) = 0 ∧
      ZMod.dft2D (fun p ↦ (sampleImage2x2 p : ℂ)) (1, 1) = 0 := by
  simp only [ZMod.dft2D_apply, Fintype.sum_prod_type, univ_zmod2_eq,
    Finset.sum_pair zmod2_zero_ne_one, sampleImage2x2_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [stdAddChar_zmod2_neg_one]

/-- Concrete `[NeZero m] [NeZero n]` witness on $\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}$ exercising `discreteWeight`, `discreteSobolevNormSq`,
`dft2D_discreteConv2D`, and `discrete_zero_freq_increment_iff`. -/
theorem discrete_witness_two_by_two :
    discreteWeight 2 2 (0, 0) = 1 ∧
      discreteWeight 2 2 (1, 0) = 17 ∧
      discreteWeight 2 2 (1, 1) = 33 ∧
      discreteSobolevNormSq (0 : ℝ) sampleImage2x2 = 32 ∧
      discreteSobolevNormSq (1 : ℝ) sampleImage2x2 = 288 ∧
      ZMod.dft2D (fun p ↦ (discreteConv2D sampleKernel2x2 sampleImage2x2 p : ℂ)) (1, 0) = 2 ∧
      ∀ step : ℕ,
        discreteMeanKernelConstraint
            (∑ i ∈ Finset.range (step + 1),
              if i = 0 then sampleKernel2x2 else (0 : ZMod 2 × ZMod 2 → ℝ)) ∧
          discreteMeanImageConstraint sampleImage2x2
            (∑ i ∈ Finset.range (step + 1),
              if i = 0 then sampleImage2x2 else (0 : ZMod 2 × ZMod 2 → ℝ)) := by
  have hw00 : discreteWeight 2 2 (0, 0) = 1 := discreteWeight_zero 2 2
  have hw10 : discreteWeight 2 2 (1, 0) = 17 := by
    rw [discreteWeight_apply, zmod2_val_one, zmod2_val_zero]
    have hang : 2 * Real.pi * 1 / (2 : ℕ) = Real.pi := by push_cast; ring
    rw [hang, Real.cos_pi]
    norm_num
  have hw11 : discreteWeight 2 2 (1, 1) = 33 := by
    rw [discreteWeight_apply, zmod2_val_one]
    have hang : 2 * Real.pi * 1 / (2 : ℕ) = Real.pi := by push_cast; ring
    rw [hang, Real.cos_pi]
    norm_num
  have hw01 : discreteWeight 2 2 (0, 1) = 17 := by
    rw [discreteWeight_apply, zmod2_val_zero, zmod2_val_one]
    have hang : 2 * Real.pi * 1 / (2 : ℕ) = Real.pi := by push_cast; ring
    rw [hang, Real.cos_pi]
    norm_num
  obtain ⟨h00, h10, h01, h11⟩ := dft2D_sampleImage2x2_vals
  have hnorm0 : discreteSobolevNormSq (0 : ℝ) sampleImage2x2 = 32 := by
    rw [discreteSobolevNormSq_zero_order, Fintype.sum_prod_type, univ_zmod2_eq]
    simp only [Finset.sum_pair zmod2_zero_ne_one, sampleImage2x2_apply]
    norm_num
  have hnorm1 : discreteSobolevNormSq (1 : ℝ) sampleImage2x2 = 288 := by
    rw [discreteSobolevNormSq_apply, Fintype.sum_prod_type, univ_zmod2_eq]
    simp only [Finset.sum_pair zmod2_zero_ne_one, Real.rpow_one, hw00, hw10, hw01, hw11,
      h00, h10, h01, h11]
    norm_num
  have hconv :
      ZMod.dft2D (fun p ↦ (discreteConv2D sampleKernel2x2 sampleImage2x2 p : ℂ)) (1, 0) = 2 := by
    rw [dft2D_discreteConv2D, dft2D_sampleKernel2x2_one_zero, h10]
    norm_num
  have hmean : ∀ step : ℕ,
      discreteMeanKernelConstraint
          (∑ i ∈ Finset.range (step + 1),
            if i = 0 then sampleKernel2x2 else (0 : ZMod 2 × ZMod 2 → ℝ)) ∧
        discreteMeanImageConstraint sampleImage2x2
          (∑ i ∈ Finset.range (step + 1),
            if i = 0 then sampleImage2x2 else (0 : ZMod 2 × ZMod 2 → ℝ)) := by
    rw [discrete_zero_freq_increment_iff]
    intro step
    cases step with
    | zero =>
      simp only [↓reduceIte, ZMod.dft2D_apply_zero, Fintype.sum_prod_type, univ_zmod2_eq,
        Finset.sum_pair zmod2_zero_ne_one, sampleKernel2x2_apply]
      norm_num
    | succ step =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Pi.zero_apply, Complex.ofReal_zero]
      exact ⟨congrFun ZMod.dft2D_zero 0, congrFun ZMod.dft2D_zero 0⟩
  exact ⟨hw00, hw10, hw11, hnorm0, hnorm1, hconv, hmean⟩

end Papers.arxiv_2409_08734
