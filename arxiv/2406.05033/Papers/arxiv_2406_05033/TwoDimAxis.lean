/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Yi Meng, Antonio Orvieto, Daniel Yiming
   Cao, Christopher De Sa, "Gradient Descent on Logistic Regression with Non-Separable Data and
   Large Step Sizes", arXiv:2406.05033 (v3), https://arxiv.org/abs/2406.05033v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05033.Errata
public import Papers.arxiv_2406_05033.OneDim
public import Papers.arxiv_2406_05033.Setup

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2406_05033.ToyDataset
import TauCeti.Analysis.Calculus.Gradient

/-!
# Two-Dimensional Decoupled Dataset, Ray Cross-Over, and Backward Trajectory Extension

Formalizes the axis-aligned preliminary lemmas for the two-dimensional stable gradient descent
cycle construction under standard Lean axioms: the decoupled 2D dataset and its objective,
gradient, diagonal Hessian, largest eigenvalue, and coordinatewise GD update; the 2D ray
cross-over lemma for every normalized step size `γ ∈ (0, 1]`; and backward trajectory extension
in 2D.

## Main declarations

* `Papers.arxiv_2406_05033.twoDimAxisDataset`: axis-aligned 2D dataset with `m₁` copies of
  `e₁`, `n₁` copies of `-e₁`, `m₂` copies of `e₂`, and `n₂` copies of `-e₂`.
* `Papers.arxiv_2406_05033.twoDimCoordLoss`: unnormalized 1D coordinate objective
  `u ↦ m * ℓ (-u) + n * ℓ u`.
* `Papers.arxiv_2406_05033.twoDimAxisDataset_nonSeparable`,
  `Papers.arxiv_2406_05033.twoDimAxisDataset_loss_eq`,
  `Papers.arxiv_2406_05033.twoDimAxisDataset_gradient_eq`,
  `Papers.arxiv_2406_05033.twoDimAxisDataset_symmHessianMatrix_eq`,
  `Papers.arxiv_2406_05033.twoDimAxisDataset_maxHessianEig_eq`: non-separability and exact
  coordinate decoupling of loss, gradient, Hessian, and largest Hessian eigenvalue.
* `Papers.arxiv_2406_05033.two_dim_cross_over_strong`,
  `Papers.arxiv_2406_05033.two_dim_cross_over`: existence of `(m₁, n₁, m₂, n₂)` and a point
  crossing above the minimizer ray `w₂* / w₁*` in one GD step for any `γ ∈ (0, 1]`.
* `Papers.arxiv_2406_05033.two_dim_extending_gd_trajectory`: backward preimage existence for 2D
  gradient descent above `wstar`.

## Source correspondence

Read against `sections/appendix/app-2d-proofs.tex`
(`arXiv:2406.05033v3`):
* `\label{lemma:cross-over-2d}` (lines 229–310): `twoDimAxisDataset`, `twoDimCoordLoss`,
  `twoDimAxisDataset_nonSeparable`, `twoDimAxisDataset_loss_eq`,
  `twoDimAxisDataset_gradient_eq`, `twoDimAxisDataset_symmHessianMatrix_eq`,
  `twoDimAxisDataset_maxHessianEig_eq`, `two_dim_cross_over_strong`, `two_dim_cross_over`.
* `\label{lemma:extending-gd-trajectory-2d}` (lines 313–327): `two_dim_extending_gd_trajectory`.

## Formalization notes

None in `lemma:cross-over-2d` or `lemma:extending-gd-trajectory-2d`
(see `Papers.arxiv_2406_05033.Errata` for the downstream choice of tilted normal `p`).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2406_05033

/-! ### 1. Decoupled 2D Axis-Aligned Dataset and Coordinate Calculus -/

/-- Axis-aligned 2D feature dataset of size `m₁ + n₁ + m₂ + n₂` consisting of `m₁` copies of
`e₁ = (1, 0)`, `n₁` copies of `-e₁ = (-1, 0)`, `m₂` copies of `e₂ = (0, 1)`, and `n₂` copies of
`-e₂ = (0, -1)`. -/
@[expose] def twoDimAxisDataset (m₁ n₁ m₂ n₂ : ℕ) (i : Fin (m₁ + n₁ + m₂ + n₂)) :
    EuclideanSpace ℝ (Fin 2) :=
  if i.1 < m₁ then vec2 1 0
  else if i.1 < m₁ + n₁ then vec2 (-1) 0
  else if i.1 < m₁ + n₁ + m₂ then vec2 0 1
  else vec2 0 (-1)

theorem twoDimAxisDataset_def (m₁ n₁ m₂ n₂ : ℕ) (i : Fin (m₁ + n₁ + m₂ + n₂)) :
    twoDimAxisDataset m₁ n₁ m₂ n₂ i =
      if i.1 < m₁ then vec2 1 0
      else if i.1 < m₁ + n₁ then vec2 (-1) 0
      else if i.1 < m₁ + n₁ + m₂ then vec2 0 1
      else vec2 0 (-1) := rfl

@[simp] theorem twoDimAxisDataset_apply (m₁ n₁ m₂ n₂ : ℕ) (i : Fin (m₁ + n₁ + m₂ + n₂)) :
    twoDimAxisDataset m₁ n₁ m₂ n₂ i =
      if i.1 < m₁ then vec2 1 0
      else if i.1 < m₁ + n₁ then vec2 (-1) 0
      else if i.1 < m₁ + n₁ + m₂ then vec2 0 1
      else vec2 0 (-1) := rfl

/-- Unnormalized 1D coordinate loss `f(u) = m * ℓ(-u) + n * ℓ(u)`. -/
@[expose] def twoDimCoordLoss (ℓ : ℝ → ℝ) (m n : ℕ) (u : ℝ) : ℝ :=
  (m : ℝ) * ℓ (-u) + (n : ℝ) * ℓ u

theorem twoDimCoordLoss_def (ℓ : ℝ → ℝ) (m n : ℕ) (u : ℝ) :
    twoDimCoordLoss ℓ m n u = (m : ℝ) * ℓ (-u) + (n : ℝ) * ℓ u := rfl

@[simp] theorem twoDimCoordLoss_apply (ℓ : ℝ → ℝ) (m n : ℕ) (u : ℝ) :
    twoDimCoordLoss ℓ m n u = (m : ℝ) * ℓ (-u) + (n : ℝ) * ℓ u := rfl

/-- Summation of any function over `twoDimAxisDataset m₁ n₁ m₂ n₂` splits into the four axis
multiplicities. -/
theorem sum_twoDimAxisDataset {M : Type*} [AddCommMonoid M]
    (m₁ n₁ m₂ n₂ : ℕ) (g : EuclideanSpace ℝ (Fin 2) → M) :
    ∑ i : Fin (m₁ + n₁ + m₂ + n₂), g (twoDimAxisDataset m₁ n₁ m₂ n₂ i) =
      m₁ • g (vec2 1 0) + n₁ • g (vec2 (-1) 0) +
        m₂ • g (vec2 0 1) + n₂ • g (vec2 0 (-1)) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
  have h1 : ∀ i : Fin m₁, g (twoDimAxisDataset m₁ n₁ m₂ n₂
      (Fin.castAdd n₂ (Fin.castAdd m₂ (Fin.castAdd n₁ i)))) = g (vec2 1 0) := fun i ↦ by
    rw [twoDimAxisDataset_apply]
    dsimp only [Fin.val_castAdd]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h i.isLt).elim)]
  have h2 : ∀ i : Fin n₁, g (twoDimAxisDataset m₁ n₁ m₂ n₂
      (Fin.castAdd n₂ (Fin.castAdd m₂ (Fin.natAdd m₁ i)))) = g (vec2 (-1) 0) := fun i ↦ by
    rw [twoDimAxisDataset_apply]
    dsimp only [Fin.val_castAdd, Fin.val_natAdd]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
  have h3 : ∀ i : Fin m₂, g (twoDimAxisDataset m₁ n₁ m₂ n₂
      (Fin.castAdd n₂ (Fin.natAdd (m₁ + n₁) i))) = g (vec2 0 1) := fun i ↦ by
    rw [twoDimAxisDataset_apply]
    dsimp only [Fin.val_castAdd, Fin.val_natAdd]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega)]
  have h4 : ∀ i : Fin n₂, g (twoDimAxisDataset m₁ n₁ m₂ n₂
      (Fin.natAdd (m₁ + n₁ + m₂) i)) = g (vec2 0 (-1)) := fun i ↦ by
    rw [twoDimAxisDataset_apply]
    dsimp only [Fin.val_natAdd]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)]
  simp_rw [h1, h2, h3, h4]
  simp [Finset.sum_const]

/-- Coordinate representation of a vector in `EuclideanSpace ℝ (Fin 2)`. -/
theorem eq_vec2_ofLp (w : EuclideanSpace ℝ (Fin 2)) :
    w = vec2 (w.ofLp 0) (w.ofLp 1) := by
  ext i
  fin_cases i <;> rfl

/-- All-ones labels on `twoDimAxisDataset` satisfy `IsBinaryLabels`. -/
theorem twoDimAxisDataset_binaryLabels (m₁ n₁ m₂ n₂ : ℕ) :
    IsBinaryLabels (fun _ : Fin (m₁ + n₁ + m₂ + n₂) ↦ (1 : ℝ)) :=
  fun _ ↦ Or.inl rfl

/-- When `m₁, n₁, m₂, n₂` are positive, `twoDimAxisDataset` with all-ones labels is
non-separable. -/
theorem twoDimAxisDataset_nonSeparable {m₁ n₁ m₂ n₂ : ℕ}
    (hm₁ : 0 < m₁) (hn₁ : 0 < n₁) (hm₂ : 0 < m₂) (hn₂ : 0 < n₂) :
    IsNonSeparable (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1) := by
  rw [isNonSeparable_iff]
  intro w
  rcases le_total (w.ofLp 0) 0 with hw0 | hw0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    rw [eq_vec2_ofLp w]
    simp [twoDimAxisDataset_apply, hm₁, inner_vec2, hw0]
  · refine ⟨⟨m₁, by omega⟩, ?_⟩
    have hb : m₁ < m₁ + n₁ := by omega
    rw [eq_vec2_ofLp w]
    simp [twoDimAxisDataset_apply, hb, inner_vec2]
    linarith

/-- When `0 < m₁` and `0 < m₂`, `twoDimAxisDataset m₁ n₁ m₂ n₂` has full rank in `ℝ^2`. -/
theorem twoDimAxisDataset_fullRank {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    IsFullRankFeatures (twoDimAxisDataset m₁ n₁ m₂ n₂) := by
  rw [isFullRankFeatures_iff, eq_top_iff]
  intro v _
  have he₁ : vec2 1 0 ∈ Submodule.span ℝ (Set.range (twoDimAxisDataset m₁ n₁ m₂ n₂)) := by
    refine Submodule.subset_span ⟨⟨0, by omega⟩, ?_⟩
    simp [twoDimAxisDataset_apply, hm₁]
  have he₂ : vec2 0 1 ∈ Submodule.span ℝ (Set.range (twoDimAxisDataset m₁ n₁ m₂ n₂)) := by
    refine Submodule.subset_span ⟨⟨m₁ + n₁, by omega⟩, ?_⟩
    have ha : ¬ (m₁ + n₁ < m₁) := by omega
    have hc : m₁ + n₁ < m₁ + n₁ + m₂ := by omega
    simp [twoDimAxisDataset_apply, ha, hc]
  have hv : v = v.ofLp 0 • vec2 1 0 + v.ofLp 1 • vec2 0 1 := by
    ext i; fin_cases i <;> simp
  rw [hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ he₁) (Submodule.smul_mem _ _ he₂)

/-- Coordinatewise decoupling of `classificationLoss` on `twoDimAxisDataset`. -/
theorem twoDimAxisDataset_loss_eq (ℓ : ℝ → ℝ) (m₁ n₁ m₂ n₂ : ℕ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1) w =
      ((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ *
        (twoDimCoordLoss ℓ m₁ n₁ (w.ofLp 0) + twoDimCoordLoss ℓ m₂ n₂ (w.ofLp 1)) := by
  rw [classificationLoss_apply,
    sum_twoDimAxisDataset m₁ n₁ m₂ n₂ (fun v ↦ ℓ (-1 * ⟪w, v⟫_ℝ))]
  conv_lhs => rw [eq_vec2_ofLp w]
  simp only [inner_vec2, mul_one, mul_zero, add_zero, zero_add, mul_neg, neg_neg, neg_one_mul,
    nsmul_eq_mul, twoDimCoordLoss_apply]
  ring

/-- `twoDimCoordLoss ℓ m n` is `C^3` under `IndividualLossAssumption ℓ`. -/
theorem twoDimCoordLoss_contDiff {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) (m n : ℕ) :
    ContDiff ℝ 3 (twoDimCoordLoss ℓ m n) := by
  have heq : twoDimCoordLoss ℓ m n = fun u : ℝ ↦ (m : ℝ) * ℓ (-u) + (n : ℝ) * ℓ u :=
    funext (twoDimCoordLoss_apply ℓ m n)
  rw [heq]
  exact (contDiff_const.mul (hℓ.contDiff.comp contDiff_neg)).add (contDiff_const.mul hℓ.contDiff)

theorem twoDimCoordLoss_hasDerivAt {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (m n : ℕ) (u : ℝ) :
    HasDerivAt (twoDimCoordLoss ℓ m n) ((n : ℝ) * deriv ℓ u - (m : ℝ) * deriv ℓ (-u)) u := by
  have h1 := ((hℓ.hasDerivAt (-u)).comp u (hasDerivAt_id u).neg).const_mul (m : ℝ)
  have h2 := (hℓ.hasDerivAt u).const_mul (n : ℝ)
  change HasDerivAt (fun t : ℝ ↦ (m : ℝ) * ℓ (-t) + (n : ℝ) * ℓ t) _ u
  exact (h1.fun_add h2).congr_deriv (by ring)

theorem twoDimCoordLoss_deriv {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) (m n : ℕ) (u : ℝ) :
    deriv (twoDimCoordLoss ℓ m n) u = (n : ℝ) * deriv ℓ u - (m : ℝ) * deriv ℓ (-u) :=
  (twoDimCoordLoss_hasDerivAt hℓ m n u).deriv

theorem twoDimCoordLoss_hasDerivAt_deriv {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (m n : ℕ) (u : ℝ) :
    HasDerivAt (deriv (twoDimCoordLoss ℓ m n))
      ((m : ℝ) * deriv (deriv ℓ) (-u) + (n : ℝ) * deriv (deriv ℓ) u) u := by
  have hfun : deriv (twoDimCoordLoss ℓ m n) =
      fun t : ℝ ↦ (n : ℝ) * deriv ℓ t - (m : ℝ) * deriv ℓ (-t) :=
    funext (twoDimCoordLoss_deriv hℓ m n)
  rw [hfun]
  have h1 := (hℓ.hasDerivAt_deriv u).const_mul (n : ℝ)
  have h2 := ((hℓ.hasDerivAt_deriv (-u)).comp u (hasDerivAt_id u).neg).const_mul (m : ℝ)
  exact (h1.fun_sub h2).congr_deriv (by ring)

theorem twoDimCoordLoss_deriv2 {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) (m n : ℕ) (u : ℝ) :
    deriv (deriv (twoDimCoordLoss ℓ m n)) u =
      (m : ℝ) * deriv (deriv ℓ) (-u) + (n : ℝ) * deriv (deriv ℓ) u :=
  (twoDimCoordLoss_hasDerivAt_deriv hℓ m n u).deriv

theorem twoDimCoordLoss_deriv2_nonneg {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (m n : ℕ) (u : ℝ) :
    0 ≤ deriv (deriv (twoDimCoordLoss ℓ m n)) u := by
  rw [twoDimCoordLoss_deriv2 hℓ m n u]
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg m) (hℓ.deriv2_nonneg _))
    (mul_nonneg (Nat.cast_nonneg n) (hℓ.deriv2_nonneg _))

theorem twoDimCoordLoss_deriv2_pos {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {m n : ℕ} (hmn : 0 < m + n) (u : ℝ) :
    0 < deriv (deriv (twoDimCoordLoss ℓ m n)) u := by
  rw [twoDimCoordLoss_deriv2 hℓ m n u]
  have h1 := hℓ.deriv2_pos (-u)
  have h2 := hℓ.deriv2_pos u
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    simpa using mul_pos hn' h2
  · have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hnn : 0 ≤ (n : ℝ) * deriv (deriv ℓ) u := mul_nonneg (Nat.cast_nonneg n) h2.le
    linarith [mul_pos hm' h1]

theorem twoDimCoordLoss_strictConvex {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {m n : ℕ} (hmn : 0 < m + n) :
    StrictConvexOn ℝ Set.univ (twoDimCoordLoss ℓ m n) := by
  refine strictConvexOn_univ_of_deriv2_pos (twoDimCoordLoss_contDiff hℓ m n).continuous fun u ↦ ?_
  exact twoDimCoordLoss_deriv2_pos hℓ hmn u

theorem twoDimCoordLoss_deriv2_antitoneOn_Ici {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (m n : ℕ) :
    AntitoneOn (deriv (deriv (twoDimCoordLoss ℓ m n))) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [twoDimCoordLoss_deriv2 hℓ m n a, twoDimCoordLoss_deriv2 hℓ m n b]
  have h1 := hℓ.deriv2_monoOn_Iic (neg_nonpos.2 (Set.mem_Ici.1 hb))
    (neg_nonpos.2 (Set.mem_Ici.1 ha)) (neg_le_neg hab)
  have h2 := hℓ.deriv2_antitoneOn_Ici ha hb hab
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m))
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))

theorem twoDimCoordLoss_isMinOn_iff_deriv_eq_zero {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (m n : ℕ) (ustar : ℝ) :
    IsMinOn (twoDimCoordLoss ℓ m n) Set.univ ustar ↔
      deriv (twoDimCoordLoss ℓ m n) ustar = 0 := by
  have hconv : ConvexOn ℝ Set.univ (twoDimCoordLoss ℓ m n) :=
    convexOn_univ_of_deriv2_nonneg
      (fun u ↦ (twoDimCoordLoss_hasDerivAt hℓ m n u).differentiableAt)
      (fun u ↦ (twoDimCoordLoss_hasDerivAt_deriv hℓ m n u).differentiableAt)
      (fun u ↦ twoDimCoordLoss_deriv2_nonneg hℓ m n u)
  have hg : ∀ u : ℝ, HasGradientAt (twoDimCoordLoss ℓ m n)
      (deriv (twoDimCoordLoss ℓ m n) u) u := fun u ↦
    (twoDimCoordLoss_hasDerivAt hℓ m n u).differentiableAt.hasDerivAt.hasGradientAt'
  simpa using isMinOn_iff_gradient_eq_zero_of_convexOn hconv hg ustar

private lemma ofLp_zero_eq_inner (w : EuclideanSpace ℝ (Fin 2)) :
    w.ofLp 0 = ⟪vec2 1 0, w⟫_ℝ := by
  conv_rhs => rw [eq_vec2_ofLp w]
  simp [inner_vec2]

private lemma ofLp_one_eq_inner (w : EuclideanSpace ℝ (Fin 2)) :
    w.ofLp 1 = ⟪vec2 0 1, w⟫_ℝ := by
  conv_rhs => rw [eq_vec2_ofLp w]
  simp [inner_vec2]

/-- `classificationLoss` on `twoDimAxisDataset` is `C^3`. -/
theorem twoDimAxisDataset_contDiff {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (m₁ n₁ m₂ n₂ : ℕ) :
    ContDiff ℝ 3 (classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1)) := by
  have heq : classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1) =
      fun w : EuclideanSpace ℝ (Fin 2) ↦ ((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ *
        (twoDimCoordLoss ℓ m₁ n₁ (innerSL ℝ (vec2 1 0) w) +
          twoDimCoordLoss ℓ m₂ n₂ (innerSL ℝ (vec2 0 1) w)) := by
    ext w
    rw [twoDimAxisDataset_loss_eq ℓ m₁ n₁ m₂ n₂ w, innerSL_apply_apply, innerSL_apply_apply,
      ← ofLp_zero_eq_inner w, ← ofLp_one_eq_inner w]
  rw [heq]
  exact contDiff_const.mul
    (((twoDimCoordLoss_contDiff hℓ m₁ n₁).comp (innerSL ℝ (vec2 1 0)).contDiff).add
      ((twoDimCoordLoss_contDiff hℓ m₂ n₂).comp (innerSL ℝ (vec2 0 1)).contDiff))

/-- `HasGradientAt` for `classificationLoss` on `twoDimAxisDataset`. -/
theorem twoDimAxisDataset_hasGradientAt {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (m₁ n₁ m₂ n₂ : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1))
      (vec2 (((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ * deriv (twoDimCoordLoss ℓ m₁ n₁) (w.ofLp 0))
        (((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ * deriv (twoDimCoordLoss ℓ m₂ n₂) (w.ofLp 1))) w := by
  have hg := classificationLoss_hasGradientAt hℓ.differentiable
    (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1) w
  convert hg using 1
  rw [sum_twoDimAxisDataset m₁ n₁ m₂ n₂ (fun v ↦ deriv ℓ (-1 * ⟪w, v⟫_ℝ) • (-1 : ℝ) • v)]
  conv_rhs => rw [eq_vec2_ofLp w]
  ext j
  fin_cases j <;> simp [inner_vec2, twoDimCoordLoss_deriv hℓ] <;> ring

/-- Coordinatewise gradient formula on `twoDimAxisDataset`. -/
theorem twoDimAxisDataset_gradient_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (m₁ n₁ m₂ n₂ : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    gradient (classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1)) w =
      vec2 (((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ * deriv (twoDimCoordLoss ℓ m₁ n₁) (w.ofLp 0))
        (((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ * deriv (twoDimCoordLoss ℓ m₂ n₂) (w.ofLp 1)) :=
  (twoDimAxisDataset_hasGradientAt hℓ m₁ n₁ m₂ n₂ w).gradient

/-- Diagonal `2 × 2` symmetrized Hessian formula on `twoDimAxisDataset`. -/
theorem twoDimAxisDataset_symmHessianMatrix_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (m₁ n₁ m₂ n₂ : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    symmHessianMatrix (classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1)) w =
      Matrix.diagonal
        ![((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ *
            deriv (deriv (twoDimCoordLoss ℓ m₁ n₁)) (w.ofLp 0),
          ((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ *
            deriv (deriv (twoDimCoordLoss ℓ m₂ n₂)) (w.ofLp 1)] := by
  ext j k
  rw [classificationLoss_symmHessianMatrix_general hℓ.contDiff_two hℓ.differentiable_deriv
    (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1) w j k,
    sum_twoDimAxisDataset m₁ n₁ m₂ n₂
      (fun v ↦ deriv (deriv ℓ) (-1 * ⟪w, v⟫_ℝ) * (1 * v.ofLp j) * (1 * v.ofLp k))]
  conv_lhs => rw [eq_vec2_ofLp w]
  fin_cases j <;> fin_cases k <;> simp [inner_vec2, twoDimCoordLoss_deriv2 hℓ]

/-- Congruence of `eigenvalues₀` across equal real Hermitian matrices. -/
theorem eigenvalues₀_congr {A B : Matrix (Fin 2) (Fin 2) ℝ} (hAB : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin (Fintype.card (Fin 2))) :
    hA.eigenvalues₀ i = hB.eigenvalues₀ i := by
  subst hAB; rfl

/-- Largest eigenvalue of a `2 × 2` real diagonal matrix `Matrix.diagonal ![a, b]` is `max a b`. -/
theorem eigenvalues₀_zero_diagonal_fin2 (a b : ℝ) :
    (Matrix.isHermitian_diagonal ![a, b]).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = max a b := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  have hH : D.IsHermitian := Matrix.isHermitian_diagonal ![a, b]
  have hle : hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ max a b :=
    Matrix.eigenvalues₀_zero_diagonal_le fun i ↦ by
      fin_cases i <;> [exact le_max_left a b; exact le_max_right a b]
  have he : ∀ i : Fin 2, (![a, b] i) ≤ hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := fun i ↦ by
    let ei : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
    have hup := hH.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq ei
    have hDe : D.toEuclideanLin ei = (![a, b] i) • ei := by
      ext j
      fin_cases i <;> fin_cases j <;>
        simp [D, ei, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hn : ‖ei‖ = 1 := by simp [ei]
    rw [hDe, real_inner_smul_right, real_inner_self_eq_norm_sq, hn] at hup
    linarith
  exact le_antisymm hle (max_le (he 0) (he 1))

/-- Largest Hessian eigenvalue formula on `twoDimAxisDataset`. -/
theorem twoDimAxisDataset_maxHessianEig_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (m₁ n₁ m₂ n₂ : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    maxHessianEig zero_lt_two
        (classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1)) w =
      ((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ *
        max (deriv (deriv (twoDimCoordLoss ℓ m₁ n₁)) (w.ofLp 0))
          (deriv (deriv (twoDimCoordLoss ℓ m₂ n₂)) (w.ofLp 1)) := by
  let L := classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1)
  have hH := twoDimAxisDataset_symmHessianMatrix_eq hℓ m₁ n₁ m₂ n₂ w
  rw [maxHessianEig_def, eigenvalues₀_congr hH (symmHessianMatrix_isHermitian L w)
    (Matrix.isHermitian_diagonal _) ⟨0, Fintype.card_pos⟩, eigenvalues₀_zero_diagonal_fin2]
  exact (mul_max_of_nonneg _ _ (inv_nonneg.2 (Nat.cast_nonneg _))).symm

/-- Coordinatewise decoupling of `gdStep` on `twoDimAxisDataset` for arbitrary step size `η`. -/
theorem twoDimAxisDataset_gdStep_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    (m₁ n₁ m₂ n₂ : ℕ) (η : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    gdStep (classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1)) η w =
      vec2 (w.ofLp 0 - η * ((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ *
              deriv (twoDimCoordLoss ℓ m₁ n₁) (w.ofLp 0))
        (w.ofLp 1 - η * ((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ *
          deriv (twoDimCoordLoss ℓ m₂ n₂) (w.ofLp 1)) := by
  rw [gdStep_apply, twoDimAxisDataset_gradient_eq hℓ m₁ n₁ m₂ n₂ w]
  ext i; fin_cases i <;> simp [mul_assoc]

/-- Under normalized step size `η = γ / maxHessianEig zero_lt_two L wstar`, the dataset size factor
`N⁻¹` cancels out of `gdStep`. -/
theorem twoDimAxisDataset_gdStep_normalized_eq {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {m₁ n₁ m₂ n₂ : ℕ} (hN : 0 < m₁ + n₁ + m₂ + n₂)
    (γ : ℝ) (wstar w : EuclideanSpace ℝ (Fin 2)) :
    let L := classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1)
    let η_eff := γ / max (deriv (deriv (twoDimCoordLoss ℓ m₁ n₁)) (wstar.ofLp 0))
      (deriv (deriv (twoDimCoordLoss ℓ m₂ n₂)) (wstar.ofLp 1))
    gdStep L (γ / maxHessianEig zero_lt_two L wstar) w =
      vec2 (w.ofLp 0 - η_eff * deriv (twoDimCoordLoss ℓ m₁ n₁) (w.ofLp 0))
        (w.ofLp 1 - η_eff * deriv (twoDimCoordLoss ℓ m₂ n₂) (w.ofLp 1)) := by
  dsimp only
  rw [twoDimAxisDataset_gdStep_eq hℓ m₁ n₁ m₂ n₂,
    twoDimAxisDataset_maxHessianEig_eq hℓ m₁ n₁ m₂ n₂ wstar]
  have hNinv_ne : ((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 hN.ne')
  set M := max (deriv (deriv (twoDimCoordLoss ℓ m₁ n₁)) (wstar.ofLp 0))
    (deriv (deriv (twoDimCoordLoss ℓ m₂ n₂)) (wstar.ofLp 1))
  have hcancel : γ / (((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ * M) *
      ((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ = γ / M := by
    by_cases hM : M = 0
    · simp [hM]
    · field_simp [hNinv_ne, hM]
  rw [hcancel]

/-- Minimizer characterization on `twoDimAxisDataset` via coordinatewise derivatives. -/
theorem twoDimAxisDataset_isMinOn_iff {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {m₁ n₁ m₂ n₂ : ℕ} (hN : 0 < m₁ + n₁ + m₂ + n₂) (wstar : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1)) Set.univ wstar ↔
      deriv (twoDimCoordLoss ℓ m₁ n₁) (wstar.ofLp 0) = 0 ∧
        deriv (twoDimCoordLoss ℓ m₂ n₂) (wstar.ofLp 1) = 0 := by
  rw [← twoDimCoordLoss_isMinOn_iff_deriv_eq_zero hℓ m₁ n₁,
    ← twoDimCoordLoss_isMinOn_iff_deriv_eq_zero hℓ m₂ n₂]
  have hNinv_pos : 0 < ((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN)
  constructor
  · intro hmin
    refine ⟨fun u _ ↦ ?_, fun v _ ↦ ?_⟩
    · have h := hmin (mem_univ (vec2 u (wstar.ofLp 1)))
      dsimp only [Set.mem_ofPred_eq] at h ⊢
      rw [twoDimAxisDataset_loss_eq, twoDimAxisDataset_loss_eq] at h
      simp only [vec2_zero, vec2_one] at h
      exact le_of_add_le_add_right ((mul_le_mul_iff_right₀ hNinv_pos).1 h)
    · have h := hmin (mem_univ (vec2 (wstar.ofLp 0) v))
      dsimp only [Set.mem_ofPred_eq] at h ⊢
      rw [twoDimAxisDataset_loss_eq, twoDimAxisDataset_loss_eq] at h
      simp only [vec2_zero, vec2_one] at h
      exact le_of_add_le_add_left ((mul_le_mul_iff_right₀ hNinv_pos).1 h)
  · rintro ⟨hmin₁, hmin₂⟩ w _
    change classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1) wstar ≤
      classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1) w
    rw [twoDimAxisDataset_loss_eq, twoDimAxisDataset_loss_eq]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (hmin₁ (mem_univ (w.ofLp 0))) (hmin₂ (mem_univ (w.ofLp 1)))) hNinv_pos.le

/-! ### 2. Ray Cross-Over and Backward Trajectory Extension in 2D -/

/-- `z^2 * ℓ''(z) → 0` as `z → +∞`. -/
theorem sq_mul_deriv2_tendsto_atTop {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    Tendsto (fun z : ℝ ↦ z ^ 2 * deriv (deriv ℓ) z) atTop (𝓝 0) := by
  have hinv : Tendsto (fun z : ℝ ↦ z⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero,
      eventually_atTop.2 ⟨1, fun z hz ↦ inv_ne_zero (by linarith)⟩⟩
  refine (hℓ.tendsto_inv_sq_mul_deriv2.comp hinv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  simp [Function.comp_apply, inv_pow, inv_inv]

/-- `z^2 * ℓ''(z) → 0` as `z → -∞`. -/
theorem sq_mul_deriv2_tendsto_atBot {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    Tendsto (fun z : ℝ ↦ z ^ 2 * deriv (deriv ℓ) z) atBot (𝓝 0) := by
  have hinv : Tendsto (fun z : ℝ ↦ z⁻¹) atBot (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atBot_zero,
      eventually_atBot.2 ⟨-1, fun z hz ↦ inv_ne_zero (by linarith)⟩⟩
  refine (hℓ.tendsto_inv_sq_mul_deriv2.comp hinv).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
  simp [Function.comp_apply, inv_pow, inv_inv]

/-- `ℓ''(z) → 0` as `z → +∞`. -/
theorem deriv2_tendsto_atTop {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    Tendsto (deriv (deriv ℓ)) atTop (𝓝 0) := by
  have hinv2 : Tendsto (fun z : ℝ ↦ (z ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  have hmul := hinv2.mul (sq_mul_deriv2_tendsto_atTop hℓ)
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  exact inv_mul_cancel_left₀ (pow_ne_zero 2 hz.ne') _

/-- `ℓ''(z) → 0` as `z → -∞`. -/
theorem deriv2_tendsto_atBot {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ) :
    Tendsto (deriv (deriv ℓ)) atBot (𝓝 0) := by
  have hsq : Tendsto (fun z : ℝ ↦ z ^ 2) atBot atTop := by
    simpa [Function.comp_def, sq_abs] using
      (tendsto_pow_atTop (n := 2) two_ne_zero :
        Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop).comp tendsto_abs_atBot_atTop
  have hmul := (tendsto_inv_atTop_zero.comp hsq).mul (sq_mul_deriv2_tendsto_atBot hℓ)
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
  exact inv_mul_cancel_left₀ (pow_ne_zero 2 hz.ne) _

private lemma exists_pos_minimizer_twoDimCoordLoss {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    ∃ ustar : ℝ, 0 < ustar ∧ deriv (twoDimCoordLoss ℓ m n) ustar = 0 := by
  let g := deriv (twoDimCoordLoss ℓ m n)
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.2 fun u ↦ (twoDimCoordLoss_hasDerivAt_deriv hℓ m n u).continuousAt
  have hg0 : g 0 < 0 := by
    change deriv (twoDimCoordLoss ℓ m n) 0 < 0
    rw [twoDimCoordLoss_deriv hℓ m n 0, neg_zero]
    have hmn_sub : (n : ℝ) - (m : ℝ) < 0 := sub_neg.2 (Nat.cast_lt.2 hnm)
    nlinarith [hℓ.deriv_pos 0]
  have hg_lim : Tendsto g atTop (𝓝 (n : ℝ)) := by
    have hfun : g = fun u : ℝ ↦ (n : ℝ) * deriv ℓ u - (m : ℝ) * deriv ℓ (-u) :=
      funext (twoDimCoordLoss_deriv hℓ m n)
    rw [hfun]
    simpa using (tendsto_const_nhds.mul hℓ.tendsto_deriv_atTop).sub
      (tendsto_const_nhds.mul (hℓ.tendsto_deriv_atBot.comp tendsto_neg_atTop_atBot))
  obtain ⟨B, hB⟩ := eventually_atTop.1 (hg_lim.eventually (Ioi_mem_nhds (Nat.cast_pos.2 hn)))
  let R : ℝ := max B 1
  obtain ⟨ustar, hustar_mem, hustar_eq⟩ := intermediate_value_Icc
    (lt_of_lt_of_le zero_lt_one (le_max_right B 1)).le hg_cont.continuousOn
    ⟨hg0.le, (hB R (le_max_left B 1)).le⟩
  have hustar_ne : ustar ≠ 0 := fun h0 ↦ hg0.ne (by rwa [h0] at hustar_eq)
  exact ⟨ustar, lt_of_le_of_ne hustar_mem.1 hustar_ne.symm, hustar_eq⟩

/-- Strict invariance above `ustar > 0` for a 1D coordinate loss when `η_eff * f''(ustar) < 1`. -/
private lemma twoDimCoordLoss_gdStep_gt_of_lt_one {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {m n : ℕ} {ustar η_eff u : ℝ} (hustar_pos : 0 < ustar)
    (hustar_zero : deriv (twoDimCoordLoss ℓ m n) ustar = 0)
    (hη_pos : 0 < η_eff)
    (hη_lt : η_eff * deriv (deriv (twoDimCoordLoss ℓ m n)) ustar < 1)
    (hu : ustar < u) :
    ustar < u - η_eff * deriv (twoDimCoordLoss ℓ m n) u := by
  have hcont : Continuous (deriv (twoDimCoordLoss ℓ m n)) :=
    continuous_iff_continuousAt.2 fun t ↦ (twoDimCoordLoss_hasDerivAt_deriv hℓ m n t).continuousAt
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope (deriv (twoDimCoordLoss ℓ m n)) hu
    hcont.continuousOn fun t _ ↦
      (twoDimCoordLoss_hasDerivAt_deriv hℓ m n t).differentiableAt.differentiableWithinAt
  have hc_le := twoDimCoordLoss_deriv2_antitoneOn_Ici hℓ m n hustar_pos.le
    (hustar_pos.le.trans hc.1.le) hc.1.le
  have hmul : deriv (twoDimCoordLoss ℓ m n) u =
      deriv (deriv (twoDimCoordLoss ℓ m n)) c * (u - ustar) := by
    rw [← sub_zero (deriv (twoDimCoordLoss ℓ m n) u), ← hustar_zero, hce,
      div_mul_cancel₀ _ (sub_ne_zero.2 hu.ne')]
  have hd_le : deriv (twoDimCoordLoss ℓ m n) u ≤
      deriv (deriv (twoDimCoordLoss ℓ m n)) ustar * (u - ustar) := by
    rw [hmul]; exact mul_le_mul_of_nonneg_right hc_le (sub_pos.2 hu).le
  have h1 : η_eff * deriv (twoDimCoordLoss ℓ m n) u ≤
      (η_eff * deriv (deriv (twoDimCoordLoss ℓ m n)) ustar) * (u - ustar) := by
    nlinarith [mul_le_mul_of_nonneg_left hd_le hη_pos.le]
  have h2 : (η_eff * deriv (deriv (twoDimCoordLoss ℓ m n)) ustar) * (u - ustar) < u - ustar :=
    (mul_lt_iff_lt_one_left (sub_pos.2 hu)).2 hη_lt
  linarith

/-- Strengthened two-dimensional ray cross-over: constructs `K > 0` and axis multiplicities
`(3 * K, K, 2, 1)` so that `wstar` has `wstar.ofLp 0 > wstar.ofLp 1 > 0`, `(2 : ℝ) < (wstar.ofLp 1
/ wstar.ofLp 0) * K`, `1 / 2 ≤ deriv (twoDimCoordLoss ℓ 3 1) (w.ofLp 0)` with strict curvature
drop `g₁''(w.ofLp 0) < g₁''(wstar.ofLp 0)`, `w' := gdStep L η w` crosses strictly above
`wstar.ofLp 1 / wstar.ofLp 0` while remaining strictly above `wstar` in both coordinates, and
`w'' := gdStep L η w'` also stays strictly above `wstar` in both coordinates for `γ ∈ (0, 1]`. -/
theorem two_dim_cross_over_strong {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    ∃ (K : ℕ), 0 < K ∧
      let m₁ := 3 * K
      let n₁ := K
      let m₂ := 2
      let n₂ := 1
      let L := classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1)
      ∃ wstar : EuclideanSpace ℝ (Fin 2),
        IsMinOn L Set.univ wstar ∧
        0 < wstar.ofLp 1 ∧ wstar.ofLp 1 < wstar.ofLp 0 ∧
        symmHessianMatrix L wstar 1 1 < symmHessianMatrix L wstar 0 0 ∧
        (2 : ℝ) < (wstar.ofLp 1 / wstar.ofLp 0) * (n₁ : ℝ) ∧
        ∃ w : EuclideanSpace ℝ (Fin 2),
          wstar.ofLp 0 < w.ofLp 0 ∧
          wstar.ofLp 1 < w.ofLp 1 ∧
          w.ofLp 1 / w.ofLp 0 < wstar.ofLp 1 / wstar.ofLp 0 ∧
          (1 / 2 : ℝ) ≤ deriv (twoDimCoordLoss ℓ 3 1) (w.ofLp 0) ∧
          deriv (deriv (twoDimCoordLoss ℓ 3 1)) (w.ofLp 0) <
            deriv (deriv (twoDimCoordLoss ℓ 3 1)) (wstar.ofLp 0) ∧
          let w' := gdStep L (γ / maxHessianEig zero_lt_two L wstar) w
          wstar.ofLp 0 < w'.ofLp 0 ∧
          wstar.ofLp 1 < w'.ofLp 1 ∧
          wstar.ofLp 1 / wstar.ofLp 0 < w'.ofLp 1 / w'.ofLp 0 ∧
          let w'' := gdStep L (γ / maxHessianEig zero_lt_two L wstar) w'
          wstar.ofLp 0 < w''.ofLp 0 ∧
          wstar.ofLp 1 < w''.ofLp 1 := by
  have hγ_pos : 0 < γ := hγ.1
  have hγ_le : γ ≤ 1 := hγ.2
  let g₁ := twoDimCoordLoss ℓ 3 1
  let f₂ := twoDimCoordLoss ℓ 2 1
  obtain ⟨w₂star, hw₂star_pos, hw₂star_zero⟩ :=
    exists_pos_minimizer_twoDimCoordLoss hℓ (m := 2) (n := 1) Nat.one_pos (by decide)
  obtain ⟨w₁star, hw₁star_pos, hw₁star_zero⟩ :=
    exists_pos_minimizer_twoDimCoordLoss hℓ (m := 3) (n := 1) Nat.one_pos (by decide)
  have hg₁_strictMono : StrictMono (deriv g₁) :=
    (strictConvexOn_iff_strictMono_deriv fun u ↦
      (twoDimCoordLoss_hasDerivAt hℓ 3 1 u).differentiableAt.hasDerivAt).1
      (twoDimCoordLoss_strictConvex hℓ (by decide))
  have hf₂_strictMono : StrictMono (deriv f₂) :=
    (strictConvexOn_iff_strictMono_deriv fun u ↦
      (twoDimCoordLoss_hasDerivAt hℓ 2 1 u).differentiableAt.hasDerivAt).1
      (twoDimCoordLoss_strictConvex hℓ (by decide))
  have hw₂_lt_w₁ : w₂star < w₁star := by
    have hg₁_at_w₂ : deriv g₁ w₂star < 0 := by
      have hf₂0 : deriv f₂ w₂star = 0 := hw₂star_zero
      dsimp only [g₁, f₂] at hf₂0 ⊢
      rw [twoDimCoordLoss_deriv hℓ 2 1 w₂star] at hf₂0
      rw [twoDimCoordLoss_deriv hℓ 3 1 w₂star]
      norm_num at hf₂0 ⊢
      linarith [hℓ.deriv_pos (-w₂star)]
    rw [← hw₁star_zero] at hg₁_at_w₂
    exact hg₁_strictMono.lt_iff_lt.1 hg₁_at_w₂
  have hg₁_d2_pos : 0 < deriv (deriv g₁) w₁star :=
    twoDimCoordLoss_deriv2_pos hℓ (by decide) w₁star
  let η₁ : ℝ := γ / deriv (deriv g₁) w₁star
  have hη₁_pos : 0 < η₁ := div_pos hγ_pos hg₁_d2_pos
  have hg₁_lim : Tendsto (deriv g₁) atTop (𝓝 1) := by
    have hfun : deriv g₁ = fun u : ℝ ↦ (1 : ℝ) * deriv ℓ u - (3 : ℝ) * deriv ℓ (-u) := by
      funext u; dsimp only [g₁]; rw [twoDimCoordLoss_deriv hℓ 3 1 u]; norm_num
    rw [hfun]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).mul hℓ.tendsto_deriv_atTop).sub
      ((tendsto_const_nhds (x := (3 : ℝ))).mul
        (hℓ.tendsto_deriv_atBot.comp tendsto_neg_atTop_atBot))
  obtain ⟨R_half, hR_half⟩ := eventually_atTop.1
    (hg₁_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  have hg₁_d2_lim : Tendsto (deriv (deriv g₁)) atTop (𝓝 0) := by
    have hfun : deriv (deriv g₁) =
        fun u : ℝ ↦ (3 : ℝ) * deriv (deriv ℓ) (-u) + (1 : ℝ) * deriv (deriv ℓ) u := by
      funext u; dsimp only [g₁]; rw [twoDimCoordLoss_deriv2 hℓ 3 1 u]; norm_num
    rw [hfun]
    simpa using ((tendsto_const_nhds (x := (3 : ℝ))).mul
      ((deriv2_tendsto_atBot hℓ).comp tendsto_neg_atTop_atBot)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).mul (deriv2_tendsto_atTop hℓ))
  obtain ⟨R_drop, hR_drop⟩ := eventually_atTop.1
    (hg₁_d2_lim.eventually (Iio_mem_nhds hg₁_d2_pos))
  let w₁ : ℝ := max (max R_half R_drop) w₁star + η₁ + 1
  have hw₁_gt : w₁star < w₁ := by
    have : w₁star ≤ max (max R_half R_drop) w₁star := le_max_right _ _
    dsimp only [w₁]; linarith
  have hg₁_w₁_pos : 0 < deriv g₁ w₁ := by rw [← hw₁star_zero]; exact hg₁_strictMono hw₁_gt
  have hg₁_w₁_lt_one : deriv g₁ w₁ < 1 := by
    dsimp only [g₁]; rw [twoDimCoordLoss_deriv hℓ 3 1 w₁]; norm_num
    linarith [hℓ.deriv_lt_one w₁, hℓ.deriv_pos (-w₁)]
  let T₁ : ℝ := w₁ - η₁ * deriv g₁ w₁
  have hT₁_gt_max : max (max R_half R_drop) w₁star < T₁ := by
    have hmul_lt : η₁ * deriv g₁ w₁ < η₁ * 1 := mul_lt_mul_of_pos_left hg₁_w₁_lt_one hη₁_pos
    dsimp only [T₁, w₁]; linarith
  have hT₁_gt_w₁star : w₁star < T₁ := lt_of_le_of_lt (le_max_right _ _) hT₁_gt_max
  have hT₁_gt_drop : R_drop < T₁ :=
    lt_of_le_of_lt ((le_max_right R_half R_drop).trans (le_max_left _ _)) hT₁_gt_max
  have hT₁_lt_w₁ : T₁ < w₁ := by dsimp only [T₁]; linarith [mul_pos hη₁_pos hg₁_w₁_pos]
  have hT₁_pos : 0 < T₁ := lt_trans hw₁star_pos hT₁_gt_w₁star
  have hw₁_pos : 0 < w₁ := lt_trans hT₁_pos hT₁_lt_w₁
  have hg₁_half : (1 / 2 : ℝ) ≤ deriv g₁ w₁ :=
    (hR_half w₁ ((le_max_left R_half R_drop).trans (le_max_left _ _) |>.trans
      hT₁_gt_max.le |>.trans hT₁_lt_w₁.le)).le
  have hg₁_d2_T₁_lt : deriv (deriv g₁) T₁ < deriv (deriv g₁) w₁star := hR_drop T₁ hT₁_gt_drop.le
  have hg₁_d2_w₁_lt : deriv (deriv g₁) w₁ < deriv (deriv g₁) w₁star :=
    hR_drop w₁ (hT₁_gt_drop.trans hT₁_lt_w₁).le
  have hT₁_next_gt : w₁star < T₁ - η₁ * deriv g₁ T₁ := by
    let φ : ℝ → ℝ := fun t ↦ deriv (deriv g₁) w₁star * (t - w₁star) - deriv g₁ t
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (deriv (deriv g₁) w₁star - deriv (deriv g₁) t) t :=
      fun t ↦ ((((hasDerivAt_id t).sub_const w₁star).const_mul _).fun_sub
        (twoDimCoordLoss_hasDerivAt_deriv hℓ 3 1 t)).congr_deriv
        (by simp [g₁, twoDimCoordLoss_deriv2 hℓ])
    have hφ_slope := (hasDerivAt_iff_tendsto_slope.1 (hφ_deriv T₁)).mono_left (nhdsLT_le_nhdsNE T₁)
    obtain ⟨t, ht_pos, ht_ioo⟩ := ((hφ_slope.eventually (Ioi_mem_nhds
      (sub_pos.2 hg₁_d2_T₁_lt))).and (Ioo_mem_nhdsLT hT₁_gt_w₁star)).exists
    rw [slope_def_field] at ht_pos
    have hφ_lt : φ t < φ T₁ := by
      have hneg : t - T₁ < 0 := sub_neg.2 ht_ioo.2
      have hmul := mul_neg_of_pos_of_neg ht_pos hneg
      rw [div_mul_cancel₀ _ hneg.ne] at hmul
      linarith
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope φ ht_ioo.1
      (continuous_iff_continuousAt.2 fun x ↦ (hφ_deriv x).continuousAt).continuousOn
      (fun x _ ↦ (hφ_deriv x).differentiableAt.differentiableWithinAt)
    have hc_nonneg : 0 ≤ deriv (deriv g₁) w₁star - deriv (deriv g₁) c :=
      sub_nonneg.2 (twoDimCoordLoss_deriv2_antitoneOn_Ici hℓ 3 1 hw₁star_pos.le
        (hw₁star_pos.le.trans hc.1.le) hc.1.le)
    have hφ_t_nn : 0 ≤ φ t := by
      have heq : φ t - φ w₁star = deriv φ c * (t - w₁star) := by
        rw [hce, div_mul_cancel₀ _ (sub_ne_zero.2 ht_ioo.1.ne')]
      have hφ0 : φ w₁star = 0 := by
        dsimp only [φ]
        rw [sub_self, mul_zero, zero_sub, neg_eq_zero]
        exact hw₁star_zero
      rw [hφ0, sub_zero, (hφ_deriv c).deriv] at heq
      rw [heq]; exact mul_nonneg hc_nonneg (sub_pos.2 ht_ioo.1).le
    have hbound : deriv g₁ T₁ < deriv (deriv g₁) w₁star * (T₁ - w₁star) := by
      have : 0 < φ T₁ := lt_of_le_of_lt hφ_t_nn hφ_lt
      dsimp only [φ] at this; linarith
    have hη_bound : η₁ * deriv g₁ T₁ < γ * (T₁ - w₁star) := by
      have hmul := mul_lt_mul_of_pos_left hbound hη₁_pos
      have heq : η₁ * (deriv (deriv g₁) w₁star * (T₁ - w₁star)) = γ * (T₁ - w₁star) := by
        dsimp only [η₁]; field_simp [hg₁_d2_pos.ne']
      linarith
    have hγ_bound : γ * (T₁ - w₁star) ≤ T₁ - w₁star :=
      mul_le_of_le_one_left (sub_pos.2 hT₁_gt_w₁star).le hγ_le
    linarith
  let s_star : ℝ := w₂star / w₁star
  have hs_star_pos : 0 < s_star := div_pos hw₂star_pos hw₁star_pos
  let w₂ : ℝ := s_star * ((T₁ + w₁) / 2)
  have hw₂_gt_T₁ : s_star * T₁ < w₂ := mul_lt_mul_of_pos_left (by linarith) hs_star_pos
  have hw₂_gt : w₂star < w₂ := by
    have h1 : w₂star = s_star * w₁star := (div_mul_cancel₀ w₂star hw₁star_pos.ne').symm
    linarith [mul_lt_mul_of_pos_left hT₁_gt_w₁star hs_star_pos]
  have hw₂_div_lt : w₂ / w₁ < w₂star / w₁star :=
    (div_lt_iff₀ hw₁_pos).2 (mul_lt_mul_of_pos_left (by linarith) hs_star_pos)
  let gap : ℝ := w₂ - s_star * T₁
  have hgap_pos : 0 < gap := sub_pos.2 hw₂_gt_T₁
  have hf₂_w₂_pos : 0 < deriv f₂ w₂ := by rw [← hw₂star_zero]; exact hf₂_strictMono hw₂_gt
  obtain ⟨K, hK⟩ := exists_nat_gt
    (max (max 1 (2 / s_star)) (max (deriv (deriv f₂) w₂star / deriv (deriv g₁) w₁star)
      ((γ * deriv f₂ w₂) / (deriv (deriv g₁) w₁star * gap))))
  have hK_pos : 0 < K := Nat.cast_pos.1
    (lt_of_lt_of_le zero_lt_one (((le_max_left 1 _).trans (le_max_left _ _)).trans hK.le))
  have hK_sep : (2 : ℝ) < s_star * (K : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hs_star_pos).1
      (((le_max_right 1 (2 / s_star)).trans (le_max_left _ _)).trans_lt hK)
  have hK_hess : deriv (deriv f₂) w₂star < (K : ℝ) * deriv (deriv g₁) w₁star :=
    (div_lt_iff₀ hg₁_d2_pos).1
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hK)
  have hK_step : (γ / ((K : ℝ) * deriv (deriv g₁) w₁star)) * deriv f₂ w₂ < gap := by
    have hlt := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hK
    have hmul := (div_lt_iff₀ (mul_pos hg₁_d2_pos hgap_pos)).1 hlt
    rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos (Nat.cast_pos.2 hK_pos) hg₁_d2_pos)]
    linarith
  refine ⟨K, hK_pos, ?_⟩
  dsimp only
  let L := classificationLoss ℓ (twoDimAxisDataset (3 * K) K 2 1) (fun _ ↦ 1)
  let f₁ := twoDimCoordLoss ℓ (3 * K) K
  have hf₁_deriv : ∀ u : ℝ, deriv f₁ u = (K : ℝ) * deriv g₁ u := fun u ↦ by
    dsimp only [f₁, g₁]; rw [twoDimCoordLoss_deriv hℓ, twoDimCoordLoss_deriv hℓ]; push_cast; ring
  have hf₁_deriv2 : ∀ u : ℝ, deriv (deriv f₁) u = (K : ℝ) * deriv (deriv g₁) u := fun u ↦ by
    dsimp only [f₁, g₁]; rw [twoDimCoordLoss_deriv2 hℓ, twoDimCoordLoss_deriv2 hℓ]; push_cast; ring
  let wstar := vec2 w₁star w₂star
  have hN : 0 < 3 * K + K + 2 + 1 := by omega
  have hwstar_min : IsMinOn L Set.univ wstar := by
    rw [twoDimAxisDataset_isMinOn_iff hℓ hN wstar]
    simp only [wstar, vec2_zero, vec2_one]
    exact ⟨by change deriv f₁ w₁star = 0; rw [hf₁_deriv, hw₁star_zero, mul_zero], hw₂star_zero⟩
  have hhess_gap : symmHessianMatrix L wstar 1 1 < symmHessianMatrix L wstar 0 0 := by
    rw [twoDimAxisDataset_symmHessianMatrix_eq hℓ (3 * K) K 2 1 wstar]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      wstar, vec2_zero, vec2_one]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.2 (Nat.cast_pos.2 hN))
    change deriv (deriv f₂) w₂star < deriv (deriv f₁) w₁star
    rw [hf₁_deriv2]; exact hK_hess
  refine ⟨wstar, hwstar_min, hw₂star_pos, hw₂_lt_w₁, hhess_gap, ?_, vec2 w₁ w₂, ?_⟩
  · simpa [wstar, vec2_zero, vec2_one, s_star] using hK_sep
  simp only [wstar, vec2_zero, vec2_one]
  refine ⟨hw₁_gt, hw₂_gt, hw₂_div_lt, hg₁_half, hg₁_d2_w₁_lt, ?_⟩
  have hstep1 := twoDimAxisDataset_gdStep_normalized_eq hℓ hN γ (vec2 w₁star w₂star) (vec2 w₁ w₂)
  dsimp only at hstep1
  have hmax_eq : max (deriv (deriv f₁) w₁star) (deriv (deriv f₂) w₂star) =
      (K : ℝ) * deriv (deriv g₁) w₁star := by
    rw [hf₁_deriv2]; exact max_eq_left hK_hess.le
  have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.2 hK_pos).ne'
  let η_eff : ℝ := γ / ((K : ℝ) * deriv (deriv g₁) w₁star)
  have hη_eff_pos : 0 < η_eff := div_pos hγ_pos (mul_pos (Nat.cast_pos.2 hK_pos) hg₁_d2_pos)
  have hη_eff_f₂ : η_eff * deriv (deriv f₂) w₂star < 1 := by
    have hmul := mul_lt_mul_of_pos_left hK_hess hη_eff_pos
    have heq : η_eff * ((K : ℝ) * deriv (deriv g₁) w₁star) = γ := by
      dsimp only [η_eff]; field_simp [hK_ne, hg₁_d2_pos.ne']
    linarith
  have hw'₀ : (gdStep L (γ / maxHessianEig zero_lt_two L (vec2 w₁star w₂star))
      (vec2 w₁ w₂)).ofLp 0 = T₁ := by
    rw [hstep1]; simp only [vec2_zero, vec2_one]
    change w₁ - (γ / max (deriv (deriv f₁) w₁star) (deriv (deriv f₂) w₂star)) * deriv f₁ w₁ = T₁
    rw [hmax_eq, hf₁_deriv]; dsimp only [T₁, η₁]; field_simp [hK_ne, hg₁_d2_pos.ne']
  have hw'₁ : (gdStep L (γ / maxHessianEig zero_lt_two L (vec2 w₁star w₂star))
      (vec2 w₁ w₂)).ofLp 1 = w₂ - η_eff * deriv f₂ w₂ := by
    rw [hstep1]; simp only [vec2_zero, vec2_one]
    change w₂ - (γ / max (deriv (deriv f₁) w₁star) (deriv (deriv f₂) w₂star)) * deriv f₂ w₂ = _
    rw [hmax_eq]
  have hw'₁_gt := twoDimCoordLoss_gdStep_gt_of_lt_one hℓ hw₂star_pos hw₂star_zero hη_eff_pos
    hη_eff_f₂ hw₂_gt
  have hw'_div : w₂star / w₁star < (w₂ - η_eff * deriv f₂ w₂) / T₁ := by
    rw [lt_div_iff₀ hT₁_pos]; dsimp only [gap, s_star, η_eff] at hK_step ⊢; linarith
  refine ⟨by rw [hw'₀]; exact hT₁_gt_w₁star, by rw [hw'₁]; exact hw'₁_gt,
    by rw [hw'₀, hw'₁]; exact hw'_div, ?_⟩
  set w' := gdStep L (γ / maxHessianEig zero_lt_two L (vec2 w₁star w₂star)) (vec2 w₁ w₂)
  have hstep2 := twoDimAxisDataset_gdStep_normalized_eq hℓ hN γ (vec2 w₁star w₂star) w'
  dsimp only at hstep2; rw [hstep2]; simp only [vec2_zero, vec2_one]
  change w₁star < w'.ofLp 0 - (γ / max (deriv (deriv f₁) w₁star) (deriv (deriv f₂) w₂star)) *
      deriv f₁ (w'.ofLp 0) ∧
    w₂star < w'.ofLp 1 - (γ / max (deriv (deriv f₁) w₁star) (deriv (deriv f₂) w₂star)) *
      deriv f₂ (w'.ofLp 1)
  rw [hmax_eq, hw'₀, hw'₁, hf₁_deriv T₁]
  have hcoord1_2 : T₁ - γ / ((K : ℝ) * deriv (deriv g₁) w₁star) * ((K : ℝ) * deriv g₁ T₁) =
      T₁ - η₁ * deriv g₁ T₁ := by dsimp only [η₁]; field_simp [hK_ne, hg₁_d2_pos.ne']
  rw [hcoord1_2]
  exact ⟨hT₁_next_gt, twoDimCoordLoss_gdStep_gt_of_lt_one hℓ hw₂star_pos hw₂star_zero
    hη_eff_pos hη_eff_f₂ hw'₁_gt⟩

/-- Two-dimensional ray cross-over: for any loss `ℓ` satisfying `IndividualLossAssumption` and any
normalized step-size factor `γ ∈ (0, 1]`, there exist positive multiplicities `m₁, n₁, m₂, n₂`,
unique global minimizer `wstar` with `wstar.ofLp 0 > wstar.ofLp 1 > 0` and strict diagonal Hessian
gap, and a point `w` below the minimizer ray `w₂* / w₁*` whose single gradient descent step `w'`
remains to the right of `wstar.ofLp 0` while crossing strictly above the ray `w₂* / w₁*`. -/
theorem two_dim_cross_over {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    ∃ (m₁ n₁ m₂ n₂ : ℕ), 0 < m₁ ∧ 0 < n₁ ∧ 0 < m₂ ∧ 0 < n₂ ∧
      let L := classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1)
      ∃ wstar : EuclideanSpace ℝ (Fin 2),
        IsMinOn L Set.univ wstar ∧
        0 < wstar.ofLp 1 ∧ wstar.ofLp 1 < wstar.ofLp 0 ∧
        symmHessianMatrix L wstar 1 1 < symmHessianMatrix L wstar 0 0 ∧
        ∃ w : EuclideanSpace ℝ (Fin 2),
          wstar.ofLp 0 < w.ofLp 0 ∧
          wstar.ofLp 1 < w.ofLp 1 ∧
          w.ofLp 1 / w.ofLp 0 < wstar.ofLp 1 / wstar.ofLp 0 ∧
          let w' := gdStep L (γ / maxHessianEig zero_lt_two L wstar) w
          wstar.ofLp 0 < w'.ofLp 0 ∧
          wstar.ofLp 1 / wstar.ofLp 0 < w'.ofLp 1 / w'.ofLp 0 := by
  obtain ⟨K, hK, wstar, hmin, hw₂, hw₂₁, hgap, _, w, hw₀, hw₁, hdiv, _, _, hw'₀, _, hdiv', _⟩ :=
    two_dim_cross_over_strong hℓ hγ
  exact ⟨3 * K, K, 2, 1, by omega, hK, by decide, by decide, wstar, hmin, hw₂, hw₂₁, hgap,
    w, hw₀, hw₁, hdiv, hw'₀, hdiv'⟩

private lemma twoDimCoordLoss_extending_gd {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {m n : ℕ} (hn : 0 < n) {ustar u' η_eff : ℝ}
    (hustar : deriv (twoDimCoordLoss ℓ m n) ustar = 0) (hu' : ustar < u') (hη : 0 < η_eff) :
    ∃ u : ℝ, u' < u ∧ u - η_eff * deriv (twoDimCoordLoss ℓ m n) u = u' := by
  let g : ℝ → ℝ := fun u ↦ u - η_eff * deriv (twoDimCoordLoss ℓ m n) u
  have hg_cont : Continuous g := continuous_id.sub (continuous_const.mul
    (continuous_iff_continuousAt.2 fun u ↦
      (twoDimCoordLoss_hasDerivAt_deriv hℓ m n u).continuousAt))
  have hstrict : StrictMono (deriv (twoDimCoordLoss ℓ m n)) :=
    (strictConvexOn_iff_strictMono_deriv fun u ↦
      (twoDimCoordLoss_hasDerivAt hℓ m n u).differentiableAt.hasDerivAt).1
      (twoDimCoordLoss_strictConvex hℓ (by omega))
  have hgu'_lt : g u' < u' := by
    have hd_pos : 0 < deriv (twoDimCoordLoss ℓ m n) u' := by rw [← hustar]; exact hstrict hu'
    dsimp only [g]; linarith [mul_pos hη hd_pos]
  let u_hi : ℝ := u' + η_eff * (n : ℝ) + 1
  have hu'_lt_hi : u' < u_hi := by
    dsimp only [u_hi]; linarith [mul_nonneg hη.le (Nat.cast_nonneg n)]
  have hghi_gt : u' < g u_hi := by
    have hd_lt : deriv (twoDimCoordLoss ℓ m n) u_hi < (n : ℝ) := by
      rw [twoDimCoordLoss_deriv hℓ m n u_hi]
      linarith [mul_lt_mul_of_pos_left (hℓ.deriv_lt_one u_hi) (Nat.cast_pos.2 hn),
        mul_nonneg (Nat.cast_nonneg m) (hℓ.deriv_pos (-u_hi)).le]
    dsimp only [g, u_hi]; linarith [mul_lt_mul_of_pos_left hd_lt hη]
  obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc hu'_lt_hi.le hg_cont.continuousOn
    ⟨hgu'_lt.le, hghi_gt.le⟩
  exact ⟨u, lt_of_le_of_ne hu_mem.1 (fun heq ↦ hgu'_lt.ne (by rw [← heq] at hu_eq; exact hu_eq)),
    hu_eq⟩

/-- Backward trajectory extension in 2D: on `twoDimAxisDataset m₁ n₁ m₂ n₂` with positive
multiplicities and minimizer `wstar`, any `w'` with `w'.ofLp 0 > wstar.ofLp 0` and
`w'.ofLp 1 > wstar.ofLp 1` has a gradient descent preimage `w` with `w.ofLp 0 > w'.ofLp 0`,
`w.ofLp 1 > w'.ofLp 1`, and `gdStep L η w = w'` for every `η > 0`. -/
theorem two_dim_extending_gd_trajectory {ℓ : ℝ → ℝ} (hℓ : IndividualLossAssumption ℓ)
    {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : 0 < m₁) (hn₁ : 0 < n₁) (hm₂ : 0 < m₂) (hn₂ : 0 < n₂)
    {wstar w' : EuclideanSpace ℝ (Fin 2)}
    (hmin : IsMinOn (classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1))
      Set.univ wstar)
    (hw'₀ : wstar.ofLp 0 < w'.ofLp 0) (hw'₁ : wstar.ofLp 1 < w'.ofLp 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ w : EuclideanSpace ℝ (Fin 2),
      w'.ofLp 0 < w.ofLp 0 ∧ w'.ofLp 1 < w.ofLp 1 ∧
      gdStep (classificationLoss ℓ (twoDimAxisDataset m₁ n₁ m₂ n₂) (fun _ ↦ 1)) η w = w' := by
  have hN : 0 < m₁ + n₁ + m₂ + n₂ := by omega
  obtain ⟨hd₀, hd₁⟩ := (twoDimAxisDataset_isMinOn_iff hℓ hN wstar).1 hmin
  let η_eff : ℝ := η * ((m₁ + n₁ + m₂ + n₂ : ℕ) : ℝ)⁻¹
  have hη_eff : 0 < η_eff := mul_pos hη (inv_pos.2 (Nat.cast_pos.2 hN))
  obtain ⟨u₀, hu₀_gt, hu₀_eq⟩ := twoDimCoordLoss_extending_gd hℓ hn₁ hd₀ hw'₀ hη_eff
  obtain ⟨u₁, hu₁_gt, hu₁_eq⟩ := twoDimCoordLoss_extending_gd hℓ hn₂ hd₁ hw'₁ hη_eff
  refine ⟨vec2 u₀ u₁, hu₀_gt, hu₁_gt, ?_⟩
  rw [twoDimAxisDataset_gdStep_eq hℓ m₁ n₁ m₂ n₂ η (vec2 u₀ u₁)]
  simp only [vec2_zero, vec2_one]
  change vec2 (u₀ - η_eff * deriv (twoDimCoordLoss ℓ m₁ n₁) u₀)
    (u₁ - η_eff * deriv (twoDimCoordLoss ℓ m₂ n₂) u₁) = w'
  rw [hu₀_eq, hu₁_eq, ← eq_vec2_ofLp w']


end Papers.arxiv_2406_05033
