module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Mark Dras, Pedro Faustini,
   Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi, "Bayes' capacity
   as a measure for reconstruction attacks in federated learning", arXiv:2406.13569 (v1),
   https://arxiv.org/abs/2406.13569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Continuous Bayes' Capacity and the Ball-Clipped Gaussian Mechanism

This file formalizes the continuous Bayes' capacity of a randomized mechanism and derives the
exact closed-form Bayes' capacity of the Euclidean ball-clipped Gaussian mechanism (and its
batch-averaged DP-SGD variant) on `EuclideanSpace ℝ (Fin p)` with respect to Lebesgue measure.

## Main declarations

* `Papers.arxiv_2406_13569.continuousBayesCapacity`: the continuous Bayes' capacity
  `∫ y, (⨆ x, f x y) ∂ν`.
* `Papers.arxiv_2406_13569.clipBall`: Euclidean norm clipping onto the closed ball of radius `R`
  centered at the origin.
* `Papers.arxiv_2406_13569.gaussianDensity`, `Papers.arxiv_2406_13569.clippedGaussianMechanism`,
  `Papers.arxiv_2406_13569.dpSgdGaussianMechanism`: the isotropic Gaussian density, the
  ball-clipped Gaussian mechanism, and the `L`-averaged DP-SGD Gaussian mechanism.
* `Papers.arxiv_2406_13569.continuousBayesCapacity_clippedGaussianMechanism`: exact closed-form
  formula `gaussianBayesCapacity p R σ` for `0 < p`, `0 ≤ R`, and `0 < σ`.
* `Papers.arxiv_2406_13569.continuousBayesCapacity_dpSgdGaussianMechanism`: specialization to
  the batch-averaged noise scale `σ / L`.
* `Papers.arxiv_2406_13569.continuousBayesCapacity_layerClipped_le`: upper bound for mechanisms
  whose mean vectors lie in the Euclidean ball of radius `√R ≤ R` (`1 ≤ R`).
* `Papers.arxiv_2406_13569.not_printedGaussianBayesCapacity`: explicit evaluations at
  `(p, R, σ) = (1, 1, 1)` and `(1, 0, 1)` refuting the printed prefactor `2` on the radial-tail
  term.

## Source correspondence

Formalizes the continuous Bayes' capacity definition, the Gaussian mechanism closed-form formula,
and the radial-spherical integration proof from Biswas et al., *Bayes' capacity as a measure for
reconstruction attacks in federated learning* (`arXiv:2406.13569v1`). See `README.md`
(`## Formalization Notes`) for details on the prefactor discrepancy in Theorem 3.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped BigOperators

namespace Papers.arxiv_2406_13569

/-! ### Continuous Bayes' Capacity -/

/-- The continuous Bayes' capacity of a mechanism `f : X → Y → ℝ` with respect to a reference
measure `ν` on `Y`, defined as `∫ y, (⨆ x, f x y) ∂ν`. -/
def continuousBayesCapacity {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (f : X → Y → ℝ) : ℝ :=
  ∫ y : Y, (⨆ x : X, f x y) ∂ν

theorem continuousBayesCapacity_def {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (f : X → Y → ℝ) :
    continuousBayesCapacity ν f = ∫ y : Y, (⨆ x : X, f x y) ∂ν :=
  rfl

@[simp, grind =]
theorem continuousBayesCapacity_zero_measure {X Y : Type*} [MeasurableSpace Y]
    (f : X → Y → ℝ) :
    continuousBayesCapacity (0 : Measure Y) f = 0 := by
  simp [continuousBayesCapacity_def]

@[simp, grind =]
theorem continuousBayesCapacity_const_zero {X Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) :
    continuousBayesCapacity ν (fun (_ : X) (_ : Y) ↦ (0 : ℝ)) = 0 := by
  simp [continuousBayesCapacity_def]

/-! ### Ball Clipping and the Gaussian Mechanism -/

/-- Euclidean ball clipping onto the closed ball of radius `R` centered at the origin in
`EuclideanSpace ℝ (Fin p)`. -/
def clipBall {p : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

theorem clipBall_def {p : ℕ} (R : ℝ) :
    clipBall (p := p) R = fun x ↦ if ‖x‖ ≤ R then x else (R / ‖x‖) • x :=
  rfl

@[simp, grind =]
theorem clipBall_apply {p : ℕ} (R : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    clipBall R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x :=
  rfl

/-- Clipping to a nonnegative radius `R` produces a vector of Euclidean norm at most `R`. -/
theorem norm_clipBall_le {p : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin p)) :
    ‖clipBall R x‖ ≤ R := by
  rw [clipBall_apply]
  split_ifs with hx
  · exact hx
  · have hpos : 0 < ‖x‖ := hR.trans_lt (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

/-- Vectors already inside the closed ball of radius `R` are fixed by `clipBall R`. -/
theorem clipBall_eq_self {p : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin p)}
    (hx : ‖x‖ ≤ R) :
    clipBall R x = x := by
  simp [hx]

/-- For `0 ≤ R`, the range of `clipBall R` on `EuclideanSpace ℝ (Fin p)` is the closed ball of
radius `R` centered at `0`. -/
theorem range_clipBall {p : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    Set.range (clipBall (p := p) R) = Metric.closedBall 0 R := by
  ext y
  simp only [Set.mem_range, Metric.mem_closedBall, dist_zero_right]
  refine ⟨?_, fun hy ↦ ⟨y, clipBall_eq_self hy⟩⟩
  rintro ⟨x, rfl⟩
  exact norm_clipBall_le hR x

/-- Isotropic `p`-dimensional Gaussian probability density with mean `μ` and per-coordinate
standard deviation `σ`. -/
def gaussianDensity (p : ℕ) (σ : ℝ) (μ y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) * Real.exp (-‖y - μ‖ ^ 2 / (2 * σ ^ 2))

theorem gaussianDensity_def (p : ℕ) (σ : ℝ) :
    gaussianDensity p σ = fun μ y ↦
      (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) *
        Real.exp (-‖y - μ‖ ^ 2 / (2 * σ ^ 2)) :=
  rfl

@[simp, grind =]
theorem gaussianDensity_apply (p : ℕ) (σ : ℝ)
    (μ y : EuclideanSpace ℝ (Fin p)) :
    gaussianDensity p σ μ y =
      (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) *
        Real.exp (-‖y - μ‖ ^ 2 / (2 * σ ^ 2)) :=
  rfl

/-- The ball-clipped Gaussian mechanism of clipping radius `R` and noise scale `σ` on
`EuclideanSpace ℝ (Fin p)`. -/
def clippedGaussianMechanism (p : ℕ) (R σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  gaussianDensity p σ (clipBall R x) y

theorem clippedGaussianMechanism_def (p : ℕ) (R σ : ℝ) :
    clippedGaussianMechanism p R σ = fun x y ↦
      gaussianDensity p σ (clipBall R x) y :=
  rfl

@[simp, grind =]
theorem clippedGaussianMechanism_apply (p : ℕ) (R σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin p)) :
    clippedGaussianMechanism p R σ x y =
      gaussianDensity p σ (clipBall R x) y :=
  rfl

/-- The batch-averaged DP-SGD Gaussian mechanism with batch size `L`, clipping radius `R`, and
per-example noise scale `σ`, corresponding to effective noise scale `σ / L`. -/
def dpSgdGaussianMechanism (p L : ℕ) (R σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  clippedGaussianMechanism p R (σ / L) x y

theorem dpSgdGaussianMechanism_def (p L : ℕ) (R σ : ℝ) :
    dpSgdGaussianMechanism p L R σ = fun x y ↦
      clippedGaussianMechanism p R (σ / L) x y :=
  rfl

@[simp, grind =]
theorem dpSgdGaussianMechanism_apply (p L : ℕ) (R σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin p)) :
    dpSgdGaussianMechanism p L R σ x y =
      clippedGaussianMechanism p R (σ / L) x y :=
  rfl

private lemma gaussianDensity_le_peak {p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ y : EuclideanSpace ℝ (Fin p)) :
    gaussianDensity p σ μ y ≤ (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) := by
  rw [gaussianDensity_apply]
  have hden : 0 < 2 * σ ^ 2 := by positivity
  have hexp : Real.exp (-‖y - μ‖ ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, div_nonpos_iff]
    exact Or.inr ⟨neg_nonpos.mpr (sq_nonneg _), hden.le⟩
  exact mul_le_of_le_one_right (by positivity) hexp

/-- For `0 < σ`, the family `x ↦ clippedGaussianMechanism p R σ x y` is bounded above. -/
theorem bddAbove_range_clippedGaussianMechanism {p : ℕ} {R σ : ℝ} (hσ : 0 < σ)
    (y : EuclideanSpace ℝ (Fin p)) :
    BddAbove (Set.range fun x ↦ clippedGaussianMechanism p R σ x y) := by
  refine ⟨(2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact gaussianDensity_le_peak hσ (clipBall R x) y

/-- When `‖y‖ ≤ R` (`0 ≤ R`, `0 < σ`), the supremum of `clippedGaussianMechanism p R σ x y`
over `x` is attained at `x = y` and equals `(2 * π * σ ^ 2) ^ (-p / 2)`. -/
theorem iSup_clippedGaussianMechanism_of_norm_le {p : ℕ} {R σ : ℝ}
    (hR : 0 ≤ R) (hσ : 0 < σ) {y : EuclideanSpace ℝ (Fin p)} (hy : ‖y‖ ≤ R) :
    (⨆ x, clippedGaussianMechanism p R σ x y) =
      (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) := by
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun x ↦ ?_
    exact gaussianDensity_le_peak hσ (clipBall R x) y
  · have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    obtain ⟨x, hx⟩ := (range_clipBall hR).symm.subset hy_mem
    refine le_trans ?_ (le_ciSup (bddAbove_range_clippedGaussianMechanism hσ y) x)
    rw [clippedGaussianMechanism_apply, hx, gaussianDensity_apply]
    simp

/-- When `R < ‖y‖` (`0 ≤ R`, `0 < σ`), the supremum of `clippedGaussianMechanism p R σ x y`
over `x` is attained on the ray through `y` at norm `R` and equals
`(2 * π * σ ^ 2) ^ (-p / 2) * exp (-(‖y‖ - R) ^ 2 / (2 * σ ^ 2))`. -/
theorem iSup_clippedGaussianMechanism_of_lt_norm {p : ℕ} {R σ : ℝ}
    (hR : 0 ≤ R) (hσ : 0 < σ) {y : EuclideanSpace ℝ (Fin p)} (hy : R < ‖y‖) :
    (⨆ x, clippedGaussianMechanism p R σ x y) =
      (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) *
        Real.exp (-(‖y‖ - R) ^ 2 / (2 * σ ^ 2)) := by
  have hden : 0 < 2 * σ ^ 2 := by positivity
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun x ↦ ?_
    rw [clippedGaussianMechanism_apply, gaussianDensity_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.exp_le_exp, div_le_div_iff_of_pos_right hden, neg_le_neg_iff]
    have h1 : 0 ≤ ‖y‖ - R := sub_nonneg.mpr hy.le
    have h2 : ‖y‖ - R ≤ ‖y - clipBall R x‖ := by
      have hclip : ‖clipBall R x‖ ≤ R := norm_clipBall_le hR x
      have htri : ‖y‖ - ‖clipBall R x‖ ≤ ‖y - clipBall R x‖ :=
        norm_sub_norm_le y (clipBall R x)
      linarith
    exact sq_le_sq' (by linarith) h2
  · refine le_trans ?_ (le_ciSup (bddAbove_range_clippedGaussianMechanism hσ y) y)
    have hy0 : ‖y‖ ≠ 0 := (hR.trans_lt hy).ne'
    have hnot : ¬‖y‖ ≤ R := not_le.mpr hy
    rw [clippedGaussianMechanism_apply, gaussianDensity_apply, clipBall_apply,
      ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
    have hsub : y - (R / ‖y‖) • y = (1 - R / ‖y‖) • y := by
      rw [sub_smul, one_smul]
    have hpos : 0 ≤ 1 - R / ‖y‖ := by
      rw [sub_nonneg, div_le_one (hR.trans_lt hy)]
      exact hy.le
    have hnorm : ‖y - (R / ‖y‖) • y‖ = ‖y‖ - R := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hpos, sub_mul, one_mul,
        div_mul_cancel₀ _ hy0]
    rw [hnorm]

/-! ### Closed-Form Capacity of the Ball-Clipped Gaussian Mechanism -/

/-- Auxiliary finite sum `Z` appearing in the closed-form Bayes' capacity of the ball-clipped
Gaussian mechanism. -/
def gaussianClippedZ (p : ℕ) (R σ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range p,
    Real.Gamma (((p - i : ℕ) : ℝ) / 2) * (Real.sqrt 2 * σ) ^ (p - i) *
      (Nat.choose (p - 1) i : ℝ) * R ^ i

theorem gaussianClippedZ_def (p : ℕ) (R σ : ℝ) :
    gaussianClippedZ p R σ =
      ∑ i ∈ Finset.range p,
        Real.Gamma (((p - i : ℕ) : ℝ) / 2) * (Real.sqrt 2 * σ) ^ (p - i) *
          (Nat.choose (p - 1) i : ℝ) * R ^ i :=
  rfl

@[simp, grind =]
theorem gaussianClippedZ_zero (R σ : ℝ) :
    gaussianClippedZ 0 R σ = 0 := by
  simp [gaussianClippedZ_def]

/-- Exact closed-form continuous Bayes' capacity of the `p`-dimensional ball-clipped Gaussian
mechanism with clipping radius `R` and noise scale `σ`. -/
def gaussianBayesCapacity (p : ℕ) (R σ : ℝ) : ℝ :=
  gaussianClippedZ p R σ /
      (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) +
    R ^ p / (Real.Gamma ((p : ℝ) / 2 + 1) * 2 ^ ((p : ℝ) / 2) * σ ^ p)

theorem gaussianBayesCapacity_def (p : ℕ) (R σ : ℝ) :
    gaussianBayesCapacity p R σ =
      gaussianClippedZ p R σ /
          (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) +
        R ^ p / (Real.Gamma ((p : ℝ) / 2 + 1) * 2 ^ ((p : ℝ) / 2) * σ ^ p) :=
  rfl

@[simp, grind =]
theorem gaussianBayesCapacity_zero_left (R σ : ℝ) :
    gaussianBayesCapacity 0 R σ = 1 := by
  simp [gaussianBayesCapacity_def]

/-- The closed-form expression printed in `arXiv:2406.13569v1`, which includes an extraneous
factor of `2` on the first term. -/
def printedGaussianBayesCapacity (p : ℕ) (R σ : ℝ) : ℝ :=
  2 / (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) *
      gaussianClippedZ p R σ +
    R ^ p / (Real.Gamma ((p : ℝ) / 2 + 1) * 2 ^ ((p : ℝ) / 2) * σ ^ p)

theorem printedGaussianBayesCapacity_def (p : ℕ) (R σ : ℝ) :
    printedGaussianBayesCapacity p R σ =
      2 / (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) *
          gaussianClippedZ p R σ +
        R ^ p / (Real.Gamma ((p : ℝ) / 2 + 1) * 2 ^ ((p : ℝ) / 2) * σ ^ p) :=
  rfl

@[simp, grind =]
theorem printedGaussianBayesCapacity_zero_left (R σ : ℝ) :
    printedGaussianBayesCapacity 0 R σ = 1 := by
  simp [printedGaussianBayesCapacity_def]

private def radialTail (R σ r : ℝ) : ℝ :=
  if r ≤ R then 0 else Real.exp (-(r - R) ^ 2 / (2 * σ ^ 2))

private lemma iSup_clippedGaussianMechanism_eq_indicator_add_radialTail
    {p : ℕ} {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ)
    (y : EuclideanSpace ℝ (Fin p)) :
    (⨆ x, clippedGaussianMechanism p R σ x y) =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R).indicator
          (fun _ ↦ (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2)) y +
        (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) * radialTail R σ ‖y‖ := by
  by_cases hy : ‖y‖ ≤ R
  · have hyb : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    rw [iSup_clippedGaussianMechanism_of_norm_le hR hσ hy]
    simp [hyb, radialTail, hy]
  · have hy' : R < ‖y‖ := lt_of_not_ge hy
    have hyb : y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    rw [iSup_clippedGaussianMechanism_of_lt_norm hR hσ hy']
    simp [hyb, radialTail, hy]

private lemma integrableOn_Ioi_pow_mul_exp_neg_div {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    IntegrableOn (fun s : ℝ ↦ s ^ k * Real.exp (-s ^ 2 / (2 * σ ^ 2)))
      (Set.Ioi 0) := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := integrableOn_rpow_mul_exp_neg_mul_sq hb hk
  refine h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast]
  congr 2
  ring

private lemma setIntegral_Ioi_pow_mul_exp_neg_div {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    (∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (-s ^ 2 / (2 * σ ^ 2))) =
      (1 / 2) * Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) *
        (Real.sqrt 2 * σ) ^ (k + 1) := by
  have hcongr :
      (∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (-s ^ 2 / (2 * σ ^ 2))) =
        ∫ s in Set.Ioi (0 : ℝ),
          s ^ (k : ℝ) * Real.exp (-(2 * σ ^ 2)⁻¹ * s ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [Real.rpow_natCast, Real.rpow_two]
    congr 2
    ring
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow two_pos hk
    (by positivity : 0 < (2 * σ ^ 2)⁻¹)]
  set a : ℝ := Real.sqrt 2 * σ
  have ha : 0 < a := by positivity
  have ha2 : 2 * σ ^ 2 = a ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    dsimp [a]
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hpow :
      ((2 * σ ^ 2)⁻¹) ^ (-((k : ℝ) + 1) / 2) = a ^ (k + 1) := by
    rw [show (-((k : ℝ) + 1) / 2) = -(((k + 1 : ℕ) : ℝ) / 2) by push_cast; ring,
      Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, ha2,
      ← Real.rpow_mul ha.le,
      show (2 : ℝ) * (((k + 1 : ℕ) : ℝ) / 2) = ((k + 1 : ℕ) : ℝ) by ring,
      Real.rpow_natCast]
  rw [hpow]
  push_cast
  ring

private lemma integrableOn_Ioi_add_pow_mul_exp {p : ℕ} (hp : 0 < p) (R : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun s : ℝ ↦ (R + s) ^ (p - 1) * Real.exp (-s ^ 2 / (2 * σ ^ 2)))
      (Set.Ioi 0) := by
  have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp
  have heq :
      (fun s : ℝ ↦ (R + s) ^ (p - 1) * Real.exp (-s ^ 2 / (2 * σ ^ 2))) =
        fun s : ℝ ↦ ∑ i ∈ Finset.range p,
          (R ^ i * (Nat.choose (p - 1) i : ℝ)) *
            (s ^ (p - 1 - i) * Real.exp (-s ^ 2 / (2 * σ ^ 2))) := by
    ext s
    rw [add_pow R s (p - 1), hp1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq]
  exact integrable_finsetSum (Finset.range p) fun i _ ↦
    (integrableOn_Ioi_pow_mul_exp_neg_div hσ (p - 1 - i)).const_mul _

private lemma setIntegral_Ioi_add_pow_mul_exp {p : ℕ} (hp : 0 < p) (R : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    (∫ s in Set.Ioi (0 : ℝ),
        (R + s) ^ (p - 1) * Real.exp (-s ^ 2 / (2 * σ ^ 2))) =
      (1 / 2) * gaussianClippedZ p R σ := by
  have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp
  have heq :
      (fun s : ℝ ↦ (R + s) ^ (p - 1) * Real.exp (-s ^ 2 / (2 * σ ^ 2))) =
        fun s : ℝ ↦ ∑ i ∈ Finset.range p,
          (R ^ i * (Nat.choose (p - 1) i : ℝ)) *
            (s ^ (p - 1 - i) * Real.exp (-s ^ 2 / (2 * σ ^ 2))) := by
    ext s
    rw [add_pow R s (p - 1), hp1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq, integral_finsetSum (Finset.range p) fun i _ ↦
    (integrableOn_Ioi_pow_mul_exp_neg_div hσ (p - 1 - i)).const_mul _]
  rw [gaussianClippedZ_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hip : i < p := Finset.mem_range.mp hi
  have hsub : (p - 1 - i) + 1 = p - i := by omega
  rw [integral_const_mul, setIntegral_Ioi_pow_mul_exp_neg_div hσ (p - 1 - i), hsub]
  ring

private lemma integrableOn_Ioi_radialTail {p : ℕ} (hp : 0 < p) (R : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (p - 1) • radialTail R σ r) (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun r ↦ r ^ (p - 1) * Real.exp (-(r - R) ^ 2 / (2 * σ ^ 2))
  have hgR : IntegrableOn g (Set.Ioi R) := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) R
    rw [← hmp.integrableOn_comp_preimage (measurableEmbedding_addRight R)]
    have hpre : (fun r : ℝ ↦ r + R) ⁻¹' Set.Ioi R = Set.Ioi 0 := by
      ext r
      simp [Set.mem_Ioi]
    rw [hpre]
    refine (integrableOn_Ioi_add_pow_mul_exp hp R hσ).congr_fun
      (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp [g]
    ring_nf
  have hind : Integrable ((Set.Ioi R).indicator g) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hgR
  have hindIoi : IntegrableOn ((Set.Ioi R).indicator g) (Set.Ioi 0) :=
    hind.integrableOn
  refine hindIoi.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  rw [smul_eq_mul]
  by_cases hr : R < r
  · have hnot : ¬r ≤ R := not_le.mpr hr
    simp [g, radialTail, hr, hnot]
  · have hle : r ≤ R := le_of_not_gt hr
    simp [radialTail, hr, hle]

private lemma setIntegral_Ioi_radialTail {p : ℕ} (hp : 0 < p) {R σ : ℝ}
    (hR : 0 ≤ R) (hσ : 0 < σ) :
    (∫ r in Set.Ioi (0 : ℝ), r ^ (p - 1) • radialTail R σ r) =
      (1 / 2) * gaussianClippedZ p R σ := by
  let g : ℝ → ℝ := fun r ↦ r ^ (p - 1) * Real.exp (-(r - R) ^ 2 / (2 * σ ^ 2))
  have heq :
      (fun r : ℝ ↦ r ^ (p - 1) • radialTail R σ r) =
        (Set.Ioi R).indicator g := by
    ext r
    rw [smul_eq_mul]
    by_cases hr : R < r
    · have hnot : ¬r ≤ R := not_le.mpr hr
      simp [g, radialTail, hr, hnot]
    · have hle : r ≤ R := le_of_not_gt hr
      simp [radialTail, hr, hle]
  rw [heq, MeasureTheory.setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hR)]
  have hmp := measurePreserving_add_right (volume : Measure ℝ) R
  rw [← hmp.setIntegral_preimage_emb (measurableEmbedding_addRight R) g (Set.Ioi R)]
  have hpre : (fun r : ℝ ↦ r + R) ⁻¹' Set.Ioi R = Set.Ioi 0 := by
    ext r
    simp [Set.mem_Ioi]
  rw [hpre, ← setIntegral_Ioi_add_pow_mul_exp hp R hσ]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  dsimp [g]
  ring_nf

private lemma sqrt_pi_pow_mul_gaussianPrefactor (p : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt Real.pi ^ p * (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) =
      (2 ^ ((p : ℝ) / 2) * σ ^ p)⁻¹ := by
  have hpi : Real.sqrt Real.pi ^ p = Real.pi ^ ((p : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le,
      one_div_mul_eq_div]
  have h2pi :
      (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) =
        (2 ^ ((p : ℝ) / 2) * Real.pi ^ ((p : ℝ) / 2) * σ ^ p)⁻¹ := by
    rw [show (-(p : ℝ) / 2) = -((p : ℝ) / 2) by ring,
      Real.rpow_neg (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_two σ, ← Real.rpow_mul hσ.le,
      show (2 : ℝ) * ((p : ℝ) / 2) = (p : ℝ) by ring,
      Real.rpow_natCast]
  rw [hpi, h2pi]
  have hpi_ne : Real.pi ^ ((p : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have h2_ne : (2 : ℝ) ^ ((p : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos two_pos _).ne'
  have hσ_ne : σ ^ p ≠ 0 := (pow_pos hσ p).ne'
  field_simp

private lemma volume_closedBall_mul_gaussianPrefactor {p : ℕ} (hp : 0 < p)
    {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ) :
    volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R) *
        (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) =
      R ^ p / (Real.Gamma ((p : ℝ) / 2 + 1) * 2 ^ ((p : ℝ) / 2) * σ ^ p) := by
  have hne : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hvol :
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R) =
        R ^ p * (Real.sqrt Real.pi ^ p / Real.Gamma ((p : ℝ) / 2 + 1)) := by
    rw [Measure.real, EuclideanSpace.volume_closedBall, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hvol, mul_assoc, div_mul_eq_mul_div,
    sqrt_pi_pow_mul_gaussianPrefactor p hσ]
  ring

private lemma sphereArea_mul_gaussianPrefactor {p : ℕ} (hp : 0 < p)
    {σ : ℝ} (hσ : 0 < σ) :
    (p : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) 1) *
        (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) * (1 / 2) =
      (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p)⁻¹ := by
  have hne : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hvol :
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) 1) =
        Real.sqrt Real.pi ^ p / Real.Gamma ((p : ℝ) / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by positivity
  have hgamma :
      Real.Gamma ((p : ℝ) / 2 + 1) =
        ((p : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) :=
    Real.Gamma_add_one hp_pos.ne'
  rw [hvol, hgamma]
  calc
    (p : ℝ) * (Real.sqrt Real.pi ^ p / (((p : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2))) *
        (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) * (1 / 2)
      = ((p : ℝ) / ((p : ℝ) / 2) * (1 / 2)) *
          (Real.sqrt Real.pi ^ p * (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2)) /
          Real.Gamma ((p : ℝ) / 2) := by ring
    _ = 1 * (2 ^ ((p : ℝ) / 2) * σ ^ p)⁻¹ / Real.Gamma ((p : ℝ) / 2) := by
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [sqrt_pi_pow_mul_gaussianPrefactor p hσ,
        show (p : ℝ) / ((p : ℝ) / 2) * (1 / 2) = 1 by field_simp]
    _ = (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p)⁻¹ := by
      rw [one_mul, div_eq_mul_inv, ← mul_inv, mul_comm _ (Real.Gamma _), mul_assoc]

private lemma integrable_iSup_clippedGaussianMechanism {p : ℕ} (hp : 0 < p)
    {R σ : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ) :
    Integrable
      (fun y : EuclideanSpace ℝ (Fin p) ↦ ⨆ x, clippedGaussianMechanism p R σ x y)
      volume := by
  have hne : NeZero p := ⟨hp.ne'⟩
  have heq :
      (fun y : EuclideanSpace ℝ (Fin p) ↦ ⨆ x, clippedGaussianMechanism p R σ x y) =
        fun y : EuclideanSpace ℝ (Fin p) ↦
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R).indicator
              (fun _ ↦ (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2)) y +
            (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) * radialTail R σ ‖y‖ :=
    funext (iSup_clippedGaussianMechanism_eq_indicator_add_radialTail hR hσ)
  rw [heq]
  refine Integrable.add ?_ ?_
  · rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const measure_closedBall_lt_top.ne
  · refine Integrable.const_mul ?_ _
    rw [integrable_fun_norm_addHaar volume (f := radialTail R σ),
      finrank_euclideanSpace_fin]
    exact integrableOn_Ioi_radialTail hp R hσ

/-- Closed-form continuous Bayes' capacity of the `p`-dimensional ball-clipped Gaussian mechanism
for `0 < p`, `0 ≤ R`, and `0 < σ`. -/
theorem continuousBayesCapacity_clippedGaussianMechanism {p : ℕ} {R σ : ℝ}
    (hp : 0 < p) (hR : 0 ≤ R) (hσ : 0 < σ) :
    continuousBayesCapacity volume (clippedGaussianMechanism p R σ) =
      gaussianBayesCapacity p R σ := by
  have hne : NeZero p := ⟨hp.ne'⟩
  let c : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2)
  have hint1 :
      Integrable
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R).indicator (fun _ ↦ c))
        volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  have hint2 :
      Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ c * radialTail R σ ‖y‖)
        volume := by
    refine Integrable.const_mul ?_ c
    rw [integrable_fun_norm_addHaar volume (f := radialTail R σ),
      finrank_euclideanSpace_fin]
    exact integrableOn_Ioi_radialTail hp R hσ
  have heq :
      (fun y : EuclideanSpace ℝ (Fin p) ↦ ⨆ x, clippedGaussianMechanism p R σ x y) =
        fun y : EuclideanSpace ℝ (Fin p) ↦
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R).indicator
            (fun _ ↦ c) y + c * radialTail R σ ‖y‖ :=
    funext (iSup_clippedGaussianMechanism_eq_indicator_add_radialTail hR hσ)
  rw [continuousBayesCapacity_def, heq, integral_add hint1 hint2]
  have hI1 :
      (∫ y : EuclideanSpace ℝ (Fin p),
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R).indicator
            (fun _ ↦ c) y ∂volume) =
        R ^ p / (Real.Gamma ((p : ℝ) / 2 + 1) * 2 ^ ((p : ℝ) / 2) * σ ^ p) := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
    exact volume_closedBall_mul_gaussianPrefactor hp hR hσ
  have hI2 :
      (∫ y : EuclideanSpace ℝ (Fin p), c * radialTail R σ ‖y‖ ∂volume) =
        gaussianClippedZ p R σ /
          (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) := by
    rw [integral_const_mul,
      integral_fun_norm_addHaar volume (f := radialTail R σ),
      finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul,
      setIntegral_Ioi_radialTail hp hR hσ]
    calc
      c * ((p : ℝ) * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) 1) *
          ((1 / 2) * gaussianClippedZ p R σ)))
        = ((p : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin p)) 1) *
            c * (1 / 2)) * gaussianClippedZ p R σ := by ring
      _ = (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p)⁻¹ *
            gaussianClippedZ p R σ := by
        rw [sphereArea_mul_gaussianPrefactor hp hσ]
      _ = gaussianClippedZ p R σ /
            (Real.Gamma ((p : ℝ) / 2) * 2 ^ ((p : ℝ) / 2) * σ ^ p) := by
        rw [mul_comm, ← div_eq_mul_inv]
  rw [hI1, hI2, gaussianBayesCapacity_def, add_comm]

/-- Closed-form continuous Bayes' capacity of the `L`-averaged DP-SGD Gaussian mechanism for
`0 < p`, `0 < L`, `0 ≤ R`, and `0 < σ`. -/
theorem continuousBayesCapacity_dpSgdGaussianMechanism {p L : ℕ} {R σ : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hR : 0 ≤ R) (hσ : 0 < σ) :
    continuousBayesCapacity volume (dpSgdGaussianMechanism p L R σ) =
      gaussianBayesCapacity p R (σ / L) := by
  have hσL : 0 < σ / L := by positivity
  exact continuousBayesCapacity_clippedGaussianMechanism hp hR hσL

private lemma aestronglyMeasurable_iSup_of_exists_gaussianDensity
    {X : Type*} {p : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (f : X → EuclideanSpace ℝ (Fin p) → ℝ)
    (hf : ∀ x, ∃ u : EuclideanSpace ℝ (Fin p),
      ∀ y, f x y = gaussianDensity p σ u y) :
    AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin p) ↦ ⨆ x : X, f x y)
      volume := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let S : Set (EuclideanSpace ℝ (Fin p)) :=
      {u | ∃ x : X, ∀ y, f x y = gaussianDensity p σ u y}
    have hSne : S.Nonempty := by
      obtain ⟨u₀, hu₀⟩ := hf x₀
      exact ⟨u₀, x₀, hu₀⟩
    let _ : Nonempty S := hSne.to_subtype
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense S
    have hDne : D.Nonempty := hDd.nonempty
    let D' : Set (EuclideanSpace ℝ (Fin p)) := Subtype.val '' D
    have hD'c : D'.Countable := hDc.image Subtype.val
    have hD'sub : D' ⊆ S := Subtype.coe_image_subset S D
    have heq :
        (fun y : EuclideanSpace ℝ (Fin p) ↦ ⨆ x : X, f x y) =
          fun y : EuclideanSpace ℝ (Fin p) ↦
            ⨆ u : D', gaussianDensity p σ u.1 y := by
      ext y
      let φ : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦ gaussianDensity p σ u y
      have hφ_cont : Continuous φ := by
        change Continuous fun u ↦
          (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) *
            Real.exp (-‖y - u‖ ^ 2 / (2 * σ ^ 2))
        fun_prop
      have hbddS : BddAbove (φ '' S) := by
        refine ⟨(2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2), ?_⟩
        rintro _ ⟨u, _, rfl⟩
        exact gaussianDensity_le_peak hσ u y
      have hD'ne : (φ '' D').Nonempty := by
        obtain ⟨⟨u, hu⟩, hmem⟩ := hDne
        exact ⟨φ u, ⟨u, ⟨⟨u, hu⟩, hmem, rfl⟩, rfl⟩⟩
      have hbddD' : BddAbove (φ '' D') := hbddS.mono (Set.image_mono hD'sub)
      have hrange : Set.range (fun x : X ↦ f x y) = φ '' S := by
        ext w
        simp only [Set.mem_range, Set.mem_image, S, φ]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, rfl⟩
          obtain ⟨u, hu⟩ := hf x
          exact ⟨u, ⟨x, hu⟩, (hu y).symm⟩
        · rintro ⟨u, ⟨x, hu⟩, rfl⟩
          exact ⟨x, hu y⟩
      have hsup : sSup (φ '' S) = sSup (φ '' D') := by
        refine le_antisymm ?_ (csSup_le_csSup hbddS hD'ne (Set.image_mono hD'sub))
        refine csSup_le (hSne.image φ) ?_
        rintro _ ⟨u, hu, rfl⟩
        have hmem_clos : (⟨u, hu⟩ : S) ∈ closure D := hDd.closure_eq ▸ Set.mem_univ _
        rw [mem_closure_iff_seq_limit] at hmem_clos
        obtain ⟨v, hvD, hv_lim⟩ := hmem_clos
        have hv_lim' :
            Filter.Tendsto (fun n ↦ (v n : EuclideanSpace ℝ (Fin p)))
              Filter.atTop (nhds u) :=
          continuous_subtype_val.continuousAt.tendsto.comp hv_lim
        have hφ_lim :
            Filter.Tendsto (fun n ↦ φ (v n)) Filter.atTop (nhds (φ u)) :=
          hφ_cont.continuousAt.tendsto.comp hv_lim'
        refine le_of_tendsto hφ_lim (Filter.Eventually.of_forall fun n ↦ ?_)
        exact le_csSup hbddD' ⟨v n, ⟨v n, hvD n, rfl⟩, rfl⟩
      rw [← sSup_range, hrange, hsup, sSup_image']
    rw [heq]
    let _ : Countable D' := hD'c.to_subtype
    refine Measurable.aestronglyMeasurable (Measurable.iSup fun u ↦ ?_)
    change Measurable fun y ↦
      (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) *
        Real.exp (-‖y - u.1‖ ^ 2 / (2 * σ ^ 2))
    fun_prop
  · have heq :
        (fun y : EuclideanSpace ℝ (Fin p) ↦ ⨆ x : X, f x y) = fun _ ↦ 0 := by
      ext y
      have hemp : Set.range (fun x : X ↦ f x y) = ∅ := by
        ext w
        simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        intro x
        exact (hX ⟨x⟩).elim
      rw [← sSup_range, hemp, Real.sSup_empty]
    rw [heq]
    exact aestronglyMeasurable_const

/-- If every input `x : X` maps under `f` to a `p`-dimensional isotropic Gaussian density of scale
`σ` centered at some vector `u` with `‖u‖ ≤ √R` (for `1 ≤ R`, so `√R ≤ R`), then the continuous
Bayes' capacity of `f` is at most `gaussianBayesCapacity p R σ`. -/
theorem continuousBayesCapacity_layerClipped_le {X : Type*} {p : ℕ} {R σ : ℝ}
    (hp : 0 < p) (hR : 1 ≤ R) (hσ : 0 < σ)
    (f : X → EuclideanSpace ℝ (Fin p) → ℝ)
    (hf : ∀ x, ∃ u : EuclideanSpace ℝ (Fin p),
      ‖u‖ ≤ Real.sqrt R ∧ ∀ y, f x y = gaussianDensity p σ u y) :
    continuousBayesCapacity volume f ≤ gaussianBayesCapacity p R σ := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hsqrtR : Real.sqrt R ≤ R := Real.sqrt_le_iff.mpr ⟨hR0, by nlinarith⟩
  rw [← continuousBayesCapacity_clippedGaussianMechanism hp hR0 hσ,
    continuousBayesCapacity_def, continuousBayesCapacity_def]
  have hf_meas :
      AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin p) ↦ ⨆ x : X, f x y)
        volume :=
    aestronglyMeasurable_iSup_of_exists_gaussianDensity hσ f fun x ↦ by
      obtain ⟨u, _, hu⟩ := hf x
      exact ⟨u, hu⟩
  have hg_int :
      Integrable
        (fun y : EuclideanSpace ℝ (Fin p) ↦ ⨆ z, clippedGaussianMechanism p R σ z y)
        volume :=
    integrable_iSup_clippedGaussianMechanism hp hR0 hσ
  have hle :
      ∀ y : EuclideanSpace ℝ (Fin p),
        (⨆ x : X, f x y) ≤ ⨆ z, clippedGaussianMechanism p R σ z y := by
    intro y
    have hg_nonneg : 0 ≤ ⨆ z, clippedGaussianMechanism p R σ z y := by
      refine le_trans ?_ (le_ciSup (bddAbove_range_clippedGaussianMechanism hσ y) 0)
      rw [clippedGaussianMechanism_apply, gaussianDensity_apply]
      positivity
    refine Real.iSup_le (fun x ↦ ?_) hg_nonneg
    obtain ⟨u, huR, huy⟩ := hf x
    have huR' : ‖u‖ ≤ R := huR.trans hsqrtR
    rw [huy, ← clipBall_eq_self huR', ← clippedGaussianMechanism_apply]
    exact le_ciSup (bddAbove_range_clippedGaussianMechanism hσ y) u
  have hf_int :
      Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ ⨆ x : X, f x y) volume := by
    refine Integrable.mono' hg_int hf_meas (Filter.Eventually.of_forall fun y ↦ ?_)
    have hf_nonneg : 0 ≤ ⨆ x : X, f x y := by
      refine Real.iSup_nonneg fun x ↦ ?_
      obtain ⟨u, _, huy⟩ := hf x
      rw [huy, gaussianDensity_apply]
      positivity
    rw [Real.norm_of_nonneg hf_nonneg]
    exact hle y
  exact MeasureTheory.integral_mono hf_int hg_int hle

/-! ### Explicit Counterexample Refuting the Printed Factor-2 Formula -/

private lemma gaussianClippedZ_one (R σ : ℝ) :
    gaussianClippedZ 1 R σ = Real.sqrt Real.pi * (Real.sqrt 2 * σ) := by
  rw [gaussianClippedZ_def, Finset.sum_range_one]
  norm_num [Real.Gamma_one_half_eq]

private lemma gamma_three_halves :
    Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2) * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]

/-- Exact evaluation of the continuous Bayes' capacity of the `1`-dimensional ball-clipped
Gaussian mechanism at `R = 1` and `σ = 1`. -/
theorem continuousBayesCapacity_clippedGaussianMechanism_one_one_one :
    continuousBayesCapacity volume (clippedGaussianMechanism 1 1 1) =
      1 + Real.sqrt (2 / Real.pi) := by
  rw [continuousBayesCapacity_clippedGaussianMechanism zero_lt_one zero_le_one zero_lt_one,
    gaussianBayesCapacity_def, gaussianClippedZ_one]
  simp only [Nat.cast_one]
  rw [gamma_three_halves]
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hterm1 :
      Real.sqrt Real.pi * (Real.sqrt 2 * 1) /
          (Real.Gamma ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) * (1 : ℝ) ^ 1) =
        1 := by
    rw [Real.Gamma_one_half_eq, h2]
    field_simp
  have hterm2 :
      (1 : ℝ) ^ 1 /
          ((1 / 2) * Real.sqrt Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 2) * (1 : ℝ) ^ 1) =
        Real.sqrt (2 / Real.pi) := by
    rw [h2, Real.sqrt_div zero_le_two]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp
    nlinarith [hsq]
  rw [hterm1, hterm2]

/-- Evaluation of the printed formula from `arXiv:2406.13569v1` at `(p, R, σ) = (1, 1, 1)`. -/
theorem printedGaussianBayesCapacity_one_one_one :
    printedGaussianBayesCapacity 1 1 1 = 2 + Real.sqrt (2 / Real.pi) := by
  rw [printedGaussianBayesCapacity_def, gaussianClippedZ_one]
  simp only [Nat.cast_one]
  rw [gamma_three_halves]
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hterm1 :
      2 / (Real.Gamma ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) * (1 : ℝ) ^ 1) *
          (Real.sqrt Real.pi * (Real.sqrt 2 * 1)) =
        2 := by
    rw [Real.Gamma_one_half_eq, h2]
    field_simp
  have hterm2 :
      (1 : ℝ) ^ 1 /
          ((1 / 2) * Real.sqrt Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 2) * (1 : ℝ) ^ 1) =
        Real.sqrt (2 / Real.pi) := by
    rw [h2, Real.sqrt_div zero_le_two]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp
    nlinarith [hsq]
  rw [hterm1, hterm2]

/-- Exact evaluation of the continuous Bayes' capacity of the `1`-dimensional ball-clipped
Gaussian mechanism at `R = 0` and `σ = 1`, where the mechanism collapses to a single standard
Gaussian density of total integral `1`. -/
theorem continuousBayesCapacity_clippedGaussianMechanism_one_zero_one :
    continuousBayesCapacity volume (clippedGaussianMechanism 1 0 1) = 1 := by
  rw [continuousBayesCapacity_clippedGaussianMechanism zero_lt_one le_rfl zero_lt_one,
    gaussianBayesCapacity_def, gaussianClippedZ_one]
  simp only [Nat.cast_one, pow_one, zero_pow one_ne_zero, zero_div, add_zero]
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  rw [Real.Gamma_one_half_eq, h2]
  field_simp

/-- Evaluation of the printed formula from `arXiv:2406.13569v1` at `(p, R, σ) = (1, 0, 1)`. -/
theorem printedGaussianBayesCapacity_one_zero_one :
    printedGaussianBayesCapacity 1 0 1 = 2 := by
  rw [printedGaussianBayesCapacity_def, gaussianClippedZ_one]
  simp only [Nat.cast_one, pow_one, zero_pow one_ne_zero, zero_div, add_zero]
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  rw [Real.Gamma_one_half_eq, h2]
  field_simp

/-- Explicit counterexample refuting the printed factor-`2` formula of `arXiv:2406.13569v1` at
`(p, R, σ) = (1, 1, 1)` (and `(1, 0, 1)`). -/
theorem not_printedGaussianBayesCapacity :
    continuousBayesCapacity volume (clippedGaussianMechanism 1 1 1) ≠
        printedGaussianBayesCapacity 1 1 1 ∧
      continuousBayesCapacity volume (clippedGaussianMechanism 1 1 1) < 2 ∧
      2 < printedGaussianBayesCapacity 1 1 1 ∧
      continuousBayesCapacity volume (clippedGaussianMechanism 1 0 1) ≠
        printedGaussianBayesCapacity 1 0 1 := by
  rw [continuousBayesCapacity_clippedGaussianMechanism_one_one_one,
    printedGaussianBayesCapacity_one_one_one,
    continuousBayesCapacity_clippedGaussianMechanism_one_zero_one,
    printedGaussianBayesCapacity_one_zero_one]
  have hlt1 : Real.sqrt (2 / Real.pi) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hpos : 0 < Real.sqrt (2 / Real.pi) :=
    Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)
  refine ⟨by linarith, by linarith, by linarith, by norm_num⟩

end Papers.arxiv_2406_13569

end
