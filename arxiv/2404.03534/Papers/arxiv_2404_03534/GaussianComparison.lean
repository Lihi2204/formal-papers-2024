module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Piotr Godlewski, "Some
   remarks on the Gram-Schmidt walk algorithm and consequences for Komlos conjecture",
   arXiv:2404.03534, https://arxiv.org/abs/2404.03534. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Discrepancy.Basic
public import PaperLib.Combinatorics.Discrepancy.GaussianSlab
public import Mathlib.Analysis.Matrix.MeasurableSpace

import PaperLib.Combinatorics.Discrepancy.SubgaussianBalancing
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.Basic

/-!
# Gaussian Perturbation Matrix Comparison and Shifted Slab Bounds

This module formalizes the Gaussian perturbation matrix measure, shifted Gaussian slab bounds,
pairwise two-dimensional Gaussian comparison inequalities, and sub-Gaussian quadratic-linear
exponential moment bounds from Sections 6, 7, and 8 of Bednorz and Godlewski (`arXiv:2404.03534v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_03534.gaussianMatrixMeasure`, `hasLaw_entry_gaussianMatrixMeasure`:
  Gaussian $d \times n$ perturbation matrix distribution with entry variance $\sigma^2 / d$.
* `Papers.arxiv_2404_03534.stdGaussianCubeProb`, `stdGaussianCubeProb_eq_pow`,
  `stdGaussianCubeProb_one_ge`, `stdGaussianCubeProb_pos`: standard Gaussian measure of $[-r, r]^d$.
* `Papers.arxiv_2404_03534.gaussianMatrixMeasure_norm_le_eq_prod`,
  `gaussianMatrixMeasure_norm_le_ge`, `gaussianMatrixMeasure_norm_le_le`: row factorization and
  shifted Gaussian slab lower and upper bounds.
* `Papers.arxiv_2404_03534.signAgreeCount`, `two_mul_signAgreeCount_sub_eq_dot`,
  `four_mul_signAgreeCount_mul_sub_eq`, `gaussianMatrixMeasure_row_pair_le`,
  `gaussianMatrixMeasure_pair_norm_le`, `gaussianMatrixMeasure_pair_norm_le_of_sum_sq_le`,
  `gaussianMatrixMeasure_pair_norm_le_of_two_mul_le`: sign-agreement identities and pairwise
  Gaussian slab comparison bounds.
* `Papers.arxiv_2404_03534.inv_sqrt_one_sub_sq_le_exp`, `inv_sqrt_one_sub_sq_pow_le_exp`,
  `integrable_exp_linear_add_sq_of_subgaussian_tail`,
  `integral_exp_linear_add_sq_le_of_subgaussian_tail`, `integral_exp_sq_le_of_subgaussian_tail`:
  inverse square-root exponential bound and sub-Gaussian exponential moment bounds.

## Source correspondence

* Section 2 (`main.tex:168–169`) and Section 5 (`main.tex:568–569, 607`): `gaussianMatrixMeasure`,
  `hasLaw_entry_gaussianMatrixMeasure`.
* Section 6 (`main.tex:598–741`, equations `(eq3.2)`, `(ineq3.1)`, `(ineq3.3)`):
  `signAgreeCount`, `two_mul_signAgreeCount_sub_eq_dot`, `four_mul_signAgreeCount_mul_sub_eq`,
  `signAgreeCount_pos_and_lt_of_abs_dot_lt`, `gaussianMatrixMeasure_row_pair_le`,
  `gaussianMatrixMeasure_pair_norm_le`, `gaussianMatrixMeasure_pair_norm_le_of_sum_sq_le`,
  `gaussianMatrixMeasure_pair_norm_le_of_two_mul_le`.
* Section 7 (`main.tex:748–784, 845–856`): `stdGaussianCubeProb`, `stdGaussianCubeProb_eq_pow`,
  `stdGaussianCubeProb_one_ge`, `stdGaussianCubeProb_pos`,
  `gaussianMatrixMeasure_norm_le_eq_prod`, `gaussianMatrixMeasure_norm_le_ge`,
  `gaussianMatrixMeasure_norm_le_le`.
* Section 8 (`main.tex:890–919, 945, 957, 987`): `inv_sqrt_one_sub_sq_le_exp`,
  `inv_sqrt_one_sub_sq_pow_le_exp`, `setIntegral_linear_mul_exp_quadratic_Ioi_le`,
  `integrable_exp_linear_add_sq_of_subgaussian_tail`,
  `integral_exp_linear_add_sq_le_of_subgaussian_tail`,
  `integral_exp_sq_le_of_subgaussian_tail`, `integrable_exp_sq_of_subgaussian_tail`.

## Formalization Notes

* In `main.tex:638` (`arXiv:2404.03534v1`), the denominator of the cross-term exponent contains a
  typographical extra factor $n$ ($4 \sigma^2 n k (n - k)$), which is immediately written in its
  exact form $4 \sigma^2 k (n - k)$ in `main.tex:659` and `668`; similarly `main.tex:643` writes a
  minus sign before a positive term that is negated in `668–670`. Both intermediate displays cancel
  cleanly and the resulting bounds `(ineq3.1)` and `(ineq3.3)` hold verbatim as proved below.
* In `main.tex:917` (`arXiv:2404.03534v1`), replacing the half-line Gaussian integral on
  $[0, \infty)$ after completing the square by the full-line integral on $\mathbb{R}$ is an upper
  bound ($\le$) rather than an equality ($=$) when $a > 0$; this upper bound suffices verbatim for
  all subsequent estimates in `main.tex:945`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2404_03534

/-! ### Section 1: Gaussian Perturbation Matrix Measure and Standard Hypercube Probability -/

section MatrixMeasureAndCube

private lemma measurable_smul_matrix_of (d n : ℕ) (c : ℝ) :
    Measurable fun G : Fin d → Fin n → ℝ ↦ c • Matrix.of G := by
  rw [Matrix.measurable_iff]; intro i j
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))

/-- Law of a $d \times n$ Gaussian perturbation matrix $R = (\sigma / \sqrt{d}) G$ whose entries are
independent centered normal random variables of variance $\sigma^2 / d$ when $d > 0$. -/
noncomputable def gaussianMatrixMeasure (d n : ℕ) (σ : ℝ) :
    Measure (Matrix (Fin d) (Fin n) ℝ) :=
  (Measure.pi fun _ : Fin d ↦ Discrepancy.gaussianPi (Fin n)).map
    fun G ↦ (σ / √(d : ℝ)) • Matrix.of G

/-- Explicit definitional formula for `gaussianMatrixMeasure`. -/
theorem gaussianMatrixMeasure_def (d n : ℕ) (σ : ℝ) :
    gaussianMatrixMeasure d n σ =
      (Measure.pi fun _ : Fin d ↦ Discrepancy.gaussianPi (Fin n)).map
        fun G ↦ (σ / √(d : ℝ)) • Matrix.of G :=
  rfl

/-- The Gaussian perturbation matrix law `gaussianMatrixMeasure d n σ` is a probability measure. -/
instance instIsProbabilityMeasureGaussianMatrixMeasure (d n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianMatrixMeasure d n σ) :=
  ⟨by rw [gaussianMatrixMeasure_def,
    Measure.map_apply (measurable_smul_matrix_of d n (σ / √(d : ℝ))) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- For $d > 0$, each entry $R_{i, j}$ under `gaussianMatrixMeasure d n σ` has centered Gaussian law
$\mathcal{N}(0, \sigma^2 / d)$. -/
theorem hasLaw_entry_gaussianMatrixMeasure {d n : ℕ} (hd : 0 < d) (σ : ℝ) (i : Fin d)
    (j : Fin n) :
    HasLaw (fun R : Matrix (Fin d) (Fin n) ℝ ↦ R i j)
      (gaussianReal 0 ⟨σ ^ 2 / d, by positivity⟩) (gaussianMatrixMeasure d n σ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hentry := (Discrepancy.measurePreserving_eval_gaussianPi j).comp
    (measurePreserving_eval (fun _ : Fin d ↦ Discrepancy.gaussianPi (Fin n)) i)
  have hlaw_G : HasLaw (fun G : Fin d → Fin n → ℝ ↦ G i j) (gaussianReal 0 1)
      (Measure.pi fun _ : Fin d ↦ Discrepancy.gaussianPi (Fin n)) :=
    ⟨hentry.measurable.aemeasurable, hentry.map_eq⟩
  refine ⟨Matrix.measurable_apply.aemeasurable, ?_⟩
  rw [gaussianMatrixMeasure_def,
    Measure.map_map Matrix.measurable_apply (measurable_smul_matrix_of d n (σ / √(d : ℝ)))]
  refine (gaussianReal_const_mul hlaw_G (σ / √(d : ℝ))).map_eq.trans ?_
  rw [mul_zero]; congr 1; apply NNReal.eq
  change (σ / √(d : ℝ)) ^ 2 * 1 = σ ^ 2 / d
  rw [mul_one, div_pow, Real.sq_sqrt hd_pos.le]

/-- Standard $d$-dimensional Gaussian measure $\gamma_d([-r, r]^d)$ of the symmetric hypercube of
half-width $r$. -/
noncomputable def stdGaussianCubeProb (d : ℕ) (r : ℝ) : ℝ :=
  (Discrepancy.gaussianPiFin d).real (Discrepancy.gaussianHypercube (Fin d) r)

/-- Explicit definitional formula for `stdGaussianCubeProb`. -/
theorem stdGaussianCubeProb_def (d : ℕ) (r : ℝ) :
    stdGaussianCubeProb d r =
      (Discrepancy.gaussianPiFin d).real (Discrepancy.gaussianHypercube (Fin d) r) :=
  rfl

/-- One-dimensional characterization $\gamma_1([-r, r]) = \mathcal{N}(0, 1)([-r, r])$. -/
theorem stdGaussianCubeProb_one_eq (r : ℝ) :
    stdGaussianCubeProb 1 r = (gaussianReal 0 1).real (Icc (-r) r) := by
  rw [stdGaussianCubeProb_def, Discrepancy.gaussianPi_real_gaussianHypercube_eq, Fintype.card_fin,
    pow_one]

/-- Exact coordinatewise factorization $\gamma_d(r K_d) = \gamma_1(r K_1)^d$. -/
theorem stdGaussianCubeProb_eq_pow (d : ℕ) (r : ℝ) :
    stdGaussianCubeProb d r = (stdGaussianCubeProb 1 r) ^ d := by
  rw [stdGaussianCubeProb_def, stdGaussianCubeProb_one_eq,
    Discrepancy.gaussianPi_real_gaussianHypercube_eq, Fintype.card_fin]

/-- Standard Gaussian hypercube probability is nonnegative. -/
theorem stdGaussianCubeProb_nonneg (d : ℕ) (r : ℝ) : 0 ≤ stdGaussianCubeProb d r :=
  measureReal_nonneg

/-- Monotonicity of `stdGaussianCubeProb` in the half-width $r$. -/
theorem stdGaussianCubeProb_mono (d : ℕ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    stdGaussianCubeProb d r₁ ≤ stdGaussianCubeProb d r₂ :=
  measureReal_mono (Discrepancy.gaussianHypercube_mono (Fin d) hr)

/-- One-dimensional Gaussian interval lower bound
$\sqrt{2 / \pi}\, r e^{-r^2 / 2} \le \gamma_1([-r, r])$ for $r \ge 0$. -/
theorem stdGaussianCubeProb_one_ge {r : ℝ} (hr : 0 ≤ r) :
    √(2 / Real.pi) * r * Real.exp (-(r ^ 2 / 2)) ≤ stdGaussianCubeProb 1 r := by
  rw [stdGaussianCubeProb_one_eq, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero (Icc (-r) r),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(r ^ 2 / 2)))
      (Icc (-r) r) volume := by
    rw [integrableOn_const_iff]; exact Or.inr isCompact_Icc.measure_lt_top
  have hle : ∫ _ in Icc (-r) r, (√(2 * Real.pi))⁻¹ * Real.exp (-(r ^ 2 / 2)) ≤
      ∫ x in Icc (-r) r, gaussianPDFReal 0 1 x := by
    refine setIntegral_mono_on hint_const (integrable_gaussianPDFReal 0 1).integrableOn
      measurableSet_Icc fun x hx ↦ ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hsq : x ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hr]; exact abs_le.mpr hx)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)] at hle
  have hsqrt : 2 * (√(2 * Real.pi))⁻¹ = √(2 / Real.pi) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have hrew : (r - -r) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(r ^ 2 / 2))) =
      √(2 / Real.pi) * r * Real.exp (-(r ^ 2 / 2)) := by
    calc
      (r - -r) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(r ^ 2 / 2)))
        = (2 * (√(2 * Real.pi))⁻¹) * r * Real.exp (-(r ^ 2 / 2)) := by ring
      _ = √(2 / Real.pi) * r * Real.exp (-(r ^ 2 / 2)) := by rw [hsqrt]
  exact hrew ▸ hle

/-- Strict positivity $\gamma_d(r K_d) > 0$ for every $d \in \mathbb{N}$ and $r > 0$. -/
theorem stdGaussianCubeProb_pos {d : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < stdGaussianCubeProb d r := by
  rw [stdGaussianCubeProb_eq_pow]
  exact pow_pos ((by positivity : 0 < √(2 / Real.pi) * r * Real.exp (-(r ^ 2 / 2))).trans_le
    (stdGaussianCubeProb_one_ge hr.le)) d

end MatrixMeasureAndCube

/-! ### Section 2: Partial Gaussian Sums and Single-Vector Shifted Slab Bounds -/

section SingleVectorSlabs

private lemma add_smul_matrix_mulVec_apply {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (c : ℝ) (G : Fin d → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin d) :
    ((M + c • Matrix.of G).mulVec x) i = c * (∑ j : Fin n, G i j * x j) + M.mulVec x i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, add_comm]

private lemma indepFun_finset_sum_gaussianPi {n : ℕ} {s₁ s₂ : Finset (Fin n)}
    (hdisj : Disjoint s₁ s₂) (w₁ w₂ : Fin n → ℝ) :
    IndepFun (fun g : Fin n → ℝ ↦ ∑ j ∈ s₁, g j * w₁ j)
      (fun g : Fin n → ℝ ↦ ∑ j ∈ s₂, g j * w₂ j) (Discrepancy.gaussianPi (Fin n)) := by
  have hind_pi : iIndepFun (fun (j : Fin n) (g : Fin n → ℝ) ↦ g j)
      (Discrepancy.gaussianPi (Fin n)) := by
    rw [Discrepancy.gaussianPi_def]; exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hind := hind_pi.indepFun_finset s₁ s₂ hdisj fun j ↦ measurable_pi_apply j
  let φ₁ : (s₁ → ℝ) → ℝ := fun f ↦ ∑ j : s₁, f j * w₁ j.1
  let φ₂ : (s₂ → ℝ) → ℝ := fun f ↦ ∑ j : s₂, f j * w₂ j.1
  have hcomp := hind.comp
    (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul measurable_const : Measurable φ₁)
    (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul measurable_const : Measurable φ₂)
  have heq₁ : φ₁ ∘ (fun (g : Fin n → ℝ) (j : s₁) ↦ g j) = fun g ↦ ∑ j ∈ s₁, g j * w₁ j :=
    funext fun g ↦ Finset.sum_coe_sort s₁ (fun j ↦ g j * w₁ j)
  have heq₂ : φ₂ ∘ (fun (g : Fin n → ℝ) (j : s₂) ↦ g j) = fun g ↦ ∑ j ∈ s₂, g j * w₂ j :=
    funext fun g ↦ Finset.sum_coe_sort s₂ (fun j ↦ g j * w₂ j)
  rwa [heq₁, heq₂] at hcomp

private lemma hasLaw_finset_sum_mul_gaussianPi {n : ℕ} (s : Finset (Fin n)) (w : Fin n → ℝ) :
    HasLaw (fun g : Fin n → ℝ ↦ ∑ j ∈ s, g j * w j)
      (gaussianReal 0 ⟨∑ j ∈ s, (w j) ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩)
      (Discrepancy.gaussianPi (Fin n)) := by
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨measurable_const.aemeasurable, ?_⟩
      have hmap : (Discrepancy.gaussianPi (Fin n)).map
          (fun g : Fin n → ℝ ↦ ∑ j ∈ (∅ : Finset (Fin n)), g j * w j) = Measure.dirac 0 := by simp
      rw [hmap, ← gaussianReal_zero_var 0]; congr 1
  | insert a s ha ih =>
      have heval : HasLaw (fun g : Fin n → ℝ ↦ g a) (gaussianReal 0 1)
          (Discrepancy.gaussianPi (Fin n)) :=
        ⟨(measurable_pi_apply a).aemeasurable,
          (Discrepancy.measurePreserving_eval_gaussianPi a).map_eq⟩
      have hhead : HasLaw (fun g : Fin n → ℝ ↦ g a * w a)
          (gaussianReal 0 ⟨(w a) ^ 2, sq_nonneg _⟩) (Discrepancy.gaussianPi (Fin n)) := by
        refine ⟨((measurable_pi_apply a).mul measurable_const).aemeasurable,
          (gaussianReal_mul_const heval (w a)).map_eq.trans ?_⟩
        rw [mul_zero]; congr 1; exact NNReal.eq (mul_one _)
      have hind : IndepFun (fun g : Fin n → ℝ ↦ g a * w a)
          (fun g : Fin n → ℝ ↦ ∑ j ∈ s, g j * w j) (Discrepancy.gaussianPi (Fin n)) := by
        simpa using indepFun_finset_sum_gaussianPi (Finset.disjoint_singleton_left.mpr ha) w w
      have hmap := gaussianReal_add_gaussianReal_of_indepFun hind hhead ih
      have hfun : ((fun g : Fin n → ℝ ↦ g a * w a) + fun g ↦ ∑ j ∈ s, g j * w j) =
          fun g : Fin n → ℝ ↦ ∑ j ∈ insert a s, g j * w j := by
        ext g; simp [Finset.sum_insert ha]
      rw [hfun, zero_add] at hmap
      refine ⟨(Finset.measurable_sum _ fun j _ ↦
        (measurable_pi_apply j).mul measurable_const).aemeasurable, hmap.trans ?_⟩
      congr 1; apply NNReal.eq
      change (w a) ^ 2 + ∑ j ∈ s, (w j) ^ 2 = ∑ j ∈ insert a s, (w j) ^ 2
      exact (Finset.sum_insert ha (f := fun j ↦ (w j) ^ 2)).symm

private lemma hasLaw_sign_dot_gaussianPi {n : ℕ} {x : Fin n → ℝ}
    (hx : Discrepancy.IsSignVector x) :
    HasLaw (fun g : Fin n → ℝ ↦ ∑ j : Fin n, g j * x j)
      (gaussianReal 0 n) (Discrepancy.gaussianPi (Fin n)) := by
  have h := hasLaw_finset_sum_mul_gaussianPi Finset.univ x
  refine ⟨h.aemeasurable, h.map_eq.trans ?_⟩
  congr 1; apply NNReal.eq; change ∑ j : Fin n, (x j) ^ 2 = (n : ℝ); simp [hx.sq_eq_one]

/-- Measurability of the single-row shifted slab event $\{R \mid |((M + R) x)_i| \le \varepsilon\}$.
-/
theorem measurableSet_abs_add_mulVec_apply_le {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (x : Fin n → ℝ) (i : Fin d) (ε : ℝ) :
    MeasurableSet {R : Matrix (Fin d) (Fin n) ℝ | |(M + R).mulVec x i| ≤ ε} := by
  refine measurableSet_le ?_ measurable_const
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply]
  exact continuous_abs.measurable.comp
    (Finset.measurable_sum _ fun _ _ ↦
      (measurable_const.add Matrix.measurable_apply).mul measurable_const)

/-- Measurability of the shifted supremum-norm slab event
$\{R \mid \lVert (M + R) x \rVert_\infty \le \varepsilon\}$. -/
theorem measurableSet_norm_add_mulVec_le {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (x : Fin n → ℝ) (ε : ℝ) :
    MeasurableSet {R : Matrix (Fin d) (Fin n) ℝ | ‖(M + R).mulVec x‖ ≤ ε} := by
  refine measurableSet_le (continuous_norm.measurable.comp (Measurable.of_eval fun i ↦ ?_))
    measurable_const
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply]
  exact Finset.measurable_sum _ fun _ _ ↦
    (measurable_const.add Matrix.measurable_apply).mul measurable_const

private lemma gaussianMatrixMeasure_real_eq_prod {d n : ℕ} {σ : ℝ}
    {E : Set (Matrix (Fin d) (Fin n) ℝ)} (hE : MeasurableSet E)
    {S : Fin d → Set (Fin n → ℝ)}
    (hpre : (fun G : Fin d → Fin n → ℝ ↦ (σ / √(d : ℝ)) • Matrix.of G) ⁻¹' E = univ.pi S) :
    (gaussianMatrixMeasure d n σ).real E =
      ∏ i : Fin d, (Discrepancy.gaussianPi (Fin n)).real (S i) := by
  rw [measureReal_def, gaussianMatrixMeasure_def,
    Measure.map_apply (measurable_smul_matrix_of d n (σ / √(d : ℝ))) hE, hpre,
    Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private lemma gaussianMatrixMeasure_eval_preimage {d n : ℕ} (σ : ℝ) (i : Fin d)
    {E : Set (Matrix (Fin d) (Fin n) ℝ)} (hE : MeasurableSet E)
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B)
    (hpre : (fun G : Fin d → Fin n → ℝ ↦ (σ / √(d : ℝ)) • Matrix.of G) ⁻¹' E =
      Function.eval i ⁻¹' B) :
    (gaussianMatrixMeasure d n σ).real E = (Discrepancy.gaussianPi (Fin n)).real B := by
  have hrow := measurePreserving_eval (fun _ : Fin d ↦ Discrepancy.gaussianPi (Fin n)) i
  rw [measureReal_def, gaussianMatrixMeasure_def,
    Measure.map_apply (measurable_smul_matrix_of d n (σ / √(d : ℝ))) hE,
    hpre, hrow.measure_preimage hB.nullMeasurableSet, ← measureReal_def]

private lemma gaussianMatrixMeasure_row_single_eq {d n : ℕ} {σ ε : ℝ}
    (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ} (hx : Discrepancy.IsSignVector x)
    (i : Fin d) :
    (gaussianMatrixMeasure d n σ).real {R | |(M + R).mulVec x i| ≤ ε} =
      (gaussianReal 0 1).real {g | |σ / √(d : ℝ) * √(n : ℝ) * g + M.mulVec x i| ≤ ε} := by
  let c : ℝ := σ / √(d : ℝ)
  let A : Set ℝ := {z : ℝ | |c * z + M.mulVec x i| ≤ ε}
  have hA : MeasurableSet A :=
    measurableSet_le (by fun_prop : Measurable fun z : ℝ ↦ |c * z + M.mulVec x i|) measurable_const
  have hm_dot : Measurable fun g : Fin n → ℝ ↦ ∑ j : Fin n, g j * x j :=
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul measurable_const
  have hpre : (fun G : Fin d → Fin n → ℝ ↦ c • Matrix.of G) ⁻¹'
      {R : Matrix (Fin d) (Fin n) ℝ | |(M + R).mulVec x i| ≤ ε} =
      Function.eval i ⁻¹' ((fun g : Fin n → ℝ ↦ ∑ j : Fin n, g j * x j) ⁻¹' A) := by
    ext G; simp only [mem_preimage, mem_ofPred_eq, Function.eval, A, add_smul_matrix_mulVec_apply]
  rw [gaussianMatrixMeasure_eval_preimage σ i (measurableSet_abs_add_mulVec_apply_le M x i ε)
    (hA.preimage hm_dot) hpre]
  have hmap_sqrt : (gaussianReal 0 1).map (fun g : ℝ ↦ √(n : ℝ) * g) = gaussianReal 0 n := by
    rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply NNReal.eq
    change (√(n : ℝ)) ^ 2 * 1 = (n : ℝ); rw [mul_one, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [measureReal_def, ← Measure.map_apply hm_dot hA, (hasLaw_sign_dot_gaussianPi hx).map_eq,
    ← hmap_sqrt, Measure.map_apply (by fun_prop : Measurable fun g : ℝ ↦ √(n : ℝ) * g) hA,
    ← measureReal_def]
  congr 1; ext g; simp [A, c, mul_assoc]

/-- Exact coordinatewise factorization of the shifted supremum-norm slab probability for a sign
vector $x \in \{\pm 1\}^n$. -/
theorem gaussianMatrixMeasure_norm_le_eq_prod {d n : ℕ} {σ ε : ℝ} (hε : 0 ≤ ε)
    (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ} (hx : Discrepancy.IsSignVector x) :
    (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec x‖ ≤ ε} =
      ∏ i : Fin d,
        (gaussianReal 0 1).real {g | |σ / √(d : ℝ) * √(n : ℝ) * g + M.mulVec x i| ≤ ε} := by
  let c : ℝ := σ / √(d : ℝ)
  let S : Fin d → Set (Fin n → ℝ) :=
    fun i ↦ {g : Fin n → ℝ | |c * (∑ j : Fin n, g j * x j) + M.mulVec x i| ≤ ε}
  have hS : ∀ i, MeasurableSet (S i) := fun i ↦
    measurableSet_le (continuous_abs.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        (measurable_pi_apply j).mul measurable_const)).add measurable_const)) measurable_const
  have hpre : (fun G : Fin d → Fin n → ℝ ↦ c • Matrix.of G) ⁻¹'
      {R : Matrix (Fin d) (Fin n) ℝ | ‖(M + R).mulVec x‖ ≤ ε} = univ.pi S := by
    ext G; simp only [mem_preimage, mem_ofPred_eq, pi_norm_le_iff_of_nonneg hε, Real.norm_eq_abs,
      mem_univ_pi, S, add_smul_matrix_mulVec_apply]
  rw [gaussianMatrixMeasure_real_eq_prod (measurableSet_norm_add_mulVec_le M x ε) hpre]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← gaussianMatrixMeasure_row_single_eq (σ := σ) (ε := ε) M hx i]; symm
  refine gaussianMatrixMeasure_eval_preimage σ i (measurableSet_abs_add_mulVec_apply_le M x i ε)
    (hS i) ?_
  ext G; simp only [mem_preimage, mem_ofPred_eq, Function.eval, S, c, add_smul_matrix_mulVec_apply]

private lemma gaussianReal_abs_mul_add_eq_sub (s m ε : ℝ) :
    (gaussianReal 0 1).real {g : ℝ | |s * g + m| ≤ ε} =
      (gaussianReal 0 1).real {g : ℝ | |s * g - m| ≤ ε} := by
  have hmeas : MeasurableSet {g : ℝ | |s * g - m| ≤ ε} :=
    measurableSet_le (by fun_prop : Measurable fun g : ℝ ↦ |s * g - m|) measurable_const
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  rw [measureReal_def, measureReal_def]; congr 1
  conv_rhs => rw [← hmap, Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ -x) hmeas]
  congr 1; ext g; simp only [mem_ofPred_eq, mem_preimage]
  rw [← abs_neg (s * (-g) - m)]; ring_nf

/-- Symmetry variant of `gaussianMatrixMeasure_norm_le_eq_prod` with $-\langle M_i, x \rangle$. -/
theorem gaussianMatrixMeasure_norm_le_eq_prod_sub {d n : ℕ} {σ ε : ℝ} (hε : 0 ≤ ε)
    (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ} (hx : Discrepancy.IsSignVector x) :
    (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec x‖ ≤ ε} =
      ∏ i : Fin d,
        (gaussianReal 0 1).real {g | |σ / √(d : ℝ) * √(n : ℝ) * g - M.mulVec x i| ≤ ε} := by
  rw [gaussianMatrixMeasure_norm_le_eq_prod hε M hx]
  exact Finset.prod_congr rfl fun i _ ↦ gaussianReal_abs_mul_add_eq_sub _ _ _

private lemma cosh_le_exp_sq_div_two (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  have h := Discrepancy.hasSubgaussianMGF_id_rademacherMeasure.mgf_le t
  rw [ProbabilityTheory.mgf, TauCeti.Probability.integral_rademacherMeasure] at h
  simp only [id_eq, smul_eq_mul, mul_neg_one, mul_one, NNReal.coe_one, one_mul] at h
  rw [Real.cosh_eq]; linarith

private lemma gaussianReal_abs_add_le_eq_integral (r a : ℝ) :
    (gaussianReal 0 1).real {g : ℝ | |g + a| ≤ r} =
      ∫ u in Icc (-r) r, gaussianPDFReal a 1 u := by
  have hpre : {g : ℝ | |g + a| ≤ r} = (fun g : ℝ ↦ g + a) ⁻¹' Icc (-r) r := by
    ext g; simp only [mem_ofPred_eq, mem_preimage, mem_Icc, abs_le]
  have hmap : (gaussianReal 0 1).map (fun g : ℝ ↦ g + a) = gaussianReal a 1 := by
    simpa using gaussianReal_map_add_const (μ := 0) (v := 1) a
  rw [hpre, measureReal_def,
    ← Measure.map_apply (by fun_prop : Measurable fun g : ℝ ↦ g + a) measurableSet_Icc,
    hmap, gaussianReal_apply_eq_integral a one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
      gaussianPDFReal_nonneg a 1 x)]

private lemma gaussianReal_abs_add_le_eq_cosh {r : ℝ} (a : ℝ) :
    (gaussianReal 0 1).real {g : ℝ | |g + a| ≤ r} =
      Real.exp (-(a ^ 2 / 2)) *
        ∫ u in Icc (-r) r, gaussianPDFReal 0 1 u * Real.cosh (u * a) := by
  have hplus := gaussianReal_abs_add_le_eq_integral r a
  have hminus : (gaussianReal 0 1).real {g : ℝ | |g + a| ≤ r} =
      ∫ u in Icc (-r) r, gaussianPDFReal (-a) 1 u := by
    have hsymm := gaussianReal_abs_mul_add_eq_sub 1 a r
    simp only [one_mul, sub_eq_add_neg] at hsymm
    exact hsymm.trans (gaussianReal_abs_add_le_eq_integral r (-a))
  have havg : (gaussianReal 0 1).real {g : ℝ | |g + a| ≤ r} =
      (1 / 2 : ℝ) * ((∫ u in Icc (-r) r, gaussianPDFReal a 1 u) +
        ∫ u in Icc (-r) r, gaussianPDFReal (-a) 1 u) := by linarith
  rw [havg, ← integral_add (integrable_gaussianPDFReal a 1).integrableOn
    (integrable_gaussianPDFReal (-a) 1).integrableOn, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one a 1 u,
    TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one (-a) 1 u]
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, sub_neg_eq_add,
    TauCeti.Probability.gaussianPDFReal_zero_one, Real.cosh_eq]
  have he1 : -((u - a) ^ 2 / 2) = -(a ^ 2 / 2) + -(u ^ 2 / 2) + u * a := by ring
  have he2 : -((u + a) ^ 2 / 2) = -(a ^ 2 / 2) + -(u ^ 2 / 2) + -(u * a) := by ring
  rw [he1, he2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]; ring

private lemma integrableOn_gaussianPDFReal_mul_cosh (r a : ℝ) :
    IntegrableOn (fun u ↦ gaussianPDFReal 0 1 u * Real.cosh (u * a)) (Icc (-r) r) volume := by
  have hcont : Continuous fun u : ℝ ↦ gaussianPDFReal 0 1 u * Real.cosh (u * a) := by
    simp only [TauCeti.Probability.gaussianPDFReal_zero_one]; fun_prop
  exact hcont.continuousOn.integrableOn_compact isCompact_Icc

private lemma gaussianReal_abs_add_le_ge {r : ℝ} (a : ℝ) :
    Real.exp (-(a ^ 2 / 2)) * stdGaussianCubeProb 1 r ≤
      (gaussianReal 0 1).real {g : ℝ | |g + a| ≤ r} := by
  rw [gaussianReal_abs_add_le_eq_cosh a, stdGaussianCubeProb_one_eq, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  exact setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (integrableOn_gaussianPDFReal_mul_cosh r a) measurableSet_Icc fun u _ ↦
    le_mul_of_one_le_right (gaussianPDFReal_nonneg 0 1 u) (one_le_cosh (u * a))

private lemma gaussianReal_abs_add_le_le {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    (gaussianReal 0 1).real {g : ℝ | |g + a| ≤ r} ≤
      Real.exp ((r ^ 2 - 1) * a ^ 2 / 2) * stdGaussianCubeProb 1 r := by
  rw [gaussianReal_abs_add_le_eq_cosh a, stdGaussianCubeProb_one_eq, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]
  have hmono : ∫ u in Icc (-r) r, gaussianPDFReal 0 1 u * Real.cosh (u * a) ≤
      (∫ u in Icc (-r) r, gaussianPDFReal 0 1 u) * Real.exp ((r * a) ^ 2 / 2) := by
    rw [← integral_mul_const]
    refine setIntegral_mono_on (integrableOn_gaussianPDFReal_mul_cosh r a)
      ((integrable_gaussianPDFReal 0 1).integrableOn.mul_const _) measurableSet_Icc fun u hu ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg 0 1 u)
    have habs : |u * a| ≤ |r * a| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr hu) (abs_nonneg a)
    exact (cosh_le_cosh.mpr habs).trans (cosh_le_exp_sq_div_two (r * a))
  calc
    Real.exp (-(a ^ 2 / 2)) * ∫ u in Icc (-r) r, gaussianPDFReal 0 1 u * Real.cosh (u * a)
      ≤ Real.exp (-(a ^ 2 / 2)) *
          ((∫ u in Icc (-r) r, gaussianPDFReal 0 1 u) * Real.exp ((r * a) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg _)
    _ = (Real.exp (-(a ^ 2 / 2)) * Real.exp ((r * a) ^ 2 / 2)) *
          ∫ u in Icc (-r) r, gaussianPDFReal 0 1 u := by ring
    _ = Real.exp ((r ^ 2 - 1) * a ^ 2 / 2) * ∫ u in Icc (-r) r, gaussianPDFReal 0 1 u := by
        rw [← Real.exp_add]; congr 2; ring

/-- Shifted Gaussian slab lower bound for a sign vector $x \in \{\pm 1\}^n$:
$\exp(-d \lVert M x \rVert_2^2 / (2 \sigma^2 n))
\gamma_d((\sqrt{d}\,\varepsilon / (\sqrt{n}\,\sigma)) K_d)
\le \mathbb{P}_R(\lVert (M + R) x \rVert_\infty \le \varepsilon)$. -/
theorem gaussianMatrixMeasure_norm_le_ge {d n : ℕ} {σ ε : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : Discrepancy.IsSignVector x) :
    Real.exp (-(d * ∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n)) *
        stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)) ≤
      (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec x‖ ≤ ε} := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let s : ℝ := σ / √(d : ℝ) * √(n : ℝ)
  have hs : 0 < s := by positivity
  let r : ℝ := √(d : ℝ) * ε / (√(n : ℝ) * σ)
  have hr_eq : ε / s = r := by dsimp [s, r]; field_simp
  rw [gaussianMatrixMeasure_norm_le_eq_prod hε M hx, stdGaussianCubeProb_eq_pow]
  have hprod : ∏ i : Fin d,
        (Real.exp (-((M.mulVec x i / s) ^ 2 / 2)) * stdGaussianCubeProb 1 r) ≤
      ∏ i : Fin d, (gaussianReal 0 1).real {g | |s * g + M.mulVec x i| ≤ ε} := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _)
      (stdGaussianCubeProb_nonneg 1 r)) fun i _ ↦ ?_
    have hset : {g : ℝ | |s * g + M.mulVec x i| ≤ ε} =
        {g : ℝ | |g + M.mulVec x i / s| ≤ r} := by
      ext g; simp only [mem_ofPred_eq]
      have hmul : s * g + M.mulVec x i = s * (g + M.mulVec x i / s) := by field_simp
      rw [hmul, abs_mul, abs_of_pos hs, ← le_div_iff₀' hs, hr_eq]
    rw [hset]; exact gaussianReal_abs_add_le_ge (M.mulVec x i / s)
  refine le_trans (le_of_eq ?_) hprod
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  have hs_sq : s ^ 2 = σ ^ 2 * n / d := by
    dsimp [s]; rw [mul_pow, div_pow, Real.sq_sqrt hdR.le, Real.sq_sqrt hnR.le]; ring
  calc
    -(d * ∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n)
      = ∑ i : Fin d, -((M.mulVec x i) ^ 2 * d / (2 * σ ^ 2 * n)) := by
          rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]; ring
    _ = ∑ i : Fin d, -((M.mulVec x i / s) ^ 2 / 2) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [div_pow, hs_sq]; field_simp

/-- Shifted Gaussian slab upper bound for a sign vector $x \in \{\pm 1\}^n$:
$\mathbb{P}_R(\lVert (M + R) x \rVert_\infty \le \varepsilon) \le
\exp((d \varepsilon^2 / (\sigma^2 n) - 1) d \lVert M x \rVert_2^2 / (2 \sigma^2 n))
\gamma_d((\sqrt{d}\,\varepsilon / (\sqrt{n}\,\sigma)) K_d)$. -/
theorem gaussianMatrixMeasure_norm_le_le {d n : ℕ} {σ ε : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (M : Matrix (Fin d) (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : Discrepancy.IsSignVector x) :
    (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec x‖ ≤ ε} ≤
      Real.exp ((d * ε ^ 2 / (σ ^ 2 * n) - 1) *
          (d * ∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n)) *
        stdGaussianCubeProb d (√(d : ℝ) * ε / (√(n : ℝ) * σ)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let s : ℝ := σ / √(d : ℝ) * √(n : ℝ)
  have hs : 0 < s := by positivity
  let r : ℝ := √(d : ℝ) * ε / (√(n : ℝ) * σ)
  have hr : 0 ≤ r := by positivity
  have hr_eq : ε / s = r := by dsimp [s, r]; field_simp
  rw [gaussianMatrixMeasure_norm_le_eq_prod hε M hx, stdGaussianCubeProb_eq_pow]
  have hprod : ∏ i : Fin d, (gaussianReal 0 1).real {g | |s * g + M.mulVec x i| ≤ ε} ≤
      ∏ i : Fin d,
        (Real.exp ((r ^ 2 - 1) * (M.mulVec x i / s) ^ 2 / 2) * stdGaussianCubeProb 1 r) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun i _ ↦ ?_
    have hset : {g : ℝ | |s * g + M.mulVec x i| ≤ ε} =
        {g : ℝ | |g + M.mulVec x i / s| ≤ r} := by
      ext g; simp only [mem_ofPred_eq]
      have hmul : s * g + M.mulVec x i = s * (g + M.mulVec x i / s) := by field_simp
      rw [hmul, abs_mul, abs_of_pos hs, ← le_div_iff₀' hs, hr_eq]
    rw [hset]; exact gaussianReal_abs_add_le_le hr (M.mulVec x i / s)
  refine hprod.trans (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  have hs_sq : s ^ 2 = σ ^ 2 * n / d := by
    dsimp [s]; rw [mul_pow, div_pow, Real.sq_sqrt hdR.le, Real.sq_sqrt hnR.le]; ring
  have hr_sq : r ^ 2 = d * ε ^ 2 / (σ ^ 2 * n) := by
    dsimp [r]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hdR.le, Real.sq_sqrt hnR.le]; ring
  calc
    ∑ i : Fin d, (r ^ 2 - 1) * (M.mulVec x i / s) ^ 2 / 2
      = ∑ i : Fin d, (d * ε ^ 2 / (σ ^ 2 * n) - 1) *
          ((M.mulVec x i) ^ 2 * d / (2 * σ ^ 2 * n)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hr_sq, div_pow, hs_sq]; field_simp
    _ = (d * ε ^ 2 / (σ ^ 2 * n) - 1) *
          (d * ∑ i : Fin d, (M.mulVec x i) ^ 2) / (2 * σ ^ 2 * n) := by
          rw [← Finset.mul_sum]; simp only [← Finset.sum_div, ← Finset.sum_mul]; ring

end SingleVectorSlabs

/-! ### Section 3: Pairwise Sign-Agreement Identities and Joint Gaussian Comparison -/

section PairwiseComparison

/-- Number of coordinates $j \in \mathrm{Fin}\,n$ at which $x_j = y_j$. -/
noncomputable def signAgreeCount {n : ℕ} (x y : Fin n → ℝ) : ℕ :=
  @Finset.card _ (@Finset.filter _ (fun j ↦ x j = y j) (fun _ ↦ Classical.propDecidable _)
    Finset.univ)

/-- Explicit definitional formula for `signAgreeCount`. -/
theorem signAgreeCount_def {n : ℕ} (x y : Fin n → ℝ) [DecidablePred fun j ↦ x j = y j] :
    signAgreeCount x y = (Finset.univ.filter fun j ↦ x j = y j).card := by
  unfold signAgreeCount; congr 1
  exact Finset.filter_congr_decidable Finset.univ (fun j ↦ x j = y j) _

/-- Symmetry of `signAgreeCount`. -/
theorem signAgreeCount_comm {n : ℕ} (x y : Fin n → ℝ) :
    signAgreeCount x y = signAgreeCount y x := by
  classical simp only [signAgreeCount_def, eq_comm]

/-- Upper bound `signAgreeCount x y ≤ n`. -/
theorem signAgreeCount_le {n : ℕ} (x y : Fin n → ℝ) : signAgreeCount x y ≤ n := by
  classical rw [signAgreeCount_def]
  simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin n ↦ x j = y j)

/-- For sign vectors $x, y \in \{\pm 1\}^n$, $2 k - n = \sum_{j = 1}^n x_j y_j$ where
$k = \mathrm{signAgreeCount}\,x\,y$. -/
theorem two_mul_signAgreeCount_sub_eq_dot {n : ℕ} {x y : Fin n → ℝ}
    (hx : Discrepancy.IsSignVector x) (hy : Discrepancy.IsSignVector y) :
    2 * (signAgreeCount x y : ℝ) - n = ∑ j : Fin n, x j * y j := by
  classical
  let s₁ := Finset.univ.filter fun j : Fin n ↦ x j = y j
  let s₂ := Finset.univ.filter fun j : Fin n ↦ ¬ x j = y j
  have hcard : s₁.card + s₂.card = n := by
    simpa [s₁, s₂] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun j : Fin n ↦ x j = y j)
  have hsum : ∑ j : Fin n, x j * y j = (∑ j ∈ s₁, x j * y j) + ∑ j ∈ s₂, x j * y j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ x j = y j) _).symm
  have hs₁ : ∑ j ∈ s₁, x j * y j = (s₁.card : ℝ) := by
    calc
      ∑ j ∈ s₁, x j * y j = ∑ _ ∈ s₁, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [← (Finset.mem_filter.mp hj).2, ← sq, hx.sq_eq_one j]
      _ = (s₁.card : ℝ) := by simp
  have hs₂ : ∑ j ∈ s₂, x j * y j = -(s₂.card : ℝ) := by
    calc
      ∑ j ∈ s₂, x j * y j = ∑ _ ∈ s₂, (-1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hxy : x j ≠ y j := (Finset.mem_filter.mp hj).2
          rcases hx j with hxj | hxj <;> rcases hy j with hyj | hyj
          · exact absurd (hxj.trans hyj.symm) hxy
          · simp [hxj, hyj]
          · simp [hxj, hyj]
          · exact absurd (hxj.trans hyj.symm) hxy
      _ = -(s₂.card : ℝ) := by simp
  have hcardR : (s₁.card : ℝ) + (s₂.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard
  rw [hsum, hs₁, hs₂, signAgreeCount_def]
  change 2 * (s₁.card : ℝ) - (n : ℝ) = (s₁.card : ℝ) + -(s₂.card : ℝ)
  linarith

/-- For sign vectors $x, y \in \{\pm 1\}^n$, $4 k (n - k) = n^2 - (\sum_j x_j y_j)^2$. -/
theorem four_mul_signAgreeCount_mul_sub_eq {n : ℕ} {x y : Fin n → ℝ}
    (hx : Discrepancy.IsSignVector x) (hy : Discrepancy.IsSignVector y) :
    4 * (signAgreeCount x y : ℝ) * (n - signAgreeCount x y) =
      (n : ℝ) ^ 2 - (∑ j : Fin n, x j * y j) ^ 2 := by
  rw [← two_mul_signAgreeCount_sub_eq_dot hx hy]; ring

/-- If $|\sum_j x_j y_j| < n$ for sign vectors $x, y \in \{\pm 1\}^n$, then
$0 < \mathrm{signAgreeCount}\,x\,y < n$. -/
theorem signAgreeCount_pos_and_lt_of_abs_dot_lt {n : ℕ} {x y : Fin n → ℝ}
    (hx : Discrepancy.IsSignVector x) (hy : Discrepancy.IsSignVector y)
    (hdot : |∑ j : Fin n, x j * y j| < n) :
    0 < signAgreeCount x y ∧ signAgreeCount x y < n := by
  rw [← two_mul_signAgreeCount_sub_eq_dot hx hy, abs_lt] at hdot
  exact ⟨Nat.cast_pos.mp (by linarith : (0 : ℝ) < signAgreeCount x y),
    Nat.cast_lt.mp (by linarith : (signAgreeCount x y : ℝ) < n)⟩

/-- Measurability of the joint shifted supremum-norm slab event
$\{R \mid \lVert (M + R) x \rVert_\infty \le \varepsilon \wedge
\lVert (M + R) y \rVert_\infty \le \varepsilon\}$. -/
theorem measurableSet_pair_norm_add_mulVec_le {d n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ)
    (x y : Fin n → ℝ) (ε : ℝ) :
    MeasurableSet {R : Matrix (Fin d) (Fin n) ℝ |
      ‖(M + R).mulVec x‖ ≤ ε ∧ ‖(M + R).mulVec y‖ ≤ ε} :=
  (measurableSet_norm_add_mulVec_le M x ε).inter (measurableSet_norm_add_mulVec_le M y ε)

private lemma lintegral_lintegral_add_sub (Φ : ℝ → ℝ → ℝ≥0∞)
    (hΦ : Measurable (Function.uncurry Φ)) :
    (∫⁻ a : ℝ, ∫⁻ b : ℝ, Φ (a + b) (a - b)) =
      ENNReal.ofReal (1 / 2) * ∫⁻ w₁ : ℝ, ∫⁻ w₂ : ℝ, Φ w₁ w₂ := by
  have h1 : ∀ a : ℝ, (∫⁻ b : ℝ, Φ (a + b) (a - b)) = ∫⁻ w₂ : ℝ, Φ (2 * a - w₂) w₂ := fun a ↦ by
    refine (lintegral_congr fun b ↦ ?_).trans
      (lintegral_sub_left_eq_self (μ := (volume : Measure ℝ)) (fun w₂ ↦ Φ (2 * a - w₂) w₂) a)
    congr 1; ring
  simp_rw [h1]
  have hm_swap1 : Measurable (Function.uncurry fun (a : ℝ) (w₂ : ℝ) ↦ Φ (2 * a - w₂) w₂) := by
    change Measurable (Function.uncurry Φ ∘ fun p : ℝ × ℝ ↦ (2 * p.1 - p.2, p.2))
    exact hΦ.comp (((measurable_const.mul measurable_fst).sub measurable_snd).prodMk measurable_snd)
  rw [lintegral_lintegral_swap hm_swap1.aemeasurable]
  have h2 : ∀ w₂ : ℝ,
      (∫⁻ a : ℝ, Φ (2 * a - w₂) w₂) = ENNReal.ofReal (1 / 2) * ∫⁻ w₁ : ℝ, Φ w₁ w₂ := fun w₂ ↦ by
    have hshift := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun a : ℝ ↦ Φ (2 * a - w₂) w₂) (w₂ / 2)
    have hsimp : (∫⁻ a : ℝ, Φ (2 * (a + w₂ / 2) - w₂) w₂) = ∫⁻ a : ℝ, Φ ((2 : ℝ) • a) w₂ :=
      lintegral_congr fun a ↦ by simp only [smul_eq_mul]; congr 1; ring
    rw [← hshift, hsimp]
    have hm_w₁ : Measurable fun w₁ : ℝ ↦ Φ w₁ w₂ := by
      change Measurable (Function.uncurry Φ ∘ fun w₁ : ℝ ↦ (w₁, w₂))
      exact hΦ.comp (measurable_id.prodMk measurable_const)
    rw [← lintegral_map hm_w₁ (by fun_prop : Measurable fun a : ℝ ↦ (2 : ℝ) • a),
      Measure.map_addHaar_smul volume (two_ne_zero : (2 : ℝ) ≠ 0),
      Module.finrank_self, pow_one, lintegral_smul_measure, smul_eq_mul]
    congr 2; norm_num
  simp_rw [h2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
  have hm_swap2 : Measurable (Function.uncurry fun w₂ w₁ : ℝ ↦ Φ w₁ w₂) := by
    change Measurable (Function.uncurry Φ ∘ Prod.swap)
    exact hΦ.comp measurable_swap
  exact lintegral_lintegral_swap hm_swap2.aemeasurable

private lemma section6_exponent_le {d k n : ℝ} {σ : ℝ} (hd : 0 < d) (hσ : 0 < σ)
    (hk : 0 < k) (hkn : k < n) (Δ₁ Δ₂ : ℝ) :
    -(d / (8 * σ ^ 2 * k)) * (Δ₁ + Δ₂) ^ 2 -
        d / (8 * σ ^ 2 * (n - k)) * (Δ₁ - Δ₂) ^ 2 ≤
      -(d / (2 * σ ^ 2 * n)) * (Δ₁ ^ 2 + Δ₂ ^ 2) +
        d * (2 * k - n) / (2 * σ ^ 2 * n * max k (n - k)) * (Δ₁ * Δ₂) := by
  have hnk : 0 < n - k := sub_pos.mpr hkn
  have hn : 0 < n := hk.trans hkn
  rcases le_total (n - k) k with hmax | hmax
  · rw [max_eq_left hmax]
    have hdiff :
        (-(d / (2 * σ ^ 2 * n)) * (Δ₁ ^ 2 + Δ₂ ^ 2) +
          d * (2 * k - n) / (2 * σ ^ 2 * n * k) * (Δ₁ * Δ₂)) -
        (-(d / (8 * σ ^ 2 * k)) * (Δ₁ + Δ₂) ^ 2 -
          d / (8 * σ ^ 2 * (n - k)) * (Δ₁ - Δ₂) ^ 2) =
        d * (2 * k - n) ^ 2 * (Δ₁ - Δ₂) ^ 2 / (8 * σ ^ 2 * n * k * (n - k)) := by field_simp; ring
    linarith [show 0 ≤ d * (2 * k - n) ^ 2 * (Δ₁ - Δ₂) ^ 2 / (8 * σ ^ 2 * n * k * (n - k)) by
      positivity]
  · rw [max_eq_right hmax]
    have hdiff :
        (-(d / (2 * σ ^ 2 * n)) * (Δ₁ ^ 2 + Δ₂ ^ 2) +
          d * (2 * k - n) / (2 * σ ^ 2 * n * (n - k)) * (Δ₁ * Δ₂)) -
        (-(d / (8 * σ ^ 2 * k)) * (Δ₁ + Δ₂) ^ 2 -
          d / (8 * σ ^ 2 * (n - k)) * (Δ₁ - Δ₂) ^ 2) =
        d * (2 * k - n) ^ 2 * (Δ₁ + Δ₂) ^ 2 / (8 * σ ^ 2 * n * k * (n - k)) := by field_simp; ring
    linarith [show 0 ≤ d * (2 * k - n) ^ 2 * (Δ₁ + Δ₂) ^ 2 / (8 * σ ^ 2 * n * k * (n - k)) by
      positivity]

private lemma two_dim_gaussian_slab_comparison {d k n : ℝ} {σ ε : ℝ}
    (hd : 0 < d) (hσ : 0 < σ) (hε : 0 ≤ ε) (hk : 0 < k) (hkn : k < n) (m₁ m₂ : ℝ) :
    let v₁ : ℝ≥0 := ⟨σ ^ 2 * k / d, by positivity⟩
    let v₂ : ℝ≥0 := ⟨σ ^ 2 * (n - k) / d, by have : 0 < n - k := sub_pos.mpr hkn; positivity⟩
    let v₀ : ℝ≥0 := ⟨σ ^ 2 * n / d, by have : 0 < n := hk.trans hkn; positivity⟩
    let α : ℝ := d * (2 * k - n) / (2 * σ ^ 2 * n * max k (n - k))
    ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).real
        {p : ℝ × ℝ | |p.1 + p.2 + m₁| ≤ ε ∧ |p.1 - p.2 + m₂| ≤ ε} ≤
      (n / (2 * √(k * (n - k))) *
        Real.exp (|α| * (ε * (|m₁| + |m₂|) + ε ^ 2)) *
        Real.exp (α * (m₁ * m₂))) *
        (gaussianReal 0 v₀).real {z : ℝ | |z + m₁| ≤ ε} *
        (gaussianReal 0 v₀).real {z : ℝ | |z + m₂| ≤ ε} := by
  intro v₁ v₂ v₀ α
  have hnk : 0 < n - k := sub_pos.mpr hkn
  have hn : 0 < n := hk.trans hkn
  have hv₁ : v₁ ≠ 0 :=
    fun h ↦ (by positivity : (0 : ℝ) < σ ^ 2 * k / d).ne' (congrArg NNReal.toReal h)
  have hv₂ : v₂ ≠ 0 :=
    fun h ↦ (by positivity : (0 : ℝ) < σ ^ 2 * (n - k) / d).ne' (congrArg NNReal.toReal h)
  have hv₀ : v₀ ≠ 0 :=
    fun h ↦ (by positivity : (0 : ℝ) < σ ^ 2 * n / d).ne' (congrArg NNReal.toReal h)
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 + p.2 + m₁| ≤ ε ∧ |p.1 - p.2 + m₂| ≤ ε}
  have hE : MeasurableSet E :=
    (measurableSet_le (continuous_abs.measurable.comp
      ((measurable_fst.add measurable_snd).add measurable_const)) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp
        ((measurable_fst.sub measurable_snd).add measurable_const)) measurable_const)
  let I₁ : Set ℝ := {w : ℝ | |w + m₁| ≤ ε}
  let I₂ : Set ℝ := {w : ℝ | |w + m₂| ≤ ε}
  have hI₁ : MeasurableSet I₁ :=
    measurableSet_le (by fun_prop : Measurable fun w : ℝ ↦ |w + m₁|) measurable_const
  have hI₂ : MeasurableSet I₂ :=
    measurableSet_le (by fun_prop : Measurable fun w : ℝ ↦ |w + m₂|) measurable_const
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun w₁ w₂ ↦
    I₁.indicator 1 w₁ * I₂.indicator 1 w₂ *
      (gaussianPDF 0 v₁ ((w₁ + w₂) / 2) * gaussianPDF 0 v₂ ((w₁ - w₂) / 2))
  have hΦ : Measurable (Function.uncurry Φ) := by
    refine (((measurable_const.indicator hI₁).comp measurable_fst).mul
      ((measurable_const.indicator hI₂).comp measurable_snd)).mul ?_
    exact ((measurable_gaussianPDF 0 v₁).comp
      ((measurable_fst.add measurable_snd).div_const 2)).mul
      ((measurable_gaussianPDF 0 v₂).comp ((measurable_fst.sub measurable_snd).div_const 2))
  have hlhs_prod : ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) E ≤
      ENNReal.ofReal (1 / 2) * ∫⁻ w₁ : ℝ, ∫⁻ w₂ : ℝ, Φ w₁ w₂ := by
    rw [← lintegral_indicator_one hE]
    refine (lintegral_prod_le (E.indicator 1)).trans_eq ?_
    have hm_outer : Measurable fun x : ℝ ↦
        ∫⁻ y : ℝ, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) ∂gaussianReal 0 v₂ :=
      (measurable_const.indicator hE).lintegral_prod_right'
    rw [gaussianReal_of_var_ne_zero 0 hv₁,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v₁) hm_outer,
      ← lintegral_lintegral_add_sub Φ hΦ]
    refine lintegral_congr fun a ↦ ?_
    simp only [Pi.mul_apply, gaussianReal_of_var_ne_zero 0 hv₂]
    have hm_sec : Measurable fun b : ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (a, b) :=
      (measurable_const.indicator hE).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v₂) hm_sec,
      ← lintegral_const_mul' _ _ (gaussianPDF_ne_top (μ := 0) (v := v₁) (x := a))]
    refine lintegral_congr fun b ↦ ?_
    by_cases hab : (a, b) ∈ E
    · have hw₁ : a + b ∈ I₁ := hab.1
      have hw₂ : a - b ∈ I₂ := hab.2
      dsimp [Φ]
      rw [show (a + b + (a - b)) / 2 = a by ring, show (a + b - (a - b)) / 2 = b by ring]
      simp [hab, hw₁, hw₂]
    · by_cases hw₁ : a + b ∈ I₁
      · have hw₂ : a - b ∉ I₂ := fun hw₂ ↦ hab ⟨hw₁, hw₂⟩
        simp [Φ, hab, hw₂]
      · simp [Φ, hab, hw₁]
  let C_row : ℝ := n / (2 * √(k * (n - k))) *
    Real.exp (|α| * (ε * (|m₁| + |m₂|) + ε ^ 2)) * Real.exp (α * (m₁ * m₂))
  have hC_nonneg : 0 ≤ C_row := by positivity
  have hpt : ∀ w₁ w₂ : ℝ, w₁ ∈ I₁ → w₂ ∈ I₂ →
      (1 / 2 : ℝ) *
          (gaussianPDFReal 0 v₁ ((w₁ + w₂) / 2) * gaussianPDFReal 0 v₂ ((w₁ - w₂) / 2)) ≤
        C_row * (gaussianPDFReal 0 v₀ w₁ * gaussianPDFReal 0 v₀ w₂) := by
    intro w₁ w₂ hw₁ hw₂
    let u : ℝ := w₁ + m₁
    let v : ℝ := w₂ + m₂
    have hu : |u| ≤ ε := hw₁
    have hv : |v| ≤ ε := hw₂
    have hexp1 := section6_exponent_le hd hσ hk hkn w₁ w₂
    have hcross : α * (w₁ * w₂) ≤
        |α| * (ε * (|m₁| + |m₂|) + ε ^ 2) + α * (m₁ * m₂) := by
      have hid : α * (w₁ * w₂) - α * (m₁ * m₂) = α * (u * v - u * m₂ - v * m₁) := by
        dsimp [u, v]; ring
      have habs_rem : |u * v - u * m₂ - v * m₁| ≤ ε * (|m₁| + |m₂|) + ε ^ 2 := by
        have h1 : |u * v - u * m₂ - v * m₁| ≤ |u * v| + |u * m₂| + |v * m₁| :=
          (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
        rw [abs_mul, abs_mul, abs_mul] at h1
        nlinarith [mul_le_mul hu hv (abs_nonneg _) hε,
          mul_le_mul_of_nonneg_right hu (abs_nonneg m₂),
          mul_le_mul_of_nonneg_right hv (abs_nonneg m₁)]
      have hmul_le : α * (u * v - u * m₂ - v * m₁) ≤ |α| * (ε * (|m₁| + |m₂|) + ε ^ 2) :=
        (le_abs_self _).trans ((abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left habs_rem (abs_nonneg _)))
      linarith
    simp only [gaussianPDFReal_def, sub_zero]
    change (1 / 2 : ℝ) * ((√(2 * π * (σ ^ 2 * k / d)))⁻¹ *
        Real.exp (-((w₁ + w₂) / 2) ^ 2 / (2 * (σ ^ 2 * k / d))) *
        ((√(2 * π * (σ ^ 2 * (n - k) / d)))⁻¹ *
          Real.exp (-((w₁ - w₂) / 2) ^ 2 / (2 * (σ ^ 2 * (n - k) / d))))) ≤
      C_row * ((√(2 * π * (σ ^ 2 * n / d)))⁻¹ *
        Real.exp (-w₁ ^ 2 / (2 * (σ ^ 2 * n / d))) *
        ((√(2 * π * (σ ^ 2 * n / d)))⁻¹ *
          Real.exp (-w₂ ^ 2 / (2 * (σ ^ 2 * n / d)))))
    have hpref : (1 / 2 : ℝ) * ((√(2 * π * (σ ^ 2 * k / d)))⁻¹ *
          (√(2 * π * (σ ^ 2 * (n - k) / d)))⁻¹) =
        n / (2 * √(k * (n - k))) *
          ((√(2 * π * (σ ^ 2 * n / d)))⁻¹ * (√(2 * π * (σ ^ 2 * n / d)))⁻¹) := by
      rw [← mul_inv, ← Real.sqrt_mul (by positivity), ← mul_inv,
        Real.mul_self_sqrt (by positivity)]
      have hprod_in : 2 * π * (σ ^ 2 * k / d) * (2 * π * (σ ^ 2 * (n - k) / d)) =
          (2 * π * σ ^ 2 / d) ^ 2 * (k * (n - k)) := by ring
      rw [hprod_in, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; field_simp
    have hexp_lhs : -(((w₁ + w₂) / 2) ^ 2 / (2 * (σ ^ 2 * k / d))) +
          -(((w₁ - w₂) / 2) ^ 2 / (2 * (σ ^ 2 * (n - k) / d))) =
        -(d / (8 * σ ^ 2 * k)) * (w₁ + w₂) ^ 2 -
          d / (8 * σ ^ 2 * (n - k)) * (w₁ - w₂) ^ 2 := by field_simp; ring
    have hexp_rhs : -(w₁ ^ 2 / (2 * (σ ^ 2 * n / d))) + -(w₂ ^ 2 / (2 * (σ ^ 2 * n / d))) =
        -(d / (2 * σ ^ 2 * n)) * (w₁ ^ 2 + w₂ ^ 2) := by field_simp; ring
    calc
      (1 / 2 : ℝ) * ((√(2 * π * (σ ^ 2 * k / d)))⁻¹ *
          Real.exp (-((w₁ + w₂) / 2) ^ 2 / (2 * (σ ^ 2 * k / d))) *
          ((√(2 * π * (σ ^ 2 * (n - k) / d)))⁻¹ *
            Real.exp (-((w₁ - w₂) / 2) ^ 2 / (2 * (σ ^ 2 * (n - k) / d)))))
        = ((1 / 2 : ℝ) * ((√(2 * π * (σ ^ 2 * k / d)))⁻¹ *
            (√(2 * π * (σ ^ 2 * (n - k) / d)))⁻¹)) *
            Real.exp (-(((w₁ + w₂) / 2) ^ 2 / (2 * (σ ^ 2 * k / d))) +
              -(((w₁ - w₂) / 2) ^ 2 / (2 * (σ ^ 2 * (n - k) / d)))) := by
            rw [Real.exp_add]; ring_nf
      _ ≤ (n / (2 * √(k * (n - k))) *
            ((√(2 * π * (σ ^ 2 * n / d)))⁻¹ * (√(2 * π * (σ ^ 2 * n / d)))⁻¹)) *
            Real.exp (|α| * (ε * (|m₁| + |m₂|) + ε ^ 2) + α * (m₁ * m₂) +
              (-(w₁ ^ 2 / (2 * (σ ^ 2 * n / d))) + -(w₂ ^ 2 / (2 * (σ ^ 2 * n / d))))) := by
            rw [hpref, hexp_lhs, hexp_rhs]; gcongr; linarith
      _ = C_row * ((√(2 * π * (σ ^ 2 * n / d)))⁻¹ *
            Real.exp (-w₁ ^ 2 / (2 * (σ ^ 2 * n / d))) *
            ((√(2 * π * (σ ^ 2 * n / d)))⁻¹ *
              Real.exp (-w₂ ^ 2 / (2 * (σ ^ 2 * n / d))))) := by
            dsimp [C_row]; rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring_nf
  have hlint_le :
      ENNReal.ofReal (1 / 2) * (∫⁻ w₁ : ℝ, ∫⁻ w₂ : ℝ, Φ w₁ w₂) ≤
        ENNReal.ofReal C_row * (gaussianReal 0 v₀ I₁ * gaussianReal 0 v₀ I₂) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hinner : ∀ w₁ : ℝ,
        ENNReal.ofReal (1 / 2) * (∫⁻ w₂ : ℝ, Φ w₁ w₂) ≤
          ENNReal.ofReal C_row *
            (I₁.indicator (gaussianPDF 0 v₀) w₁ * gaussianReal 0 v₀ I₂) := by
      intro w₁
      have ha_ne : I₁.indicator (gaussianPDF 0 v₀) w₁ ≠ ⊤ := by
        by_cases hw₁ : w₁ ∈ I₁ <;> simp [hw₁, gaussianPDF_ne_top]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        gaussianReal_apply 0 hv₀ I₂, ← lintegral_indicator hI₂,
        ← lintegral_const_mul' _ _ ha_ne,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun w₂ ↦ ?_
      by_cases hw₁ : w₁ ∈ I₁
      · by_cases hw₂ : w₂ ∈ I₂
        · simp only [Φ, hw₁, hw₂, indicator_of_mem, Pi.one_apply, mul_one, one_mul,
            gaussianPDF_def]
          rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
            ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
            ← ENNReal.ofReal_mul hC_nonneg]
          exact ENNReal.ofReal_le_ofReal (hpt w₁ w₂ hw₁ hw₂)
        · simp [Φ, hw₂]
      · simp [Φ, hw₁]
    refine (lintegral_mono hinner).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_mul_const' _ _ (measure_ne_top _ _),
      lintegral_indicator hI₁, ← gaussianReal_apply 0 hv₀ I₁]
  have hcomb := hlhs_prod.trans hlint_le
  have hfin_rhs : ENNReal.ofReal C_row * (gaussianReal 0 v₀ I₁ * gaussianReal 0 v₀ I₂) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  have hreal := ENNReal.toReal_mono hfin_rhs hcomb
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nonneg,
    ← mul_assoc] at hreal
  exact hreal

/-- Coordinatewise (single-row) pairwise Gaussian slab comparison: for sign vectors
$x, y \in \{\pm 1\}^n$ with $|\sum_j x_j y_j| < n$ and row $i \in \mathrm{Fin}\,d$,
$\mathbb{P}_R(|((M + R) x)_i| \le \varepsilon \wedge |((M + R) y)_i| \le \varepsilon) \le
C_i(x, y)\, \mathbb{P}_R(|((M + R) x)_i| \le \varepsilon)\,
\mathbb{P}_R(|((M + R) y)_i| \le \varepsilon)$. -/
theorem gaussianMatrixMeasure_row_pair_le {d n : ℕ} {σ ε : ℝ} (hd : 0 < d) (hσ : 0 < σ)
    (hε : 0 ≤ ε) (M : Matrix (Fin d) (Fin n) ℝ) {x y : Fin n → ℝ}
    (hx : Discrepancy.IsSignVector x) (hy : Discrepancy.IsSignVector y)
    (hdot : |∑ j : Fin n, x j * y j| < n) (i : Fin d) :
    let k : ℝ := signAgreeCount x y
    let α : ℝ := d * (2 * k - n) / (2 * σ ^ 2 * n * max k (n - k))
    (gaussianMatrixMeasure d n σ).real
        {R | |(M + R).mulVec x i| ≤ ε ∧ |(M + R).mulVec y i| ≤ ε} ≤
      (n / (2 * √(k * (n - k))) *
        Real.exp (|α| * (ε * (|M.mulVec x i| + |M.mulVec y i|) + ε ^ 2)) *
        Real.exp (α * (M.mulVec x i * M.mulVec y i))) *
        (gaussianMatrixMeasure d n σ).real {R | |(M + R).mulVec x i| ≤ ε} *
        (gaussianMatrixMeasure d n σ).real {R | |(M + R).mulVec y i| ≤ ε} := by
  classical
  intro k α
  obtain ⟨hk_pos_nat, hk_lt_nat⟩ := signAgreeCount_pos_and_lt_of_abs_dot_lt hx hy hdot
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
  have hk_lt : k < (n : ℝ) := Nat.cast_lt.mpr hk_lt_nat
  have hn_pos : 0 < n := hk_pos_nat.trans hk_lt_nat
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let c : ℝ := σ / √(d : ℝ)
  let s₁ := Finset.univ.filter fun j : Fin n ↦ x j = y j
  let s₂ := Finset.univ.filter fun j : Fin n ↦ ¬ x j = y j
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  let U₁ : (Fin n → ℝ) → ℝ := fun g ↦ c * ∑ j ∈ s₁, g j * x j
  let U₂ : (Fin n → ℝ) → ℝ := fun g ↦ c * ∑ j ∈ s₂, g j * x j
  have hs₁_card : (s₁.card : ℝ) = k := by simp [s₁, k, signAgreeCount_def]
  have hs₂_card : (s₂.card : ℝ) = (n : ℝ) - k := by
    have hnat : s₁.card + s₂.card = n := by
      simpa [s₁, s₂] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (fun j : Fin n ↦ x j = y j)
    have hR : (s₁.card : ℝ) + (s₂.card : ℝ) = (n : ℝ) := by exact_mod_cast hnat
    linarith
  let v₁ : ℝ≥0 := ⟨σ ^ 2 * k / d, by positivity⟩
  let v₂ : ℝ≥0 := ⟨σ ^ 2 * (n - k) / d, by have : 0 < (n : ℝ) - k := sub_pos.mpr hk_lt; positivity⟩
  let v₀ : ℝ≥0 := ⟨σ ^ 2 * n / d, by positivity⟩
  have hm_U₁ : Measurable U₁ := measurable_const.mul
    (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul measurable_const)
  have hm_U₂ : Measurable U₂ := measurable_const.mul
    (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul measurable_const)
  have hlaw_U₁ : HasLaw U₁ (gaussianReal 0 v₁) (Discrepancy.gaussianPi (Fin n)) := by
    refine ⟨hm_U₁.aemeasurable, (gaussianReal_const_mul
      (hasLaw_finset_sum_mul_gaussianPi s₁ x) c).map_eq.trans ?_⟩
    rw [mul_zero]; congr 1; apply NNReal.eq
    change c ^ 2 * (∑ j ∈ s₁, (x j) ^ 2) = σ ^ 2 * k / d
    simp only [c, div_pow, Real.sq_sqrt hdR.le, hx.sq_eq_one, Finset.sum_const, nsmul_eq_mul,
      mul_one, hs₁_card]; ring
  have hlaw_U₂ : HasLaw U₂ (gaussianReal 0 v₂) (Discrepancy.gaussianPi (Fin n)) := by
    refine ⟨hm_U₂.aemeasurable, (gaussianReal_const_mul
      (hasLaw_finset_sum_mul_gaussianPi s₂ x) c).map_eq.trans ?_⟩
    rw [mul_zero]; congr 1; apply NNReal.eq
    change c ^ 2 * (∑ j ∈ s₂, (x j) ^ 2) = σ ^ 2 * (n - k) / d
    simp only [c, div_pow, Real.sq_sqrt hdR.le, hx.sq_eq_one, Finset.sum_const, nsmul_eq_mul,
      mul_one, hs₂_card]; ring
  have hind_U : IndepFun U₁ U₂ (Discrepancy.gaussianPi (Fin n)) :=
    (indepFun_finset_sum_gaussianPi hdisj x x).comp
      (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hmap_prod : (Discrepancy.gaussianPi (Fin n)).map (fun g ↦ (U₁ g, U₂ g)) =
      (gaussianReal 0 v₁).prod (gaussianReal 0 v₂) := by
    rw [hind_U.map_prod_eq_prod_map_map hlaw_U₁.aemeasurable hlaw_U₂.aemeasurable,
      hlaw_U₁.map_eq, hlaw_U₂.map_eq]
  have hsum_x : ∀ g : Fin n → ℝ, c * (∑ j : Fin n, g j * x j) = U₁ g + U₂ g := fun g ↦ by
    dsimp [U₁, U₂]
    rw [← mul_add, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ x j = y j)]
  have hsum_y : ∀ g : Fin n → ℝ, c * (∑ j : Fin n, g j * y j) = U₁ g - U₂ g := fun g ↦ by
    dsimp [U₁, U₂]
    rw [← mul_sub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ x j = y j)]
    congr 1
    have heq1 : ∑ j ∈ s₁, g j * y j = ∑ j ∈ s₁, g j * x j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    have heq2 : ∑ j ∈ s₂, g j * y j = -∑ j ∈ s₂, g j * x j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : x j ≠ y j := (Finset.mem_filter.mp hj).2
      rcases hx j with hxj | hxj <;> rcases hy j with hyj | hyj
      · exact absurd (hxj.trans hyj.symm) hne
      · simp [hxj, hyj]
      · simp [hxj, hyj]
      · exact absurd (hxj.trans hyj.symm) hne
    rw [heq1, heq2, sub_eq_add_neg]
  let E : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | |p.1 + p.2 + M.mulVec x i| ≤ ε ∧ |p.1 - p.2 + M.mulVec y i| ≤ ε}
  have hE : MeasurableSet E :=
    (measurableSet_le (continuous_abs.measurable.comp
      ((measurable_fst.add measurable_snd).add measurable_const)) measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp
        ((measurable_fst.sub measurable_snd).add measurable_const)) measurable_const)
  have hm_pair : Measurable fun g : Fin n → ℝ ↦ (U₁ g, U₂ g) := hm_U₁.prodMk hm_U₂
  have hlhs_eq : (gaussianMatrixMeasure d n σ).real
      {R | |(M + R).mulVec x i| ≤ ε ∧ |(M + R).mulVec y i| ≤ ε} =
      ((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)).real E := by
    have hmeas_M : MeasurableSet
        {R : Matrix (Fin d) (Fin n) ℝ | |(M + R).mulVec x i| ≤ ε ∧ |(M + R).mulVec y i| ≤ ε} :=
      (measurableSet_abs_add_mulVec_apply_le M x i ε).inter
        (measurableSet_abs_add_mulVec_apply_le M y i ε)
    have hpre : (fun G : Fin d → Fin n → ℝ ↦ c • Matrix.of G) ⁻¹'
        {R : Matrix (Fin d) (Fin n) ℝ | |(M + R).mulVec x i| ≤ ε ∧ |(M + R).mulVec y i| ≤ ε} =
        Function.eval i ⁻¹' ((fun g : Fin n → ℝ ↦ (U₁ g, U₂ g)) ⁻¹' E) := by
      ext G
      simp only [mem_preimage, mem_ofPred_eq, Function.eval, E, c, add_smul_matrix_mulVec_apply]
      rw [hsum_x (G i), hsum_y (G i)]
    have heval_eq := gaussianMatrixMeasure_eval_preimage σ i hmeas_M (hE.preimage hm_pair) hpre
    exact heval_eq.trans (by
      rw [measureReal_def, ← Measure.map_apply hm_pair hE, hmap_prod, ← measureReal_def])
  have hrhs_v₀ (w : Fin n → ℝ) (hw : Discrepancy.IsSignVector w) :
      (gaussianReal 0 v₀).real {z : ℝ | |z + M.mulVec w i| ≤ ε} =
        (gaussianMatrixMeasure d n σ).real {R | |(M + R).mulVec w i| ≤ ε} := by
    rw [gaussianMatrixMeasure_row_single_eq M hw i]
    have hmap : (gaussianReal 0 1).map (fun g : ℝ ↦ c * √(n : ℝ) * g) = gaussianReal 0 v₀ := by
      rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply NNReal.eq
      change (c * √(n : ℝ)) ^ 2 * 1 = σ ^ 2 * n / d
      rw [mul_one, mul_pow, div_pow, Real.sq_sqrt hdR.le, Real.sq_sqrt hnR.le]; ring
    have hmeas_z : MeasurableSet {z : ℝ | |z + M.mulVec w i| ≤ ε} :=
      measurableSet_le (by fun_prop : Measurable fun z : ℝ ↦ |z + M.mulVec w i|) measurable_const
    rw [measureReal_def, ← hmap,
      Measure.map_apply (by fun_prop : Measurable fun g : ℝ ↦ c * √(n : ℝ) * g) hmeas_z,
      ← measureReal_def]
    rfl
  rw [hlhs_eq, ← hrhs_v₀ x hx, ← hrhs_v₀ y hy]
  exact two_dim_gaussian_slab_comparison hdR hσ hε hk_pos hk_lt (M.mulVec x i) (M.mulVec y i)

private lemma gaussianMatrixMeasure_pair_norm_le_eq_prod {d n : ℕ} {σ ε : ℝ} (hε : 0 ≤ ε)
    (M : Matrix (Fin d) (Fin n) ℝ) (x y : Fin n → ℝ) :
    (gaussianMatrixMeasure d n σ).real
        {R | ‖(M + R).mulVec x‖ ≤ ε ∧ ‖(M + R).mulVec y‖ ≤ ε} =
      ∏ i : Fin d, (gaussianMatrixMeasure d n σ).real
        {R | |(M + R).mulVec x i| ≤ ε ∧ |(M + R).mulVec y i| ≤ ε} := by
  let c : ℝ := σ / √(d : ℝ)
  have hm_dot (w : Fin n → ℝ) (m : ℝ) :
      Measurable fun g : Fin n → ℝ ↦ |c * (∑ j, g j * w j) + m| :=
    continuous_abs.measurable.comp ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (measurable_pi_apply j).mul measurable_const)).add measurable_const)
  let S : Fin d → Set (Fin n → ℝ) := fun i ↦
    {g | |c * (∑ j, g j * x j) + M.mulVec x i| ≤ ε ∧ |c * (∑ j, g j * y j) + M.mulVec y i| ≤ ε}
  have hS : ∀ i, MeasurableSet (S i) := fun i ↦
    (measurableSet_le (hm_dot x _) measurable_const).inter
      (measurableSet_le (hm_dot y _) measurable_const)
  have hpre : (fun G : Fin d → Fin n → ℝ ↦ c • Matrix.of G) ⁻¹'
      {R | ‖(M + R).mulVec x‖ ≤ ε ∧ ‖(M + R).mulVec y‖ ≤ ε} = univ.pi S := by
    ext G; simp only [mem_preimage, mem_ofPred_eq, pi_norm_le_iff_of_nonneg hε, Real.norm_eq_abs,
      mem_univ_pi, S, ← forall_and, add_smul_matrix_mulVec_apply]
  rw [gaussianMatrixMeasure_real_eq_prod (measurableSet_pair_norm_add_mulVec_le M x y ε) hpre]
  refine Finset.prod_congr rfl fun i _ ↦ (gaussianMatrixMeasure_eval_preimage σ i
    ((measurableSet_abs_add_mulVec_apply_le M x i ε).inter
      (measurableSet_abs_add_mulVec_apply_le M y i ε)) (hS i) ?_).symm
  ext G
  change |(M + c • Matrix.of G).mulVec x i| ≤ ε ∧ |(M + c • Matrix.of G).mulVec y i| ≤ ε ↔
    G i ∈ S i
  simp only [S, mem_ofPred_eq, add_smul_matrix_mulVec_apply]

/-- Main pairwise Gaussian slab comparison bound for $x, y \in \{\pm 1\}^n$ with
$|\sum_j x_j y_j| < n$. -/
theorem gaussianMatrixMeasure_pair_norm_le {d n : ℕ} {σ ε : ℝ} (hd : 0 < d) (hσ : 0 < σ)
    (hε : 0 ≤ ε) (M : Matrix (Fin d) (Fin n) ℝ) {x y : Fin n → ℝ}
    (hx : Discrepancy.IsSignVector x) (hy : Discrepancy.IsSignVector y)
    (hdot : |∑ j : Fin n, x j * y j| < n) :
    (gaussianMatrixMeasure d n σ).real
        {R | ‖(M + R).mulVec x‖ ≤ ε ∧ ‖(M + R).mulVec y‖ ≤ ε} ≤
      (1 / √(1 - (∑ j : Fin n, x j * y j) ^ 2 / (n : ℝ) ^ 2)) ^ d *
        Real.exp (d * |∑ j : Fin n, x j * y j| / ((n : ℝ) ^ 2 * σ ^ 2) *
          (ε * ∑ i : Fin d, (|M.mulVec x i| + |M.mulVec y i|) + ε ^ 2 * d +
            |∑ i : Fin d, M.mulVec x i * M.mulVec y i|)) *
        (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec x‖ ≤ ε} *
        (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec y‖ ≤ ε} := by
  obtain ⟨hk_pos_nat, hk_lt_nat⟩ := signAgreeCount_pos_and_lt_of_abs_dot_lt hx hy hdot
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (hk_pos_nat.trans hk_lt_nat)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let k : ℝ := signAgreeCount x y
  have hk_pos : 0 < k := Nat.cast_pos.mpr hk_pos_nat
  have hnk_pos : 0 < (n : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hk_lt_nat)
  let α : ℝ := d * (2 * k - n) / (2 * σ ^ 2 * n * max k (n - k))
  let C_i : Fin d → ℝ := fun i ↦ n / (2 * √(k * (n - k))) *
    Real.exp (|α| * (ε * (|M.mulVec x i| + |M.mulVec y i|) + ε ^ 2)) *
    Real.exp (α * (M.mulVec x i * M.mulVec y i))
  have hsingle_prod (w : Fin n → ℝ) (hw : Discrepancy.IsSignVector w) :
      ∏ i : Fin d, (gaussianMatrixMeasure d n σ).real {R | |(M + R).mulVec w i| ≤ ε} =
        (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec w‖ ≤ ε} :=
    (Finset.prod_congr rfl fun i _ ↦ gaussianMatrixMeasure_row_single_eq M hw i).trans
      (gaussianMatrixMeasure_norm_le_eq_prod hε M hw).symm
  rw [gaussianMatrixMeasure_pair_norm_le_eq_prod hε M x y, ← hsingle_prod x hx, ← hsingle_prod y hy]
  have hprod_le := Finset.prod_le_prod₀ (s := Finset.univ)
    (g := fun i ↦ C_i i * (gaussianMatrixMeasure d n σ).real {R | |(M + R).mulVec x i| ≤ ε} *
      (gaussianMatrixMeasure d n σ).real {R | |(M + R).mulVec y i| ≤ ε})
    (fun _ _ ↦ measureReal_nonneg) fun i _ ↦
      gaussianMatrixMeasure_row_pair_le hd hσ hε M hx hy hdot i
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_le
  refine hprod_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg))
    (Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg))
  have hC_prod : ∏ i : Fin d, C_i i = (n / (2 * √(k * (n - k)))) ^ d *
      Real.exp (|α| * (ε * ∑ i, (|M.mulVec x i| + |M.mulVec y i|) + ε ^ 2 * d) +
        α * ∑ i, M.mulVec x i * M.mulVec y i) := by
    simp only [C_i, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, mul_assoc]; congr 1; rw [← Real.exp_add]; congr 1
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hC_prod]
  have hpref_eq : (n : ℝ) / (2 * √(k * (n - k))) =
      1 / √(1 - (∑ j : Fin n, x j * y j) ^ 2 / (n : ℝ) ^ 2) := by
    have h4k := four_mul_signAgreeCount_mul_sub_eq hx hy
    have htwo : 2 * √(k * ((n : ℝ) - k)) = √(4 * k * ((n : ℝ) - k)) := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
        ← Real.sqrt_mul (by norm_num), ← mul_assoc]
    rw [htwo, h4k, show (n : ℝ) ^ 2 - (∑ j, x j * y j) ^ 2 =
      (n : ℝ) ^ 2 * (1 - (∑ j, x j * y j) ^ 2 / (n : ℝ) ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnR.le]; field_simp
  rw [hpref_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hα_abs : |α| ≤ d * |∑ j : Fin n, x j * y j| / ((n : ℝ) ^ 2 * σ ^ 2) := by
    have hmax_ge : (n : ℝ) / 2 ≤ max k ((n : ℝ) - k) := by
      linarith [le_max_left k ((n : ℝ) - k), le_max_right k ((n : ℝ) - k)]
    have hmax_pos : 0 < max k ((n : ℝ) - k) := lt_of_lt_of_le (by positivity) hmax_ge
    dsimp [α]
    rw [two_mul_signAgreeCount_sub_eq_dot hx hy, abs_div, abs_mul, abs_of_pos hdR,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * σ ^ 2 * n * max k (n - k))]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left hmax_ge (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2 * n)])
  have hsum_le : α * ∑ i, M.mulVec x i * M.mulVec y i ≤ |α| * |∑ i, M.mulVec x i * M.mulVec y i| :=
    (le_abs_self _).trans_eq (abs_mul _ _)
  have hpar_nn : 0 ≤ ε * ∑ i, (|M.mulVec x i| + |M.mulVec y i|) + ε ^ 2 * d +
      |∑ i, M.mulVec x i * M.mulVec y i| := by
    have : 0 ≤ ∑ i : Fin d, (|M.mulVec x i| + |M.mulVec y i|) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  exact (by linarith : |α| * (ε * ∑ i, (|M.mulVec x i| + |M.mulVec y i|) + ε ^ 2 * d) +
      α * ∑ i, M.mulVec x i * M.mulVec y i ≤
    |α| * (ε * ∑ i, (|M.mulVec x i| + |M.mulVec y i|) + ε ^ 2 * d +
      |∑ i, M.mulVec x i * M.mulVec y i|)).trans (mul_le_mul_of_nonneg_right hα_abs hpar_nn)

private lemma sum_abs_le_sqrt_mul_sqrt_of_sum_sq_le {d : ℕ} {v : Fin d → ℝ} {B : ℝ}
    (hv : ∑ i : Fin d, (v i) ^ 2 ≤ B) : ∑ i : Fin d, |v i| ≤ √(d : ℝ) * √B := by
  have hcs : (∑ i : Fin d, |v i|) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, (v i) ^ 2 := by
    simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin d ↦ (1 : ℝ)) (fun i : Fin d ↦ |v i|)
  rw [← Real.sqrt_mul (Nat.cast_nonneg d),
    ← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)]
  exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg d)))

/-- Corollary of `gaussianMatrixMeasure_pair_norm_le` under Euclidean norm bounds
$\sum_i ((M x)_i)^2 \le B$ and $\sum_i ((M y)_i)^2 \le B$. -/
theorem gaussianMatrixMeasure_pair_norm_le_of_sum_sq_le {d n : ℕ} {σ ε B : ℝ} (hd : 0 < d)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (M : Matrix (Fin d) (Fin n) ℝ) {x y : Fin n → ℝ}
    (hx : Discrepancy.IsSignVector x) (hy : Discrepancy.IsSignVector y)
    (hdot : |∑ j : Fin n, x j * y j| < n)
    (hMx : ∑ i : Fin d, (M.mulVec x i) ^ 2 ≤ B) (hMy : ∑ i : Fin d, (M.mulVec y i) ^ 2 ≤ B) :
    (gaussianMatrixMeasure d n σ).real
        {R | ‖(M + R).mulVec x‖ ≤ ε ∧ ‖(M + R).mulVec y‖ ≤ ε} ≤
      (1 / √(1 - (∑ j : Fin n, x j * y j) ^ 2 / (n : ℝ) ^ 2)) ^ d *
        Real.exp (d * |∑ j : Fin n, x j * y j| / ((n : ℝ) ^ 2 * σ ^ 2) *
          (2 * ε * √(d : ℝ) * √B + ε ^ 2 * d +
            |∑ i : Fin d, M.mulVec x i * M.mulVec y i|)) *
        (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec x‖ ≤ ε} *
        (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec y‖ ≤ ε} := by
  refine (gaussianMatrixMeasure_pair_norm_le hd hσ hε M hx hy hdot).trans ?_
  have hl1 : ε * ∑ i : Fin d, (|M.mulVec x i| + |M.mulVec y i|) ≤ 2 * ε * √(d : ℝ) * √B := by
    have hsum : ∑ i : Fin d, (|M.mulVec x i| + |M.mulVec y i|) ≤ 2 * √(d : ℝ) * √B := by
      rw [Finset.sum_add_distrib]
      linarith [sum_abs_le_sqrt_mul_sqrt_of_sum_sq_le hMx,
        sum_abs_le_sqrt_mul_sqrt_of_sum_sq_le hMy]
    linarith [mul_le_mul_of_nonneg_left hsum hε]
  gcongr

/-- Specialization of `gaussianMatrixMeasure_pair_norm_le_of_sum_sq_le` to $B = 2 C V$, giving the
$\varepsilon \sqrt{d} \sqrt{8 C V}$ term. -/
theorem gaussianMatrixMeasure_pair_norm_le_of_two_mul_le {d n : ℕ} {σ ε C V : ℝ} (hd : 0 < d)
    (hσ : 0 < σ) (hε : 0 ≤ ε) (M : Matrix (Fin d) (Fin n) ℝ) {x y : Fin n → ℝ}
    (hx : Discrepancy.IsSignVector x) (hy : Discrepancy.IsSignVector y)
    (hdot : |∑ j : Fin n, x j * y j| < n)
    (hMx : ∑ i : Fin d, (M.mulVec x i) ^ 2 ≤ 2 * C * V)
    (hMy : ∑ i : Fin d, (M.mulVec y i) ^ 2 ≤ 2 * C * V) :
    (gaussianMatrixMeasure d n σ).real
        {R | ‖(M + R).mulVec x‖ ≤ ε ∧ ‖(M + R).mulVec y‖ ≤ ε} ≤
      (1 / √(1 - (∑ j : Fin n, x j * y j) ^ 2 / (n : ℝ) ^ 2)) ^ d *
        Real.exp (d * |∑ j : Fin n, x j * y j| / ((n : ℝ) ^ 2 * σ ^ 2) *
          (ε * √(d : ℝ) * √(8 * C * V) + ε ^ 2 * d +
            |∑ i : Fin d, M.mulVec x i * M.mulVec y i|)) *
        (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec x‖ ≤ ε} *
        (gaussianMatrixMeasure d n σ).real {R | ‖(M + R).mulVec y‖ ≤ ε} := by
  have h4 : (2 : ℝ) * √(2 * C * V) = √(8 * C * V) := by
    have htwo : (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    calc
      (2 : ℝ) * √(2 * C * V) = √4 * √(2 * C * V) := by rw [← htwo]
      _ = √(4 * (2 * C * V)) := (Real.sqrt_mul (by norm_num) _).symm
      _ = √(8 * C * V) := by ring_nf
  have hsqrt8 : 2 * ε * √(d : ℝ) * √(2 * C * V) = ε * √(d : ℝ) * √(8 * C * V) := by
    calc
      2 * ε * √(d : ℝ) * √(2 * C * V) = ε * √(d : ℝ) * (2 * √(2 * C * V)) := by ring
      _ = ε * √(d : ℝ) * √(8 * C * V) := by rw [h4]
  simpa only [hsqrt8] using
    gaussianMatrixMeasure_pair_norm_le_of_sum_sq_le hd hσ hε M hx hy hdot hMx hMy

end PairwiseComparison

/-! ### Section 4: Analytic Inverse-Root Estimate and Sub-Gaussian Moment Bounds -/

section SubgaussianMoments

private lemma exp_neg_le_one_sub_add_half_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hderiv : ∀ u : ℝ, HasDerivAt g (-1 + u + Real.exp (-u)) u := fun u ↦ by
    have hsum := (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
      (((hasDerivAt_id u).pow 2).div_const 2)).sub (hasDerivAt_id u).neg.exp
    have hfun : (((fun _ : ℝ ↦ (1 : ℝ)) - id + fun x : ℝ ↦ (id ^ 2) x / 2) -
        fun x : ℝ ↦ Real.exp ((-id) x)) = g := by ext x; simp [g]
    have hdval : (0 - 1 + (2 : ℕ) * id u ^ (2 - 1) * 1 / 2) - Real.exp ((-id) u) * -1 =
        -1 + u + Real.exp (-u) := by simp
    rwa [hfun, hdval] at hsum
  have hmono : Monotone g := monotone_of_deriv_nonneg (fun u ↦ (hderiv u).differentiableAt)
    fun u ↦ by rw [(hderiv u).deriv]; linarith [Real.add_one_le_exp (-u)]
  have hg0 : g 0 ≤ g t := hmono ht
  dsimp [g] at hg0; linarith [Real.exp_zero]

/-- For $|x| \le 1 / 2$, $1 / \sqrt{1 - x^2} \le \exp(5 x^2 / 8)$. -/
theorem inv_sqrt_one_sub_sq_le_exp {x : ℝ} (hx : |x| ≤ 1 / 2) :
    1 / √(1 - x ^ 2) ≤ Real.exp (5 / 8 * x ^ 2) := by
  have hx2 : x ^ 2 ≤ 1 / 4 := by
    have h := sq_le_sq.mpr (by simpa using hx : |x| ≤ |1 / 2|)
    norm_num at h; exact h
  have h1x : 0 < 1 - x ^ 2 := by linarith
  have hexp_le : Real.exp (-(5 / 4 * x ^ 2)) ≤ 1 - x ^ 2 := by
    nlinarith [exp_neg_le_one_sub_add_half_sq (by positivity : 0 ≤ 5 / 4 * x ^ 2), sq_nonneg x]
  have hmul : 1 ≤ (1 - x ^ 2) * Real.exp (5 / 4 * x ^ 2) := by
    have h := mul_le_mul_of_nonneg_right hexp_le (Real.exp_nonneg (5 / 4 * x ^ 2))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
  have hdiv_sq : (1 / √(1 - x ^ 2)) ^ 2 ≤ (Real.exp (5 / 8 * x ^ 2)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt h1x.le, ← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * (5 / 8 * x ^ 2) = 5 / 4 * x ^ 2 by ring, div_le_iff₀ h1x]; linarith
  exact le_of_sq_le_sq hdiv_sq (Real.exp_nonneg _)

/-- Dimension-$d$ power form: for $|x| \le 1 / 2$,
$(1 / \sqrt{1 - x^2})^d \le \exp(5 d x^2 / 8)$. -/
theorem inv_sqrt_one_sub_sq_pow_le_exp {x : ℝ} (hx : |x| ≤ 1 / 2) (d : ℕ) :
    (1 / √(1 - x ^ 2)) ^ d ≤ Real.exp (5 * (d : ℝ) / 8 * x ^ 2) := by
  calc
    (1 / √(1 - x ^ 2)) ^ d ≤ (Real.exp (5 / 8 * x ^ 2)) ^ d :=
      pow_le_pow_left₀ (by positivity) (inv_sqrt_one_sub_sq_le_exp hx) d
    _ = Real.exp (5 * (d : ℝ) / 8 * x ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma hasDerivAt_exp_linear_add_sq (a b t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (a * u + b * u ^ 2))
      ((2 * b * t + a) * Real.exp (a * t + b * t ^ 2)) t := by
  have hd := (((hasDerivAt_id t).const_mul a).add (((hasDerivAt_id t).pow 2).const_mul b)).exp
  have hfun : (fun u : ℝ ↦ Real.exp (((fun y ↦ a * id y) + fun y ↦ b * (id ^ 2) y) u)) =
      fun u : ℝ ↦ Real.exp (a * u + b * u ^ 2) := by ext u; simp
  have hdval : Real.exp (((fun y ↦ a * id y) + fun y ↦ b * (id ^ 2) y) t) *
      (a * 1 + b * ((2 : ℕ) * id t ^ (2 - 1) * 1)) =
      (2 * b * t + a) * Real.exp (a * t + b * t ^ 2) := by simp; ring
  rwa [hfun, hdval] at hd

private lemma lintegral_linear_mul_exp_quadratic_Ioi_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbc : b < c) :
    ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((2 * b * t + a) * Real.exp (a * t + b * t ^ 2) * Real.exp (-c * t ^ 2)) ≤
      ENNReal.ofReal
        (b / (c - b) + c * a / (c - b) * (√Real.pi / √(c - b)) *
          Real.exp (a ^ 2 / (4 * (c - b)))) := by
  let α : ℝ := c - b
  have hα : 0 < α := sub_pos.mpr hbc
  have hc : 0 ≤ c := hb.trans hbc.le
  let h : ℝ → ℝ := fun t ↦ (2 * b * t + a) * Real.exp (a * t - α * t ^ 2)
  have hh_eq : ∀ t : ℝ,
      (2 * b * t + a) * Real.exp (a * t + b * t ^ 2) * Real.exp (-c * t ^ 2) = h t := fun t ↦ by
    dsimp [h, α]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp_rw [hh_eq]
  let M_bound : ℝ := b / α + c * a / α * (√Real.pi / √α) * Real.exp (a ^ 2 / (4 * α))
  have hIoc_le : ∀ k : ℕ,
      ∫⁻ t in Ioc (0 : ℝ) (k : ℝ), ENNReal.ofReal (h t) ≤ ENNReal.ofReal M_bound := by
    intro k
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hh_cont : Continuous h := by dsimp [h]; fun_prop
    have hh_nn : ∀ t ∈ Ioc (0 : ℝ) (k : ℝ), 0 ≤ h t := fun t ht ↦ by
      have := ht.1.le; dsimp [h]; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hh_cont.integrableOn_Ioc
      ((ae_restrict_mem measurableSet_Ioc).mono hh_nn),
      ← intervalIntegral.integral_of_le hkR.le]
    refine ENNReal.ofReal_le_ofReal ?_
    let f₁ : ℝ → ℝ := fun t ↦ (-2 * α * t + a) * Real.exp (a * t - α * t ^ 2)
    let f₂ : ℝ → ℝ := fun t ↦ Real.exp (a * t - α * t ^ 2)
    have hdecomp : ∀ t : ℝ, h t = -(b / α) * f₁ t + c * a / α * f₂ t := fun t ↦ by
      dsimp [h, f₁, f₂, α]; field_simp; ring
    simp_rw [hdecomp]
    have hf₁_int : IntervalIntegrable f₁ volume 0 k :=
      (by dsimp [f₁]; fun_prop : Continuous f₁).intervalIntegrable _ _
    have hf₂_int : IntervalIntegrable f₂ volume 0 k :=
      (by dsimp [f₂]; fun_prop : Continuous f₂).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hf₁_int.const_mul _) (hf₂_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hf₁_deriv : ∀ t ∈ uIcc (0 : ℝ) k,
        HasDerivAt (fun u ↦ Real.exp (a * u - α * u ^ 2)) (f₁ t) t := fun t _ ↦ by
      have hd := hasDerivAt_exp_linear_add_sq a (-α) t
      have hfun : (fun u : ℝ ↦ Real.exp (a * u + -α * u ^ 2)) =
          fun u : ℝ ↦ Real.exp (a * u - α * u ^ 2) := by ext u; ring_nf
      have hdval : (2 * -α * t + a) * Real.exp (a * t + -α * t ^ 2) = f₁ t := by dsimp [f₁]; ring_nf
      rwa [hfun, hdval] at hd
    have hpart1 : -(b / α) * (∫ t in (0 : ℝ)..k, f₁ t) ≤ b / α := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf₁_deriv hf₁_int]
      simp only [mul_zero, zero_pow two_ne_zero, sub_zero, Real.exp_zero]
      nlinarith [Real.exp_nonneg (a * k - α * (k : ℝ) ^ 2), show 0 ≤ b / α by positivity]
    have hpart2 : c * a / α * (∫ t in (0 : ℝ)..k, f₂ t) ≤
        c * a / α * (√Real.pi / √α) * Real.exp (a ^ 2 / (4 * α)) := by
      have hsq : ∀ t : ℝ, f₂ t =
          Real.exp (a ^ 2 / (4 * α)) * Real.exp (-α * (t - a / (2 * α)) ^ 2) := fun t ↦ by
        dsimp [f₂]; rw [← Real.exp_add]; congr 1; field_simp; ring
      simp_rw [hsq]
      rw [intervalIntegral.integral_of_le hkR.le, integral_const_mul]
      have hg_int : Integrable (fun t : ℝ ↦ Real.exp (-α * (t - a / (2 * α)) ^ 2)) volume :=
        (integrable_exp_neg_mul_sq hα).comp_sub_right (a / (2 * α))
      have hle_R : ∫ t in Ioc (0 : ℝ) k, Real.exp (-α * (t - a / (2 * α)) ^ 2) ≤ √Real.pi / √α := by
        refine (setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).trans_eq ?_
        rw [integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-α * u ^ 2)) (a / (2 * α)),
          integral_gaussian α, Real.sqrt_div Real.pi_pos.le]
      calc
        c * a / α * (Real.exp (a ^ 2 / (4 * α)) *
            ∫ t in Ioc (0 : ℝ) k, Real.exp (-α * (t - a / (2 * α)) ^ 2))
          ≤ c * a / α * (Real.exp (a ^ 2 / (4 * α)) * (√Real.pi / √α)) := by gcongr
        _ = c * a / α * (√Real.pi / √α) * Real.exp (a ^ 2 / (4 * α)) := by ring
    dsimp [M_bound]; linarith
  let F : ℕ → ℝ → ℝ≥0∞ := fun k ↦ (Ioc (0 : ℝ) k).indicator fun t ↦ ENNReal.ofReal (h t)
  have hF_meas : ∀ k, Measurable (F k) := fun k ↦
    (ENNReal.measurable_ofReal.comp (by dsimp [h]; fun_prop)).indicator measurableSet_Ioc
  have hF_mono : Monotone F := fun j k hjk t ↦ by
    by_cases ht1 : t ∈ Ioc (0 : ℝ) j
    · have ht2 : t ∈ Ioc (0 : ℝ) k := Ioc_subset_Ioc_right (Nat.cast_le.mpr hjk) ht1
      simp [F, ht1, ht2]
    · simp [F, ht1]
  have hF_sup : (fun t ↦ ⨆ k : ℕ, F k t) =
      (Ioi (0 : ℝ)).indicator fun t ↦ ENNReal.ofReal (h t) := by
    ext t
    by_cases ht : 0 < t
    · obtain ⟨k, htk⟩ := exists_nat_ge t
      rw [indicator_of_mem ht]
      refine le_antisymm (iSup_le fun j ↦ ?_) (le_iSup_of_le k (by simp [F, ht, htk]))
      by_cases hj : t ≤ j <;> simp [F, ht, hj]
    · simp [F, ht]
  rw [← lintegral_indicator measurableSet_Ioi, ← hF_sup, lintegral_iSup hF_meas hF_mono]
  exact iSup_le fun k ↦ (lintegral_indicator measurableSet_Ioc _).trans_le (hIoc_le k)

/-- One-dimensional half-line Laplace-Gaussian integral upper bound: for $a, b \ge 0$ and $b < c$,
$\int_0^\infty (2 b t + a) e^{a t + b t^2} e^{-c t^2}\,dt \le
\frac{b}{c - b} + \frac{c a}{c - b} \frac{\sqrt{\pi}}{\sqrt{c - b}} e^{a^2 / (4 (c - b))}$. -/
theorem setIntegral_linear_mul_exp_quadratic_Ioi_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbc : b < c) :
    ∫ t in Ioi (0 : ℝ), (2 * b * t + a) * Real.exp (a * t + b * t ^ 2) * Real.exp (-c * t ^ 2) ≤
      b / (c - b) + c * a / (c - b) * (√Real.pi / √(c - b)) *
        Real.exp (a ^ 2 / (4 * (c - b))) := by
  let f : ℝ → ℝ :=
    fun t ↦ (2 * b * t + a) * Real.exp (a * t + b * t ^ 2) * Real.exp (-c * t ^ 2)
  have hf_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
      have := ht.le; dsimp [f]; positivity
  have hM_nn : 0 ≤ b / (c - b) + c * a / (c - b) * (√Real.pi / √(c - b)) *
      Real.exp (a ^ 2 / (4 * (c - b))) := by
    have : 0 < c - b := sub_pos.mpr hbc
    have : 0 ≤ c := hb.trans hbc.le
    positivity
  rw [integral_eq_lintegral_of_nonneg_ae hf_nn
    (by dsimp [f]; fun_prop : Continuous f).aestronglyMeasurable]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_linear_mul_exp_quadratic_Ioi_le ha hb hbc)
  rwa [ENNReal.toReal_ofReal hM_nn] at hreal

private lemma lintegral_exp_sub_one_le_of_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbc : b < c)
    (htail : ∀ u, 0 ≤ u → μ.real {ω | u < |Z ω|} ≤ 2 * Real.exp (-c * u ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * |Z ω| + b * (Z ω) ^ 2) - 1) ∂μ ≤
      ENNReal.ofReal (2 * (b / (c - b) +
        c * a / (c - b) * (√Real.pi / √(c - b)) * Real.exp (a ^ 2 / (4 * (c - b))))) := by
  let g : ℝ → ℝ := fun t ↦ (2 * b * t + a) * Real.exp (a * t + b * t ^ 2)
  have hg_int : ∀ t > 0, IntervalIntegrable g volume 0 t := fun t _ ↦
    (by dsimp [g]; fun_prop : Continuous g).intervalIntegrable _ _
  have hg_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ g t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by
      have := ht.le; dsimp [g]; positivity
  have hftc : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, g t = Real.exp (a * x + b * x ^ 2) - 1 := fun x ↦ by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_exp_linear_add_sq a b t)
      ((by dsimp [g]; fun_prop : Continuous g).intervalIntegrable _ _)]
    simp
  have hlayer := lintegral_comp_eq_lintegral_meas_lt_mul μ
    (ae_of_all _ fun ω ↦ abs_nonneg (Z ω)) (continuous_abs.measurable.comp hZ).aemeasurable
    hg_int hg_nn
  simp_rw [hftc, sq_abs] at hlayer
  rw [hlayer, ENNReal.ofReal_mul zero_le_two]
  have hm_rhs : Measurable fun t : ℝ ↦ ENNReal.ofReal
      ((2 * b * t + a) * Real.exp (a * t + b * t ^ 2) * Real.exp (-c * t ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hstep1 : ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < |Z ω|} * ENNReal.ofReal (g t) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal 2 * ENNReal.ofReal
        ((2 * b * t + a) * Real.exp (a * t + b * t ^ 2) * Real.exp (-c * t ^ 2)) := by
    refine setLIntegral_mono (measurable_const.mul hm_rhs) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.out.le
    have hgt_nn : 0 ≤ g t := by dsimp [g]; positivity
    rw [← ofReal_measureReal (μ := μ) (s := {ω | t < |Z ω|}),
      ← ENNReal.ofReal_mul measureReal_nonneg, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (htail t ht0) hgt_nn).trans_eq
      (by dsimp [g]; ring))
  refine hstep1.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (lintegral_linear_mul_exp_quadratic_Ioi_le ha hb hbc) _

/-- Integrability of $\exp(a |Z| + b Z^2)$ on any probability space whenever $|Z|$ satisfies the
sub-Gaussian tail bound $\mu\{|Z| > u\} \le 2 e^{-c u^2}$ for all $u \ge 0$ with $0 \le a$,
$0 \le b < c$. -/
theorem integrable_exp_linear_add_sq_of_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbc : b < c)
    (htail : ∀ u, 0 ≤ u → μ.real {ω | u < |Z ω|} ≤ 2 * Real.exp (-c * u ^ 2)) :
    Integrable (fun ω ↦ Real.exp (a * |Z ω| + b * (Z ω) ^ 2)) μ := by
  have hsub_nn : ∀ ω : Ω, 0 ≤ Real.exp (a * |Z ω| + b * (Z ω) ^ 2) - 1 := fun ω ↦ by
    refine sub_nonneg.mpr ?_
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by have := abs_nonneg (Z ω); have := sq_nonneg (Z ω); positivity)
  have hsub_int : Integrable (fun ω ↦ Real.exp (a * |Z ω| + b * (Z ω) ^ 2) - 1) μ := by
    refine ⟨((Real.continuous_exp.measurable.comp
      ((measurable_const.mul (continuous_abs.measurable.comp hZ)).add
        (measurable_const.mul (hZ.pow_const 2)))).sub measurable_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hsub_nn)]
    exact (lintegral_exp_sub_one_le_of_subgaussian_tail μ hZ ha hb hbc htail).trans_lt
      ENNReal.ofReal_lt_top
  exact (hsub_int.add (integrable_const (1 : ℝ))).congr (ae_of_all _ fun ω ↦ sub_add_cancel _ _)

/-- Sub-Gaussian tail-to-exponential-moment bound: if $Z$ satisfies
$\mu\{|Z| > u\} \le 2 e^{-c u^2}$ for all $u \ge 0$ with $0 \le a$, $0 \le b < c$, then
$\int \exp(a |Z| + b Z^2)\,d\mu \le 1 + \frac{2 b}{c - b} +
\frac{2 c a}{c - b} \frac{\sqrt{\pi}}{\sqrt{c - b}} \exp(\frac{a^2}{4 (c - b)})$. -/
theorem integral_exp_linear_add_sq_le_of_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbc : b < c)
    (htail : ∀ u, 0 ≤ u → μ.real {ω | u < |Z ω|} ≤ 2 * Real.exp (-c * u ^ 2)) :
    ∫ ω, Real.exp (a * |Z ω| + b * (Z ω) ^ 2) ∂μ ≤
      1 + 2 * b / (c - b) +
        2 * c * a / (c - b) * (√Real.pi / √(c - b)) * Real.exp (a ^ 2 / (4 * (c - b))) := by
  have hsub_int : Integrable (fun ω ↦ Real.exp (a * |Z ω| + b * (Z ω) ^ 2) - 1) μ :=
    (integrable_exp_linear_add_sq_of_subgaussian_tail μ hZ ha hb hbc htail).sub (integrable_const 1)
  have hsplit : ∫ ω, Real.exp (a * |Z ω| + b * (Z ω) ^ 2) ∂μ =
      1 + ∫ ω, (Real.exp (a * |Z ω| + b * (Z ω) ^ 2) - 1) ∂μ := by
    have h := integral_sub (integrable_exp_linear_add_sq_of_subgaussian_tail μ hZ ha hb hbc htail)
      (integrable_const 1)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h; linarith
  have hsub_nn : 0 ≤ᵐ[μ] fun ω ↦ Real.exp (a * |Z ω| + b * (Z ω) ^ 2) - 1 :=
    ae_of_all _ fun ω ↦ sub_nonneg.mpr <| Real.exp_zero ▸
      Real.exp_le_exp.mpr (by have := abs_nonneg (Z ω); have := sq_nonneg (Z ω); positivity)
  rw [hsplit, integral_eq_lintegral_of_nonneg_ae hsub_nn hsub_int.aestronglyMeasurable]
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hc : 0 ≤ c := hb.trans hbc.le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (lintegral_exp_sub_one_le_of_subgaussian_tail μ hZ ha hb hbc htail)
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith [show 1 + 2 * (b / (c - b) +
      c * a / (c - b) * (√Real.pi / √(c - b)) * Real.exp (a ^ 2 / (4 * (c - b)))) =
      1 + 2 * b / (c - b) +
        2 * c * a / (c - b) * (√Real.pi / √(c - b)) * Real.exp (a ^ 2 / (4 * (c - b))) by ring]

/-- Purely quadratic ($a = 0$) sub-Gaussian exponential-moment corollary: if
$\mu\{|Z| > u\} \le 2 e^{-c u^2}$ for all $u \ge 0$ with $0 \le b < c$, then
$\int \exp(b Z^2)\,d\mu \le 1 + 2 b / (c - b)$. -/
theorem integral_exp_sq_le_of_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z) {b c : ℝ}
    (hb : 0 ≤ b) (hbc : b < c)
    (htail : ∀ u, 0 ≤ u → μ.real {ω | u < |Z ω|} ≤ 2 * Real.exp (-c * u ^ 2)) :
    ∫ ω, Real.exp (b * (Z ω) ^ 2) ∂μ ≤ 1 + 2 * b / (c - b) := by
  simpa using integral_exp_linear_add_sq_le_of_subgaussian_tail μ hZ le_rfl hb hbc htail

/-- Integrability of $\exp(b Z^2)$ under a sub-Gaussian tail bound with $0 \le b < c$. -/
theorem integrable_exp_sq_of_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Measurable Z) {b c : ℝ}
    (hb : 0 ≤ b) (hbc : b < c)
    (htail : ∀ u, 0 ≤ u → μ.real {ω | u < |Z ω|} ≤ 2 * Real.exp (-c * u ^ 2)) :
    Integrable (fun ω ↦ Real.exp (b * (Z ω) ^ 2)) μ := by
  simpa using integrable_exp_linear_add_sq_of_subgaussian_tail μ hZ le_rfl hb hbc htail

end SubgaussianMoments

end Papers.arxiv_2404_03534
