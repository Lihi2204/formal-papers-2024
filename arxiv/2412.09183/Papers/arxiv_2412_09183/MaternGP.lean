module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Long, Coralia Cartis, Paz Fink Shustin,
   "Dimensionality Reduction Techniques for Global Bayesian Optimisation", arXiv:2412.09183 (v1),
   https://arxiv.org/abs/2412.09183. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Analysis.SpecialFunctions.MaternKernel
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import PaperLib.Statistics.Bayesian.ExpectedImprovement

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Statistics.Bayesian.OrdinaryKriging
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Global Optimization Problem, Matérn-$5/2$ Gaussian Process Posterior, and Expected Improvement

This module formalizes under standard Lean axioms the global optimization problem, the
Matérn-$5/2$ covariance kernel, Gaussian Process posterior inference, and the Expected Improvement
acquisition function from Sections 1 and 2 of Long, Cartis, and Shustin (`arXiv:2412.09183v1`).

## Main declarations

* `Papers.arxiv_2412_09183.globalOptimum`, `globalOptimum_def`, `globalOptimum_le`,
  `le_globalOptimum`, `globalOptimum_eq_of_isMinOn`, `isMinOn_iff_eq_globalOptimum`,
  `exists_eq_globalOptimum_of_isCompact`: optimal value $f^\ast = \inf_{x \in S} f(x)$ and
  Weierstrass attainment on nonempty compact subsets of $\mathbb{R}^D$.
* `Papers.arxiv_2412_09183.besselK_five_halves`, `maternCorrelation_five_halves`,
  `maternProfile_five_halves`, `matern52Kernel`, `matern52Kernel_eq_closed_form`,
  `matern52Kernel_pos`, `matern52Kernel_le`, `continuous_matern52Kernel`,
  `isStrictlyPosDefKernel_matern52Kernel`: closed-form modified Bessel and Matérn-$5/2$ correlation
  identities, scaled isotropic Matérn-$5/2$ covariance kernel, continuity, and strict positive
  definiteness via inverse-gamma Gaussian scale mixtures.
* `Papers.arxiv_2412_09183.gpCovMatrix`, `gpCrossCov`, `gpPosteriorMean`, `gpPosteriorVar`,
  `gpPosteriorStd`, `gpPosteriorLaw`, `posDef_gpCovMatrix`, `isSymm_gpCovMatrix`,
  `isUnit_gpCovMatrix`, `gpPosteriorMean_eq_transpose_form`, `gpPosteriorMean_sample`,
  `gpPosteriorVar_sample`, `gpPosteriorStd_sample`, `gpPosteriorLaw_sample`,
  `gpPosteriorVar_nonneg`, `gpPosteriorVar_le`, `gpPosteriorVar_pos_of_notMem_range`,
  `gpPosteriorStd_pos_of_notMem_range`, `continuous_gpPosteriorMean`, `continuous_gpPosteriorVar`,
  `continuous_gpPosteriorStd`: Gaussian Process posterior mean, variance, standard deviation, and
  conditional Gaussian law, interpolation, Schur-complement positivity, and continuity.
* `Papers.arxiv_2412_09183.gpExpectedImprovementMax`, `gpExpectedImprovementMin`,
  `gpExpectedImprovementMax_eq_integral`, `gpExpectedImprovementMin_eq_integral`,
  `gpExpectedImprovementMin_neg`, `continuousOn_expectedImprovement`,
  `continuous_expectedImprovement`, `continuous_gpExpectedImprovementMax`,
  `continuous_gpExpectedImprovementMin`, `gpExpectedImprovementMax_sample_eq_zero`,
  `gpExpectedImprovementMin_sample_eq_zero`, `gpExpectedImprovementMax_pos_of_notMem_range`,
  `gpExpectedImprovementMin_pos_of_notMem_range`, `exists_isMaxOn_gpExpectedImprovementMax`,
  `exists_isMaxOn_gpExpectedImprovementMin`, `notMem_range_of_isMaxOn_gpExpectedImprovementMax`,
  `notMem_range_of_isMaxOn_gpExpectedImprovementMin`: Expected Improvement under maximization and
  minimization conventions, conditional Gaussian expectation identities, sign duality, continuity,
  compactness attainment, and automatic novelty of acquisition maximizers.

## Source correspondence

* `main.tex`, Section 1 (`\label{main problem}`, lines 50–55):
  Problem `(P)`, $f^\ast = \min_{\mathbf{x} \in \mathcal{X}} f(\mathbf{x})$ over
  $\mathcal{X} \subseteq \mathbb{R}^D$, formalized by `globalOptimum` and
  `exists_eq_globalOptimum_of_isCompact`.
* `main.tex`, Abstract, Section 1, and Section 2 (lines 41, 60,
  64–72): Matérn-$5/2$ kernel and Gaussian Process posterior distribution
  $F(\mathbf{x}) \sim \mathcal{N}(\mu(\mathbf{x} \mid \mathcal{D}_n),
  \sigma^2(\mathbf{x} \mid \mathcal{D}_n))$, formalized by `besselK_five_halves`,
  `maternCorrelation_five_halves`, `maternProfile_five_halves`, `matern52Kernel`,
  `isStrictlyPosDefKernel_matern52Kernel`, `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorStd`,
  `gpPosteriorLaw`, and `gpPosteriorMean_eq_transpose_form`.
* `main.tex`, Section 2 (lines 73–76): Expected Improvement
  $u(\mathbf{x} \mid \mathcal{D}_n) = \mathbb{E}[\max\{F(\mathbf{x}) - f_n^\ast, 0\} \mid
  \mathcal{D}_n]$ and its minimization counterpart for `(P)`, formalized by
  `gpExpectedImprovementMax`, `gpExpectedImprovementMin`, `gpExpectedImprovementMax_eq_integral`,
  `gpExpectedImprovementMin_eq_integral`, `gpExpectedImprovementMin_neg`,
  `exists_isMaxOn_gpExpectedImprovementMax`, `exists_isMaxOn_gpExpectedImprovementMin`,
  `notMem_range_of_isMaxOn_gpExpectedImprovementMax`, and
  `notMem_range_of_isMaxOn_gpExpectedImprovementMin`.

## Formalization Notes

None in the Gaussian Process and Expected Improvement preliminaries; Section 2 states Expected
Improvement in maximization sign convention ($f_n^\ast = \max_{m \le n} f(\mathbf{x}_m)$) alongside
the minimization problem `(P)`, and both conventions plus their exact sign duality
`gpExpectedImprovementMin_neg` are formalized here.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Matrix NNReal Real Topology

namespace Papers.arxiv_2412_09183

/-! ### Global optimization problem and Weierstrass attainment -/

/-- Optimal value $f^\ast = \inf_{x \in S} f(x)$ of $f$ over a feasible set $S$. -/
def globalOptimum {X : Type*} (f : X → ℝ) (S : Set X) : ℝ := sInf (f '' S)

/-- Definitional formula for `globalOptimum`. -/
theorem globalOptimum_def {X : Type*} (f : X → ℝ) (S : Set X) :
    globalOptimum f S = sInf (f '' S) := by rfl

/-- Over a singleton feasible set $\{x\}$, the global optimum equals $f(x)$. -/
@[simp, grind =] theorem globalOptimum_singleton {X : Type*} (f : X → ℝ) (x : X) :
    globalOptimum f {x} = f x := by simp [globalOptimum_def]

/-- Lower-bound property of `globalOptimum` at any $x \in S$ when $f(S)$ is bounded below. -/
theorem globalOptimum_le {X : Type*} {f : X → ℝ} {S : Set X} (hbdd : BddBelow (f '' S)) {x : X}
    (hx : x ∈ S) : globalOptimum f S ≤ f x := csInf_le hbdd ⟨x, hx, rfl⟩

/-- Greatest-lower-bound property of `globalOptimum` on any nonempty feasible set $S$. -/
theorem le_globalOptimum {X : Type*} {f : X → ℝ} {S : Set X} (hne : S.Nonempty) {c : ℝ}
    (hc : ∀ x ∈ S, c ≤ f x) : c ≤ globalOptimum f S :=
  le_csInf (hne.image f) fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hc x hx

/-- Domain monotonicity of `globalOptimum` under subset inclusion $T \subseteq S$. -/
theorem globalOptimum_mono_set {X : Type*} {f : X → ℝ} {S T : Set X} (hT : T.Nonempty)
    (hbdd : BddBelow (f '' S)) (hTS : T ⊆ S) :
    globalOptimum f S ≤ globalOptimum f T := csInf_le_csInf hbdd (hT.image f) (image_mono hTS)

/-- If $x \in S$ is a global minimizer of $f$ on $S$, then `globalOptimum f S` equals $f(x)$. -/
theorem globalOptimum_eq_of_isMinOn {X : Type*} {f : X → ℝ} {S : Set X} {x : X} (hx : x ∈ S)
    (hmin : IsMinOn f S x) : globalOptimum f S = f x :=
  have hbdd : BddBelow (f '' S) := ⟨f x, by rintro _ ⟨y, hy, rfl⟩; exact isMinOn_iff.mp hmin y hy⟩
  le_antisymm (globalOptimum_le hbdd hx) (le_globalOptimum ⟨x, hx⟩ (isMinOn_iff.mp hmin))

/-- Characterization of global minimizers $x \in S$ via equality with `globalOptimum f S`. -/
theorem isMinOn_iff_eq_globalOptimum {X : Type*} {f : X → ℝ} {S : Set X} (hbdd : BddBelow (f '' S))
    {x : X} (hx : x ∈ S) : IsMinOn f S x ↔ f x = globalOptimum f S :=
  ⟨fun hmin ↦ (globalOptimum_eq_of_isMinOn hx hmin).symm,
    fun heq ↦ isMinOn_iff.mpr fun _ hy ↦ heq ▸ globalOptimum_le hbdd hy⟩

/-- Weierstrass attainment for continuous minimization on compact $S \subseteq \mathbb{R}^D$. -/
theorem exists_eq_globalOptimum_of_isCompact {D : ℕ} {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin D))} (hne : S.Nonempty) (hcomp : IsCompact S)
    (hcont : ContinuousOn f S) :
    ∃ xStar ∈ S, f xStar = globalOptimum f S ∧ IsMinOn f S xStar := by
  obtain ⟨xStar, hxStar, hmin⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨xStar, hxStar, (globalOptimum_eq_of_isMinOn hxStar hmin).symm, hmin⟩

/-! ### Closed-form and strictly positive-definite Matérn-$5/2$ kernel -/

/-- Closed form of Macdonald's modified Bessel function at order $\nu = 5 / 2$ for $x > 0$. -/
theorem besselK_five_halves {x : ℝ} (hx : 0 < x) :
    Real.besselK (5 / 2) x =
      Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x) * (1 + 3 / x + 3 / x ^ 2) := by
  have hrec := Real.besselK_add_one_sub_besselK_sub_one (3 / 2) hx
  rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by ring, show (3 / 2 : ℝ) - 1 = 1 / 2 by ring,
    Real.besselK_one_half hx, Real.besselK_three_halves hx] at hrec
  have hrat : (1 : ℝ) + 2 * (3 / 2) / x * (1 + 1 / x) = 1 + 3 / x + 3 / x ^ 2 := by
    field_simp [hx.ne']; ring
  linear_combination hrec - Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x) * hrat

/-- Closed-form isotropic Matérn correlation at smoothness $\nu = 5 / 2$ for $a > 0$. -/
theorem maternCorrelation_five_halves {E : Type*} [NormedAddCommGroup E] {a : ℝ} (ha : 0 < a)
    (h : E) : Real.maternCorrelation (5 / 2) a h =
      (1 + a * ‖h‖ + (a * ‖h‖) ^ 2 / 3) * Real.exp (-a * ‖h‖) := by
  by_cases hh : h = 0
  · simp [hh]
  · rw [Real.maternCorrelation_of_ne_zero _ _ hh]
    set x : ℝ := a * ‖h‖
    have hx : 0 < x := mul_pos ha (norm_pos_iff.mpr hh)
    have hγ : Real.Gamma (5 / 2 : ℝ) = 3 * Real.sqrt Real.pi / 4 := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring
    have h2 : (2 : ℝ) ^ (1 - (5 / 2 : ℝ)) = (2 * Real.sqrt 2)⁻¹ := by
      rw [show (1 : ℝ) - 5 / 2 = -(1 + 1 / 2) by ring, Real.rpow_neg zero_le_two,
        Real.rpow_add two_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hx52 : x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
      rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_natCast,
        ← Real.sqrt_eq_rpow]
    rw [besselK_five_halves hx, hγ, h2, hx52]
    have hsq : ((2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt Real.pi / 4) * Real.sqrt x *
        Real.sqrt (Real.pi / (2 * x))) ^ 2 = (1 / 3 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, inv_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt zero_le_two,
        Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hx.le, Real.sq_sqrt (by positivity)]
      field_simp [Real.pi_ne_zero, hx.ne']; ring
    have hprod : (2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt Real.pi / 4) * Real.sqrt x *
        Real.sqrt (Real.pi / (2 * x)) = 1 / 3 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    have hxmul : (1 / 3 : ℝ) * x ^ 2 * (1 + 3 / x + 3 / x ^ 2) = 1 + x + x ^ 2 / 3 := by
      field_simp [hx.ne']; ring
    calc (2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt Real.pi / 4) * (x ^ 2 * Real.sqrt x) *
          (Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x) * (1 + 3 / x + 3 / x ^ 2))
        = ((2 * Real.sqrt 2)⁻¹ / (3 * Real.sqrt Real.pi / 4) * Real.sqrt x *
            Real.sqrt (Real.pi / (2 * x))) * x ^ 2 * (1 + 3 / x + 3 / x ^ 2) * Real.exp (-x) := by
          ring
      _ = (1 + a * ‖h‖ + (a * ‖h‖) ^ 2 / 3) * Real.exp (-a * ‖h‖) := by
          rw [hprod, hxmul]; simp [x, neg_mul]

/-- Closed-form unit-scale Matérn profile at smoothness $\nu = 5 / 2$. -/
theorem maternProfile_five_halves (r : ℝ) :
    Real.maternProfile (5 / 2) r =
      (1 + Real.sqrt 5 * |r| + 5 * r ^ 2 / 3) * Real.exp (-Real.sqrt 5 * |r|) := by
  by_cases hr : r = 0
  · simp [hr]
  · have hbridge : Real.maternProfile (5 / 2) r =
        Real.maternCorrelation (5 / 2) (Real.sqrt 5) r := by
      rw [Real.maternProfile_of_ne_zero _ hr, Real.maternCorrelation_of_ne_zero _ _ hr,
        Real.norm_eq_abs, show (2 : ℝ) * (5 / 2) = 5 by ring]
    rw [hbridge, maternCorrelation_five_halves (Real.sqrt_pos.mpr (by norm_num)) r,
      Real.norm_eq_abs, mul_pow, Real.sq_sqrt (by norm_num), sq_abs, neg_mul]

/-- Matérn-$5/2$ covariance kernel $k_{5/2}(x, x') = \sigma^2 M_{5/2}(\|x - x'\| / \ell)$. -/
def matern52Kernel {D : ℕ} (σSq ℓ : ℝ) (x x' : EuclideanSpace ℝ (Fin D)) : ℝ :=
  σSq * Real.maternProfile (5 / 2) (‖x - x'‖ / ℓ)

/-- Definitional formula for `matern52Kernel`. -/
theorem matern52Kernel_def {D : ℕ} (σSq ℓ : ℝ) (x x' : EuclideanSpace ℝ (Fin D)) :
    matern52Kernel σSq ℓ x x' = σSq * Real.maternProfile (5 / 2) (‖x - x'‖ / ℓ) := by rfl

/-- Diagonal evaluation $k_{5/2}(x, x) = \sigma^2$. -/
@[simp, grind =] theorem matern52Kernel_self {D : ℕ} (σSq ℓ : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    matern52Kernel σSq ℓ x x = σSq := by simp [matern52Kernel_def]

/-- Symmetry $k_{5/2}(x, x') = k_{5/2}(x', x)$. -/
theorem matern52Kernel_symm {D : ℕ} (σSq ℓ : ℝ) (x x' : EuclideanSpace ℝ (Fin D)) :
    matern52Kernel σSq ℓ x x' = matern52Kernel σSq ℓ x' x := by
  rw [matern52Kernel_def, matern52Kernel_def, norm_sub_rev]

/-- Explicit polynomial-exponential closed form of `matern52Kernel` for $\ell > 0$. -/
theorem matern52Kernel_eq_closed_form {D : ℕ} (σSq : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (x x' : EuclideanSpace ℝ (Fin D)) :
    matern52Kernel σSq ℓ x x' =
      σSq * (1 + Real.sqrt 5 * ‖x - x'‖ / ℓ + 5 * ‖x - x'‖ ^ 2 / (3 * ℓ ^ 2)) *
        Real.exp (-Real.sqrt 5 * ‖x - x'‖ / ℓ) := by
  rw [matern52Kernel_def, maternProfile_five_halves,
    abs_of_nonneg (div_nonneg (norm_nonneg _) hℓ.le), ← mul_div_assoc (Real.sqrt 5) ‖x - x'‖ ℓ,
    ← mul_div_assoc (-Real.sqrt 5) ‖x - x'‖ ℓ,
    show 5 * (‖x - x'‖ / ℓ) ^ 2 / 3 = 5 * ‖x - x'‖ ^ 2 / (3 * ℓ ^ 2) by
      rw [div_pow, mul_div_assoc', div_div, mul_comm (ℓ ^ 2) 3], mul_assoc]

/-- Strict pointwise positivity of `matern52Kernel` for $\sigma^2 > 0$ and $\ell > 0$. -/
theorem matern52Kernel_pos {D : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    (x x' : EuclideanSpace ℝ (Fin D)) : 0 < matern52Kernel σSq ℓ x x' := by
  rw [matern52Kernel_eq_closed_form σSq hℓ x x']; positivity

/-- Uniform upper bound $k_{5/2}(x, x') \le \sigma^2$ for $\sigma^2 \ge 0$. -/
theorem matern52Kernel_le {D : ℕ} {σSq : ℝ} (hσ : 0 ≤ σSq) (ℓ : ℝ)
    (x x' : EuclideanSpace ℝ (Fin D)) : matern52Kernel σSq ℓ x x' ≤ σSq :=
  matern52Kernel_def σSq ℓ x x' ▸
    mul_le_of_le_one_right hσ (Real.maternProfile_le_one (by norm_num) _)

/-- Joint continuity of `matern52Kernel` on $\mathbb{R}^D \times \mathbb{R}^D$. -/
theorem continuous_matern52Kernel {D : ℕ} (σSq ℓ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      matern52Kernel σSq ℓ p.1 p.2) :=
  continuous_const.mul ((Real.continuous_maternProfile (by norm_num)).comp
    (((continuous_fst.sub continuous_snd).norm).div_const ℓ))

/-- Strict positive definiteness of `matern52Kernel` on $\mathbb{R}^D$ for $\sigma^2, \ell > 0$. -/
theorem isStrictlyPosDefKernel_matern52Kernel {D : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ) :
    Matrix.IsStrictlyPosDefKernel (matern52Kernel (D := D) σSq ℓ) := by
  rw [Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨matern52Kernel_symm σSq ℓ, fun N x hx c hc ↦ ?_⟩
  have hν : (0 : ℝ) < 5 / 2 := by norm_num
  let g : Fin (N + 1) → Fin (N + 1) → ℝ → ℝ := fun j k a ↦
    c j * c k * (Real.exp (-a * (‖x j - x k‖ / ℓ) ^ 2) * Real.maternMixingDensity (5 / 2) a)
  have hg_int : ∀ j k, IntegrableOn (g j k) (Ioi 0) := fun j k ↦
    (Real.integrableOn_exp_neg_mul_maternMixingDensity_Ioi (5 / 2)
      (‖x j - x k‖ / ℓ)).const_mul (c j * c k)
  let F : ℝ → ℝ := fun a ↦ ∑ j, ∑ k, g j k a
  have hF_int : IntegrableOn F (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int j k
  have hquad : (∑ j, ∑ k, c j * c k * matern52Kernel σSq ℓ (x j) (x k)) =
      σSq * ∫ a in Ioi (0 : ℝ), F a := by
    calc ∑ j, ∑ k, c j * c k * matern52Kernel σSq ℓ (x j) (x k)
        = ∑ j, ∑ k, σSq * ∫ a in Ioi (0 : ℝ), g j k a :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [matern52Kernel_def, Real.maternProfile_eq_integral_exp_mul_maternMixingDensity hν,
              show g j k = fun a ↦ (c j * c k) *
                (Real.exp (-a * (‖x j - x k‖ / ℓ) ^ 2) * Real.maternMixingDensity (5 / 2) a)
                from rfl, integral_const_mul]; ring
      _ = σSq * ∑ j, ∑ k, ∫ a in Ioi (0 : ℝ), g j k a := by simp_rw [← Finset.mul_sum]
      _ = σSq * ∑ j, ∫ a in Ioi (0 : ℝ), ∑ k, g j k a :=
          congrArg _ (Finset.sum_congr rfl fun j _ ↦
            (integral_finsetSum _ fun k _ ↦ hg_int j k).symm)
      _ = σSq * ∫ a in Ioi (0 : ℝ), F a :=
          congrArg _
            (integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hg_int j k).symm
  rw [hquad]; refine mul_pos hσ ?_
  have hF_pos : ∀ a ∈ Ioi (0 : ℝ), 0 < F a := fun a (ha : 0 < a) ↦ by
    have hgauss := (Matrix.isStrictlyPosDefKernel_iff.mp
      (RadialBasis.isStrictlyPosDefKernel_gaussianKernel
        (V := EuclideanSpace ℝ (Fin D)) (t := a / ℓ ^ 2) (by positivity))).2 N x hx c hc
    have hF_eq : F a = Real.maternMixingDensity (5 / 2) a *
        ∑ j, ∑ k, c j * c k * RadialBasis.gaussianKernel (a / ℓ ^ 2) (x j) (x k) := by
      simp only [F, g, Finset.mul_sum, RadialBasis.gaussianKernel_def]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show -a * (‖x j - x k‖ / ℓ) ^ 2 = -(a / ℓ ^ 2) * ‖x j - x k‖ ^ 2 by ring]; ring
    exact hF_eq ▸ mul_pos (Real.maternMixingDensity_pos hν ha) hgauss
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun a ha ↦ (hF_pos a ha).le) hF_int]
  exact (by simp [Real.volume_Ioo] : (0 : ENNReal) < volume (Ioo (1 : ℝ) 2)).trans_le
    (measure_mono fun a ha ↦ ⟨(hF_pos a (lt_trans zero_lt_one ha.1)).ne',
      lt_trans zero_lt_one ha.1⟩)

/-! ### Gaussian Process posterior mean, variance, standard deviation, and conditional law -/

/-- Sample covariance matrix $K_{\mathbf{F}_{1:n}\mathbf{F}_{1:n}}$ at training inputs $x$. -/
def gpCovMatrix {D n : ℕ} (σSq ℓ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ matern52Kernel σSq ℓ (x i) (x j)

/-- Definitional formula for `gpCovMatrix`. -/
theorem gpCovMatrix_def {D n : ℕ} (σSq ℓ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    gpCovMatrix σSq ℓ x = Matrix.of fun i j ↦ matern52Kernel σSq ℓ (x i) (x j) := by rfl

/-- Entrywise evaluation of `gpCovMatrix`. -/
@[simp, grind =] theorem gpCovMatrix_apply {D n : ℕ} (σSq ℓ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (i j : Fin n) :
    gpCovMatrix σSq ℓ x i j = matern52Kernel σSq ℓ (x i) (x j) := by rfl

/-- Cross-covariance vector $K_{\mathbf{F}_{1:n} F(z)} \in \mathbb{R}^n$ at query point $z$. -/
def gpCrossCov {D n : ℕ} (σSq ℓ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin D)) : Fin n → ℝ := fun i ↦ matern52Kernel σSq ℓ (x i) z

/-- Definitional formula for `gpCrossCov`. -/
theorem gpCrossCov_def {D n : ℕ} (σSq ℓ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin D)) :
    gpCrossCov σSq ℓ x z = fun i ↦ matern52Kernel σSq ℓ (x i) z := by rfl

/-- Coordinatewise evaluation of `gpCrossCov`. -/
@[simp, grind =] theorem gpCrossCov_apply {D n : ℕ} (σSq ℓ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (z : EuclideanSpace ℝ (Fin D)) (i : Fin n) :
    gpCrossCov σSq ℓ x z i = matern52Kernel σSq ℓ (x i) z := by rfl

/-- Gaussian Process posterior predictive mean $\mu(z \mid \mathcal{D}_n)$. -/
def gpPosteriorMean {D n : ℕ} (σSq ℓ : ℝ) (m0 : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin D)) : ℝ :=
  m0 z + dotProduct (gpCrossCov σSq ℓ x z) ((gpCovMatrix σSq ℓ x)⁻¹ *ᵥ (y - fun i ↦ m0 (x i)))

/-- Definitional formula for `gpPosteriorMean`. -/
theorem gpPosteriorMean_def {D n : ℕ} (σSq ℓ : ℝ) (m0 : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin D)) :
    gpPosteriorMean σSq ℓ m0 x y z =
      m0 z + dotProduct (gpCrossCov σSq ℓ x z)
        ((gpCovMatrix σSq ℓ x)⁻¹ *ᵥ (y - fun i ↦ m0 (x i))) := by rfl

/-- Gaussian Process posterior predictive variance $\sigma^2(z \mid \mathcal{D}_n)$. -/
def gpPosteriorVar {D n : ℕ} (σSq ℓ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin D)) : ℝ :=
  matern52Kernel σSq ℓ z z -
    dotProduct (gpCrossCov σSq ℓ x z) ((gpCovMatrix σSq ℓ x)⁻¹ *ᵥ gpCrossCov σSq ℓ x z)

/-- Definitional formula for `gpPosteriorVar`. -/
theorem gpPosteriorVar_def {D n : ℕ} (σSq ℓ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin D)) :
    gpPosteriorVar σSq ℓ x z =
      matern52Kernel σSq ℓ z z - dotProduct (gpCrossCov σSq ℓ x z)
        ((gpCovMatrix σSq ℓ x)⁻¹ *ᵥ gpCrossCov σSq ℓ x z) := by rfl

/-- Gaussian Process posterior predictive standard deviation $\sigma(z \mid \mathcal{D}_n)$. -/
def gpPosteriorStd {D n : ℕ} (σSq ℓ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin D)) : ℝ := Real.sqrt (gpPosteriorVar σSq ℓ x z)

/-- Definitional formula for `gpPosteriorStd`. -/
theorem gpPosteriorStd_def {D n : ℕ} (σSq ℓ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin D)) :
    gpPosteriorStd σSq ℓ x z = Real.sqrt (gpPosteriorVar σSq ℓ x z) := by rfl

/-- Nonnegativity of `gpPosteriorStd` at every query point. -/
theorem gpPosteriorStd_nonneg {D n : ℕ} (σSq ℓ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D))
    (z : EuclideanSpace ℝ (Fin D)) : 0 ≤ gpPosteriorStd σSq ℓ x z := Real.sqrt_nonneg _

/-- Conditional Gaussian posterior law $\mathcal{N}(\mu(z), \sigma^2(z))$ on $\mathbb{R}$. -/
def gpPosteriorLaw {D n : ℕ} (σSq ℓ : ℝ) (m0 : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ)
    (z : EuclideanSpace ℝ (Fin D)) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (gpPosteriorMean σSq ℓ m0 x y z)
    (Real.toNNReal (gpPosteriorVar σSq ℓ x z))

/-- Definitional formula for `gpPosteriorLaw`. -/
theorem gpPosteriorLaw_def {D n : ℕ} (σSq ℓ : ℝ) (m0 : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin D)) :
    gpPosteriorLaw σSq ℓ m0 x y z =
      ProbabilityTheory.gaussianReal (gpPosteriorMean σSq ℓ m0 x y z)
        (Real.toNNReal (gpPosteriorVar σSq ℓ x z)) := by rfl

/-- `gpPosteriorLaw` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureGpPosteriorLaw {D n : ℕ} (σSq ℓ : ℝ)
    (m0 : EuclideanSpace ℝ (Fin D) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ)
    (z : EuclideanSpace ℝ (Fin D)) : IsProbabilityMeasure (gpPosteriorLaw σSq ℓ m0 x y z) := by
  rw [gpPosteriorLaw_def]; infer_instance

/-- Symmetry of the GP covariance matrix `gpCovMatrix`. -/
theorem isSymm_gpCovMatrix {D n : ℕ} (σSq ℓ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    (gpCovMatrix σSq ℓ x).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp [gpCovMatrix_apply, matern52Kernel_symm]

/-- Positive definiteness of `gpCovMatrix` at pairwise distinct sites when $\sigma^2, \ell > 0$. -/
theorem posDef_gpCovMatrix {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x) :
    (gpCovMatrix σSq ℓ x).PosDef :=
  (isStrictlyPosDefKernel_matern52Kernel hσ hℓ).posDef_of_injective hx

/-- Invertibility of `gpCovMatrix` at pairwise distinct sites when $\sigma^2 > 0$ and $\ell > 0$. -/
theorem isUnit_gpCovMatrix {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x) :
    IsUnit (gpCovMatrix σSq ℓ x) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (posDef_gpCovMatrix hσ hℓ hx).det_pos.ne'.isUnit

/-- Transpose-weight representation of the GP posterior mean. -/
theorem gpPosteriorMean_eq_transpose_form {D n : ℕ} (σSq ℓ : ℝ)
    (m0 : EuclideanSpace ℝ (Fin D) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ)
    (z : EuclideanSpace ℝ (Fin D)) :
    gpPosteriorMean σSq ℓ m0 x y z =
      m0 z + dotProduct ((gpCovMatrix σSq ℓ x)⁻¹ *ᵥ gpCrossCov σSq ℓ x z)
        (y - fun i ↦ m0 (x i)) := by
  have hinv_symm : (gpCovMatrix σSq ℓ x)⁻¹ᵀ = (gpCovMatrix σSq ℓ x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_gpCovMatrix σSq ℓ x).eq]
  rw [gpPosteriorMean_def]; congr 1; conv_rhs => rw [← hinv_symm]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Sign equivariance of `gpPosteriorMean` under simultaneous negation of `m0` and `y`. -/
@[simp, grind =] theorem gpPosteriorMean_neg {D n : ℕ} (σSq ℓ : ℝ)
    (m0 : EuclideanSpace ℝ (Fin D) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ)
    (z : EuclideanSpace ℝ (Fin D)) :
    gpPosteriorMean σSq ℓ (-m0) x (-y) z = -gpPosteriorMean σSq ℓ m0 x y z := by
  have hsub : (-y - fun i ↦ (-m0) (x i)) = -(y - fun i ↦ m0 (x i)) := by
    ext i; simp only [Pi.sub_apply, Pi.neg_apply]; ring
  rw [gpPosteriorMean_def, gpPosteriorMean_def, Pi.neg_apply, hsub, Matrix.mulVec_neg,
    dotProduct_neg]; ring

private lemma gpCovMatrix_inv_mulVec_crossCov_sample {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq)
    (hℓ : 0 < ℓ) {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x) (i : Fin n) :
    (gpCovMatrix σSq ℓ x)⁻¹ *ᵥ gpCrossCov σSq ℓ x (x i) = Pi.single i 1 := by
  have hdet : IsUnit (gpCovMatrix σSq ℓ x).det :=
    (posDef_gpCovMatrix hσ hℓ hx).det_pos.ne'.isUnit
  have hcol : gpCrossCov σSq ℓ x (x i) = gpCovMatrix σSq ℓ x *ᵥ Pi.single i 1 := by
    ext j; simp [Matrix.mulVec_single]
  rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Exact posterior mean interpolation at every observed training site $x_i$. -/
@[simp] theorem gpPosteriorMean_sample {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (m0 : EuclideanSpace ℝ (Fin D) → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    gpPosteriorMean σSq ℓ m0 x y (x i) = y i := by
  rw [gpPosteriorMean_eq_transpose_form, gpCovMatrix_inv_mulVec_crossCov_sample hσ hℓ hx i,
    single_dotProduct, one_mul, Pi.sub_apply]; ring

/-- Exact vanishing of the GP posterior variance at every observed training site $x_i$. -/
@[simp] theorem gpPosteriorVar_sample {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x) (i : Fin n) :
    gpPosteriorVar σSq ℓ x (x i) = 0 := by
  rw [gpPosteriorVar_def, gpCovMatrix_inv_mulVec_crossCov_sample hσ hℓ hx i, dotProduct_single,
    mul_one, gpCrossCov_apply, matern52Kernel_self, sub_self]

/-- Exact vanishing of the GP posterior standard deviation at every observed training site $x_i$. -/
@[simp] theorem gpPosteriorStd_sample {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x) (i : Fin n) :
    gpPosteriorStd σSq ℓ x (x i) = 0 := by
  rw [gpPosteriorStd_def, gpPosteriorVar_sample hσ hℓ hx i, Real.sqrt_zero]

/-- At an observed training site $x_i$, `gpPosteriorLaw` collapses to `Measure.dirac (y i)`. -/
theorem gpPosteriorLaw_sample {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (m0 : EuclideanSpace ℝ (Fin D) → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    gpPosteriorLaw σSq ℓ m0 x y (x i) = Measure.dirac (y i) := by
  rw [gpPosteriorLaw_def, gpPosteriorMean_sample hσ hℓ hx m0 y i,
    gpPosteriorVar_sample hσ hℓ hx i, Real.toNNReal_zero, ProbabilityTheory.gaussianReal_zero_var]

/-- Extending an injective tuple `x` by `z ∉ Set.range x` via `Fin.snoc` preserves injectivity. -/
theorem injective_snoc_of_notMem_range {α : Type*} {n : ℕ} {x : Fin n → α}
    (hx : Function.Injective x) {z : α} (hz : z ∉ Set.range x) :
    Function.Injective (Fin.snoc x z) := by
  intro i j; refine i.lastCases ?_ fun i' ↦ ?_
  · refine j.lastCases (fun _ ↦ rfl) fun j' hij ↦ ?_
    rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact False.elim (hz ⟨j', hij.symm⟩)
  · refine j.lastCases (fun hij ↦ ?_) fun j' hij ↦ ?_
    · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij; exact False.elim (hz ⟨i', hij⟩)
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (hx hij)

/-- Strict positivity of `gpPosteriorVar` off observed sites via Schur-complement positivity. -/
theorem gpPosteriorVar_pos_of_notMem_range {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    {z : EuclideanSpace ℝ (Fin D)} (hz : z ∉ Set.range x) : 0 < gpPosteriorVar σSq ℓ x z := by
  let Ψ : Matrix (Fin n) (Fin n) ℝ := gpCovMatrix 1 ℓ x
  let v : Fin n → ℝ := gpCrossCov 1 ℓ x z
  have hΨ : Ψ.PosDef := posDef_gpCovMatrix zero_lt_one hℓ hx
  let xExt : Fin (n + 1) → EuclideanSpace ℝ (Fin D) := Fin.snoc x z
  have hsnoc_inj : Function.Injective xExt := injective_snoc_of_notMem_range hx hz
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  have he_snoc : ∀ s : Fin n ⊕ Fin 1, xExt (e s) = Sum.elim x (fun _ : Fin 1 ↦ z) s := by
    rintro (i | j)
    · have hi : e (Sum.inl i) = i.castSucc := by ext; simp [e, finSumFinEquiv_apply_left]
      simp [xExt, hi]
    · rw [Subsingleton.elim j 0]
      have hj : e (Sum.inr 0) = Fin.last n := by ext; simp [e, finSumFinEquiv_apply_right]
      simp [xExt, hj]
  have hp_inj : Function.Injective (Sum.elim x (fun _ : Fin 1 ↦ z)) :=
    (funext fun s ↦ (he_snoc s).symm) ▸ hsnoc_inj.comp e.injective
  have hB_eq : Matrix.fromBlocks Ψ (Matrix.replicateCol (Fin 1) v)
      (Matrix.replicateRow (Fin 1) v) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of (fun a b : Fin n ⊕ Fin 1 ↦
        matern52Kernel 1 ℓ (Sum.elim x (fun _ ↦ z) a) (Sum.elim x (fun _ ↦ z) b)) := by
    ext (i | a) (j | b) <;> [rfl; simp [v, gpCrossCov_apply];
      simp [v, gpCrossCov_apply, matern52Kernel_symm];
      (rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; simp)]
  have hB : (Matrix.fromBlocks Ψ (Matrix.replicateCol (Fin 1) v)
      (Matrix.replicateRow (Fin 1) v) (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    hB_eq ▸ (isStrictlyPosDefKernel_matern52Kernel zero_lt_one hℓ).posDef_of_injective hp_inj
  have hK_smul : gpCovMatrix σSq ℓ x = σSq • Ψ := by
    ext i j; simp [Ψ, gpCovMatrix_apply, matern52Kernel_def]
  have hv_smul : gpCrossCov σSq ℓ x z = σSq • v := by
    ext i; simp [v, gpCrossCov_apply, matern52Kernel_def]
  have hinv_smul : (σSq • Ψ)⁻¹ = σSq⁻¹ • Ψ⁻¹ := Matrix.inv_eq_right_inv (by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul,
      Matrix.mul_nonsing_inv _ hΨ.det_pos.ne'.isUnit])
  have hvar_eq : gpPosteriorVar σSq ℓ x z = ProbabilityTheory.simpleKrigingVar Ψ v σSq := by
    rw [gpPosteriorVar_def, ProbabilityTheory.simpleKrigingVar_def, matern52Kernel_self, hK_smul,
      hv_smul, hinv_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ hσ.ne', one_smul, smul_dotProduct, smul_eq_mul, mul_sub, mul_one]
  exact hvar_eq ▸ ProbabilityTheory.simpleKrigingVar_pos_of_fromBlocks_posDef hB hσ

/-- Strict positivity of `gpPosteriorStd` at every unsampled point $z \notin x(\mathrm{Fin}\,n)$. -/
theorem gpPosteriorStd_pos_of_notMem_range {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    {z : EuclideanSpace ℝ (Fin D)} (hz : z ∉ Set.range x) : 0 < gpPosteriorStd σSq ℓ x z :=
  Real.sqrt_pos.mpr (gpPosteriorVar_pos_of_notMem_range hσ hℓ hx hz)

/-- Nonnegativity of `gpPosteriorVar` across $\mathbb{R}^D$ for pairwise distinct training sites. -/
theorem gpPosteriorVar_nonneg {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (z : EuclideanSpace ℝ (Fin D)) : 0 ≤ gpPosteriorVar σSq ℓ x z := by
  by_cases hz : z ∈ Set.range x
  · obtain ⟨i, rfl⟩ := hz; simp [gpPosteriorVar_sample hσ hℓ hx i]
  · exact (gpPosteriorVar_pos_of_notMem_range hσ hℓ hx hz).le

/-- Prior-variance upper bound $\sigma^2(z \mid \mathcal{D}_n) \le \sigma^2$. -/
theorem gpPosteriorVar_le {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (z : EuclideanSpace ℝ (Fin D)) : gpPosteriorVar σSq ℓ x z ≤ σSq := by
  have hK : (gpCovMatrix σSq ℓ x).PosDef := posDef_gpCovMatrix hσ hℓ hx
  set K := gpCovMatrix σSq ℓ x; set v := gpCrossCov σSq ℓ x z; set u := K⁻¹ *ᵥ v
  have hKu : K *ᵥ u = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hquad_nonneg : 0 ≤ dotProduct v u := by
    rw [← hKu, dotProduct_comm]
    by_cases hu : u = 0
    · simp [hu]
    · have hpos := hK.dotProduct_mulVec_pos hu; rw [star_trivial] at hpos; exact hpos.le
  rw [gpPosteriorVar_def, matern52Kernel_self]; linarith

private lemma continuous_gpCrossCov_apply {D n : ℕ} (σSq ℓ : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (i : Fin n) :
    Continuous (fun z : EuclideanSpace ℝ (Fin D) ↦ gpCrossCov σSq ℓ x z i) := by
  simp only [gpCrossCov_apply, matern52Kernel_def]
  exact continuous_const.mul ((Real.continuous_maternProfile (by norm_num)).comp
    (((continuous_const.sub continuous_id).norm).div_const ℓ))

/-- Continuity of `gpPosteriorMean` whenever the prior mean function `m0` is continuous. -/
theorem continuous_gpPosteriorMean {D n : ℕ} (σSq ℓ : ℝ) {m0 : EuclideanSpace ℝ (Fin D) → ℝ}
    (hm0 : Continuous m0) (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) :
    Continuous (gpPosteriorMean σSq ℓ m0 x y) := by
  let w : Fin n → ℝ := (gpCovMatrix σSq ℓ x)⁻¹ *ᵥ (y - fun i ↦ m0 (x i))
  have heq : gpPosteriorMean σSq ℓ m0 x y =
      fun z ↦ m0 z + ∑ i : Fin n, gpCrossCov σSq ℓ x z i * w i := by
    ext z; simp [gpPosteriorMean_def, dotProduct, w]
  have hterm : ∀ i : Fin n, Continuous (fun z ↦ gpCrossCov σSq ℓ x z i * w i) :=
    fun i ↦ (continuous_gpCrossCov_apply σSq ℓ x i).mul continuous_const
  rw [heq]; fun_prop

/-- Continuity of `gpPosteriorVar` on $\mathbb{R}^D$. -/
theorem continuous_gpPosteriorVar {D n : ℕ} (σSq ℓ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    Continuous (gpPosteriorVar σSq ℓ x) := by
  let A : Matrix (Fin n) (Fin n) ℝ := (gpCovMatrix σSq ℓ x)⁻¹
  have heq : gpPosteriorVar σSq ℓ x =
      fun z ↦ σSq - ∑ i : Fin n, gpCrossCov σSq ℓ x z i *
        ∑ j : Fin n, A i j * gpCrossCov σSq ℓ x z j := by
    ext z; simp [gpPosteriorVar_def, Matrix.mulVec, dotProduct, A]
  have hterm : ∀ i j : Fin n, Continuous (fun z ↦ A i j * gpCrossCov σSq ℓ x z j) :=
    fun _ j ↦ continuous_const.mul (continuous_gpCrossCov_apply σSq ℓ x j)
  have houter : ∀ i : Fin n, Continuous (fun z ↦ gpCrossCov σSq ℓ x z i *
      ∑ j : Fin n, A i j * gpCrossCov σSq ℓ x z j) :=
    fun i ↦ (continuous_gpCrossCov_apply σSq ℓ x i).mul (by fun_prop)
  rw [heq]; fun_prop

/-- Continuity of `gpPosteriorStd` on $\mathbb{R}^D$. -/
theorem continuous_gpPosteriorStd {D n : ℕ} (σSq ℓ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    Continuous (gpPosteriorStd σSq ℓ x) :=
  Real.continuous_sqrt.comp (continuous_gpPosteriorVar σSq ℓ x)

/-! ### Expected Improvement acquisition function, Gaussian integral identities, and novelty -/

/-- Expected Improvement acquisition function under the maximization convention. -/
def gpExpectedImprovementMax {D n : ℕ} (σSq ℓ : ℝ) (m0 : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (fBestMax : ℝ)
    (z : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ProbabilityTheory.expectedImprovement (-fBestMax) (-gpPosteriorMean σSq ℓ m0 x y z)
    (gpPosteriorStd σSq ℓ x z)

/-- Definitional formula for `gpExpectedImprovementMax`. -/
theorem gpExpectedImprovementMax_def {D n : ℕ} (σSq ℓ : ℝ) (m0 : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (fBestMax : ℝ)
    (z : EuclideanSpace ℝ (Fin D)) :
    gpExpectedImprovementMax σSq ℓ m0 x y fBestMax z =
      ProbabilityTheory.expectedImprovement (-fBestMax) (-gpPosteriorMean σSq ℓ m0 x y z)
        (gpPosteriorStd σSq ℓ x z) := by rfl

/-- Expected Improvement acquisition function under the minimization convention. -/
def gpExpectedImprovementMin {D n : ℕ} (σSq ℓ : ℝ) (m0 : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (fBestMin : ℝ)
    (z : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ProbabilityTheory.expectedImprovement fBestMin (gpPosteriorMean σSq ℓ m0 x y z)
    (gpPosteriorStd σSq ℓ x z)

/-- Definitional formula for `gpExpectedImprovementMin`. -/
theorem gpExpectedImprovementMin_def {D n : ℕ} (σSq ℓ : ℝ) (m0 : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (fBestMin : ℝ)
    (z : EuclideanSpace ℝ (Fin D)) :
    gpExpectedImprovementMin σSq ℓ m0 x y fBestMin z =
      ProbabilityTheory.expectedImprovement fBestMin (gpPosteriorMean σSq ℓ m0 x y z)
        (gpPosteriorStd σSq ℓ x z) := by rfl

/-- Nonnegativity of `gpExpectedImprovementMax`. -/
theorem gpExpectedImprovementMax_nonneg {D n : ℕ} (σSq ℓ : ℝ) (m0 : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (fBestMax : ℝ)
    (z : EuclideanSpace ℝ (Fin D)) : 0 ≤ gpExpectedImprovementMax σSq ℓ m0 x y fBestMax z :=
  ProbabilityTheory.expectedImprovement_nonneg _ _ _

/-- Nonnegativity of `gpExpectedImprovementMin`. -/
theorem gpExpectedImprovementMin_nonneg {D n : ℕ} (σSq ℓ : ℝ) (m0 : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (fBestMin : ℝ)
    (z : EuclideanSpace ℝ (Fin D)) : 0 ≤ gpExpectedImprovementMin σSq ℓ m0 x y fBestMin z :=
  ProbabilityTheory.expectedImprovement_nonneg _ _ _

/-- Exact sign duality between minimization and maximization Expected Improvement. -/
theorem gpExpectedImprovementMin_neg {D n : ℕ} (σSq ℓ : ℝ) (m0 : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (fBestMax : ℝ)
    (z : EuclideanSpace ℝ (Fin D)) :
    gpExpectedImprovementMin σSq ℓ (-m0) x (-y) (-fBestMax) z =
      gpExpectedImprovementMax σSq ℓ m0 x y fBestMax z := by
  rw [gpExpectedImprovementMin_def, gpExpectedImprovementMax_def, gpPosteriorMean_neg]

private lemma gaussianReal_map_affine_sqrt (m var : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).map (fun u ↦ m + Real.sqrt var * u) =
      ProbabilityTheory.gaussianReal m (Real.toNNReal var) := by
  rw [show (fun u : ℝ ↦ m + Real.sqrt var * u) = (m + ·) ∘ (Real.sqrt var * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ProbabilityTheory.gaussianReal_map_const_mul, mul_zero,
    ProbabilityTheory.gaussianReal_map_const_add, zero_add]
  congr 1; rw [← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_one, mul_one, NNReal.coe_mk]
  rcases le_or_gt 0 var with hvar | hvar
  · rw [Real.sq_sqrt hvar, Real.coe_toNNReal var hvar]
  · rw [Real.sqrt_eq_zero_of_nonpos hvar.le, zero_pow two_ne_zero,
      Real.toNNReal_of_nonpos hvar.le, NNReal.coe_zero]

private lemma expectedImprovement_eq_integral_gaussianReal (yTarget m var : ℝ) :
    ProbabilityTheory.expectedImprovement yTarget m (Real.sqrt var) =
      ∫ w : ℝ, max (yTarget - w) 0 ∂ProbabilityTheory.gaussianReal m (Real.toNNReal var) := by
  have hmeas : AEStronglyMeasurable (fun w : ℝ ↦ max (yTarget - w) 0)
      ((ProbabilityTheory.gaussianReal 0 1).map (fun u ↦ m + Real.sqrt var * u)) :=
    (by fun_prop : Continuous fun w : ℝ ↦ max (yTarget - w) 0).aestronglyMeasurable
  rw [← gaussianReal_map_affine_sqrt m var, integral_map (by fun_prop) hmeas,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
    ProbabilityTheory.expectedImprovement_eq_integral_of_nonneg yTarget m (Real.sqrt_nonneg var)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm])

/-- Exact conditional Gaussian integral representation of `gpExpectedImprovementMin`. -/
theorem gpExpectedImprovementMin_eq_integral {D n : ℕ} (σSq ℓ : ℝ)
    (m0 : EuclideanSpace ℝ (Fin D) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ)
    (fBestMin : ℝ) (z : EuclideanSpace ℝ (Fin D)) :
    gpExpectedImprovementMin σSq ℓ m0 x y fBestMin z =
      ∫ w : ℝ, max (fBestMin - w) 0 ∂(gpPosteriorLaw σSq ℓ m0 x y z) := by
  rw [gpExpectedImprovementMin_def, gpPosteriorStd_def, gpPosteriorLaw_def,
    expectedImprovement_eq_integral_gaussianReal]

/-- Exact conditional Gaussian integral representation of `gpExpectedImprovementMax`. -/
theorem gpExpectedImprovementMax_eq_integral {D n : ℕ} (σSq ℓ : ℝ)
    (m0 : EuclideanSpace ℝ (Fin D) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ)
    (fBestMax : ℝ) (z : EuclideanSpace ℝ (Fin D)) :
    gpExpectedImprovementMax σSq ℓ m0 x y fBestMax z =
      ∫ w : ℝ, max (w - fBestMax) 0 ∂(gpPosteriorLaw σSq ℓ m0 x y z) := by
  rw [gpExpectedImprovementMax_def, gpPosteriorStd_def, gpPosteriorLaw_def,
    expectedImprovement_eq_integral_gaussianReal]
  have hneg : (ProbabilityTheory.gaussianReal (-gpPosteriorMean σSq ℓ m0 x y z)
      (Real.toNNReal (gpPosteriorVar σSq ℓ x z))).map (fun w : ℝ ↦ -w) =
      ProbabilityTheory.gaussianReal (gpPosteriorMean σSq ℓ m0 x y z)
        (Real.toNNReal (gpPosteriorVar σSq ℓ x z)) := by
    rw [ProbabilityTheory.gaussianReal_map_neg, neg_neg]
  rw [← hneg, integral_map (by fun_prop)
    (by fun_prop : Continuous fun w : ℝ ↦ max (w - fBestMax) 0).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; congr 1; ring)

/-- Sharp uniform sandwich for `ProbabilityTheory.expectedImprovement` when $s \ge 0$. -/
theorem expectedImprovement_sub_max_bounds (yTarget m : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ ProbabilityTheory.expectedImprovement yTarget m s - max (yTarget - m) 0 ∧
      ProbabilityTheory.expectedImprovement yTarget m s - max (yTarget - m) 0 ≤
        s * (Real.sqrt (2 * Real.pi))⁻¹ := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · have hmono : Monotone ProbabilityTheory.unitExpectedImprovement :=
      (strictMono_of_deriv_pos fun w ↦ by
        rw [(ProbabilityTheory.hasDerivAt_unitExpectedImprovement w).deriv]
        exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w).monotone
    have hunit_le : ∀ w : ℝ,
        ProbabilityTheory.unitExpectedImprovement w - max w 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ :=
      fun w ↦ by
        rcases le_or_gt w 0 with hw | hw
        · rw [max_eq_right hw, sub_zero, ← ProbabilityTheory.unitExpectedImprovement_zero]
          exact hmono hw
        · rw [max_eq_left hw.le, ProbabilityTheory.unitExpectedImprovement_sub_self,
            ← ProbabilityTheory.unitExpectedImprovement_zero]; exact hmono (by linarith)
    have hmax_scale : max (yTarget - m) 0 =
        s * max (ProbabilityTheory.standardizedImprovement yTarget m s) 0 := by
      rw [ProbabilityTheory.standardizedImprovement_def]
      rcases le_total (yTarget - m) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_right (div_nonpos_of_nonpos_of_nonneg hle hs_pos.le), mul_zero]
      · rw [max_eq_left hge, max_eq_left (div_nonneg hge hs_pos.le), mul_div_cancel₀ _ hs_pos.ne']
    rw [ProbabilityTheory.expectedImprovement_eq_mul_unitExpectedImprovement hs_pos, hmax_scale,
      ← mul_sub]
    refine ⟨mul_nonneg hs_pos.le ?_, mul_le_mul_of_nonneg_left (hunit_le _) hs_pos.le⟩
    linarith [ProbabilityTheory.max_zero_lt_unitExpectedImprovement
      (ProbabilityTheory.standardizedImprovement yTarget m s)]

/-- Joint continuity of `ProbabilityTheory.expectedImprovement` on `{p | 0 ≤ p.2.2}`. -/
theorem continuousOn_expectedImprovement :
    ContinuousOn
      (fun p : ℝ × ℝ × ℝ ↦ ProbabilityTheory.expectedImprovement p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} := by
  intro p₀ hp₀; have hs₀ : 0 ≤ p₀.2.2 := hp₀
  rcases eq_or_lt_of_le hs₀ with hs₀_zero | hs₀_pos
  · let G : ℝ × ℝ × ℝ → ℝ := fun p ↦ max (p.1 - p.2.1) 0
    let F : ℝ × ℝ × ℝ → ℝ := fun p ↦ ProbabilityTheory.expectedImprovement p.1 p.2.1 p.2.2
    have hG_cont : Tendsto G (𝓝[{p : ℝ × ℝ × ℝ | 0 ≤ p.2.2}] p₀) (𝓝 (G p₀)) :=
      ((continuous_fst.sub (continuous_fst.comp continuous_snd)).max
        continuous_const).continuousWithinAt
    have hdiff : Tendsto (fun p ↦ F p - G p) (𝓝[{p : ℝ × ℝ × ℝ | 0 ≤ p.2.2}] p₀) (𝓝 0) := by
      have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * (Real.sqrt (2 * Real.pi))⁻¹) :=
        (continuous_snd.comp continuous_snd).mul continuous_const
      have hupper_tend : Tendsto (fun p : ℝ × ℝ × ℝ ↦ p.2.2 * (Real.sqrt (2 * Real.pi))⁻¹)
          (𝓝[{p : ℝ × ℝ × ℝ | 0 ≤ p.2.2}] p₀) (𝓝 0) :=
        (show p₀.2.2 * (Real.sqrt (2 * Real.pi))⁻¹ = 0 by rw [← hs₀_zero, zero_mul]) ▸
          (hcont.tendsto p₀).mono_left nhdsWithin_le_nhds
      refine squeeze_zero' ?_ ?_ hupper_tend
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact (expectedImprovement_sub_max_bounds p.1 p.2.1 hp).1
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact (expectedImprovement_sub_max_bounds p.1 p.2.1 hp).2
    have hsum := hG_cont.add hdiff
    rw [show G p₀ + 0 = F p₀ by simp [G, F, ← hs₀_zero]] at hsum
    exact hsum.congr fun p ↦ by simp [G, F]
  · have hcdf_cont : Continuous (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) :=
      continuous_iff_continuousAt.mpr fun w ↦
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).continuousAt
    have hpdf_cont : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
      rw [funext TauCeti.Probability.gaussianPDFReal_zero_one]; fun_prop
    have hz_cont : ContinuousAt
        (fun p : ℝ × ℝ × ℝ ↦ ProbabilityTheory.standardizedImprovement p.1 p.2.1 p.2.2) p₀ :=
      (continuousAt_fst.sub (continuousAt_fst.comp continuousAt_snd)).div
        (continuousAt_snd.comp continuousAt_snd) hs₀_pos.ne'
    have hpos_formula : ContinuousAt
        (fun p : ℝ × ℝ × ℝ ↦
          (p.1 - p.2.1) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
              (ProbabilityTheory.standardizedImprovement p.1 p.2.1 p.2.2) +
            p.2.2 * ProbabilityTheory.gaussianPDFReal 0 1
              (ProbabilityTheory.standardizedImprovement p.1 p.2.1 p.2.2)) p₀ :=
      ((continuousAt_fst.sub (continuousAt_fst.comp continuousAt_snd)).mul
        (hcdf_cont.continuousAt.comp hz_cont)).add
        ((continuousAt_snd.comp continuousAt_snd).mul (hpdf_cont.continuousAt.comp hz_cont))
    refine (hpos_formula.congr ?_).continuousWithinAt
    filter_upwards [(isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).mem_nhds
      hs₀_pos] with p hp using (ProbabilityTheory.expectedImprovement_of_pos hp p.1 p.2.1).symm

/-- Global joint continuity of `ProbabilityTheory.expectedImprovement` on $\mathbb{R}^3$. -/
theorem continuous_expectedImprovement :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ ProbabilityTheory.expectedImprovement p.1 p.2.1 p.2.2) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ ProbabilityTheory.expectedImprovement p.1 p.2.1 p.2.2) =
      (fun p : ℝ × ℝ × ℝ ↦ ProbabilityTheory.expectedImprovement p.1 p.2.1 p.2.2) ∘
        fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1, max p.2.2 0) := by
    ext p; dsimp only [Function.comp_apply]; rcases le_or_gt p.2.2 0 with hs | hs
    · rw [max_eq_right hs, ProbabilityTheory.expectedImprovement_of_nonpos hs,
        ProbabilityTheory.expectedImprovement_zero]
    · rw [max_eq_left hs.le]
  exact heq ▸ continuousOn_expectedImprovement.comp_continuous
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).max continuous_const))) fun p ↦ le_max_right p.2.2 0

/-- Continuity of `gpExpectedImprovementMax` whenever `m0` is continuous. -/
theorem continuous_gpExpectedImprovementMax {D n : ℕ} (σSq ℓ : ℝ)
    {m0 : EuclideanSpace ℝ (Fin D) → ℝ} (hm0 : Continuous m0)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (fBestMax : ℝ) :
    Continuous (gpExpectedImprovementMax σSq ℓ m0 x y fBestMax) :=
  continuousOn_expectedImprovement.comp_continuous
    (continuous_const.prodMk (((continuous_gpPosteriorMean σSq ℓ hm0 x y).neg).prodMk
      (continuous_gpPosteriorStd σSq ℓ x))) fun z ↦ gpPosteriorStd_nonneg σSq ℓ x z

/-- Continuity of `gpExpectedImprovementMin` whenever `m0` is continuous. -/
theorem continuous_gpExpectedImprovementMin {D n : ℕ} (σSq ℓ : ℝ)
    {m0 : EuclideanSpace ℝ (Fin D) → ℝ} (hm0 : Continuous m0)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (fBestMin : ℝ) :
    Continuous (gpExpectedImprovementMin σSq ℓ m0 x y fBestMin) :=
  continuousOn_expectedImprovement.comp_continuous
    (continuous_const.prodMk ((continuous_gpPosteriorMean σSq ℓ hm0 x y).prodMk
      (continuous_gpPosteriorStd σSq ℓ x))) fun z ↦ gpPosteriorStd_nonneg σSq ℓ x z

/-- Evaluation of `gpExpectedImprovementMax` at an observed sample site $x_i$. -/
theorem gpExpectedImprovementMax_sample {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (m0 : EuclideanSpace ℝ (Fin D) → ℝ) (y : Fin n → ℝ) (fBestMax : ℝ) (i : Fin n) :
    gpExpectedImprovementMax σSq ℓ m0 x y fBestMax (x i) = max (y i - fBestMax) 0 := by
  rw [gpExpectedImprovementMax_def, gpPosteriorMean_sample hσ hℓ hx m0 y i,
    gpPosteriorStd_sample hσ hℓ hx i, ProbabilityTheory.expectedImprovement_zero]; congr 1; ring

/-- Evaluation of `gpExpectedImprovementMin` at an observed sample site $x_i$. -/
theorem gpExpectedImprovementMin_sample {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (m0 : EuclideanSpace ℝ (Fin D) → ℝ) (y : Fin n → ℝ) (fBestMin : ℝ) (i : Fin n) :
    gpExpectedImprovementMin σSq ℓ m0 x y fBestMin (x i) = max (fBestMin - y i) 0 := by
  rw [gpExpectedImprovementMin_def, gpPosteriorMean_sample hσ hℓ hx m0 y i,
    gpPosteriorStd_sample hσ hℓ hx i, ProbabilityTheory.expectedImprovement_zero]

/-- Sample vanishing of `gpExpectedImprovementMax` at $x_i$ whenever $y_i \le f_{\mathrm{best}}$. -/
theorem gpExpectedImprovementMax_sample_eq_zero {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (m0 : EuclideanSpace ℝ (Fin D) → ℝ) {y : Fin n → ℝ} {fBestMax : ℝ} {i : Fin n}
    (hy : y i ≤ fBestMax) : gpExpectedImprovementMax σSq ℓ m0 x y fBestMax (x i) = 0 := by
  rw [gpExpectedImprovementMax_sample hσ hℓ hx m0 y fBestMax i, max_eq_right (by linarith)]

/-- Sample vanishing of `gpExpectedImprovementMin` at $x_i$ whenever $f_{\mathrm{best}} \le y_i$. -/
theorem gpExpectedImprovementMin_sample_eq_zero {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq) (hℓ : 0 < ℓ)
    {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (m0 : EuclideanSpace ℝ (Fin D) → ℝ) {y : Fin n → ℝ} {fBestMin : ℝ} {i : Fin n}
    (hy : fBestMin ≤ y i) : gpExpectedImprovementMin σSq ℓ m0 x y fBestMin (x i) = 0 := by
  rw [gpExpectedImprovementMin_sample hσ hℓ hx m0 y fBestMin i, max_eq_right (by linarith)]

/-- Strict positivity of `gpExpectedImprovementMax` at unsampled $z \notin x(\mathrm{Fin}\,n)$. -/
theorem gpExpectedImprovementMax_pos_of_notMem_range {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq)
    (hℓ : 0 < ℓ) {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (m0 : EuclideanSpace ℝ (Fin D) → ℝ) (y : Fin n → ℝ) (fBestMax : ℝ)
    {z : EuclideanSpace ℝ (Fin D)} (hz : z ∉ Set.range x) :
    0 < gpExpectedImprovementMax σSq ℓ m0 x y fBestMax z :=
  ProbabilityTheory.expectedImprovement_pos _ _ (gpPosteriorStd_pos_of_notMem_range hσ hℓ hx hz)

/-- Strict positivity of `gpExpectedImprovementMin` at unsampled $z \notin x(\mathrm{Fin}\,n)$. -/
theorem gpExpectedImprovementMin_pos_of_notMem_range {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq)
    (hℓ : 0 < ℓ) {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (m0 : EuclideanSpace ℝ (Fin D) → ℝ) (y : Fin n → ℝ) (fBestMin : ℝ)
    {z : EuclideanSpace ℝ (Fin D)} (hz : z ∉ Set.range x) :
    0 < gpExpectedImprovementMin σSq ℓ m0 x y fBestMin z :=
  ProbabilityTheory.expectedImprovement_pos _ _ (gpPosteriorStd_pos_of_notMem_range hσ hℓ hx hz)

/-- Attainment of a maximizer of `gpExpectedImprovementMax` on any nonempty compact $R$. -/
theorem exists_isMaxOn_gpExpectedImprovementMax {D n : ℕ} (σSq ℓ : ℝ)
    {m0 : EuclideanSpace ℝ (Fin D) → ℝ} (hm0 : Continuous m0)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (fBestMax : ℝ)
    {R : Set (EuclideanSpace ℝ (Fin D))} (hR_ne : R.Nonempty) (hR_comp : IsCompact R) :
    ∃ zStar ∈ R, IsMaxOn (gpExpectedImprovementMax σSq ℓ m0 x y fBestMax) R zStar :=
  hR_comp.exists_isMaxOn hR_ne
    (continuous_gpExpectedImprovementMax σSq ℓ hm0 x y fBestMax).continuousOn

/-- Attainment of a maximizer of `gpExpectedImprovementMin` on any nonempty compact $R$. -/
theorem exists_isMaxOn_gpExpectedImprovementMin {D n : ℕ} (σSq ℓ : ℝ)
    {m0 : EuclideanSpace ℝ (Fin D) → ℝ} (hm0 : Continuous m0)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (y : Fin n → ℝ) (fBestMin : ℝ)
    {R : Set (EuclideanSpace ℝ (Fin D))} (hR_ne : R.Nonempty) (hR_comp : IsCompact R) :
    ∃ zStar ∈ R, IsMaxOn (gpExpectedImprovementMin σSq ℓ m0 x y fBestMin) R zStar :=
  hR_comp.exists_isMaxOn hR_ne
    (continuous_gpExpectedImprovementMin σSq ℓ hm0 x y fBestMin).continuousOn

/-- Automatic novelty of maximizers of `gpExpectedImprovementMax` over $R$. -/
theorem notMem_range_of_isMaxOn_gpExpectedImprovementMax {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq)
    (hℓ : 0 < ℓ) {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    {m0 : EuclideanSpace ℝ (Fin D) → ℝ} {y : Fin n → ℝ} {fBestMax : ℝ}
    (hy : ∀ i, y i ≤ fBestMax) {R : Set (EuclideanSpace ℝ (Fin D))}
    (hunsamp : ∃ z0 ∈ R, z0 ∉ Set.range x) {zStar : EuclideanSpace ℝ (Fin D)}
    (hmax : IsMaxOn (gpExpectedImprovementMax σSq ℓ m0 x y fBestMax) R zStar) :
    zStar ∉ Set.range x ∧ Function.Injective (Fin.snoc x zStar) := by
  have hnotMem : zStar ∉ Set.range x := by
    rintro ⟨i, rfl⟩; obtain ⟨z0, hz0R, hz0_notMem⟩ := hunsamp
    have hpos := gpExpectedImprovementMax_pos_of_notMem_range hσ hℓ hx m0 y fBestMax hz0_notMem
    have hle := isMaxOn_iff.mp hmax z0 hz0R
    rw [gpExpectedImprovementMax_sample_eq_zero hσ hℓ hx m0 (hy i)] at hle; linarith
  exact ⟨hnotMem, injective_snoc_of_notMem_range hx hnotMem⟩

/-- Automatic novelty of maximizers of `gpExpectedImprovementMin` over $R$. -/
theorem notMem_range_of_isMaxOn_gpExpectedImprovementMin {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq)
    (hℓ : 0 < ℓ) {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    {m0 : EuclideanSpace ℝ (Fin D) → ℝ} {y : Fin n → ℝ} {fBestMin : ℝ}
    (hy : ∀ i, fBestMin ≤ y i) {R : Set (EuclideanSpace ℝ (Fin D))}
    (hunsamp : ∃ z0 ∈ R, z0 ∉ Set.range x) {zStar : EuclideanSpace ℝ (Fin D)}
    (hmax : IsMaxOn (gpExpectedImprovementMin σSq ℓ m0 x y fBestMin) R zStar) :
    zStar ∉ Set.range x ∧ Function.Injective (Fin.snoc x zStar) := by
  have hnotMem : zStar ∉ Set.range x := by
    rintro ⟨i, rfl⟩; obtain ⟨z0, hz0R, hz0_notMem⟩ := hunsamp
    have hpos := gpExpectedImprovementMin_pos_of_notMem_range hσ hℓ hx m0 y fBestMin hz0_notMem
    have hle := isMaxOn_iff.mp hmax z0 hz0R
    rw [gpExpectedImprovementMin_sample_eq_zero hσ hℓ hx m0 (hy i)] at hle; linarith
  exact ⟨hnotMem, injective_snoc_of_notMem_range hx hnotMem⟩

/-- Existence of a strictly novel Expected Improvement maximizer on compact $R$ (minimization). -/
theorem exists_novel_maximizer_gpExpectedImprovementMin {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq)
    (hℓ : 0 < ℓ) {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    {m0 : EuclideanSpace ℝ (Fin D) → ℝ} (hm0 : Continuous m0) {y : Fin n → ℝ} {fBestMin : ℝ}
    (hy : ∀ i, fBestMin ≤ y i) {R : Set (EuclideanSpace ℝ (Fin D))} (hR_comp : IsCompact R)
    (hunsamp : ∃ z0 ∈ R, z0 ∉ Set.range x) :
    ∃ zStar ∈ R, IsMaxOn (gpExpectedImprovementMin σSq ℓ m0 x y fBestMin) R zStar ∧
      zStar ∉ Set.range x ∧ Function.Injective (Fin.snoc x zStar) := by
  rcases hunsamp with ⟨z0, hz0R, hz0_notMem⟩
  obtain ⟨zStar, hzStarR, hmax⟩ :=
    exists_isMaxOn_gpExpectedImprovementMin σSq ℓ hm0 x y fBestMin ⟨z0, hz0R⟩ hR_comp
  exact ⟨zStar, hzStarR, hmax,
    notMem_range_of_isMaxOn_gpExpectedImprovementMin hσ hℓ hx hy ⟨z0, hz0R, hz0_notMem⟩ hmax⟩

/-- Existence of a strictly novel Expected Improvement maximizer on compact $R$ (maximization). -/
theorem exists_novel_maximizer_gpExpectedImprovementMax {D n : ℕ} {σSq ℓ : ℝ} (hσ : 0 < σSq)
    (hℓ : 0 < ℓ) {x : Fin n → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    {m0 : EuclideanSpace ℝ (Fin D) → ℝ} (hm0 : Continuous m0) {y : Fin n → ℝ} {fBestMax : ℝ}
    (hy : ∀ i, y i ≤ fBestMax) {R : Set (EuclideanSpace ℝ (Fin D))} (hR_comp : IsCompact R)
    (hunsamp : ∃ z0 ∈ R, z0 ∉ Set.range x) :
    ∃ zStar ∈ R, IsMaxOn (gpExpectedImprovementMax σSq ℓ m0 x y fBestMax) R zStar ∧
      zStar ∉ Set.range x ∧ Function.Injective (Fin.snoc x zStar) := by
  rcases hunsamp with ⟨z0, hz0R, hz0_notMem⟩
  obtain ⟨zStar, hzStarR, hmax⟩ :=
    exists_isMaxOn_gpExpectedImprovementMax σSq ℓ hm0 x y fBestMax ⟨z0, hz0R⟩ hR_comp
  exact ⟨zStar, hzStarR, hmax,
    notMem_range_of_isMaxOn_gpExpectedImprovementMax hσ hℓ hx hy ⟨z0, hz0R, hz0_notMem⟩ hmax⟩

/-- Concrete two-dimensional, two-sample non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_two_dim_matern52_gp_ei_witness :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ)
      (R : Set (EuclideanSpace ℝ (Fin 2))) (zStar : EuclideanSpace ℝ (Fin 2)),
      Function.Injective x ∧ (gpCovMatrix 1 1 x).PosDef ∧
      gpPosteriorMean 1 1 (fun _ ↦ 0) x y (x 0) = y 0 ∧
      gpPosteriorMean 1 1 (fun _ ↦ 0) x y (x 1) = y 1 ∧ zStar ∈ R ∧
      IsMaxOn (gpExpectedImprovementMin 1 1 (fun _ ↦ 0) x y 0) R zStar ∧
      zStar ∉ Set.range x ∧ Function.Injective (Fin.snoc x zStar) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, e0]
  let y : Fin 2 → ℝ := ![0, 1]
  let R : Set (EuclideanSpace ℝ (Fin 2)) := (fun t : ℝ ↦ t • e1) '' Icc 0 1
  have hx : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [x] <;>
      (have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (WithLp.ofLp v) 0) hij;
       norm_num [e0] at h0)
  have hR_comp : IsCompact R := isCompact_Icc.image (continuous_id.smul continuous_const)
  have he1_mem : e1 ∈ R := ⟨1, right_mem_Icc.mpr zero_le_one, one_smul ℝ e1⟩
  have he1_notMem : e1 ∉ Set.range x := by
    rintro ⟨i, hi⟩; fin_cases i <;>
      (have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (WithLp.ofLp v) 1) hi;
       norm_num [x, e0, e1] at h1)
  have hy : ∀ i : Fin 2, (0 : ℝ) ≤ y i := fun i ↦ by fin_cases i <;> norm_num [y]
  obtain ⟨zStar, hzStarR, hmax, hnotMem, hsnoc⟩ :=
    exists_novel_maximizer_gpExpectedImprovementMin (σSq := 1) (ℓ := 1) zero_lt_one zero_lt_one
      hx (m0 := fun _ ↦ 0) continuous_const hy hR_comp ⟨e1, he1_mem, he1_notMem⟩
  exact ⟨x, y, R, zStar, hx, posDef_gpCovMatrix zero_lt_one zero_lt_one hx,
    gpPosteriorMean_sample zero_lt_one zero_lt_one hx _ y 0,
    gpPosteriorMean_sample zero_lt_one zero_lt_one hx _ y 1, hzStarR, hmax, hnotMem, hsnoc⟩

end Papers.arxiv_2412_09183
end
