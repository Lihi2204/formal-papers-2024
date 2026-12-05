module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arijit Chakrabarty, Rajat Subhra Hazra,
   Moumanti Podder, "Largest eigenvalue of positive mean Gaussian matrices", arXiv:2409.05858,
   https://arxiv.org/abs/2409.05858. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Papers.arxiv_2409_05858.Setup

/-!
# Moving-Average Stationary Gaussian Fields and Concrete Correlated Models

This module constructs genuine, concrete stationary Gaussian fields on `ℤ × ℤ` via Kolmogorov's
projective limit (`ProbabilityTheory.gaussianProcessLaw`) for Arijit Chakrabarty, Rajat Subhra
Hazra, and Moumanti Podder, *"Largest eigenvalue of positive mean Gaussian matrices"*
(`arXiv:2409.05858v2`), under standard Lean axioms:

1. **General finite-support moving-average stationary Gaussian fields**:
   positive-semidefinite moving-average kernels `movingAverageKernel S w`, their canonical
   path-space realization `movingAverageLaw θ S w`, Gaussianity, constant mean `θ`,
   finite-dimensional shift stationarity, exact covariance kernel `R(i, j)`, absolute summability,
   total covariance sum `(∑ a ∈ S, w a)²`, asymptotic variance `4 (∑ a ∈ S, w a)²`, and axis-slice
   formulas for the asymptotic mean `α`.
2. **Anisotropic correlated 2D stationary Gaussian field (`correlatedBenchmarkLaw θ`)**:
   the moving-average field with support `{(0, 0), (1, 0), (0, 1)}` and weights `(1, 1/2, 1/3)`,
   exhibiting distinct nonzero horizontal and vertical correlations `R(1, 0) = 1/2` and
   `R(0, 1) = 1/3`, total covariance sum `121/36`, variance `σ² = 121/9`, and mean shift
   `α = 79 / (36 θ)`, realizing all standing hypotheses of the paper on a genuinely dependent
   anisotropic lattice field.
3. **Zero-sum moving-average stationary Gaussian field (`zeroSumGaussianLaw`)**:
   the unit-mean moving-average field with support `{(0, 0), (0, 1)}` and weights `(1, -1)`,
   satisfying `0 < θ`, Gaussianity, shift stationarity, and absolute covariance summability with
   vanishing total sum `∑_{i, j} R(i, j) = 0` (`σ² = 0`) yet nonzero asymptotic mean shift `α = 1`,
   illustrating the shift behavior in the Section 2 degenerate-sum remark.

## Main declarations

* `Papers.«arxiv-2409.05858».movingAverageKernel`,
  `Papers.«arxiv-2409.05858».movingAverageKernel_add_right`,
  `Papers.«arxiv-2409.05858».isCovarianceKernel_movingAverageKernel`:
  shift-invariant moving-average covariance kernels and positive semidefiniteness.
* `Papers.«arxiv-2409.05858».movingAverageLaw`,
  `Papers.«arxiv-2409.05858».isGaussianProcess_eval_movingAverageLaw`,
  `Papers.«arxiv-2409.05858».integral_eval_movingAverageLaw`,
  `Papers.«arxiv-2409.05858».isStationaryProcess_eval_movingAverageLaw`,
  `Papers.«arxiv-2409.05858».covKernel_eval_movingAverageLaw`,
  `Papers.«arxiv-2409.05858».summable_abs_covKernel_movingAverageLaw`,
  `Papers.«arxiv-2409.05858».tsum_covKernel_movingAverageLaw`,
  `Papers.«arxiv-2409.05858».asymptoticVar_movingAverageLaw`,
  `Papers.«arxiv-2409.05858».asymptoticMean_movingAverageLaw`:
  canonical finite-support moving-average stationary Gaussian fields and parameter formulas.
* `Papers.«arxiv-2409.05858».correlatedSupport`,
  `Papers.«arxiv-2409.05858».correlatedWeights`,
  `Papers.«arxiv-2409.05858».correlatedBenchmarkLaw`,
  `Papers.«arxiv-2409.05858».covKernel_correlatedBenchmarkLaw_one_zero`,
  `Papers.«arxiv-2409.05858».covKernel_correlatedBenchmarkLaw_zero_one`,
  `Papers.«arxiv-2409.05858».tsum_covKernel_correlatedBenchmarkLaw`,
  `Papers.«arxiv-2409.05858».asymptoticVar_correlatedBenchmarkLaw`,
  `Papers.«arxiv-2409.05858».asymptoticMean_correlatedBenchmarkLaw`,
  `Papers.«arxiv-2409.05858».exists_nontrivial_correlated_stationary_gaussian_setup`:
  genuinely correlated anisotropic stationary Gaussian field witness satisfying all standing setup
  hypotheses.
* `Papers.«arxiv-2409.05858».zeroSumSupport`,
  `Papers.«arxiv-2409.05858».zeroSumWeights`,
  `Papers.«arxiv-2409.05858».zeroSumGaussianLaw`,
  `Papers.«arxiv-2409.05858».tsum_covKernel_zeroSumGaussianLaw`,
  `Papers.«arxiv-2409.05858».asymptoticVar_zeroSumGaussianLaw`,
  `Papers.«arxiv-2409.05858».asymptoticMean_zeroSumGaussianLaw`,
  `Papers.«arxiv-2409.05858».exists_nontrivial_zeroSum_stationary_gaussian_field`:
  zero-sum stationary Gaussian field with `σ² = 0` and nonzero limit shift `α = 1`.

## Source correspondence

* `main.tex`, Section 2 (lines 109–156):
  stationary Gaussian fields `(Z_{ij})`, covariance kernel `R(i, j)`, standing assumptions
  `(2.2)`–`(2.3)`, parameters `α` and `σ²`, and Remark 2.1 (lines 149–153).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory Matrix

namespace Papers.arxiv_2409_05858

/-! ### 1. General finite-support moving-average stationary Gaussian fields -/

section MovingAverageFields

/-- Positive-semidefinite covariance kernel on `ℤ × ℤ` associated with a finite-support
moving-average filter of support `S` and weights `w`:
`K(p, q) = ∑ a ∈ S, ∑ b ∈ S, 1_{p - a = q - b} w(a) w(b)`. -/
def movingAverageKernel (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (p q : ℤ × ℤ) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ S, if p - a = q - b then w a * w b else 0

/-- Definitional unfolding of `movingAverageKernel`. -/
theorem movingAverageKernel_def (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (p q : ℤ × ℤ) :
    movingAverageKernel S w p q =
      ∑ a ∈ S, ∑ b ∈ S, if p - a = q - b then w a * w b else 0 := by rfl

/-- Right-shift translation invariance of `movingAverageKernel`:
`K(p + h, q + h) = K(p, q)`. -/
theorem movingAverageKernel_add_right (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
    (p q h : ℤ × ℤ) :
    movingAverageKernel S w (p + h) (q + h) = movingAverageKernel S w p q := by
  simp only [movingAverageKernel_def]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have heq : (p + h - a = q + h - b) ↔ (p - a = q - b) := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    omega
  simp [heq]

/-- Symmetry of `movingAverageKernel`: `K(p, q) = K(q, p)`. -/
theorem movingAverageKernel_symm (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (p q : ℤ × ℤ) :
    movingAverageKernel S w p q = movingAverageKernel S w q p := by
  simp only [movingAverageKernel_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : p - a = q - b <;> simp [h, eq_comm, mul_comm]

/-- Reducing `movingAverageKernel` to a single lag `(0, q - p)`. -/
theorem movingAverageKernel_zero_sub (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (p q : ℤ × ℤ) :
    movingAverageKernel S w 0 (q - p) = movingAverageKernel S w p q := by
  have h := movingAverageKernel_add_right S w p q (-p)
  simpa [sub_eq_add_neg] using h

private lemma sum_ite_sub_eq (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (p u : ℤ × ℤ) :
    (∑ a ∈ S, if p - a = u then w a else 0) = if p - u ∈ S then w (p - u) else 0 := by
  have hcongr : (∑ a ∈ S, if p - a = u then w a else 0) =
      ∑ a ∈ S, if p - u = a then w a else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have heq : (p - a = u) ↔ (p - u = a) := by
      simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
      omega
    simp [heq]
  rw [hcongr, Finset.sum_ite_eq]

private lemma movingAverageKernel_eq_sum_biUnion (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
    {I : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (hp : p ∈ I) :
    movingAverageKernel S w p q =
      ∑ u ∈ I.biUnion (fun r ↦ S.image (fun a ↦ r - a)),
        (if p - u ∈ S then w (p - u) else 0) * (if q - u ∈ S then w (q - u) else 0) := by
  let U : Finset (ℤ × ℤ) := I.biUnion (fun r ↦ S.image (fun a ↦ r - a))
  have hexp (u : ℤ × ℤ) :
      (if p - u ∈ S then w (p - u) else 0) * (if q - u ∈ S then w (q - u) else 0) =
        ∑ a ∈ S, ∑ b ∈ S, if p - a = u ∧ q - b = u then w a * w b else 0 := by
    rw [← sum_ite_sub_eq S w p u, ← sum_ite_sub_eq S w q u, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h1 : p - a = u <;> by_cases h2 : q - b = u <;> simp [h1, h2]
  change movingAverageKernel S w p q = ∑ u ∈ U, _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap :
      (∑ a ∈ S, ∑ u ∈ U, ∑ b ∈ S, if p - a = u ∧ q - b = u then w a * w b else 0) =
        ∑ a ∈ S, ∑ b ∈ S, ∑ u ∈ U, if p - a = u ∧ q - b = u then w a * w b else 0 :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [hswap, movingAverageKernel_def]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hmemU : p - a ∈ U :=
    Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩
  have hterm :
      (∑ u ∈ U, if p - a = u ∧ q - b = u then w a * w b else 0) =
        ∑ u ∈ U, if p - a = u then (if p - a = q - b then w a * w b else 0) else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h1 : p - a = u <;> by_cases h2 : p - a = q - b
    · subst h1; simp [h2]
    · subst h1; simp [h2, eq_comm]
    · simp [h1]
    · simp [h1]
  rw [hterm, Finset.sum_ite_eq]
  simp [hmemU]

/-- Every finite-support moving-average kernel on `ℤ × ℤ` is a positive-semidefinite covariance
kernel. -/
theorem isCovarianceKernel_movingAverageKernel (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    IsCovarianceKernel (movingAverageKernel S w) := by
  intro I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by
      simpa using (movingAverageKernel_symm S w j.1 i.1)) fun c ↦ ?_
  let U : Finset (ℤ × ℤ) := I.biUnion (fun r ↦ S.image (fun a ↦ r - a))
  let f : ℤ × ℤ → ℤ × ℤ → ℝ := fun p u ↦ if p - u ∈ S then w (p - u) else 0
  have hquad :
      star c ⬝ᵥ ((Matrix.of fun i j : I ↦ movingAverageKernel S w i.1 j.1) *ᵥ c) =
        ∑ u ∈ U, (∑ i : I, c i * f i.1 u) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    have hsplit :
        (∑ i : I, ∑ j : I, c i * (movingAverageKernel S w i.1 j.1 * c j)) =
          ∑ i : I, ∑ j : I, ∑ u ∈ U, (c i * f i.1 u) * (c j * f j.1 u) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [movingAverageKernel_eq_sum_biUnion S w i.2, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [f, U]
      ring
    have hswap1 :
        (∑ i : I, ∑ j : I, ∑ u ∈ U, (c i * f i.1 u) * (c j * f j.1 u)) =
          ∑ i : I, ∑ u ∈ U, ∑ j : I, (c i * f i.1 u) * (c j * f j.1 u) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsplit, hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hquad]
  exact Finset.sum_nonneg fun u _ ↦ sq_nonneg _

/-- Canonical probability law on `(ℤ × ℤ) → ℝ` of a stationary Gaussian field with constant mean
`θ` and finite-support moving-average covariance kernel `movingAverageKernel S w`. -/
noncomputable def movingAverageLaw (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    Measure ((ℤ × ℤ) → ℝ) :=
  gaussianProcessLaw (fun _ ↦ θ) (movingAverageKernel S w)
    (isCovarianceKernel_movingAverageKernel S w)

/-- Definitional unfolding of `movingAverageLaw`. -/
theorem movingAverageLaw_def (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    movingAverageLaw θ S w = gaussianProcessLaw (fun _ ↦ θ) (movingAverageKernel S w)
      (isCovarianceKernel_movingAverageKernel S w) := by rfl

/-- `movingAverageLaw θ S w` is a probability measure on `(ℤ × ℤ) → ℝ`. -/
instance instIsProbabilityMeasureMovingAverageLaw (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    IsProbabilityMeasure (movingAverageLaw θ S w) := by
  rw [movingAverageLaw_def]
  infer_instance

/-- Coordinate evaluation on `(ℤ × ℤ) → ℝ` is a Gaussian process under `movingAverageLaw`. -/
theorem isGaussianProcess_eval_movingAverageLaw (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    IsGaussianProcess (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (movingAverageLaw θ S w) :=
  isGaussianProcess_eval_gaussianProcessLaw _ _ _

/-- Every coordinate has constant expectation `θ` under `movingAverageLaw θ S w`. -/
theorem integral_eval_movingAverageLaw (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
    (p : ℤ × ℤ) : (∫ ω, ω p ∂movingAverageLaw θ S w) = θ :=
  integral_eval_gaussianProcessLaw _ _ _ p

/-- Pairwise covariance of coordinate evaluations under `movingAverageLaw θ S w`. -/
theorem covariance_eval_movingAverageLaw (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ)
    (p q : ℤ × ℤ) :
    cov[fun ω : (ℤ × ℤ) → ℝ ↦ ω p, fun ω : (ℤ × ℤ) → ℝ ↦ ω q; movingAverageLaw θ S w] =
      movingAverageKernel S w p q := by
  rw [movingAverageLaw_def, covariance_eval_gaussianProcessLaw]

/-- Coordinate evaluation is shift-stationary under `movingAverageLaw θ S w`. -/
theorem isStationaryProcess_eval_movingAverageLaw (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    IsStationaryProcess (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (movingAverageLaw θ S w) := by
  rw [isStationaryProcess_iff_of_isGaussianProcess (isGaussianProcess_eval_movingAverageLaw θ S w)]
  refine ⟨fun p ↦ by simp [integral_eval_movingAverageLaw], fun p q ↦ ?_⟩
  rw [covariance_eval_movingAverageLaw, covariance_eval_movingAverageLaw,
    movingAverageKernel_zero_sub]

/-- Explicit covariance kernel `R(i, j)` of `movingAverageLaw θ S w`. -/
theorem covKernel_eval_movingAverageLaw (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) (i j : ℤ) :
    covKernel (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (movingAverageLaw θ S w) i j =
      ∑ a ∈ S, ∑ b ∈ S, if b - a = (i, j) then w a * w b else 0 := by
  rw [covKernel_def, covariance_eval_movingAverageLaw, movingAverageKernel_def]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have heq : ((0, 0) - a = (i, j) - b) ↔ (b - a = (i, j)) := by
    simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
    omega
  simp [heq]

private def diffFinset (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (S ×ˢ S).image (fun ab ↦ ab.2 - ab.1)

private lemma covKernel_movingAverageLaw_eq_zero_of_notMem (θ : ℝ) (S : Finset (ℤ × ℤ))
    (w : ℤ × ℤ → ℝ) {p : ℤ × ℤ} (hp : p ∉ diffFinset S) :
    covKernel (fun q (ω : (ℤ × ℤ) → ℝ) ↦ ω q) (movingAverageLaw θ S w) p.1 p.2 = 0 := by
  rw [covKernel_eval_movingAverageLaw]
  refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
  have hmem : b - a ∈ diffFinset S :=
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hne : b - a ≠ (p.1, p.2) := fun heq ↦ hp (by simpa [heq] using hmem)
  simp [hne]

/-- The covariance kernel of `movingAverageLaw θ S w` is absolutely summable on `ℤ × ℤ`. -/
theorem summable_abs_covKernel_movingAverageLaw (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    Summable (fun p : ℤ × ℤ ↦
      |covKernel (fun q (ω : (ℤ × ℤ) → ℝ) ↦ ω q) (movingAverageLaw θ S w) p.1 p.2|) := by
  refine summable_of_ne_finset_zero (s := diffFinset S) fun p hp ↦ ?_
  rw [covKernel_movingAverageLaw_eq_zero_of_notMem θ S w hp, abs_zero]

/-- The total double covariance sum of `movingAverageLaw θ S w` equals `(∑ a ∈ S, w a) ^ 2`. -/
theorem tsum_covKernel_movingAverageLaw (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    (∑' i : ℤ, ∑' j : ℤ,
      covKernel (fun q (ω : (ℤ × ℤ) → ℝ) ↦ ω q) (movingAverageLaw θ S w) i j) =
      (∑ a ∈ S, w a) ^ 2 := by
  rw [tsum_covKernel_eq_tsum_prod (summable_abs_covKernel_movingAverageLaw θ S w),
    tsum_eq_sum (s := diffFinset S)
      (fun p hp ↦ covKernel_movingAverageLaw_eq_zero_of_notMem θ S w hp)]
  simp_rw [covKernel_eval_movingAverageLaw]
  rw [Finset.sum_comm]
  have hswap :
      (∑ a ∈ S, ∑ p ∈ diffFinset S, ∑ b ∈ S,
          if b - a = (p.1, p.2) then w a * w b else 0) =
        ∑ a ∈ S, ∑ b ∈ S, ∑ p ∈ diffFinset S,
          if b - a = p then w a * w b else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]
  have hcollapse :
      (∑ a ∈ S, ∑ b ∈ S, ∑ p ∈ diffFinset S, if b - a = p then w a * w b else 0) =
        ∑ a ∈ S, ∑ b ∈ S, w a * w b := by
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
    have hmem : b - a ∈ diffFinset S :=
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    rw [Finset.sum_ite_eq]
    simp [hmem]
  rw [hcollapse, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]

/-- The asymptotic variance of `movingAverageLaw θ S w` equals `4 * (∑ a ∈ S, w a) ^ 2`. -/
theorem asymptoticVar_movingAverageLaw (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    asymptoticVar (fun q (ω : (ℤ × ℤ) → ℝ) ↦ ω q) (movingAverageLaw θ S w) =
      4 * (∑ a ∈ S, w a) ^ 2 := by
  rw [asymptoticVar_def, tsum_covKernel_movingAverageLaw]

/-- Exact horizontal axis sum `∑' i, R(i, 0)` for `movingAverageLaw θ S w`. -/
theorem tsum_covKernel_fst_zero_movingAverageLaw (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    (∑' i : ℤ, covKernel (fun q (ω : (ℤ × ℤ) → ℝ) ↦ ω q) (movingAverageLaw θ S w) i 0) =
      ∑ a ∈ S, ∑ b ∈ S, if b.2 = a.2 then w a * w b else 0 := by
  let I₀ : Finset ℤ := (S ×ˢ S).image (fun ab ↦ ab.2.1 - ab.1.1)
  have hzero : ∀ i ∉ I₀,
      covKernel (fun q (ω : (ℤ × ℤ) → ℝ) ↦ ω q) (movingAverageLaw θ S w) i 0 = 0 := by
    intro i hi
    rw [covKernel_eval_movingAverageLaw]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    have hmem : b.1 - a.1 ∈ I₀ :=
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    have hne : b - a ≠ (i, 0) := fun heq ↦ hi (by
      have h1 : b.1 - a.1 = i := (Prod.ext_iff.mp heq).1
      simpa [h1] using hmem)
    simp [hne]
  rw [tsum_eq_sum hzero]
  simp_rw [covKernel_eval_movingAverageLaw]
  rw [Finset.sum_comm]
  have hswap :
      (∑ a ∈ S, ∑ i ∈ I₀, ∑ b ∈ S, if b - a = (i, 0) then w a * w b else 0) =
        ∑ a ∈ S, ∑ b ∈ S, ∑ i ∈ I₀, if b - a = (i, 0) then w a * w b else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have hmem : b.1 - a.1 ∈ I₀ :=
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hrewrite :
      (∑ i ∈ I₀, if b - a = (i, 0) then w a * w b else 0) =
        ∑ i ∈ I₀, if b.1 - a.1 = i then (if b.2 = a.2 then w a * w b else 0) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (b - a = (i, 0)) ↔ (b.1 - a.1 = i ∧ b.2 = a.2) := by
      simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, sub_eq_zero]
    by_cases h1 : b.1 - a.1 = i <;> by_cases h2 : b.2 = a.2 <;> simp [heq, h1, h2]
  rw [hrewrite, Finset.sum_ite_eq]
  simp [hmem]

/-- Exact vertical axis sum `∑' j, R(0, j)` for `movingAverageLaw θ S w`. -/
theorem tsum_covKernel_zero_snd_movingAverageLaw (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    (∑' j : ℤ, covKernel (fun q (ω : (ℤ × ℤ) → ℝ) ↦ ω q) (movingAverageLaw θ S w) 0 j) =
      ∑ a ∈ S, ∑ b ∈ S, if b.1 = a.1 then w a * w b else 0 := by
  let J₀ : Finset ℤ := (S ×ˢ S).image (fun ab ↦ ab.2.2 - ab.1.2)
  have hzero : ∀ j ∉ J₀,
      covKernel (fun q (ω : (ℤ × ℤ) → ℝ) ↦ ω q) (movingAverageLaw θ S w) 0 j = 0 := by
    intro j hj
    rw [covKernel_eval_movingAverageLaw]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    have hmem : b.2 - a.2 ∈ J₀ :=
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
    have hne : b - a ≠ (0, j) := fun heq ↦ hj (by
      have h2 : b.2 - a.2 = j := (Prod.ext_iff.mp heq).2
      simpa [h2] using hmem)
    simp [hne]
  rw [tsum_eq_sum hzero]
  simp_rw [covKernel_eval_movingAverageLaw]
  rw [Finset.sum_comm]
  have hswap :
      (∑ a ∈ S, ∑ j ∈ J₀, ∑ b ∈ S, if b - a = (0, j) then w a * w b else 0) =
        ∑ a ∈ S, ∑ b ∈ S, ∑ j ∈ J₀, if b - a = (0, j) then w a * w b else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have hmem : b.2 - a.2 ∈ J₀ :=
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hrewrite :
      (∑ j ∈ J₀, if b - a = (0, j) then w a * w b else 0) =
        ∑ j ∈ J₀, if b.2 - a.2 = j then (if b.1 = a.1 then w a * w b else 0) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (b - a = (0, j)) ↔ (b.1 = a.1 ∧ b.2 - a.2 = j) := by
      simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, sub_eq_zero]
    by_cases h1 : b.1 = a.1 <;> by_cases h2 : b.2 - a.2 = j <;> simp [heq, h1, h2]
  rw [hrewrite, Finset.sum_ite_eq]
  simp [hmem]

/-- Exact finite-sum formula for `asymptoticMean` of `movingAverageLaw θ S w`. -/
theorem asymptoticMean_movingAverageLaw (θ : ℝ) (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℝ) :
    asymptoticMean (fun q (ω : (ℤ × ℤ) → ℝ) ↦ ω q) (movingAverageLaw θ S w) θ =
      (2 * θ)⁻¹ *
        ((∑ a ∈ S, ∑ b ∈ S, if b.2 = a.2 then w a * w b else 0) +
          (∑ a ∈ S, ∑ b ∈ S, if b.1 = a.1 then w a * w b else 0)) := by
  have hsum := summable_abs_covKernel_movingAverageLaw θ S w
  rw [asymptoticMean_def,
    (summable_covKernel_fst hsum 0).tsum_add (summable_covKernel_snd hsum 0),
    tsum_covKernel_fst_zero_movingAverageLaw, tsum_covKernel_zero_snd_movingAverageLaw]

end MovingAverageFields

/-! ### 2. Model 1: Anisotropic correlated 2D stationary Gaussian field -/

section CorrelatedBenchmark

/-- Three-point lattice support `{(0, 0), (1, 0), (0, 1)}` for the anisotropic correlated
moving-average benchmark field. -/
def correlatedSupport : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}

/-- Definitional unfolding of `correlatedSupport`. -/
theorem correlatedSupport_def : correlatedSupport = {(0, 0), (1, 0), (0, 1)} := by rfl

/-- Anisotropic moving-average weights `w(0, 0) = 1`, `w(1, 0) = 1/2`, `w(0, 1) = 1/3`. -/
noncomputable def correlatedWeights : ℤ × ℤ → ℝ :=
  fun p ↦ if p = (0, 0) then 1 else if p = (1, 0) then 1 / 2 else if p = (0, 1) then 1 / 3 else 0

/-- Definitional unfolding of `correlatedWeights`. -/
theorem correlatedWeights_def :
    correlatedWeights =
      fun p : ℤ × ℤ ↦
        if p = (0, 0) then 1
        else if p = (1, 0) then 1 / 2
        else if p = (0, 1) then 1 / 3
        else 0 := by rfl

/-- Pointwise evaluation of `correlatedWeights`. -/
@[simp, grind =]
theorem correlatedWeights_apply (p : ℤ × ℤ) :
    correlatedWeights p =
      if p = (0, 0) then 1 else if p = (1, 0) then 1 / 2 else if p = (0, 1) then 1 / 3 else 0 := by
  rfl

private lemma sum_correlatedSupport (f : ℤ × ℤ → ℝ) :
    (∑ a ∈ correlatedSupport, f a) = f (0, 0) + f (1, 0) + f (0, 1) := by
  have h1 : ((0 : ℤ), (0 : ℤ)) ∉ ({(1, 0), (0, 1)} : Finset (ℤ × ℤ)) := by decide
  have h2 : ((1 : ℤ), (0 : ℤ)) ∉ ({(0, 1)} : Finset (ℤ × ℤ)) := by decide
  rw [correlatedSupport_def, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  ring

/-- Canonical law on `(ℤ × ℤ) → ℝ` of the genuinely correlated, anisotropic stationary Gaussian
field with constant mean `θ` and moving-average weights `(1, 1/2, 1/3)` on
`{(0, 0), (1, 0), (0, 1)}`. -/
noncomputable def correlatedBenchmarkLaw (θ : ℝ) : Measure ((ℤ × ℤ) → ℝ) :=
  movingAverageLaw θ correlatedSupport correlatedWeights

/-- Definitional unfolding of `correlatedBenchmarkLaw`. -/
theorem correlatedBenchmarkLaw_def (θ : ℝ) :
    correlatedBenchmarkLaw θ = movingAverageLaw θ correlatedSupport correlatedWeights := by rfl

/-- `correlatedBenchmarkLaw θ` is a probability measure on `(ℤ × ℤ) → ℝ`. -/
instance instIsProbabilityMeasureCorrelatedBenchmarkLaw (θ : ℝ) :
    IsProbabilityMeasure (correlatedBenchmarkLaw θ) := by
  rw [correlatedBenchmarkLaw_def]
  infer_instance

/-- Coordinate evaluation on `(ℤ × ℤ) → ℝ` is a Gaussian process under
`correlatedBenchmarkLaw θ`. -/
theorem isGaussianProcess_eval_correlatedBenchmarkLaw (θ : ℝ) :
    IsGaussianProcess (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (correlatedBenchmarkLaw θ) :=
  isGaussianProcess_eval_movingAverageLaw θ correlatedSupport correlatedWeights

/-- Coordinate evaluation is shift-stationary under `correlatedBenchmarkLaw θ`. -/
theorem isStationaryProcess_eval_correlatedBenchmarkLaw (θ : ℝ) :
    IsStationaryProcess (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (correlatedBenchmarkLaw θ) :=
  isStationaryProcess_eval_movingAverageLaw θ correlatedSupport correlatedWeights

/-- Every coordinate has constant expectation `θ` under `correlatedBenchmarkLaw θ`. -/
theorem integral_eval_correlatedBenchmarkLaw (θ : ℝ) (p : ℤ × ℤ) :
    (∫ ω, ω p ∂correlatedBenchmarkLaw θ) = θ :=
  integral_eval_movingAverageLaw θ correlatedSupport correlatedWeights p

/-- Origin variance `R(0, 0) = 49 / 36` for `correlatedBenchmarkLaw θ`. -/
theorem covKernel_correlatedBenchmarkLaw_zero_zero (θ : ℝ) :
    covKernel (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (correlatedBenchmarkLaw θ) 0 0 = 49 / 36 := by
  rw [correlatedBenchmarkLaw_def, covKernel_eval_movingAverageLaw]
  simp only [sum_correlatedSupport, correlatedWeights_apply, Prod.ext_iff, Prod.fst_sub,
    Prod.snd_sub]
  norm_num

/-- Horizontal nearest-neighbor covariance `R(1, 0) = 1 / 2` for `correlatedBenchmarkLaw θ`. -/
theorem covKernel_correlatedBenchmarkLaw_one_zero (θ : ℝ) :
    covKernel (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (correlatedBenchmarkLaw θ) 1 0 = 1 / 2 := by
  rw [correlatedBenchmarkLaw_def, covKernel_eval_movingAverageLaw]
  simp only [sum_correlatedSupport, correlatedWeights_apply, Prod.ext_iff, Prod.fst_sub,
    Prod.snd_sub]
  norm_num

/-- Vertical nearest-neighbor covariance `R(0, 1) = 1 / 3` for `correlatedBenchmarkLaw θ`. -/
theorem covKernel_correlatedBenchmarkLaw_zero_one (θ : ℝ) :
    covKernel (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (correlatedBenchmarkLaw θ) 0 1 = 1 / 3 := by
  rw [correlatedBenchmarkLaw_def, covKernel_eval_movingAverageLaw]
  simp only [sum_correlatedSupport, correlatedWeights_apply, Prod.ext_iff, Prod.fst_sub,
    Prod.snd_sub]
  norm_num

/-- The covariance kernel of `correlatedBenchmarkLaw θ` is absolutely summable on `ℤ × ℤ`. -/
theorem summable_abs_covKernel_correlatedBenchmarkLaw (θ : ℝ) :
    Summable (fun p : ℤ × ℤ ↦
      |covKernel (fun q (ω : (ℤ × ℤ) → ℝ) ↦ ω q) (correlatedBenchmarkLaw θ) p.1 p.2|) :=
  summable_abs_covKernel_movingAverageLaw θ correlatedSupport correlatedWeights

/-- Total double covariance sum `∑_{i, j} R(i, j) = 121 / 36` for `correlatedBenchmarkLaw θ`. -/
theorem tsum_covKernel_correlatedBenchmarkLaw (θ : ℝ) :
    (∑' i : ℤ, ∑' j : ℤ,
      covKernel (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (correlatedBenchmarkLaw θ) i j) = 121 / 36 := by
  rw [correlatedBenchmarkLaw_def, tsum_covKernel_movingAverageLaw]
  simp only [sum_correlatedSupport, correlatedWeights_apply, Prod.ext_iff]
  norm_num

/-- The total double covariance sum of `correlatedBenchmarkLaw θ` is nonzero. -/
theorem tsum_covKernel_correlatedBenchmarkLaw_ne_zero (θ : ℝ) :
    (∑' i : ℤ, ∑' j : ℤ,
      covKernel (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (correlatedBenchmarkLaw θ) i j) ≠ 0 := by
  rw [tsum_covKernel_correlatedBenchmarkLaw]
  norm_num

/-- The asymptotic variance of `correlatedBenchmarkLaw θ` equals `121 / 9`. -/
theorem asymptoticVar_correlatedBenchmarkLaw (θ : ℝ) :
    asymptoticVar (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (correlatedBenchmarkLaw θ) = 121 / 9 := by
  rw [asymptoticVar_def, tsum_covKernel_correlatedBenchmarkLaw]
  norm_num

/-- Exact rational formula for the asymptotic mean of `correlatedBenchmarkLaw θ`:
`α = 79 / (36 * θ)`. -/
theorem asymptoticMean_correlatedBenchmarkLaw (θ : ℝ) :
    asymptoticMean (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (correlatedBenchmarkLaw θ) θ =
      79 / (36 * θ) := by
  rw [correlatedBenchmarkLaw_def, asymptoticMean_movingAverageLaw]
  have hsum :
      ((∑ a ∈ correlatedSupport, ∑ b ∈ correlatedSupport,
          if b.2 = a.2 then correlatedWeights a * correlatedWeights b else 0) +
        (∑ a ∈ correlatedSupport, ∑ b ∈ correlatedSupport,
          if b.1 = a.1 then correlatedWeights a * correlatedWeights b else 0)) = 79 / 18 := by
    simp only [sum_correlatedSupport, correlatedWeights_apply, Prod.ext_iff]
    norm_num
  rw [hsum]
  by_cases hθ : θ = 0
  · simp [hθ]
  · field_simp [hθ]
    norm_num

/-- For `0 < θ`, the asymptotic mean of `correlatedBenchmarkLaw θ` is strictly positive. -/
theorem asymptoticMean_correlatedBenchmarkLaw_pos {θ : ℝ} (hθ : 0 < θ) :
    0 < asymptoticMean (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) (correlatedBenchmarkLaw θ) θ := by
  rw [asymptoticMean_correlatedBenchmarkLaw]
  positivity

/-- **Correlated Non-Vacuity Witness**: for every `θ > 0`, there exists a nontrivial probability
space supporting an anisotropic, genuinely correlated stationary Gaussian field on `ℤ × ℤ`
(`R(1, 0) = 1/2`, `R(0, 1) = 1/3`) satisfying all standing hypotheses of the main theorem. -/
theorem exists_nontrivial_correlated_stationary_gaussian_setup {θ : ℝ} (hθ : 0 < θ) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Z : ℤ × ℤ → Ω → ℝ),
      IsGaussianProcess Z P ∧ IsStationaryProcess Z P ∧ (∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) ∧
      Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|) ∧
      (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) ≠ 0 ∧
      covKernel Z P 1 0 = 1 / 2 ∧ covKernel Z P 0 1 = 1 / 3 ∧
      covKernel Z P 1 0 ≠ covKernel Z P 0 1 ∧
      0 < asymptoticMean Z P θ ∧ asymptoticMean Z P θ = 79 / (36 * θ) ∧
      asymptoticVar Z P = 121 / 9 := by
  refine ⟨(ℤ × ℤ) → ℝ, inferInstance, inferInstance, correlatedBenchmarkLaw θ, inferInstance,
    fun p ω ↦ ω p, isGaussianProcess_eval_correlatedBenchmarkLaw θ,
    isStationaryProcess_eval_correlatedBenchmarkLaw θ, integral_eval_correlatedBenchmarkLaw θ,
    summable_abs_covKernel_correlatedBenchmarkLaw θ,
    tsum_covKernel_correlatedBenchmarkLaw_ne_zero θ,
    covKernel_correlatedBenchmarkLaw_one_zero θ, covKernel_correlatedBenchmarkLaw_zero_one θ, ?_,
    asymptoticMean_correlatedBenchmarkLaw_pos hθ, asymptoticMean_correlatedBenchmarkLaw θ,
    asymptoticVar_correlatedBenchmarkLaw θ⟩
  rw [covKernel_correlatedBenchmarkLaw_one_zero, covKernel_correlatedBenchmarkLaw_zero_one]
  norm_num

end CorrelatedBenchmark

/-! ### 3. Model 2: Zero-sum moving-average stationary Gaussian field -/

section ZeroSumModel

/-- Two-point lattice support `{(0, 0), (0, 1)}` for the zero-sum moving-average field. -/
def zeroSumSupport : Finset (ℤ × ℤ) := {(0, 0), (0, 1)}

/-- Definitional unfolding of `zeroSumSupport`. -/
theorem zeroSumSupport_def : zeroSumSupport = {(0, 0), (0, 1)} := by rfl

/-- Zero-sum moving-average weights `w(0, 0) = 1`, `w(0, 1) = -1`. -/
def zeroSumWeights : ℤ × ℤ → ℝ :=
  fun p ↦ if p = (0, 0) then 1 else if p = (0, 1) then -1 else 0

/-- Definitional unfolding of `zeroSumWeights`. -/
theorem zeroSumWeights_def :
    zeroSumWeights = fun p : ℤ × ℤ ↦ if p = (0, 0) then 1 else if p = (0, 1) then -1 else 0 := by
  rfl

/-- Pointwise evaluation of `zeroSumWeights`. -/
@[simp, grind =]
theorem zeroSumWeights_apply (p : ℤ × ℤ) :
    zeroSumWeights p = if p = (0, 0) then 1 else if p = (0, 1) then -1 else 0 := by rfl

private lemma sum_zeroSumSupport (f : ℤ × ℤ → ℝ) :
    (∑ a ∈ zeroSumSupport, f a) = f (0, 0) + f (0, 1) := by
  have h1 : ((0 : ℤ), (0 : ℤ)) ∉ ({(0, 1)} : Finset (ℤ × ℤ)) := by decide
  rw [zeroSumSupport_def, Finset.sum_insert h1, Finset.sum_singleton]

/-- Canonical law on `(ℤ × ℤ) → ℝ` of the unit-mean stationary Gaussian field with moving-average
weights `(1, -1)` on `{(0, 0), (0, 1)}`, realizing vanishing total covariance sum `∑_{i, j} R = 0`
together with nonzero asymptotic mean shift `α = 1`. -/
noncomputable def zeroSumGaussianLaw : Measure ((ℤ × ℤ) → ℝ) :=
  movingAverageLaw 1 zeroSumSupport zeroSumWeights

/-- Definitional unfolding of `zeroSumGaussianLaw`. -/
theorem zeroSumGaussianLaw_def :
    zeroSumGaussianLaw = movingAverageLaw 1 zeroSumSupport zeroSumWeights := by rfl

/-- `zeroSumGaussianLaw` is a probability measure on `(ℤ × ℤ) → ℝ`. -/
instance instIsProbabilityMeasureZeroSumGaussianLaw :
    IsProbabilityMeasure zeroSumGaussianLaw := by
  rw [zeroSumGaussianLaw_def]
  infer_instance

/-- Coordinate evaluation on `(ℤ × ℤ) → ℝ` is a Gaussian process under `zeroSumGaussianLaw`. -/
theorem isGaussianProcess_eval_zeroSumGaussianLaw :
    IsGaussianProcess (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) zeroSumGaussianLaw :=
  isGaussianProcess_eval_movingAverageLaw 1 zeroSumSupport zeroSumWeights

/-- Coordinate evaluation is shift-stationary under `zeroSumGaussianLaw`. -/
theorem isStationaryProcess_eval_zeroSumGaussianLaw :
    IsStationaryProcess (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) zeroSumGaussianLaw :=
  isStationaryProcess_eval_movingAverageLaw 1 zeroSumSupport zeroSumWeights

/-- Every coordinate has constant expectation `1` under `zeroSumGaussianLaw`. -/
theorem integral_eval_zeroSumGaussianLaw :
    ∀ p : ℤ × ℤ, (∫ ω, ω p ∂zeroSumGaussianLaw) = 1 :=
  integral_eval_movingAverageLaw 1 zeroSumSupport zeroSumWeights

/-- Origin variance `R(0, 0) = 2` for `zeroSumGaussianLaw`. -/
theorem covKernel_zeroSumGaussianLaw_zero_zero :
    covKernel (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) zeroSumGaussianLaw 0 0 = 2 := by
  rw [zeroSumGaussianLaw_def, covKernel_eval_movingAverageLaw]
  simp only [sum_zeroSumSupport, zeroSumWeights_apply, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  norm_num

/-- Vertical lag-`1` covariance `R(0, 1) = -1` for `zeroSumGaussianLaw`. -/
theorem covKernel_zeroSumGaussianLaw_zero_one :
    covKernel (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) zeroSumGaussianLaw 0 1 = -1 := by
  rw [zeroSumGaussianLaw_def, covKernel_eval_movingAverageLaw]
  simp only [sum_zeroSumSupport, zeroSumWeights_apply, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  norm_num

/-- Vertical lag-`(-1)` covariance `R(0, -1) = -1` for `zeroSumGaussianLaw`. -/
theorem covKernel_zeroSumGaussianLaw_zero_neg_one :
    covKernel (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) zeroSumGaussianLaw 0 (-1) = -1 := by
  rw [zeroSumGaussianLaw_def, covKernel_eval_movingAverageLaw]
  simp only [sum_zeroSumSupport, zeroSumWeights_apply, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
  norm_num

/-- The covariance kernel of `zeroSumGaussianLaw` is absolutely summable on `ℤ × ℤ`. -/
theorem summable_abs_covKernel_zeroSumGaussianLaw :
    Summable (fun p : ℤ × ℤ ↦
      |covKernel (fun q (ω : (ℤ × ℤ) → ℝ) ↦ ω q) zeroSumGaussianLaw p.1 p.2|) :=
  summable_abs_covKernel_movingAverageLaw 1 zeroSumSupport zeroSumWeights

/-- The total double covariance sum of `zeroSumGaussianLaw` vanishes. -/
theorem tsum_covKernel_zeroSumGaussianLaw :
    (∑' i : ℤ, ∑' j : ℤ,
      covKernel (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) zeroSumGaussianLaw i j) = 0 := by
  rw [zeroSumGaussianLaw_def, tsum_covKernel_movingAverageLaw]
  simp only [sum_zeroSumSupport, zeroSumWeights_apply, Prod.ext_iff]
  norm_num

/-- The asymptotic variance of `zeroSumGaussianLaw` vanishes (`σ² = 0`). -/
theorem asymptoticVar_zeroSumGaussianLaw :
    asymptoticVar (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) zeroSumGaussianLaw = 0 := by
  rw [asymptoticVar_def, tsum_covKernel_zeroSumGaussianLaw, mul_zero]

/-- The asymptotic mean shift of `zeroSumGaussianLaw` at `θ = 1` equals `1`. -/
theorem asymptoticMean_zeroSumGaussianLaw :
    asymptoticMean (fun p (ω : (ℤ × ℤ) → ℝ) ↦ ω p) zeroSumGaussianLaw 1 = 1 := by
  rw [zeroSumGaussianLaw_def, asymptoticMean_movingAverageLaw]
  have hsum :
      ((∑ a ∈ zeroSumSupport, ∑ b ∈ zeroSumSupport,
          if b.2 = a.2 then zeroSumWeights a * zeroSumWeights b else 0) +
        (∑ a ∈ zeroSumSupport, ∑ b ∈ zeroSumSupport,
          if b.1 = a.1 then zeroSumWeights a * zeroSumWeights b else 0)) = 2 := by
    simp only [sum_zeroSumSupport, zeroSumWeights_apply, Prod.ext_iff]
    norm_num
  rw [hsum]
  norm_num

/-- **Degenerate-Sum Nonzero-Shift Witness**: there exists a nontrivial probability space carrying a
unit-mean (`0 < θ`) stationary Gaussian field on `ℤ × ℤ` with absolutely summable covariance kernel,
vanishing double sum `∑_{i, j} R(i, j) = 0` (`σ² = 0`), and strictly nonzero asymptotic shift
`α = 1`. -/
theorem exists_nontrivial_zeroSum_stationary_gaussian_field :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Z : ℤ × ℤ → Ω → ℝ) (θ : ℝ),
      0 < θ ∧ IsGaussianProcess Z P ∧ IsStationaryProcess Z P ∧
      (∀ p : ℤ × ℤ, ∫ ω, Z p ω ∂P = θ) ∧
      Summable (fun p : ℤ × ℤ ↦ |covKernel Z P p.1 p.2|) ∧
      (∑' i : ℤ, ∑' j : ℤ, covKernel Z P i j) = 0 ∧
      asymptoticVar Z P = 0 ∧ asymptoticMean Z P θ = 1 ∧ asymptoticMean Z P θ ≠ 0 := by
  refine ⟨(ℤ × ℤ) → ℝ, inferInstance, inferInstance, zeroSumGaussianLaw, inferInstance,
    fun p ω ↦ ω p, 1, zero_lt_one, isGaussianProcess_eval_zeroSumGaussianLaw,
    isStationaryProcess_eval_zeroSumGaussianLaw, integral_eval_zeroSumGaussianLaw,
    summable_abs_covKernel_zeroSumGaussianLaw, tsum_covKernel_zeroSumGaussianLaw,
    asymptoticVar_zeroSumGaussianLaw, asymptoticMean_zeroSumGaussianLaw, ?_⟩
  rw [asymptoticMean_zeroSumGaussianLaw]
  exact one_ne_zero

end ZeroSumModel

end Papers.arxiv_2409_05858
