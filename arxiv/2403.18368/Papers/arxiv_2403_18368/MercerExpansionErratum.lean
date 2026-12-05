module
/- Source paper attribution (adapted work):
   Adapted from Eyal Neuman, Sturmius Tuschmann (https://arxiv.org/abs/2403.18368); copyright
   (c) 2025 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2403.18368/README.md. -/
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.UniformSpace.Matrix
public import Papers.arxiv_2403_18368.MatrixKernels
import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.Analysis.InnerProductSpace.Spectrum
/-!
# Erratum: Non-Uniformity on Non-Compact Domains and Repaired Mercer Expansion

This module provides a counterexample and sharp repair for the Case 1 Mercer expansion step in
`mercer-young.tex` (`arXiv:2403.18368`, lines 423–426), which
asserts that a bounded, continuous, symmetric, positive-definite matrix-valued kernel on a
separable metric space with a finite full-support Borel measure admits a Mercer expansion
converging uniformly on all of `X × X`.

1. **Counterexample on `(ℝ, gaussianReal 0 1)` (`N = 1`)**: using disjointly supported unit-height
   tent bumps centered at `n + 1 : ℕ`, the kernel `erratumMatrixKernel` is continuous, bounded,
   symmetric, and real positive definite, while `ProbabilityTheory.gaussianReal 0 1` is a finite
   Borel measure with full support `Set.univ`; yet no `L²`-bounded continuous eigenfunction family
   can yield uniform convergence of the Mercer series on `ℝ × ℝ`.
2. **Sharp repaired Mercer expansion**: for bounded, continuous, symmetric, positive-definite
   scalar and matrix-valued kernels on a separable metric space `X` with finite full-support
   Borel measure `μ`, there exist a countable index type `I`, positive eigenvalues `σ : I → ℝ`, and
   continuous `L²`-orthonormal eigenfunctions `φ` such that the Mercer series converges pointwise
   everywhere on `X × X` and uniformly on `S ×ˢ S` for every compact `S : Set X` (and hence on
   `Set.univ` when `X` is compact).

## Main declarations

* `Papers.arxiv_2403_18368.tentBump`, `Papers.arxiv_2403_18368.tentBump_def`,
  `Papers.arxiv_2403_18368.continuous_tentBump`, `Papers.arxiv_2403_18368.tentBump_nonneg`,
  `Papers.arxiv_2403_18368.tentBump_le_one`, `Papers.arxiv_2403_18368.tentBump_zero`,
  `Papers.arxiv_2403_18368.tentBump_eq_zero_of_le`,
  `Papers.arxiv_2403_18368.tentBump_ne_zero_imp`.
* `Papers.arxiv_2403_18368.erratumScalarKernel`, `Papers.arxiv_2403_18368.erratumScalarKernel_def`,
  `Papers.arxiv_2403_18368.erratumScalarKernel_eq_single`,
  `Papers.arxiv_2403_18368.continuous_erratumScalarKernel`,
  `Papers.arxiv_2403_18368.erratumScalarKernel_mem_Icc`.
* `Papers.arxiv_2403_18368.erratumMatrixKernel`, `Papers.arxiv_2403_18368.erratumMatrixKernel_def`,
  `Papers.arxiv_2403_18368.erratumMatrixKernel_apply`,
  `Papers.arxiv_2403_18368.continuous_erratumMatrixKernel`,
  `Papers.arxiv_2403_18368.isBoundedMatrixKernel_erratumMatrixKernel`,
  `Papers.arxiv_2403_18368.isSymmMatrixKernel_erratumMatrixKernel`,
  `Papers.arxiv_2403_18368.isPosDefRealMatrixKernel_erratumMatrixKernel`.
* `Papers.arxiv_2403_18368.gaussianReal_zero_one_isFiniteMeasure`,
  `Papers.arxiv_2403_18368.gaussianReal_zero_one_support_eq_univ`,
  `Papers.arxiv_2403_18368.not_uniformly_convergent_mercer_series_erratumMatrixKernel`.
* `Papers.arxiv_2403_18368.exists_countable_mercer_expansion_scalar`,
  `Papers.arxiv_2403_18368.exists_countable_mercer_expansion_matrix`,
  `Papers.arxiv_2403_18368.exists_countable_mercer_expansion_matrix_compact`.

## Source correspondence

* `mercer-young.tex` (`arXiv:2403.18368`, lines 423–426, equation `(2.15)`): Case 1 Mercer
  expansion step, which states that the Mercer expansion of a bounded, continuous, symmetric,
  positive-definite matrix-valued kernel on a separable metric space converges uniformly on
  `X × X` when `μ` is finite with full support. On non-compact `X`, uniform convergence on
  `X × X` can fail
  (`Papers.arxiv_2403_18368.not_uniformly_convergent_mercer_series_erratumMatrixKernel`);
  the sharp conclusion is pointwise convergence everywhere on `X × X` together with uniform
  convergence on `S ×ˢ S` for every compact subset `S ⊆ X`
  (`Papers.arxiv_2403_18368.exists_countable_mercer_expansion_matrix`), which upgrades to uniform
  convergence on `Set.univ` when `X` is compact
  (`Papers.arxiv_2403_18368.exists_countable_mercer_expansion_matrix_compact`).
-/

public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2403_18368

/-! ### Part A: Counterexample to global uniform convergence on `ℝ × ℝ` -/

section Counterexample

/-- Unit-height tent bump `max 0 (1 - 4 * |t|)` supported in `(-1 / 4, 1 / 4)`. -/
def tentBump (t : ℝ) : ℝ := max 0 (1 - 4 * |t|)

/-- Definitional identity for `MeasureTheory.tentBump`. -/
theorem tentBump_def (t : ℝ) : tentBump t = max 0 (1 - 4 * |t|) := by rfl

/-- `MeasureTheory.tentBump` is continuous on `ℝ`. -/
theorem continuous_tentBump : Continuous tentBump := by
  rw [show tentBump = fun t : ℝ ↦ max 0 (1 - 4 * |t|) from funext tentBump_def]
  exact continuous_const.max (continuous_const.sub (continuous_const.mul continuous_abs))

/-- `MeasureTheory.tentBump` is everywhere nonnegative. -/
theorem tentBump_nonneg (t : ℝ) : 0 ≤ tentBump t := by rw [tentBump_def]; exact le_max_left _ _

/-- `MeasureTheory.tentBump` is bounded above by `1`. -/
theorem tentBump_le_one (t : ℝ) : tentBump t ≤ 1 := by
  rw [tentBump_def]; exact max_le zero_le_one (by linarith [abs_nonneg t])

/-- Value of `MeasureTheory.tentBump` at `0`. -/
@[simp, grind =]
theorem tentBump_zero : tentBump 0 = 1 := by simp [tentBump_def]

/-- `MeasureTheory.tentBump` vanishes whenever `1 / 4 ≤ |t|`. -/
theorem tentBump_eq_zero_of_le {t : ℝ} (ht : 1 / 4 ≤ |t|) : tentBump t = 0 := by
  rw [tentBump_def]; exact max_eq_left (by linarith)

/-- Any point where `MeasureTheory.tentBump` is nonzero lies in `(-1 / 4, 1 / 4)`. -/
theorem tentBump_ne_zero_imp {t : ℝ} (ht : tentBump t ≠ 0) : |t| < 1 / 4 := by
  by_contra! h; exact ht (tentBump_eq_zero_of_le h)

private theorem tentBump_sub_nat_eq_zero_of_ne {x x₀ : ℝ} {m n : ℕ} (hmn : m ≠ n)
    (hx₀ : |x₀ - (m + 1 : ℝ)| < 1 / 2) (hx : |x - x₀| < 1 / 4) :
    tentBump (x - (n + 1 : ℝ)) = 0 := by
  have hsep : (1 : ℝ) ≤ |(n + 1 : ℝ) - (m + 1 : ℝ)| := by
    rcases lt_trichotomy m n with hlt | heq | hgt
    · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonneg (by linarith)]; linarith
    · exact absurd heq hmn
    · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonpos (by linarith)]; linarith
  have h1 : (n + 1 : ℝ) - (m + 1 : ℝ) = (x₀ - (m + 1 : ℝ) + (x - x₀)) - (x - (n + 1 : ℝ)) := by
    ring
  have h2 : |(n + 1 : ℝ) - (m + 1 : ℝ)| ≤ |x₀ - (m + 1 : ℝ) + (x - x₀)| + |x - (n + 1 : ℝ)| := by
    rw [h1]; exact abs_sub _ _
  have h3 := abs_add_le (x₀ - (m + 1 : ℝ)) (x - x₀)
  exact tentBump_eq_zero_of_le (by linarith)

/-- Scalar kernel on `ℝ × ℝ` formed by summing disjointly supported unit-height tent bumps
centered at `(n + 1, n + 1)` for `n : ℕ`. -/
def erratumScalarKernel (p : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, tentBump (p.1 - (n + 1 : ℝ)) * tentBump (p.2 - (n + 1 : ℝ))

/-- Definitional identity for `MeasureTheory.erratumScalarKernel`. -/
theorem erratumScalarKernel_def (p : ℝ × ℝ) : erratumScalarKernel p =
    ∑' n : ℕ, tentBump (p.1 - (n + 1 : ℝ)) * tentBump (p.2 - (n + 1 : ℝ)) := by rfl

private theorem erratumScalarKernel_eq_of_ball {x₀ : ℝ} {m : ℕ}
    (hx₀ : |x₀ - (m + 1 : ℝ)| < 1 / 2) {p : ℝ × ℝ} (hp : |p.1 - x₀| < 1 / 4) :
    erratumScalarKernel p = tentBump (p.1 - (m + 1 : ℝ)) * tentBump (p.2 - (m + 1 : ℝ)) := by
  rw [erratumScalarKernel_def]
  exact tsum_eq_single m fun n hnm ↦ by
    rw [tentBump_sub_nat_eq_zero_of_ne hnm.symm hx₀ hp, zero_mul]

private theorem summable_erratumScalarKernel (p : ℝ × ℝ) :
    Summable fun n : ℕ ↦ tentBump (p.1 - (n + 1 : ℝ)) * tentBump (p.2 - (n + 1 : ℝ)) := by
  by_cases h : ∃ m : ℕ, tentBump (p.1 - (m + 1 : ℝ)) ≠ 0
  · obtain ⟨m, hm⟩ := h
    refine summable_of_ne_finset_zero (s := {m}) fun n hn ↦ ?_
    rw [tentBump_sub_nat_eq_zero_of_ne (Ne.symm (Finset.mem_singleton.not.1 hn))
      ((tentBump_ne_zero_imp hm).trans (by norm_num)) (by simp), zero_mul]
  · push Not at h
    rw [show (fun n : ℕ ↦ tentBump (p.1 - (n + 1 : ℝ)) * tentBump (p.2 - (n + 1 : ℝ))) = 0 from
      funext fun n ↦ by simp [h n]]
    exact summable_zero

/-- At every point `p : ℝ × ℝ`, `MeasureTheory.erratumScalarKernel p` collapses to a single
tent-bump product `tentBump (p.1 - (n + 1)) * tentBump (p.2 - (n + 1))`. -/
theorem erratumScalarKernel_eq_single (p : ℝ × ℝ) :
    ∃ n : ℕ, erratumScalarKernel p =
      tentBump (p.1 - (n + 1 : ℝ)) * tentBump (p.2 - (n + 1 : ℝ)) := by
  by_cases h : ∃ m : ℕ, tentBump (p.1 - (m + 1 : ℝ)) ≠ 0
  · obtain ⟨m, hm⟩ := h
    exact ⟨m, erratumScalarKernel_eq_of_ball ((tentBump_ne_zero_imp hm).trans (by norm_num))
      (by simp)⟩
  · push Not at h; refine ⟨0, ?_⟩
    rw [erratumScalarKernel_def, h 0, zero_mul]
    exact (tsum_congr fun n ↦ by simp [h n]).trans tsum_zero

/-- `MeasureTheory.erratumScalarKernel` is continuous on `ℝ × ℝ`. -/
theorem continuous_erratumScalarKernel : Continuous erratumScalarKernel := by
  rw [continuous_iff_continuousAt]; intro p₀
  have hU : Metric.ball p₀.1 (1 / 4) ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 p₀ :=
    (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self (by norm_num), trivial⟩
  by_cases h : ∃ m : ℕ, |p₀.1 - (m + 1 : ℝ)| < 1 / 2
  · obtain ⟨m, hm⟩ := h
    have hev : erratumScalarKernel =ᶠ[𝓝 p₀]
        fun p : ℝ × ℝ ↦ tentBump (p.1 - (m + 1 : ℝ)) * tentBump (p.2 - (m + 1 : ℝ)) := by
      filter_upwards [hU] with p hp
      exact erratumScalarKernel_eq_of_ball hm (by simpa [Real.dist_eq] using hp.1)
    exact ((continuous_tentBump.comp (continuous_fst.sub continuous_const)).mul
      (continuous_tentBump.comp (continuous_snd.sub continuous_const))).continuousAt.congr
      hev.symm
  · push Not at h
    have hev : erratumScalarKernel =ᶠ[𝓝 p₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU] with p hp
      rw [erratumScalarKernel_def]
      refine (tsum_congr fun n ↦ ?_).trans tsum_zero
      have hdist : |p.1 - p₀.1| < 1 / 4 := by simpa [Real.dist_eq] using hp.1
      have htri : |p₀.1 - (n + 1 : ℝ)| ≤ |p.1 - (n + 1 : ℝ)| + |p.1 - p₀.1| := by
        rw [show p₀.1 - (n + 1 : ℝ) = (p.1 - (n + 1 : ℝ)) - (p.1 - p₀.1) by ring]; exact abs_sub _ _
      rw [tentBump_eq_zero_of_le (by linarith [h n]), zero_mul]
    exact continuousAt_const.congr hev.symm

/-- Values of `MeasureTheory.erratumScalarKernel` lie in `[0, 1]`. -/
theorem erratumScalarKernel_mem_Icc (p : ℝ × ℝ) : erratumScalarKernel p ∈ Set.Icc 0 1 := by
  obtain ⟨n, hn⟩ := erratumScalarKernel_eq_single p; rw [hn]
  exact ⟨mul_nonneg (tentBump_nonneg _) (tentBump_nonneg _),
    (mul_le_of_le_one_right (tentBump_nonneg _) (tentBump_le_one _)).trans (tentBump_le_one _)⟩

/-- `1 × 1` matrix-valued counterexample kernel on `ℝ × ℝ` induced by
`MeasureTheory.erratumScalarKernel`. -/
def erratumMatrixKernel (p : ℝ × ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ erratumScalarKernel p

/-- Definitional identity for `MeasureTheory.erratumMatrixKernel`. -/
theorem erratumMatrixKernel_def (p : ℝ × ℝ) :
    erratumMatrixKernel p = Matrix.of fun _ _ ↦ erratumScalarKernel p := by rfl

/-- Entrywise evaluation of `MeasureTheory.erratumMatrixKernel`. -/
@[simp, grind =]
theorem erratumMatrixKernel_apply (p : ℝ × ℝ) (i j : Fin 1) :
    erratumMatrixKernel p i j = erratumScalarKernel p := by rfl

/-- `MeasureTheory.erratumMatrixKernel` is continuous on `ℝ × ℝ`. -/
theorem continuous_erratumMatrixKernel : Continuous erratumMatrixKernel :=
  continuous_matrix fun _ _ ↦ continuous_erratumScalarKernel

/-- `Papers.arxiv_2403_18368.erratumMatrixKernel` is uniformly bounded. -/
theorem isBoundedMatrixKernel_erratumMatrixKernel :
    IsBoundedMatrixKernel erratumMatrixKernel := by
  rw [isBoundedMatrixKernel_iff]; refine ⟨1, fun p _ _ ↦ ?_⟩
  rw [erratumMatrixKernel_apply, abs_of_nonneg (erratumScalarKernel_mem_Icc p).1]
  exact (erratumScalarKernel_mem_Icc p).2

/-- `Papers.arxiv_2403_18368.erratumMatrixKernel` is symmetric. -/
theorem isSymmMatrixKernel_erratumMatrixKernel :
    IsSymmMatrixKernel erratumMatrixKernel := by
  rw [isSymmMatrixKernel_iff]; intro x y; ext i j
  simp only [erratumMatrixKernel_apply, Matrix.transpose_apply, erratumScalarKernel_def]
  exact tsum_congr fun n ↦ mul_comm _ _

/-- `Papers.arxiv_2403_18368.erratumMatrixKernel` is real positive definite. -/
theorem isPosDefRealMatrixKernel_erratumMatrixKernel :
    IsPosDefRealMatrixKernel erratumMatrixKernel := by
  rw [isPosDefRealMatrixKernel_iff]; intro n x c
  have hterm (i j : Fin n) : c i ⬝ᵥ (erratumMatrixKernel (x i, x j) *ᵥ c j) =
      ∑' m : ℕ, (c i 0 * tentBump (x i - (m + 1 : ℝ))) *
        (c j 0 * tentBump (x j - (m + 1 : ℝ))) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, erratumMatrixKernel_apply,
      erratumScalarKernel_def]
    rw [← tsum_mul_right, ← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
  have hsumm (i j : Fin n) : Summable fun m : ℕ ↦
      (c i 0 * tentBump (x i - (m + 1 : ℝ))) * (c j 0 * tentBump (x j - (m + 1 : ℝ))) := by
    rw [show (fun m : ℕ ↦ (c i 0 * tentBump (x i - (m + 1 : ℝ))) *
        (c j 0 * tentBump (x j - (m + 1 : ℝ)))) = fun m : ℕ ↦ (c i 0 * c j 0) *
        (tentBump (x i - (m + 1 : ℝ)) * tentBump (x j - (m + 1 : ℝ))) from funext fun _ ↦ by ring]
    exact (summable_erratumScalarKernel (x i, x j)).mul_left _
  simp_rw [hterm]
  rw [Finset.sum_congr rfl fun i _ ↦ (Summable.tsum_finsetSum fun j _ ↦ hsumm i j).symm,
    ← Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ hsumm i j]
  refine tsum_nonneg fun m ↦ ?_
  have hsq : (∑ i : Fin n, ∑ j : Fin n, (c i 0 * tentBump (x i - (m + 1 : ℝ))) *
      (c j 0 * tentBump (x j - (m + 1 : ℝ)))) =
      (∑ i : Fin n, c i 0 * tentBump (x i - (m + 1 : ℝ))) ^ 2 := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsq]; exact sq_nonneg _

/-- The standard Gaussian measure `ProbabilityTheory.gaussianReal 0 1` on `ℝ` is finite. -/
theorem gaussianReal_zero_one_isFiniteMeasure :
    IsFiniteMeasure (ProbabilityTheory.gaussianReal 0 1) := inferInstance

/-- The standard Gaussian measure `ProbabilityTheory.gaussianReal 0 1` has support `Set.univ`. -/
theorem gaussianReal_zero_one_support_eq_univ :
    (ProbabilityTheory.gaussianReal 0 1).support = Set.univ := by
  have hopen : (ProbabilityTheory.gaussianReal 0 1).IsOpenPosMeasure :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  exact @Measure.support_eq_univ _ _ _ (ProbabilityTheory.gaussianReal 0 1) hopen

private def bumpInterval (m : ℕ) : Set ℝ := Set.Icc ((m : ℝ) + 3 / 4) ((m : ℝ) + 5 / 4)
private theorem measurableSet_bumpInterval (m : ℕ) : MeasurableSet (bumpInterval m) :=
  measurableSet_Icc

private theorem erratumScalarKernel_at_nat_add_one (m : ℕ) (y : ℝ) :
    erratumScalarKernel ((m + 1 : ℝ), y) = tentBump (y - (m + 1 : ℝ)) := by
  have h := erratumScalarKernel_eq_of_ball (x₀ := (m + 1 : ℝ)) (m := m)
    (by norm_num) (p := ((m + 1 : ℝ), y)) (by norm_num)
  simpa [tentBump_zero] using h

private theorem tendsto_gaussianReal_bumpInterval :
    Tendsto (fun m : ℕ ↦ (ProbabilityTheory.gaussianReal 0 1).real (bumpInterval m))
      atTop (𝓝 0) := by
  let μ := ProbabilityTheory.gaussianReal 0 1
  have hdisj : Pairwise (Disjoint on bumpInterval) := by
    intro m n hmn; rw [Function.onFun, Set.disjoint_iff]; intro y ⟨hm, hn⟩
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hm.2, hn.1]
    · have h1 : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hm.1, hn.2]
  have hsumm : Summable fun m : ℕ ↦ μ.real (bumpInterval m) := by
    refine summable_of_sum_le (c := μ.real Set.univ) (fun _ ↦ measureReal_nonneg) fun s ↦ ?_
    rw [← measureReal_biUnion_finset (hdisj.set_pairwise _)
      (fun i _ ↦ measurableSet_bumpInterval i)]
    exact measureReal_mono (Set.subset_univ _)
  exact hsumm.tendsto_atTop_zero

private theorem integrable_norm_sq_of_eigenfunction_erratumScalarKernel
    (φ : C(ℝ, ℂ)) {σ : ℝ} (hσ : 0 < σ)
    (heig : ∀ x : ℝ,
      ∫ y, (erratumScalarKernel (x, y) : ℂ) * φ y ∂(ProbabilityTheory.gaussianReal 0 1) =
        (σ : ℂ) * φ x) :
    Integrable (fun y : ℝ ↦ ‖φ y‖ ^ 2) (ProbabilityTheory.gaussianReal 0 1) := by
  let μ := ProbabilityTheory.gaussianReal 0 1
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (tendsto_gaussianReal_bumpInterval.eventually (eventually_lt_nhds hσ))
  have hvan_all (x : ℝ) (hx : ∀ m : ℕ, 1 / 4 ≤ |x - (m + 1 : ℝ)|) : φ x = 0 := by
    have h0 : (σ : ℂ) * φ x = 0 := by
      rw [← heig x]
      refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
      dsimp only; rw [erratumScalarKernel_def, Pi.zero_apply]
      have hker :
          (∑' m : ℕ, tentBump (x - (m + 1 : ℝ)) * tentBump (y - (m + 1 : ℝ))) = 0 :=
        (tsum_congr fun m ↦ by rw [tentBump_eq_zero_of_le (hx m), zero_mul]).trans tsum_zero
      rw [hker, Complex.ofReal_zero, zero_mul]
    exact (mul_eq_zero.1 h0).resolve_left hσc
  have hvan_out (x : ℝ) (hx : x ∉ Set.Icc (3 / 4 : ℝ) ((M : ℝ) + 5 / 4)) : φ x = 0 := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · refine hvan_all x fun m ↦ ?_
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (by linarith : 1 / 4 ≤ (m + 1 : ℝ) - x).trans
        ((le_abs_self _).trans (abs_sub_comm _ _).le)
    · by_cases hm : ∃ m : ℕ, |x - (m + 1 : ℝ)| < 1 / 4
      · obtain ⟨m, hmx⟩ := hm
        have hmM : M ≤ m :=
          (Nat.cast_lt (α := ℝ)).1 (by linarith [(abs_lt.1 hmx).2]) |>.le
        have hrel (y : ℝ) : (tentBump (y - (m + 1 : ℝ)) : ℂ) * φ y =
            ((tentBump (y - (m + 1 : ℝ)) ^ 2 : ℝ) : ℂ) * φ (m + 1 : ℝ) := by
          by_cases hy : |y - (m + 1 : ℝ)| < 1 / 4
          · have hky (z : ℝ) : erratumScalarKernel (y, z) =
                tentBump (y - (m + 1 : ℝ)) * tentBump (z - (m + 1 : ℝ)) :=
              erratumScalarKernel_eq_of_ball (hy.trans (by norm_num)) (by simp)
            have heig_y : (σ : ℂ) * φ y =
                (tentBump (y - (m + 1 : ℝ)) : ℂ) * ((σ : ℂ) * φ (m + 1 : ℝ)) := by
              rw [← heig y, ← heig (m + 1 : ℝ), ← integral_const_mul]
              exact integral_congr_ae (.of_forall fun z ↦ by
                dsimp only
                rw [hky z, erratumScalarKernel_at_nat_add_one m z, Complex.ofReal_mul, mul_assoc])
            have hφy := mul_left_cancel₀ hσc (by rw [heig_y]; ring :
              (σ : ℂ) * φ y = (σ : ℂ) * ((tentBump (y - (m + 1 : ℝ)) : ℂ) * φ (m + 1 : ℝ)))
            rw [hφy, sq, Complex.ofReal_mul]; ring
          · push Not at hy
            rw [tentBump_eq_zero_of_le hy, Complex.ofReal_zero, zero_mul, zero_pow two_ne_zero,
              Complex.ofReal_zero, zero_mul]
        have hint : (σ : ℂ) * φ (m + 1 : ℝ) =
            ((∫ y, tentBump (y - (m + 1 : ℝ)) ^ 2 ∂μ : ℝ) : ℂ) * φ (m + 1 : ℝ) := by
          have h1 : (σ : ℂ) * φ (m + 1 : ℝ) =
              ∫ y, (tentBump (y - (m + 1 : ℝ)) : ℂ) * φ y ∂μ := by
            rw [← heig (m + 1 : ℝ)]
            exact integral_congr_ae (.of_forall fun y ↦ by
              dsimp only; rw [erratumScalarKernel_at_nat_add_one])
          rw [h1, integral_congr_ae (.of_forall hrel), integral_mul_const, integral_complex_ofReal]
        have hI_le : ∫ y, tentBump (y - (m + 1 : ℝ)) ^ 2 ∂μ ≤ μ.real (bumpInterval m) := by
          have hc : Continuous fun y : ℝ ↦ tentBump (y - (m + 1 : ℝ)) ^ 2 :=
            (continuous_tentBump.comp (continuous_id.sub continuous_const)).pow 2
          have htb_int := Integrable.of_bound hc.aestronglyMeasurable 1 (μ := μ)
            (.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_one₀ (tentBump_nonneg _) (tentBump_le_one _))
          calc ∫ y, tentBump (y - (m + 1 : ℝ)) ^ 2 ∂μ
              ≤ ∫ y, (bumpInterval m).indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
                refine integral_mono htb_int
                  ((integrable_const (1 : ℝ)).indicator (measurableSet_bumpInterval m)) fun y ↦ ?_
                by_cases hy : y ∈ bumpInterval m
                · rw [Set.indicator_of_mem hy]
                  exact pow_le_one₀ (tentBump_nonneg _) (tentBump_le_one _)
                · rw [Set.indicator_of_notMem hy]
                  have hnot : 1 / 4 ≤ |y - (m + 1 : ℝ)| := by
                    by_contra! hlt
                    exact hy ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
                  rw [tentBump_eq_zero_of_le hnot, zero_pow two_ne_zero]
            _ = μ.real (bumpInterval m) := by
                rw [integral_indicator (measurableSet_bumpInterval m), setIntegral_const,
                  smul_eq_mul, mul_one]
        have hφm : φ (m + 1 : ℝ) = 0 := by
          have hsub : ((σ - ∫ y, tentBump (y - (m + 1 : ℝ)) ^ 2 ∂μ : ℝ) : ℂ) *
              φ (m + 1 : ℝ) = 0 := by rw [Complex.ofReal_sub, sub_mul, hint, sub_self]
          exact (mul_eq_zero.1 hsub).resolve_left
            (Complex.ofReal_ne_zero.2 (sub_pos.2 (hI_le.trans_lt (hM m hmM))).ne')
        have hφx : (σ : ℂ) * φ x =
            (tentBump (x - (m + 1 : ℝ)) : ℂ) * ((σ : ℂ) * φ (m + 1 : ℝ)) := by
          rw [← heig x, ← heig (m + 1 : ℝ), ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun z ↦ by
            dsimp only
            rw [erratumScalarKernel_eq_of_ball (hmx.trans (by norm_num)) (by simp),
              erratumScalarKernel_at_nat_add_one m z, Complex.ofReal_mul, mul_assoc])
        rw [hφm, mul_zero, mul_zero] at hφx; exact (mul_eq_zero.1 hφx).resolve_left hσc
      · push Not at hm; exact hvan_all x hm
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image φ.continuous.norm.continuousOn
  refine Integrable.of_bound (φ.continuous.norm.pow 2).aestronglyMeasurable ((max B 0) ^ 2)
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  by_cases hy : y ∈ Set.Icc (3 / 4 : ℝ) ((M : ℝ) + 5 / 4)
  · exact (hB ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  · rw [hvan_out y hy, norm_zero]; exact le_max_right _ _

/-- Counterexample refuting global uniform convergence on `ℝ × ℝ` under the Case 1 hypotheses of
`mercer-young.tex`: for any continuous `L²`-normalized eigenfunction family `(φ, σ)` of
`erratumMatrixKernel` with respect to `ProbabilityTheory.gaussianReal 0 1` and any finite subset
`F : Finset I`, the approximation error on the diagonal is at least `1 / 2` at some point
`x : ℝ`. -/
theorem not_uniformly_convergent_mercer_series_erratumMatrixKernel
    {I : Type*} (φ : I → C(ℝ, ℂ))
    (hφ_norm : ∀ k, ∫ y, ‖φ k y‖ ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) ≤ 1)
    (σ : I → ℝ) (hσ_pos : ∀ k, 0 < σ k)
    (heig : ∀ k x,
      ∫ y, (erratumScalarKernel (x, y) : ℂ) * φ k y ∂(ProbabilityTheory.gaussianReal 0 1) =
        (σ k : ℂ) * φ k x)
    (F : Finset I) :
    ∃ x : ℝ, 1 / 2 ≤
      ‖(erratumMatrixKernel (x, x) 0 0 : ℂ) -
        ∑ k ∈ F, (σ k : ℂ) * star (φ k x) * φ k x‖ := by
  let μ := ProbabilityTheory.gaussianReal 0 1
  let S : ℝ := ∑ k ∈ F, (σ k)⁻¹
  have hlim : Tendsto (fun m : ℕ ↦ S * μ.real (bumpInterval m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_gaussianReal_bumpInterval.const_mul S
  obtain ⟨m, hm⟩ := (hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  let x : ℝ := (m : ℝ) + 1
  refine ⟨x, ?_⟩
  have hterm_le (k : I) (_ : k ∈ F) : σ k * ‖φ k x‖ ^ 2 ≤ (σ k)⁻¹ * μ.real (bumpInterval m) := by
    have hsq_int :=
      integrable_norm_sq_of_eigenfunction_erratumScalarKernel (φ k) (hσ_pos k) (heig k)
    have hmem_phi : MemLp (fun y : ℝ ↦ ‖φ k y‖) 2 μ :=
      (memLp_two_iff_integrable_sq (φ k).continuous.norm.aestronglyMeasurable).2 (by
        simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hsq_int)
    let u : Lp ℝ 2 μ :=
      indicatorConstLp 2 (measurableSet_bumpInterval m) (measure_ne_top μ (bumpInterval m)) 1
    let v : Lp ℝ 2 μ := hmem_phi.toLp (fun y : ℝ ↦ ‖φ k y‖)
    have hu_sq : ‖u‖ ^ 2 = μ.real (bumpInterval m) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hint : (∫ y, ⟪u y, u y⟫_ℝ ∂μ) =
          ∫ y, (bumpInterval m).indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ)
          (hs := measurableSet_bumpInterval m)
          (hμs := measure_ne_top μ (bumpInterval m)) (c := (1 : ℝ))] with y hy
        rw [hy, RCLike.inner_apply, conj_trivial]
        by_cases hy_mem : y ∈ bumpInterval m <;> simp [hy_mem]
      rw [hint, integral_indicator (measurableSet_bumpInterval m), setIntegral_const,
        smul_eq_mul, mul_one]
    have hv_sq : ‖v‖ ^ 2 = ∫ y, ‖φ k y‖ ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem_phi.coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, conj_trivial, sq]
    have huv_eq : ⟪u, v⟫_ℝ = ∫ y, (bumpInterval m).indicator (fun _ ↦ (1 : ℝ)) y * ‖φ k y‖ ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ)
          (hs := measurableSet_bumpInterval m)
          (hμs := measure_ne_top μ (bumpInterval m)) (c := (1 : ℝ)),
        hmem_phi.coeFn_toLp] with y hyu hyv
      rw [hyu, hyv, RCLike.inner_apply, conj_trivial, mul_comm]
    have hnorm_eig : σ k * ‖φ k x‖ ≤ ⟪u, v⟫_ℝ := by
      have heq_int : (σ k : ℂ) * φ k x = ∫ y, (tentBump (y - x) : ℂ) * φ k y ∂μ := by
        rw [← heig k x]
        exact integral_congr_ae (.of_forall fun y ↦ by
          dsimp only; rw [erratumScalarKernel_at_nat_add_one])
      have htb_cont : Continuous fun y : ℝ ↦ tentBump (y - x) :=
        continuous_tentBump.comp (continuous_id.sub continuous_const)
      have htb_int := (hmem_phi.integrable one_le_two).bdd_mul htb_cont.aestronglyMeasurable
        (c := 1) (.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (tentBump_nonneg _)]; exact tentBump_le_one _)
      have hind_meas : AEStronglyMeasurable ((bumpInterval m).indicator fun _ ↦ (1 : ℝ)) μ :=
        aestronglyMeasurable_const.indicator (measurableSet_bumpInterval m)
      have hind_int := (hmem_phi.integrable one_le_two).bdd_mul hind_meas (c := 1)
        (.of_forall fun y ↦ by by_cases hy : y ∈ bumpInterval m <;> simp [hy])
      calc σ k * ‖φ k x‖
          = ‖(σ k : ℂ) * φ k x‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ_pos k).le]
        _ = ‖∫ y, (tentBump (y - x) : ℂ) * φ k y ∂μ‖ := by rw [heq_int]
        _ ≤ ∫ y, ‖(tentBump (y - x) : ℂ) * φ k y‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ y, tentBump (y - x) * ‖φ k y‖ ∂μ := integral_congr_ae (.of_forall fun y ↦ by
            dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentBump_nonneg _)])
        _ ≤ ∫ y, (bumpInterval m).indicator (fun _ ↦ (1 : ℝ)) y * ‖φ k y‖ ∂μ := by
            refine integral_mono htb_int hind_int fun y ↦ ?_
            by_cases hy : y ∈ bumpInterval m
            · rw [Set.indicator_of_mem hy, one_mul]
              exact mul_le_of_le_one_left (norm_nonneg _) (tentBump_le_one _)
            · rw [Set.indicator_of_notMem hy, zero_mul]
              have hnot : 1 / 4 ≤ |y - x| := by
                by_contra! hlt
                exact hy ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
              rw [tentBump_eq_zero_of_le hnot, zero_mul]
        _ = ⟪u, v⟫_ℝ := huv_eq.symm
    have hsq_le : (σ k * ‖φ k x‖) ^ 2 ≤ μ.real (bumpInterval m) := by
      have h1 : (σ k * ‖φ k x‖) ^ 2 ≤ |⟪u, v⟫_ℝ| ^ 2 := by
        rw [sq_abs]
        exact pow_le_pow_left₀ (mul_nonneg (hσ_pos k).le (norm_nonneg _)) hnorm_eig 2
      have h2 := h1.trans (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2)
      nth_rw 2 [mul_pow] at h2; rw [hu_sq, hv_sq] at h2
      exact h2.trans ((mul_le_mul_of_nonneg_left (hφ_norm k) measureReal_nonneg).trans_eq
        (mul_one _))
    exact (le_inv_mul_iff₀ (hσ_pos k)).2 (by nlinarith [hsq_le])
  have hsum_norm : ‖∑ k ∈ F, (σ k : ℂ) * star (φ k x) * φ k x‖ ≤ 1 / 2 := by
    calc ‖∑ k ∈ F, (σ k : ℂ) * star (φ k x) * φ k x‖
        ≤ ∑ k ∈ F, ‖(σ k : ℂ) * star (φ k x) * φ k x‖ := norm_sum_le _ _
      _ = ∑ k ∈ F, σ k * ‖φ k x‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ_pos k).le,
            norm_star, mul_assoc, sq]
      _ ≤ ∑ k ∈ F, (σ k)⁻¹ * μ.real (bumpInterval m) := Finset.sum_le_sum hterm_le
      _ = S * μ.real (bumpInterval m) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 / 2 := hm
  have hdiag : (erratumMatrixKernel (x, x) 0 0 : ℂ) = 1 := by
    rw [erratumMatrixKernel_apply, erratumScalarKernel_at_nat_add_one m x]; simp [x]
  have hrev := norm_sub_norm_le (1 : ℂ) (∑ k ∈ F, (σ k : ℂ) * star (φ k x) * φ k x)
  rw [hdiag]; linarith [norm_one (α := ℂ)]

end Counterexample

/-! ### Part B: Sharp repaired Mercer expansion on separable metric spaces -/

section RepairedMercer

universe u

open TopologicalSpace

private theorem memLp_two_of_continuous_bounded {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {f : Y → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ C : ℝ, ∀ y : Y, |f y| ≤ C) :
    MemLp f 2 ν := by
  obtain ⟨C, hC⟩ := hf_bdd
  exact MemLp.of_bound hf_cont.aestronglyMeasurable C (.of_forall fun y ↦ by
    simpa [Real.norm_eq_abs] using hC y)

private theorem isSelfAdjoint_hilbertSchmidtIntegralCLM_of_symm {Y : Type*}
    [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {K : Y × Y → ℝ}
    (hK_mem : MemLp K 2 (ν.prod ν)) (hK_symm : ∀ x y : Y, K (x, y) = K (y, x)) :
    IsSelfAdjoint (hilbertSchmidtIntegralCLM (hK_mem.toLp K)) := by
  refine isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
    (adjointKernelL2_eq_iff.2 ?_)
  filter_upwards [hK_mem.coeFn_toLp,
    (Measure.measurePreserving_swap (μ := ν) (ν := ν)).quasiMeasurePreserving.ae_eq_comp
      hK_mem.coeFn_toLp] with p hp hpswap
  change starRingEnd ℝ ((hK_mem.toLp K) p.swap) = (hK_mem.toLp K) p
  have hpswap' : (hK_mem.toLp K) p.swap = K p.swap := hpswap
  rw [hpswap', hp, conj_trivial, Prod.swap, hK_symm]

private theorem integral_quadForm_nonneg_of_boundedContinuous {Y : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {K : Y × Y → ℝ} (hK_cont : Continuous K)
    (hK_bdd : ∃ C : ℝ, ∀ p : Y × Y, |K p| ≤ C)
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Y) (c : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, c i * K (x i, x j) * c j)
    (f : BoundedContinuousFunction Y ℝ) :
    0 ≤ ∫ p : Y × Y, f p.1 * K p * f p.2 ∂(ν.prod ν) := by
  classical
  by_cases hne : Nonempty Y
  · obtain ⟨y₀⟩ := hne
    obtain ⟨U, hU_basis⟩ := TopologicalSpace.exists_seq_basis Y
    have hU_open (k : ℕ) : IsOpen (U k) := hU_basis.isOpen (Set.mem_range_self k)
    let cell (n : ℕ) (b : Fin n → Bool) : Set Y :=
      {y : Y | ∀ i : Fin n, decide (y ∈ U i.1) = b i}
    have hcell_meas (n : ℕ) (b : Fin n → Bool) : MeasurableSet (cell n b) := by
      have hrew : cell n b = ⋂ i : Fin n, if b i then U i.1 else (U i.1)ᶜ := by
        ext y; simp only [cell, Set.mem_ofPred_eq, Set.mem_iInter]
        exact forall_congr' fun i ↦ by cases b i <;> simp
      rw [hrew]
      exact MeasurableSet.iInter fun i ↦ by
        cases b i
        · exact (hU_open i.1).measurableSet.compl
        · exact (hU_open i.1).measurableSet
    let pt (n : ℕ) (b : Fin n → Bool) : Y := if h : (cell n b).Nonempty then h.choose else y₀
    let σ (n : ℕ) (y : Y) : Fin n → Bool := fun i ↦ decide (y ∈ U i.1)
    have hpt_lim (y : Y) : Tendsto (fun n ↦ pt n (σ n y)) atTop (𝓝 y) := by
      rw [_root_.tendsto_nhds]; intro W hW_open hW_mem
      obtain ⟨_, ⟨k, rfl⟩, hyk, hkW⟩ := hU_basis.mem_nhds_iff.1 (hW_open.mem_nhds hW_mem)
      refine eventually_atTop.2 ⟨k + 1, fun n hn ↦ hkW ?_⟩
      have hne_c : (cell n (σ n y)).Nonempty := ⟨y, fun _ ↦ rfl⟩
      have hpt_mem : pt n (σ n y) ∈ cell n (σ n y) := by
        dsimp only [pt]; rw [dite_eq_left hne_c]; exact hne_c.choose_spec
      have heq := hpt_mem ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hn⟩
      have htrue : σ n y ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hn⟩ = true := by
        simpa [σ] using hyk
      rw [htrue, decide_eq_true_eq] at heq; exact heq
    let G (n : ℕ) (p : Y × Y) : ℝ :=
      f (pt n (σ n p.1)) * K (pt n (σ n p.1), pt n (σ n p.2)) * f (pt n (σ n p.2))
    have hG_sum (n : ℕ) (p : Y × Y) : G n p = ∑ b₁ : Fin n → Bool, ∑ b₂ : Fin n → Bool,
        (cell n b₁ ×ˢ cell n b₂).indicator
          (fun _ ↦ f (pt n b₁) * K (pt n b₁, pt n b₂) * f (pt n b₂)) p := by
      have hcell_iff (b : Fin n → Bool) (y : Y) : y ∈ cell n b ↔ σ n y = b := by
        simp only [cell, Set.mem_ofPred_eq, funext_iff, σ]
      symm; rw [Finset.sum_eq_single (σ n p.1)]
      · rw [Finset.sum_eq_single (σ n p.2)]
        · have hp_mem : p ∈ cell n (σ n p.1) ×ˢ cell n (σ n p.2) :=
            ⟨(hcell_iff _ _).2 rfl, (hcell_iff _ _).2 rfl⟩
          rw [Set.indicator_of_mem hp_mem]
        · intro b₂ _ hb₂
          have hp_not : p ∉ cell n (σ n p.1) ×ˢ cell n b₂ := fun h ↦
            hb₂ ((hcell_iff b₂ p.2).1 h.2).symm
          rw [Set.indicator_of_notMem hp_not]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b₁ _ hb₁
        refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
        have hp_not : p ∉ cell n b₁ ×ˢ cell n b₂ := fun h ↦ hb₁ ((hcell_iff b₁ p.1).1 h.1).symm
        rw [Set.indicator_of_notMem hp_not]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hG_meas (n : ℕ) : AEStronglyMeasurable (G n) (ν.prod ν) := by
      rw [show G n = _ from funext (hG_sum n)]
      exact Finset.aestronglyMeasurable_fun_sum _ fun b₁ _ ↦ Finset.aestronglyMeasurable_fun_sum _
        fun b₂ _ ↦ aestronglyMeasurable_const.indicator ((hcell_meas n b₁).prod (hcell_meas n b₂))
    have hG_nonneg (n : ℕ) : 0 ≤ ∫ p : Y × Y, G n p ∂(ν.prod ν) := by
      have hint_term (b₁ b₂ : Fin n → Bool) :
          Integrable ((cell n b₁ ×ˢ cell n b₂).indicator
            (fun _ ↦ f (pt n b₁) * K (pt n b₁, pt n b₂) * f (pt n b₂))) (ν.prod ν) :=
        (integrable_const _).indicator ((hcell_meas n b₁).prod (hcell_meas n b₂))
      rw [show G n = _ from funext (hG_sum n), integral_finsetSum _ fun b₁ _ ↦
        integrable_finsetSum _ fun b₂ _ ↦ hint_term b₁ b₂]
      have hsum_eq : (∑ b₁ : Fin n → Bool, ∫ p, (∑ b₂ : Fin n → Bool,
            (cell n b₁ ×ˢ cell n b₂).indicator
              (fun _ ↦ f (pt n b₁) * K (pt n b₁, pt n b₂) * f (pt n b₂)) p) ∂(ν.prod ν)) =
          ∑ b₁ : Fin n → Bool, ∑ b₂ : Fin n → Bool, (ν.real (cell n b₁) * f (pt n b₁)) *
            K (pt n b₁, pt n b₂) * (ν.real (cell n b₂) * f (pt n b₂)) := by
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [integral_finsetSum _ fun b₂ _ ↦ hint_term b₁ b₂]
        exact Finset.sum_congr rfl fun b₂ _ ↦ by
          rw [integral_indicator ((hcell_meas n b₁).prod (hcell_meas n b₂)), setIntegral_const,
            smul_eq_mul, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
            ← measureReal_def]; ring
      rw [hsum_eq]
      let e := Fintype.equivFin (Fin n → Bool)
      have h0 := hK_psd (Fintype.card (Fin n → Bool)) (fun i ↦ pt n (e.symm i))
        (fun i ↦ ν.real (cell n (e.symm i)) * f (pt n (e.symm i)))
      exact h0.trans_eq
        (Fintype.sum_equiv e.symm _ _ fun _ ↦ Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl)
    obtain ⟨C, hC⟩ := hK_bdd
    have hG_bound (n : ℕ) (p : Y × Y) : ‖G n p‖ ≤ ‖f‖ ^ 2 * max C 0 := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |f (pt n (σ n p.1))| * |K (pt n (σ n p.1), pt n (σ n p.2))| * |f (pt n (σ n p.2))|
          ≤ ‖f‖ * max C 0 * ‖f‖ := mul_le_mul (mul_le_mul (f.norm_coe_le_norm _)
            ((hC _).trans (le_max_left _ _)) (abs_nonneg _) (norm_nonneg _))
            (f.norm_coe_le_norm _) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (le_max_right _ _))
        _ = ‖f‖ ^ 2 * max C 0 := by ring
    have hG_lim (p : Y × Y) : Tendsto (fun n ↦ G n p) atTop (𝓝 (f p.1 * K p * f p.2)) := by
      have hp_lim : Tendsto (fun n ↦ (pt n (σ n p.1), pt n (σ n p.2))) atTop (𝓝 p) :=
        (@nhds_prod_eq Y Y _ _ p.1 p.2).symm ▸ (hpt_lim p.1).prodMk (hpt_lim p.2)
      exact ((f.continuous.continuousAt.tendsto.comp (hpt_lim p.1)).mul
        (hK_cont.continuousAt.tendsto.comp hp_lim)).mul
        (f.continuous.continuousAt.tendsto.comp (hpt_lim p.2))
    exact ge_of_tendsto (tendsto_integral_filter_of_norm_le_const (.of_forall hG_meas)
      ⟨‖f‖ ^ 2 * max C 0, .of_forall fun n ↦ .of_forall (hG_bound n)⟩
      (.of_forall hG_lim)) (.of_forall hG_nonneg)
  · have hEmptyP : IsEmpty (Y × Y) := ⟨fun p ↦ (not_nonempty_iff.1 hne).false p.1⟩
    simp [integral_of_isEmpty]

private theorem isPositive_hilbertSchmidtIntegralCLM_of_psd {Y : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {K : Y × Y → ℝ} (hK_cont : Continuous K) (hK_bdd : ∃ C : ℝ, ∀ p : Y × Y, |K p| ≤ C)
    (hK_symm : ∀ x y : Y, K (x, y) = K (y, x))
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Y) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * K (x i, x j) * c j)
    (hK_mem : MemLp K 2 (ν.prod ν)) :
    (hilbertSchmidtIntegralCLM (hK_mem.toLp K)).IsPositive := by
  set T_K := hilbertSchmidtIntegralCLM (hK_mem.toLp K)
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_hilbertSchmidtIntegralCLM_of_symm hK_mem hK_symm, fun u ↦ ?_⟩
  rw [real_inner_comm]
  have hclosed : IsClosed {w : Lp ℝ 2 ν | 0 ≤ ⟪w, T_K w⟫_ℝ} :=
    isClosed_le continuous_const (continuous_id.inner T_K.continuous)
  have hdense := BoundedContinuousFunction.toLp_denseRange (E := ℝ) (μ := ν) (p := 2) ℝ
    ENNReal.ofNat_ne_top
  have hmem : u ∈ closure (Set.range
      (BoundedContinuousFunction.toLp (E := ℝ) (μ := ν) (p := 2) ℝ)) := by
    rw [hdense.closure_range]; trivial
  refine hclosed.closure_subset_iff.2 (Set.range_subset_iff.2 fun f ↦ ?_) hmem
  change 0 ≤ ⟪BoundedContinuousFunction.toLp (E := ℝ) (μ := ν) (p := 2) ℝ f,
    T_K (BoundedContinuousFunction.toLp (E := ℝ) (μ := ν) (p := 2) ℝ f)⟫_ℝ
  rw [inner_hilbertSchmidtIntegralCLM_right]
  have hint_eq : (∫ p : Y × Y,
      starRingEnd ℝ ((BoundedContinuousFunction.toLp (E := ℝ) 2 ν ℝ f) p.1) *
        (hK_mem.toLp K) p * (BoundedContinuousFunction.toLp (E := ℝ) 2 ν ℝ f) p.2 ∂(ν.prod ν)) =
      ∫ p : Y × Y, f p.1 * K p * f p.2 ∂(ν.prod ν) := by
    refine integral_congr_ae ?_
    have hf1 := Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν) |>.ae_eq_comp
      (BoundedContinuousFunction.coeFn_toLp (E := ℝ) 2 ν ℝ f)
    have hf2 := Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν) |>.ae_eq_comp
      (BoundedContinuousFunction.coeFn_toLp (E := ℝ) 2 ν ℝ f)
    filter_upwards [hf1, hf2, hK_mem.coeFn_toLp] with p hp1 hp2 hpK
    dsimp only [Function.comp_apply] at hp1 hp2; rw [hp1, hp2, hpK, conj_trivial]
  rw [hint_eq]
  exact integral_quadForm_nonneg_of_boundedContinuous hK_cont hK_bdd hK_psd f

private theorem continuous_integral_kernel_mul_of_bounded {Y : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {K : Y × Y → ℝ} (hK_cont : Continuous K)
    (hK_bdd : ∃ C : ℝ, ∀ p : Y × Y, |K p| ≤ C) (u : Lp ℝ 2 ν) :
    Continuous (fun x : Y ↦ ∫ y : Y, K (x, y) * u y ∂ν) := by
  obtain ⟨C, hC⟩ := hK_bdd
  have hu_int : Integrable (fun y : Y ↦ |u y|) ν := by
    simpa only [Real.norm_eq_abs] using ((Lp.memLp u).integrable one_le_two).norm
  refine continuous_of_dominated (F := fun x y ↦ K (x, y) * u y)
    (bound := fun y ↦ max C 0 * |u y|) (fun x ↦ ?_) (fun x ↦ .of_forall fun y ↦ ?_)
    (hu_int.const_mul (max C 0)) (.of_forall fun y ↦ ?_)
  · have hKx : Continuous fun y : Y ↦ K (x, y) := by fun_prop
    have hK_mem := memLp_two_of_continuous_bounded (ν := ν) hKx ⟨C, fun y ↦ hC (x, y)⟩
    exact (memLp_one_iff_integrable.1 (hK_mem.mul (Lp.memLp u))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hC (x, y)).trans (le_max_left _ _)) (abs_nonneg _)
  · exact (hK_cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const

private theorem hilbertSchmidtIntegralCLM_rankOne_memLp {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {φ ψ : Y → ℝ} (hφ : MemLp φ 2 ν) (hψ : MemLp ψ 2 ν)
    (hP : MemLp (fun p : Y × Y ↦ φ p.1 * ψ p.2) 2 (ν.prod ν)) (u : Lp ℝ 2 ν) :
    hilbertSchmidtIntegralCLM (hP.toLp (fun p : Y × Y ↦ φ p.1 * ψ p.2)) u =
      ⟪hψ.toLp ψ, u⟫_ℝ • hφ.toLp φ := by
  have hinner : ⟪hψ.toLp ψ, u⟫_ℝ = ∫ y : Y, ψ y * u y ∂ν := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hψ.coeFn_toLp] with y hy; rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hP.coeFn_toLp,
    Lp.coeFn_smul (⟪hψ.toLp ψ, u⟫_ℝ) (hφ.toLp φ), hφ.coeFn_toLp] with x hx hsmul hφx
  have hint : (∫ y : Y, (hP.toLp (fun p : Y × Y ↦ φ p.1 * ψ p.2)) (x, y) * u y ∂ν) =
      ∫ y : Y, φ x * (ψ y * u y) ∂ν :=
    integral_congr_ae (by filter_upwards [hx] with y hy; rw [hy, mul_assoc])
  rw [hint, integral_const_mul, hsmul, Pi.smul_apply, hφx, smul_eq_mul, hinner, mul_comm]

private theorem diag_nonneg_of_isPositive_hilbertSchmidt {Y : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] {R : Y × Y → ℝ}
    (hR_cont : Continuous R) (hR_mem : MemLp R 2 (ν.prod ν))
    (hR_pos : (hilbertSchmidtIntegralCLM (hR_mem.toLp R)).IsPositive) (x : Y) :
    0 ≤ R (x, x) := by
  suffices hneg : -R (x, x) ≤ 0 by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  have hnhds : {p : Y × Y | R p < R (x, x) + ε} ∈ 𝓝 (x, x) :=
    hR_cont.continuousAt.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨U, hU, V, hV, hUV⟩ := hnhds
  obtain ⟨U', hU'_sub, hU'_open, hxU'⟩ := mem_nhds_iff.1 hU
  obtain ⟨V', hV'_sub, hV'_open, hxV'⟩ := mem_nhds_iff.1 hV
  let W : Set Y := U' ∩ V'
  have hW_open : IsOpen W := hU'_open.inter hV'_open
  have hW_ne : ν W ≠ 0 := (hW_open.measure_pos ν ⟨x, hxU', hxV'⟩).ne'
  have hW_pos : 0 < ν.real W := lt_of_le_of_ne measureReal_nonneg
    (Ne.symm ((measureReal_ne_zero_iff (measure_ne_top ν W)).2 hW_ne))
  let b : Lp ℝ 2 ν := indicatorConstLp 2 hW_open.measurableSet (measure_ne_top ν W) (1 / ν.real W)
  have hb_nonneg := hR_pos.inner_nonneg_right b
  have hb_inner : ⟪b, hilbertSchmidtIntegralCLM (hR_mem.toLp R) b⟫_ℝ =
      (∫ p in W ×ˢ W, R p ∂(ν.prod ν)) / (ν.real W * ν.real W) := by
    rw [inner_hilbertSchmidtIntegralCLM_right]
    have hae1 := Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν) |>.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (μ := ν) (hs := hW_open.measurableSet)
        (hμs := measure_ne_top ν W) (c := (1 / ν.real W)))
    have hae2 := Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν) |>.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (μ := ν) (hs := hW_open.measurableSet)
        (hμs := measure_ne_top ν W) (c := (1 / ν.real W)))
    have hint_eq : (∫ p : Y × Y, starRingEnd ℝ (b p.1) * (hR_mem.toLp R) p * b p.2 ∂(ν.prod ν)) =
        ∫ p : Y × Y, (W ×ˢ W).indicator (fun q ↦ (1 / ν.real W) * (1 / ν.real W) * R q) p
          ∂(ν.prod ν) := by
      refine integral_congr_ae ?_
      filter_upwards [hae1, hae2, hR_mem.coeFn_toLp] with p hp1 hp2 hpR
      dsimp only [Function.comp_apply] at hp1 hp2; rw [hp1, hp2, hpR, conj_trivial]
      by_cases h1 : p.1 ∈ W <;> by_cases h2 : p.2 ∈ W
      · simp only [h1, h2, Set.indicator_of_mem, Set.mem_prod, and_self]; ring
      · simp [h1, h2, show p ∉ W ×ˢ W from fun h ↦ h2 h.2]
      · simp [h1, h2, show p ∉ W ×ˢ W from fun h ↦ h1 h.1]
      · simp [h1, h2, show p ∉ W ×ˢ W from fun h ↦ h1 h.1]
    rw [hint_eq, integral_indicator (hW_open.measurableSet.prod hW_open.measurableSet),
      integral_const_mul]; ring
  have hprod_eq : (ν.prod ν).real (W ×ˢ W) = ν.real W * ν.real W := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def]
  have hle_int : ∫ p in W ×ˢ W, R p ∂(ν.prod ν) ≤ (ν.prod ν).real (W ×ˢ W) * (R (x, x) + ε) :=
    (setIntegral_mono_on (hR_mem.integrable one_le_two).integrableOn
      (integrableOn_const (measure_ne_top _ _)) (hW_open.measurableSet.prod hW_open.measurableSet)
      fun _ hp ↦ (hUV ⟨hU'_sub hp.1.1, hV'_sub hp.2.2⟩ : R _ < R (x, x) + ε).le).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])
  rw [hb_inner, ← hprod_eq] at hb_nonneg
  linarith [(div_le_iff₀ (hprod_eq ▸ mul_pos hW_pos hW_pos)).2 (by simpa [mul_comm] using hle_int)]

private theorem monotone_exhaustion_tendsto {I : Type*} {F : ℕ → Finset I}
    (hF_mono : Monotone F) (hF_univ : (⋃ n, (F n : Set I)) = Set.univ) :
    Tendsto F atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]; intro G
  suffices h : ∃ N : ℕ, G ⊆ F N by
    obtain ⟨N, hN⟩ := h; exact ⟨N, fun _ hm ↦ hN.trans (hF_mono hm)⟩
  induction G using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert k G _ ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    obtain ⟨n_k, hn_k⟩ := Set.mem_iUnion.1 (hF_univ ▸ Set.mem_univ k)
    exact ⟨max N₁ n_k, Finset.insert_subset_iff.2
      ⟨hF_mono (le_max_right _ _) hn_k, hN₁.trans (hF_mono (le_max_left _ _))⟩⟩

private theorem abs_sum_sdiff_le {Y I : Type*} [TopologicalSpace Y] [DecidableEq I]
    {σ : I → ℝ} (hσ_pos : ∀ k, 0 < σ k) (φ : I → C(Y, ℝ)) {A B : Finset I} (hAB : A ⊆ B)
    {x z : Y} {δ M ε : ℝ} (hε : 0 < ε) (hM : 0 < M) (hδ : δ ≤ ε ^ 2 / (4 * M))
    (h1 : (∑ k ∈ B, σ k * (φ k x) ^ 2) - ∑ k ∈ A, σ k * (φ k x) ^ 2 ≤ δ)
    (h2 : ∑ k ∈ B \ A, σ k * (φ k z) ^ 2 ≤ M) :
    |∑ k ∈ B, σ k * φ k x * φ k z - ∑ k ∈ A, σ k * φ k x * φ k z| ≤ ε / 2 := by
  have hsub_eq : ∑ k ∈ B, σ k * φ k x * φ k z - ∑ k ∈ A, σ k * φ k x * φ k z =
      ∑ k ∈ B \ A, (√(σ k) * φ k x) * (√(σ k) * φ k z) := by
    rw [← Finset.sum_sdiff hAB, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← mul_assoc (√(σ k) * φ k x), show √(σ k) * φ k x * √(σ k) =
        (√(σ k) * √(σ k)) * φ k x by ring, Real.mul_self_sqrt (hσ_pos k).le]
  have hleft_eq : (∑ k ∈ B \ A, (√(σ k) * φ k x) ^ 2) =
      (∑ k ∈ B, σ k * (φ k x) ^ 2) - ∑ k ∈ A, σ k * (φ k x) ^ 2 := by
    rw [← Finset.sum_sdiff hAB, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hσ_pos k).le]
  have hright_eq : (∑ k ∈ B \ A, (√(σ k) * φ k z) ^ 2) = ∑ k ∈ B \ A, σ k * (φ k z) ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hσ_pos k).le]
  have hsq : (∑ k ∈ B, σ k * φ k x * φ k z - ∑ k ∈ A, σ k * φ k x * φ k z) ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [hsub_eq]
    calc (∑ k ∈ B \ A, (√(σ k) * φ k x) * (√(σ k) * φ k z)) ^ 2
        ≤ (∑ k ∈ B \ A, (√(σ k) * φ k x) ^ 2) * (∑ k ∈ B \ A, (√(σ k) * φ k z) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (ε ^ 2 / (4 * M)) * M := mul_le_mul (hleft_eq.symm ▸ h1.trans hδ)
          (hright_eq.symm ▸ h2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (ε / 2) ^ 2 := by field_simp; norm_num
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (half_pos hε).le]; exact Real.sqrt_le_sqrt hsq

private theorem dist_sum_le_of_sdiff {Y I : Type*} [TopologicalSpace Y] [DecidableEq I]
    {σ : I → ℝ} (hσ_pos : ∀ k, 0 < σ k) (φ : I → C(Y, ℝ))
    {F : ℕ → Finset I} (hF_mono : Monotone F) {x z : Y} {L M ε : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (hpt : Tendsto (fun m ↦ ∑ k ∈ F m, σ k * φ k x * φ k z) atTop (𝓝 L)) (n : ℕ)
    (h1 : ∀ m, n ≤ m →
      (∑ k ∈ F m, σ k * (φ k x) ^ 2) - ∑ k ∈ F n, σ k * (φ k x) ^ 2 ≤ ε ^ 2 / (4 * M))
    (h2 : ∀ m, n ≤ m → ∑ k ∈ F m \ F n, σ k * (φ k z) ^ 2 ≤ M) :
    dist L (∑ k ∈ F n, σ k * φ k x * φ k z) < ε := by
  have hdiff_le (m : ℕ) (hnm : n ≤ m) :
      |L - ∑ k ∈ F n, σ k * φ k x * φ k z| ≤ |L - ∑ k ∈ F m, σ k * φ k x * φ k z| + ε / 2 := by
    have habs_le := abs_sum_sdiff_le hσ_pos φ (hF_mono hnm) hε hM le_rfl (h1 m hnm) (h2 m hnm)
    have hadd := abs_add_le (L - ∑ k ∈ F m, σ k * φ k x * φ k z)
      (∑ k ∈ F m, σ k * φ k x * φ k z - ∑ k ∈ F n, σ k * φ k x * φ k z)
    calc |L - ∑ k ∈ F n, σ k * φ k x * φ k z|
        = |(L - ∑ k ∈ F m, σ k * φ k x * φ k z) +
            (∑ k ∈ F m, σ k * φ k x * φ k z - ∑ k ∈ F n, σ k * φ k x * φ k z)| := by ring_nf
      _ ≤ |L - ∑ k ∈ F m, σ k * φ k x * φ k z| +
            |∑ k ∈ F m, σ k * φ k x * φ k z - ∑ k ∈ F n, σ k * φ k x * φ k z| := hadd
      _ ≤ |L - ∑ k ∈ F m, σ k * φ k x * φ k z| + ε / 2 := add_le_add_right habs_le _
  have hlim_rhs : Tendsto (fun m ↦ |L - ∑ k ∈ F m, σ k * φ k x * φ k z| + ε / 2)
      atTop (𝓝 (ε / 2)) := by
    have hsub : Tendsto (fun m ↦ L - ∑ k ∈ F m, σ k * φ k x * φ k z) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := L)).sub hpt
    simpa only [abs_zero, zero_add, Function.comp_def] using
      ((continuous_abs (G := ℝ)).tendsto 0 |>.comp hsub).add tendsto_const_nhds
  rw [Real.dist_eq]
  exact (ge_of_tendsto hlim_rhs ((eventually_ge_atTop n).mono fun m hm ↦ hdiff_le m hm)).trans_lt
    (half_lt_self hε)

private theorem tendstoUniformlyOn_of_diag_hasSum {Y I : Type*} [TopologicalSpace Y]
    {σ : I → ℝ} (hσ_pos : ∀ k, 0 < σ k) {φ : I → C(Y, ℝ)} {K : Y × Y → ℝ}
    (hK_cont : Continuous K) (hK_bdd : ∃ C : ℝ, ∀ p : Y × Y, |K p| ≤ C)
    (h_hasSum : ∀ x y : Y, HasSum (fun k ↦ σ k * φ k x * φ k y) (K (x, y)))
    {S : Set Y} (hs : IsCompact S) {F : ℕ → Finset I}
    (hF_mono : Monotone F) (hF_univ : (⋃ n, (F n : Set I)) = Set.univ) :
    TendstoUniformlyOn (fun n (p : Y × Y) ↦ ∑ k ∈ F n, σ k * φ k p.1 * φ k p.2)
      K atTop (S ×ˢ S) := by
  classical
  have hF_tend := monotone_exhaustion_tendsto hF_mono hF_univ
  have hdiag_unif :
      TendstoUniformlyOn (fun n (x : Y) ↦ ∑ k ∈ F n, σ k * (φ k x) ^ 2)
        (fun x ↦ K (x, x)) atTop S := by
    refine Monotone.tendstoUniformlyOn_of_forall_tendsto hs (fun n ↦ ?_) (fun x _ m n hmn ↦ ?_)
      (hK_cont.comp (continuous_id.prodMk continuous_id)).continuousOn (fun x _ ↦ ?_)
    · exact (continuous_finsetSum _ fun k _ ↦
        continuous_const.mul ((φ k).continuous.pow 2)).continuousOn
    · exact Finset.sum_le_sum_of_subset_of_nonneg (hF_mono hmn) fun k _ _ ↦
        mul_nonneg (hσ_pos k).le (sq_nonneg _)
    · have hsq_fn : (fun k ↦ σ k * (φ k x) ^ 2) = fun k ↦ σ k * φ k x * φ k x :=
        funext fun _ ↦ by ring
      rw [hsq_fn]; exact (h_hasSum x x).comp hF_tend
  obtain ⟨C₀, hC₀⟩ := hK_bdd
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.tendstoUniformlyOn_iff] at hdiag_unif ⊢
  intro ε hε
  filter_upwards [hdiag_unif (ε ^ 2 / (4 * C)) (by positivity)] with n hn p hp
  have hp1_diff : K (p.1, p.1) - ∑ k ∈ F n, σ k * (φ k p.1) ^ 2 < ε ^ 2 / (4 * C) := by
    have hlt := hn p.1 hp.1; rw [Real.dist_eq] at hlt; exact (le_abs_self _).trans_lt hlt
  have hdiag_m (m : ℕ) (y : Y) : ∑ k ∈ F m, σ k * (φ k y) ^ 2 ≤ K (y, y) := by
    rw [show (fun k ↦ σ k * (φ k y) ^ 2) = fun k ↦ σ k * φ k y * φ k y from funext fun _ ↦ by ring]
    exact (h_hasSum y y).summable.sum_le_tsum (F m) (fun k _ ↦ by
      rw [mul_assoc, ← sq]; exact mul_nonneg (hσ_pos k).le (sq_nonneg _)) |>.trans_eq
      (h_hasSum y y).tsum_eq
  refine dist_sum_le_of_sdiff hσ_pos φ hF_mono hε hC_pos ((h_hasSum p.1 p.2).comp hF_tend) n
    (fun m _ ↦ (sub_le_sub_right (hdiag_m m p.1) _).trans hp1_diff.le) (fun m _ ↦ ?_)
  calc ∑ k ∈ F m \ F n, σ k * (φ k p.2) ^ 2
      ≤ ∑ k ∈ F m, σ k * (φ k p.2) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun k _ _ ↦
          mul_nonneg (hσ_pos k).le (sq_nonneg _)
    _ ≤ K (p.2, p.2) := hdiag_m m p.2
    _ ≤ C := (le_abs_self _).trans ((hC₀ (p.2, p.2)).trans (le_max_left _ _))

private theorem continuous_mercer_sum_left {Y I : Type*}
    [TopologicalSpace Y] {K : Y × Y → ℝ} (hK_cont : Continuous K)
    (hI_cnt : Countable I) {σ : I → ℝ} (hσ_pos : ∀ k, 0 < σ k) (φ : I → C(Y, ℝ))
    (h_diag_le : ∀ (F : Finset I) (z : Y), ∑ k ∈ F, σ k * (φ k z) ^ 2 ≤ K (z, z))
    (x : Y) (h_sq_sum : Summable fun k : I ↦ σ k * (φ k x) ^ 2)
    (h_prod_sum : ∀ z : Y, Summable fun k : I ↦ σ k * φ k x * φ k z) :
    Continuous (fun z : Y ↦ ∑' k : I, σ k * φ k x * φ k z) := by
  classical
  let S_x (z : Y) : ℝ := ∑' k : I, σ k * φ k x * φ k z
  by_cases hne : Nonempty I
  · obtain ⟨enum, henum⟩ := exists_surjective_nat I
    let F (n : ℕ) : Finset I := (Finset.range n).image enum
    have hF_mono : Monotone F := fun _ _ hmn ↦ Finset.image_subset_image (Finset.range_mono hmn)
    have hF_univ : (⋃ n : ℕ, (F n : Set I)) = Set.univ := by
      ext k; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_range,
        Set.mem_univ, iff_true, F]
      obtain ⟨n, rfl⟩ := henum k; exact ⟨n + 1, n, Nat.lt_succ_self n, rfl⟩
    have hF_tend := monotone_exhaustion_tendsto hF_mono hF_univ
    rw [continuous_iff_continuousAt]
    intro z₀
    let U : Set Y := {z : Y | K (z, z) < K (z₀, z₀) + 1}
    have hU_open : IsOpen U :=
      isOpen_lt (hK_cont.comp (continuous_id.prodMk continuous_id)) continuous_const
    have h_unif : TendstoUniformlyOn (fun n z ↦ ∑ k ∈ F n, σ k * φ k x * φ k z) S_x atTop U := by
      let M : ℝ := max (K (z₀, z₀) + 1) 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hsum_x := h_sq_sum.hasSum.comp hF_tend
      have hε' : 0 < ε ^ 2 / (4 * M) := by positivity
      obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_nhds.1 hsum_x)
        (Set.Ioo ((∑' k : I, σ k * (φ k x) ^ 2) - ε ^ 2 / (4 * M))
          ((∑' k : I, σ k * (φ k x) ^ 2) + 1)) ⟨by linarith, by linarith⟩ isOpen_Ioo
      refine eventually_atTop.2 ⟨N₀, fun n hn z hz ↦ ?_⟩
      have hn_mem := (hN₀ n hn).1; dsimp only [Function.comp_apply] at hn_mem
      have htail_n : (∑' k : I, σ k * (φ k x) ^ 2) - ∑ k ∈ F n, σ k * (φ k x) ^ 2 <
          ε ^ 2 / (4 * M) := by linarith
      refine dist_sum_le_of_sdiff hσ_pos φ hF_mono hε hM_pos
        ((h_prod_sum z).hasSum.comp hF_tend) n (fun m _ ↦ ?_) (fun m _ ↦ ?_)
      · exact (sub_le_sub_right (h_sq_sum.sum_le_tsum (F m) fun k _ ↦
          mul_nonneg (hσ_pos k).le (sq_nonneg _)) _).trans htail_n.le
      · calc ∑ k ∈ F m \ F n, σ k * (φ k z) ^ 2
            ≤ ∑ k ∈ F m, σ k * (φ k z) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun k _ _ ↦
                mul_nonneg (hσ_pos k).le (sq_nonneg _)
          _ ≤ K (z, z) := h_diag_le (F m) z
          _ ≤ M := ((hz : K (z, z) < K (z₀, z₀) + 1).le).trans (le_max_left _ _)
    exact (h_unif.continuousOn (.of_forall fun n ↦ (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (φ k).continuous).continuousOn)).continuousAt
      (hU_open.mem_nhds (lt_add_one (K (z₀, z₀))))
  · have hempty : IsEmpty I := not_nonempty_iff.1 hne
    have hzero : (fun z : Y ↦ ∑' k : I, σ k * φ k x * φ k z) = fun _ ↦ 0 := by ext z; simp
    rw [hzero]; exact continuous_const

private theorem abs_mercer_sum_le {Y I : Type*} [TopologicalSpace Y] {K : Y × Y → ℝ}
    {C₀ : ℝ} (hC₀ : ∀ p : Y × Y, |K p| ≤ C₀) {σ : I → ℝ} (hσ_pos : ∀ k, 0 < σ k)
    (φ : I → C(Y, ℝ)) (h_diag_le : ∀ (F : Finset I) (z : Y), ∑ k ∈ F, σ k * (φ k z) ^ 2 ≤ K (z, z))
    {x z : Y} (h_prod_sum : Summable fun k : I ↦ σ k * φ k x * φ k z) :
    |∑' k : I, σ k * φ k x * φ k z| ≤ max C₀ 0 := by
  classical
  let C : ℝ := max C₀ 0; have hC_nn : 0 ≤ C := le_max_right _ _
  have hfin (F : Finset I) : |∑ k ∈ F, σ k * φ k x * φ k z| ≤ C := by
    have hsum_eq : ∑ k ∈ F, (√(σ k) * φ k x) * (√(σ k) * φ k z) =
        ∑ k ∈ F, σ k * φ k x * φ k z := Finset.sum_congr rfl fun k _ ↦ by
      rw [← mul_assoc (√(σ k) * φ k x), show √(σ k) * φ k x * √(σ k) =
        (√(σ k) * √(σ k)) * φ k x by ring, Real.mul_self_sqrt (hσ_pos k).le]
    have hdiag_le_C (w : Y) : ∑ k ∈ F, (√(σ k) * φ k w) ^ 2 ≤ C := by
      have heq : ∑ k ∈ F, (√(σ k) * φ k w) ^ 2 = ∑ k ∈ F, σ k * (φ k w) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hσ_pos k).le]
      exact heq ▸ (h_diag_le F w).trans
        ((le_abs_self _).trans ((hC₀ (w, w)).trans (le_max_left _ _)))
    have hsq : (∑ k ∈ F, σ k * φ k x * φ k z) ^ 2 ≤ C ^ 2 := by
      rw [← hsum_eq]
      exact (Finset.sum_mul_sq_le_sq_mul_sq F _ _).trans
        ((mul_le_mul (hdiag_le_C x) (hdiag_le_C z)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hC_nn).trans_eq (sq C).symm)
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hC_nn]; exact Real.sqrt_le_sqrt hsq
  exact le_of_tendsto ((continuous_abs.tendsto _).comp h_prod_sum.hasSum) (.of_forall hfin)

private theorem integral_abs_mul_abs_le_one {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {u v : Lp ℝ 2 ν} (hu1 : ‖u‖ = 1) (hv1 : ‖v‖ = 1) :
    ∫ z : Y, |u z| * |v z| ∂ν ≤ 1 := by
  have hu := (Lp.memLp u).norm; have hv := (Lp.memLp v).norm
  have hnorm_abs (w : Lp ℝ 2 ν) (hw : MemLp (fun z : Y ↦ ‖w z‖) 2 ν) (hw1 : ‖w‖ = 1) :
      ‖hw.toLp (fun z : Y ↦ ‖w z‖)‖ = 1 := by
    have hsq : ‖hw.toLp (fun z : Y ↦ ‖w z‖)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hint :
          (∫ z, ⟪(hw.toLp (fun z : Y ↦ ‖w z‖)) z, (hw.toLp (fun z : Y ↦ ‖w z‖)) z⟫_ℝ ∂ν) =
            ∫ z, ⟪w z, w z⟫_ℝ ∂ν := integral_congr_ae (by
        filter_upwards [hw.coeFn_toLp] with z hzw
        rw [hzw, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]; simp)
      rw [hint, ← L2.inner_def, real_inner_self_eq_norm_sq, hw1, one_pow]
    nlinarith [norm_nonneg (hw.toLp (fun z : Y ↦ ‖w z‖))]
  have heq_in :
      ∫ z : Y, |u z| * |v z| ∂ν = ⟪hu.toLp (fun z ↦ ‖u z‖), hv.toLp (fun z ↦ ‖v z‖)⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with z hzu hzv
    rw [hzu, hzv, RCLike.inner_apply, conj_trivial, mul_comm]; simp [Real.norm_eq_abs]
  rw [heq_in]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq
    (by rw [hnorm_abs u hu hu1, hnorm_abs v hv hv1, mul_one]))

private theorem hasSum_of_mercer_spectral_data {Y : Type*}
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] {K : Y × Y → ℝ}
    (hK_cont : Continuous K) (hK_bdd : ∃ C : ℝ, ∀ p : Y × Y, |K p| ≤ C)
    (hK_mem : MemLp K 2 (ν.prod ν))
    {s : Set (Lp ℝ 2 ν)} (e : HilbertBasis s ℝ (Lp ℝ 2 ν)) (nu : s → ℝ)
    (hTe : ∀ j : s, hilbertSchmidtIntegralCLM (hK_mem.toLp K) (e j) = nu j • e j)
    (hnu_nn : ∀ j : s, 0 ≤ nu j) (I : Type*) [Countable I] (toS : I → s)
    (htoS_inj : Function.Injective toS) (hpos_iff : ∀ j : s, 0 < nu j ↔ ∃ k : I, toS k = j)
    (σ : I → ℝ) (hσ_def : ∀ k, σ k = nu (toS k)) (hσ_pos : ∀ k, 0 < σ k)
    (φ : I → C(Y, ℝ)) (hφ_ae : ∀ k, (φ k : Y → ℝ) =ᵐ[ν] e (toS k))
    (hφ_eig : ∀ (k : I) (x : Y), ∫ y : Y, K (x, y) * φ k y ∂ν = σ k * φ k x)
    (h_diag_le : ∀ (F : Finset I) (x : Y), ∑ k ∈ F, σ k * (φ k x) ^ 2 ≤ K (x, x))
    (hσ_sum : Summable σ) (x y : Y) :
    HasSum (fun k : I ↦ σ k * φ k x * φ k y) (K (x, y)) := by
  classical
  have ⟨C₀, hC₀⟩ := hK_bdd
  have h_sq_sum (z : Y) : Summable fun k : I ↦ σ k * (φ k z) ^ 2 :=
    summable_of_sum_le (fun k ↦ mul_nonneg (hσ_pos k).le (sq_nonneg _)) fun F ↦ h_diag_le F z
  have h_prod_sum (z : Y) : Summable fun k : I ↦ σ k * φ k x * φ k z := by
    refine Summable.of_norm_bounded ((h_sq_sum x).add (h_sq_sum z)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hσ_pos k).le]
    have h1 : (√(σ k) * |φ k x|) ^ 2 = σ k * (φ k x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hσ_pos k).le, sq_abs]
    have h2 : (√(σ k) * |φ k z|) ^ 2 = σ k * (φ k z) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hσ_pos k).le, sq_abs]
    have hrew : σ k * |φ k x| * |φ k z| = (√(σ k) * |φ k x|) * (√(σ k) * |φ k z|) := by
      nth_rw 1 [← Real.mul_self_sqrt (hσ_pos k).le]; ring
    rw [hrew, ← h1, ← h2]
    nlinarith [sq_nonneg (√(σ k) * |φ k x| - √(σ k) * |φ k z|),
      mul_nonneg (Real.sqrt_nonneg (σ k)) (abs_nonneg (φ k x)),
      mul_nonneg (Real.sqrt_nonneg (σ k)) (abs_nonneg (φ k z))]
  let S_x (z : Y) : ℝ := ∑' k : I, σ k * φ k x * φ k z
  have hSx_cont : Continuous S_x :=
    continuous_mercer_sum_left hK_cont inferInstance hσ_pos φ h_diag_le x (h_sq_sum x) h_prod_sum
  let C : ℝ := max C₀ 0
  have hSx_bdd (z : Y) : |S_x z| ≤ C := abs_mercer_sum_le hC₀ hσ_pos φ h_diag_le (h_prod_sum z)
  let g_x (z : Y) : ℝ := K (x, z) - S_x z
  have hg_cont : Continuous g_x := by fun_prop
  have hg_mem : MemLp g_x 2 ν := memLp_two_of_continuous_bounded hg_cont ⟨2 * C, fun z ↦ by
    calc |K (x, z) - S_x z| ≤ |K (x, z)| + |S_x z| := abs_sub _ _
      _ ≤ C + C := add_le_add ((hC₀ (x, z)).trans (le_max_left _ _)) (hSx_bdd z)
      _ = 2 * C := by ring⟩
  let g_Lp : Lp ℝ 2 ν := hg_mem.toLp g_x
  have hg_orth (j : s) : ⟪g_Lp, e j⟫_ℝ = 0 := by
    have hg_inner : ⟪g_Lp, e j⟫_ℝ = ∫ z : Y, K (x, z) * e j z ∂ν - ∫ z : Y, S_x z * e j z ∂ν := by
      rw [L2.inner_def]
      have hKx_mem := memLp_two_of_continuous_bounded (ν := ν)
        (by fun_prop : Continuous fun z ↦ K (x, z)) ⟨C₀, fun z ↦ hC₀ (x, z)⟩
      have hcongr : ∫ z : Y, ⟪g_Lp z, e j z⟫_ℝ ∂ν =
          ∫ z : Y, (K (x, z) * e j z - S_x z * e j z) ∂ν := integral_congr_ae (by
        filter_upwards [hg_mem.coeFn_toLp] with z hz
        rw [hz, RCLike.inner_apply, conj_trivial]; dsimp only [g_x]; ring)
      rw [hcongr]
      exact integral_sub (f := fun z : Y ↦ K (x, z) * e j z) (g := fun z : Y ↦ S_x z * e j z)
        (memLp_one_iff_integrable.1 (hKx_mem.mul (Lp.memLp (e j))))
        (memLp_one_iff_integrable.1
          ((memLp_two_of_continuous_bounded hSx_cont ⟨C, hSx_bdd⟩).mul (Lp.memLp (e j))))
    have hK_val : ∫ z : Y, K (x, z) * e j z ∂ν =
        if h : 0 < nu j then nu j * φ ((hpos_iff j).1 h).choose x else 0 := by
      by_cases h : 0 < nu j
      · rw [dite_eq_left h]; obtain ⟨k, hk⟩ := (hpos_iff j).1 h
        have heq_int : ∫ z : Y, K (x, z) * e j z ∂ν = ∫ z : Y, K (x, z) * φ k z ∂ν :=
          integral_congr_ae (by filter_upwards [hφ_ae k] with z hz; rw [← hk, hz])
        rw [htoS_inj (((hpos_iff j).1 h).choose_spec.trans hk.symm), heq_int, hφ_eig k x,
          hσ_def k, hk]
      · rw [dite_eq_right h]
        have hTK0 : hilbertSchmidtIntegralCLM (hK_mem.toLp K) (e j) = 0 := by
          rw [hTe j, le_antisymm (not_lt.1 h) (hnu_nn j), zero_smul]
        have hae0 : (fun z : Y ↦ ∫ w : Y, K (z, w) * e j w ∂ν) =ᵐ[ν] 0 := by
          filter_upwards [coeFn_hilbertSchmidtIntegralCLM (hK_mem.toLp K) (e j),
            Measure.ae_ae_of_ae_prod hK_mem.coeFn_toLp, Lp.coeFn_zero ℝ 2 ν] with z hz hKz hz0
          rw [hTK0] at hz; rw [hz] at hz0
          rw [Pi.zero_apply, ← hz0.trans (Pi.zero_apply z)]
          exact integral_congr_ae (by filter_upwards [hKz] with w hw; rw [hw])
        exact congrFun (((continuous_integral_kernel_mul_of_bounded hK_cont ⟨C₀, hC₀⟩ (e j)
          ).ae_eq_iff_eq ν continuous_zero).1 hae0) x
    have hS_val : ∫ z : Y, S_x z * e j z ∂ν =
        if h : 0 < nu j then nu j * φ ((hpos_iff j).1 h).choose x else 0 := by
      have hterm_int (k : I) : Integrable (fun z : Y ↦ σ k * φ k x * φ k z * e j z) ν :=
        memLp_one_iff_integrable.1 ((((Lp.memLp (e (toS k))).ae_eq (hφ_ae k).symm).const_mul
          (σ k * φ k x)).mul (Lp.memLp (e j)))
      have hnorm_sum : Summable fun k : I ↦ ∫ z : Y, ‖σ k * φ k x * φ k z * e j z‖ ∂ν := by
        refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun k ↦ ?_) (hσ_sum.add (h_sq_sum x))
        have hcs_uv : ∫ z : Y, |φ k z| * |e j z| ∂ν ≤ 1 := by
          rw [integral_congr_ae (by filter_upwards [hφ_ae k] with z hz; rw [hz])]
          exact integral_abs_mul_abs_le_one (e.orthonormal.1 (toS k)) (e.orthonormal.1 j)
        have hrew : ∫ z : Y, ‖σ k * φ k x * φ k z * e j z‖ ∂ν =
            σ k * |φ k x| * ∫ z : Y, |φ k z| * |e j z| ∂ν := by
          rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hσ_pos k).le]; ring
        rw [hrew]
        have h1 := mul_le_of_le_one_right (mul_nonneg (hσ_pos k).le (abs_nonneg (φ k x))) hcs_uv
        have h2 : |φ k x| ≤ 1 + (φ k x) ^ 2 := by
          nlinarith [sq_nonneg (|φ k x| - 1 / 2), abs_nonneg (φ k x), sq_abs (φ k x)]
        exact h1.trans (by
          calc σ k * |φ k x| ≤ σ k * (1 + (φ k x) ^ 2) :=
                mul_le_mul_of_nonneg_left h2 (hσ_pos k).le
            _ = σ k + σ k * (φ k x) ^ 2 := by ring)
      have htsum_eq : ∫ z : Y, S_x z * e j z ∂ν =
          ∑' k : I, ∫ z : Y, σ k * φ k x * φ k z * e j z ∂ν := by
        rw [show (fun z : Y ↦ S_x z * e j z) = fun z : Y ↦ ∑' k : I, σ k * φ k x * φ k z * e j z
          from funext fun _ ↦ tsum_mul_right.symm]
        exact (integral_tsum_of_summable_integral_norm hterm_int hnorm_sum).symm
      rw [htsum_eq]
      have hterm_val (k : I) :
          ∫ z : Y, σ k * φ k x * φ k z * e j z ∂ν = if toS k = j then σ k * φ k x else 0 := by
        rw [show (fun z : Y ↦ σ k * φ k x * φ k z * e j z) =
            fun z : Y ↦ (σ k * φ k x) * (φ k z * e j z) from funext fun z ↦ by ring,
          integral_const_mul]
        have hip : ∫ z : Y, φ k z * e j z ∂ν = ⟪e (toS k), e j⟫_ℝ := by
          rw [L2.inner_def]
          exact integral_congr_ae (by
            filter_upwards [hφ_ae k] with z hz; rw [hz, RCLike.inner_apply, conj_trivial, mul_comm])
        rw [hip, orthonormal_iff_ite.mp e.orthonormal (toS k) j]; split_ifs <;> simp
      simp_rw [hterm_val]
      by_cases h : 0 < nu j
      · rw [dite_eq_left h]; obtain ⟨k, hk⟩ := (hpos_iff j).1 h
        rw [htoS_inj (((hpos_iff j).1 h).choose_spec.trans hk.symm), tsum_eq_single k]
        · rw [ite_eq_left hk, hσ_def k, hk]
        · intro k' hk'; rw [ite_eq_right fun h' ↦ hk' (htoS_inj (h'.trans hk.symm))]
      · rw [dite_eq_right h]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
        rw [ite_eq_right fun hk ↦ h (by rw [← hk, ← hσ_def k]; exact hσ_pos k)]
    rw [hg_inner, hK_val, hS_val, sub_self]
  have hg_Lp_zero : g_Lp = 0 := e.repr.injective (lp.ext (funext fun j ↦ by
    rw [e.repr_apply_apply, real_inner_comm, hg_orth j, map_zero, lp.coeFn_zero, Pi.zero_apply]))
  have hg_ae : g_x =ᵐ[ν] 0 := (hg_mem.coeFn_toLp.symm.trans (by
    change (g_Lp : Y → ℝ) =ᵐ[ν] (0 : Lp ℝ 2 ν); rw [hg_Lp_zero])).trans (Lp.coeFn_zero ℝ 2 ν)
  have hg_zero : g_x = 0 := (hg_cont.ae_eq_iff_eq ν continuous_zero).1 hg_ae
  have htsum_eq : ∑' k : I, σ k * φ k x * φ k y = K (x, y) := by
    have hy := congrFun hg_zero y; dsimp only [g_x, Pi.zero_apply] at hy; linarith
  exact htsum_eq ▸ (h_prod_sum y).hasSum

private theorem remainder_kernel_isPositive {Y : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {K : Y × Y → ℝ} (hK_symm : ∀ x y : Y, K (x, y) = K (y, x))
    (hK_mem : MemLp K 2 (ν.prod ν))
    (hTK_pos : (hilbertSchmidtIntegralCLM (hK_mem.toLp K)).IsPositive)
    {s : Set (Lp ℝ 2 ν)} (e : HilbertBasis s ℝ (Lp ℝ 2 ν)) (nu : s → ℝ)
    (hTe : ∀ j : s, hilbertSchmidtIntegralCLM (hK_mem.toLp K) (e j) = nu j • e j)
    {I : Type*} (toS : I → s) (htoS_inj : Function.Injective toS) (σ : I → ℝ)
    (hσ_def : ∀ k, σ k = nu (toS k)) (φ : I → C(Y, ℝ)) (hφ_mem : ∀ k, MemLp (φ k) 2 ν)
    (hφ_toLp : ∀ k, (hφ_mem k).toLp (φ k) = e (toS k))
    (hP_mem : ∀ k, MemLp (fun p : Y × Y ↦ φ k p.1 * φ k p.2) 2 (ν.prod ν))
    (F : Finset I) (hRF_mem : MemLp (fun p : Y × Y ↦ K p - ∑ k ∈ F, σ k * (φ k p.1 * φ k p.2)) 2
      (ν.prod ν)) :
    (hilbertSchmidtIntegralCLM (hRF_mem.toLp _)).IsPositive := by
  classical
  set T_K := hilbertSchmidtIntegralCLM (hK_mem.toLp K)
  let P_k (k : I) (p : Y × Y) : ℝ := φ k p.1 * φ k p.2
  have hRF_symm (a b : Y) :
      (K (a, b) - ∑ k ∈ F, σ k * P_k k (a, b)) = K (b, a) - ∑ k ∈ F, σ k * P_k k (b, a) := by
    simp only [P_k, hK_symm a b]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hTR_apply (u : Lp ℝ 2 ν) :
      hilbertSchmidtIntegralCLM (hRF_mem.toLp _) u =
        T_K u - ∑ k ∈ F, (σ k * ⟪e (toS k), u⟫_ℝ) • e (toS k) := by
    have htoLp_eq : hRF_mem.toLp _ = hK_mem.toLp K - ∑ k ∈ F, σ k • (hP_mem k).toLp (P_k k) := by
      refine Lp.ext ?_
      have hsum_ae : (∑ k ∈ F, σ k • (hP_mem k).toLp (P_k k) : Lp ℝ 2 (ν.prod ν)) =ᵐ[ν.prod ν]
          fun p ↦ ∑ k ∈ F, σ k * P_k k p := by
        have hae_k (k : I) : (σ k • (hP_mem k).toLp (P_k k) : Lp ℝ 2 (ν.prod ν)) =ᵐ[ν.prod ν]
            fun p ↦ σ k * P_k k p := by
          filter_upwards [Lp.coeFn_smul (σ k) ((hP_mem k).toLp (P_k k)),
            (hP_mem k).coeFn_toLp] with p h1 h2
          rw [h1, Pi.smul_apply, h2, smul_eq_mul]
        filter_upwards [Lp.coeFn_finsetSum F fun k ↦ σ k • (hP_mem k).toLp (P_k k),
          (ae_ball_iff (Finset.countable_toSet F)).2 fun k _ ↦ hae_k k] with p hp hkp
        rw [hp]; simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun k hk ↦ hkp k hk
      filter_upwards [hRF_mem.coeFn_toLp,
        Lp.coeFn_sub (hK_mem.toLp K) (∑ k ∈ F, σ k • (hP_mem k).toLp (P_k k)),
        hK_mem.coeFn_toLp, hsum_ae] with p hpR hpsub hpK hpsum
      rw [hpR, hpsub, Pi.sub_apply, hpK, hpsum]
    rw [htoLp_eq, map_sub, map_sum, sub_apply, sum_apply]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul, smul_apply,
        hilbertSchmidtIntegralCLM_rankOne_memLp (hφ_mem k) (hφ_mem k) (hP_mem k) u,
        hφ_toLp k, smul_smul]
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨isSelfAdjoint_hilbertSchmidtIntegralCLM_of_symm hRF_mem hRF_symm, fun u ↦ ?_⟩
  rw [real_inner_comm, hTR_apply]
  let u_proj : Lp ℝ 2 ν := ∑ k ∈ F, ⟪e (toS k), u⟫_ℝ • e (toS k)
  let u_rem : Lp ℝ 2 ν := u - u_proj
  have hu_rem_orth (k : I) (hk : k ∈ F) : ⟪e (toS k), u_rem⟫_ℝ = 0 := by
    simp only [u_rem, u_proj, inner_sub_right, inner_sum, inner_smul_right]
    have hterm (k' : I) :
        ⟪e (toS k'), u⟫_ℝ * ⟪e (toS k), e (toS k')⟫_ℝ = if k' = k then ⟪e (toS k), u⟫_ℝ else 0 := by
      by_cases hkk' : k' = k
      · subst hkk'; simp [e.orthonormal.1]
      · simp [hkk', e.orthonormal.inner_eq_zero (htoS_inj.ne hkk').symm]
    simp_rw [hterm, Finset.sum_ite_eq' F k]; simp [hk]
  have hTK_proj : T_K u_proj = ∑ k ∈ F, (σ k * ⟪e (toS k), u⟫_ℝ) • e (toS k) := by
    simp only [u_proj, map_sum, map_smul, hTe, smul_smul, hσ_def, mul_comm]
  have hproj_orth_TK : ⟪u_proj, T_K u_rem⟫_ℝ = 0 := by
    refine (hTK_pos.isSymmetric u_proj u_rem).symm.trans ?_
    change ⟪T_K u_proj, u_rem⟫_ℝ = 0; rw [hTK_proj, sum_inner]
    exact Finset.sum_eq_zero fun k hk ↦ by
      rw [inner_smul_left, conj_trivial, hu_rem_orth k hk, mul_zero]
  rw [← hTK_proj, ← map_sub]; nth_rw 1 [(sub_add_cancel u u_proj).symm]
  rw [inner_add_left, add_comm ⟪u_rem, _⟫_ℝ, hproj_orth_TK, zero_add]
  exact hTK_pos.inner_nonneg_right u_rem

private theorem exists_countable_mercer_expansion_topological
    {Y : Type u} [TopologicalSpace Y] [SecondCountableTopology Y] [PseudoMetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    (hν_supp : ν.support = Set.univ) {K : Y × Y → ℝ} (hK_cont : Continuous K)
    (hK_bdd : ∃ C : ℝ, ∀ p : Y × Y, |K p| ≤ C) (hK_symm : ∀ x y : Y, K (x, y) = K (y, x))
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Y) (c : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, c i * K (x i, x j) * c j) :
    ∃ (I : Type u) (_ : Countable I) (σ : I → ℝ) (φ : I → C(Y, ℝ)),
      (∀ k, 0 < σ k) ∧
      (∀ i j, ∫ x, φ i x * φ j x ∂ν = @ite ℝ (i = j) (Classical.propDecidable _) 1 0) ∧
      (∀ k x, ∫ y, K (x, y) * φ k y ∂ν = σ k * φ k x) ∧
      (∀ x y, HasSum (fun k ↦ σ k * φ k x * φ k y) (K (x, y))) ∧
      (∀ (S : Set Y), IsCompact S → ∀ (F : ℕ → Finset I),
        Monotone F → (⋃ n, (F n : Set I)) = Set.univ →
        TendstoUniformlyOn (fun n (p : Y × Y) ↦ ∑ k ∈ F n, σ k * φ k p.1 * φ k p.2)
          K atTop (S ×ˢ S)) := by
  classical
  have hν_open : ν.IsOpenPosMeasure := isOpenPosMeasure_iff_support_eq_univ.2 hν_supp
  obtain ⟨C, hC⟩ := hK_bdd
  have hK_mem : MemLp K 2 (ν.prod ν) := memLp_two_of_continuous_bounded hK_cont ⟨C, hC⟩
  let K_Lp : Lp ℝ 2 (ν.prod ν) := hK_mem.toLp K
  let T_K : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν := hilbertSchmidtIntegralCLM K_Lp
  have hTK_pos : T_K.IsPositive :=
    isPositive_hilbertSchmidtIntegralCLM_of_psd hK_cont ⟨C, hC⟩ hK_symm hK_psd hK_mem
  have hTK_comp : IsCompactOperator T_K := isCompactOperator_hilbertSchmidtIntegralCLM K_Lp
  obtain ⟨s, e, nu, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hTK_comp hTK_pos.isSymmetric
  have hTe (i : s) : T_K (e i) = nu i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
  have hnu_nn (i : s) : 0 ≤ nu i := by
    have hpos := hTK_pos.inner_nonneg_right (e i)
    rwa [hTe, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
      at hpos
  let I : Type u := {i : s // 0 < nu i}
  let σ : I → ℝ := fun k ↦ nu k.1
  have hσ_pos (k : I) : 0 < σ k := k.2
  let φ (k : I) : C(Y, ℝ) :=
    ⟨fun x ↦ (σ k)⁻¹ * ∫ y : Y, K (x, y) * (e k.1) y ∂ν,
      continuous_const.mul (continuous_integral_kernel_mul_of_bounded hK_cont ⟨C, hC⟩ (e k.1))⟩
  have hφ_bdd (k : I) : ∃ B : ℝ, ∀ x : Y, |φ k x| ≤ B := by
    have he_int : Integrable (fun y : Y ↦ |(e k.1) y|) ν := by
      simpa only [Real.norm_eq_abs] using ((Lp.memLp (e k.1)).integrable one_le_two).norm
    refine ⟨(σ k)⁻¹ * (max C 0 * ∫ y : Y, |(e k.1) y| ∂ν), fun x ↦ ?_⟩
    dsimp only [φ, ContinuousMap.coe_mk]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (hσ_pos k).le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hσ_pos k).le)
    have hKx_mem := memLp_two_of_continuous_bounded (ν := ν)
      (by fun_prop : Continuous fun y ↦ K (x, y)) ⟨C, fun y ↦ hC (x, y)⟩
    calc |∫ y : Y, K (x, y) * (e k.1) y ∂ν|
        = ‖∫ y : Y, K (x, y) * (e k.1) y ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y : Y, ‖K (x, y) * (e k.1) y‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Y, max C 0 * |(e k.1) y| ∂ν := by
          refine integral_mono (memLp_one_iff_integrable.1 (hKx_mem.mul (Lp.memLp (e k.1)))).norm
            (he_int.const_mul _) fun y ↦ ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right ((hC (x, y)).trans (le_max_left _ _)) (abs_nonneg _)
      _ = max C 0 * ∫ y : Y, |(e k.1) y| ∂ν := integral_const_mul _ _
  have hφ_mem (k : I) : MemLp (φ k) 2 ν :=
    memLp_two_of_continuous_bounded (φ k).continuous (hφ_bdd k)
  have hφ_toLp (k : I) : (hφ_mem k).toLp (φ k) = e k.1 := by
    have h1 : (hφ_mem k).toLp (φ k) = (σ k)⁻¹ • T_K (e k.1) := by
      refine Lp.ext ?_
      filter_upwards [(hφ_mem k).coeFn_toLp, Lp.coeFn_smul (σ k)⁻¹ (T_K (e k.1)),
        coeFn_hilbertSchmidtIntegralCLM K_Lp (e k.1),
        Measure.ae_ae_of_ae_prod hK_mem.coeFn_toLp] with x hφx hsmul hTKx hKx
      rw [hφx, hsmul, Pi.smul_apply, hTKx, smul_eq_mul]; dsimp only [φ, ContinuousMap.coe_mk]
      congr 1; exact integral_congr_ae (by filter_upwards [hKx] with y hy; rw [hy])
    rw [h1, hTe k.1, smul_smul, inv_mul_cancel₀ (hσ_pos k).ne', one_smul]
  have hφ_ae (k : I) : (φ k : Y → ℝ) =ᵐ[ν] e k.1 :=
    (hφ_mem k).coeFn_toLp.symm.trans (by rw [hφ_toLp k])
  have hφ_orth (i j : I) :
      ∫ x : Y, φ i x * φ j x ∂ν = @ite ℝ (i = j) (Classical.propDecidable _) 1 0 := by
    have hinner : ⟪e i.1, e j.1⟫_ℝ = ∫ x : Y, φ i x * φ j x ∂ν := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hφ_ae i, hφ_ae j] with x hxi hxj
      rw [← hxi, ← hxj, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [← hinner, orthonormal_iff_ite.mp e.orthonormal i.1 j.1]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Subtype.coe_ne_coe.2 hij]
  have hφ_eig (k : I) (x : Y) : ∫ y : Y, K (x, y) * φ k y ∂ν = σ k * φ k x := by
    have heq : ∫ y : Y, K (x, y) * φ k y ∂ν = ∫ y : Y, K (x, y) * (e k.1) y ∂ν :=
      integral_congr_ae (by filter_upwards [hφ_ae k] with y hy; rw [hy])
    rw [heq]; dsimp only [φ, ContinuousMap.coe_mk]; rw [mul_inv_cancel_left₀ (hσ_pos k).ne']
  have h_diag_le (F : Finset I) (x : Y) : ∑ k ∈ F, σ k * (φ k x) ^ 2 ≤ K (x, x) := by
    let P_k (k : I) : Y × Y → ℝ := fun p ↦ φ k p.1 * φ k p.2
    have hP_cont (k : I) : Continuous (P_k k) :=
      ((φ k).continuous.comp continuous_fst).mul ((φ k).continuous.comp continuous_snd)
    have hP_mem (k : I) : MemLp (P_k k) 2 (ν.prod ν) := by
      obtain ⟨B, hB⟩ := hφ_bdd k
      exact memLp_two_of_continuous_bounded (hP_cont k) ⟨(max B 0) ^ 2, fun p ↦ by
        rw [abs_mul, sq]
        exact mul_le_mul ((hB p.1).trans (le_max_left _ _)) ((hB p.2).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _)⟩
    let R_F (p : Y × Y) : ℝ := K p - ∑ k ∈ F, σ k * P_k k p
    have hRF_cont : Continuous R_F :=
      hK_cont.sub (continuous_finsetSum F fun k _ ↦ continuous_const.mul (hP_cont k))
    have hRF_mem : MemLp R_F 2 (ν.prod ν) :=
      hK_mem.sub (memLp_finsetSum F fun k _ ↦ (hP_mem k).const_mul (σ k))
    have hTR_pos := remainder_kernel_isPositive hK_symm hK_mem hTK_pos e nu hTe
      Subtype.val Subtype.val_injective σ (fun _ ↦ rfl) φ hφ_mem hφ_toLp hP_mem F hRF_mem
    have hdiag := diag_nonneg_of_isPositive_hilbertSchmidt hRF_cont hRF_mem hTR_pos x
    dsimp only [R_F, P_k] at hdiag
    have heval : (∑ k ∈ F, σ k * (φ k x * φ k x)) = ∑ k ∈ F, σ k * (φ k x) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [sq]
    linarith [hdiag]
  have h_sum_le (F : Finset I) : ∑ k ∈ F, σ k ≤ ∫ x : Y, K (x, x) ∂ν := by
    have hdiag_int : Integrable (fun x : Y ↦ K (x, x)) ν :=
      (memLp_two_of_continuous_bounded (hK_cont.comp (continuous_id.prodMk continuous_id))
        ⟨C, fun x ↦ hC (x, x)⟩).integrable one_le_two
    have hterm_int (k : I) : Integrable (fun x : Y ↦ σ k * (φ k x) ^ 2) ν := by
      rw [show (fun x : Y ↦ σ k * (φ k x) ^ 2) = fun x ↦ σ k * (φ k x * φ k x) from funext fun _ ↦
        by ring]
      exact (memLp_one_iff_integrable.1 ((hφ_mem k).mul (hφ_mem k))).const_mul (σ k)
    have hle_int := integral_mono (integrable_finsetSum F fun k _ ↦ hterm_int k)
      hdiag_int (h_diag_le F)
    rw [integral_finsetSum F fun k _ ↦ hterm_int k] at hle_int
    have hsum_eq : ∑ k ∈ F, (∫ x : Y, σ k * (φ k x) ^ 2 ∂ν) = ∑ k ∈ F, σ k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [show (fun x : Y ↦ σ k * (φ k x) ^ 2) = fun x ↦ σ k * (φ k x * φ k x) from funext
          fun _ ↦ by ring, integral_const_mul, hφ_orth k k, ite_eq_left rfl, mul_one]
    linarith
  have hσ_sum : Summable σ :=
    summable_of_sum_le (c := ∫ x : Y, K (x, x) ∂ν) (fun k ↦ (hσ_pos k).le) h_sum_le
  have hI_cnt : Countable I := by
    have hsupp : Function.support σ = Set.univ := by
      ext k; simp only [Function.mem_support, Set.mem_univ, iff_true]; exact (hσ_pos k).ne'
    exact Set.countable_univ_iff.1 (hsupp ▸ hσ_sum.countable_support)
  have h_hasSum := @hasSum_of_mercer_spectral_data Y _ _ _ _ ν _ _ K hK_cont ⟨C, hC⟩ hK_mem s e nu
    hTe hnu_nn I hI_cnt Subtype.val Subtype.val_injective
    (fun j ↦ ⟨fun hj ↦ ⟨⟨j, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩)
    σ (fun _ ↦ rfl) hσ_pos φ hφ_ae hφ_eig h_diag_le hσ_sum
  exact ⟨I, hI_cnt, σ, φ, hσ_pos, hφ_orth, hφ_eig, h_hasSum, fun S hs F hF_mono hF_univ ↦
    tendstoUniformlyOn_of_diag_hasSum hσ_pos hK_cont ⟨C, hC⟩ h_hasSum hs hF_mono hF_univ⟩

/-- **Sharp repaired scalar Mercer expansion** on separable metric spaces: for a bounded,
continuous, symmetric, positive-semidefinite scalar kernel `K : X × X → ℝ` with respect to a
finite Borel measure `μ` of full support, there exist a countable index type `I`, positive
eigenvalues `σ : I → ℝ`, and continuous `L²(μ)`-orthonormal eigenfunctions `φ : I → C(X, ℝ)`
such that the Mercer series converges pointwise everywhere on `X × X` and uniformly on `S ×ˢ S`
for every compact `S : Set X`. -/
theorem exists_countable_mercer_expansion_scalar
    {X : Type u} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hμ_supp : μ.support = Set.univ)
    {K : X × X → ℝ} (hK_cont : Continuous K) (hK_bdd : ∃ C : ℝ, ∀ p : X × X, |K p| ≤ C)
    (hK_symm : ∀ x y : X, K (x, y) = K (y, x))
    (hK_psd : ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, c i * K (x i, x j) * c j) :
    ∃ (I : Type u) (_ : Countable I) (σ : I → ℝ) (φ : I → C(X, ℝ)),
      (∀ k, 0 < σ k) ∧
      (∀ i j, ∫ x, φ i x * φ j x ∂μ = @ite ℝ (i = j) (Classical.propDecidable _) 1 0) ∧
      (∀ k x, ∫ y, K (x, y) * φ k y ∂μ = σ k * φ k x) ∧
      (∀ x y, HasSum (fun k ↦ σ k * φ k x * φ k y) (K (x, y))) ∧
      (∀ (S : Set X), IsCompact S → ∀ (F : ℕ → Finset I),
        Monotone F → (⋃ n, (F n : Set I)) = Set.univ →
        TendstoUniformlyOn (fun n (p : X × X) ↦ ∑ k ∈ F n, σ k * φ k p.1 * φ k p.2)
          K atTop (S ×ˢ S)) :=
  exists_countable_mercer_expansion_topological hμ_supp hK_cont hK_bdd hK_symm hK_psd

/-- **Sharp repaired matrix-valued Mercer expansion** on separable metric spaces: for a bounded,
continuous, symmetric, real positive-definite kernel `K : X × X → Matrix (Fin N) (Fin N) ℝ` with
respect to a finite Borel measure `μ` of full support, there exist a countable index type `I`,
positive eigenvalues `σ : I → ℝ`, and continuous vector-valued eigenfunctions
`φ : I → C(X, Fin N → ℝ)` orthonormal in `L²(X, μ; Fin N → ℝ)` such that the Mercer series
converges entrywise everywhere on `X × X` and uniformly on `S ×ˢ S` for every compact
`S : Set X`. -/
theorem exists_countable_mercer_expansion_matrix
    {X : Type u} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {N : ℕ} {μ : Measure X} [IsFiniteMeasure μ] (hμ_supp : μ.support = Set.univ)
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) (hK_symm : IsSymmMatrixKernel K)
    (hK_psd : IsPosDefRealMatrixKernel K) :
    ∃ (I : Type u) (_ : Countable I) (σ : I → ℝ) (φ : I → C(X, Fin N → ℝ)),
      (∀ k, 0 < σ k) ∧
      (∀ i j, ∫ x, φ i x ⬝ᵥ φ j x ∂μ = @ite ℝ (i = j) (Classical.propDecidable _) 1 0) ∧
      (∀ k x, (fun l ↦ ∫ y, (K (x, y) *ᵥ φ k y) l ∂μ) = σ k • φ k x) ∧
      (∀ x y l m, HasSum (fun k ↦ σ k * φ k x l * φ k y m) (K (x, y) l m)) ∧
      (∀ (S : Set X), IsCompact S → ∀ (F : ℕ → Finset I),
        Monotone F → (⋃ n, (F n : Set I)) = Set.univ →
        TendstoUniformlyOn
          (fun n (p : X × X) ↦
            Matrix.of fun l m ↦ ∑ k ∈ F n, σ k * φ k p.1 l * φ k p.2 m)
          K atTop (S ×ˢ S)) := by
  let ν : Measure (X × Fin N) := μ.prod Measure.count
  have hμ_open : μ.IsOpenPosMeasure := isOpenPosMeasure_iff_support_eq_univ.2 hμ_supp
  have hcnt_open : (Measure.count : Measure (Fin N)).IsOpenPosMeasure :=
    ⟨fun U _ ⟨l, hl⟩ ↦ ne_of_gt (lt_of_lt_of_le (by simp)
      (measure_mono (Set.singleton_subset_iff.2 hl)))⟩
  have hν_supp : ν.support = Set.univ := Measure.support_eq_univ
  let K_sc : (X × Fin N) × (X × Fin N) → ℝ := fun p ↦ K (p.1.1, p.2.1) p.1.2 p.2.2
  have hK_sc_cont : Continuous K_sc := by
    rw [continuous_iff_continuousAt]; intro p₀
    let U : Set ((X × Fin N) × (X × Fin N)) :=
      (Prod.snd ∘ Prod.fst ⁻¹' {p₀.1.2}) ∩ (Prod.snd ∘ Prod.snd ⁻¹' {p₀.2.2})
    have hU_open : IsOpen U :=
      ((isOpen_discrete _).preimage (continuous_snd.comp continuous_fst)).inter
        ((isOpen_discrete _).preimage (continuous_snd.comp continuous_snd))
    have hcont_fix : Continuous fun p : (X × Fin N) × (X × Fin N) ↦
        K (p.1.1, p.2.1) p₀.1.2 p₀.2.2 := (hK_cont.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd))).matrix_elem p₀.1.2 p₀.2.2
    refine hcont_fix.continuousAt.congr ?_
    filter_upwards [hU_open.mem_nhds ⟨rfl, rfl⟩] with p ⟨h1, h2⟩
    simp only [K_sc, Function.comp_apply, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2 ⊢
    rw [h1, h2]
  obtain ⟨C, _, hC⟩ := hK_bdd.exists_nonneg_entry_bound
  have hK_sc_psd : ∀ (n : ℕ) (a : Fin n → X × Fin N) (c : Fin n → ℝ),
      0 ≤ ∑ i, ∑ j, c i * K_sc (a i, a j) * c j := by
    intro n a c
    have hpsd := (isPosDefRealMatrixKernel_iff_posSemidef hK_symm).1 hK_psd
    have h0 := (hpsd.submatrix a).dotProduct_mulVec_nonneg c
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
      conj_trivial, Finset.mul_sum] at h0
    refine h0.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    dsimp only [Matrix.submatrix, Matrix.of_apply, K_sc]; ring
  obtain ⟨I, hI_cnt, σ, ψ, hσ_pos, hψ_orth, hψ_eig, hψ_sum, hψ_unif⟩ :=
    exists_countable_mercer_expansion_topological hν_supp hK_sc_cont
      ⟨C, fun p ↦ hC (p.1.1, p.2.1) p.1.2 p.2.2⟩ (fun a b ↦ hK_symm.apply a.1 b.1 a.2 b.2)
      hK_sc_psd
  let φ (k : I) : C(X, Fin N → ℝ) := ⟨fun x l ↦ ψ k (x, l), continuous_pi fun l ↦
    (ψ k).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hφ_bdd (k : I) : ∃ B : ℝ, ∀ x l, |φ k x l| ≤ B := by
    refine ⟨√((σ k)⁻¹ * C), fun x l ↦ ?_⟩
    have hsq_le : σ k * (φ k x l) ^ 2 ≤ K_sc ((x, l), (x, l)) := by
      have hterm_le := (hψ_sum (x, l) (x, l)).summable.le_tsum k fun k' _ ↦ by
        rw [mul_assoc, ← sq]; exact mul_nonneg (hσ_pos k').le (sq_nonneg _)
      rwa [(hψ_sum (x, l) (x, l)).tsum_eq, mul_assoc, ← sq] at hterm_le
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by
      rw [← div_eq_inv_mul, le_div_iff₀' (hσ_pos k)]
      exact hsq_le.trans ((le_abs_self _).trans (hC (x, x) l l)))
  refine ⟨I, hI_cnt, σ, φ, hσ_pos, ?_, ?_, fun x y l m ↦ hψ_sum (x, l) (y, m), ?_⟩
  · intro i j; obtain ⟨Bi, hBi⟩ := hφ_bdd i; obtain ⟨Bj, hBj⟩ := hφ_bdd j
    have hint : Integrable (fun q : X × Fin N ↦ ψ i q * ψ j q) ν := by
      refine Integrable.of_bound ((ψ i).continuous.mul (ψ j).continuous).aestronglyMeasurable
        (max Bi 0 * max Bj 0) (.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hBi q.1 q.2).trans (le_max_left _ _))
        ((hBj q.1 q.2).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    rw [← hψ_orth i j, integral_prod _ hint]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [integral_count]; simp only [dotProduct, φ, ContinuousMap.coe_mk])
  · intro k x; ext l; obtain ⟨Bk, hBk⟩ := hφ_bdd k
    have hint : Integrable (fun q : X × Fin N ↦ K_sc ((x, l), q) * ψ k q) ν := by
      have hcont : Continuous fun q : X × Fin N ↦ K_sc ((x, l), q) * ψ k q :=
        (hK_sc_cont.comp ((continuous_const (y := (x, l))).prodMk continuous_id)).mul
          (ψ k).continuous
      refine Integrable.of_bound hcont.aestronglyMeasurable (C * max Bk 0) (.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC (x, q.1) l q.2) ((hBk q.1 q.2).trans (le_max_left _ _))
        (abs_nonneg _) (le_trans (abs_nonneg _) (hC (x, x) l l))
    have heig_l := hψ_eig k (x, l); rw [integral_prod _ hint] at heig_l
    simpa only [integral_count, K_sc, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      φ, ContinuousMap.coe_mk] using heig_l
  · intro S hs F hF_mono hF_univ
    have hunif := hψ_unif (S ×ˢ (Set.univ : Set (Fin N))) (hs.prod isCompact_univ) F hF_mono hF_univ
    rw [tendstoUniformlyOn_iff_tendsto, Matrix.uniformity, tendsto_iInf]; intro l
    rw [tendsto_iInf]; intro m; rw [tendsto_comap_iff]; rw [tendstoUniformlyOn_iff_tendsto] at hunif
    have hmap : Tendsto (fun q : ℕ × (X × X) ↦ (q.1, ((q.2.1, l), (q.2.2, m))))
        (atTop ×ˢ 𝓟 (S ×ˢ S))
        (atTop ×ˢ 𝓟 ((S ×ˢ (Set.univ : Set (Fin N))) ×ˢ (S ×ˢ (Set.univ : Set (Fin N))))) := by
      refine tendsto_fst.prodMk (tendsto_principal.2 ?_)
      exact Filter.eventually_prod_principal_iff.2 (.of_forall fun _ p hp ↦
        ⟨⟨hp.1, Set.mem_univ l⟩, ⟨hp.2, Set.mem_univ m⟩⟩)
    exact (hunif.comp hmap).congr fun q ↦ by simp [K_sc, φ]

/-- **Compact-space specialization** of `MeasureTheory.exists_countable_mercer_expansion_matrix`:
when `X` is a compact metric space, the matrix-valued Mercer series converges uniformly on all of
`Set.univ : Set (X × X)`. -/
theorem exists_countable_mercer_expansion_matrix_compact
    {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {N : ℕ} {μ : Measure X} [IsFiniteMeasure μ] (hμ_supp : μ.support = Set.univ)
    {K : X × X → Matrix (Fin N) (Fin N) ℝ} (hK_cont : Continuous K)
    (hK_bdd : IsBoundedMatrixKernel K) (hK_symm : IsSymmMatrixKernel K)
    (hK_psd : IsPosDefRealMatrixKernel K) :
    ∃ (I : Type u) (_ : Countable I) (σ : I → ℝ) (φ : I → C(X, Fin N → ℝ)),
      (∀ k, 0 < σ k) ∧
      (∀ i j, ∫ x, φ i x ⬝ᵥ φ j x ∂μ = @ite ℝ (i = j) (Classical.propDecidable _) 1 0) ∧
      (∀ k x, (fun l ↦ ∫ y, (K (x, y) *ᵥ φ k y) l ∂μ) = σ k • φ k x) ∧
      (∀ x y l m, HasSum (fun k ↦ σ k * φ k x l * φ k y m) (K (x, y) l m)) ∧
      (∀ (F : ℕ → Finset I), Monotone F → (⋃ n, (F n : Set I)) = Set.univ →
        TendstoUniformlyOn
          (fun n (p : X × X) ↦
            Matrix.of fun l m ↦ ∑ k ∈ F n, σ k * φ k p.1 l * φ k p.2 m)
          K atTop Set.univ) := by
  obtain ⟨I, hI_cnt, σ, φ, hσ_pos, hφ_orth, hφ_eig, hφ_sum, hφ_unif⟩ :=
    exists_countable_mercer_expansion_matrix hμ_supp hK_cont hK_bdd hK_symm hK_psd
  refine ⟨I, hI_cnt, σ, φ, hσ_pos, hφ_orth, hφ_eig, hφ_sum, fun F hF_mono hF_univ ↦ ?_⟩
  simpa only [Set.univ_prod_univ] using hφ_unif Set.univ isCompact_univ F hF_mono hF_univ

end RepairedMercer

end Papers.arxiv_2403_18368
