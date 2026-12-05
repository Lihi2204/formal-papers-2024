module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Hardy, "Bounds for Exponential Sums
   With Random Multiplicative Coefficients", arXiv:2401.16256, https://arxiv.org/abs/2401.16256,
   DOI: https://doi.org/10.1093/imrn/rnae234. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExponentialSum.ReciprocalPhase
public import PaperLib.NumberTheory.Multiplicative.RandomMultiplicative.Basic
public import PaperLib.Probability.Concentration.NormalApproximation
public import PaperLib.Probability.GaussianTail.NormalComparison
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.NumberTheory.Analytic.PrimeExpSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Lattice

/-!
# Definitions and Cited Analytical/Probabilistic Inputs (`arXiv:2401.16256`)

This module defines the normalized random trigonometric polynomials, rough-number partial sums,
discretized conditional variance functionals, and shifted-progression sums studied by Seth Hardy in
*Bounds for exponential sums with random multiplicative coefficients* (`arXiv:2401.16256`), together
with faithful Lean statements of the classical exponential-sum and Gaussian comparison inputs stated
in Sections 1.3, 1.4, and 2.1 of the paper.

## Main declarations

- `Papers.arxiv_2401_16256.randomTrigPoly`, `Papers.arxiv_2401_16256.maxRandomTrigPoly`:
  the normalized random trigonometric polynomial
  $P_N(\theta) = N^{-1/2} \sum_{1 \le n \le N} f(n) e(n\theta)$ and its uniform maximum
  $\max_{\theta \in [0, 1]} |P_N(\theta)|$.
- `Papers.arxiv_2401_16256.roughTrigPoly`, `Papers.arxiv_2401_16256.maxRoughTrigPoly`:
  the $N^{0.8}$-rough trigonometric polynomial
  $N^{-1/2} \sum_{1 \le n \le N,\, P(n) \ge N^{0.8}} f(n) e(n\theta)$ and its uniform maximum on
  $[0, 1]$.
- `Papers.arxiv_2401_16256.condVarSum`, `Papers.arxiv_2401_16256.maxCondVarGrid`:
  the conditional variance sum over primes $N^{0.8} \le p \le N$ and its maximum over the
  Dirichlet discretization grid $\mathcal{D} = \mathrm{dirichletGrid}(N)$.
- `Papers.arxiv_2401_16256.noVariationSum`, `Papers.arxiv_2401_16256.maxNoVariation`,
  `Papers.arxiv_2401_16256.Icc_four_pi_sqrt_nonempty`:
  the unshifted ($j = 0$) reduced-residue variance sum and its maximum over $1 \le q \le
  \lfloor 4\pi \sqrt{N}\rfloor$.
- `Papers.arxiv_2401_16256.variationKRange`, `Papers.arxiv_2401_16256.variationPairs`,
  `Papers.arxiv_2401_16256.variationSum`, `Papers.arxiv_2401_16256.maxVariation`:
  the signed subinterval index range, non-zero shift parameter set, shifted ($j \ne 0$) variance
  sum, and its maximum over $q \le 4\pi \sqrt{N}$, $1 \le |j| \le \sqrt{N}/q$.
- `Papers.arxiv_2401_16256.exponential_sum_result_one`,
  `Papers.arxiv_2401_16256.vonMangoldt_expSum_bound_int`,
  `Papers.arxiv_2401_16256.exponential_sum_result_two`,
  `Papers.arxiv_2401_16256.normal_approximation_result`,
  `Papers.arxiv_2401_16256.normal_comparison_result`:
  faithful paper-level statements of Exponential Sum Results 1 and 2 and the Normal Approximation
  and Normal Comparison Results.

## Source correspondence

`main.tex` (`arXiv:2401.16256`):
- Section 1.1 (`main.tex:64, 77, 82`): `randomTrigPoly`, `maxRandomTrigPoly`, `roughTrigPoly`,
  `maxRoughTrigPoly`.
- `\label{es}` (`main.tex:105-108`): `exponential_sum_result_one`, `vonMangoldt_expSum_bound_int`.
- `\label{es2}` (`main.tex:147-151`): `exponential_sum_result_two`.
- `\label{na}` (`main.tex:162-169`): `normal_approximation_result`.
- `\label{nc}` (`main.tex:170-174`): `normal_comparison_result`.
- `\label{p:mainprop}`, `\label{l:variation}` (`main.tex:278-293`):
  `condVarSum`, `maxCondVarGrid`, `noVariationSum`, `maxNoVariation`, `variationKRange`,
  `variationPairs`, `variationSum`, `maxVariation`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.RandomMultiplicative Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2401_16256

/-! ### Helper: measurability of continuous suprema on `[0, 1]` and finite sets -/

private lemma sSup_image_Icc_eq_ciSup_rat {g : ℝ → ℝ} (hg : Continuous g) :
    sSup (g '' Set.Icc (0 : ℝ) 1) =
      ⨆ q : {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}, g (q : ℝ) := by
  let Q01 := {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}
  have : Nonempty Q01 := ⟨⟨0, by norm_num, by norm_num⟩⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ hg.continuousOn
  have hbdd_Icc : BddAbove (g '' Set.Icc (0 : ℝ) 1) :=
    ⟨g x₀, by rintro _ ⟨x, hx, rfl⟩; exact hx₀_max hx⟩
  have hbdd_Q : BddAbove (Set.range fun q : Q01 ↦ g (q : ℝ)) :=
    ⟨g x₀, by rintro _ ⟨q, rfl⟩; exact hx₀_max q.2⟩
  apply le_antisymm
  · refine csSup_le ⟨g 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    by_contra! hlt
    set M := ⨆ q : Q01, g (q : ℝ)
    have hopen : IsOpen {t : ℝ | M < g t} := isOpen_lt continuous_const hg
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen x hlt
    have hlo_lt_hi : max (0 : ℝ) (x - δ / 2) < min (1 : ℝ) (x + δ / 2) := by
      rw [Set.mem_Icc] at hx
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt_hi
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_trans (le_max_left _ _) hq_lo.le
    have hq1 : (q : ℝ) ≤ 1 := le_trans hq_hi.le (min_le_left _ _)
    have hq_dist : dist (q : ℝ) x < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (x - δ / 2)],
        by linarith [min_le_right (1 : ℝ) (x + δ / 2)]⟩
    have hq_gt : M < g (q : ℝ) := hball hq_dist
    exact hq_gt.not_ge (le_ciSup hbdd_Q ⟨q, hq0, hq1⟩)
  · refine ciSup_le fun q ↦ le_csSup hbdd_Icc ⟨(q : ℝ), q.2, rfl⟩

private lemma aemeasurable_sSup_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ → ℝ} (hcont : ∀ ω, Continuous (F ω))
    (hmeas : ∀ θ : ℝ, AEMeasurable (fun ω ↦ F ω θ) P) :
    AEMeasurable (fun ω ↦ sSup ((F ω) '' Set.Icc (0 : ℝ) 1)) P := by
  let Q01 := {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1}
  have : Nonempty Q01 := ⟨⟨0, by norm_num, by norm_num⟩⟩
  refine AEMeasurable.isLUB (f := fun q : Q01 ↦ fun ω ↦ F ω (q : ℝ))
    (fun q ↦ hmeas (q : ℝ)) (ae_of_all P fun ω ↦ ?_)
  rw [sSup_image_Icc_eq_ciSup_rat (hcont ω)]
  obtain ⟨x₀, _, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ (hcont ω).continuousOn
  have hbdd : BddAbove (Set.range fun q : Q01 ↦ F ω (q : ℝ)) :=
    ⟨F ω x₀, by rintro _ ⟨q, rfl⟩; exact hx₀_max q.2⟩
  exact isLUB_ciSup hbdd

private lemma sSup_image_finset_eq_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (g : α → ℝ) : sSup (g '' (s : Set α)) = s.sup' hs g := by
  apply le_antisymm
  · refine csSup_le (hs.to_set.image g) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Finset.le_sup' g (Finset.mem_coe.mp hx)
  · exact Finset.sup'_le hs g fun x hx ↦
      le_csSup (s.finite_toSet.image g).bddAbove ⟨x, Finset.mem_coe.mpr hx, rfl⟩

private lemma aemeasurable_finset_sup' {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset α} (hs : s.Nonempty) {F : Ω → α → ℝ}
    (hmeas : ∀ x ∈ s, AEMeasurable (fun ω ↦ F ω x) P) :
    AEMeasurable (fun ω ↦ s.sup' hs (F ω)) P := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [Finset.sup'_singleton]
    exact hmeas a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    simp only [Finset.sup'_cons hne]
    exact (hmeas a (Finset.mem_cons_self a t)).sup
      (ih fun x hx ↦ hmeas x (Finset.mem_cons_of_mem hx))

/-! ### 1. Normalized random trigonometric polynomials and uniform maxima -/

/-- Normalized random trigonometric polynomial
$P_N(\theta; \omega) = N^{-1/2} \sum_{1 \le n \le N} f(n; \omega) e(n\theta)$. -/
noncomputable def randomTrigPoly {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (θ : ℝ) : ℂ :=
  ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
    ∑ n ∈ Finset.Icc 1 N, f n ω * CircleMethod.stdExp ((n : ℝ) * θ)

theorem randomTrigPoly_def {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (θ : ℝ) :
    randomTrigPoly f N ω θ =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc 1 N, f n ω * CircleMethod.stdExp ((n : ℝ) * θ) := by rfl

@[simp]
theorem norm_randomTrigPoly {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (θ : ℝ) :
    ‖randomTrigPoly f N ω θ‖ =
      (1 / Real.sqrt (N : ℝ)) *
        ‖∑ n ∈ Finset.Icc 1 N, f n ω * CircleMethod.stdExp ((n : ℝ) * θ)‖ := by
  rw [randomTrigPoly_def, norm_mul, Complex.norm_of_nonneg (by positivity)]

/-- Continuity of $\theta \mapsto P_N(\theta; \omega)$. -/
theorem continuous_randomTrigPoly {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) :
    Continuous (randomTrigPoly f N ω) := by
  have hrew : randomTrigPoly f N ω = fun θ ↦
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc 1 N, f n ω * CircleMethod.stdExp ((n : ℝ) * θ) :=
    funext (randomTrigPoly_def f N ω)
  rw [hrew]
  refine continuous_const.mul (continuous_finsetSum _ fun n _ ↦ ?_)
  exact continuous_const.mul
    (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id))

/-- Uniform maximum $\max_{\theta \in [0, 1]} |P_N(\theta; \omega)|$. -/
noncomputable def maxRandomTrigPoly {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun θ : ℝ ↦ ‖randomTrigPoly f N ω θ‖) '' Set.Icc (0 : ℝ) 1)

theorem maxRandomTrigPoly_def {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) :
    maxRandomTrigPoly f N ω =
      sSup ((fun θ : ℝ ↦ ‖randomTrigPoly f N ω θ‖) '' Set.Icc (0 : ℝ) 1) := by rfl

/-- Pointwise bound $|P_N(\theta; \omega)| \le \max_{\theta' \in [0, 1]} |P_N(\theta'; \omega)|$
for every $\theta \in [0, 1]$. -/
theorem norm_randomTrigPoly_le_maxRandomTrigPoly {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖randomTrigPoly f N ω θ‖ ≤ maxRandomTrigPoly f N ω := by
  rw [maxRandomTrigPoly_def]
  have hcont : Continuous (fun t : ℝ ↦ ‖randomTrigPoly f N ω t‖) :=
    (continuous_randomTrigPoly f N ω).norm
  exact le_csSup (isCompact_Icc.bddAbove_image hcont.continuousOn) ⟨θ, hθ, rfl⟩

/-- Attainment of $\max_{\theta \in [0, 1]} |P_N(\theta; \omega)|$ at some $\theta \in [0, 1]$. -/
theorem exists_mem_Icc_norm_randomTrigPoly_eq {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, ‖randomTrigPoly f N ω θ‖ = maxRandomTrigPoly f N ω := by
  have hcont : Continuous (fun t : ℝ ↦ ‖randomTrigPoly f N ω t‖) :=
    (continuous_randomTrigPoly f N ω).norm
  obtain ⟨θ₀, hθ₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), ⟨le_rfl, zero_le_one⟩⟩ hcont.continuousOn
  refine ⟨θ₀, hθ₀, le_antisymm (norm_randomTrigPoly_le_maxRandomTrigPoly f N ω hθ₀) ?_⟩
  rw [maxRandomTrigPoly_def]
  refine csSup_le ⟨‖randomTrigPoly f N ω 0‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨θ, hθ, rfl⟩
  exact hmax hθ

@[simp]
theorem maxRandomTrigPoly_nonneg {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) :
    0 ≤ maxRandomTrigPoly f N ω :=
  (norm_nonneg (randomTrigPoly f N ω 0)).trans
    (norm_randomTrigPoly_le_maxRandomTrigPoly f N ω ⟨le_rfl, zero_le_one⟩)

theorem maxRandomTrigPoly_le_iff {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (B : ℝ) :
    maxRandomTrigPoly f N ω ≤ B ↔
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖randomTrigPoly f N ω θ‖ ≤ B := by
  constructor
  · intro hle θ hθ
    exact (norm_randomTrigPoly_le_maxRandomTrigPoly f N ω hθ).trans hle
  · intro hall
    rw [maxRandomTrigPoly_def]
    refine csSup_le ⟨‖randomTrigPoly f N ω 0‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact hall θ hθ

/-- Almost-everywhere measurability of `maxRandomTrigPoly f N`. -/
theorem aemeasurable_maxRandomTrigPoly {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : ∀ n, AEMeasurable (f n) P) (N : ℕ) :
    AEMeasurable (maxRandomTrigPoly f N) P := by
  have hrew : maxRandomTrigPoly f N = fun ω ↦
      sSup ((fun θ : ℝ ↦ ‖randomTrigPoly f N ω θ‖) '' Set.Icc (0 : ℝ) 1) :=
    funext (maxRandomTrigPoly_def f N)
  rw [hrew]
  refine aemeasurable_sSup_Icc (fun ω ↦ (continuous_randomTrigPoly f N ω).norm) fun θ ↦ ?_
  have hfn : (fun ω ↦ ‖randomTrigPoly f N ω θ‖) = fun ω ↦
      ‖((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc 1 N, f n ω * CircleMethod.stdExp ((n : ℝ) * θ)‖ :=
    funext fun ω ↦ congrArg norm (randomTrigPoly_def f N ω θ)
  rw [hfn]
  refine continuous_norm.measurable.comp_aemeasurable ?_
  refine aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun n _ ↦ ?_)
  exact (hf n).mul_const _

/-! ### 2. $N^{0.8}$-rough trigonometric polynomials and Bernstein discretization -/

/-- The $N^{0.8}$-rough normalized trigonometric polynomial
$N^{-1/2} \sum_{1 \le n \le N,\, P(n) \ge N^{0.8}} f(n; \omega) e(n\theta)$, where $P(n) =
\mathrm{maxPrimeFac}(n)$ is the largest prime factor of $n$. -/
noncomputable def roughTrigPoly {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (θ : ℝ) : ℂ :=
  ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (N : ℝ) ^ (0.8 : ℝ) ≤ (n.maxPrimeFac : ℝ)),
      f n ω * CircleMethod.stdExp ((n : ℝ) * θ)

theorem roughTrigPoly_def {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (θ : ℝ) :
    roughTrigPoly f N ω θ =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (N : ℝ) ^ (0.8 : ℝ) ≤ (n.maxPrimeFac : ℝ)),
          f n ω * CircleMethod.stdExp ((n : ℝ) * θ) := by rfl

@[simp]
theorem norm_roughTrigPoly {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (θ : ℝ) :
    ‖roughTrigPoly f N ω θ‖ =
      (1 / Real.sqrt (N : ℝ)) *
        ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (N : ℝ) ^ (0.8 : ℝ) ≤ (n.maxPrimeFac : ℝ)),
            f n ω * CircleMethod.stdExp ((n : ℝ) * θ)‖ := by
  rw [roughTrigPoly_def, norm_mul, Complex.norm_of_nonneg (by positivity)]

/-- Continuity of $\theta \mapsto \mathrm{roughTrigPoly}(f, N, \omega, \theta)$. -/
theorem continuous_roughTrigPoly {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) :
    Continuous (roughTrigPoly f N ω) := by
  have hrew : roughTrigPoly f N ω = fun θ ↦
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (N : ℝ) ^ (0.8 : ℝ) ≤ (n.maxPrimeFac : ℝ)),
          f n ω * CircleMethod.stdExp ((n : ℝ) * θ) :=
    funext (roughTrigPoly_def f N ω)
  rw [hrew]
  refine continuous_const.mul (continuous_finsetSum _ fun n _ ↦ ?_)
  exact continuous_const.mul
    (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id))

/-- Uniform maximum $\max_{\theta \in [0, 1]} |\mathrm{roughTrigPoly}(f, N, \omega, \theta)|$. -/
noncomputable def maxRoughTrigPoly {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun θ : ℝ ↦ ‖roughTrigPoly f N ω θ‖) '' Set.Icc (0 : ℝ) 1)

theorem maxRoughTrigPoly_def {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) :
    maxRoughTrigPoly f N ω =
      sSup ((fun θ : ℝ ↦ ‖roughTrigPoly f N ω θ‖) '' Set.Icc (0 : ℝ) 1) := by rfl

theorem norm_roughTrigPoly_le_maxRoughTrigPoly {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖roughTrigPoly f N ω θ‖ ≤ maxRoughTrigPoly f N ω := by
  rw [maxRoughTrigPoly_def]
  have hcont : Continuous (fun t : ℝ ↦ ‖roughTrigPoly f N ω t‖) :=
    (continuous_roughTrigPoly f N ω).norm
  exact le_csSup (isCompact_Icc.bddAbove_image hcont.continuousOn) ⟨θ, hθ, rfl⟩

@[simp]
theorem maxRoughTrigPoly_nonneg {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) :
    0 ≤ maxRoughTrigPoly f N ω :=
  (norm_nonneg (roughTrigPoly f N ω 0)).trans
    (norm_roughTrigPoly_le_maxRoughTrigPoly f N ω ⟨le_rfl, zero_le_one⟩)

theorem maxRoughTrigPoly_le_iff {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (B : ℝ) :
    maxRoughTrigPoly f N ω ≤ B ↔
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖roughTrigPoly f N ω θ‖ ≤ B := by
  constructor
  · intro hle θ hθ
    exact (norm_roughTrigPoly_le_maxRoughTrigPoly f N ω hθ).trans hle
  · intro hall
    rw [maxRoughTrigPoly_def]
    refine csSup_le ⟨‖roughTrigPoly f N ω 0‖, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨θ, hθ, rfl⟩
    exact hall θ hθ

/-- Almost-everywhere measurability of `maxRoughTrigPoly f N`. -/
theorem aemeasurable_maxRoughTrigPoly {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : ∀ n, AEMeasurable (f n) P) (N : ℕ) :
    AEMeasurable (maxRoughTrigPoly f N) P := by
  have hrew : maxRoughTrigPoly f N = fun ω ↦
      sSup ((fun θ : ℝ ↦ ‖roughTrigPoly f N ω θ‖) '' Set.Icc (0 : ℝ) 1) :=
    funext (maxRoughTrigPoly_def f N)
  rw [hrew]
  refine aemeasurable_sSup_Icc (fun ω ↦ (continuous_roughTrigPoly f N ω).norm) fun θ ↦ ?_
  have hfn : (fun ω ↦ ‖roughTrigPoly f N ω θ‖) = fun ω ↦
      ‖((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (N : ℝ) ^ (0.8 : ℝ) ≤ (n.maxPrimeFac : ℝ)),
          f n ω * CircleMethod.stdExp ((n : ℝ) * θ)‖ :=
    funext fun ω ↦ congrArg norm (roughTrigPoly_def f N ω θ)
  rw [hfn]
  refine continuous_norm.measurable.comp_aemeasurable ?_
  refine aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun n _ ↦ ?_)
  exact (hf n).mul_const _

/-- Bernstein--Dirichlet discretization for `maxRoughTrigPoly`: for every $N \ge 1$,
$\max_{\theta \in [0, 1]} |\mathrm{roughTrigPoly}(f, N, \omega, \theta)| \le
2 \max_{\theta \in \mathcal{D}(N)} |\mathrm{roughTrigPoly}(f, N, \omega, \theta)|$. -/
theorem maxRoughTrigPoly_le_two_mul_sup'_dirichletGrid {Ω : Type*} (f : ℕ → Ω → ℂ) {N : ℕ}
    (hN : 1 ≤ N) (ω : Ω) :
    maxRoughTrigPoly f N ω ≤
      2 * (CircleMethod.dirichletGrid N).sup' (CircleMethod.dirichletGrid_nonempty hN)
        (fun θ ↦ ‖roughTrigPoly f N ω θ‖) := by
  rw [maxRoughTrigPoly_le_iff]
  intro θ _
  let a : ℕ → ℂ := fun n ↦
    if (N : ℝ) ^ (0.8 : ℝ) ≤ (n.maxPrimeFac : ℝ) then f n ω else 0
  have hsum_eq : ∀ t : ℝ,
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ (N : ℝ) ^ (0.8 : ℝ) ≤ (n.maxPrimeFac : ℝ)),
        f n ω * CircleMethod.stdExp ((n : ℝ) * t)) =
      ∑ n ∈ Finset.Icc 1 N, a n * CircleMethod.stdExp ((n : ℝ) * t) := fun t ↦ by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [a]
    split_ifs <;> simp
  have hdisc := CircleMethod.norm_trigPoly_Icc_le_two_mul_sup'_dirichletGrid hN a θ
  rw [norm_roughTrigPoly, hsum_eq θ]
  calc (1 / Real.sqrt (N : ℝ)) * ‖∑ n ∈ Finset.Icc 1 N, a n * CircleMethod.stdExp ((n : ℝ) * θ)‖
      ≤ (1 / Real.sqrt (N : ℝ)) *
          (2 * (CircleMethod.dirichletGrid N).sup' (CircleMethod.dirichletGrid_nonempty hN)
            (fun θ' ↦ ‖∑ n ∈ Finset.Icc 1 N, a n * CircleMethod.stdExp ((n : ℝ) * θ')‖)) :=
        mul_le_mul_of_nonneg_left hdisc (by positivity)
    _ = 2 * ((1 / Real.sqrt (N : ℝ)) *
          (CircleMethod.dirichletGrid N).sup' (CircleMethod.dirichletGrid_nonempty hN)
            (fun θ' ↦ ‖∑ n ∈ Finset.Icc 1 N, a n * CircleMethod.stdExp ((n : ℝ) * θ')‖)) := by
        ring
    _ ≤ 2 * (CircleMethod.dirichletGrid N).sup' (CircleMethod.dirichletGrid_nonempty hN)
          (fun θ' ↦ ‖roughTrigPoly f N ω θ'‖) := by
        gcongr
        obtain ⟨θ', hθ'mem, hθ'eq⟩ := Finset.exists_mem_eq_sup'
          (CircleMethod.dirichletGrid_nonempty hN)
          (fun θ' ↦ ‖∑ n ∈ Finset.Icc 1 N, a n * CircleMethod.stdExp ((n : ℝ) * θ')‖)
        rw [hθ'eq, ← hsum_eq θ', ← norm_roughTrigPoly]
        exact Finset.le_sup' (fun θ' ↦ ‖roughTrigPoly f N ω θ'‖) hθ'mem

/-! ### 3. Conditional variance and progression functionals for the upper bound -/

/-- Conditional variance sum
$\frac{1}{N} \sum_{N^{0.8} \le p \le N} |\sum_{1 \le m \le N/p} f(m; \omega) e(m p \theta)|^2$. -/
noncomputable def condVarSum {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (θ : ℝ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (N : ℝ) ^ (0.8 : ℝ) ≤ (p : ℝ)),
      ‖∑ m ∈ Finset.Icc 1 (N / p), f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖ ^ 2

theorem condVarSum_def {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (θ : ℝ) :
    condVarSum f N ω θ =
      (1 / (N : ℝ)) *
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (N : ℝ) ^ (0.8 : ℝ) ≤ (p : ℝ)),
          ‖∑ m ∈ Finset.Icc 1 (N / p),
              f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖ ^ 2 := by rfl

theorem condVarSum_nonneg {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) (θ : ℝ) :
    0 ≤ condVarSum f N ω θ := by
  rw [condVarSum_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Maximum of `condVarSum` over the Dirichlet discretization grid $\mathcal{D}(N)$. -/
noncomputable def maxCondVarGrid {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun θ : ℝ ↦ condVarSum f N ω θ) '' (CircleMethod.dirichletGrid N : Set ℝ))

theorem maxCondVarGrid_def {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) :
    maxCondVarGrid f N ω =
      sSup ((fun θ : ℝ ↦ condVarSum f N ω θ) '' (CircleMethod.dirichletGrid N : Set ℝ)) := by rfl

theorem maxCondVarGrid_eq_sup' {Ω : Type*} (f : ℕ → Ω → ℂ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) :
    maxCondVarGrid f N ω =
      (CircleMethod.dirichletGrid N).sup' (CircleMethod.dirichletGrid_nonempty hN)
        (condVarSum f N ω) := by
  rw [maxCondVarGrid_def]
  exact sSup_image_finset_eq_sup' (CircleMethod.dirichletGrid_nonempty hN) (condVarSum f N ω)

theorem condVarSum_le_maxCondVarGrid {Ω : Type*} (f : ℕ → Ω → ℂ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω)
    {θ : ℝ} (hθ : θ ∈ CircleMethod.dirichletGrid N) :
    condVarSum f N ω θ ≤ maxCondVarGrid f N ω := by
  rw [maxCondVarGrid_eq_sup' f hN ω]
  exact Finset.le_sup' (condVarSum f N ω) hθ

theorem maxCondVarGrid_le_iff {Ω : Type*} (f : ℕ → Ω → ℂ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) {B : ℝ} :
    maxCondVarGrid f N ω ≤ B ↔
      ∀ θ ∈ CircleMethod.dirichletGrid N, condVarSum f N ω θ ≤ B := by
  rw [maxCondVarGrid_eq_sup' f hN ω, Finset.sup'_le_iff]

theorem aemeasurable_maxCondVarGrid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : ∀ n, AEMeasurable (f n) P) {N : ℕ} (hN : 1 ≤ N) :
    AEMeasurable (maxCondVarGrid f N) P := by
  have hrew : maxCondVarGrid f N = fun ω ↦
      (CircleMethod.dirichletGrid N).sup' (CircleMethod.dirichletGrid_nonempty hN)
        (condVarSum f N ω) := funext (maxCondVarGrid_eq_sup' f hN)
  rw [hrew]
  refine aemeasurable_finset_sup' (CircleMethod.dirichletGrid_nonempty hN) fun θ _ ↦ ?_
  have hfn : (fun ω ↦ condVarSum f N ω θ) = fun ω ↦
      (1 / (N : ℝ)) *
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (N : ℝ) ^ (0.8 : ℝ) ≤ (p : ℝ)),
          ‖∑ m ∈ Finset.Icc 1 (N / p),
              f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖ ^ 2 :=
    funext fun ω ↦ condVarSum_def f N ω θ
  rw [hfn]
  refine aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun p _ ↦ ?_)
  refine (continuous_pow 2).measurable.comp_aemeasurable ?_
  refine continuous_norm.measurable.comp_aemeasurable ?_
  exact Finset.aemeasurable_fun_sum _ fun m _ ↦ (hf m).mul_const _

/-- Unshifted ($j = 0$) reduced-residue variance sum at modulus $q$:
$\sum_{1 \le r \le N^{0.2}} \sum_{1 \le b \le q,\, (b, q) = 1}
\frac{1}{r(r + 1)\varphi(q)\log N} |\sum_{1 \le m \le r} f(m; \omega) e(mb/q)|^2$. -/
noncomputable def noVariationSum {Ω : Type*} (f : ℕ → Ω → ℂ) (N q : ℕ) (ω : Ω) : ℝ :=
  ∑ r ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊,
    ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
      1 / ((r : ℝ) * ((r : ℝ) + 1) * (q.totient : ℝ) * Real.log (N : ℝ)) *
        ‖∑ m ∈ Finset.Icc 1 r, f m ω * CircleMethod.stdExp ((m : ℝ) * (b : ℝ) / (q : ℝ))‖ ^ 2

theorem noVariationSum_def {Ω : Type*} (f : ℕ → Ω → ℂ) (N q : ℕ) (ω : Ω) :
    noVariationSum f N q ω =
      ∑ r ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊,
        ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          1 / ((r : ℝ) * ((r : ℝ) + 1) * (q.totient : ℝ) * Real.log (N : ℝ)) *
            ‖∑ m ∈ Finset.Icc 1 r,
                f m ω * CircleMethod.stdExp ((m : ℝ) * (b : ℝ) / (q : ℝ))‖ ^ 2 := by rfl

/-- Maximum of `noVariationSum` over $1 \le q \le \lfloor 4\pi \sqrt{N}\rfloor$. -/
noncomputable def maxNoVariation {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun q : ℕ ↦ noVariationSum f N q ω) ''
    (Finset.Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊ : Set ℕ))

theorem maxNoVariation_def {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) :
    maxNoVariation f N ω =
      sSup ((fun q : ℕ ↦ noVariationSum f N q ω) ''
        (Finset.Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊ : Set ℕ)) := by rfl

/-- For every $N \ge 1$, the modulus range `Finset.Icc 1 ⌊4 * π * √N⌋₊` is nonempty. -/
theorem Icc_four_pi_sqrt_nonempty {N : ℕ} (hN : 1 ≤ N) :
    (Finset.Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊).Nonempty := by
  refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩⟩
  have hsq : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  push_cast; nlinarith [Real.pi_gt_three]

theorem maxNoVariation_eq_sup' {Ω : Type*} (f : ℕ → Ω → ℂ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) :
    maxNoVariation f N ω =
      (Finset.Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊).sup' (Icc_four_pi_sqrt_nonempty hN)
        (fun q ↦ noVariationSum f N q ω) := by
  rw [maxNoVariation_def]
  exact sSup_image_finset_eq_sup' (Icc_four_pi_sqrt_nonempty hN) (fun q ↦ noVariationSum f N q ω)

theorem maxNoVariation_le_iff {Ω : Type*} (f : ℕ → Ω → ℂ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) {B : ℝ} :
    maxNoVariation f N ω ≤ B ↔
      ∀ q ∈ Finset.Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊, noVariationSum f N q ω ≤ B := by
  rw [maxNoVariation_eq_sup' f hN ω, Finset.sup'_le_iff]

theorem aemeasurable_maxNoVariation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : ∀ n, AEMeasurable (f n) P) {N : ℕ} (hN : 1 ≤ N) :
    AEMeasurable (maxNoVariation f N) P := by
  have hrew : maxNoVariation f N = fun ω ↦
      (Finset.Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊).sup' (Icc_four_pi_sqrt_nonempty hN)
        (fun q ↦ noVariationSum f N q ω) := funext (maxNoVariation_eq_sup' f hN)
  rw [hrew]
  refine aemeasurable_finset_sup' (Icc_four_pi_sqrt_nonempty hN) fun q _ ↦ ?_
  have hfn : noVariationSum f N q = fun ω ↦
      ∑ r ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊,
        ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          1 / ((r : ℝ) * ((r : ℝ) + 1) * (q.totient : ℝ) * Real.log (N : ℝ)) *
            ‖∑ m ∈ Finset.Icc 1 r,
                f m ω * CircleMethod.stdExp ((m : ℝ) * (b : ℝ) / (q : ℝ))‖ ^ 2 :=
    funext (noVariationSum_def f N q)
  rw [hfn]
  refine Finset.aemeasurable_fun_sum _ fun r _ ↦ Finset.aemeasurable_fun_sum _ fun b _ ↦ ?_
  refine aemeasurable_const.mul ?_
  refine (continuous_pow 2).measurable.comp_aemeasurable ?_
  refine continuous_norm.measurable.comp_aemeasurable ?_
  exact Finset.aemeasurable_fun_sum _ fun m _ ↦ (hf m).mul_const _

/-- Signed subinterval summation range for $k$ in Lemma 3 (`\label{l:variation}`,
`main.tex:288-293`): $\{0, \dots, \lfloor j N^{2/5} / (r(r+1))\rfloor\}$ when $j \ge 0$, and
$\{\lceil j N^{2/5} / (r(r+1))\rceil, \dots, 0\}$ when $j < 0$. -/
noncomputable def variationKRange (N r : ℕ) (j : ℤ) : Finset ℤ :=
  if 0 ≤ j then
    Finset.Icc 0 ⌊(j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))⌋
  else
    Finset.Icc ⌈(j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))⌉ 0

theorem variationKRange_def (N r : ℕ) (j : ℤ) :
    variationKRange N r j =
      if 0 ≤ j then
        Finset.Icc 0 ⌊(j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))⌋
      else
        Finset.Icc ⌈(j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))⌉ 0 := by rfl

@[simp]
theorem variationKRange_of_nonneg (N r : ℕ) {j : ℤ} (hj : 0 ≤ j) :
    variationKRange N r j =
      Finset.Icc 0 ⌊(j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))⌋ := by
  rw [variationKRange_def, ite_eq_left hj]

@[simp]
theorem variationKRange_of_neg (N r : ℕ) {j : ℤ} (hj : j < 0) :
    variationKRange N r j =
      Finset.Icc ⌈(j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))⌉ 0 := by
  rw [variationKRange_def, ite_eq_right (not_le.mpr hj)]

/-- Parameter set $\{(q, j) \in \mathbb{N} \times \mathbb{Z} : 1 \le q \le \lfloor 4\pi
\sqrt{N}\rfloor,\, 1 \le |j| \le \lfloor \sqrt{N} / q\rfloor\}$ in Lemma 3. -/
noncomputable def variationPairs (N : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊).biUnion fun q ↦
    ((Finset.Icc (-⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋) ⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋).filter
      (fun j : ℤ ↦ j ≠ 0)).image (fun j ↦ (q, j))

theorem variationPairs_def (N : ℕ) :
    variationPairs N =
      (Finset.Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊).biUnion fun q ↦
        ((Finset.Icc (-⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋) ⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋).filter
          (fun j : ℤ ↦ j ≠ 0)).image (fun j ↦ (q, j)) := by rfl

@[simp]
theorem mem_variationPairs_iff {N : ℕ} {p : ℕ × ℤ} :
    p ∈ variationPairs N ↔
      p.1 ∈ Finset.Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊ ∧
        p.2 ∈ Finset.Icc (-⌊Real.sqrt (N : ℝ) / (p.1 : ℝ)⌋) ⌊Real.sqrt (N : ℝ) / (p.1 : ℝ)⌋ ∧
        p.2 ≠ 0 := by
  rcases p with ⟨q, j⟩
  rw [variationPairs_def]
  simp

theorem variationPairs_nonempty {N : ℕ} (hN : 1 ≤ N) : (variationPairs N).Nonempty := by
  refine ⟨(1, 1), mem_variationPairs_iff.mpr ?_⟩
  dsimp only
  refine ⟨?_, ?_, one_ne_zero⟩
  · refine Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩
    have hsq : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
    push_cast; nlinarith [Real.pi_gt_three]
  · rw [Finset.mem_Icc]
    have hsq : (1 : ℝ) ≤ Real.sqrt (N : ℝ) / ((1 : ℕ) : ℝ) := by
      rw [Nat.cast_one, div_one, ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
    have h1 : (1 : ℤ) ≤ ⌊Real.sqrt (N : ℝ) / ((1 : ℕ) : ℝ)⌋ :=
      Int.le_floor.mpr (by exact_mod_cast hsq)
    exact ⟨by linarith, h1⟩

/-- Shifted ($j \ne 0$) variance sum at $(q, j)$ in Lemma 3 (`\label{l:variation}`,
`main.tex:289-291`). -/
noncomputable def variationSum {Ω : Type*} (f : ℕ → Ω → ℂ) (N q : ℕ) (j : ℤ) (ω : Ω) : ℝ :=
  ∑ r ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊,
    ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
      ∑ k ∈ variationKRange N r j,
        1 / ((N : ℝ) ^ (2 / 5 : ℝ) * |(j : ℝ)| * (q.totient : ℝ) * Real.log (N : ℝ)) *
          ‖∑ m ∈ Finset.Icc 1 r,
              f m ω * CircleMethod.stdExp ((m : ℝ) *
                ((b : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * ((r : ℝ) + 1)) +
                  (k : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))‖ ^ 2

theorem variationSum_def {Ω : Type*} (f : ℕ → Ω → ℂ) (N q : ℕ) (j : ℤ) (ω : Ω) :
    variationSum f N q j ω =
      ∑ r ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊,
        ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ∑ k ∈ variationKRange N r j,
            1 / ((N : ℝ) ^ (2 / 5 : ℝ) * |(j : ℝ)| * (q.totient : ℝ) * Real.log (N : ℝ)) *
              ‖∑ m ∈ Finset.Icc 1 r,
                  f m ω * CircleMethod.stdExp ((m : ℝ) *
                    ((b : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * ((r : ℝ) + 1)) +
                      (k : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))‖ ^ 2 := by rfl

/-- Maximum of `variationSum` over $(q, j) \in \mathrm{variationPairs}(N)$. -/
noncomputable def maxVariation {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) : ℝ :=
  sSup ((fun p : ℕ × ℤ ↦ variationSum f N p.1 p.2 ω) '' (variationPairs N : Set (ℕ × ℤ)))

theorem maxVariation_def {Ω : Type*} (f : ℕ → Ω → ℂ) (N : ℕ) (ω : Ω) :
    maxVariation f N ω =
      sSup ((fun p : ℕ × ℤ ↦ variationSum f N p.1 p.2 ω) ''
        (variationPairs N : Set (ℕ × ℤ))) := by rfl

theorem maxVariation_eq_sup' {Ω : Type*} (f : ℕ → Ω → ℂ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) :
    maxVariation f N ω =
      (variationPairs N).sup' (variationPairs_nonempty hN)
        (fun p ↦ variationSum f N p.1 p.2 ω) := by
  rw [maxVariation_def]
  exact sSup_image_finset_eq_sup' (variationPairs_nonempty hN)
    (fun p ↦ variationSum f N p.1 p.2 ω)

theorem maxVariation_le_iff {Ω : Type*} (f : ℕ → Ω → ℂ) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) {B : ℝ} :
    maxVariation f N ω ≤ B ↔
      ∀ p ∈ variationPairs N, variationSum f N p.1 p.2 ω ≤ B := by
  rw [maxVariation_eq_sup' f hN ω, Finset.sup'_le_iff]

theorem aemeasurable_maxVariation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : ∀ n, AEMeasurable (f n) P) {N : ℕ} (hN : 1 ≤ N) :
    AEMeasurable (maxVariation f N) P := by
  have hrew : maxVariation f N = fun ω ↦
      (variationPairs N).sup' (variationPairs_nonempty hN)
        (fun p ↦ variationSum f N p.1 p.2 ω) := funext (maxVariation_eq_sup' f hN)
  rw [hrew]
  refine aemeasurable_finset_sup' (variationPairs_nonempty hN) fun p _ ↦ ?_
  have hfn : variationSum f N p.1 p.2 = fun ω ↦
      ∑ r ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊,
        ∑ b ∈ (Finset.Icc 1 p.1).filter (Nat.Coprime · p.1),
          ∑ k ∈ variationKRange N r p.2,
            1 / ((N : ℝ) ^ (2 / 5 : ℝ) * |(p.2 : ℝ)| * (p.1.totient : ℝ) * Real.log (N : ℝ)) *
              ‖∑ m ∈ Finset.Icc 1 r,
                  f m ω * CircleMethod.stdExp ((m : ℝ) *
                    ((b : ℝ) / (p.1 : ℝ) + (p.2 : ℝ) / (4 * Real.pi * ((r : ℝ) + 1)) +
                      (k : ℝ) / (4 * Real.pi * (N : ℝ) ^ (2 / 5 : ℝ))))‖ ^ 2 :=
    funext (variationSum_def f N p.1 p.2)
  rw [hfn]
  refine Finset.aemeasurable_fun_sum _ fun r _ ↦ Finset.aemeasurable_fun_sum _ fun b _ ↦ ?_
  refine Finset.aemeasurable_fun_sum _ fun k _ ↦ aemeasurable_const.mul ?_
  refine (continuous_pow 2).measurable.comp_aemeasurable ?_
  refine continuous_norm.measurable.comp_aemeasurable ?_
  exact Finset.aemeasurable_fun_sum _ fun m _ ↦ (hf m).mul_const _

/-! ### 4. Cited exponential-sum and Gaussian comparison inputs -/

/-- **Von Mangoldt minor-arc exponential sum bound** (signed numerator form, Davenport Chapter 25):
for every real $X \ge 2$, $\beta \in \mathbb{R}$, $a \in \mathbb{Z}$, and $q \ge 1$ with
$\gcd(a, q) = 1$ and $|\beta - a / q| \le 1 / q^2$,
$|\sum_{1 \le n \le X} \Lambda(n) e(n\beta)| \le 75 (1 + \log X)^4
(X q^{-1/2} + X^{4/5} + X^{1/2} q^{1/2})$. -/
theorem vonMangoldt_expSum_bound_int {X β : ℝ} {q : ℕ} {a : ℤ} (hX : 2 ≤ X) (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) (hβ : |β - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) * β)‖ ≤
      75 * (1 + Real.log X) ^ 4 *
        (X * (q : ℝ) ^ (-(1 / 2 : ℝ)) + X ^ (4 / 5 : ℝ) +
          X ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
  rw [← CircleMethod.primeExpSum_def]
  exact CircleMethod.norm_primeExpSum_le_of_rat_approx hX hq hcop hβ

/-- **Exponential Sum Result 1** (`\label{es}`, Davenport Chapter 25, `main.tex:105-108`):
there exists an absolute constant $C > 0$ such that for all $N \in \mathbb{N}$, $\beta \in
\mathbb{R}$, and $a, q \in \mathbb{N}$ with $q \ge 1$, $\gcd(a, q) = 1$, and
$|\beta - a/q| \le 1/q^2$,
$|\sum_{1 \le n \le N} \Lambda(n) e(n\beta)| \le C (N q^{-1/2} + N^{4/5} + N^{1/2} q^{1/2})
(\log N)^4$. -/
theorem exponential_sum_result_one :
    ∃ C : ℝ, 0 < C ∧ ∀ (N a q : ℕ) (β : ℝ),
      1 ≤ q → Nat.Coprime a q → |β - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
        ‖∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) * β)‖ ≤
          C * ((N : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (4 / 5 : ℝ) +
            (N : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ 4 := by
  refine ⟨75 * (1 + 1 / Real.log 2) ^ 4, by positivity, fun N a q β hq hcop hβ ↦ ?_⟩
  rcases lt_or_ge N 2 with hN2 | hN2
  · interval_cases N
    · simp
    · simp [ArithmeticFunction.vonMangoldt_apply]
  · have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN_real
    have h1_log : 1 + Real.log (N : ℝ) ≤ (1 + 1 / Real.log 2) * Real.log (N : ℝ) := by
      have hdiv : 1 ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
      have hrew : (1 + 1 / Real.log 2) * Real.log (N : ℝ) =
          Real.log (N : ℝ) + Real.log (N : ℝ) / Real.log 2 := by ring
      linarith
    have hpow : (1 + Real.log (N : ℝ)) ^ 4 ≤
        (1 + 1 / Real.log 2) ^ 4 * (Real.log (N : ℝ)) ^ 4 := by
      calc (1 + Real.log (N : ℝ)) ^ 4
          ≤ ((1 + 1 / Real.log 2) * Real.log (N : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) h1_log 4
        _ = (1 + 1 / Real.log 2) ^ 4 * (Real.log (N : ℝ)) ^ 4 := mul_pow _ _ 4
    have hcopZ : IsCoprime (a : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hmain := vonMangoldt_expSum_bound_int hN_real hq hcopZ (by simpa using hβ)
    rw [Nat.floor_natCast] at hmain
    calc ‖∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) * β)‖
        ≤ 75 * (1 + Real.log (N : ℝ)) ^ 4 *
            ((N : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (4 / 5 : ℝ) +
              (N : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := hmain
      _ ≤ 75 * ((1 + 1 / Real.log 2) ^ 4 * (Real.log (N : ℝ)) ^ 4) *
            ((N : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (4 / 5 : ℝ) +
              (N : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
      _ = 75 * (1 + 1 / Real.log 2) ^ 4 *
            ((N : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (4 / 5 : ℝ) +
              (N : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ 4 := by ring

/-- **Exponential Sum Result 2** (`\label{es2}`, Graham--Kolesnik Theorem 2.2, `main.tex:147-151`):
for all $M, M' \in \mathbb{N}$ with $1 \le M \le M' \le 2M$ and every nonzero $\theta \in
\mathbb{R}$, $|\sum_{M' \le n \le 2M} e(\theta / (n + 1))| \le 605 (|\theta|^{1/2} M^{-1/2} +
M^{3/2} |\theta|^{-1/2})$. -/
theorem exponential_sum_result_two {M M' : ℕ} (hM : 1 ≤ M) (hM1 : M ≤ M') (hM2 : M' ≤ 2 * M)
    {θ : ℝ} (hθ : θ ≠ 0) :
    ‖∑ n ∈ Finset.Icc M' (2 * M), CircleMethod.stdExp (θ / ((n : ℝ) + 1))‖ ≤
      605 * (|θ| ^ (1 / 2 : ℝ) / (M : ℝ) ^ (1 / 2 : ℝ) +
        (M : ℝ) ^ (3 / 2 : ℝ) / |θ| ^ (1 / 2 : ℝ)) :=
  CircleMethod.norm_sum_Icc_stdExp_div_add_one_le hM hM1 hM2 hθ

/-- **Normal Approximation Result** (`\label{na}`, Harper, `main.tex:162-169`):
quantitative Gaussian comparison for $\max_{h \in \mathcal{H}} \mathrm{Re}(\sum_{i=1}^m c(i, h)
V_i)$ with explicit constants $(30, 1)$. -/
theorem normal_approximation_result {Ω Ω' H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype H] [DecidableEq H]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {m : ℕ} (c : Fin m → H → ℂ) {V : Fin m → Ω → ℂ}
    {Z : Ω' → EuclideanSpace ℝ H}
    (hmeas : ∀ i, AEMeasurable (V i) P)
    (hindep : iIndepFun V P)
    (hmean : ∀ i, ∫ ω, V i ω ∂P = 0)
    (hV3 : ∀ i, MemLp (V i) 3 P)
    (hZ : HasLaw Z (multivariateGaussian 0 (reLinearCombCov c V P)) P')
    (u : ℝ) {η : ℝ} (hη : 0 < η) :
    P.real {ω | ∀ h : H, (∑ i : Fin m, c i h * V i ω).re ≤ u} ≤
      P'.real {ω' | ∀ h : H, Z ω' h ≤ u + η} +
        30 * η⁻¹ ^ 3 * ∑ i : Fin m, (∫ ω, ‖V i ω‖ ^ 3 ∂P) * (∑ h : H, ‖c i h‖) ^ 3 +
        η⁻¹ ^ 2 * ∑ g : H, ∑ h : H,
          Real.sqrt (∑ i : Fin m, ‖c i g‖ ^ 2 * ‖c i h‖ ^ 2 * ∫ ω, ‖V i ω‖ ^ 4 ∂P) := by
  simpa only [reLinearComb_def] using
    ProbabilityTheory.harper_normal_approximation c hmeas hindep hmean hV3 hZ u hη

/-- **Normal Comparison Result** (`\label{nc}`, Harper, `main.tex:170-174`):
upper bound on $\mathbb{P}(\max_{1 \le i \le n} X_i \le \sqrt{(2 - \delta)\log n})$ for mean-zero
unit-variance jointly Gaussian random variables with off-diagonal covariances $\le \varepsilon$. -/
theorem normal_comparison_result {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω}
    (hn : 2 ≤ Fintype.card ι) {ε δ : ℝ} (hε : 0 < ε) (hεδ : 100 * ε ≤ δ) (hδ : δ ≤ 1 / 100)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hdiag : ∀ i : ι, S i i = 1) (hoff : ∀ i j : ι, i ≠ j → S i j ≤ ε)
    {X : Ω → EuclideanSpace ℝ ι} (hX : HasLaw X (multivariateGaussian 0 S) P) :
    P.real {ω | ∀ i : ι, X ω i ≤ Real.sqrt ((2 - δ) * Real.log (Fintype.card ι : ℝ))} ≤
      Real.exp (-(1 / 12 : ℝ) * (Fintype.card ι : ℝ) ^ (δ / 20) /
          Real.sqrt (Real.log (Fintype.card ι : ℝ))) +
        (Fintype.card ι : ℝ) ^ (-(δ ^ 2 / (50 * ε))) :=
  ProbabilityTheory.harper_normal_comparison_of_fintype hn hε hεδ hδ hS hdiag hoff hX

end Papers.arxiv_2401_16256
