module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weilin Chen, Clifford Lam, "Factor Strength
   Estimation in Vector and Matrix Time Series Factor Models", arXiv:2405.07294 (v1),
   https://arxiv.org/abs/2405.07294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.StochasticOrder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Stochastic Landau Asymptotics and Moment-to-Probability Bridges

This module specializes the canonical filter-indexed stochastic Landau order relations
`ProbabilityTheory.IsBigOInProbabilityAt` and `ProbabilityTheory.IsLittleOInProbabilityAt` from
`PaperLib.Statistics.Asymptotic.StochasticOrder` to constant-measure sequences on `ℕ`
(`IsBigOInProb` and `IsLittleOInProb`), defines stochastic lower-tail positivity
(`IsBoundedAwayFromZeroInProb`), and proves equivalence with `MeasureTheory.TendstoInMeasure`,
algebraic closure properties, and Markov and Chebyshev moment-to-probability rate bridges used
across the vector and matrix factor model developments of Weilin Chen and Clifford Lam, *Factor
Strength Estimation in Vector and Matrix Time Series Factor Models* (`arXiv:2405.07294v1`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».IsBigOInProb`, `Papers.«arxiv-2405.07294».IsLittleOInProb`,
  `Papers.«arxiv-2405.07294».IsBoundedAwayFromZeroInProb`: stochastic Landau relations
  $O_{\mathbb{P}}(r_n)$, $o_{\mathbb{P}}(r_n)$ (reusing `ProbabilityTheory.IsBigOInProbabilityAt`
  and `ProbabilityTheory.IsLittleOInProbabilityAt`), and stochastic lower-tail positivity.
* `Papers.«arxiv-2405.07294».isLittleOInProb_iff_tendstoInMeasure`: equivalence between
  `IsLittleOInProb` and `MeasureTheory.TendstoInMeasure` of $X_n / r_n$ to $0$.
* `Papers.«arxiv-2405.07294».isBigOInProb_of_nonneg_integral_le`,
  `Papers.«arxiv-2405.07294».isBigOInProb_sample_second_moment_sub_one`,
  `Papers.«arxiv-2405.07294».isLittleOInProb_of_variance_tendsto_zero`: Markov and Chebyshev
  moment-to-probability rate bridges.

## Source correspondence

* Section 2, Assumptions (V1)--(V5) (`main.tex` lines 395--468), Section 3, Assumptions
  (M1)--(M5) and Lemma 1 (`main.tex` lines 570--615), and Section 5 Appendix (`main.tex` lines
  1107--1358).
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Topology ENNReal

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Stochastic Landau Relations ($O_{\mathbb{P}}$, $o_{\mathbb{P}}$, Lower Tails) -/

section StochasticOrder

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real random sequence `X` is bounded in probability at rate `r` ($X_n = O_{\mathbb{P}}(r_n)$)
with respect to `μ` if for every $\varepsilon > 0$ there exists $M > 0$ such that eventually
$\mu(\{\omega \mid |X_n(\omega)| > M |r_n|\}) \le \varepsilon$. Reuses
`ProbabilityTheory.IsBigOInProbabilityAt` from
`PaperLib.Statistics.Asymptotic.StochasticOrder`. -/
abbrev IsBigOInProb (μ : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) : Prop :=
  ProbabilityTheory.IsBigOInProbabilityAt Filter.atTop (fun _ ↦ μ) X r

/-- Definitional unfolding of `IsBigOInProb`. -/
theorem isBigOInProb_def (μ : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) :
    IsBigOInProb μ X r = (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in Filter.atTop, μ.real {ω | M * |r n| < |X n ω|} ≤ ε) :=
  ProbabilityTheory.isBigOInProbabilityAt_def Filter.atTop (fun _ ↦ μ) X r

theorem isBigOInProb_iff (μ : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) :
    IsBigOInProb μ X r ↔ ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in Filter.atTop, μ.real {ω | M * |r n| < |X n ω|} ≤ ε :=
  ProbabilityTheory.isBigOInProbabilityAt_iff

/-- A real random sequence `X` is negligible in probability at rate `r`
($X_n = o_{\mathbb{P}}(r_n)$) with respect to `μ` if for every $\delta > 0$,
$\mu(\{\omega \mid |X_n(\omega)| > \delta |r_n|\}) \to 0$ as $n \to \infty$. Reuses
`ProbabilityTheory.IsLittleOInProbabilityAt` from
`PaperLib.Statistics.Asymptotic.StochasticOrder`. -/
abbrev IsLittleOInProb (μ : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) : Prop :=
  ProbabilityTheory.IsLittleOInProbabilityAt Filter.atTop (fun _ ↦ μ) X r

/-- Definitional unfolding of `IsLittleOInProb`. -/
theorem isLittleOInProb_def (μ : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) :
    IsLittleOInProb μ X r = (∀ δ : ℝ, 0 < δ →
      Filter.Tendsto (fun n ↦ μ.real {ω | δ * |r n| < |X n ω|}) Filter.atTop (nhds 0)) :=
  ProbabilityTheory.isLittleOInProbabilityAt_def Filter.atTop (fun _ ↦ μ) X r

theorem isLittleOInProb_iff (μ : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) :
    IsLittleOInProb μ X r ↔ ∀ δ : ℝ, 0 < δ →
      Filter.Tendsto (fun n ↦ μ.real {ω | δ * |r n| < |X n ω|}) Filter.atTop (nhds 0) :=
  ProbabilityTheory.isLittleOInProbabilityAt_iff

/-- A real random sequence `X` is bounded away from zero in probability at scale `r` if for every
$\varepsilon > 0$ there exists $\eta > 0$ such that eventually
$\mu(\{\omega \mid X_n(\omega) \le \eta |r_n|\}) \le \varepsilon$. -/
def IsBoundedAwayFromZeroInProb (μ : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n in Filter.atTop, μ.real {ω | X n ω ≤ η * |r n|} ≤ ε

/-- Definitional unfolding of `IsBoundedAwayFromZeroInProb`. -/
theorem isBoundedAwayFromZeroInProb_def (μ : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) :
    IsBoundedAwayFromZeroInProb μ X r = (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n in Filter.atTop, μ.real {ω | X n ω ≤ η * |r n|} ≤ ε) := by rfl

@[simp, grind =]
theorem isBoundedAwayFromZeroInProb_iff (μ : Measure Ω) (X : ℕ → Ω → ℝ) (r : ℕ → ℝ) :
    IsBoundedAwayFromZeroInProb μ X r ↔ ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n in Filter.atTop, μ.real {ω | X n ω ≤ η * |r n|} ≤ ε := by rfl

/-- Equivalence between `IsLittleOInProb` and `MeasureTheory.TendstoInMeasure` of $X_n / r_n$ to
$0$ on a finite measure space when $r_n \neq 0$. -/
theorem isLittleOInProb_iff_tendstoInMeasure {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hr : ∀ n, r n ≠ 0) :
    IsLittleOInProb μ X r ↔
      TendstoInMeasure μ (fun n ω ↦ X n ω / r n) Filter.atTop 0 := by
  rw [tendstoInMeasure_iff_norm, isLittleOInProb_iff]
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_div]
  constructor
  · intro h ε hε
    have hhalf := h (ε / 2) (half_pos hε)
    have h_ev (n : ℕ) : μ {ω | ε ≤ |X n ω| / |r n|} =
        ENNReal.ofReal (μ.real {ω | ε ≤ |X n ω| / |r n|}) :=
      (ofReal_measureReal (measure_ne_top μ _)).symm
    simp_rw [h_ev]
    rw [← ENNReal.ofReal_zero]
    refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_) hhalf
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hr_pos : 0 < |r n| := abs_pos.mpr (hr n)
    exact (mul_lt_mul_of_pos_right (half_lt_self hε) hr_pos).trans_le ((le_div_iff₀ hr_pos).mp hω)
  · intro h δ hδ
    have ht := h δ hδ
    have hreal : Filter.Tendsto (fun n ↦ μ.real {ω | δ ≤ |X n ω| / |r n|})
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hreal
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact ((lt_div_iff₀ (abs_pos.mpr (hr n))).mpr hω).le

/-- Taking the pointwise absolute value preserves `IsBigOInProb`. -/
theorem IsBigOInProb.abs {μ : Measure Ω} {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsBigOInProb μ X r) :
    IsBigOInProb μ (fun n ω ↦ |X n ω|) r := by
  rw [isBigOInProb_iff] at hX ⊢
  intro ε hε; obtain ⟨M, hM, hMe⟩ := hX ε hε
  exact ⟨M, hM, hMe.mono fun _ hn ↦ by simpa only [abs_abs] using hn⟩

/-- Taking the pointwise absolute value preserves `IsLittleOInProb`. -/
theorem IsLittleOInProb.abs {μ : Measure Ω} {X : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hX : IsLittleOInProb μ X r) : IsLittleOInProb μ (fun n ω ↦ |X n ω|) r := by
  rw [isLittleOInProb_iff] at hX ⊢
  intro δ hδ; simpa only [abs_abs] using hX δ hδ

/-- Negation preserves `IsBigOInProb`. -/
theorem IsBigOInProb.neg {μ : Measure Ω} {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsBigOInProb μ X r) :
    IsBigOInProb μ (fun n ω ↦ -X n ω) r :=
  ProbabilityTheory.IsBigOInProbabilityAt.neg hX

/-- Negation preserves `IsLittleOInProb`. -/
theorem IsLittleOInProb.neg {μ : Measure Ω} {X : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hX : IsLittleOInProb μ X r) : IsLittleOInProb μ (fun n ω ↦ -X n ω) r :=
  ProbabilityTheory.IsLittleOInProbabilityAt.neg hX

/-- Every $o_{\mathbb{P}}(r_n)$ sequence is $O_{\mathbb{P}}(r_n)$. -/
theorem IsLittleOInProb.isBigOInProb {μ : Measure Ω} {X : ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hX : IsLittleOInProb μ X r) : IsBigOInProb μ X r :=
  ProbabilityTheory.IsLittleOInProbabilityAt.isBigOInProbabilityAt hX

/-- Deterministic linear dominance implies $O_{\mathbb{P}}(r_n)$. -/
theorem isBigOInProb_const (μ : Measure Ω) {c r : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ᶠ n in Filter.atTop, |c n| ≤ C * |r n|) :
    IsBigOInProb μ (fun n _ ↦ c n) r := by
  rw [isBigOInProb_iff]
  intro ε hε
  refine ⟨C + 1, by linarith, hc.mono fun n hn ↦ ?_⟩
  have hemp : {ω : Ω | (C + 1) * |r n| < |c n|} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    linarith [abs_nonneg (r n)]
  rw [hemp, measureReal_empty]; exact hε.le

/-- Pointwise dominance up to a constant preserves `IsBigOInProb`. -/
theorem IsBigOInProb.of_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hY : IsBigOInProb μ Y r) (hle : ∀ᶠ n in Filter.atTop, ∀ ω, |X n ω| ≤ C * |Y n ω|) :
    IsBigOInProb μ X r :=
  (ProbabilityTheory.IsBigOInProbabilityAt.const_mul C hY).of_abs_le
    (hle.mono fun n hn ω ↦ by rw [abs_mul, abs_of_nonneg hC]; exact hn ω)

/-- Direct pointwise bound $|Y_n| \le |X_n|$ preserves `IsBigOInProb`. -/
theorem IsBigOInProb.mono_bound {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsBigOInProb μ X r)
    (hle : ∀ᶠ n in Filter.atTop, ∀ ω, |Y n ω| ≤ |X n ω|) :
    IsBigOInProb μ Y r :=
  ProbabilityTheory.IsBigOInProbabilityAt.of_abs_le hX hle

/-- Pointwise uniform bound by $C |r_n|$ implies $O_{\mathbb{P}}(r_n)$. -/
theorem isBigOInProb_of_bdd {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n in Filter.atTop, ∀ ω, |X n ω| ≤ C * |r n|) :
    IsBigOInProb μ X r := by
  refine (isBigOInProb_const μ (c := fun n ↦ C * |r n|) (r := r) hC
    (Eventually.of_forall fun _ ↦ ?_)).of_le zero_le_one (h.mono fun n hn ω ↦ ?_)
  · rw [abs_of_nonneg (mul_nonneg hC (abs_nonneg _))]
  · rw [one_mul, abs_of_nonneg (mul_nonneg hC (abs_nonneg _))]; exact hn ω

/-- Pointwise dominance up to a constant preserves `IsLittleOInProb`. -/
theorem IsLittleOInProb.of_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hY : IsLittleOInProb μ Y r) (hle : ∀ᶠ n in Filter.atTop, ∀ ω, |X n ω| ≤ C * |Y n ω|) :
    IsLittleOInProb μ X r :=
  (ProbabilityTheory.IsLittleOInProbabilityAt.const_mul C hY).of_ae_abs_le
    (hle.mono fun n hn ↦ Eventually.of_forall fun ω ↦ by
      rw [abs_mul, abs_of_nonneg hC]; exact hn ω)

/-- Direct pointwise bound $|Y_n| \le |X_n|$ preserves `IsLittleOInProb`. -/
theorem IsLittleOInProb.mono_bound {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsLittleOInProb μ X r)
    (hle : ∀ᶠ n in Filter.atTop, ∀ ω, |Y n ω| ≤ |X n ω|) :
    IsLittleOInProb μ Y r :=
  ProbabilityTheory.IsLittleOInProbabilityAt.of_ae_abs_le hX
    (hle.mono fun _ hn ↦ Eventually.of_forall hn)

/-- Pointwise dominance by $o(r_n)$ implies $o_{\mathbb{P}}(r_n)$. -/
theorem isLittleOInProb_of_tendsto_zero (μ : Measure Ω) {X : ℕ → Ω → ℝ}
    {g r : ℕ → ℝ} (hg : Filter.Tendsto g Filter.atTop (nhds 0))
    (hle : ∀ᶠ n in Filter.atTop, ∀ ω, |X n ω| ≤ |g n| * |r n|) :
    IsLittleOInProb μ X r := by
  rw [isLittleOInProb_iff]
  intro δ hδ
  have hgδ : ∀ᶠ n in Filter.atTop, |g n| ≤ δ :=
    hg.abs.eventually (ge_mem_nhds (by simpa using hδ))
  have hzero : ∀ᶠ n in Filter.atTop, μ.real {ω | δ * |r n| < |X n ω|} = 0 := by
    filter_upwards [hle, hgδ] with n hn hgn
    have hemp : {ω | δ * |r n| < |X n ω|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (hn ω).trans (mul_le_mul_of_nonneg_right hgn (abs_nonneg (r n)))
    simp [hemp]
  exact Filter.Tendsto.congr' (hzero.mono fun _ hn ↦ hn.symm) tendsto_const_nhds

/-- Monotonicity of the rate sequence in `IsBigOInProb`. -/
theorem IsBigOInProb.mono_rate {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {r s : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hX : IsBigOInProb μ X r) (hrs : ∀ᶠ n in Filter.atTop, |r n| ≤ C * |s n|) :
    IsBigOInProb μ X s := by
  rw [isBigOInProb_iff] at hX ⊢
  intro ε hε; obtain ⟨M, hM, hMe⟩ := hX ε hε
  refine ⟨M * (C + 1), mul_pos hM (by linarith), (hMe.and hrs).mono fun n ⟨hn, hrs_n⟩ ↦ ?_⟩
  refine (measureReal_mono fun ω hω ↦ ?_).trans hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 : M * |r n| ≤ M * (C + 1) * |s n| := by
    have := mul_le_mul_of_nonneg_left hrs_n hM.le
    nlinarith [mul_nonneg hM.le (abs_nonneg (s n))]
  exact lt_of_le_of_lt h1 hω

/-- Monotonicity of the rate sequence in `IsLittleOInProb`. -/
theorem IsLittleOInProb.mono_rate {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {r s : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hX : IsLittleOInProb μ X r) (hrs : ∀ᶠ n in Filter.atTop, |r n| ≤ C * |s n|) :
    IsLittleOInProb μ X s := by
  rw [isLittleOInProb_iff] at hX ⊢
  intro δ hδ
  have hC1 : 0 < C + 1 := by linarith
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hX (δ / (C + 1)) (div_pos hδ hC1))
  refine hrs.mono fun n hrs_n ↦ measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 : (δ / (C + 1)) * |r n| ≤ (δ / (C + 1)) * ((C + 1) * |s n|) :=
    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (s n)]) (div_pos hδ hC1).le
  have h2 : (δ / (C + 1)) * ((C + 1) * |s n|) = δ * |s n| := by
    rw [← mul_assoc, div_mul_cancel₀ _ hC1.ne']
  exact lt_of_le_of_lt (h1.trans_eq h2) hω

/-- Modifying a sequence on events of asymptotically vanishing measure preserves
`IsBigOInProb`. -/
theorem IsBigOInProb.of_tendsto_measure_ne_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hY : IsBigOInProb μ Y r)
    (hne : Filter.Tendsto (fun n ↦ μ.real {ω | X n ω ≠ Y n ω}) Filter.atTop (nhds 0)) :
    IsBigOInProb μ X r := by
  rw [isBigOInProb_iff] at hY ⊢
  intro ε hε
  obtain ⟨M, hM, hMe⟩ := hY (ε / 2) (half_pos hε)
  have hne_ev := hne.eventually (ge_mem_nhds (half_pos hε))
  refine ⟨M, hM, (hMe.and hne_ev).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
  have hsub : {ω | M * |r n| < |X n ω|} ⊆
      {ω | M * |r n| < |Y n ω|} ∪ {ω | X n ω ≠ Y n ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_cases hxy : X n ω = Y n ω
    · left; rwa [← hxy]
    · exact Or.inr hxy
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hn₁ hn₂).trans_eq (add_halves ε))

/-- Modifying a sequence on events of asymptotically vanishing measure preserves
`IsLittleOInProb`. -/
theorem IsLittleOInProb.of_tendsto_measure_ne_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hY : IsLittleOInProb μ Y r)
    (hne : Filter.Tendsto (fun n ↦ μ.real {ω | X n ω ≠ Y n ω}) Filter.atTop (nhds 0)) :
    IsLittleOInProb μ X r := by
  rw [isLittleOInProb_iff] at hY ⊢
  intro δ hδ
  have hsum : Filter.Tendsto
      (fun n ↦ μ.real {ω | δ * |r n| < |Y n ω|} + μ.real {ω | X n ω ≠ Y n ω})
      Filter.atTop (nhds 0) := by simpa only [add_zero] using (hY δ hδ).add hne
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  have hsub : {ω | δ * |r n| < |X n ω|} ⊆
      {ω | δ * |r n| < |Y n ω|} ∪ {ω | X n ω ≠ Y n ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_cases hxy : X n ω = Y n ω
    · left; rwa [← hxy]
    · exact Or.inr hxy
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- Scalar multiplication preserves `IsBigOInProb`. -/
theorem IsBigOInProb.const_mul {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} (c : ℝ) (hX : IsBigOInProb μ X r) :
    IsBigOInProb μ (fun n ω ↦ c * X n ω) r :=
  ProbabilityTheory.IsBigOInProbabilityAt.const_mul c hX

/-- Scalar multiplication preserves `IsLittleOInProb`. -/
theorem IsLittleOInProb.const_mul {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} (c : ℝ) (hX : IsLittleOInProb μ X r) :
    IsLittleOInProb μ (fun n ω ↦ c * X n ω) r :=
  ProbabilityTheory.IsLittleOInProbabilityAt.const_mul c hX

/-- Sum of two $O_{\mathbb{P}}(r_n)$ sequences is $O_{\mathbb{P}}(r_n)$. -/
theorem IsBigOInProb.add {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsBigOInProb μ X r) (hY : IsBigOInProb μ Y r) :
    IsBigOInProb μ (fun n ω ↦ X n ω + Y n ω) r :=
  ProbabilityTheory.IsBigOInProbabilityAt.add hX hY

/-- Difference of two $O_{\mathbb{P}}(r_n)$ sequences is $O_{\mathbb{P}}(r_n)$. -/
theorem IsBigOInProb.sub {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsBigOInProb μ X r) (hY : IsBigOInProb μ Y r) :
    IsBigOInProb μ (fun n ω ↦ X n ω - Y n ω) r :=
  ProbabilityTheory.IsBigOInProbabilityAt.sub hX hY

/-- Sum of two $o_{\mathbb{P}}(r_n)$ sequences is $o_{\mathbb{P}}(r_n)$. -/
theorem IsLittleOInProb.add {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsLittleOInProb μ X r) (hY : IsLittleOInProb μ Y r) :
    IsLittleOInProb μ (fun n ω ↦ X n ω + Y n ω) r :=
  ProbabilityTheory.IsLittleOInProbabilityAt.add hX hY

/-- Difference of two $o_{\mathbb{P}}(r_n)$ sequences is $o_{\mathbb{P}}(r_n)$. -/
theorem IsLittleOInProb.sub {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsLittleOInProb μ X r) (hY : IsLittleOInProb μ Y r) :
    IsLittleOInProb μ (fun n ω ↦ X n ω - Y n ω) r :=
  ProbabilityTheory.IsLittleOInProbabilityAt.sub hX hY

/-- Product of $O_{\mathbb{P}}(r_n)$ and $O_{\mathbb{P}}(s_n)$ is $O_{\mathbb{P}}(r_n s_n)$. -/
theorem IsBigOInProb.mul {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r s : ℕ → ℝ} (hX : IsBigOInProb μ X r) (hY : IsBigOInProb μ Y s) :
    IsBigOInProb μ (fun n ω ↦ X n ω * Y n ω) (fun n ↦ r n * s n) :=
  ProbabilityTheory.IsBigOInProbabilityAt.mul hX hY

/-- Product of $O_{\mathbb{P}}(r_n)$ and $o_{\mathbb{P}}(s_n)$ is $o_{\mathbb{P}}(r_n s_n)$. -/
theorem IsBigOInProb.mul_isLittleOInProb {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r s : ℕ → ℝ} (hX : IsBigOInProb μ X r) (hY : IsLittleOInProb μ Y s) :
    IsLittleOInProb μ (fun n ω ↦ X n ω * Y n ω) (fun n ↦ r n * s n) := by
  simpa only [mul_comm] using ProbabilityTheory.IsLittleOInProbabilityAt.mul_isBigO hY hX

/-- Dividing both random sequence and rate by an eventually nonzero deterministic sequence
preserves `IsBigOInProb`. -/
theorem IsBigOInProb.div_seq {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} (s : ℕ → ℝ) (hX : IsBigOInProb μ X r)
    (hs : ∀ᶠ n in Filter.atTop, s n ≠ 0) :
    IsBigOInProb μ (fun n ω ↦ X n ω / s n) (fun n ↦ r n / s n) := by
  rw [isBigOInProb_iff] at hX ⊢
  intro ε hε; obtain ⟨M, hM, hMe⟩ := hX ε hε
  refine ⟨M, hM, (hMe.and hs).mono fun n ⟨hn, hsn⟩ ↦ (measureReal_mono fun ω hω ↦ ?_).trans hn⟩
  simp only [Set.mem_ofPred_eq, abs_div] at hω ⊢
  rw [← mul_div_assoc] at hω
  exact (div_lt_div_iff_of_pos_right (abs_pos.2 hsn)).1 hω

/-- Dividing both random sequence and rate by an eventually nonzero deterministic sequence
preserves `IsLittleOInProb`. -/
theorem IsLittleOInProb.div_seq {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} (s : ℕ → ℝ) (hX : IsLittleOInProb μ X r)
    (hs : ∀ᶠ n in Filter.atTop, s n ≠ 0) :
    IsLittleOInProb μ (fun n ω ↦ X n ω / s n) (fun n ↦ r n / s n) := by
  rw [isLittleOInProb_iff] at hX ⊢
  intro δ hδ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hs.mono fun n hsn ↦ measureReal_mono fun ω hω ↦ ?_) (hX δ hδ)
  simp only [Set.mem_ofPred_eq, abs_div] at hω ⊢
  rw [← mul_div_assoc] at hω
  exact (div_lt_div_iff_of_pos_right (abs_pos.2 hsn)).1 hω

/-- Finite sums preserve `IsBigOInProb`. -/
theorem isBigOInProb_finset_sum {μ : Measure Ω} [IsFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) {X : ι → ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hX : ∀ i ∈ s, IsBigOInProb μ (X i) r) :
    IsBigOInProb μ (fun n ω ↦ ∑ i ∈ s, X i n ω) r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isBigOInProb_of_bdd zero_le_one (Eventually.of_forall fun _ _ ↦ by simp)
  | @insert a s ha ih =>
    refine ((hX a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))).mono_bound
      (Eventually.of_forall fun n ω ↦ by rw [Finset.sum_insert ha])

/-- Finite sums preserve `IsLittleOInProb`. -/
theorem isLittleOInProb_finset_sum {μ : Measure Ω} [IsFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) {X : ι → ℕ → Ω → ℝ} {r : ℕ → ℝ}
    (hX : ∀ i ∈ s, IsLittleOInProb μ (X i) r) :
    IsLittleOInProb μ (fun n ω ↦ ∑ i ∈ s, X i n ω) r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact isLittleOInProb_of_tendsto_zero μ tendsto_const_nhds
      (Eventually.of_forall fun _ _ ↦ by simp)
  | @insert a s ha ih =>
    refine ((hX a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hX i (Finset.mem_insert_of_mem hi))).mono_bound
      (Eventually.of_forall fun n ω ↦ by rw [Finset.sum_insert ha])

/-- If $X_n = O_{\mathbb{P}}(r_n)$ and $r_n \to 0$, then $X_n = o_{\mathbb{P}}(1)$. -/
theorem IsBigOInProb.isLittleOInProb_of_tendsto_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {r : ℕ → ℝ} (hX : IsBigOInProb μ X r)
    (hr : Filter.Tendsto r Filter.atTop (nhds 0)) : IsLittleOInProb μ X (fun _ ↦ 1) := by
  rw [isBigOInProb_iff] at hX
  rw [isLittleOInProb_iff]
  intro δ hδ; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM, hMe⟩ := hX (ε / 2) (half_pos hε)
  have h_ev : ∀ᶠ n in Filter.atTop, |r n| < δ / M :=
    hr.abs.eventually (gt_mem_nhds (by simpa using div_pos hδ hM))
  refine (hMe.and h_ev).mono fun n ⟨hn, hrn⟩ ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hsub : {ω | δ * |(1 : ℝ)| < |X n ω|} ⊆ {ω | M * |r n| < |X n ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
    have : M * |r n| ≤ δ := by
      calc M * |r n| ≤ M * (δ / M) := mul_le_mul_of_nonneg_left hrn.le hM.le
        _ = δ := mul_div_cancel₀ _ hM.ne'
    exact lt_of_le_of_lt this hω
  exact lt_of_le_of_lt ((measureReal_mono hsub).trans hn) (half_lt_self hε)

/-- If $X_n - C = o_{\mathbb{P}}(1)$ with $C > 0$, then $X_n$ is bounded away from zero in
probability at unit scale. -/
theorem isBoundedAwayFromZeroInProb_of_sub_littleO {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 < C)
    (hX : IsLittleOInProb μ (fun n ω ↦ X n ω - C) (fun _ ↦ 1)) :
    IsBoundedAwayFromZeroInProb μ X (fun _ ↦ 1) := by
  rw [isLittleOInProb_iff] at hX
  intro ε hε
  refine ⟨C / 4, by positivity, ?_⟩
  refine ((hX (C / 2) (half_pos hC)).eventually (ge_mem_nhds hε)).mono fun n hn ↦ ?_
  refine (measureReal_mono fun ω hω ↦ ?_).trans hn
  simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  by_contra hle
  push Not at hle
  rw [abs_le] at hle
  linarith

/-! ### Section 2: Markov and Chebyshev Moment-to-Probability Bridges -/

/-- Markov bridge: if $|X_n(\omega)| \le Y_n(\omega)$ where $Y_n \ge 0$ is integrable with
$\mathbb{E}[Y_n] \le C |r_n|$ eventually, then $X_n = O_{\mathbb{P}}(r_n)$. -/
theorem isBigOInProb_of_nonneg_integral_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {r : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hY_nonneg : ∀ n ω, 0 ≤ Y n ω) (hY_int : ∀ n, Integrable (Y n) μ)
    (hXY : ∀ᶠ n in Filter.atTop, ∀ ω, |X n ω| ≤ Y n ω)
    (hint : ∀ᶠ n in Filter.atTop, ∫ ω, Y n ω ∂μ ≤ C * |r n|) :
    IsBigOInProb μ X r := by
  rw [isBigOInProb_iff]
  intro ε hε
  let M : ℝ := (C + 1) / ε + 1
  have hM : 0 < M := by positivity
  refine ⟨M, hM, (hXY.and hint).mono fun n ⟨hXYn, hintn⟩ ↦ ?_⟩
  by_cases hr0 : r n = 0
  · have hint0 : ∫ ω, Y n ω ∂μ ≤ 0 := by simpa [hr0] using hintn
    have hY0 : Y n =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ hY_nonneg n ω) (hY_int n)).mp
        (le_antisymm hint0 (integral_nonneg (fun ω ↦ hY_nonneg n ω)))
    have hsub : {ω | M * |r n| < |X n ω|} ⊆ {ω | Y n ω ≠ 0} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, hr0, abs_zero, mul_zero] at hω ⊢
      intro hy0; linarith [hXYn ω, abs_nonneg (X n ω)]
    have hmeas0 : μ {ω | Y n ω ≠ 0} = 0 := ae_iff.mp hY0
    have hreal0 : μ.real {ω | M * |r n| < |X n ω|} = 0 := by
      rw [measureReal_def, measure_mono_null hsub hmeas0, ENNReal.toReal_zero]
    rw [hreal0]; exact hε.le
  · have hr_pos : 0 < |r n| := abs_pos.mpr hr0
    have hMr_pos : 0 < M * |r n| := mul_pos hM hr_pos
    have hsub : {ω | M * |r n| < |X n ω|} ⊆ {ω | M * |r n| ≤ Y n ω} :=
      fun ω hω ↦ hω.le.trans (hXYn ω)
    have hmarkov := mul_meas_ge_le_lintegral₀ (hY_int n).aemeasurable.ennreal_ofReal
      (ENNReal.ofReal (M * |r n|))
    have hset : {ω | ENNReal.ofReal (M * |r n|) ≤ ENNReal.ofReal (Y n ω)} =
        {ω | M * |r n| ≤ Y n ω} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ENNReal.ofReal_le_ofReal_iff (hY_nonneg n ω)
    rw [hset, ← ofReal_integral_eq_lintegral_ofReal (hY_int n)
      (Eventually.of_forall (hY_nonneg n))] at hmarkov
    have hle_int : (M * |r n|) * μ.real {ω | M * |r n| ≤ Y n ω} ≤ ∫ ω, Y n ω ∂μ := by
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMr_pos.le,
        ENNReal.toReal_ofReal (integral_nonneg (hY_nonneg n))] at htr
      exact htr
    have hbound : μ.real {ω | M * |r n| ≤ Y n ω} ≤ C / M := by
      rw [le_div_iff₀' hM]
      have h1 : (M * μ.real {ω | M * |r n| ≤ Y n ω}) * |r n| ≤ C * |r n| := by
        linarith [hle_int]
      exact le_of_mul_le_mul_right h1 hr_pos
    have hCM : C / M ≤ ε := by
      rw [div_le_iff₀ hM]
      have h1 : ε * ((C + 1) / ε) = C + 1 := mul_div_cancel₀ _ hε.ne'
      dsimp [M]; linarith
    exact ((measureReal_mono hsub).trans hbound).trans hCM

/-- Chebyshev bridge for sample second moments: if $W_n \in L^2(\mu)$ has mean $1$ and variance
$\mathrm{Var}(W_n) \le C / T_n$ with $T_n > 0$, then $W_n - 1 = O_{\mathbb{P}}(T_n^{-1/2})$. -/
theorem isBigOInProb_sample_second_moment_sub_one {μ : Measure Ω} [IsFiniteMeasure μ]
    {W : ℕ → Ω → ℝ} {T : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C) (hT : ∀ n, 0 < T n)
    (hW_L2 : ∀ n, MemLp (W n) 2 μ) (hW_mean : ∀ n, ∫ ω, W n ω ∂μ = 1)
    (hW_var : ∀ n, ProbabilityTheory.variance (W n) μ ≤ C / (T n : ℝ)) :
    IsBigOInProb μ (fun n ω ↦ W n ω - 1) (fun n ↦ (T n : ℝ) ^ (- (1 / 2 : ℝ))) := by
  rw [isBigOInProb_iff]
  intro ε hε
  let M : ℝ := Real.sqrt (C / ε) + 1
  have hM : 0 < M := by positivity
  refine ⟨M, hM, Eventually.of_forall fun n ↦ ?_⟩
  have hTn_pos : (0 : ℝ) < (T n : ℝ) := by exact_mod_cast hT n
  have hr_pos : 0 < (T n : ℝ) ^ (- (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hTn_pos _
  let c : ℝ := M * |(T n : ℝ) ^ (- (1 / 2 : ℝ))|
  have hc_eq : c = M * (T n : ℝ) ^ (- (1 / 2 : ℝ)) := by dsimp [c]; rw [abs_of_pos hr_pos]
  have hc_pos : 0 < c := by rw [hc_eq]; exact mul_pos hM hr_pos
  have hc_sq : c ^ 2 = M ^ 2 / (T n : ℝ) := by
    rw [hc_eq, mul_pow, ← Real.rpow_natCast ((T n : ℝ) ^ (- (1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hTn_pos.le]
    norm_num; rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hsub : {ω | c < |W n ω - 1|} ⊆ {ω | c ≤ |W n ω - ∫ ω', W n ω' ∂μ|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, hW_mean n] at hω ⊢; exact hω.le
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (hW_L2 n) hc_pos
  have htoReal : μ.real {ω | c ≤ |W n ω - ∫ ω', W n ω' ∂μ|} ≤
      ProbabilityTheory.variance (W n) μ / c ^ 2 := by
    have hnonneg : 0 ≤ ProbabilityTheory.variance (W n) μ / c ^ 2 :=
      div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg c)
    calc μ.real {ω | c ≤ |W n ω - ∫ ω', W n ω' ∂μ|}
        ≤ (ENNReal.ofReal (ProbabilityTheory.variance (W n) μ / c ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = ProbabilityTheory.variance (W n) μ / c ^ 2 := ENNReal.toReal_ofReal hnonneg
  have hM_sq : C / ε ≤ M ^ 2 := by
    have h2 : (Real.sqrt (C / ε)) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [M]; linarith) 2
    rwa [Real.sq_sqrt (div_nonneg hC hε.le)] at h2
  have hdiv_le : ProbabilityTheory.variance (W n) μ / c ^ 2 ≤ ε := by
    calc ProbabilityTheory.variance (W n) μ / c ^ 2
        ≤ (C / (T n : ℝ)) / (M ^ 2 / (T n : ℝ)) := by
          rw [hc_sq]; exact div_le_div_of_nonneg_right (hW_var n) (by positivity)
      _ = C / M ^ 2 := by field_simp [hTn_pos.ne']
      _ ≤ ε := by
          rw [div_le_iff₀ (sq_pos_of_pos hM)]; linarith [(div_le_iff₀ hε).mp hM_sq]
  exact ((measureReal_mono hsub).trans htoReal).trans hdiv_le

/-- Chebyshev $o_{\mathbb{P}}(1)$ bridge: if $W_n \in L^2(\mu)$ has mean $1$ and
$\mathrm{Var}(W_n) \to 0$, then $W_n - 1 = o_{\mathbb{P}}(1)$. -/
theorem isLittleOInProb_of_variance_tendsto_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {W : ℕ → Ω → ℝ} (hW_L2 : ∀ n, MemLp (W n) 2 μ) (hW_mean : ∀ n, ∫ ω, W n ω ∂μ = 1)
    (hW_var : Filter.Tendsto (fun n ↦ ProbabilityTheory.variance (W n) μ) Filter.atTop (nhds 0)) :
    IsLittleOInProb μ (fun n ω ↦ W n ω - 1) (fun _ ↦ 1) := by
  rw [isLittleOInProb_iff]
  intro δ hδ
  have hv : Filter.Tendsto (fun n ↦ ProbabilityTheory.variance (W n) μ / δ ^ 2)
      Filter.atTop (nhds 0) := by simpa using hW_var.div_const (δ ^ 2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hv
  simp only [abs_one, mul_one]
  have hsub : {ω | δ < |W n ω - 1|} ⊆ {ω | δ ≤ |W n ω - ∫ ω', W n ω' ∂μ|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, hW_mean n] at hω ⊢; exact hω.le
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (hW_L2 n) hδ
  have hnonneg : 0 ≤ ProbabilityTheory.variance (W n) μ / δ ^ 2 :=
    div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg δ)
  calc μ.real {ω | δ < |W n ω - 1|}
      ≤ μ.real {ω | δ ≤ |W n ω - ∫ ω', W n ω' ∂μ|} := measureReal_mono hsub
    _ ≤ (ENNReal.ofReal (ProbabilityTheory.variance (W n) μ / δ ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    _ = ProbabilityTheory.variance (W n) μ / δ ^ 2 := ENNReal.toReal_ofReal hnonneg

end StochasticOrder

end Papers.arxiv_2405_07294

end
