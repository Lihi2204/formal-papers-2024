module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.FourierDim
public import Papers.arxiv_2412_12070.AppendixBridge
public import Papers.arxiv_2412_12070.BumpSetup
public import Papers.arxiv_2412_12070.ExpectationTransference
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Rational Point Counting on and Near Missing-Digit Fractals (§1.6, §5.4)

This module formalizes rational point counting on and near missing-digit fractals from Sections 1.5
and 5.4 of Chow–Yu, *Simultaneous and multiplicative Diophantine approximation on missing-digit
fractals* (`arXiv:2412.12070`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Rational counting sets**: `rationalNearSet` ($\mathcal{N}_{\mathcal{K}}(Q, \delta)$) and its
   cardinality `rationalNearCount`, with monotonicity in $\delta$, characterization at $\delta = 0$,
   and finiteness for nonempty subsets of $[0, 1]^k$.
2. **Quantitative counting bounds (§5.4)**: `rationalNearCount_upper_general` (combining dyadic
   decomposition, Ahlfors $\kappa_2$-regularity of `cantorLebesgueMeasure`, and Theorem 3.2
   `dyadic_general_ETP_cube_subset`) and `rationalNearCount_lower_general` (via the annulus bump
   `annulusBump` and `dyadic_general_ETP_cube`).
3. **Theorem 1.17**: `rational_counting_missingDigit`, proving
   $\#\mathcal{N}_{\mathcal{K}}(Q, \delta) \asymp \delta^{k - \dim_{\mathrm{H}}(\mathcal{K})}
   Q^{\dim_{\mathrm{H}}(\mathcal{K}) + 1}$ beyond the Dirichlet threshold
   $\delta \gg Q^{-\eta - 1/k}$ ($\delta < 1$) under the weak Fourier $\ell^1$ dimension condition.
4. **Corollary 1.18**: `counting_rational_points_on_fractal`,
   yielding $\#\mathcal{N}_{\mathcal{K}}(Q, 0) \ll Q^{(1 + 1/k)\dim_{\mathrm{H}}(\mathcal{K}) -
   \eta}$.

For Example 1.19, Theorem 1.20 (`\label{OtherBound}`, §5.5), and
Theorem 1.22 (`\label{thm: Intrinsic App}`, §5.6), see
`Papers/arxiv_2412_12070/IntrinsicApprox.lean`.

## Main declarations

- `Papers.arxiv_2412_12070.rationalNearSet`, `Papers.arxiv_2412_12070.rationalNearCount`,
  `Papers.arxiv_2412_12070.rationalNearSet_zero_iff`,
  `Papers.arxiv_2412_12070.finite_rationalNearSet`,
  `Papers.arxiv_2412_12070.rationalNearCount_mono_delta`.
- `Papers.arxiv_2412_12070.rationalNearCount_upper_general`,
  `Papers.arxiv_2412_12070.rationalNearCount_lower_general`.
- `Papers.arxiv_2412_12070.rational_counting_missingDigit`,
  `Papers.arxiv_2412_12070.counting_rational_points_on_fractal`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 736–788 (§1.6) and
lines 1871–1917 (§5.4):
- Equation line 740: `rationalNearSet`, `rationalNearCount`.
- Theorem 1.17: `rational_counting_missingDigit`.
- Corollary 1.18: `counting_rational_points_on_fractal`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Rational point counting sets $\mathcal{N}_{\mathcal{K}}(Q, \delta)$ -/

/-- Set $\mathcal{N}_{\mathcal{K}}(Q, \delta)$ of rational pairs
$(\mathbf{a}, q) \in \mathbb{Z}^k \times (\mathbb{N} \cap [1, Q])$ with
$\mathrm{dist}_\infty(\mathbf{a}/q, \mathcal{K}) \le \delta / Q$. -/
def rationalNearSet {k : ℕ} (K : Set (Fin k → ℝ)) (Q δ : ℝ) : Set ((Fin k → ℤ) × ℕ) :=
  {p | 1 ≤ p.2 ∧ (p.2 : ℝ) ≤ Q ∧
    Metric.infDist (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) K ≤ δ / Q}

/-- Definitional expansion of `rationalNearSet`. -/
theorem rationalNearSet_def {k : ℕ} (K : Set (Fin k → ℝ)) (Q δ : ℝ) :
    rationalNearSet K Q δ =
      {p | 1 ≤ p.2 ∧ (p.2 : ℝ) ≤ Q ∧
        Metric.infDist (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) K ≤ δ / Q} := by
  rw [rationalNearSet]

/-- Membership characterization for `rationalNearSet`. -/
@[simp, grind =]
theorem mem_rationalNearSet_iff {k : ℕ} {K : Set (Fin k → ℝ)} {Q δ : ℝ}
    {p : (Fin k → ℤ) × ℕ} :
    p ∈ rationalNearSet K Q δ ↔
      1 ≤ p.2 ∧ (p.2 : ℝ) ≤ Q ∧
        Metric.infDist (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) K ≤ δ / Q := by
  rw [rationalNearSet_def]; rfl

/-- Monotonicity of `rationalNearSet` in the proximity parameter $\delta$ when $Q > 0$. -/
theorem rationalNearSet_mono_delta {k : ℕ} (K : Set (Fin k → ℝ)) {Q δ₁ δ₂ : ℝ}
    (hQ : 0 < Q) (hδ : δ₁ ≤ δ₂) :
    rationalNearSet K Q δ₁ ⊆ rationalNearSet K Q δ₂ := by
  intro p hp
  rw [mem_rationalNearSet_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, hp.2.2.trans (div_le_div_of_nonneg_right hδ hQ.le)⟩

/-- At $\delta = 0$, for closed nonempty $K$ and $Q > 0$, `rationalNearSet K Q 0` consists
precisely of rational points $\mathbf{a}/q \in K$ with $1 \le q \le Q$. -/
theorem rationalNearSet_zero_iff {k : ℕ} {K : Set (Fin k → ℝ)} (hK_closed : IsClosed K)
    (hK_ne : K.Nonempty) {Q : ℝ} (_hQ : 0 < Q) {p : (Fin k → ℤ) × ℕ} :
    p ∈ rationalNearSet K Q 0 ↔
      1 ≤ p.2 ∧ (p.2 : ℝ) ≤ Q ∧ (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) ∈ K := by
  rw [mem_rationalNearSet_iff, zero_div]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [hK_closed.mem_iff_infDist_zero hK_ne]
  exact ⟨fun h ↦ le_antisymm h Metric.infDist_nonneg, fun h ↦ h.le⟩

/-- For a nonempty subset $K \subseteq [0, 1]^k$, $Q \ge 1$, and $\delta \ge 0$,
`rationalNearSet K Q δ` is finite. -/
theorem finite_rationalNearSet {k : ℕ} {K : Set (Fin k → ℝ)} (hK_ne : K.Nonempty)
    (hK : K ⊆ Set.Icc (0 : Fin k → ℝ) 1) {Q δ : ℝ} (hQ : 1 ≤ Q) (hδ : 0 ≤ δ) :
    (rationalNearSet K Q δ).Finite := by
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  let B : ℤ := ⌈2 * Q + δ⌉
  let box : Finset ((Fin k → ℤ) × ℕ) :=
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-B) B) ×ˢ Finset.Icc 1 ⌊Q⌋₊
  refine box.finite_toSet.subset fun p hp ↦ ?_
  rw [mem_rationalNearSet_iff] at hp
  have hp2_pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hp.1
  have hinf_lt : Metric.infDist (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) K <
      δ / Q + 1 := by linarith [hp.2.2]
  obtain ⟨z, hzK, hdist⟩ := (Metric.infDist_lt_iff hK_ne).mp hinf_lt
  have hz_cube := hK hzK
  rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun j ↦ ?_, hp.1, Nat.le_floor hp.2.1⟩
  have hj_dist : |(p.1 j : ℝ) / (p.2 : ℝ) - z j| ≤ δ / Q + 1 := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ j).trans hdist.le
  have hz0 : 0 ≤ z j := hz_cube.1 j
  have hz1 : z j ≤ 1 := hz_cube.2 j
  have habs_div : |(p.1 j : ℝ) / (p.2 : ℝ)| ≤ δ / Q + 2 := by
    have hz_abs : |z j| ≤ 1 := abs_le.mpr ⟨by linarith, hz1⟩
    calc |(p.1 j : ℝ) / (p.2 : ℝ)| = |((p.1 j : ℝ) / (p.2 : ℝ) - z j) + z j| := by ring_nf
      _ ≤ |(p.1 j : ℝ) / (p.2 : ℝ) - z j| + |z j| := abs_add_le _ _
      _ ≤ (δ / Q + 1) + 1 := add_le_add hj_dist hz_abs
      _ = δ / Q + 2 := by ring
  have habs_a : |(p.1 j : ℝ)| ≤ 2 * Q + δ := by
    rw [abs_div, abs_of_pos hp2_pos, div_le_iff₀ hp2_pos] at habs_div
    have hmul : (δ / Q + 2) * (p.2 : ℝ) ≤ (δ / Q + 2) * Q :=
      mul_le_mul_of_nonneg_left hp.2.1 (by positivity)
    have hsimp : (δ / Q + 2) * Q = 2 * Q + δ := by field_simp [hQ_pos.ne']; ring
    exact habs_div.trans (hmul.trans_eq hsimp)
  have hB_ge : 2 * Q + δ ≤ (B : ℝ) := Int.le_ceil _
  exact Finset.mem_Icc.mpr ⟨by
    have hle : -(B : ℝ) ≤ (p.1 j : ℝ) := by linarith [(abs_le.mp habs_a).1]
    exact_mod_cast hle, by
    have hle : (p.1 j : ℝ) ≤ (B : ℝ) := by linarith [(abs_le.mp habs_a).2]
    exact_mod_cast hle⟩

/-- Cardinality $\#\mathcal{N}_{\mathcal{K}}(Q, \delta)$ of `rationalNearSet K Q δ`. -/
noncomputable def rationalNearCount {k : ℕ} (K : Set (Fin k → ℝ)) (Q δ : ℝ) : ℕ :=
  (rationalNearSet K Q δ).ncard

/-- Definitional expansion of `rationalNearCount`. -/
theorem rationalNearCount_def {k : ℕ} (K : Set (Fin k → ℝ)) (Q δ : ℝ) :
    rationalNearCount K Q δ = (rationalNearSet K Q δ).ncard := by
  rw [rationalNearCount]

/-- Monotonicity of `rationalNearCount` in $\delta$ for a nonempty subset $K \subseteq [0, 1]^k$
and $Q \ge 1$. -/
theorem rationalNearCount_mono_delta {k : ℕ} {K : Set (Fin k → ℝ)} (hK_ne : K.Nonempty)
    (hK : K ⊆ Set.Icc (0 : Fin k → ℝ) 1) {Q δ₁ δ₂ : ℝ} (hQ : 1 ≤ Q) (hδ₂ : 0 ≤ δ₂)
    (hδ : δ₁ ≤ δ₂) :
    rationalNearCount K Q δ₁ ≤ rationalNearCount K Q δ₂ := by
  rw [rationalNearCount_def, rationalNearCount_def]
  exact Set.ncard_le_ncard (rationalNearSet_mono_delta K (zero_lt_one.trans_le hQ) hδ)
    (finite_rationalNearSet hK_ne hK hQ hδ₂)

/-! ### Auxiliary geometric-series and bump-integral lemmas -/

private lemma geom_sum_two_pow_rpow_le {α : ℝ} (hα : 0 < α) (M : ℕ) :
    (∑ m ∈ Finset.range M, ((2 : ℝ) ^ m) ^ α) ≤
      (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1) * ((2 : ℝ) ^ M) ^ α := by
  have hr_gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα
  have hr_ne1 : (2 : ℝ) ^ α ≠ 1 := hr_gt1.ne'
  have hr_sub_pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr hr_gt1
  have hterm : ∀ m : ℕ, ((2 : ℝ) ^ m) ^ α = ((2 : ℝ) ^ α) ^ m := fun m ↦ by
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two, mul_comm,
      Real.rpow_mul zero_le_two, Real.rpow_natCast]
  simp_rw [hterm]
  rw [geom_sum_eq hr_ne1 M, ← hterm M]
  have h1 : ((2 : ℝ) ^ M) ^ α - 1 ≤ ((2 : ℝ) ^ M) ^ α := by linarith
  have h2 : (((2 : ℝ) ^ M) ^ α - 1) / ((2 : ℝ) ^ α - 1) ≤
      ((2 : ℝ) ^ M) ^ α / ((2 : ℝ) ^ α - 1) := div_le_div_of_nonneg_right h1 hr_sub_pos.le
  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ α := hr_gt1.le
  calc (((2 : ℝ) ^ M) ^ α - 1) / ((2 : ℝ) ^ α - 1)
      ≤ ((2 : ℝ) ^ M) ^ α / ((2 : ℝ) ^ α - 1) := h2
    _ = 1 / ((2 : ℝ) ^ α - 1) * ((2 : ℝ) ^ M) ^ α := by ring
    _ ≤ (2 : ℝ) ^ α / ((2 : ℝ) ^ α - 1) * ((2 : ℝ) ^ M) ^ α := by gcongr

private lemma sum_Ico_pow_le {k : ℕ} (S : Finset ℕ) {N : ℕ} (hS : S ⊆ Finset.Ico N (2 * N)) :
    (∑ n ∈ S, (n : ℝ) ^ k) ≤ (2 : ℝ) ^ k * (N : ℝ) ^ (k + 1) := by
  calc (∑ n ∈ S, (n : ℝ) ^ k)
      ≤ ∑ n ∈ Finset.Ico N (2 * N), (n : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ by positivity
    _ ≤ ∑ _n ∈ Finset.Ico N (2 * N), (2 * (N : ℝ)) ^ k := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn_lt : (n : ℝ) ≤ 2 * (N : ℝ) := by
          exact_mod_cast (Finset.mem_Ico.mp hn).2.le
        exact pow_le_pow_left₀ (Nat.cast_nonneg n) hn_lt k
    _ = (N : ℝ) * (2 * (N : ℝ)) ^ k := by
        rw [Finset.sum_const, Nat.card_Ico, show 2 * N - N = N by omega, nsmul_eq_mul]
    _ = (2 : ℝ) ^ k * (N : ℝ) ^ (k + 1) := by rw [mul_pow, pow_succ']; ring

private lemma cantorLebesgueMeasure_compl_Icc_eq_zero {k b : ℕ} {D : Finset (Fin k → Fin b)} :
    cantorLebesgueMeasure D (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0 := by
  rw [cantorLebesgueMeasure_def]
  exact missingDigitMeasure_compl_Icc_eq_zero (uniformDigitMeasure D)

private lemma cantorLebesgueMeasure_Icc_eq_one {k b : ℕ} {D : Finset (Fin k → Fin b)}
    (hD : D.Nonempty) :
    cantorLebesgueMeasure D (Set.Icc (0 : Fin k → ℝ) 1) = 1 := by
  let _ : IsProbabilityMeasure (cantorLebesgueMeasure D) :=
    isProbabilityMeasure_cantorLebesgueMeasure hD
  exact (prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp
    cantorLebesgueMeasure_compl_Icc_eq_zero

private lemma dimH_missingDigitFractal_toReal {k b : ℕ} (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) :
    (dimH (missingDigitFractal D)).toReal = missingDigitDim b D := by
  rw [dimH_missingDigitFractal hb hD, ENNReal.toReal_ofReal (missingDigitDim_nonneg hb hD)]

private lemma finset_sum_rectBump_ballBump_le_periodized {k : ℕ} {n : ℕ} (hn : 1 ≤ n)
    {d₀ : ℝ} (hd₀ : 0 < d₀) (A : Finset (Fin k → ℤ)) (x : Fin k → ℝ) :
    (∑ a ∈ A, rectBump ballBump (fun _ ↦ d₀) (fun j ↦ x j - (a j : ℝ) / (n : ℝ))) ≤
      periodizedRectBump ballBump 0 n (fun _ ↦ d₀) x := by
  rw [periodizedRectBump_eq_tsum hasCompactSupport_ballBump hn (fun _ ↦ hd₀) 0 x]
  simp only [Pi.zero_apply, add_zero]
  have hsum : Summable (fun a : Fin k → ℤ ↦
      rectBump ballBump (fun _ ↦ d₀) (fun j ↦ x j - (a j : ℝ) / (n : ℝ))) := by
    have heq : (fun a : Fin k → ℤ ↦
        rectBump ballBump (fun _ ↦ d₀) (fun j ↦ x j - (a j : ℝ) / (n : ℝ))) =
        fun a : Fin k → ℤ ↦ ∏ j : Fin k, ballBump ((x j - (a j : ℝ) / (n : ℝ)) / d₀) := by
      ext a; rw [rectBump_def]
    rw [heq]
    have hfin : ∀ j : Fin k, ∃ B : ℤ, ∀ m : ℤ, m ∉ Finset.Icc (-B) B →
        ballBump ((x j - (m : ℝ) / (n : ℝ)) / d₀) = 0 := fun j ↦ by
      let B : ℤ := ⌈(n : ℝ) * (|x j| + 2 * d₀)⌉ + 1
      refine ⟨B, fun m hnot ↦ ballBump_eq_zero_of_le_abs ?_⟩
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [abs_div, abs_of_pos hd₀, le_div_iff₀ hd₀]
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      have hB_ge : (n : ℝ) * (|x j| + 2 * d₀) + 1 ≤ (B : ℝ) := by
        dsimp only [B]; push_cast; linarith [Int.le_ceil ((n : ℝ) * (|x j| + 2 * d₀))]
      have hB_pos : (0 : ℝ) < (B : ℝ) := by
        have hnn : 0 ≤ (n : ℝ) * (|x j| + 2 * d₀) := by positivity
        linarith
      have hm_big : (n : ℝ) * (|x j| + 2 * d₀) < |(m : ℝ)| := by
        rcases hnot with hlt | hgt
        · have h1 : (m : ℝ) ≤ -((B : ℝ)) := by exact_mod_cast (by omega : m ≤ -B)
          have hneg : (m : ℝ) ≤ 0 := by linarith
          rw [abs_of_nonpos hneg]; linarith
        · have h1 : (B : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt.le
          have hpos : 0 ≤ (m : ℝ) := by linarith
          rw [abs_of_nonneg hpos]; linarith
      have htri : |(m : ℝ)| / (n : ℝ) ≤ |x j| + |x j - (m : ℝ) / (n : ℝ)| := by
        have hdiv : |(m : ℝ) / (n : ℝ)| = |(m : ℝ)| / (n : ℝ) := by
          rw [abs_div, abs_of_pos hn_pos]
        rw [← hdiv]
        calc |(m : ℝ) / (n : ℝ)| = |x j - (x j - (m : ℝ) / (n : ℝ))| := by ring_nf
          _ ≤ |x j| + |x j - (m : ℝ) / (n : ℝ)| := abs_sub _ _
      have hlt2 : |x j| + 2 * d₀ < |(m : ℝ)| / (n : ℝ) := by
        rw [lt_div_iff₀' hn_pos]; exact hm_big
      linarith
    choose B hB using hfin
    refine summable_of_ne_finset_zero (s := Fintype.piFinset fun j ↦ Finset.Icc (-B j) (B j))
      fun a ha ↦ ?_
    rw [Fintype.mem_piFinset, not_forall] at ha
    obtain ⟨j₀, hj₀⟩ := ha
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (hB j₀ (a j₀) hj₀)
  exact hsum.sum_le_tsum A fun a _ ↦ by
    rw [rectBump_def]; exact Finset.prod_nonneg fun _ _ ↦ ballBump_nonneg _

private lemma small_denom_rationalNearSet_card_le {k : ℕ} {K : Set (Fin k → ℝ)}
    (hK_ne : K.Nonempty) (hK : K ⊆ Set.Icc (0 : Fin k → ℝ) 1) {Q δ : ℝ} (hQ : 1 ≤ Q)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let small : Set ((Fin k → ℤ) × ℕ) := {p ∈ rationalNearSet K Q δ | p.2 < 4}
    small.Finite ∧ (small.ncard : ℝ) ≤ (11 : ℝ) ^ k * 3 := by
  intro small
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  let box : Finset ((Fin k → ℤ) × ℕ) :=
    (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-5 : ℤ) 5) ×ˢ Finset.Icc 1 3
  have hsub : small ⊆ (box : Set ((Fin k → ℤ) × ℕ)) := by
    intro p ⟨hp, hp4⟩
    rw [mem_rationalNearSet_iff] at hp
    have hp2_pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hp.1
    have hp2_le3 : (p.2 : ℝ) ≤ 3 := by exact_mod_cast (by omega : p.2 ≤ 3)
    have hinf_lt : Metric.infDist (fun j : Fin k ↦ (p.1 j : ℝ) / (p.2 : ℝ)) K <
        δ / Q + 1 / 10 := by linarith [hp.2.2]
    obtain ⟨z, hzK, hdist⟩ := (Metric.infDist_lt_iff hK_ne).mp hinf_lt
    have hz_cube := hK hzK
    rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun j ↦ ?_, hp.1, by omega⟩
    have hj_dist : |(p.1 j : ℝ) / (p.2 : ℝ) - z j| ≤ δ / Q + 1 / 10 := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist _ _ j).trans hdist.le
    have hz0 : 0 ≤ z j := hz_cube.1 j
    have hz1 : z j ≤ 1 := hz_cube.2 j
    have hdiv_lo : -(δ / Q + 1 / 10) ≤ (p.1 j : ℝ) / (p.2 : ℝ) := by
      linarith [(abs_le.mp hj_dist).1]
    have hdiv_hi : (p.1 j : ℝ) / (p.2 : ℝ) ≤ 1 + (δ / Q + 1 / 10) := by
      linarith [(abs_le.mp hj_dist).2]
    have hδp : (δ / Q) * (p.2 : ℝ) ≤ 1 := by
      calc (δ / Q) * (p.2 : ℝ) ≤ (δ / Q) * Q := mul_le_mul_of_nonneg_left hp.2.1 (by positivity)
        _ = δ := div_mul_cancel₀ δ hQ_pos.ne'
        _ ≤ 1 := hδ1
    have hlo_a : -5 ≤ (p.1 j : ℝ) := by
      have h1 := (le_div_iff₀ hp2_pos).mp hdiv_lo
      nlinarith
    have hhi_a : (p.1 j : ℝ) ≤ 5 := by
      have h1 := (div_le_iff₀ hp2_pos).mp hdiv_hi
      nlinarith
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo_a, by exact_mod_cast hhi_a⟩
  refine ⟨box.finite_toSet.subset hsub, ?_⟩
  have hncard : small.ncard ≤ box.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub box.finite_toSet
  have hcard : box.card = 11 ^ k * 3 := by
    dsimp only [box]
    rw [Finset.card_product, Fintype.card_piFinset_const, Int.card_Icc, Nat.card_Icc]
    norm_num
  exact_mod_cast hncard.trans_eq hcard

/-! ### Core quantitative counting bounds (§5.4) -/

/-- **General quantitative upper counting bound (§5.4, lines 1874–1899)**: for $k \ge 1$,
$b \ge 2$, nonempty $\mathcal{D} \subseteq \{0,\dots,b-1\}^k$, and $\varepsilon > 0$, letting
$\mathcal{K} = \mathcal{K}_{b,\mathcal{D}}$, $\mu = \mu_{b,\mathcal{D}}$,
$\kappa = \dim_{\ell^1}(\mu)$, and $\kappa_2 = \dim_{\mathrm{H}}(\mathcal{K})$,
$\#\mathcal{N}_{\mathcal{K}}(Q, \delta) \ll_\varepsilon
\delta^{k - \kappa_2} Q^{\kappa_2 + 1} + \delta^{\kappa - \kappa_2 - \varepsilon}
Q^{\kappa_2 + k - \kappa + 2\varepsilon}$ for all $Q \ge 1$ and $0 < \delta \le 1$. -/
theorem rationalNearCount_upper_general {k b : ℕ} (_hk : 1 ≤ k) (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    let K := missingDigitFractal D
    let μ := cantorLebesgueMeasure D
    let κ := fourierL1Dim μ
    let κ₂ := (dimH K).toReal
    ∃ C > (0 : ℝ), ∀ Q : ℝ, 1 ≤ Q → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (rationalNearCount K Q δ : ℝ) ≤
        C * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1) +
          δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) := by
  classical
  intro K μ κ κ₂
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_cantorLebesgueMeasure hD
  have hK_ne : K.Nonempty := missingDigitFractal_nonempty hD
  have hK_sub : K ⊆ Set.Icc (0 : Fin k → ℝ) 1 := missingDigitFractal_subset_Icc D
  have hκ₂_eq : κ₂ = missingDigitDim b D := dimH_missingDigitFractal_toReal hb hD
  have hκ₂_nn : 0 ≤ κ₂ := hκ₂_eq ▸ missingDigitDim_nonneg hb hD
  have hκ₂_le_k : κ₂ ≤ (k : ℝ) := hκ₂_eq ▸ missingDigitDim_le_dim hb hD
  have hμ_Icc : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [cantorLebesgueMeasure_Icc_eq_one hD]; exact zero_lt_one
  have hκ_le_k : κ ≤ (k : ℝ) := by
    dsimp only [κ]; rw [fourierL1Dim_def]; exact fourierLtDim_le_dim zero_le_one μ hμ_Icc
  obtain ⟨Cetp, hCetp, hetp⟩ := dyadic_general_ETP_cube_subset (k := k)
    contDiff_ballBump hasCompactSupport_ballBump μ cantorLebesgueMeasure_compl_Icc_eq_zero hε
  let Iball : ℝ := ∫ t : ℝ, ballBump t
  have hIball_pos : 0 < Iball := integral_ballBump_pos
  have hα₁ : 0 < κ₂ + 1 := by linarith
  have hα₂ : 0 < κ₂ + (k : ℝ) - κ + 2 * ε := by linarith
  let G₁ : ℝ := (2 : ℝ) ^ (κ₂ + 1) / ((2 : ℝ) ^ (κ₂ + 1) - 1) * (2 : ℝ) ^ (κ₂ + 1)
  let G₂ : ℝ := (2 : ℝ) ^ (κ₂ + (k : ℝ) - κ + 2 * ε) /
    ((2 : ℝ) ^ (κ₂ + (k : ℝ) - κ + 2 * ε) - 1) * (2 : ℝ) ^ (κ₂ + (k : ℝ) - κ + 2 * ε)
  have hG₁_pos : 0 < G₁ := mul_pos
    (div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow one_lt_two hα₁))) (by positivity)
  have hG₂_pos : 0 < G₂ := mul_pos
    (div_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow one_lt_two hα₂))) (by positivity)
  let C₁ : ℝ := (D.card : ℝ) * (2 : ℝ) ^ κ₂ * ((3 : ℝ) ^ k * Iball ^ k)
  let C₂ : ℝ := (D.card : ℝ) * (2 : ℝ) ^ κ₂ * (Cetp * (3 / 2 : ℝ) ^ (κ - ε))
  let Csmall : ℝ := (11 : ℝ) ^ k * 3 * (3 : ℝ) ^ k
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨max (C₁ * G₁ + Csmall) (C₂ * G₂ + Csmall), by positivity, fun Q hQ δ hδ0 hδ1 ↦ ?_⟩
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  have hfin_all : (rationalNearSet K Q δ).Finite :=
    finite_rationalNearSet hK_ne hK_sub hQ hδ0.le
  let M : ℕ := Nat.log 2 ⌊Q⌋₊ + 1
  have hfloorQ_pos : 1 ≤ ⌊Q⌋₊ := Nat.floor_pos.mpr hQ
  have h2M_le : ((2 : ℝ) ^ M) ≤ 2 * Q := by
    have hlog : 2 ^ Nat.log 2 ⌊Q⌋₊ ≤ ⌊Q⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have hnat : 2 ^ M ≤ 2 * ⌊Q⌋₊ := by
      dsimp only [M]; rw [pow_succ, mul_comm]; omega
    calc ((2 : ℝ) ^ M) ≤ (2 * (⌊Q⌋₊ : ℝ)) := by exact_mod_cast hnat
      _ ≤ 2 * Q := mul_le_mul_of_nonneg_left (Nat.floor_le hQ_pos.le) zero_le_two
  have hblock_bound : ∀ m : ℕ, m < M → 3 * δ / (2 * ((2 : ℝ) ^ m)) ≤ 1 / 2 →
      ({p ∈ rationalNearSet K Q δ | 2 ^ m ≤ p.2 ∧ p.2 < 2 * 2 ^ m}.ncard : ℝ) ≤
        C₁ * δ ^ ((k : ℝ) - κ₂) * ((2 : ℝ) ^ m) ^ (κ₂ + 1) +
        C₂ * δ ^ (κ - κ₂ - ε) * ((2 : ℝ) ^ m) ^ (κ₂ + (k : ℝ) - κ + 2 * ε) := by
    intro m hm hd₀_half
    let N : ℕ := 2 ^ m
    have hN1 : 1 ≤ N := Nat.one_le_two_pow
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hNQ : (N : ℝ) ≤ Q := by
      have hm_le : m ≤ Nat.log 2 ⌊Q⌋₊ := by omega
      have hpow : N ≤ 2 ^ Nat.log 2 ⌊Q⌋₊ := Nat.pow_le_pow_right (by omega) hm_le
      have hlog : 2 ^ Nat.log 2 ⌊Q⌋₊ ≤ ⌊Q⌋₊ := Nat.pow_log_le_self 2 (by omega)
      exact (Nat.cast_le.mpr (hpow.trans hlog)).trans (Nat.floor_le hQ_pos.le)
    let r : ℝ := δ / (2 * (N : ℝ))
    let d₀ : ℝ := 3 * δ / (2 * (N : ℝ))
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := by
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      dsimp only [r]; rw [div_le_one (by positivity)]; linarith
    have hd₀_pos : 0 < d₀ := by positivity
    have hd₀_le_half : d₀ ≤ 1 / 2 := by simpa [d₀, N] using hd₀_half
    let blockSet : Set ((Fin k → ℤ) × ℕ) :=
      {p ∈ rationalNearSet K Q δ | N ≤ p.2 ∧ p.2 < 2 * N}
    have hblock_fin : blockSet.Finite := hfin_all.subset fun _ hp ↦ hp.1
    let S : Finset ℕ := (Finset.Ico N (2 * N)).filter fun n ↦ (n : ℝ) ≤ Q
    have hS_sub : S ⊆ Finset.Ico N (2 * N) := Finset.filter_subset _ _
    let fiber (n : ℕ) : Finset (Fin k → ℤ) :=
      (hblock_fin.toFinset.filter fun p ↦ p.2 = n).image Prod.fst
    have hcard_eq : blockSet.ncard = ∑ n ∈ S, (fiber n).card := by
      rw [← hblock_fin.coe_toFinset, Set.ncard_coe_finset]
      have hmaps : ∀ p ∈ hblock_fin.toFinset, p.2 ∈ S := fun p hp ↦ by
        have hp' := hblock_fin.mem_toFinset.mp hp
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr hp'.2, (mem_rationalNearSet_iff.mp hp'.1).2.1⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [fiber]
      refine (Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_).symm
      exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    have hfiber_le : ∀ n ∈ S,
        (D.card : ℝ)⁻¹ * r ^ κ₂ * ((fiber n).card : ℝ) ≤
          cubeIntegral μ (periodizedRectBump ballBump 0 n (fun _ ↦ d₀)) := by
      intro n hn
      have hnIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      have hn1 : 1 ≤ n := by omega
      have hA_mem : ∀ a ∈ fiber n, (a, n) ∈ rationalNearSet K Q δ := fun a ha ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hp_in, hp2⟩ := Finset.mem_filter.mp hp
        have hp_b := (hblock_fin.mem_toFinset.mp hp_in).1
        rwa [← hp2]
      have hK_comp : IsCompact K := isCompact_missingDigitFractal D
      have hcont_term : ∀ a : Fin k → ℤ, Continuous (fun x : Fin k → ℝ ↦
          rectBump ballBump (fun _ ↦ d₀) (fun j ↦ x j - (a j : ℝ) / (n : ℝ))) := fun a ↦ by
        simp_rw [rectBump_def]
        fun_prop
      have hint_term : ∀ a : Fin k → ℤ, Integrable (fun x : Fin k → ℝ ↦
          rectBump ballBump (fun _ ↦ d₀) (fun j ↦ x j - (a j : ℝ) / (n : ℝ))) μ := fun a ↦ by
        refine Integrable.of_bound (hcont_term a).aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ ?_)
        rw [rectBump_def, Real.norm_of_nonneg
          (Finset.prod_nonneg fun _ _ ↦ ballBump_nonneg _)]
        calc ∏ j : Fin k, ballBump ((x j - (a j : ℝ) / (n : ℝ)) / d₀)
            ≤ ∏ _j : Fin k, (1 : ℝ) := Finset.prod_le_prod₀
              (fun _ _ ↦ ballBump_nonneg _) (fun _ _ ↦ ballBump_le_one _)
          _ = 1 := by simp
      have hterm : ∀ a ∈ fiber n,
          (D.card : ℝ)⁻¹ * r ^ κ₂ ≤
            ∫ x, rectBump ballBump (fun _ ↦ d₀) (fun j ↦ x j - (a j : ℝ) / (n : ℝ)) ∂μ := by
        intro a ha
        obtain ⟨z, hzK, hzeq⟩ := hK_comp.exists_infDist_eq_dist hK_ne
          (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ))
        have hdist_az : dist (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) z ≤ δ / (N : ℝ) := by
          have hmem := (mem_rationalNearSet_iff.mp (hA_mem a ha)).2.2
          rw [hzeq] at hmem
          exact hmem.trans (div_le_div_of_nonneg_left hδ0.le hN_pos hNQ)
        have hball_one : ∀ x ∈ K ∩ Metric.ball z r,
            rectBump ballBump (fun _ ↦ d₀) (fun j ↦ x j - (a j : ℝ) / (n : ℝ)) = 1 := by
          intro x hx
          rw [rectBump_def]
          refine Finset.prod_eq_one fun j _ ↦ ballBump_eq_one_of_abs_le ?_
          have htri : dist x (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) ≤ d₀ := by
            calc dist x (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ))
                ≤ dist x z + dist z (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) := dist_triangle _ _ _
              _ = dist x z + dist (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) z := by rw [dist_comm z]
              _ ≤ r + δ / (N : ℝ) := add_le_add (Metric.mem_ball.mp hx.2).le hdist_az
              _ = d₀ := by dsimp only [r, d₀]; ring
          have hj : |x j - (a j : ℝ) / (n : ℝ)| ≤ d₀ := by
            rw [← Real.dist_eq]
            exact (dist_le_pi_dist x (fun i : Fin k ↦ (a i : ℝ) / (n : ℝ)) j).trans htri
          rw [abs_div, abs_of_pos hd₀_pos, div_le_one hd₀_pos]
          exact hj
        have hmeas_set : MeasurableSet (K ∩ Metric.ball z r) :=
          (isClosed_missingDigitFractal D).measurableSet.inter measurableSet_ball
        have hmass := le_cantorLebesgueMeasure_ball hb hD hzK hr0 hr1
        have hreal_lo : (D.card : ℝ)⁻¹ * r ^ κ₂ ≤ μ.real (K ∩ Metric.ball z r) := by
          have hto := ENNReal.toReal_mono (measure_ne_top μ _) hmass
          rw [ENNReal.toReal_ofReal (by positivity), ← hκ₂_eq] at hto
          exact hto
        have hset_eq : μ.real (K ∩ Metric.ball z r) =
            ∫ x in K ∩ Metric.ball z r,
              rectBump ballBump (fun _ ↦ d₀) (fun j ↦ x j - (a j : ℝ) / (n : ℝ)) ∂μ := by
          rw [show μ.real (K ∩ Metric.ball z r) = ∫ _x in K ∩ Metric.ball z r, (1 : ℝ) ∂μ by
            simp [Measure.real]]
          exact setIntegral_congr_fun hmeas_set fun x hx ↦ (hball_one x hx).symm
        exact hreal_lo.trans (hset_eq.trans_le (setIntegral_le_integral (hint_term a)
          (Eventually.of_forall fun x ↦ by
            dsimp only [Pi.zero_apply]
            rw [rectBump_def]
            exact Finset.prod_nonneg fun _ _ ↦ ballBump_nonneg _)))
      have hint_per : Integrable (periodizedRectBump ballBump 0 n (fun _ ↦ d₀)) μ :=
        (memLp_periodizedRectBump continuous_ballBump hasCompactSupport_ballBump hn1
          (fun _ ↦ hd₀_pos) 0 μ).integrable one_le_two
      rw [cubeIntegral_eq_integral cantorLebesgueMeasure_compl_Icc_eq_zero]
      calc (D.card : ℝ)⁻¹ * r ^ κ₂ * ((fiber n).card : ℝ)
          = ∑ _a ∈ fiber n, (D.card : ℝ)⁻¹ * r ^ κ₂ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ fiber n,
              ∫ x, rectBump ballBump (fun _ ↦ d₀) (fun j ↦ x j - (a j : ℝ) / (n : ℝ)) ∂μ :=
            Finset.sum_le_sum hterm
        _ = ∫ x, ∑ a ∈ fiber n,
              rectBump ballBump (fun _ ↦ d₀) (fun j ↦ x j - (a j : ℝ) / (n : ℝ)) ∂μ :=
            (integral_finsetSum (fiber n) fun a _ ↦ hint_term a).symm
        _ ≤ ∫ x, periodizedRectBump ballBump 0 n (fun _ ↦ d₀) x ∂μ :=
            integral_mono (integrable_finsetSum (fiber n) fun a _ ↦ hint_term a) hint_per
              (finset_sum_rectBump_ballBump_le_periodized hn1 hd₀_pos (fiber n))
    have hsum_mu : (D.card : ℝ)⁻¹ * r ^ κ₂ * (blockSet.ncard : ℝ) ≤
        ∑ n ∈ S, cubeIntegral μ (periodizedRectBump ballBump 0 n (fun _ ↦ d₀)) := by
      rw [hcard_eq, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hfiber_le
    have hsum_lam :
        (∑ n ∈ S,
          lebesgueCubeIntegral (periodizedRectBump ballBump (0 : Fin k → ℝ) n
            (fun _ : Fin k ↦ d₀))) ≤ (3 : ℝ) ^ k * Iball ^ k * δ ^ k * (N : ℝ) := by
      have hterm_lam : ∀ n ∈ S,
          lebesgueCubeIntegral (periodizedRectBump ballBump (0 : Fin k → ℝ) n
            (fun _ : Fin k ↦ d₀)) = (n : ℝ) ^ k * d₀ ^ k * Iball ^ k := fun n hn ↦ by
        have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1; omega
        rw [lebesgueCubeIntegral_def,
          lebesgueCubeIntegral_periodizedRectBump continuous_ballBump hasCompactSupport_ballBump
            hn1 (fun _ ↦ hd₀_pos) 0]
        simp [Iball]
      rw [Finset.sum_congr rfl hterm_lam, ← Finset.sum_mul, ← Finset.sum_mul]
      have hpow_le := sum_Ico_pow_le (k := k) S hS_sub
      have hd₀_pow : (2 : ℝ) ^ k * (N : ℝ) ^ (k + 1) * d₀ ^ k = (3 : ℝ) ^ k * δ ^ k * (N : ℝ) := by
        dsimp only [d₀]
        rw [div_pow, mul_pow, mul_pow, pow_succ]
        field_simp [hN_pos.ne']
      calc (∑ n ∈ S, (n : ℝ) ^ k) * d₀ ^ k * Iball ^ k
          ≤ ((2 : ℝ) ^ k * (N : ℝ) ^ (k + 1)) * d₀ ^ k * Iball ^ k := by gcongr
        _ = (3 : ℝ) ^ k * δ ^ k * (N : ℝ) * Iball ^ k := by rw [hd₀_pow]
        _ = (3 : ℝ) ^ k * Iball ^ k * δ ^ k * (N : ℝ) := by ring
    have hetp_bd : |dyadicETPErrorSubset μ ballBump 0 (fun _ ↦ d₀) S| ≤
        Cetp * (N : ℝ) ^ ((k : ℝ) + ε) * d₀ ^ (κ - ε) :=
      hetp N hN1 S hS_sub 0 d₀ hd₀_pos hd₀_le_half
    have hmu_le : ∑ n ∈ S, cubeIntegral μ (periodizedRectBump ballBump 0 n (fun _ ↦ d₀)) ≤
        (3 : ℝ) ^ k * Iball ^ k * δ ^ k * (N : ℝ) +
          Cetp * (N : ℝ) ^ ((k : ℝ) + ε) * d₀ ^ (κ - ε) := by
      have hsplit : ∑ n ∈ S, cubeIntegral μ (periodizedRectBump ballBump 0 n (fun _ ↦ d₀)) =
          (∑ n ∈ S,
            lebesgueCubeIntegral (periodizedRectBump ballBump (0 : Fin k → ℝ) n
              (fun _ : Fin k ↦ d₀))) +
            dyadicETPErrorSubset μ ballBump 0 (fun _ ↦ d₀) S := by
        rw [dyadicETPErrorSubset_def, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hsplit]
      exact add_le_add hsum_lam ((le_abs_self _).trans hetp_bd)
    have hcoeff_pos : 0 < (D.card : ℝ)⁻¹ * r ^ κ₂ := by positivity
    have hcard_le_div : (blockSet.ncard : ℝ) ≤
        ((D.card : ℝ) * r ^ (-κ₂)) *
          ((3 : ℝ) ^ k * Iball ^ k * δ ^ k * (N : ℝ) +
            Cetp * (N : ℝ) ^ ((k : ℝ) + ε) * d₀ ^ (κ - ε)) := by
      have hcomb := hsum_mu.trans hmu_le
      have hinv : ((D.card : ℝ)⁻¹ * r ^ κ₂)⁻¹ = (D.card : ℝ) * r ^ (-κ₂) := by
        rw [mul_inv, inv_inv, Real.rpow_neg hr0.le]
      have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hcoeff_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hcoeff_pos.ne', one_mul, hinv] at hmul
      exact hmul
    have hr_neg : r ^ (-κ₂) = (2 : ℝ) ^ κ₂ * δ ^ (-κ₂) * (N : ℝ) ^ κ₂ := by
      dsimp only [r]
      rw [div_eq_mul_inv, mul_inv, Real.mul_rpow hδ0.le (by positivity),
        Real.mul_rpow (by positivity) (inv_nonneg.mpr hN_pos.le),
        Real.inv_rpow zero_le_two, Real.inv_rpow hN_pos.le, ← Real.rpow_neg zero_le_two,
        ← Real.rpow_neg hN_pos.le, neg_neg]
      ring
    have hd₀_eq : d₀ ^ (κ - ε) = (3 / 2 : ℝ) ^ (κ - ε) * δ ^ (κ - ε) * (N : ℝ) ^ (-(κ - ε)) := by
      have hrew : d₀ = (3 / 2 : ℝ) * (δ * (N : ℝ)⁻¹) := by dsimp only [d₀]; ring
      rw [hrew, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hδ0.le (inv_nonneg.mpr hN_pos.le), Real.inv_rpow hN_pos.le,
        ← Real.rpow_neg hN_pos.le, mul_assoc]
    have hterm1 : (D.card : ℝ) * r ^ (-κ₂) * ((3 : ℝ) ^ k * Iball ^ k * δ ^ k * (N : ℝ)) =
        C₁ * δ ^ ((k : ℝ) - κ₂) * (N : ℝ) ^ (κ₂ + 1) := by
      rw [hr_neg]
      have hδe : δ ^ (-κ₂) * δ ^ k = δ ^ ((k : ℝ) - κ₂) := by
        rw [← Real.rpow_natCast δ k, ← Real.rpow_add hδ0]; congr 1; ring
      have hNe : (N : ℝ) ^ κ₂ * (N : ℝ) = (N : ℝ) ^ (κ₂ + 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_add hN_pos]
      dsimp only [C₁]
      calc (D.card : ℝ) * ((2 : ℝ) ^ κ₂ * δ ^ (-κ₂) * (N : ℝ) ^ κ₂) *
              ((3 : ℝ) ^ k * Iball ^ k * δ ^ k * (N : ℝ))
          = (D.card : ℝ) * (2 : ℝ) ^ κ₂ * ((3 : ℝ) ^ k * Iball ^ k) *
              (δ ^ (-κ₂) * δ ^ k) * ((N : ℝ) ^ κ₂ * (N : ℝ)) := by ring
        _ = (D.card : ℝ) * (2 : ℝ) ^ κ₂ * ((3 : ℝ) ^ k * Iball ^ k) *
              δ ^ ((k : ℝ) - κ₂) * (N : ℝ) ^ (κ₂ + 1) := by rw [hδe, hNe]
    have hterm2 : (D.card : ℝ) * r ^ (-κ₂) * (Cetp * (N : ℝ) ^ ((k : ℝ) + ε) * d₀ ^ (κ - ε)) =
        C₂ * δ ^ (κ - κ₂ - ε) * (N : ℝ) ^ (κ₂ + (k : ℝ) - κ + 2 * ε) := by
      rw [hr_neg, hd₀_eq]
      have hδe : δ ^ (-κ₂) * δ ^ (κ - ε) = δ ^ (κ - κ₂ - ε) := by
        rw [← Real.rpow_add hδ0]; congr 1; ring
      have hNe : (N : ℝ) ^ κ₂ * (N : ℝ) ^ ((k : ℝ) + ε) * (N : ℝ) ^ (-(κ - ε)) =
          (N : ℝ) ^ (κ₂ + (k : ℝ) - κ + 2 * ε) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
      dsimp only [C₂]
      calc (D.card : ℝ) * ((2 : ℝ) ^ κ₂ * δ ^ (-κ₂) * (N : ℝ) ^ κ₂) *
              (Cetp * (N : ℝ) ^ ((k : ℝ) + ε) *
                ((3 / 2 : ℝ) ^ (κ - ε) * δ ^ (κ - ε) * (N : ℝ) ^ (-(κ - ε))))
          = (D.card : ℝ) * (2 : ℝ) ^ κ₂ * (Cetp * (3 / 2 : ℝ) ^ (κ - ε)) *
              (δ ^ (-κ₂) * δ ^ (κ - ε)) *
              ((N : ℝ) ^ κ₂ * (N : ℝ) ^ ((k : ℝ) + ε) * (N : ℝ) ^ (-(κ - ε))) := by ring
        _ = (D.card : ℝ) * (2 : ℝ) ^ κ₂ * (Cetp * (3 / 2 : ℝ) ^ (κ - ε)) *
              δ ^ (κ - κ₂ - ε) * (N : ℝ) ^ (κ₂ + (k : ℝ) - κ + 2 * ε) := by rw [hδe, hNe]
    have hN_cast : (N : ℝ) = (2 : ℝ) ^ m := by simp [N]
    rw [mul_add, hterm1, hterm2, hN_cast] at hcard_le_div
    simpa only [blockSet, N] using hcard_le_div
  have hsum_geom : ∀ s : Finset ℕ, s ⊆ Finset.range M →
      (∀ m ∈ s, 3 * δ / (2 * ((2 : ℝ) ^ m)) ≤ 1 / 2) →
      (∑ m ∈ s, ({p ∈ rationalNearSet K Q δ | 2 ^ m ≤ p.2 ∧ p.2 < 2 * 2 ^ m}.ncard : ℝ)) ≤
        C₁ * G₁ * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) +
        C₂ * G₂ * (δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) := by
    intro s hs hd_ok
    have h1 : (∑ m ∈ s,
          ({p ∈ rationalNearSet K Q δ | 2 ^ m ≤ p.2 ∧ p.2 < 2 * 2 ^ m}.ncard : ℝ)) ≤
        C₁ * δ ^ ((k : ℝ) - κ₂) * (∑ m ∈ Finset.range M, ((2 : ℝ) ^ m) ^ (κ₂ + 1)) +
        C₂ * δ ^ (κ - κ₂ - ε) *
          (∑ m ∈ Finset.range M, ((2 : ℝ) ^ m) ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) := by
      calc ∑ m ∈ s, ({p ∈ rationalNearSet K Q δ | 2 ^ m ≤ p.2 ∧ p.2 < 2 * 2 ^ m}.ncard : ℝ)
          ≤ ∑ m ∈ s, (C₁ * δ ^ ((k : ℝ) - κ₂) * ((2 : ℝ) ^ m) ^ (κ₂ + 1) +
              C₂ * δ ^ (κ - κ₂ - ε) * ((2 : ℝ) ^ m) ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) :=
            Finset.sum_le_sum fun m hm ↦
              hblock_bound m (Finset.mem_range.mp (hs hm)) (hd_ok m hm)
        _ = C₁ * δ ^ ((k : ℝ) - κ₂) * (∑ m ∈ s, ((2 : ℝ) ^ m) ^ (κ₂ + 1)) +
            C₂ * δ ^ (κ - κ₂ - ε) *
              (∑ m ∈ s, ((2 : ℝ) ^ m) ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ C₁ * δ ^ ((k : ℝ) - κ₂) * (∑ m ∈ Finset.range M, ((2 : ℝ) ^ m) ^ (κ₂ + 1)) +
            C₂ * δ ^ (κ - κ₂ - ε) *
              (∑ m ∈ Finset.range M, ((2 : ℝ) ^ m) ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by positivity)
                (by positivity))
              (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ by positivity)
                (by positivity))
    have hg1 : (∑ m ∈ Finset.range M, ((2 : ℝ) ^ m) ^ (κ₂ + 1)) ≤ G₁ * Q ^ (κ₂ + 1) := by
      calc (∑ m ∈ Finset.range M, ((2 : ℝ) ^ m) ^ (κ₂ + 1))
          ≤ (2 : ℝ) ^ (κ₂ + 1) / ((2 : ℝ) ^ (κ₂ + 1) - 1) * ((2 : ℝ) ^ M) ^ (κ₂ + 1) :=
            geom_sum_two_pow_rpow_le hα₁ M
        _ ≤ (2 : ℝ) ^ (κ₂ + 1) / ((2 : ℝ) ^ (κ₂ + 1) - 1) * (2 * Q) ^ (κ₂ + 1) := by
            have hden : 0 < (2 : ℝ) ^ (κ₂ + 1) - 1 :=
              sub_pos.mpr (Real.one_lt_rpow one_lt_two hα₁)
            gcongr
        _ = G₁ * Q ^ (κ₂ + 1) := by
            rw [Real.mul_rpow zero_le_two hQ_pos.le]; dsimp only [G₁]; ring
    have hg2 : (∑ m ∈ Finset.range M, ((2 : ℝ) ^ m) ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) ≤
        G₂ * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε) := by
      calc (∑ m ∈ Finset.range M, ((2 : ℝ) ^ m) ^ (κ₂ + (k : ℝ) - κ + 2 * ε))
          ≤ (2 : ℝ) ^ (κ₂ + (k : ℝ) - κ + 2 * ε) / ((2 : ℝ) ^ (κ₂ + (k : ℝ) - κ + 2 * ε) - 1) *
              ((2 : ℝ) ^ M) ^ (κ₂ + (k : ℝ) - κ + 2 * ε) :=
            geom_sum_two_pow_rpow_le hα₂ M
        _ ≤ (2 : ℝ) ^ (κ₂ + (k : ℝ) - κ + 2 * ε) / ((2 : ℝ) ^ (κ₂ + (k : ℝ) - κ + 2 * ε) - 1) *
              (2 * Q) ^ (κ₂ + (k : ℝ) - κ + 2 * ε) := by
            have hden : 0 < (2 : ℝ) ^ (κ₂ + (k : ℝ) - κ + 2 * ε) - 1 :=
              sub_pos.mpr (Real.one_lt_rpow one_lt_two hα₂)
            gcongr
        _ = G₂ * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε) := by
            rw [Real.mul_rpow zero_le_two hQ_pos.le]; dsimp only [G₂]; ring
    calc _ ≤ C₁ * δ ^ ((k : ℝ) - κ₂) * (G₁ * Q ^ (κ₂ + 1)) +
              C₂ * δ ^ (κ - κ₂ - ε) * (G₂ * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) :=
            h1.trans (add_le_add (mul_le_mul_of_nonneg_left hg1 (by positivity))
              (mul_le_mul_of_nonneg_left hg2 (by positivity)))
      _ = C₁ * G₁ * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) +
            C₂ * G₂ * (δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) := by ring
  have hncard_biUnion : ∀ (s : Finset ℕ) (T : Set ((Fin k → ℤ) × ℕ)),
      T ⊆ ⋃ m ∈ s, {p ∈ rationalNearSet K Q δ | 2 ^ m ≤ p.2 ∧ p.2 < 2 * 2 ^ m} →
      (T.ncard : ℝ) ≤ ∑ m ∈ s,
        ({p ∈ rationalNearSet K Q δ | 2 ^ m ≤ p.2 ∧ p.2 < 2 * 2 ^ m}.ncard : ℝ) := by
    have hsum_u : ∀ s : Finset ℕ,
        (⋃ m ∈ s, {p ∈ rationalNearSet K Q δ | 2 ^ m ≤ p.2 ∧ p.2 < 2 * 2 ^ m}).ncard ≤
          ∑ m ∈ s, {p ∈ rationalNearSet K Q δ | 2 ^ m ≤ p.2 ∧ p.2 < 2 * 2 ^ m}.ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have heq : (⋃ m ∈ insert a s,
                {p ∈ rationalNearSet K Q δ | 2 ^ m ≤ p.2 ∧ p.2 < 2 * 2 ^ m}) =
              {p ∈ rationalNearSet K Q δ | 2 ^ a ≤ p.2 ∧ p.2 < 2 * 2 ^ a} ∪
                ⋃ m ∈ s, {p ∈ rationalNearSet K Q δ | 2 ^ m ≤ p.2 ∧ p.2 < 2 * 2 ^ m} := by
            ext p; simp
          rw [heq]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    intro s T hT
    have hfin_u : (⋃ m ∈ s, {p ∈ rationalNearSet K Q δ | 2 ^ m ≤ p.2 ∧ p.2 < 2 * 2 ^ m}).Finite :=
      s.finite_toSet.biUnion fun m _ ↦ hfin_all.subset fun _ hp ↦ hp.1
    exact_mod_cast (Set.ncard_le_ncard hT hfin_u).trans (hsum_u s)
  by_cases hδ_small : δ ≤ 1 / 3
  · have hcov : rationalNearSet K Q δ ⊆
        ⋃ m ∈ Finset.range M, {p ∈ rationalNearSet K Q δ | 2 ^ m ≤ p.2 ∧ p.2 < 2 * 2 ^ m} := by
      intro p hp
      have hp1 := (mem_rationalNearSet_iff.mp hp).1
      have hpQ : p.2 ≤ ⌊Q⌋₊ := Nat.le_floor (mem_rationalNearSet_iff.mp hp).2.1
      let m := Nat.log 2 p.2
      have hm_lo : 2 ^ m ≤ p.2 := Nat.pow_log_le_self 2 (by omega)
      have hm_hi : p.2 < 2 * 2 ^ m := by
        have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) p.2
        simpa [m, pow_succ, mul_comm] using h
      have hm_lt : m < M := by have := Nat.log_mono_right (b := 2) hpQ; omega
      exact Set.mem_biUnion (Finset.mem_range.mpr hm_lt) ⟨hp, hm_lo, hm_hi⟩
    have hcount_le := (hncard_biUnion (Finset.range M) (rationalNearSet K Q δ) hcov).trans
      (hsum_geom (Finset.range M) Finset.Subset.rfl fun m _ ↦ by
        have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
        rw [div_le_iff₀ (by positivity)]; linarith)
    rw [rationalNearCount_def]
    calc ((rationalNearSet K Q δ).ncard : ℝ)
        ≤ C₁ * G₁ * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) +
            C₂ * G₂ * (δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) := hcount_le
      _ ≤ max (C₁ * G₁ + Csmall) (C₂ * G₂ + Csmall) *
            (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1) +
              δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) := by
          rw [mul_add]
          exact add_le_add
            (mul_le_mul_of_nonneg_right
              ((le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _)) (by positivity))
            (mul_le_mul_of_nonneg_right
              ((le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)) (by positivity))
  · push Not at hδ_small
    let small : Set ((Fin k → ℤ) × ℕ) := {p ∈ rationalNearSet K Q δ | p.2 < 4}
    let big : Set ((Fin k → ℤ) × ℕ) := {p ∈ rationalNearSet K Q δ | 4 ≤ p.2}
    have hsmall_bd := small_denom_rationalNearSet_card_le hK_ne hK_sub hQ hδ0.le hδ1
    have hbig_fin : big.Finite := hfin_all.subset fun _ hp ↦ hp.1
    have hunion : rationalNearSet K Q δ ⊆ small ∪ big := fun p hp ↦ by
      by_cases h4 : p.2 < 4
      · exact Or.inl ⟨hp, h4⟩
      · exact Or.inr ⟨hp, by omega⟩
    have hncard_split : (rationalNearCount K Q δ : ℝ) ≤ (small.ncard : ℝ) + (big.ncard : ℝ) := by
      rw [rationalNearCount_def]
      exact_mod_cast (Set.ncard_le_ncard hunion (hsmall_bd.1.union hbig_fin)).trans
        (Set.ncard_union_le small big)
    let sBig : Finset ℕ := (Finset.range M).filter (2 ≤ ·)
    have hcov_big : big ⊆
        ⋃ m ∈ sBig, {p ∈ rationalNearSet K Q δ | 2 ^ m ≤ p.2 ∧ p.2 < 2 * 2 ^ m} := by
      intro p ⟨hp, hp4⟩
      have hpQ : p.2 ≤ ⌊Q⌋₊ := Nat.le_floor (mem_rationalNearSet_iff.mp hp).2.1
      let m := Nat.log 2 p.2
      have hm_lo : 2 ^ m ≤ p.2 := Nat.pow_log_le_self 2 (by omega)
      have hm_hi : p.2 < 2 * 2 ^ m := by
        have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) p.2
        simpa [m, pow_succ, mul_comm] using h
      have hm_ge2 : 2 ≤ m := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 2 ≤ p.2)
      have hm_lt : m < M := by have := Nat.log_mono_right (b := 2) hpQ; omega
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm_ge2⟩)
        ⟨hp, hm_lo, hm_hi⟩
    have hbig_le : (big.ncard : ℝ) ≤
        C₁ * G₁ * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) +
        C₂ * G₂ * (δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) :=
      (hncard_biUnion sBig big hcov_big).trans
        (hsum_geom sBig (Finset.filter_subset _ _) fun m hm ↦ by
          have hm2 : 2 ≤ m := (Finset.mem_filter.mp hm).2
          have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
            calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
              _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hm2
          rw [div_le_iff₀ (by positivity)]; linarith)
    have hsmall_term : (small.ncard : ℝ) ≤ Csmall * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := by
      have hδ_pow : ((3 : ℝ) ^ k)⁻¹ ≤ δ ^ ((k : ℝ) - κ₂) := by
        calc ((3 : ℝ) ^ k)⁻¹ = (1 / 3 : ℝ) ^ (k : ℝ) := by
              rw [one_div, Real.inv_rpow (by positivity), Real.rpow_natCast]
          _ ≤ (1 / 3 : ℝ) ^ ((k : ℝ) - κ₂) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (by linarith)
          _ ≤ δ ^ ((k : ℝ) - κ₂) :=
              Real.rpow_le_rpow (by positivity) hδ_small.le (sub_nonneg.mpr hκ₂_le_k)
      have hQ_pow : (1 : ℝ) ≤ Q ^ (κ₂ + 1) := Real.one_le_rpow hQ hα₁.le
      have h1_le : (1 : ℝ) ≤ (3 : ℝ) ^ k * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := by
        calc (1 : ℝ) = (3 : ℝ) ^ k * (((3 : ℝ) ^ k)⁻¹ * 1) := by field_simp
          _ ≤ (3 : ℝ) ^ k * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := by gcongr
      calc (small.ncard : ℝ) ≤ (11 : ℝ) ^ k * 3 := hsmall_bd.2
        _ = (11 : ℝ) ^ k * 3 * 1 := (mul_one _).symm
        _ ≤ (11 : ℝ) ^ k * 3 * ((3 : ℝ) ^ k * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1))) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = Csmall * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := by dsimp only [Csmall]; ring
    calc (rationalNearCount K Q δ : ℝ) ≤ (small.ncard : ℝ) + (big.ncard : ℝ) := hncard_split
      _ ≤ (C₁ * G₁ + Csmall) * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) +
            C₂ * G₂ * (δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) := by linarith
      _ ≤ max (C₁ * G₁ + Csmall) (C₂ * G₂ + Csmall) *
            (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1) +
              δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) := by
          rw [mul_add]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_right
              ((le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)) (by positivity))

private lemma periodizedRectBump_annulus_le_indicator_sum {k : ℕ} {η₀ : ℝ} (hη0 : 0 < η₀)
    (hη1 : η₀ < 1 / 4) {n : ℕ} (hn : 1 ≤ n) {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hnd : (n : ℝ) * d₀ ≤ 1 / 2) {Q δ : ℝ} (hnQ : (n : ℝ) ≤ Q)
    (hdQ : d₀ ≤ δ / Q) {K : Set (Fin k → ℝ)} {A : Finset (Fin k → ℤ)}
    (hA_all : ∀ a : Fin k → ℤ, (a, n) ∈ rationalNearSet K Q δ → a ∈ A)
    {x : Fin k → ℝ} (hxK : x ∈ K) :
    periodizedRectBump (annulusBump η₀ hη0 hη1) 0 n (fun _ ↦ d₀) x ≤
      ∑ a ∈ A, (Metric.closedBall (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) d₀).indicator
        (fun _ ↦ (1 : ℝ)) x := by
  by_cases hpos : periodizedRectBump (annulusBump η₀ hη0 hη1) 0 n (fun _ ↦ d₀) x = 0
  · rw [hpos]
    exact Finset.sum_nonneg fun a _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  · have hle1 : periodizedRectBump (annulusBump η₀ hη0 hη1) 0 n (fun _ ↦ d₀) x ≤ 1 :=
      periodizedRectBump_annulusBump_le_one hη0 hη1 0 hn (fun _ ↦ hd₀) (fun _ ↦ hnd) x
    have hcoord : ∀ j : Fin k, ∃ a : ℤ,
        annulusBump η₀ hη0 hη1 ((x j - (a : ℝ) / (n : ℝ)) / d₀) ≠ 0 := by
      intro j
      by_contra hall
      push Not at hall
      apply hpos
      rw [periodizedRectBump_def]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [periodized1D_def]
      simp only [Pi.zero_apply, add_zero, hall, tsum_zero]
    choose a ha using hcoord
    have hdist_xa : dist x (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) ≤ d₀ := by
      refine (dist_pi_le_iff hd₀.le).mpr fun j ↦ ?_
      rw [Real.dist_eq]
      have harg_lt : |(x j - (a j : ℝ) / (n : ℝ)) / d₀| < 1 := by
        by_contra hge
        push Not at hge
        exact ha j (annulusBump_eq_zero_of_abs_le_or_ge hη0 hη1
          (Or.inr (by linarith : 1 - η₀ / 2 ≤ |(x j - (a j : ℝ) / (n : ℝ)) / d₀|)))
      rw [abs_div, abs_of_pos hd₀, div_lt_one hd₀] at harg_lt
      exact harg_lt.le
    have ha_mem : (a, n) ∈ rationalNearSet K Q δ := by
      rw [mem_rationalNearSet_iff]
      refine ⟨hn, hnQ, ?_⟩
      have hinf := Metric.infDist_le_dist_of_mem (x := fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) hxK
      rw [dist_comm] at hinf
      exact hinf.trans (hdist_xa.trans hdQ)
    have haA : a ∈ A := hA_all a ha_mem
    have hind : (Metric.closedBall (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) d₀).indicator
        (fun _ ↦ (1 : ℝ)) x = 1 :=
      Set.indicator_of_mem (Metric.mem_closedBall.mpr hdist_xa) _
    calc periodizedRectBump (annulusBump η₀ hη0 hη1) 0 n (fun _ ↦ d₀) x
        ≤ 1 := hle1
      _ = (Metric.closedBall (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) d₀).indicator
            (fun _ ↦ (1 : ℝ)) x := hind.symm
      _ ≤ ∑ a' ∈ A, (Metric.closedBall (fun j : Fin k ↦ (a' j : ℝ) / (n : ℝ)) d₀).indicator
            (fun _ ↦ (1 : ℝ)) x :=
          Finset.single_le_sum
            (f := fun a' : Fin k → ℤ ↦
              (Metric.closedBall (fun j : Fin k ↦ (a' j : ℝ) / (n : ℝ)) d₀).indicator
                (fun _ ↦ (1 : ℝ)) x)
            (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) haA

/-- **General quantitative lower counting bound (§5.4, lines 1903–1916)**: under the weak Fourier
$\ell^1$ dimension assumption $\dim_{\ell^1}(\mu_{b,\mathcal{D}}) > k - \frac{k}{k+1}$, there
exists $\eta > 0$ such that for every $c > 0$ there exist $Q_0 \ge 1$ and $c_{\mathrm{lo}} > 0$
satisfying $\#\mathcal{N}_{\mathcal{K}}(Q, \delta) \ge
c_{\mathrm{lo}} \delta^{k - \kappa_2} Q^{\kappa_2 + 1}$ whenever $Q \ge Q_0$ and
$c Q^{-\eta - 1/k} \le \delta \le 1$. -/
theorem rationalNearCount_lower_general {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD : D.Nonempty)
    (hweak : (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < fourierL1Dim (cantorLebesgueMeasure D)) :
    let K := missingDigitFractal D
    let κ₂ := (dimH K).toReal
    ∃ η > (0 : ℝ), ∀ c > (0 : ℝ), ∃ Q₀ ≥ (1 : ℝ), ∃ c_lo > (0 : ℝ),
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ δ : ℝ, c * Q ^ (-η - 1 / (k : ℝ)) ≤ δ → δ ≤ 1 →
        c_lo * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) ≤ (rationalNearCount K Q δ : ℝ) := by
  classical
  intro K κ₂
  let μ := cantorLebesgueMeasure D
  let κ := fourierL1Dim μ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_cantorLebesgueMeasure hD
  have hK_ne : K.Nonempty := missingDigitFractal_nonempty hD
  have hK_sub : K ⊆ Set.Icc (0 : Fin k → ℝ) 1 := missingDigitFractal_subset_Icc D
  have hκ₂_eq : κ₂ = missingDigitDim b D := dimH_missingDigitFractal_toReal hb hD
  have hκ₂_nn : 0 ≤ κ₂ := hκ₂_eq ▸ missingDigitDim_nonneg hb hD
  have hμ_Icc : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [cantorLebesgueMeasure_Icc_eq_one hD]; exact zero_lt_one
  have hκ_le_k : κ ≤ (k : ℝ) := by
    dsimp only [κ]; rw [fourierL1Dim_def]; exact fourierLtDim_le_dim zero_le_one μ hμ_Icc
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hΔ_pos : 0 < 1 - ((k : ℝ) - κ) * (((k : ℝ) + 1) / (k : ℝ)) := by
    have hlt : (k : ℝ) - κ < (k : ℝ) / ((k : ℝ) + 1) := by linarith
    have hmul : ((k : ℝ) - κ) * (((k : ℝ) + 1) / (k : ℝ)) <
        ((k : ℝ) / ((k : ℝ) + 1)) * (((k : ℝ) + 1) / (k : ℝ)) :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    have h1 : ((k : ℝ) / ((k : ℝ) + 1)) * (((k : ℝ) + 1) / (k : ℝ)) = 1 := by
      field_simp [hk_pos.ne']
    linarith
  let Δ : ℝ := 1 - ((k : ℝ) - κ) * (((k : ℝ) + 1) / (k : ℝ))
  let η : ℝ := min 1 (Δ / (4 * ((k : ℝ) + 1)))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hΔ_pos (by positivity))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  let ε : ℝ := Δ / (4 * (4 + 1 / (k : ℝ)))
  have hε_pos : 0 < ε := div_pos hΔ_pos (by positivity)
  let σ : ℝ := 1 - ((k : ℝ) - κ + ε) * (1 + 1 / (k : ℝ) + η) - ε
  have hσ_pos : 0 < σ := by
    have h1 : ((k : ℝ) - κ) * η ≤ Δ / 4 := by
      have hη_le : η ≤ Δ / (4 * ((k : ℝ) + 1)) := min_le_right _ _
      have hkk : (k : ℝ) - κ ≤ (k : ℝ) + 1 := by
        have hκ_nn : 0 ≤ κ := by
          dsimp only [κ]; rw [fourierL1Dim_def]
          exact fourierLtDim_nonneg zero_le_one μ hμ_Icc
        linarith
      calc ((k : ℝ) - κ) * η ≤ ((k : ℝ) + 1) * (Δ / (4 * ((k : ℝ) + 1))) :=
            mul_le_mul hkk hη_le hη_pos.le (by positivity)
        _ = Δ / 4 := by field_simp
    have h2 : ε * (1 + 1 / (k : ℝ) + η) + ε ≤ Δ / 4 := by
      have hle : 1 + 1 / (k : ℝ) + η + 1 ≤ 4 + 1 / (k : ℝ) := by linarith
      calc ε * (1 + 1 / (k : ℝ) + η) + ε
          = ε * (1 + 1 / (k : ℝ) + η + 1) := by ring
        _ ≤ ε * (4 + 1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hle hε_pos.le
        _ = Δ / 4 := by dsimp only [ε]; field_simp
    have hexpand : σ = Δ - ((k : ℝ) - κ) * η - (ε * (1 + 1 / (k : ℝ) + η) + ε) := by
      dsimp only [σ, Δ]; field_simp [hk_pos.ne']; ring
    linarith
  let w := annulusBump (1 / 8 : ℝ) (by norm_num) (by norm_num)
  have hw_smooth : ContDiff ℝ ∞ w := contDiff_annulusBump _ _ _
  have hw_supp : HasCompactSupport w := hasCompactSupport_annulusBump _ _ _
  have hIw_lo : (1 / 2 : ℝ) ≤ ∫ t : ℝ, w t := by
    have := le_integral_annulusBump (η := 1 / 8) (by norm_num) (by norm_num)
    linarith
  obtain ⟨Cetp, hCetp, hetp⟩ := dyadic_general_ETP_cube (k := k)
    hw_smooth hw_supp 0 μ cantorLebesgueMeasure_compl_Icc_eq_zero hε_pos
  refine ⟨η, hη_pos, fun c hc ↦ ?_⟩
  let Cmain : ℝ := (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ k * (1 / 2 : ℝ) ^ k
  let c₀ : ℝ := min c 1
  let Cerr : ℝ := Cetp * (1 / 4 : ℝ) ^ (κ - ε) * c₀ ^ (-((k : ℝ) - κ + ε))
  have hCmain_pos : 0 < Cmain := by positivity
  have hc₀_pos : 0 < c₀ := lt_min hc zero_lt_one
  have hc₀_le : c₀ ≤ c := min_le_left _ _
  have hCerr_tend : Filter.Tendsto (fun Q : ℝ ↦ Cerr * Q ^ (-σ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hσ_pos).const_mul Cerr
  obtain ⟨Q₁, hQ₁⟩ := ((tendsto_order.mp hCerr_tend).2 (Cmain / 2)
    (half_pos hCmain_pos)).exists_forall_of_atTop
  let Q₀ : ℝ := max 4 Q₁
  let c_lo : ℝ := (Cmain / 2) / ((4 : ℝ) ^ k * (D.card : ℝ) * (1 / 4 : ℝ) ^ κ₂)
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  refine ⟨Q₀, le_trans (by norm_num) (le_max_left 4 Q₁), c_lo, by positivity,
    fun Q hQ δ hδ_lo hδ_hi ↦ ?_⟩
  have hQ4 : 4 ≤ Q := (le_max_left 4 Q₁).trans hQ
  have hQ1 : 1 ≤ Q := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  let N : ℕ := ⌊Q / 2⌋₊
  have hN_ge2 : 2 ≤ N := Nat.le_floor (by linarith)
  have hN1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ Q / 2 := Nat.floor_le (by positivity)
  have hN_ge : Q / 4 ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Q / 2)
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let d₀ : ℝ := δ / (4 * Q)
  have hd₀_pos : 0 < d₀ := by positivity
  have hd₀_half : d₀ ≤ 1 / 2 := by
    dsimp only [d₀]; rw [div_le_iff₀ (by positivity)]; linarith
  have hnd_half : ∀ n ∈ Finset.Ico N (2 * N), (n : ℝ) * d₀ ≤ 1 / 2 := fun n hn ↦ by
    have hn_le : (n : ℝ) ≤ Q := by
      have : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
      linarith
    dsimp only [d₀]
    calc (n : ℝ) * (δ / (4 * Q)) ≤ Q * (1 / (4 * Q)) := by gcongr
      _ = 1 / 4 := by field_simp [hQ_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hlam_lo : Cmain * δ ^ k * Q ≤
      ∑ n ∈ Finset.Ico N (2 * N),
        lebesgueCubeIntegral (periodizedRectBump w (0 : Fin k → ℝ) n (fun _ : Fin k ↦ d₀)) := by
    have hterm : ∀ n ∈ Finset.Ico N (2 * N),
        (1 / 16 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * δ ^ k ≤
          lebesgueCubeIntegral (periodizedRectBump w (0 : Fin k → ℝ) n (fun _ : Fin k ↦ d₀)) :=
      fun n hn ↦ by
      have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
      have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      rw [lebesgueCubeIntegral_def,
        lebesgueCubeIntegral_periodizedRectBump hw_smooth.continuous hw_supp hn1
          (fun _ ↦ hd₀_pos) 0]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hnd_lo : (1 / 16 : ℝ) * δ ≤ (n : ℝ) * d₀ := by
        dsimp only [d₀]
        have h1 : Q / 4 ≤ (n : ℝ) := hN_ge.trans hnN
        calc (1 / 16 : ℝ) * δ = (Q / 4) * (δ / (4 * Q)) := by field_simp [hQ_pos.ne']; ring
          _ ≤ (n : ℝ) * (δ / (4 * Q)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      calc (1 / 16 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * δ ^ k
          = ((1 / 16 : ℝ) * δ) ^ k * (1 / 2 : ℝ) ^ k := by rw [mul_pow]; ring
        _ ≤ ((n : ℝ) * d₀) ^ k * (∫ t : ℝ, w t) ^ k := by gcongr
        _ = (n : ℝ) ^ k * d₀ ^ k * (∫ t : ℝ, w t) ^ k := by rw [mul_pow]
    calc Cmain * δ ^ k * Q
        = (Q / 4) * ((1 / 16 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * δ ^ k) := by dsimp only [Cmain]; ring
      _ ≤ (N : ℝ) * ((1 / 16 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * δ ^ k) := by gcongr
      _ = ∑ _n ∈ Finset.Ico N (2 * N), ((1 / 16 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * δ ^ k) := by
          rw [Finset.sum_const, Nat.card_Ico, show 2 * N - N = N by omega, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Ico N (2 * N),
            lebesgueCubeIntegral (periodizedRectBump w (0 : Fin k → ℝ) n (fun _ : Fin k ↦ d₀)) :=
          Finset.sum_le_sum hterm
  have herr_hi : |dyadicETPError μ w 0 (fun _ ↦ d₀) N| ≤ (Cmain / 2) * δ ^ k * Q := by
    have hetp_bd := hetp N hN1 d₀ hd₀_pos hd₀_half
    have hNQ_le : (N : ℝ) ≤ Q := by linarith
    have hN_pow : (N : ℝ) ^ ((k : ℝ) + ε) ≤ Q ^ ((k : ℝ) + ε) :=
      Real.rpow_le_rpow hN_pos.le hNQ_le (by positivity)
    have hd₀_pow : d₀ ^ (κ - ε) = (1 / 4 : ℝ) ^ (κ - ε) * δ ^ (κ - ε) * Q ^ (-(κ - ε)) := by
      have hrew : d₀ = (1 / 4 : ℝ) * (δ * Q⁻¹) := by dsimp only [d₀]; ring
      rw [hrew, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow hδ0.le (inv_nonneg.mpr hQ_pos.le), Real.inv_rpow hQ_pos.le,
        ← Real.rpow_neg hQ_pos.le, mul_assoc]
    have hδ_neg : δ ^ (-((k : ℝ) - κ + ε)) ≤
        c₀ ^ (-((k : ℝ) - κ + ε)) * Q ^ (((k : ℝ) - κ + ε) * (η + 1 / (k : ℝ))) := by
      have hδ_c₀ : c₀ * Q ^ (-η - 1 / (k : ℝ)) ≤ δ :=
        (mul_le_mul_of_nonneg_right hc₀_le (by positivity)).trans hδ_lo
      calc δ ^ (-((k : ℝ) - κ + ε))
          ≤ (c₀ * Q ^ (-η - 1 / (k : ℝ))) ^ (-((k : ℝ) - κ + ε)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hδ_c₀ (by linarith)
        _ = c₀ ^ (-((k : ℝ) - κ + ε)) * Q ^ (((k : ℝ) - κ + ε) * (η + 1 / (k : ℝ))) := by
            rw [Real.mul_rpow hc₀_pos.le (by positivity), ← Real.rpow_mul hQ_pos.le]
            congr 2; ring
    have hQ_neg : Cerr * Q ^ (-σ) ≤ Cmain / 2 := (hQ₁ Q ((le_max_right 4 Q₁).trans hQ)).le
    have hfactor : Cetp * Q ^ ((k : ℝ) + ε) * ((1 / 4 : ℝ) ^ (κ - ε) * δ ^ (κ - ε) *
          Q ^ (-(κ - ε))) =
        (Cetp * (1 / 4 : ℝ) ^ (κ - ε) * δ ^ (-((k : ℝ) - κ + ε)) *
          Q ^ ((k : ℝ) - κ + 2 * ε - 1)) * (δ ^ k * Q) := by
      have hδ_split : δ ^ (-((k : ℝ) - κ + ε)) * δ ^ k = δ ^ (κ - ε) := by
        rw [← Real.rpow_natCast δ k, ← Real.rpow_add hδ0]; congr 1; ring
      have hQ_split : Q ^ ((k : ℝ) - κ + 2 * ε - 1) * Q =
          Q ^ ((k : ℝ) + ε) * Q ^ (-(κ - ε)) := by
        conv_lhs => rhs; rw [← Real.rpow_one Q]
        rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]; congr 1; ring
      calc Cetp * Q ^ ((k : ℝ) + ε) * ((1 / 4 : ℝ) ^ (κ - ε) * δ ^ (κ - ε) * Q ^ (-(κ - ε)))
          = Cetp * (1 / 4 : ℝ) ^ (κ - ε) * δ ^ (κ - ε) *
              (Q ^ ((k : ℝ) + ε) * Q ^ (-(κ - ε))) := by ring
        _ = Cetp * (1 / 4 : ℝ) ^ (κ - ε) * (δ ^ (-((k : ℝ) - κ + ε)) * δ ^ k) *
              (Q ^ ((k : ℝ) - κ + 2 * ε - 1) * Q) := by rw [hδ_split, hQ_split]
        _ = (Cetp * (1 / 4 : ℝ) ^ (κ - ε) * δ ^ (-((k : ℝ) - κ + ε)) *
              Q ^ ((k : ℝ) - κ + 2 * ε - 1)) * (δ ^ k * Q) := by ring
    have hQ_comb : Q ^ (((k : ℝ) - κ + ε) * (η + 1 / (k : ℝ))) *
        Q ^ ((k : ℝ) - κ + 2 * ε - 1) = Q ^ (-σ) := by
      rw [← Real.rpow_add hQ_pos]; congr 1; dsimp only [σ]; ring
    calc |dyadicETPError μ w 0 (fun _ ↦ d₀) N|
        ≤ Cetp * (N : ℝ) ^ ((k : ℝ) + ε) * d₀ ^ (κ - ε) := hetp_bd
      _ ≤ Cetp * Q ^ ((k : ℝ) + ε) * d₀ ^ (κ - ε) := by gcongr
      _ = (Cetp * (1 / 4 : ℝ) ^ (κ - ε) * δ ^ (-((k : ℝ) - κ + ε)) *
            Q ^ ((k : ℝ) - κ + 2 * ε - 1)) * (δ ^ k * Q) := by rw [hd₀_pow, hfactor]
      _ ≤ (Cetp * (1 / 4 : ℝ) ^ (κ - ε) *
            (c₀ ^ (-((k : ℝ) - κ + ε)) * Q ^ (((k : ℝ) - κ + ε) * (η + 1 / (k : ℝ)))) *
            Q ^ ((k : ℝ) - κ + 2 * ε - 1)) * (δ ^ k * Q) := by gcongr
      _ = (Cerr * Q ^ (-σ)) * (δ ^ k * Q) := by
          rw [show Cetp * (1 / 4 : ℝ) ^ (κ - ε) *
              (c₀ ^ (-((k : ℝ) - κ + ε)) * Q ^ (((k : ℝ) - κ + ε) * (η + 1 / (k : ℝ)))) *
              Q ^ ((k : ℝ) - κ + 2 * ε - 1) =
              Cerr * (Q ^ (((k : ℝ) - κ + ε) * (η + 1 / (k : ℝ))) *
                Q ^ ((k : ℝ) - κ + 2 * ε - 1)) by dsimp only [Cerr]; ring, hQ_comb]
      _ ≤ (Cmain / 2) * (δ ^ k * Q) := mul_le_mul_of_nonneg_right hQ_neg (by positivity)
      _ = (Cmain / 2) * δ ^ k * Q := by ring
  have hsum_mu_lo : (Cmain / 2) * δ ^ k * Q ≤
      ∑ n ∈ Finset.Ico N (2 * N), cubeIntegral μ (periodizedRectBump w 0 n (fun _ ↦ d₀)) := by
    have hdiff :
        (∑ n ∈ Finset.Ico N (2 * N), cubeIntegral μ (periodizedRectBump w 0 n (fun _ ↦ d₀))) =
        (∑ n ∈ Finset.Ico N (2 * N),
          lebesgueCubeIntegral (periodizedRectBump w (0 : Fin k → ℝ) n (fun _ : Fin k ↦ d₀))) +
          dyadicETPError μ w 0 (fun _ ↦ d₀) N := by
      rw [dyadicETPError_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hdiff]
    have hneg := neg_abs_le (dyadicETPError μ w 0 (fun _ ↦ d₀) N)
    linarith
  have hfin_all : (rationalNearSet K Q δ).Finite :=
    finite_rationalNearSet hK_ne hK_sub hQ1 hδ0.le
  let allFin : Finset ((Fin k → ℤ) × ℕ) := hfin_all.toFinset
  let fiber (n : ℕ) : Finset (Fin k → ℤ) := (allFin.filter fun p ↦ p.2 = n).image Prod.fst
  have hfiber_sum_le : (∑ n ∈ Finset.Ico N (2 * N), (fiber n).card) ≤ rationalNearCount K Q δ := by
    rw [rationalNearCount_def, ← hfin_all.coe_toFinset, Set.ncard_coe_finset]
    let subFin : Finset ((Fin k → ℤ) × ℕ) := allFin.filter fun p ↦ p.2 ∈ Finset.Ico N (2 * N)
    have hmaps : ∀ p ∈ subFin, p.2 ∈ Finset.Ico N (2 * N) := fun _ hp ↦ (Finset.mem_filter.mp hp).2
    have hcard_eq : subFin.card = ∑ n ∈ Finset.Ico N (2 * N), (fiber n).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hfilt_eq : subFin.filter (fun p ↦ p.2 = n) = allFin.filter (fun p ↦ p.2 = n) := by
        ext p; simp only [subFin, Finset.mem_filter]; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
          fun h ↦ ⟨⟨h.1, h.2.symm ▸ hn⟩, h.2⟩⟩
      rw [hfilt_eq]
      dsimp only [fiber]
      refine (Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_).symm
      exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    rw [← hcard_eq]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hmu_term_up : ∀ n ∈ Finset.Ico N (2 * N),
      cubeIntegral μ (periodizedRectBump w 0 n (fun _ ↦ d₀)) ≤
        (4 : ℝ) ^ k * (D.card : ℝ) * d₀ ^ κ₂ * ((fiber n).card : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.mp hn).1; omega
    have hnQ : (n : ℝ) ≤ Q := by
      have : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
      linarith
    have hdQ : d₀ ≤ δ / Q := by dsimp only [d₀]; gcongr; linarith
    have hA_all : ∀ a : Fin k → ℤ, (a, n) ∈ rationalNearSet K Q δ → a ∈ fiber n := fun a ha ↦ by
      refine Finset.mem_image.mpr ⟨(a, n), Finset.mem_filter.mpr
        ⟨hfin_all.mem_toFinset.mpr ha, rfl⟩, rfl⟩
    have hμ_suppK : μ Kᶜ = 0 := by
      dsimp only [μ, K]
      rw [← support_cantorLebesgueMeasure hD]
      exact Measure.measure_compl_support
    have hae : ∀ᵐ x ∂μ,
        periodizedRectBump w 0 n (fun _ ↦ d₀) x ≤
          ∑ a ∈ fiber n,
            (Metric.closedBall (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) d₀).indicator
              (fun _ ↦ (1 : ℝ)) x := by
      filter_upwards [ae_iff.mpr hμ_suppK] with x hx
      have hxK : x ∈ K := by simpa using hx
      exact periodizedRectBump_annulus_le_indicator_sum (by norm_num) (by norm_num) hn1 hd₀_pos
        (hnd_half n hn) hnQ hdQ hA_all hxK
    have hint_per : Integrable (periodizedRectBump w 0 n (fun _ ↦ d₀)) μ :=
      (memLp_periodizedRectBump hw_smooth.continuous hw_supp hn1 (fun _ ↦ hd₀_pos) 0 μ).integrable
        one_le_two
    have hint_ind : ∀ a : Fin k → ℤ,
        Integrable ((Metric.closedBall (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) d₀).indicator
          (fun _ ↦ (1 : ℝ))) μ := fun a ↦
      (integrable_const (1 : ℝ)).indicator measurableSet_closedBall
    rw [cubeIntegral_eq_integral cantorLebesgueMeasure_compl_Icc_eq_zero]
    calc ∫ x, periodizedRectBump w 0 n (fun _ ↦ d₀) x ∂μ
        ≤ ∫ x, (∑ a ∈ fiber n,
            (Metric.closedBall (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) d₀).indicator
              (fun _ ↦ (1 : ℝ)) x) ∂μ :=
          integral_mono_ae hint_per (integrable_finsetSum _ fun a _ ↦ hint_ind a) hae
      _ = ∑ a ∈ fiber n, ∫ x,
            (Metric.closedBall (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) d₀).indicator
              (fun _ ↦ (1 : ℝ)) x ∂μ :=
          integral_finsetSum _ fun a _ ↦ hint_ind a
      _ = ∑ a ∈ fiber n, μ.real (Metric.closedBall (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) d₀) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [integral_indicator measurableSet_closedBall]
          simp [Measure.real]
      _ ≤ ∑ _a ∈ fiber n, ((4 : ℝ) ^ k * (D.card : ℝ) * d₀ ^ κ₂) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hball := cantorLebesgueMeasure_closedBall_le hb hD
            (fun j : Fin k ↦ (a j : ℝ) / (n : ℝ)) hd₀_pos (by linarith)
          have hto := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hball
          rw [ENNReal.toReal_ofReal (by positivity), ← hκ₂_eq] at hto
          exact hto
      _ = (4 : ℝ) ^ k * (D.card : ℝ) * d₀ ^ κ₂ * ((fiber n).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum_mu_up :
      (∑ n ∈ Finset.Ico N (2 * N), cubeIntegral μ (periodizedRectBump w 0 n (fun _ ↦ d₀))) ≤
        (4 : ℝ) ^ k * (D.card : ℝ) * d₀ ^ κ₂ * (rationalNearCount K Q δ : ℝ) := by
    calc ∑ n ∈ Finset.Ico N (2 * N), cubeIntegral μ (periodizedRectBump w 0 n (fun _ ↦ d₀))
        ≤ ∑ n ∈ Finset.Ico N (2 * N),
            (4 : ℝ) ^ k * (D.card : ℝ) * d₀ ^ κ₂ * ((fiber n).card : ℝ) :=
          Finset.sum_le_sum hmu_term_up
      _ = (4 : ℝ) ^ k * (D.card : ℝ) * d₀ ^ κ₂ *
            ∑ n ∈ Finset.Ico N (2 * N), ((fiber n).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 : ℝ) ^ k * (D.card : ℝ) * d₀ ^ κ₂ * (rationalNearCount K Q δ : ℝ) := by
          gcongr
          exact_mod_cast hfiber_sum_le
  have hcomb := hsum_mu_lo.trans hsum_mu_up
  have hd₀_κ₂ : d₀ ^ κ₂ = (1 / 4 : ℝ) ^ κ₂ * δ ^ κ₂ * Q ^ (-κ₂) := by
    have hrew : d₀ = (1 / 4 : ℝ) * (δ * Q⁻¹) := by dsimp only [d₀]; ring
    rw [hrew, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hδ0.le (inv_nonneg.mpr hQ_pos.le), Real.inv_rpow hQ_pos.le,
      ← Real.rpow_neg hQ_pos.le, mul_assoc]
  have hden_pos : 0 < (4 : ℝ) ^ k * (D.card : ℝ) * d₀ ^ κ₂ := by positivity
  have hdiv : ((Cmain / 2) * δ ^ k * Q) / ((4 : ℝ) ^ k * (D.card : ℝ) * d₀ ^ κ₂) ≤
      (rationalNearCount K Q δ : ℝ) := (div_le_iff₀' hden_pos).mpr hcomb
  have hlhs_eq : ((Cmain / 2) * δ ^ k * Q) / ((4 : ℝ) ^ k * (D.card : ℝ) * d₀ ^ κ₂) =
      c_lo * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := by
    rw [hd₀_κ₂]
    have hδe : δ ^ k / δ ^ κ₂ = δ ^ ((k : ℝ) - κ₂) := by
      rw [← Real.rpow_natCast δ k, ← Real.rpow_sub hδ0]
    have hQe : Q / Q ^ (-κ₂) = Q ^ (κ₂ + 1) := by
      conv_lhs => lhs; rw [← Real.rpow_one Q]
      rw [← Real.rpow_sub hQ_pos]; congr 1; ring
    dsimp only [c_lo]
    calc ((Cmain / 2) * δ ^ k * Q) /
            ((4 : ℝ) ^ k * (D.card : ℝ) * ((1 / 4 : ℝ) ^ κ₂ * δ ^ κ₂ * Q ^ (-κ₂)))
        = ((Cmain / 2) / ((4 : ℝ) ^ k * (D.card : ℝ) * (1 / 4 : ℝ) ^ κ₂)) *
            ((δ ^ k / δ ^ κ₂) * (Q / Q ^ (-κ₂))) := by ring
      _ = ((Cmain / 2) / ((4 : ℝ) ^ k * (D.card : ℝ) * (1 / 4 : ℝ) ^ κ₂)) *
            (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := by rw [hδe, hQe]
  rwa [hlhs_eq] at hdiv

/-! ### Theorem 1.17 & Corollary 1.18 -/

/-- **Theorem 1.17**: for $k \ge 1$, $b \ge 2$, and a proper
missing-digit fractal $\mathcal{K} = \mathcal{K}_{b,\mathcal{D}}$ ($1 \le \#\mathcal{D} < b^k$)
whose Cantor–Lebesgue measure $\mu = \mu_{b,\mathcal{D}}$ satisfies
$\dim_{\ell^1}(\mu) > k - \frac{k}{k+1}$, there exists $\eta > 0$ such that for every $c > 0$,
$\#\mathcal{N}_{\mathcal{K}}(Q, \delta) \asymp \delta^{k - \dim_{\mathrm{H}}(\mathcal{K})}
Q^{\dim_{\mathrm{H}}(\mathcal{K}) + 1}$ for all sufficiently large $Q$ and all
$c Q^{-\eta - 1/k} \le \delta < 1$. -/
theorem rational_counting_missingDigit {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD_proper : 1 ≤ D.card ∧ D.card < b ^ k)
    (hweak : (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < fourierL1Dim (cantorLebesgueMeasure D)) :
    let K := missingDigitFractal D
    let κ₂ := (dimH K).toReal
    ∃ η > (0 : ℝ), ∀ c > (0 : ℝ), ∃ Q₀ ≥ (1 : ℝ), ∃ c_lo > (0 : ℝ), ∃ C_hi > (0 : ℝ),
      ∀ Q : ℝ, Q₀ ≤ Q → ∀ δ : ℝ, c * Q ^ (-η - 1 / (k : ℝ)) ≤ δ → δ < 1 →
        c_lo * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) ≤ (rationalNearCount K Q δ : ℝ) ∧
        (rationalNearCount K Q δ : ℝ) ≤ C_hi * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := by
  intro K κ₂
  have hD : D.Nonempty := Finset.card_pos.mp hD_proper.1
  let μ := cantorLebesgueMeasure D
  let κ := fourierL1Dim μ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_cantorLebesgueMeasure hD
  have hμ_Icc : 0 < μ (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [cantorLebesgueMeasure_Icc_eq_one hD]; exact zero_lt_one
  have hκ_le_k : κ ≤ (k : ℝ) := by
    dsimp only [κ]; rw [fourierL1Dim_def]; exact fourierLtDim_le_dim zero_le_one μ hμ_Icc
  have hκ_nn : 0 ≤ κ := by
    dsimp only [κ]; rw [fourierL1Dim_def]; exact fourierLtDim_nonneg zero_le_one μ hμ_Icc
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨η_lo, hη_lo, hlow⟩ := rationalNearCount_lower_general hk hb hD hweak
  have hΔ_pos : 0 < 1 - ((k : ℝ) - κ) * (((k : ℝ) + 1) / (k : ℝ)) := by
    have hlt : (k : ℝ) - κ < (k : ℝ) / ((k : ℝ) + 1) := by linarith
    have hmul := mul_lt_mul_of_pos_right hlt (by positivity : 0 < ((k : ℝ) + 1) / (k : ℝ))
    have h1 : ((k : ℝ) / ((k : ℝ) + 1)) * (((k : ℝ) + 1) / (k : ℝ)) = 1 := by
      field_simp [hk_pos.ne']
    linarith
  let Δ : ℝ := 1 - ((k : ℝ) - κ) * (((k : ℝ) + 1) / (k : ℝ))
  let η : ℝ := min η_lo (min 1 (Δ / (4 * ((k : ℝ) + 1))))
  have hη_pos : 0 < η := lt_min hη_lo (lt_min zero_lt_one (div_pos hΔ_pos (by positivity)))
  have hη_le_lo : η ≤ η_lo := min_le_left _ _
  have hη_le1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  let ε : ℝ := Δ / (4 * (4 + 1 / (k : ℝ)))
  have hε_pos : 0 < ε := div_pos hΔ_pos (by positivity)
  let σ : ℝ := 1 - ((k : ℝ) - κ + ε) * (1 + 1 / (k : ℝ) + η) - ε
  have hσ_pos : 0 < σ := by
    have h1 : ((k : ℝ) - κ) * η ≤ Δ / 4 := by
      have hη_le : η ≤ Δ / (4 * ((k : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hkk : (k : ℝ) - κ ≤ (k : ℝ) + 1 := by linarith
      calc ((k : ℝ) - κ) * η ≤ ((k : ℝ) + 1) * (Δ / (4 * ((k : ℝ) + 1))) :=
            mul_le_mul hkk hη_le hη_pos.le (by positivity)
        _ = Δ / 4 := by field_simp
    have h2 : ε * (1 + 1 / (k : ℝ) + η) + ε ≤ Δ / 4 := by
      have hle : 1 + 1 / (k : ℝ) + η + 1 ≤ 4 + 1 / (k : ℝ) := by linarith
      calc ε * (1 + 1 / (k : ℝ) + η) + ε = ε * (1 + 1 / (k : ℝ) + η + 1) := by ring
        _ ≤ ε * (4 + 1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hle hε_pos.le
        _ = Δ / 4 := by dsimp only [ε]; field_simp
    have hexpand : σ = Δ - ((k : ℝ) - κ) * η - (ε * (1 + 1 / (k : ℝ) + η) + ε) := by
      dsimp only [σ, Δ]; field_simp [hk_pos.ne']; ring
    linarith
  obtain ⟨C_up, hC_up, hup⟩ := rationalNearCount_upper_general hk hb hD hε_pos
  refine ⟨η, hη_pos, fun c hc ↦ ?_⟩
  obtain ⟨Q₁, hQ₁_ge1, c_lo, hc_lo, hlow_c⟩ := hlow c hc
  let c₀ : ℝ := min c 1
  have hc₀_pos : 0 < c₀ := lt_min hc zero_lt_one
  let C_hi : ℝ := C_up * (1 + c₀ ^ (-((k : ℝ) - κ + ε)))
  refine ⟨Q₁, hQ₁_ge1, c_lo, hc_lo, C_hi, by positivity, fun Q hQ δ hδ_lo hδ_hi ↦ ?_⟩
  have hQ1 : 1 ≤ Q := hQ₁_ge1.trans hQ
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ1
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ_lo' : c * Q ^ (-η_lo - 1 / (k : ℝ)) ≤ δ := by
    have hpow : Q ^ (-η_lo - 1 / (k : ℝ)) ≤ Q ^ (-η - 1 / (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
    exact (mul_le_mul_of_nonneg_left hpow hc.le).trans hδ_lo
  refine ⟨hlow_c Q hQ δ hδ_lo' hδ_hi.le, ?_⟩
  have hup_bd := hup Q hQ1 δ hδ0 hδ_hi.le
  have hratio_le : δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε) ≤
      c₀ ^ (-((k : ℝ) - κ + ε)) * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := by
    have hδ_c₀ : c₀ * Q ^ (-η - 1 / (k : ℝ)) ≤ δ :=
      (mul_le_mul_of_nonneg_right (min_le_left c 1) (by positivity)).trans hδ_lo
    have hδ_neg : δ ^ (-((k : ℝ) - κ + ε)) ≤
        c₀ ^ (-((k : ℝ) - κ + ε)) * Q ^ (((k : ℝ) - κ + ε) * (η + 1 / (k : ℝ))) := by
      calc δ ^ (-((k : ℝ) - κ + ε))
          ≤ (c₀ * Q ^ (-η - 1 / (k : ℝ))) ^ (-((k : ℝ) - κ + ε)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hδ_c₀ (by linarith)
        _ = c₀ ^ (-((k : ℝ) - κ + ε)) * Q ^ (((k : ℝ) - κ + ε) * (η + 1 / (k : ℝ))) := by
            rw [Real.mul_rpow hc₀_pos.le (by positivity), ← Real.rpow_mul hQ_pos.le]
            congr 2; ring
    have hQ_neg : Q ^ (((k : ℝ) - κ + ε) * (η + 1 / (k : ℝ))) *
        Q ^ ((k : ℝ) - κ + 2 * ε - 1) ≤ 1 := by
      rw [← Real.rpow_add hQ_pos]
      have hexp : ((k : ℝ) - κ + ε) * (η + 1 / (k : ℝ)) + ((k : ℝ) - κ + 2 * ε - 1) = -σ := by
        dsimp only [σ]; ring
      rw [hexp]
      exact Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)
    have hrew : δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε) =
        (δ ^ (-((k : ℝ) - κ + ε)) * Q ^ ((k : ℝ) - κ + 2 * ε - 1)) *
          (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := by
      have h1 : δ ^ (-((k : ℝ) - κ + ε)) * δ ^ ((k : ℝ) - κ₂) = δ ^ (κ - κ₂ - ε) := by
        rw [← Real.rpow_add hδ0]; congr 1; ring
      have h2 : Q ^ ((k : ℝ) - κ + 2 * ε - 1) * Q ^ (κ₂ + 1) =
          Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε) := by
        rw [← Real.rpow_add hQ_pos]; congr 1; ring
      calc δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε)
          = (δ ^ (-((k : ℝ) - κ + ε)) * δ ^ ((k : ℝ) - κ₂)) *
              (Q ^ ((k : ℝ) - κ + 2 * ε - 1) * Q ^ (κ₂ + 1)) := by rw [h1, h2]
        _ = (δ ^ (-((k : ℝ) - κ + ε)) * Q ^ ((k : ℝ) - κ + 2 * ε - 1)) *
              (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc δ ^ (-((k : ℝ) - κ + ε)) * Q ^ ((k : ℝ) - κ + 2 * ε - 1)
        ≤ (c₀ ^ (-((k : ℝ) - κ + ε)) * Q ^ (((k : ℝ) - κ + ε) * (η + 1 / (k : ℝ)))) *
            Q ^ ((k : ℝ) - κ + 2 * ε - 1) := by gcongr
      _ = c₀ ^ (-((k : ℝ) - κ + ε)) *
            (Q ^ (((k : ℝ) - κ + ε) * (η + 1 / (k : ℝ))) *
              Q ^ ((k : ℝ) - κ + 2 * ε - 1)) := by ring
      _ ≤ c₀ ^ (-((k : ℝ) - κ + ε)) * 1 :=
          mul_le_mul_of_nonneg_left hQ_neg (by positivity)
      _ = c₀ ^ (-((k : ℝ) - κ + ε)) := mul_one _
  calc (rationalNearCount K Q δ : ℝ)
      ≤ C_up * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1) +
          δ ^ (κ - κ₂ - ε) * Q ^ (κ₂ + (k : ℝ) - κ + 2 * ε)) := hup_bd
    _ ≤ C_up * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1) +
          c₀ ^ (-((k : ℝ) - κ + ε)) * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1))) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hratio_le _) hC_up.le
    _ = C_hi * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := by dsimp only [C_hi]; ring

/-- **Corollary 1.18**: for $k \ge 1$, $b \ge 2$, and a proper
missing-digit fractal $\mathcal{K} = \mathcal{K}_{b,\mathcal{D}}$ ($1 \le \#\mathcal{D} < b^k$)
whose Cantor–Lebesgue measure $\mu = \mu_{b,\mathcal{D}}$ satisfies
$\dim_{\ell^1}(\mu) > k - \frac{k}{k+1}$, there exist $\eta > 0$ and $C > 0$ such that
$\#\mathcal{N}_{\mathcal{K}}(Q, 0) \le C Q^{(1 + 1/k)\dim_{\mathrm{H}}(\mathcal{K}) - \eta}$
for all $Q \ge 1$. -/
theorem counting_rational_points_on_fractal {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD_proper : 1 ≤ D.card ∧ D.card < b ^ k)
    (hweak : (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < fourierL1Dim (cantorLebesgueMeasure D)) :
    let K := missingDigitFractal D
    let κ₂ := (dimH K).toReal
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ Q : ℝ, 1 ≤ Q →
      (rationalNearCount K Q 0 : ℝ) ≤ C * Q ^ ((1 + 1 / (k : ℝ)) * κ₂ - η) := by
  intro K κ₂
  have hD : D.Nonempty := Finset.card_pos.mp hD_proper.1
  have hK_ne : K.Nonempty := missingDigitFractal_nonempty hD
  have hK_sub : K ⊆ Set.Icc (0 : Fin k → ℝ) 1 := missingDigitFractal_subset_Icc D
  have hκ₂_eq : κ₂ = missingDigitDim b D := dimH_missingDigitFractal_toReal hb hD
  have hκ₂_nn : 0 ≤ κ₂ := hκ₂_eq ▸ missingDigitDim_nonneg hb hD
  have hκ₂_lt_k : κ₂ < (k : ℝ) := by
    have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
    have hlogb : 0 < Real.log b := Real.log_pos hb1
    have hD_pos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD.card_pos
    have hcard_lt : (D.card : ℝ) < (b : ℝ) ^ k := by exact_mod_cast hD_proper.2
    rw [hκ₂_eq, missingDigitDim_def, div_lt_iff₀ hlogb]
    calc Real.log (D.card : ℝ) < Real.log ((b : ℝ) ^ k) := Real.log_lt_log hD_pos hcard_lt
      _ = (k : ℝ) * Real.log b := Real.log_pow b k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨η₀, hη₀, hthm⟩ := rational_counting_missingDigit hk hb hD_proper hweak
  obtain ⟨Q₀, hQ₀_ge1, _, _, C_hi, hC_hi, hbound⟩ := hthm (1 / 2) (by norm_num)
  let η : ℝ := η₀ * ((k : ℝ) - κ₂)
  have hη_pos : 0 < η := mul_pos hη₀ (sub_pos.mpr hκ₂_lt_k)
  let C₀ : ℝ := (rationalNearCount K Q₀ 0 : ℝ) * Q₀ ^ η
  let C : ℝ := max (C_hi * (1 / 2 : ℝ) ^ ((k : ℝ) - κ₂)) (C₀ + 1)
  refine ⟨η, hη_pos, C, by positivity, fun Q hQ ↦ ?_⟩
  have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
  by_cases hQ_big : Q₀ ≤ Q
  · let δ : ℝ := (1 / 2 : ℝ) * Q ^ (-η₀ - 1 / (k : ℝ))
    have hδ0 : 0 < δ := by positivity
    have hδ_lt1 : δ < 1 := by
      have hpow : Q ^ (-η₀ - 1 / (k : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hQ (by linarith [div_pos one_pos hk_pos])
      dsimp only [δ]; linarith
    have hmono : (rationalNearCount K Q 0 : ℝ) ≤ (rationalNearCount K Q δ : ℝ) := by
      exact_mod_cast rationalNearCount_mono_delta hK_ne hK_sub hQ hδ0.le hδ0.le
    have hup := (hbound Q hQ_big δ le_rfl hδ_lt1).2
    have hpow_eq : δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1) =
        (1 / 2 : ℝ) ^ ((k : ℝ) - κ₂) * Q ^ ((1 + 1 / (k : ℝ)) * κ₂ - η) := by
      dsimp only [δ]
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ_pos.le, mul_assoc,
        ← Real.rpow_add hQ_pos]
      congr 2
      dsimp only [η]
      field_simp [hk_pos.ne']
      ring
    calc (rationalNearCount K Q 0 : ℝ) ≤ (rationalNearCount K Q δ : ℝ) := hmono
      _ ≤ C_hi * (δ ^ ((k : ℝ) - κ₂) * Q ^ (κ₂ + 1)) := hup
      _ = (C_hi * (1 / 2 : ℝ) ^ ((k : ℝ) - κ₂)) * Q ^ ((1 + 1 / (k : ℝ)) * κ₂ - η) := by
          rw [hpow_eq]; ring
      _ ≤ C * Q ^ ((1 + 1 / (k : ℝ)) * κ₂ - η) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hQ_big
    have hsub : rationalNearSet K Q 0 ⊆ rationalNearSet K Q₀ 0 := by
      intro p hp
      rw [rationalNearSet_zero_iff (isClosed_missingDigitFractal D) hK_ne hQ_pos] at hp
      rw [rationalNearSet_zero_iff (isClosed_missingDigitFractal D) hK_ne
        (zero_lt_one.trans_le hQ₀_ge1)]
      exact ⟨hp.1, hp.2.1.trans hQ_big.le, hp.2.2⟩
    have hnc : (rationalNearCount K Q 0 : ℝ) ≤ (rationalNearCount K Q₀ 0 : ℝ) := by
      rw [rationalNearCount_def, rationalNearCount_def]
      exact_mod_cast Set.ncard_le_ncard hsub (finite_rationalNearSet hK_ne hK_sub hQ₀_ge1 le_rfl)
    have hQ_ge : Q ^ (-η) ≤ Q ^ ((1 + 1 / (k : ℝ)) * κ₂ - η) :=
      Real.rpow_le_rpow_of_exponent_le hQ (by nlinarith [div_nonneg zero_le_one hk_pos.le])
    have hQ₀_pow : Q ^ η ≤ Q₀ ^ η := Real.rpow_le_rpow hQ_pos.le hQ_big.le hη_pos.le
    have h1 : (1 : ℝ) ≤ Q₀ ^ η * Q ^ (-η) := by
      calc (1 : ℝ) = Q ^ η * Q ^ (-η) := by
            rw [← Real.rpow_add hQ_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ Q₀ ^ η * Q ^ (-η) := mul_le_mul_of_nonneg_right hQ₀_pow (by positivity)
    calc (rationalNearCount K Q 0 : ℝ)
        ≤ (rationalNearCount K Q₀ 0 : ℝ) * 1 := by linarith
      _ ≤ (rationalNearCount K Q₀ 0 : ℝ) * (Q₀ ^ η * Q ^ (-η)) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = C₀ * Q ^ (-η) := by dsimp only [C₀]; ring
      _ ≤ (C₀ + 1) * Q ^ ((1 + 1 / (k : ℝ)) * κ₂ - η) :=
          mul_le_mul (by linarith) hQ_ge (by positivity) (by positivity)
      _ ≤ C * Q ^ ((1 + 1 / (k : ℝ)) * κ₂ - η) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Papers.arxiv_2412_12070
