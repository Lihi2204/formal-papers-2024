module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shucheng Li, Mattia Magnabosco, Timo Schultz, "Metric conditions that guarantee existence and
uniqueness of Optimal Transport maps", arXiv:2410.22567 (2024),
https://arxiv.org/abs/2410.22567v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_22567.DenselyScattered
public import Papers.arxiv_2410_22567.LocalMetricTwist
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2410_22567.QuadraticMaps
import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

/-!
# Verified Source Discrepancy Counterexamples and Joint Intended-Domain Witnesses

This module serves two roles for our formalization of Shucheng Li, Mattia Magnabosco, and
Timo Schultz,
*Metric conditions that guarantee existence and uniqueness of Optimal Transport maps*
(`arXiv:2410.22567`, 2024):

1. **Verified counterexamples for `README.md#formalization-notes`**:
   - **Erratum 1 (Definition 2.5, `def:C1(Met)` strict inequality at `x' = x̄`)**: In the compiled
     text of Definition 2.5 (`def:C1(Met)`), the second clause requires `< ε * d(x', x̄)` for
     all `x' ∈ B_δ(x̄)`. Taking `x' = x̄` yields `0 < 0`, which is false for every cost function
     `c` and every nonempty space `(X, d)`. We also verify that the repaired non-strict form
     (`≤` / equivalently `<` for `x' ≠ x̄`) holds genuinely for `c(x, y) = (x - y)²` on `(ℝ, d)`.
   - **Erratum 2 (Proposition 3.3, `prop:doublingtoDS` global/local doubling on `supp(μ)` vs.
     `IsAsymptoticallyDoubling`)**: We exhibit a genuine probability measure `μ ≪ volume` on
     `(ℝ, d, volume)` whose density is a rapidly decaying step density on `(0, 1]` with
     `0 ∈ supp(μ)`, for which `μ (ball 0 (2 * r)) / μ (ball 0 r) → ∞` along `r = 2⁻ⁿ`. Thus `μ`
     is neither globally nor locally doubling on `supp(μ)`, whereas
     `isAsymptoticallyDoubling_of_ac_locallyDoubling` and
     `isDenselyScattered_of_ac_locallyDoubling` hold for this `μ`.
   - **Erratum 3 (Definition 3.2, `def:denselyscattered` and Theorem 3.8,
     `thm:NonBranch+ DenselyScattered -> !OTM` without atomlessness)**: The Dirac mass
     `μ = Measure.dirac 0` on `ℝ` satisfies the literal `IsDenselyScatteredOnSupport` predicate
     (doubling on `{0}` and cone density `1`), yet the unique coupling
     `π = δ_0 × ((1/2) δ_(-1) + (1/2) δ_1)` is optimal for `sqDistCost` and is not induced by
     a map.

2. **Joint intended-domain non-vacuity witnesses** for our main theorems:
   - `witness_main1_euclidean`: all hypotheses of `exists_unique_optimalPlan_and_map_of_lmtc`
     (Theorem 1.1 / Theorem 2.10, `thm:main1` / `thm: LMTC -> !OTM`) hold simultaneously on
     `EuclideanSpace ℝ (Fin 2)` with `volume`, `c(x, y) = ‖x - y‖²`, and non-degenerate
     absolutely continuous probability measures on distinct balls (`ball 0 1` and its translate
     by `(1, 0)`).
   - `witness_main2_euclidean`: all hypotheses of
     `exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered_p2` and `cor:final`
     (Theorem 1.2 / Corollary 3.10, `thm:main2` / `cor:final`) hold simultaneously on
     `EuclideanSpace ℝ (Fin 2)` with `volume`, `isLocallyUniformlyNonBranching_euclideanSpace 2`,
     and non-degenerate absolutely continuous finite-second-moment probability measures on distinct
     balls.

## Main declarations

In namespace `Papers.arxiv_2410_22567`:

- `erratum_c1_strict_false`, `quadraticCostReal_c1_second`, `witness_pmtc_c1_real`
- `rapidDecayMeasure`, `isProbabilityMeasure_rapidDecayMeasure`, `rapidDecayMeasure_ac_volume`,
  `zero_mem_support_rapidDecayMeasure`, `erratum_prop_doublingtoDS_not_doubling_on_support`
- `erratum_dirac_denselyScatteredOnSupport`, `erratum_dirac_not_inducedByMap`
- `witness_main1_euclidean`, `witness_main2_euclidean`
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_22567

/-! ### 1. Erratum 1: Literal Strict Inequality at `x' = x̄` in Definition `def:C1(Met)` -/

section ErratumC1

/-- For any nonempty pseudometric space `(X, d)` and any cost `c : X × X → ℝ`, the literal second
condition of Definition `def:C1(Met)` with strict `<` over all `x' ∈ ball x̄ δ` fails because
evaluating at `x' = x̄` gives `0 < 0`. -/
theorem erratum_c1_strict_false {X : Type*} [PseudoMetricSpace X] [Nonempty X]
    (c : X × X → ℝ) :
    ¬ (∀ x y : X, ∀ ε > (0 : ℝ),
      ∃ r₁ > (0 : ℝ), ∃ r₂ > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ xbar ∈ ball x r₁, ∀ ybar ∈ ball y r₂, ∀ x' ∈ ball xbar δ,
          |(c (x', ybar) - c (xbar, ybar)) - (c (x', y) - c (xbar, y))| < ε * dist x' xbar) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨r₁, hr₁, r₂, hr₂, δ, hδ, hstrict⟩ := h x x 1 zero_lt_one
  have h0 := hstrict x (mem_ball_self hr₁) x (mem_ball_self hr₂) x (mem_ball_self hδ)
  simp at h0

/-- The repaired non-strict form (`≤ ε * dist x' xbar`, equivalently `<` on `x' ≠ xbar`) holds
for `c(x, y) = (x - y)²` on `(ℝ, d)`. -/
theorem quadraticCostReal_c1_second (x y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₁ > (0 : ℝ), ∃ r₂ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ xbar ∈ ball x r₁, ∀ ybar ∈ ball y r₂, ∀ x' ∈ ball xbar δ,
        |(((x' - ybar) ^ 2 - (xbar - ybar) ^ 2) - ((x' - y) ^ 2 - (xbar - y) ^ 2))| ≤
          ε * dist x' xbar := by
  refine ⟨1, zero_lt_one, ε / 4, by positivity, 1, zero_lt_one, fun xbar _ ybar hybar x' _ ↦ ?_⟩
  have hid :
      ((x' - ybar) ^ 2 - (xbar - ybar) ^ 2) - ((x' - y) ^ 2 - (xbar - y) ^ 2) =
        2 * (y - ybar) * (x' - xbar) := by ring
  rw [hid, abs_mul, abs_mul, Real.dist_eq]
  have hy : |y - ybar| < ε / 4 := by
    rw [abs_sub_comm]; simpa [Real.dist_eq] using mem_ball.mp hybar
  have h2y : |(2 : ℝ)| * |y - ybar| ≤ ε := by
    rw [abs_of_pos two_pos]; linarith
  exact mul_le_mul_of_nonneg_right h2y (abs_nonneg _)

/-- **Joint non-vacuity witness for `SatisfiesPMTC`, `IsC1Cost`, and `satisfiesLMTC_of_pmtc_c1`**
(Definition 2.3, Definition 2.5, and Proposition 2.7): on `(ℝ, |·|, volume)` with quadratic cost
`c(x, y) = (x - y)²`, both `SatisfiesPMTC` and `IsC1Cost` (both clauses) hold simultaneously,
yielding `SatisfiesLMTC`. -/
theorem witness_pmtc_c1_real :
    let c : ℝ × ℝ → ℝ := fun p ↦ (p.1 - p.2) ^ 2
    (∀ p, 0 ≤ c p) ∧
      SatisfiesPMTC (volume : Measure ℝ) (fun p ↦ ENNReal.ofReal (c p)) ∧
      IsC1Cost (volume : Measure ℝ) c ∧
      SatisfiesLMTC (volume : Measure ℝ) (fun p ↦ ENNReal.ofReal (c p)) := by
  intro c
  have hc_nn : ∀ p, 0 ≤ c p := fun p ↦ sq_nonneg _
  have hmem_iff : ∀ {s ε x y z x' : ℝ} (hε : 0 < ε),
      x' ∈ pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε x y z ↔
        x' ∈ ball x s ∧ 2 * (z - y) * (x' - x) + ε * |x' - x| < 0 := by
    intro s ε x y z x' hε
    rw [mem_pmtcSet_iff, Real.dist_eq]
    refine and_congr_right fun _ ↦ ?_
    have hεd : 0 ≤ ε * |x' - x| := mul_nonneg hε.le (abs_nonneg _)
    rw [← ENNReal.ofReal_add (hc_nn _) (hc_nn _),
      ← ENNReal.ofReal_add (add_nonneg (hc_nn _) (hc_nn _)) hεd,
      ← ENNReal.ofReal_add (hc_nn _) (hc_nn _),
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (add_nonneg (add_nonneg (hc_nn _) (hc_nn _)) hεd)]
    have halg : c (x', y) + c (x, z) - (c (x, y) + c (x', z)) = 2 * (z - y) * (x' - x) := by
      dsimp only [c]; ring
    constructor <;> intro h <;> linarith
  have hlim_eq : ∀ (x y z : ℝ) {ε : ℝ} (hε : 0 < ε),
      liminf (fun s : ℝ ↦
        (volume : Measure ℝ) (pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε x y z) /
          (volume : Measure ℝ) (ball x s)) (𝓝[>] (0 : ℝ)) =
        if ε < 2 * |z - y| then (2⁻¹ : ℝ≥0∞) else 0 := by
    intro x y z ε hε
    by_cases hlt : ε < 2 * |z - y|
    · simp only [hlt, ↓reduceIte]
      have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
          (volume : Measure ℝ) (pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε x y z) /
            (volume : Measure ℝ) (ball x s) = 2⁻¹ := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        have hvol_ball : (volume : Measure ℝ) (ball x s) = ENNReal.ofReal (2 * s) := by
          rw [Real.ball_eq_Ioo, Real.volume_Ioo]; congr 1; ring
        have hvol_set : (volume : Measure ℝ)
            (pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε x y z) = ENNReal.ofReal s := by
          rcases lt_trichotomy y z with hyz | rfl | hzy
          · have habs : |z - y| = z - y := abs_of_pos (sub_pos.mpr hyz)
            have hset : pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε x y z = Ioo (x - s) x := by
              ext x'
              rw [hmem_iff hε, Real.ball_eq_Ioo, mem_Ioo, mem_Ioo]
              constructor
              · rintro ⟨⟨hx1, _⟩, hineq⟩
                refine ⟨hx1, ?_⟩
                by_contra hle
                push Not at hle
                rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hineq
                nlinarith [sub_nonneg.mpr hle, sub_pos.mpr hyz]
              · rintro ⟨hx1, hx2⟩
                refine ⟨⟨hx1, by linarith⟩, ?_⟩
                rw [abs_of_neg (sub_neg.mpr hx2)]
                nlinarith [sub_pos.mpr (sub_pos.mpr hx2)]
            rw [hset, Real.volume_Ioo]; congr 1; ring
          · exfalso; simp only [sub_self, abs_zero, mul_zero] at hlt; linarith
          · have habs : |z - y| = y - z := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hzy)]
            have hset : pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε x y z = Ioo x (x + s) := by
              ext x'
              rw [hmem_iff hε, Real.ball_eq_Ioo, mem_Ioo, mem_Ioo]
              constructor
              · rintro ⟨⟨_, hx2⟩, hineq⟩
                refine ⟨?_, hx2⟩
                by_contra hle
                push Not at hle
                rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hineq
                nlinarith [sub_nonpos.mpr hle, sub_pos.mpr hzy]
              · rintro ⟨hx1, hx2⟩
                refine ⟨⟨by linarith, hx2⟩, ?_⟩
                rw [abs_of_pos (sub_pos.mpr hx1)]
                nlinarith [sub_pos.mpr hx1]
            rw [hset, Real.volume_Ioo]; congr 1; ring
        have hs_pos : (0 : ℝ≥0∞) < ENNReal.ofReal s := ENNReal.ofReal_pos.mpr hs
        have h2s_eq : ENNReal.ofReal (2 * s) = 2 * ENNReal.ofReal s := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        rw [hvol_set, hvol_ball, h2s_eq, ENNReal.div_eq_inv_mul,
          ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
          mul_assoc, ENNReal.inv_mul_cancel hs_pos.ne' ENNReal.ofReal_ne_top, mul_one]
      exact (liminf_congr hev).trans (liminf_const _)
    · simp only [hlt, ↓reduceIte]
      have hge : 2 * |z - y| ≤ ε := not_lt.mp hlt
      have hemp : ∀ s : ℝ, pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε x y z = ∅ := fun s ↦ by
        rw [eq_empty_iff_forall_notMem]
        intro x' hx'
        rw [hmem_iff hε] at hx'
        have hneg : -(2 * |z - y| * |x' - x|) ≤ 2 * (z - y) * (x' - x) := by
          have := neg_abs_le (2 * (z - y) * (x' - x))
          rwa [abs_mul, abs_mul, abs_of_pos two_pos] at this
        nlinarith [abs_nonneg (x' - x)]
      simp [hemp]
  have hpmtc : SatisfiesPMTC (volume : Measure ℝ) (fun p ↦ ENNReal.ofReal (c p)) := by
    intro x y z hyz
    have hε : 0 < |z - y| := abs_sub_pos.mpr hyz.symm
    refine ⟨|z - y|, hε, ?_⟩
    rw [hlim_eq x y z hε]
    simp only [show |z - y| < 2 * |z - y| by linarith, ↓reduceIte]
    norm_num
  have hc1 : IsC1Cost (volume : Measure ℝ) c := by
    refine ⟨fun y z ε hε ↦ ?_, fun x y ε hε ↦ quadraticCostReal_c1_second x y hε⟩
    have hfun : (fun x : ℝ ↦ liminf (fun s : ℝ ↦
        (volume : Measure ℝ) (pmtcSet (fun p ↦ ENNReal.ofReal (c p)) s ε x y z) /
          (volume : Measure ℝ) (ball x s)) (𝓝[>] (0 : ℝ))) =
        fun _ : ℝ ↦ if ε < 2 * |z - y| then (2⁻¹ : ℝ≥0∞) else 0 := by
      ext x; exact hlim_eq x y z hε
    rw [hfun]
    exact continuous_const
  exact ⟨hc_nn, hpmtc, hc1, satisfiesLMTC_of_pmtc_c1 hc_nn hpmtc hc1⟩

end ErratumC1

/-! ### 2. Erratum 2: `μ ≪ volume` Need Not Be Doubling on `supp(μ)` (`prop:doublingtoDS`) -/

section ErratumPropDoubling

/-- A rapidly decaying weight on `ℝ`: equal to `2⁻¹ ^ (n! + n)` on `(2⁻¹ ^ (n + 1), 2⁻¹ ^ n]` for
each `n : ℕ`, and `0` outside `(0, 1]`. -/
def rapidDecayWeight (x : ℝ) : ℝ≥0∞ :=
  if 0 < x ∧ x ≤ 1 then
    ∑' n : ℕ, if x ∈ Ioc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n)
      then (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n) else 0
  else 0

private lemma rapidDecayWeight_mem_Ioc {n : ℕ} {x : ℝ}
    (hx : x ∈ Ioc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n)) :
    rapidDecayWeight x = (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n) := by
  have hx01 : 0 < x ∧ x ≤ 1 := by
    refine ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans ?_⟩
    exact pow_le_one₀ (by positivity) (by norm_num)
  have hif : (if 0 < x ∧ x ≤ 1 then ∑' n : ℕ,
      if x ∈ Ioc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n)
        then (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n) else 0 else 0) =
      ∑' n : ℕ, if x ∈ Ioc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n)
        then (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n) else 0 := ite_eq_left_iff.mpr fun h ↦ absurd hx01 h
  dsimp only [rapidDecayWeight]
  rw [hif, tsum_eq_single n]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  · intro m hm
    refine ite_eq_right_iff.mpr fun hxm ↦ ?_
    exfalso
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have hm1 : m + 1 ≤ n := hlt
      have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hm1
      linarith [hx.2, hxm.1]
    · have hn1 : n + 1 ≤ m := hgt
      have hpow : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ (n + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hn1
      linarith [hx.1, hxm.2]

private lemma rapidDecayWeight_eq_zero_of_not_mem {x : ℝ} (hx : ¬ (0 < x ∧ x ≤ 1)) :
    rapidDecayWeight x = 0 := by
  simp [rapidDecayWeight, hx]

theorem measurable_rapidDecayWeight : Measurable rapidDecayWeight := by
  refine Measurable.ite measurableSet_Ioc ?_ measurable_const
  exact Measurable.tsum fun n ↦
    Measurable.ite measurableSet_Ioc measurable_const measurable_const

/-- Total `volume`-mass of `rapidDecayWeight` on `ℝ`. -/
@[expose]
def rapidDecayTotalMass : ℝ≥0∞ :=
  ∫⁻ x, rapidDecayWeight x ∂(volume : Measure ℝ)

/-- Definitional unfolding of `rapidDecayTotalMass`. -/
theorem rapidDecayTotalMass_def :
    rapidDecayTotalMass = ∫⁻ x, rapidDecayWeight x ∂(volume : Measure ℝ) := rfl

private lemma rapidDecayTotalMass_pos : 0 < rapidDecayTotalMass := by
  have hpos_int : (0 : ℝ≥0∞) < ∫⁻ x in Ioc ((2 : ℝ)⁻¹ ^ (0 + 1)) ((2 : ℝ)⁻¹ ^ 0),
      rapidDecayWeight x ∂volume := by
    have heq : ∫⁻ x in Ioc ((2 : ℝ)⁻¹ ^ (0 + 1)) ((2 : ℝ)⁻¹ ^ 0), rapidDecayWeight x ∂volume =
        ∫⁻ _ in Ioc ((2 : ℝ)⁻¹ ^ (0 + 1)) ((2 : ℝ)⁻¹ ^ 0), (2⁻¹ : ℝ≥0∞) ^ (Nat.factorial 0 + 0)
          ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ rapidDecayWeight_mem_Ioc hx
    rw [heq, setLIntegral_const, Real.volume_Ioc]
    norm_num
  exact lt_of_lt_of_le hpos_int (setLIntegral_le_lintegral _ _)

private lemma rapidDecayTotalMass_lt_top : rapidDecayTotalMass < ∞ := by
  have hle : rapidDecayWeight ≤ Set.indicator (Ioc 0 1) (fun _ ↦ (1 : ℝ≥0∞)) := by
    intro x
    by_cases hx : 0 < x ∧ x ≤ 1
    · rw [Set.indicator_of_mem hx]
      have hcov : x ∈ ⋃ n : ℕ, Ioc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n) := by
        have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hx.1)).exists
        let S : Set ℕ := {n : ℕ | (2 : ℝ)⁻¹ ^ n < x}
        have hS_ne : S.Nonempty := ⟨N, hN⟩
        let m := Nat.find hS_ne
        have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
          have hsp := Nat.find_spec hS_ne
          change (2 : ℝ)⁻¹ ^ m < x at hsp
          rw [h0] at hsp; norm_num at hsp; linarith [hx.2]
        refine mem_iUnion.mpr ⟨m - 1, ?_, ?_⟩
        · rw [Nat.sub_add_cancel hm0]; exact Nat.find_spec hS_ne
        · exact not_lt.mp (Nat.find_min hS_ne (Nat.pred_lt hm0.ne'))
      obtain ⟨n, hn⟩ := mem_iUnion.mp hcov
      rw [rapidDecayWeight_mem_Ioc hn]
      exact pow_le_one₀ (by positivity) (by norm_num)
    · rw [Set.indicator_of_notMem hx, rapidDecayWeight_eq_zero_of_not_mem hx]
  calc rapidDecayTotalMass
      ≤ ∫⁻ x, Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume :=
        lintegral_mono hle
    _ = volume (Ioc (0 : ℝ) 1) := lintegral_indicator_one measurableSet_Ioc
    _ < ∞ := by rw [Real.volume_Ioc]; simp

/-- Normalized probability measure `μ ≪ volume` on `ℝ` with density
`rapidDecayTotalMass⁻¹ * rapidDecayWeight`. -/
@[expose]
def rapidDecayMeasure : Measure ℝ :=
  (volume : Measure ℝ).withDensity (fun x ↦ rapidDecayTotalMass⁻¹ * rapidDecayWeight x)

/-- Definitional unfolding of `rapidDecayMeasure`. -/
theorem rapidDecayMeasure_def :
    rapidDecayMeasure =
      (volume : Measure ℝ).withDensity (fun x ↦ rapidDecayTotalMass⁻¹ * rapidDecayWeight x) :=
  rfl

instance isProbabilityMeasure_rapidDecayMeasure : IsProbabilityMeasure rapidDecayMeasure := by
  refine ⟨?_⟩
  rw [rapidDecayMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_const_mul _ measurable_rapidDecayWeight]
  exact ENNReal.inv_mul_cancel rapidDecayTotalMass_pos.ne' rapidDecayTotalMass_lt_top.ne

theorem rapidDecayMeasure_ac_volume : rapidDecayMeasure ≪ (volume : Measure ℝ) :=
  withDensity_absolutelyContinuous _ _

theorem zero_mem_support_rapidDecayMeasure : (0 : ℝ) ∈ rapidDecayMeasure.support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨r, hr, hballU⟩ := Metric.mem_nhds_iff.mp hU
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hr)).exists
  have hsub_ball : Ioc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n) ⊆ ball (0 : ℝ) r := by
    intro x hx
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (lt_of_le_of_lt (by positivity) hx.1).le]
    exact lt_of_le_of_lt hx.2 hn
  have hpos_int : (0 : ℝ≥0∞) < rapidDecayMeasure (Ioc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n)) := by
    rw [rapidDecayMeasure, withDensity_apply _ measurableSet_Ioc]
    have heq : ∫⁻ x in Ioc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n),
        rapidDecayTotalMass⁻¹ * rapidDecayWeight x ∂volume =
        ∫⁻ _ in Ioc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n),
          rapidDecayTotalMass⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [rapidDecayWeight_mem_Ioc hx]
    rw [heq, setLIntegral_const, Real.volume_Ioc]
    have hpow_ne : (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hlen_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n - (2 : ℝ)⁻¹ ^ (n + 1)) := by
      rw [ENNReal.ofReal_pos]
      have hpow_lt : (2 : ℝ)⁻¹ ^ (n + 1) < (2 : ℝ)⁻¹ ^ n := by
        rw [pow_succ]; linarith [pow_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹) n]
      linarith
    exact ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr rapidDecayTotalMass_lt_top.ne)
      hpow_ne).ne' hlen_pos.ne'
  exact lt_of_lt_of_le hpos_int (measure_mono (hsub_ball.trans hballU))

/-- **Erratum 2 counterexample**: `rapidDecayMeasure` is a genuine probability measure absolutely
continuous with respect to `volume` on `(ℝ, d, volume)`, yet is neither globally nor locally
doubling on its support (at `0 ∈ supp(rapidDecayMeasure)`). -/
theorem erratum_prop_doublingtoDS_not_doubling_on_support :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧ μ ≪ (volume : Measure ℝ) ∧
      0 ∈ μ.support ∧
      ¬ (∃ C > (0 : ℝ), ∃ R > (0 : ℝ), ∀ x ∈ μ.support, ∀ r ∈ Ioo (0 : ℝ) R,
        μ (ball x (2 * r)) ≤ ENNReal.ofReal C * μ (ball x r)) := by
  refine ⟨rapidDecayMeasure, inferInstance, rapidDecayMeasure_ac_volume,
    zero_mem_support_rapidDecayMeasure, ?_⟩
  rintro ⟨C, hC, R, hR, hdoub⟩
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨N₁, hN₁⟩ := (htend.eventually (gt_mem_nhds hR)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max C 1 + 4)
  let n : ℕ := max N₁ (max N₂ 3)
  have hn_ge3 : 3 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hr_pos : 0 < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
  have hr_ltR : (2 : ℝ)⁻¹ ^ (n + 1) < R := hN₁ n (le_max_left _ _)
  have h2r_eq : 2 * ((2 : ℝ)⁻¹ ^ (n + 1)) = (2 : ℝ)⁻¹ ^ n := by
    rw [pow_succ']; ring
  have hbound := hdoub 0 zero_mem_support_rapidDecayMeasure ((2 : ℝ)⁻¹ ^ (n + 1)) ⟨hr_pos, hr_ltR⟩
  rw [h2r_eq] at hbound
  let a : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  let b : ℝ := (3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n
  have ha_eq : a = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ n := by dsimp only [a]; rw [pow_succ']; ring
  have hJ_sub_Ioc : Ioc a b ⊆ Ioc ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n) := fun x hx ↦
    ⟨hx.1, hx.2.trans (by
      have hpos_2n : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
      dsimp only [b]; linarith)⟩
  have hJ_sub_ball : Ioc a b ⊆ ball (0 : ℝ) ((2 : ℝ)⁻¹ ^ n) := fun x hx ↦ by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (lt_of_le_of_lt (by positivity) hx.1).le]
    have : 0 < (2 : ℝ)⁻¹ ^ n := by positivity
    exact lt_of_le_of_lt hx.2 (by dsimp only [b]; linarith)
  have h_lower : rapidDecayTotalMass⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n) *
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 2)) ≤ rapidDecayMeasure (ball (0 : ℝ) ((2 : ℝ)⁻¹ ^ n)) := by
    calc rapidDecayTotalMass⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n) *
            ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 2))
        = ∫⁻ _ in Ioc a b, rapidDecayTotalMass⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n) ∂volume := by
            rw [setLIntegral_const, Real.volume_Ioc]
            congr 1; congr 1
            have : b - a = (2 : ℝ)⁻¹ ^ (n + 2) := by
              dsimp only [b]; rw [ha_eq, show (2 : ℝ)⁻¹ ^ (n + 2) = (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ n by
                rw [pow_add]; norm_num; ring]
              ring
            rw [this]
      _ = ∫⁻ x in Ioc a b, rapidDecayTotalMass⁻¹ * rapidDecayWeight x ∂volume :=
            setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
              rw [rapidDecayWeight_mem_Ioc (hJ_sub_Ioc hx)]
      _ = rapidDecayMeasure (Ioc a b) := by
            rw [rapidDecayMeasure, withDensity_apply _ measurableSet_Ioc]
      _ ≤ rapidDecayMeasure (ball (0 : ℝ) ((2 : ℝ)⁻¹ ^ n)) := measure_mono hJ_sub_ball
  have h_w_upper : ∀ x ∈ ball (0 : ℝ) ((2 : ℝ)⁻¹ ^ (n + 1)),
      rapidDecayWeight x ≤ (2⁻¹ : ℝ≥0∞) ^ ((n + 1).factorial + (n + 1)) := by
    intro x hx
    by_cases hx01 : 0 < x ∧ x ≤ 1
    · rw [mem_ball_zero_iff, Real.norm_of_nonneg hx01.1.le] at hx
      have htend_k : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      obtain ⟨N, hN⟩ := (htend_k.eventually (gt_mem_nhds hx01.1)).exists
      let S : Set ℕ := {k : ℕ | (2 : ℝ)⁻¹ ^ k < x}
      have hS_ne : S.Nonempty := ⟨N, hN⟩
      let m := Nat.find hS_ne
      have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
        have hsp := Nat.find_spec hS_ne
        change (2 : ℝ)⁻¹ ^ m < x at hsp
        rw [h0] at hsp; norm_num at hsp; linarith [hx01.2]
      have hmem : x ∈ Ioc ((2 : ℝ)⁻¹ ^ ((m - 1) + 1)) ((2 : ℝ)⁻¹ ^ (m - 1)) := by
        refine ⟨?_, ?_⟩
        · rw [Nat.sub_add_cancel hm0]; exact Nat.find_spec hS_ne
        · exact not_lt.mp (Nat.find_min hS_ne (Nat.pred_lt hm0.ne'))
      have hk_ge : n + 1 ≤ m - 1 := by
        by_contra hlt
        have hle : m ≤ n + 1 := by omega
        have hpow : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ m :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hle
        have hlt_x : (2 : ℝ)⁻¹ ^ m < x := Nat.find_spec hS_ne
        linarith
      rw [rapidDecayWeight_mem_Ioc hmem]
      refine pow_le_pow_right_of_le_one' (by norm_num) ?_
      have : (n + 1).factorial ≤ (m - 1).factorial := Nat.factorial_le hk_ge
      omega
    · rw [rapidDecayWeight_eq_zero_of_not_mem hx01]; exact zero_le
  have h_upper : rapidDecayMeasure (ball (0 : ℝ) ((2 : ℝ)⁻¹ ^ (n + 1))) ≤
      rapidDecayTotalMass⁻¹ * (2⁻¹ : ℝ≥0∞) ^ ((n + 1).factorial + (n + 1)) *
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) := by
    rw [rapidDecayMeasure, withDensity_apply _ isOpen_ball.measurableSet]
    have hle_int : ∫⁻ x in ball (0 : ℝ) ((2 : ℝ)⁻¹ ^ (n + 1)),
        rapidDecayTotalMass⁻¹ * rapidDecayWeight x ∂volume ≤
        ∫⁻ _ in ball (0 : ℝ) ((2 : ℝ)⁻¹ ^ (n + 1)),
          rapidDecayTotalMass⁻¹ * (2⁻¹ : ℝ≥0∞) ^ ((n + 1).factorial + (n + 1)) ∂volume :=
      setLIntegral_mono' isOpen_ball.measurableSet fun x hx ↦
        mul_le_mul_right (h_w_upper x hx) _
    refine hle_int.trans ?_
    rw [setLIntegral_const, Real.volume_ball]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by rw [h2r_eq])) _
  have h_ineq := h_lower.trans (hbound.trans (mul_le_mul_right h_upper _))
  have hmass_ne0 : rapidDecayTotalMass⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr rapidDecayTotalMass_lt_top.ne
  have hmass_top : rapidDecayTotalMass⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr rapidDecayTotalMass_pos.ne'
  have hB_ge :
      n.factorial + n + (n + 2) + (n + 2) ≤ (n + 1).factorial + (n + 1) + n := by
    have h1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have h2 : 6 ≤ n.factorial := by
      have : 6 ≤ Nat.factorial 3 := by norm_num
      exact this.trans (Nat.factorial_le hn_ge3)
    nlinarith
  have h_ofReal_2inv : ∀ m : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) = (2⁻¹ : ℝ≥0∞) ^ m := fun m ↦ by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  have hpow_gap : (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n + (n + 2)) ≤
      ENNReal.ofReal C * (2⁻¹ : ℝ≥0∞) ^ ((n + 1).factorial + (n + 1) + n) := by
    have hL : rapidDecayTotalMass⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n + (n + 2)) =
        rapidDecayTotalMass⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n) *
          ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 2)) := by
      rw [h_ofReal_2inv (n + 2), pow_add, mul_assoc]
    have hR : rapidDecayTotalMass⁻¹ * (ENNReal.ofReal C *
        (2⁻¹ : ℝ≥0∞) ^ ((n + 1).factorial + (n + 1) + n)) =
        ENNReal.ofReal C * (rapidDecayTotalMass⁻¹ *
          (2⁻¹ : ℝ≥0∞) ^ ((n + 1).factorial + (n + 1)) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n)) := by
      rw [h_ofReal_2inv n, pow_add, mul_assoc (rapidDecayTotalMass⁻¹),
        mul_left_comm (ENNReal.ofReal C) rapidDecayTotalMass⁻¹]
    have hmul : rapidDecayTotalMass⁻¹ * (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n + (n + 2)) ≤
        rapidDecayTotalMass⁻¹ * (ENNReal.ofReal C *
          (2⁻¹ : ℝ≥0∞) ^ ((n + 1).factorial + (n + 1) + n)) := by
      rw [hL, hR]; exact h_ineq
    exact (ENNReal.mul_le_mul_iff_right hmass_ne0 hmass_top).mp hmul
  have h_exp : (2 : ℝ≥0∞) ^ (n + 2) ≤ ENNReal.ofReal C := by
    let d := (n + 1).factorial + (n + 1) + n - (n.factorial + n + (n + 2))
    have hd_ge : n + 2 ≤ d := by omega
    have hsum : n.factorial + n + (n + 2) + d = (n + 1).factorial + (n + 1) + n := by omega
    rw [← hsum] at hpow_gap
    have hpow_gap' : (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n + (n + 2)) * 1 ≤
        (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n + (n + 2)) * (ENNReal.ofReal C * (2⁻¹ : ℝ≥0∞) ^ d) := by
      rw [mul_one, ← mul_left_comm, ← pow_add]
      exact hpow_gap
    have h2_inv_pos : (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n + (n + 2)) ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    have h2_inv_top : (2⁻¹ : ℝ≥0∞) ^ (n.factorial + n + (n + 2)) ≠ ∞ :=
      ENNReal.pow_ne_top (by norm_num)
    have h_canc : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C * (2⁻¹ : ℝ≥0∞) ^ d :=
      (ENNReal.mul_le_mul_iff_right h2_inv_pos h2_inv_top).mp hpow_gap'
    have h_mul2d : (2 : ℝ≥0∞) ^ d ≤ ENNReal.ofReal C := by
      have hprod : (2⁻¹ : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ d = 1 := by
        rw [← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
      calc (2 : ℝ≥0∞) ^ d = 1 * (2 : ℝ≥0∞) ^ d := (one_mul _).symm
        _ ≤ (ENNReal.ofReal C * (2⁻¹ : ℝ≥0∞) ^ d) * (2 : ℝ≥0∞) ^ d := mul_le_mul_left h_canc _
        _ = ENNReal.ofReal C * ((2⁻¹ : ℝ≥0∞) ^ d * (2 : ℝ≥0∞) ^ d) := mul_assoc _ _ _
        _ = ENNReal.ofReal C := by rw [hprod, mul_one]
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hd_ge).trans h_mul2d
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_le_ofReal_iff hC.le] at h_exp
  have hN2_le : (N₂ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_lt : C < (n : ℝ) + 2 := by linarith [le_max_left C 1]
  have hn_lt_pow : (n : ℝ) + 2 ≤ (2 : ℝ) ^ (n + 2) := by
    have : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
    exact_mod_cast this.le
  linarith

end ErratumPropDoubling

/-! ### 3. Erratum 3: Atoms in Definition `def:denselyscattered` and
Theorem `thm:NonBranch+ DenselyScattered -> !OTM` -/

section ErratumAtoms

/-- The Dirac measure `δ_0` on `ℝ` satisfies the literal `IsDenselyScatteredOnSupport` predicate
(it is doubling on `supp(δ_0) = {0}` and gives density `1` to every geodesic cone at `0`). -/
theorem erratum_dirac_denselyScatteredOnSupport :
    IsDenselyScatteredOnSupport (Measure.dirac (0 : ℝ)) := by
  refine ⟨inferInstance, ⟨1, zero_lt_one, fun x hx r hr ↦ ?_⟩, ?_⟩
  · have hx0 : x = 0 := by simpa [Measure.support_dirac] using hx
    subst hx0
    simp [mem_ball_self hr, mem_ball_self (mul_pos two_pos hr)]
  · rw [ae_iff]
    refine measure_mono_null (t := ({0}ᶜ : Set ℝ)) (fun x hx h0 ↦ hx ?_) (by simp)
    subst h0
    intro γ _ hγ0 k _
    have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        Measure.dirac (0 : ℝ) (geodesicCone γ k ∩ ball (0 : ℝ) r) /
          Measure.dirac (0 : ℝ) (ball (0 : ℝ) r) = 1 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have h0_cone : (0 : ℝ) ∈ geodesicCone γ k := by
        rw [← hγ0]; exact start_mem_geodesicCone γ k
      have h0_ball : (0 : ℝ) ∈ ball (0 : ℝ) r := mem_ball_self hr
      simp [h0_cone, h0_ball]
    rw [liminf_congr hev, liminf_const]
    exact zero_lt_one

/-- The unique coupling of `δ_0` and `ν := (1/2) δ_(-1) + (1/2) δ_1` is optimal for `sqDistCost`
and is NOT induced by any transport map, disproving the literal statement of Theorem
`thm:NonBranch+ DenselyScattered -> !OTM` without atomlessness (`NullSingletonClass`). -/
theorem erratum_dirac_not_inducedByMap :
    let μ : Measure ℝ := Measure.dirac 0
    let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
    let π : Measure (ℝ × ℝ) := μ.prod ν
    IsProbabilityMeasure ν ∧ IsDenselyScatteredOnSupport μ ∧
      IsOptimalCoupling sqDistCost π μ ν ∧
      transportCost sqDistCost μ ν ≠ ∞ ∧
      ¬ IsInducedByMap π μ := by
  intro μ ν π
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]; simp [ENNReal.inv_two_add_inv_two]⟩
  have hπ_coup : IsCoupling π μ ν :=
    ⟨by dsimp only [π]; rw [Measure.fst_prod],
     by dsimp only [π]; rw [Measure.snd_prod]⟩
  have huniq : ∀ σ : Measure (ℝ × ℝ), IsCoupling σ μ ν → σ = π := by
    intro σ hσ
    have hσ_prob : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
    ext s hs
    have hcomp_null : σ ({0}ᶜ ×ˢ univ) = 0 := by
      rw [hσ.measure_prod_univ (measurableSet_singleton (0 : ℝ)).compl]
      simp [μ]
    have hsplit : σ s = σ (s ∩ ({0} ×ˢ univ)) + σ (s ∩ ({0}ᶜ ×ˢ univ)) := by
      have h := measure_inter_add_sdiff (μ := σ) s
        ((measurableSet_singleton 0).prod MeasurableSet.univ)
      have hsd : s \ ({0} ×ˢ univ) = s ∩ ({0}ᶜ ×ˢ univ) := by
        ext ⟨a, b⟩; simp [Set.sdiff_eq]
      rw [hsd] at h
      exact h.symm
    have h2_0 : σ (s ∩ ({0}ᶜ ×ˢ univ)) = 0 := measure_mono_null inter_subset_right hcomp_null
    rw [hsplit, h2_0, add_zero]
    have hpre : s ∩ ({0} ×ˢ univ) = ({0} : Set ℝ) ×ˢ (Prod.mk (0 : ℝ) ⁻¹' s) := by
      ext ⟨a, b⟩
      simp only [mem_inter_iff, mem_prod, mem_singleton_iff, mem_univ, and_true, mem_preimage]
      exact ⟨fun ⟨hab, ha⟩ ↦ ⟨ha, by rwa [← ha]⟩, fun ⟨ha, h0b⟩ ↦ ⟨by rwa [ha], ha⟩⟩
    rw [hpre]
    set B : Set ℝ := Prod.mk (0 : ℝ) ⁻¹' s
    have hB_meas : MeasurableSet B := measurable_prodMk_left hs
    have hle1 : σ ({0} ×ˢ B) ≤ ν B := by
      calc σ ({0} ×ˢ B) ≤ σ (univ ×ˢ B) := measure_mono (prod_mono (subset_univ _) Subset.rfl)
        _ = ν B := hσ.measure_univ_prod hB_meas
    have hle2 : σ ({0} ×ˢ Bᶜ) ≤ ν Bᶜ := by
      calc σ ({0} ×ˢ Bᶜ) ≤ σ (univ ×ˢ Bᶜ) := measure_mono (prod_mono (subset_univ _) Subset.rfl)
        _ = ν Bᶜ := hσ.measure_univ_prod hB_meas.compl
    have hsum_σ : σ ({0} ×ˢ B) + σ ({0} ×ˢ Bᶜ) = 1 := by
      have hdisj : Disjoint (({0} : Set ℝ) ×ˢ B) (({0} : Set ℝ) ×ˢ Bᶜ) :=
        Set.disjoint_iff.mpr fun ⟨_, b⟩ ⟨⟨_, hb1⟩, ⟨_, hb2⟩⟩ ↦ hb2 hb1
      have hunion : (({0} : Set ℝ) ×ˢ B) ∪ (({0} : Set ℝ) ×ˢ Bᶜ) = ({0} : Set ℝ) ×ˢ univ := by
        ext ⟨a, b⟩; simp only [mem_union, mem_prod, mem_singleton_iff, mem_compl_iff, mem_univ,
          and_true]; tauto
      rw [← measure_union hdisj ((measurableSet_singleton 0).prod hB_meas.compl), hunion]
      have h1 : σ (({0} : Set ℝ) ×ˢ univ) = μ {0} :=
        hσ.measure_prod_univ (measurableSet_singleton 0)
      simpa [μ] using h1
    have hsum_ν : ν B + ν Bᶜ = 1 := by
      rw [measure_add_measure_compl hB_meas, measure_univ]
    have heq_σ : σ ({0} ×ˢ B) = ν B := by
      by_contra hne
      have hlt : σ ({0} ×ˢ B) < ν B := lt_of_le_of_ne hle1 hne
      have hlt_sum := ENNReal.add_lt_add_of_lt_of_le (measure_ne_top σ ({0} ×ˢ Bᶜ)) hlt hle2
      exact hlt_sum.ne (hsum_σ.trans hsum_ν.symm)
    rw [heq_σ]
    have hprod_eq : π s = μ {0} * ν B := by
      have hsplit_π : π s = π (s ∩ ({0} ×ˢ univ)) + π (s ∩ ({0}ᶜ ×ˢ univ)) := by
        have h := measure_inter_add_sdiff (μ := π) s
          ((measurableSet_singleton 0).prod MeasurableSet.univ)
        have hsd : s \ ({0} ×ˢ univ) = s ∩ ({0}ᶜ ×ˢ univ) := by
          ext ⟨a, b⟩; simp [Set.sdiff_eq]
        rw [hsd] at h; exact h.symm
      have hπ2 : π (s ∩ ({0}ᶜ ×ˢ univ)) = 0 := by
        refine measure_mono_null inter_subset_right ?_
        rw [hπ_coup.measure_prod_univ (measurableSet_singleton (0 : ℝ)).compl]
        simp [μ]
      rw [hsplit_π, hπ2, add_zero, hpre]
      dsimp only [π]
      exact Measure.prod_prod _ _
    rw [hprod_eq, show μ {0} = 1 by simp [μ], one_mul]
  have hπ_opt : IsOptimalCoupling sqDistCost π μ ν := by
    rw [isOptimalCoupling_iff]
    refine ⟨hπ_coup, fun σ hσ ↦ ?_⟩
    rw [huniq σ hσ]
  have hcost_fin : transportCost sqDistCost μ ν ≠ ∞ := by
    rw [← hπ_opt.lintegral_eq]
    dsimp only [π, μ]
    rw [lintegral_prod _ (measurable_sqDistCost.aemeasurable)]
    simp only [lintegral_dirac]
    have hle : ∫⁻ y, sqDistCost (0, y) ∂ν ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν := by
      refine lintegral_mono_ae ?_
      have hae : ∀ᵐ y ∂ν, y = -1 ∨ y = 1 := by
        rw [ae_iff]
        have hsub : {y : ℝ | ¬ (y = -1 ∨ y = 1)} = ({-1, 1} : Set ℝ)ᶜ := by ext; simp
        rw [hsub]
        dsimp only [ν]
        simp
      filter_upwards [hae] with y hy
      rcases hy with rfl | rfl <;> simp [sqDistCost_apply]
    exact ne_top_of_le_ne_top (by simp) hle
  refine ⟨hν_prob, erratum_dirac_denselyScatteredOnSupport, hπ_opt, hcost_fin, ?_⟩
  rintro ⟨T, hT_meas, hgraph⟩
  have h_single : π (({0} : Set ℝ) ×ˢ {T 0}) = 1 := by
    rw [hgraph, graphPlan_apply hT_meas
      ((measurableSet_singleton 0).prod (measurableSet_singleton (T 0)))]
    simp [μ]
  have h_prod : π (({0} : Set ℝ) ×ˢ {T 0}) = ν {T 0} := by
    dsimp only [π]; rw [Measure.prod_prod]; simp [μ]
  rw [h_prod] at h_single
  have hle_half : ν {T 0} ≤ 2⁻¹ := by
    dsimp only [ν]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases h1 : T 0 = -1
    · have h2 : T 0 ≠ 1 := by linarith
      rw [Set.indicator_of_mem (mem_singleton_iff.mpr h1.symm),
        Set.indicator_of_notMem (mem_singleton_iff.mpr.mt (fun heq ↦ h2 heq.symm))]
      simp
    · by_cases h2 : T 0 = 1
      · rw [Set.indicator_of_notMem (mem_singleton_iff.mpr.mt (fun heq ↦ h1 heq.symm)),
          Set.indicator_of_mem (mem_singleton_iff.mpr h2.symm)]
        simp
      · rw [Set.indicator_of_notMem (mem_singleton_iff.mpr.mt (fun heq ↦ h1 heq.symm)),
          Set.indicator_of_notMem (mem_singleton_iff.mpr.mt (fun heq ↦ h2 heq.symm))]
        simp
  have h1le : (1 : ℝ≥0∞) ≤ 2⁻¹ := h_single ▸ hle_half
  norm_num at h1le

end ErratumAtoms

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses (`thm:main1`, `thm:main2`, `cor:final`) -/

section IntendedDomainWitnesses

/-- **Joint intended-domain witness for `thm:main1` (`exists_unique_optimalPlan_and_map_of_lmtc`)**:
on `EuclideanSpace ℝ (Fin 2)` with `volume`, quadratic cost `sqDistCost`, and two genuinely
distinct absolutely continuous probability measures (uniform measure on `ball 0 1` and uniform
measure on `ball x₁ 1` with `x₁ = (1, 0)`), every hypothesis of
`exists_unique_optimalPlan_and_map_of_lmtc` holds simultaneously and yields a unique optimal
transport plan and Monge map. -/
theorem witness_main1_euclidean :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 2))),
      μ ≠ ν ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      μ ≪ (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      IsLocallyDoublingMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∧
      LowerSemicontinuous (sqDistCost (X := EuclideanSpace ℝ (Fin 2))) ∧
      SatisfiesLMTC (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (sqDistCost (X := EuclideanSpace ℝ (Fin 2))) ∧
      HasOptimalTransportPlan (sqDistCost (X := EuclideanSpace ℝ (Fin 2))) μ ν ∧
      (∃! π : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        IsOptimalCoupling sqDistCost π μ ν) ∧
      ∃ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        IsKantorovichOptimalTransportMap sqDistCost μ ν T ∧
        IsMongeMinimizer sqDistCost μ ν T := by
  let E := EuclideanSpace ℝ (Fin 2)
  let x₁ : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let B₀ : Set E := ball (0 : E) (1 / 2)
  let B₁ : Set E := ball x₁ (1 / 2)
  let c₀ : ℝ≥0∞ := volume B₀
  have hc₀_pos : 0 < c₀ := measure_ball_pos volume 0 (by norm_num)
  have hc₀_fin : c₀ ≠ ∞ := (measure_ball_lt_top (μ := volume)).ne
  have hc₁_eq : volume B₁ = c₀ := by
    dsimp only [B₁, B₀, c₀]
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  let μ : Measure E := c₀⁻¹ • (volume.restrict B₀)
  let ν : Measure E := c₀⁻¹ • (volume.restrict B₁)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hc₀_pos.ne' hc₀_fin⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hc₁_eq]
    exact ENNReal.inv_mul_cancel hc₀_pos.ne' hc₀_fin⟩
  have hμ_ne_ν : μ ≠ ν := by
    intro heq
    have hdisj_pt : Disjoint B₀ (ball x₁ (1 / 4)) := by
      rw [Set.disjoint_iff]
      intro y ⟨hy0, hy1⟩
      have hnorm : ‖x₁‖ = 1 := by
        dsimp only [x₁]
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two]
      have hle : dist x₁ 0 ≤ dist x₁ y + dist y 0 := dist_triangle _ _ _
      have hy1_dist : dist x₁ y < 1 / 4 := by
        rw [dist_comm]; exact mem_ball.mp hy1
      have hy0_dist : dist y 0 < 1 / 2 := mem_ball.mp hy0
      rw [dist_zero_right, hnorm] at hle
      linarith
    have hpos_v : 0 < ν (ball x₁ (1 / 4)) := by
      dsimp only [ν]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply isOpen_ball.measurableSet,
        inter_eq_left.mpr (ball_subset_ball (by norm_num))]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hc₀_fin)
        (measure_ball_pos volume x₁ (by norm_num)).ne'
    have h0_μ : μ (ball x₁ (1 / 4)) = 0 := by
      dsimp only [μ]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply isOpen_ball.measurableSet,
        inter_comm, hdisj_pt.inter_eq, measure_empty, mul_zero]
    rw [heq] at h0_μ
    exact hpos_v.ne' h0_μ
  have hμ_ac : μ ≪ (volume : Measure E) :=
    (Measure.restrict_le_self.absolutelyContinuous).smul_left _
  have hm_doub : IsLocallyDoublingMeasure (volume : Measure E) :=
    IsUnifLocDoublingMeasure.isLocallyDoublingMeasure volume
  have hc_lmtc : SatisfiesLMTC (volume : Measure E) (sqDistCost (X := E)) := by
    have hfun : (sqDistCost (X := E)) = fun p : E × E ↦ ENNReal.ofReal (‖p.1 - p.2‖ ^ 2) := by
      ext p; rw [sqDistCost_def, dist_eq_norm]
    rw [hfun]
    refine satisfiesLMTC_of_contDiff_twist_normed (fun _ ↦ sq_nonneg _) ?_ ?_
    · exact ((contDiff_norm_sq ℝ (n := 1)).comp (contDiff_fst.sub contDiff_snd))
    · intro x₀ y₁ y₂ heq
      have hderiv : ∀ y : E,
          fderiv ℝ (fun u : E ↦ ‖u - y‖ ^ 2) x₀ = (2 : ℝ) • innerSL ℝ (x₀ - y) := by
        intro y
        have hsub : HasFDerivAt (fun u : E ↦ u - y) (ContinuousLinearMap.id ℝ E) x₀ :=
          (hasFDerivAt_id x₀).sub_const y
        have hf : fderiv ℝ (fun u : E ↦ ‖u - y‖ ^ 2) x₀ =
            (2 : ℕ) • (innerSL ℝ (x₀ - y)).comp (ContinuousLinearMap.id ℝ E) :=
          hsub.norm_sq.fderiv
        rw [hf, ContinuousLinearMap.comp_id, two_smul, ← two_smul ℝ]
      change fderiv ℝ (fun u : E ↦ ‖u - y₁‖ ^ 2) x₀ = fderiv ℝ (fun u : E ↦ ‖u - y₂‖ ^ 2) x₀ at heq
      rw [hderiv y₁, hderiv y₂] at heq
      have h_in : innerSL ℝ (x₀ - y₁) = innerSL ℝ (x₀ - y₂) :=
        smul_right_injective _ two_ne_zero heq
      have h_eq : x₀ - y₁ = x₀ - y₂ := by
        rw [← sub_eq_zero]
        have hnorm0 : ‖(x₀ - y₁) - (x₀ - y₂)‖ = 0 := by
          rw [← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, inner_sub_left]
          have hv := DFunLike.congr_fun h_in ((x₀ - y₁) - (x₀ - y₂))
          simp only [innerSL_apply_apply] at hv
          linarith
        exact norm_eq_zero.mp hnorm0
      exact sub_right_injective h_eq
  have hopt : HasOptimalTransportPlan (sqDistCost (X := E)) μ ν := by
    have hfin_prod : transportCost (sqDistCost (X := E)) μ ν ≠ ∞ := by
      have hle : transportCost (sqDistCost (X := E)) μ ν ≤
          ∫⁻ p, sqDistCost p ∂(μ.prod ν) :=
        transportCost_le_lintegral (isCoupling_prod μ ν) _
      refine ne_top_of_le_ne_top (by norm_num : (9 : ℝ≥0∞) ≠ ∞) (hle.trans ?_)
      have hsupp_bnd : ∀ᵐ p ∂(μ.prod ν), sqDistCost p ≤ 9 := by
        have hae1 : ∀ᵐ x ∂μ, x ∈ B₀ := by
          rw [ae_iff]; dsimp only [μ]
          have hinter : {a | a ∉ B₀} ∩ B₀ = ∅ := by ext a; simp
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply' isOpen_ball.measurableSet,
            hinter, measure_empty, mul_zero]
        have hae2 : ∀ᵐ y ∂ν, y ∈ B₁ := by
          rw [ae_iff]; dsimp only [ν]
          have hinter : {a | a ∉ B₁} ∩ B₁ = ∅ := by ext a; simp
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply' isOpen_ball.measurableSet,
            hinter, measure_empty, mul_zero]
        have hae1_p : ∀ᵐ p : E × E ∂(μ.prod ν), p.1 ∈ B₀ :=
          ae_of_ae_map measurable_fst.aemeasurable
            (by rwa [Measure.map_fst_prod, measure_univ, one_smul])
        have hae2_p : ∀ᵐ p : E × E ∂(μ.prod ν), p.2 ∈ B₁ :=
          ae_of_ae_map measurable_snd.aemeasurable
            (by rwa [Measure.map_snd_prod, measure_univ, one_smul])
        have hnorm_x1 : ‖x₁‖ = 1 := by
          dsimp only [x₁]; rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
        filter_upwards [hae1_p, hae2_p] with p hp1 hp2
        rw [sqDistCost_def]
        have hdist_le : dist p.1 p.2 ≤ 3 := by
          have htri1 : dist p.1 p.2 ≤ dist p.1 x₁ + dist x₁ p.2 := dist_triangle p.1 x₁ p.2
          have htri2 : dist p.1 x₁ ≤ dist p.1 0 + dist 0 x₁ := dist_triangle p.1 0 x₁
          have h1 : dist p.1 0 < 1 / 2 := mem_ball.mp hp1
          have h2 : dist 0 x₁ = 1 := by rw [dist_zero_left, hnorm_x1]
          have h3 : dist x₁ p.2 < 1 / 2 := by rw [dist_comm]; exact mem_ball.mp hp2
          linarith
        calc ENNReal.ofReal (dist p.1 p.2 ^ 2)
            ≤ ENNReal.ofReal ((3 : ℝ) ^ 2) :=
              ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [dist_nonneg (x := p.1) (y := p.2)])
                hdist_le)
          _ = 9 := by norm_num
      calc ∫⁻ p, sqDistCost p ∂(μ.prod ν)
          ≤ ∫⁻ _, (9 : ℝ≥0∞) ∂(μ.prod ν) := lintegral_mono_ae hsupp_bnd
        _ = 9 := by simp [measure_univ]
    obtain ⟨π, hπ⟩ := exists_isOptimalCoupling μ ν lowerSemicontinuous_sqDistCost
    exact ⟨hfin_prod, π, hπ⟩
  obtain ⟨huniq, T, hTk, hTm, _, _⟩ :=
    exists_unique_optimalPlan_and_map_of_lmtc hm_doub lowerSemicontinuous_sqDistCost hc_lmtc hμ_ac
      hopt
  exact ⟨μ, ν, hμ_ne_ν, hμ_prob, hν_prob, hμ_ac, hm_doub, lowerSemicontinuous_sqDistCost,
    hc_lmtc, hopt, huniq, T, hTk, hTm⟩

/-- **Joint intended-domain witness for `thm:main2` and `cor:final`**: all hypotheses of
`exists_unique_optimalPlan_and_map_of_nonbranching_ac_locallyDoubling` and
`exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered_p2` hold simultaneously on
`EuclideanSpace ℝ (Fin 2)` with `volume`, `isLocallyUniformlyNonBranching_euclideanSpace 2`, and
distinct normalized compactly-supported `L²` absolutely continuous probability measures. -/
theorem witness_main2_euclidean :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 2))),
      μ ≠ ν ∧
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      IsDenselyScattered μ ∧
      HasFiniteMoment 2 μ ∧ HasFiniteMoment 2 ν ∧
      IsLocallyUniformlyNonBranching (EuclideanSpace ℝ (Fin 2)) ∧
      (∃! π : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
        IsOptimalCoupling sqDistCost π μ ν) ∧
      ∃ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        IsKantorovichOptimalTransportMap sqDistCost μ ν T ∧
        IsMongeMinimizer sqDistCost μ ν T := by
  let E := EuclideanSpace ℝ (Fin 2)
  let x₁ : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let B₀ : Set E := ball (0 : E) (1 / 2)
  let B₁ : Set E := ball x₁ (1 / 2)
  let c₀ : ℝ≥0∞ := volume B₀
  have hc₀_pos : 0 < c₀ := measure_ball_pos volume 0 (by norm_num)
  have hc₀_fin : c₀ ≠ ∞ := (measure_ball_lt_top (μ := volume)).ne
  have hc₁_eq : volume B₁ = c₀ := by
    dsimp only [B₁, B₀, c₀]
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
  let μ : Measure E := c₀⁻¹ • (volume.restrict B₀)
  let ν : Measure E := c₀⁻¹ • (volume.restrict B₁)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hc₀_pos.ne' hc₀_fin⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hc₁_eq]
    exact ENNReal.inv_mul_cancel hc₀_pos.ne' hc₀_fin⟩
  have hμ_ne_ν : μ ≠ ν := by
    intro heq
    have hdisj_pt : Disjoint B₀ (ball x₁ (1 / 4)) := by
      rw [Set.disjoint_iff]
      intro y ⟨hy0, hy1⟩
      have hnorm : ‖x₁‖ = 1 := by
        dsimp only [x₁]; rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
      have hle : dist x₁ 0 ≤ dist x₁ y + dist y 0 := dist_triangle _ _ _
      have hy1_dist : dist x₁ y < 1 / 4 := by
        rw [dist_comm]; exact mem_ball.mp hy1
      have hy0_dist : dist y 0 < 1 / 2 := mem_ball.mp hy0
      rw [dist_zero_right, hnorm] at hle
      linarith
    have hpos_v : 0 < ν (ball x₁ (1 / 4)) := by
      dsimp only [ν]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply isOpen_ball.measurableSet,
        inter_eq_left.mpr (ball_subset_ball (by norm_num))]
      exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hc₀_fin)
        (measure_ball_pos volume x₁ (by norm_num)).ne'
    have h0_μ : μ (ball x₁ (1 / 4)) = 0 := by
      dsimp only [μ]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply isOpen_ball.measurableSet,
        inter_comm, hdisj_pt.inter_eq, measure_empty, mul_zero]
    rw [heq] at h0_μ
    exact hpos_v.ne' h0_μ
  have hμ_ac : μ ≪ (volume : Measure E) :=
    (Measure.restrict_le_self.absolutelyContinuous).smul_left _
  have hm_doub : IsLocallyDoublingMeasure (volume : Measure E) :=
    IsUnifLocDoublingMeasure.isLocallyDoublingMeasure volume
  have hds : IsDenselyScattered μ := isDenselyScattered_of_ac_locallyDoubling hm_doub hμ_ac
  have hnb : IsLocallyUniformlyNonBranching E := isLocallyUniformlyNonBranching_euclideanSpace 2
  have hμ2 : HasFiniteMoment 2 μ := by
    have hae : ∀ᵐ x ∂μ, x ∈ B₀ := by
      rw [ae_iff]; dsimp only [μ]
      have hinter : {a | a ∉ B₀} ∩ B₀ = ∅ := by ext a; simp
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply' isOpen_ball.measurableSet,
        hinter, measure_empty, mul_zero]
    exact hasFiniteMoment_of_ae_mem_of_isBounded (0 : E) isBounded_ball hae
  have hν2 : HasFiniteMoment 2 ν := by
    have hae : ∀ᵐ y ∂ν, y ∈ B₁ := by
      rw [ae_iff]; dsimp only [ν]
      have hinter : {a | a ∉ B₁} ∩ B₁ = ∅ := by ext a; simp
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply' isOpen_ball.measurableSet,
        hinter, measure_empty, mul_zero]
    exact hasFiniteMoment_of_ae_mem_of_isBounded x₁ isBounded_ball hae
  obtain ⟨huniq, T, hTk, hTm, _, _⟩ :=
    exists_unique_optimalPlan_and_map_of_nonbranching_denselyScattered_p2 hnb hds hμ2 hν2
  exact ⟨μ, ν, hμ_ne_ν, hμ_prob, hν_prob, hds, hμ2, hν2, hnb, huniq, T, hTk, hTm⟩

end IntendedDomainWitnesses

end Papers.arxiv_2410_22567
