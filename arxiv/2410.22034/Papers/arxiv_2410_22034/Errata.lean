module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Marks, Dino Rossegger, Theodore
   Slaman, "Hausdorff dimension and countable Borel equivalence relations", arXiv:2410.22034,
   https://arxiv.org/abs/2410.22034, DOI: https://doi.org/10.1090/proc/17496. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2410_22034.ComeagerAntichain
public import Papers.arxiv_2410_22034.GaugesAndMeasure

import Mathlib.Analysis.Convex.Segment

/-!
# Counterexamples and Source Discrepancy Witnesses for arXiv:2410.22034

This module provides compiling counterexamples under standard Lean axioms for
mathematical discrepancies in the compiled LaTeX source of Marks, Rossegger, and Slaman,
*Hausdorff dimension and countable Borel equivalence relations* (arXiv:2410.22034):

1. **Proposed gauge `t ↦ t ^ (1 - 1 / t)`**: proves `tendsto_rpow_one_sub_inv_atTop`
   (blowing up to $+\infty$ as $t \to 0^+$) and `not_isGauge_rpow_one_sub_inv`, together with
   non-monotonicity on $[0, \infty)$, and contrasts with the repaired gauge `logGauge` from
   `GaugesAndMeasure.lean`.
2. **Unit segment `[0, 1]` vs. unit cube `[0, 1]^n` in `ℝ^n`**: defines `unitSegmentInRn n`
   along the first coordinate axis in `EuclideanSpace ℝ (Fin n)` and proves that for every
   `n ≥ 2` and every `A ⊆ unitSegmentInRn n`, `dimH A ≤ 1` (hence `dimH A ≠ n`) and
   `gaugeHausdorffMeasure (fun t ↦ t ^ ((n : ℝ) - 1 / 2)) A = 0` even though
   `t ↦ t ^ ((n : ℝ) - 1 / 2)` is a gauge function of lower order than `t ↦ t ^ n`.
3. **Interleaving map `interleave2` and empty-set strict inequalities**: defines `interleave2`
   on `ℕ → Bool` into `Fin 2 → (ℕ → Bool)` (with the sup metric), proves
   `diam_wordCylinder_false` (`1/2`),
   `diam_image_interleave2_wordCylinder_false` (`1 > (1/2)^(1/2)`),
   and `not_single_cover_interleave2_wordCylinder_false` (no single set of diameter `< 1` covers
   the image, so at least $2$ covering sets are required), and proves `not_strict_lt_zero_gauge`
   showing that strict inequalities $0 < H^g(\emptyset)$ fail on $\emptyset$.
4. **Prefix-incompatibility condition in generic tree construction**: exhibits an explicit witness
   (`comeager_good_short_n_witness` and `comeager_good_short_n_empties_treeBranches_inter`)
   showing that requiring only $n > k'$ without $n \ge |s|$ fails to keep modified nodes
   incompatible with $s$, and proves the repaired prefix-exclusion lemma
   `not_isPrefix_of_length_le_of_not_isPrefix`.

## Main declarations

- `tendsto_rpow_one_sub_inv_atTop`, `not_isGauge_rpow_one_sub_inv`,
  `not_monotoneOn_rpow_one_sub_inv`
- `unitSegmentInRn`, `unitSegmentInRn_def`, `mem_unitSegmentInRn_iff`, `dimH_unitSegmentInRn`,
  `dimH_le_one_of_subset_unitSegmentInRn`, `dimH_ne_of_subset_unitSegmentInRn`,
  `isGauge_rpow_sub_half`, `higherOrder_rpow_sub_half`,
  `gaugeHausdorffMeasure_eq_zero_of_subset_unitSegmentInRn`
- `interleave2`, `interleave2_def`, `interleave2_apply`, `diam_wordCylinder_false`,
  `diam_image_interleave2_wordCylinder_false`, `not_single_cover_interleave2_wordCylinder_false`,
  `two_le_card_of_cover_interleave2_wordCylinder_false`, `not_strict_lt_zero_gauge`,
  `not_strict_ineq_cantortounit_empty`
- `comeager_good_short_n_witness`, `comeager_good_short_n_empties_treeBranches_inter`,
  `not_isPrefix_of_length_le_of_not_isPrefix`

## Source correspondence

- `main.tex`:
  - Proof of `thm:bigthm` (lines 494–495): `tendsto_rpow_one_sub_inv_atTop`,
    `not_isGauge_rpow_one_sub_inv`, `not_monotoneOn_rpow_one_sub_inv`.
  - Statement and proof of `cor:unitinterval` (lines 612, 622): `unitSegmentInRn`,
    `dimH_le_one_of_subset_unitSegmentInRn`, `dimH_ne_of_subset_unitSegmentInRn`,
    `gaugeHausdorffMeasure_eq_zero_of_subset_unitSegmentInRn`.
  - Proof of `prop:cantortounit` (lines 590–593): `interleave2`, `diam_wordCylinder_false`,
    `diam_image_interleave2_wordCylinder_false`, `not_single_cover_interleave2_wordCylinder_false`,
    `not_strict_lt_zero_gauge`.
  - Proof of `lem:comeager_good` (line 432): `comeager_good_short_n_witness`,
    `comeager_good_short_n_empties_treeBranches_inter`,
    `not_isPrefix_of_length_le_of_not_isPrefix`.
-/

open Filter MeasureTheory PiNat Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_22034

open scoped Papers.arxiv_2410_22034

@[expose] public section

/-! ### Failure of the Proposed Gauge `t ↦ t ^ (1 - 1 / t)` -/

section ProposedGaugeCounterexample

/-- As $t \to 0^+$, the function $t \mapsto t^{1 - 1/t}$ diverges to $+\infty$. -/
theorem tendsto_rpow_one_sub_inv_atTop :
    Filter.Tendsto (fun t : ℝ ↦ t ^ (1 - 1 / t)) (𝓝[>] 0) Filter.atTop := by
  have hexp_mul :
      Filter.Tendsto (fun t : ℝ ↦ Real.log t * (1 - 1 / t)) (𝓝[>] 0) Filter.atTop := by
    have hinv_sub : Filter.Tendsto (fun t : ℝ ↦ 1 / t - 1) (𝓝[>] 0) Filter.atTop := by
      simpa [one_div, sub_eq_add_neg] using
        tendsto_inv_nhdsGT_zero.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    refine tendsto_atTop_mono' _ ?_ hinv_sub
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with t ht
    have ht0 : 0 < t := ht.1
    have hlt_exp : t ≤ Real.exp (-1) := ht.2.le
    have hexp_lt : Real.exp (-1) < 1 := by simp [Real.exp_lt_one_iff]
    have ht1 : t < 1 := ht.2.trans hexp_lt
    have hlog : Real.log t ≤ -1 := by
      simpa [Real.log_exp] using Real.log_le_log ht0 hlt_exp
    have hone_div : 1 < 1 / t := one_lt_one_div ht0 ht1
    nlinarith
  have htend :
      Filter.Tendsto (fun t : ℝ ↦ Real.exp (Real.log t * (1 - 1 / t))) (𝓝[>] 0) Filter.atTop :=
    Real.tendsto_exp_atTop.comp hexp_mul
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (Real.rpow_def_of_pos ht (1 - 1 / t)).symm

/-- The function $t \mapsto t^{1 - 1/t}$ is not a gauge function. -/
theorem not_isGauge_rpow_one_sub_inv :
    ¬ IsGauge (fun t : ℝ ↦ t ^ (1 - 1 / t)) := by
  intro hg
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t ^ (1 - 1 / t) < 1 :=
    hg.tendsto_zero.eventually (gt_mem_nhds zero_lt_one)
  have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0, (1 : ℝ) < t ^ (1 - 1 / t) :=
    tendsto_rpow_one_sub_inv_atTop.eventually_gt_atTop 1
  obtain ⟨t, ht_lt, ht_gt⟩ := (hlt.and hgt).exists
  linarith

/-- Moreover, $t \mapsto t^{1 - 1/t}$ is not monotone on $[0, \infty)$: at $t = 1/2$ it equals
$2$, whereas at $t = 1$ it equals $1$. -/
theorem not_monotoneOn_rpow_one_sub_inv :
    ¬ MonotoneOn (fun t : ℝ ↦ t ^ (1 - 1 / t)) (Set.Ici 0) := by
  intro hmono
  have hle := hmono (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hhalf : (1 / 2 : ℝ) ^ (1 - 1 / (1 / 2 : ℝ)) = 2 := by
    norm_num [Real.rpow_neg_one]
  have hone : (1 : ℝ) ^ (1 - 1 / (1 : ℝ)) = 1 := by norm_num
  linarith

/-- Witness showing that `logGauge` satisfies all requirements needed to prove Hausdorff
dimension $1$ for smooth subsets and antichains: `IsGauge logGauge`, `logGauge ≺ id`, and
`(· ^ s) ≺ logGauge` for all $0 < s < 1$. -/
theorem logGauge_witness :
    IsGauge logGauge ∧ HigherOrder logGauge id ∧
      ∀ s : ℝ, 0 < s → s < 1 → HigherOrder (fun t : ℝ ↦ t ^ s) logGauge :=
  ⟨isGauge_logGauge, higherOrder_logGauge_id, fun _ _ hs1 ↦ higherOrder_rpow_logGauge hs1⟩

end ProposedGaugeCounterexample

/-! ### Unit Segment vs. Unit Cube in `ℝ^n` -/

section UnitSegmentInRn

/-- The closed unit interval $[0, 1]$ embedded along the first coordinate axis of
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) when $0 < n$ (and empty for $n = 0$). -/
def unitSegmentInRn (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  if hn : 0 < n then
    {x | x ⟨0, hn⟩ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i : Fin n, i ≠ ⟨0, hn⟩ → x i = 0}
  else
    ∅

/-- Definitional unfolding of `unitSegmentInRn`. -/
theorem unitSegmentInRn_def (n : ℕ) :
    unitSegmentInRn n =
      if hn : 0 < n then
        {x | x ⟨0, hn⟩ ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i : Fin n, i ≠ ⟨0, hn⟩ → x i = 0}
      else
        ∅ :=
  rfl

/-- Membership characterization of `unitSegmentInRn n` for positive `n`. -/
@[simp, grind =]
theorem mem_unitSegmentInRn_iff {n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitSegmentInRn n ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i : Fin n, i ≠ 0 → x i = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hzero : (⟨0, hn⟩ : Fin n) = 0 := rfl
  simp [unitSegmentInRn_def, hn, hzero]

private lemma unitSegmentInRn_eq_segment {n : ℕ} (hn : 0 < n) :
    unitSegmentInRn n =
      segment ℝ (0 : EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) := by
  rw [unitSegmentInRn_def, dite_eq_left hn, segment_eq_image]
  ext x
  simp only [mem_ofPred_eq, mem_image, smul_zero, zero_add]
  constructor
  · rintro ⟨hx0, hx_rest⟩
    refine ⟨x ⟨0, hn⟩, hx0, ?_⟩
    ext i
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      simp
    · simp [hi, hx_rest i hi]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, fun i hi ↦ ?_⟩
    · simpa [PiLp.smul_apply, PiLp.single_apply] using ht
    · simp [PiLp.smul_apply, hi]

/-- For every $n > 0$, `unitSegmentInRn n` has Hausdorff dimension $1$. -/
theorem dimH_unitSegmentInRn {n : ℕ} (hn : 0 < n) :
    dimH (unitSegmentInRn n) = 1 := by
  rw [unitSegmentInRn_eq_segment hn]
  refine Real.dimH_segment ?_
  intro h0
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h0
  simp [PiLp.zero_apply] at hcoord

/-- Every subset $A \subseteq \mathrm{unitSegmentInRn}\,n$ has Hausdorff dimension at most $1$. -/
theorem dimH_le_one_of_subset_unitSegmentInRn {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ unitSegmentInRn n) :
    dimH A ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : A = ∅ := Set.eq_empty_of_subset hA (by simp [unitSegmentInRn_def])
    simp [hemp]
  · exact (dimH_mono hA).trans_eq (dimH_unitSegmentInRn hn)

/-- For every $n \ge 2$ and every subset $A \subseteq \mathrm{unitSegmentInRn}\,n$, the Hausdorff
dimension of $A$ cannot equal $n$. -/
theorem dimH_ne_of_subset_unitSegmentInRn {n : ℕ} (hn : 2 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ unitSegmentInRn n) :
    dimH A ≠ (n : ℝ≥0∞) := by
  intro heq
  have hle : (n : ℝ≥0∞) ≤ 1 := heq ▸ dimH_le_one_of_subset_unitSegmentInRn hA
  have hnat : n ≤ 1 := by exact_mod_cast hle
  omega

/-- For $n \ge 2$, the power function $t \mapsto t^{n - 1/2}$ is a gauge function. -/
theorem isGauge_rpow_sub_half {n : ℕ} (hn : 2 ≤ n) :
    IsGauge (fun t : ℝ ↦ t ^ ((n : ℝ) - 1 / 2)) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact isGauge_rpow (by linarith)

/-- For every $n : \mathbb{N}$, the function $t \mapsto t^{n - 1/2}$ has strictly lower order
than $t \mapsto t^n$ as $t \to 0^+$. -/
theorem higherOrder_rpow_sub_half (n : ℕ) :
    HigherOrder (fun t : ℝ ↦ t ^ ((n : ℝ) - 1 / 2)) (fun t : ℝ ↦ t ^ n) := by
  rw [higherOrder_iff]
  have hev : (fun t : ℝ ↦ t ^ n / t ^ ((n : ℝ) - 1 / 2)) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ t ^ (1 / 2 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← Real.rpow_natCast t n, ← Real.rpow_sub ht]
    congr 1
    ring
  refine Filter.Tendsto.congr' hev.symm ?_
  have htend := ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using htend

/-- For $n \ge 2$, the gauge $g(t) = t^{n - 1/2}$ satisfies $g \prec (t \mapsto t^n)$, yet
$H^g(A) = 0$ for every subset $A \subseteq \mathrm{unitSegmentInRn}\,n$. -/
theorem gaugeHausdorffMeasure_eq_zero_of_subset_unitSegmentInRn {n : ℕ} (hn : 2 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ unitSegmentInRn n) :
    gaugeHausdorffMeasure (fun t : ℝ ↦ t ^ ((n : ℝ) - 1 / 2)) A = 0 := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs_pos : (0 : ℝ) < (n : ℝ) - 1 / 2 := by linarith
  let s : ℝ≥0 := ⟨(n : ℝ) - 1 / 2, hs_pos.le⟩
  have hs_coe : (s : ℝ) = (n : ℝ) - 1 / 2 := rfl
  have hdim_lt : dimH A < (s : ℝ≥0∞) := by
    refine (dimH_le_one_of_subset_unitSegmentInRn hA).trans_lt ?_
    have h1_lt : (1 : ℝ≥0) < s := by
      rw [← NNReal.coe_lt_coe, hs_coe, NNReal.coe_one]
      linarith
    simpa using (ENNReal.coe_lt_coe.mpr h1_lt)
  have hnull : μH[(n : ℝ) - 1 / 2] A = 0 := by
    simpa [hs_coe] using hausdorffMeasure_of_dimH_lt hdim_lt
  rw [gaugeHausdorffMeasure_rpow hs_pos]
  exact hnull

end UnitSegmentInRn

/-! ### Interleaving Map and Strict Inequalities on `∅` -/

section InterleavingAndStrictIneq

/-- The 2-coordinate bit-interleaving splitting map $j_2 : 2^\omega \to (2^\omega)^2$ defined
by $j_2(x)_i(k) = x(2k + i)$. -/
def interleave2 (x : ℕ → Bool) : Fin 2 → (ℕ → Bool) :=
  fun i k ↦ x (2 * k + i.1)

/-- Definitional unfolding of `interleave2`. -/
theorem interleave2_def (x : ℕ → Bool) :
    interleave2 x = fun i k ↦ x (2 * k + i.1) :=
  rfl

/-- Evaluation of `interleave2`. -/
@[simp, grind =]
theorem interleave2_apply (x : ℕ → Bool) (i : Fin 2) (k : ℕ) :
    interleave2 x i k = x (2 * k + i.1) :=
  rfl

private lemma isBounded_fin_cantor (S : Set (Fin 2 → (ℕ → Bool))) :
    Bornology.IsBounded S := by
  refine Metric.isBounded_iff.mpr ⟨1, fun a _ b _ ↦ ?_⟩
  exact (dist_pi_le_iff zero_le_one).mpr fun i ↦ PiNat.dist_le_one (a i) (b i)

private lemma dist_interleave2_prependWord_false :
    dist (interleave2 (PiNat.prependWord [false] (fun _ ↦ false)))
      (interleave2 (PiNat.prependWord [false] (fun _ ↦ true))) = 1 := by
  let x₀ : ℕ → Bool := PiNat.prependWord [false] (fun _ ↦ false)
  let x₁ : ℕ → Bool := PiNat.prependWord [false] (fun _ ↦ true)
  have hle : dist (interleave2 x₀) (interleave2 x₁) ≤ 1 :=
    (dist_pi_le_iff zero_le_one).mpr fun i ↦ PiNat.dist_le_one _ _
  have hne : interleave2 x₀ 1 ≠ interleave2 x₁ 1 := by
    intro heq
    have h0 := congrFun heq 0
    simp [x₀, x₁, PiNat.prependWord_apply_of_le] at h0
  have hfd : PiNat.firstDiff (interleave2 x₀ 1) (interleave2 x₁ 1) = 0 := by
    by_contra h0
    have hlt : 0 < PiNat.firstDiff (interleave2 x₀ 1) (interleave2 x₁ 1) := Nat.pos_of_ne_zero h0
    have hEq := PiNat.apply_eq_of_lt_firstDiff hlt
    simp [x₀, x₁, PiNat.prependWord_apply_of_le] at hEq
  have hcoord : dist (interleave2 x₀ 1) (interleave2 x₁ 1) = 1 := by
    rw [PiNat.dist_eq_of_ne hne, hfd, pow_zero]
  have hge : 1 ≤ dist (interleave2 x₀) (interleave2 x₁) :=
    hcoord ▸ dist_le_pi_dist (interleave2 x₀) (interleave2 x₁) 1
  exact le_antisymm hle hge

/-- The basic cylinder `[false]` in Cantor space has diameter `1 / 2`. -/
theorem diam_wordCylinder_false :
    Metric.diam (PiNat.wordCylinder [false]) = 1 / 2 := by
  simp

/-- The image of `[false]` under `interleave2` in `(Fin 2 → (ℕ → Bool), Pi.metricSpace)` has
diameter `1`. -/
theorem diam_image_interleave2_wordCylinder_false :
    Metric.diam (interleave2 '' PiNat.wordCylinder [false]) = 1 := by
  have hle : Metric.diam (interleave2 '' PiNat.wordCylinder [false]) ≤ 1 := by
    refine Metric.diam_le_of_forall_dist_le zero_le_one fun a _ b _ ↦ ?_
    exact (dist_pi_le_iff zero_le_one).mpr fun i ↦ PiNat.dist_le_one (a i) (b i)
  have hx₀ : PiNat.prependWord [false] (fun _ ↦ false) ∈ PiNat.wordCylinder [false] :=
    PiNat.prependWord_mem_wordCylinder [false] _
  have hx₁ : PiNat.prependWord [false] (fun _ ↦ true) ∈ PiNat.wordCylinder [false] :=
    PiNat.prependWord_mem_wordCylinder [false] _
  have hge : 1 ≤ Metric.diam (interleave2 '' PiNat.wordCylinder [false]) := by
    rw [← dist_interleave2_prependWord_false]
    exact Metric.dist_le_diam_of_mem (isBounded_fin_cantor _) ⟨_, hx₀, rfl⟩ ⟨_, hx₁, rfl⟩
  exact le_antisymm hle hge

/-- Consequently, `diam (interleave2 '' [false]) = 1` strictly exceeds
`h (diam [false]) = (1 / 2) ^ (1 / 2)`. -/
theorem rpow_half_lt_diam_image_interleave2_wordCylinder_false :
    (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < Metric.diam (interleave2 '' PiNat.wordCylinder [false]) := by
  rw [diam_image_interleave2_wordCylinder_false]
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- No single set of diameter strictly less than `1` can cover
`interleave2 '' PiNat.wordCylinder [false]`. -/
theorem not_single_cover_interleave2_wordCylinder_false :
    ¬ ∃ U : Set (Fin 2 → (ℕ → Bool)),
      interleave2 '' PiNat.wordCylinder [false] ⊆ U ∧ Metric.diam U < 1 := by
  rintro ⟨U, hU, hdiam⟩
  have hx₀ : interleave2 (PiNat.prependWord [false] (fun _ ↦ false)) ∈ U :=
    hU ⟨_, PiNat.prependWord_mem_wordCylinder [false] _, rfl⟩
  have hx₁ : interleave2 (PiNat.prependWord [false] (fun _ ↦ true)) ∈ U :=
    hU ⟨_, PiNat.prependWord_mem_wordCylinder [false] _, rfl⟩
  have hle : 1 ≤ Metric.diam U := by
    rw [← dist_interleave2_prependWord_false]
    exact Metric.dist_le_diam_of_mem (isBounded_fin_cantor U) hx₀ hx₁
  linarith

/-- Any finite cover of `interleave2 '' PiNat.wordCylinder [false]` by sets of diameter strictly
less than `1` must contain at least `2` sets. -/
theorem two_le_card_of_cover_interleave2_wordCylinder_false
    (𝒞 : Finset (Set (Fin 2 → (ℕ → Bool))))
    (hcov : interleave2 '' PiNat.wordCylinder [false] ⊆ ⋃ U ∈ 𝒞, U)
    (hdiam : ∀ U ∈ 𝒞, Metric.diam U < 1) :
    2 ≤ 𝒞.card := by
  by_contra hlt
  have hle : 𝒞.card ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [Finset.card_eq_zero.mp h0] at hcov
    have hx₀ := hcov ⟨_, PiNat.prependWord_mem_wordCylinder [false] (fun _ ↦ false), rfl⟩
    simp at hx₀
  · obtain ⟨U, hU_eq⟩ := Finset.card_eq_one.mp h1
    subst hU_eq
    refine not_single_cover_interleave2_wordCylinder_false ⟨U, ?_, hdiam U (by simp)⟩
    simpa using hcov

/-- No gauge Hausdorff measure assigns strictly positive mass to `∅`, refuting strict lower bounds
of the form `0 < H^g(∅)` on the empty set. -/
theorem not_strict_lt_zero_gauge (g : ℝ → ℝ) :
    ¬ (0 < gaugeHausdorffMeasure g (∅ : Set (ℕ → Bool))) := by
  simp

/-- Any strict two-sided comparison $k_1 H^g(B) < H^{g \circ h}(f(B)) < k_2 H^g(B)$ fails on
$B = \emptyset$. -/
theorem not_strict_ineq_cantortounit_empty (k₁ k₂ : ℝ) (g h : ℝ → ℝ)
    (f : (ℕ → Bool) → Fin 2 → (ℕ → Bool)) :
    ¬ (ENNReal.ofReal k₁ * gaugeHausdorffMeasure g (∅ : Set (ℕ → Bool)) <
        gaugeHausdorffMeasure (g ∘ h) (f '' ∅) ∧
      gaugeHausdorffMeasure (g ∘ h) (f '' ∅) <
        ENNReal.ofReal k₂ * gaugeHausdorffMeasure g (∅ : Set (ℕ → Bool))) := by
  simp

end InterleavingAndStrictIneq

/-! ### Prefix-Incompatibility Condition in `lem:comeager_good` -/

section ComeagerGoodPrefixGap

/-- Explicit witness showing that requiring only $k' < n$ without $|s| \le n$ fails to make
length-$n$ words non-extending $s$ incompatible with $s$: for
$s = [\mathrm{false}, \mathrm{false}]$, $k' = 0$, $n = 1 > k'$, and $t = [\mathrm{false}]$, we
have $|t| = n$ and $\neg(s \sqsubseteq t)$, yet $t \sqsubseteq s$. -/
theorem comeager_good_short_n_witness :
    ∃ (s t : List Bool) (k' n : ℕ),
      k' < n ∧ t.length = n ∧ ¬ (s <+: t) ∧ t <+: s :=
  ⟨[false, false], [false], 0, 1, by decide, rfl, by decide, by decide⟩

/-- Semantic consequence for forced binary trees: with $s = [\mathrm{false}, \mathrm{false}]$,
infinite forced set $A = [1, \infty)$, and $n = 1 \in A$ satisfying $n > k' = 0$ but
$n < |s| = 2$, flipping $y(t)$ on $\{t : |t| = n \land \neg(s \sqsubseteq t)\}$ alters
$y([\mathrm{false}])$ and collapses $[T_{A, y}] \cap [s]$ from nonempty to empty. -/
theorem comeager_good_short_n_empties_treeBranches_inter :
    let s : List Bool := [false, false]
    let A : Set ℕ := Set.Ici 1
    let y₀ : List Bool → Bool := fun _ ↦ false
    let y₁ : List Bool → Bool := fun t ↦ if t.length = 1 ∧ ¬ (s <+: t) then true else y₀ t
    A.Infinite ∧ 1 ∈ A ∧ (0 : ℕ) < 1 ∧
      (treeBranches A y₀ ∩ PiNat.wordCylinder s).Nonempty ∧
      treeBranches A y₁ ∩ PiNat.wordCylinder s = ∅ := by
  dsimp only
  refine ⟨Set.Ici_infinite 1, Set.mem_Ici.mpr le_rfl, Nat.zero_lt_one, ?_, ?_⟩
  · refine ⟨fun _ ↦ false, fun n _ ↦ rfl, PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩
    rcases i with _ | _ | i
    · rfl
    · rfl
    · simp at hi
  · refine eq_empty_of_forall_notMem fun x ⟨hx_br, hx_cyl⟩ ↦ ?_
    have hx1 : x 1 = false := PiNat.mem_wordCylinder_iff.mp hx_cyl 1 (by decide)
    have hres1 : (PiNat.res x 1).reverse = [false] := by
      have hx0 : x 0 = false := PiNat.mem_wordCylinder_iff.mp hx_cyl 0 (by decide)
      simp [PiNat.res, hx0]
    have hbr1 : x 1 = true := by
      simpa [hres1] using hx_br 1 (Set.mem_Ici.mpr le_rfl)
    exact Bool.false_ne_true (hx1.symm.trans hbr1)

/-- Repaired prefix-incompatibility lemma: once $|s| \le |t|$ (as ensured by choosing
$n \ge \max (k' + 1)\,|s|$), $\neg(s \sqsubseteq t)$ rules out $t \sqsubseteq s$ as well, so
$t$ and $s$ have disjoint cylinders. -/
theorem not_isPrefix_of_length_le_of_not_isPrefix {s t : List Bool}
    (hlen : s.length ≤ t.length) (hns : ¬ (s <+: t)) : ¬ (t <+: s) := by
  intro hts
  exact hns (hts.eq_of_length_le hlen ▸ List.prefix_refl t)

end ComeagerGoodPrefixGap

end

end Papers.arxiv_2410_22034
