module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08479.CircleExcursion

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Circle $p$-Variation, Variation Index, and Hölder Re-parametrization

This module formalizes the circle $p$-variation $V^p(f)$, the variation index $I(f)$, and
Proposition 2.6(2) from Section 2.1 of Gröger and Troscheit
(*On continuum real trees of circle maps and their graphs*, `arXiv:2401.08479`), constructing an
explicit circle homeomorphism $\tau \in \mathrm{Homeo}(\mathbb{S}^1)$ such that $f \circ \tau$ is
$(1/p)$-Hölder whenever $V^p(f) < \infty$.

## Main declarations

- `Papers.arxiv_2401_08479.circlePVariation`: the $p$-variation $V^p(f) = \|f\|_p^p$ of a
  continuous circle map $f \in C(\mathbb{S}^1)$ via its canonical excursion shift.
- `Papers.arxiv_2401_08479.variationIndex`: the variation index
  $I(f) = \sup\{p \ge 1 \mid V^p(f) = \infty\}$.
- `Papers.arxiv_2401_08479.holder_timeChange_exists`: Proposition 2.6(2), asserting that for
  $p \ge 1$ and $V^p(f) < \infty$, there exists $\tau \in \mathrm{Homeo}(\mathbb{S}^1)$ such that
  $f \circ \tau$ is $(1/p)$-Hölder.

## Source correspondence

- `ContinuumTreeDuals.tex` (`arXiv:2401.08479`, Section 2.1):
  - $p$-variation $V^p(f) = \|f\|_p^p$ (lines 395–406): `circlePVariation`.
  - Variation index $I(f)$ (lines 409–414): `variationIndex`.
  - Proposition (`\label{thm:holdervariation}`, part (2), lines 438 and 464–498):
    `holder_timeChange_exists`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-! ### 1. Circle $p$-Variation and Variation Index -/

/-- The $p$-variation $V^p(f) = \|f\|_p^p \in [0, \infty]$ of a continuous circle map
$f \in C(\mathbb{S}^1)$, evaluated via its canonical excursion shift `circleExcursion f`. -/
noncomputable def circlePVariation (p : ℝ) (f : C(UnitAddCircle, ℝ)) : ℝ≥0∞ :=
  ePVariationOn p (circleExcursion f) (Icc 0 1)

/-- Definitional unfolding of `circlePVariation`. -/
theorem circlePVariation_def (p : ℝ) (f : C(UnitAddCircle, ℝ)) :
    circlePVariation p f = ePVariationOn p (circleExcursion f) (Icc 0 1) := by
  unfold circlePVariation
  rfl

/-- Logical equivalence between `HasFiniteCirclePVariation` and `circlePVariation p f ≠ ⊤`. -/
theorem hasFiniteCirclePVariation_iff_ne_top {p : ℝ} {f : C(UnitAddCircle, ℝ)} :
    HasFiniteCirclePVariation p f ↔ circlePVariation p f ≠ ⊤ := by
  rw [hasFiniteCirclePVariation_iff, hasFinitePVariationOn_iff, circlePVariation_def]

/-- The variation index $I(f) = \sup\{p \ge 1 \mid V^p(f) = \infty\}$ of a continuous circle map
$f \in C(\mathbb{S}^1)$. -/
noncomputable def variationIndex (f : C(UnitAddCircle, ℝ)) : ℝ≥0∞ :=
  sSup {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ circlePVariation p.toReal f = ⊤}

/-- Definitional unfolding of `variationIndex`. -/
theorem variationIndex_def (f : C(UnitAddCircle, ℝ)) :
    variationIndex f = sSup {p : ℝ≥0∞ | 1 ≤ p ∧ p ≠ ⊤ ∧ circlePVariation p.toReal f = ⊤} := by
  unfold variationIndex
  rfl

/-- For a non-constant continuous circle map $f \in C(\mathbb{S}^1)$ and $p > 0$, the
$p$-variation $V^p(f)$ is strictly positive. -/
theorem circlePVariation_pos_of_nontrivial {p : ℝ} {f : C(UnitAddCircle, ℝ)}
    (hf : ∃ x y : UnitAddCircle, f x ≠ f y) :
    0 < circlePVariation p f := by
  obtain ⟨s, hs, t, ht, hst⟩ := (nontrivial_circleExcursion_iff f).mp hf
  have hdist : 0 < dist (circleExcursion f s) (circleExcursion f t) := dist_pos.mpr hst
  have hed : (0 : ℝ≥0∞) < edist (circleExcursion f s) (circleExcursion f t) ^ p := by
    rw [edist_dist]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hdist) ENNReal.ofReal_ne_top
  exact lt_of_lt_of_le hed (edist_rpow_le_ePVariationOn hs ht)

/-! ### 2. Auxiliary Estimates and Continuity of Partial $p$-Variation -/

private lemma rpow_sub_rpow_le_mul {p A B K : ℝ} (hp : 1 ≤ p) (hB0 : 0 ≤ B)
    (hBA : B ≤ A) (hAK : A ≤ K) :
    A ^ p - B ^ p ≤ p * K ^ (p - 1) * (A - B) := by
  rcases eq_or_lt_of_le hBA with rfl | hlt
  · simp
  · have hp_pos : 0 < p := by linarith
    have hA_pos : 0 < A := lt_of_le_of_lt hB0 hlt
    set t : ℝ := B / A
    have ht0 : 0 ≤ t := div_nonneg hB0 hA_pos.le
    have ht1 : t ≤ 1 := (div_le_one hA_pos).mpr hlt.le
    have hw1 : 0 ≤ 1 / p := by positivity
    have hw2 : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp_pos).mpr hp)
    have hw_sum : 1 / p + (1 - 1 / p) = 1 := by ring
    have hamgm : (t ^ p) ^ (1 / p) * (1 : ℝ) ^ (1 - 1 / p) ≤
        (1 / p) * (t ^ p) + (1 - 1 / p) * 1 :=
      Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (Real.rpow_nonneg ht0 p) zero_le_one hw_sum
    have hlhs : (t ^ p) ^ (1 / p) * (1 : ℝ) ^ (1 - 1 / p) = t := by
      rw [Real.one_rpow, mul_one, ← Real.rpow_mul ht0, mul_one_div_cancel hp_pos.ne',
        Real.rpow_one]
    rw [hlhs] at hamgm
    have hmul_p : p * t ≤ p * ((1 / p) * t ^ p + (1 - 1 / p) * 1) :=
      mul_le_mul_of_nonneg_left hamgm hp_pos.le
    have hrhs_p : p * ((1 / p) * t ^ p + (1 - 1 / p) * 1) = t ^ p + p - 1 := by
      field_simp [hp_pos.ne']
      ring
    have hunit : 1 - t ^ p ≤ p * (1 - t) := by linarith
    have hAp_split : A ^ p = A ^ (p - 1) * A := by
      calc A ^ p = A ^ ((p - 1) + 1) := by ring_nf
        _ = A ^ (p - 1) * A ^ (1 : ℝ) := Real.rpow_add hA_pos (p - 1) 1
        _ = A ^ (p - 1) * A := by rw [Real.rpow_one]
    have hAp_le : A ^ p ≤ K ^ (p - 1) * A := by
      rw [hAp_split]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hA_pos.le hAK (sub_nonneg.mpr hp)) hA_pos.le
    have hBp : B ^ p = A ^ p * t ^ p := by
      have hB_eq : B = A * t := (mul_div_cancel₀ B hA_pos.ne').symm
      rw [hB_eq, Real.mul_rpow hA_pos.le ht0]
    have hAB_eq : A * (1 - t) = A - B := by
      dsimp [t]
      field_simp [hA_pos.ne']
    calc A ^ p - B ^ p = A ^ p * (1 - t ^ p) := by rw [hBp]; ring
      _ ≤ A ^ p * (p * (1 - t)) :=
          mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg hA_pos.le p)
      _ = p * (A ^ p * (1 - t)) := by ring
      _ ≤ p * (K ^ (p - 1) * A * (1 - t)) := by
          gcongr
      _ = p * K ^ (p - 1) * (A * (1 - t)) := by ring
      _ = p * K ^ (p - 1) * (A - B) := by rw [hAB_eq]

private lemma add_rpow_le_two_rpow {p A B : ℝ} (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A + B) ^ p ≤ 2 ^ (p - 1) * (A ^ p + B ^ p) := by
  have h1 : ((1 / 2 : ℝ) * A + (1 / 2 : ℝ) * B) ^ p ≤
      (1 / 2 : ℝ) * A ^ p + (1 / 2 : ℝ) * B ^ p :=
    (convexOn_rpow hp).2 (mem_Ici.mpr hA) (mem_Ici.mpr hB)
      (by norm_num) (by norm_num) (by norm_num)
  have h2 : (A + B) ^ p = 2 ^ p * ((1 / 2 : ℝ) * A + (1 / 2 : ℝ) * B) ^ p := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    congr 1
    ring
  rw [h2]
  calc 2 ^ p * ((1 / 2 : ℝ) * A + (1 / 2 : ℝ) * B) ^ p
      ≤ 2 ^ p * ((1 / 2 : ℝ) * A ^ p + (1 / 2 : ℝ) * B ^ p) := by gcongr
    _ = (2 ^ p * (1 / 2 : ℝ)) * (A ^ p + B ^ p) := by ring
    _ = 2 ^ (p - 1) * (A ^ p + B ^ p) := by
        rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
        ring

private lemma ePVariationOn_Icc_tendsto_zero_right {p : ℝ} (hp : 1 ≤ p) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_fin : HasFinitePVariationOn p g (Icc 0 1))
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun y ↦ (ePVariationOn p g (Icc x y)).toReal) (𝓝[>] x) (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hcont_range_sum : ∀ (m : ℕ) (f_term : ℕ → ℝ → ℝ≥0∞),
      (∀ i ∈ Finset.range m, Continuous (f_term i)) →
      Continuous (fun t : ℝ ↦ ∑ i ∈ Finset.range m, f_term i t) := by
    intro m f_term hf_term
    induction m with
    | zero => simp [continuous_const]
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact (ih (fun i hi ↦ hf_term i (Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))).add
        (hf_term m (Finset.self_mem_range_succ m))
  have hcont_range_sum_real : ∀ (m : ℕ) (f_term : ℕ → ℝ → ℝ),
      (∀ i ∈ Finset.range m, Continuous (f_term i)) →
      Continuous (fun t : ℝ ↦ ∑ i ∈ Finset.range m, f_term i t) := by
    intro m f_term hf_term
    induction m with
    | zero => simp [continuous_const]
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact (ih (fun i hi ↦ hf_term i (Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))).add
        (hf_term m (Finset.self_mem_range_succ m))
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hlower : ∀ y ∈ Ioo x 1, ε ≤ (ePVariationOn p g (Icc x y)).toReal := by
    intro y hy
    by_contra hlt
    rw [not_le] at hlt
    have hev : ∀ᶠ z in 𝓝[>] x, ¬ ε ≤ dist (ePVariationOn p g (Icc x z)).toReal 0 := by
      filter_upwards [Ioo_mem_nhdsGT hy.1] with z hz
      rw [not_le, Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      have hfin_y : ePVariationOn p g (Icc x y) ≠ ⊤ :=
        hasFinitePVariationOn_iff.mp (hg_fin.mono (Icc_subset_Icc hx.1 hy.2.le))
      exact (ENNReal.toReal_mono hfin_y
        (ePVariationOn.mono g (Icc_subset_Icc_right hz.2.le))).trans_lt hlt
    exact hfreq hev
  have hstep : ∀ y ∈ Ioo x 1,
      ∃ z ∈ Ioo x y, ENNReal.ofReal (ε / 2) ≤ ePVariationOn p g (Icc z y) := by
    intro y hy
    have hfin_y : ePVariationOn p g (Icc x y) ≠ ⊤ :=
      hasFinitePVariationOn_iff.mp (hg_fin.mono (Icc_subset_Icc hx.1 hy.2.le))
    have hgt : ENNReal.ofReal (ε / 2) < ePVariationOn p g (Icc x y) := by
      have h1 : ε / 2 < (ePVariationOn p g (Icc x y)).toReal := by linarith [hlower y hy]
      have hpos : 0 < (ePVariationOn p g (Icc x y)).toReal := by linarith
      rw [← ENNReal.ofReal_toReal hfin_y]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr h1
    rw [ePVariationOn_def] at hgt
    obtain ⟨⟨n, u, hu, hus⟩, hsum⟩ := lt_iSup_iff.mp hgt
    by_cases hn : n = 0
    · subst hn; simp at hsum
    · have hcont_all : Continuous (fun t : ℝ ↦
          ∑ i ∈ Finset.range n, edist (g (max t (u (i + 1)))) (g (max t (u i))) ^ p) := by
        refine hcont_range_sum n _ fun i _ ↦ ?_
        have hrew : (fun t : ℝ ↦ edist (g (max t (u (i + 1)))) (g (max t (u i))) ^ p) =
            fun t : ℝ ↦ ENNReal.ofReal (dist (g (max t (u (i + 1)))) (g (max t (u i))) ^ p) := by
          funext t
          rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le]
        rw [hrew]
        exact ENNReal.continuous_ofReal.comp
          ((Real.continuous_rpow_const hp0.le).comp
            ((hg_cont.comp (continuous_id.max continuous_const)).dist
              (hg_cont.comp (continuous_id.max continuous_const))))
      have hopen : IsOpen {t : ℝ | ENNReal.ofReal (ε / 2) <
          ∑ i ∈ Finset.range n, edist (g (max t (u (i + 1)))) (g (max t (u i))) ^ p} :=
        isOpen_lt continuous_const hcont_all
      have hmem_x : x ∈ {t : ℝ | ENNReal.ofReal (ε / 2) <
          ∑ i ∈ Finset.range n, edist (g (max t (u (i + 1)))) (g (max t (u i))) ^ p} := by
        change ENNReal.ofReal (ε / 2) <
          ∑ i ∈ Finset.range n, edist (g (max x (u (i + 1)))) (g (max x (u i))) ^ p
        have hcongr : (∑ i ∈ Finset.range n, edist (g (max x (u (i + 1)))) (g (max x (u i))) ^ p) =
            ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) ^ p :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [max_eq_right (hus (i + 1)).1, max_eq_right (hus i).1]
        rw [hcongr]
        exact hsum
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x hmem_x
      let z := min ((x + y) / 2) (x + δ / 2)
      have hz_gt : x < z := lt_min (by linarith [hy.1]) (by linarith)
      have hz_lt : z < y := lt_of_le_of_lt (min_le_left _ _) (by linarith [hy.1])
      have hz_dist : dist z x < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]
        have : z ≤ x + δ / 2 := min_le_right _ _
        linarith
      refine ⟨z, ⟨hz_gt, hz_lt⟩, ?_⟩
      let u' : ℕ → ℝ := fun i ↦ max z (u i)
      have hu'_mono : Monotone u' := fun i j hij ↦ max_le_max_left z (hu hij)
      have hu'_mem : ∀ i, u' i ∈ Icc z y := fun i ↦
        ⟨le_max_left _ _, max_le hz_lt.le (hus i).2⟩
      exact (hball hz_dist).le.trans (ePVariationOn.sum_le hu'_mono hu'_mem)
  choose z_of hz_mem hz_var using hstep
  have hy_half : (x + 1) / 2 ∈ Ioo x 1 := ⟨by linarith [hx.2], by linarith [hx.2]⟩
  let seq : ℕ → {w : ℝ // w ∈ Ioo x 1} := Nat.rec ⟨(x + 1) / 2, hy_half⟩ fun _ prev ↦
    ⟨z_of prev.1 prev.2, ⟨(hz_mem prev.1 prev.2).1, (hz_mem prev.1 prev.2).2.trans prev.2.2⟩⟩
  have hseq_anti : ∀ k : ℕ, (seq (k + 1)).1 ≤ (seq k).1 := fun k ↦
    (hz_mem (seq k).1 (seq k).2).2.le
  have hseq_le_zero : ∀ m : ℕ, (seq m).1 ≤ (seq 0).1 := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ihm => exact (hseq_anti m).trans ihm
  have hseq_var : ∀ k : ℕ, ENNReal.ofReal (ε / 2) ≤
      ePVariationOn p g (Icc (seq (k + 1)).1 (seq k).1) := fun k ↦
    hz_var (seq k).1 (seq k).2
  have hsum_le : ∀ N : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal (ε / 2) ≤
      ePVariationOn p g (Icc (seq N).1 (seq 0).1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      calc (N : ℝ≥0∞) * ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)
          ≤ ePVariationOn p g (Icc (seq N).1 (seq 0).1) +
              ePVariationOn p g (Icc (seq (N + 1)).1 (seq N).1) := add_le_add ih (hseq_var N)
        _ = ePVariationOn p g (Icc (seq (N + 1)).1 (seq N).1) +
              ePVariationOn p g (Icc (seq N).1 (seq 0).1) := add_comm _ _
        _ ≤ ePVariationOn p g (Icc (seq (N + 1)).1 (seq 0).1) :=
            ePVariationOn_Icc_add_Icc_le g (hseq_anti N) (hseq_le_zero N)
  obtain ⟨N, hN⟩ := exists_nat_gt ((ePVariationOn p g (Icc 0 1)).toReal / (ε / 2))
  have hN_mul : (ePVariationOn p g (Icc 0 1)).toReal < (N : ℝ) * (ε / 2) := by
    rwa [div_lt_iff₀ (by positivity)] at hN
  have hN_pos : 0 < (N : ℝ) * (ε / 2) := lt_of_le_of_lt ENNReal.toReal_nonneg hN_mul
  have hcontr : ePVariationOn p g (Icc 0 1) < (N : ℝ≥0∞) * ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_toReal (hasFinitePVariationOn_iff.mp hg_fin), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    exact (ENNReal.ofReal_lt_ofReal_iff hN_pos).mpr hN_mul
  have hle1 : ePVariationOn p g (Icc (seq N).1 (seq 0).1) ≤ ePVariationOn p g (Icc 0 1) :=
    ePVariationOn.mono g (Icc_subset_Icc (hx.1.trans (seq N).2.1.le) (seq 0).2.2.le)
  exact not_lt_of_ge ((hsum_le N).trans hle1) hcontr

private lemma continuousOn_ePVariationOn_Icc_zero {p : ℝ} (hp : 1 ≤ p) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_fin : HasFinitePVariationOn p g (Icc 0 1)) :
    ContinuousOn (fun x : ℝ ↦ (ePVariationOn p g (Icc 0 x)).toReal) (Icc 0 1) := by
  have hp0 : 0 < p := by linarith
  have hcont_range_sum_real : ∀ (m : ℕ) (f_term : ℕ → ℝ → ℝ),
      (∀ i ∈ Finset.range m, Continuous (f_term i)) →
      Continuous (fun t : ℝ ↦ ∑ i ∈ Finset.range m, f_term i t) := by
    intro m f_term hf_term
    induction m with
    | zero => simp [continuous_const]
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact (ih (fun i hi ↦ hf_term i (Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))))).add
        (hf_term m (Finset.self_mem_range_succ m))
  let h : ℝ → ℝ := fun x ↦ (ePVariationOn p g (Icc 0 x)).toReal
  have hmono : MonotoneOn h (Icc 0 1) := fun a _ b hb hab ↦
    ENNReal.toReal_mono (hasFinitePVariationOn_iff.mp (hg_fin.mono (Icc_subset_Icc_right hb.2)))
      (ePVariationOn.mono g (Icc_subset_Icc_right hab))
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hg_cont.norm.continuousOn
  let K : ℝ := 2 * max M 0 + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity [le_max_right M 0]
  have hg_bound : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |g a - g b| ≤ K := by
    intro a ha b hb
    have haM : |g a| ≤ max M 0 := (hM (mem_image_of_mem _ ha)).trans (le_max_left M 0)
    have hbM : |g b| ≤ max M 0 := (hM (mem_image_of_mem _ hb)).trans (le_max_left M 0)
    calc |g a - g b| ≤ |g a| + |g b| := abs_sub _ _
      _ ≤ max M 0 + max M 0 := add_le_add haM hbM
      _ ≤ K := by dsimp [K]; linarith
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hleft_lim : ∃ δ₁ > 0, ∀ y ∈ Icc (0 : ℝ) 1, y ≤ x₀ → x₀ - y < δ₁ → |h y - h x₀| < ε := by
    rcases eq_or_lt_of_le hx₀.1 with rfl | hx0_pos
    · refine ⟨1, zero_lt_one, fun y hy hyx _ ↦ ?_⟩
      have : y = 0 := le_antisymm hyx hy.1
      subst this; simp [hε]
    · have hfin_x0 : ePVariationOn p g (Icc 0 x₀) ≠ ⊤ :=
        hasFinitePVariationOn_iff.mp (hg_fin.mono (Icc_subset_Icc_right hx₀.2))
      by_cases hx0_zero : h x₀ = 0
      · refine ⟨1, zero_lt_one, fun y hy hyx _ ↦ ?_⟩
        have hy_le : h y ≤ h x₀ := hmono hy hx₀ hyx
        have hy_ge : 0 ≤ h y := ENNReal.toReal_nonneg
        rw [abs_of_nonpos (sub_nonpos.mpr hy_le), neg_sub]
        linarith
      · have hx0_pos_val : 0 < h x₀ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx0_zero)
        have hgt : ENNReal.ofReal (h x₀ - ε / 2) < ePVariationOn p g (Icc 0 x₀) := by
          rw [← ENNReal.ofReal_toReal hfin_x0]
          exact (ENNReal.ofReal_lt_ofReal_iff hx0_pos_val).mpr (by linarith)
        rw [ePVariationOn_def] at hgt
        obtain ⟨⟨n, u, hu, hus⟩, hsum⟩ := lt_iSup_iff.mp hgt
        have hcont_sum : Continuous (fun y : ℝ ↦
            ∑ i ∈ Finset.range n,
              (edist (g (min y (u (i + 1)))) (g (min y (u i))) ^ p).toReal) := by
          refine hcont_range_sum_real n _ fun i _ ↦ ?_
          simp only [edist_dist, Real.dist_eq, ← ENNReal.toReal_rpow,
            ENNReal.toReal_ofReal (abs_nonneg _)]
          exact (((hg_cont.comp (continuous_id.min continuous_const)).sub
            (hg_cont.comp (continuous_id.min continuous_const))).abs).rpow_const
              fun _ ↦ Or.inr hp0.le
        have hval_x0 : (∑ i ∈ Finset.range n,
            (edist (g (min x₀ (u (i + 1)))) (g (min x₀ (u i))) ^ p).toReal) =
            (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) ^ p).toReal := by
          rw [ENNReal.toReal_sum]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [min_eq_right (hus (i + 1)).2, min_eq_right (hus i).2]
          · intro i _
            rw [edist_dist]
            exact ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
        have hsum_real : h x₀ - ε / 2 <
            (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) ^ p).toReal := by
          have hfin_s : (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) ^ p) ≠ ⊤ :=
            ne_top_of_le_ne_top hfin_x0 (ePVariationOn.sum_le hu hus)
          by_cases hsub_nonneg : 0 ≤ h x₀ - ε / 2
          · exact (ENNReal.ofReal_lt_iff_lt_toReal hsub_nonneg hfin_s).mp hsum
          · have hnonneg_sum : 0 ≤
                (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) ^ p).toReal :=
              ENNReal.toReal_nonneg
            linarith
        have hopen : IsOpen {y : ℝ | h x₀ - ε <
            ∑ i ∈ Finset.range n,
              (edist (g (min y (u (i + 1)))) (g (min y (u i))) ^ p).toReal} :=
          isOpen_lt continuous_const hcont_sum
        have hmem_x0 : x₀ ∈ {y : ℝ | h x₀ - ε <
            ∑ i ∈ Finset.range n,
              (edist (g (min y (u (i + 1)))) (g (min y (u i))) ^ p).toReal} := by
          change h x₀ - ε < ∑ i ∈ Finset.range n,
            (edist (g (min x₀ (u (i + 1)))) (g (min x₀ (u i))) ^ p).toReal
          rw [hval_x0]
          linarith
        obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hmem_x0
        refine ⟨δ₁, hδ₁, fun y hy hyx hxy ↦ ?_⟩
        have hyd : dist y x₀ < δ₁ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
          exact hxy
        let u' : ℕ → ℝ := fun i ↦ min y (u i)
        have hu'_mono : Monotone u' := fun i j hij ↦ min_le_min_left y (hu hij)
        have hu'_mem : ∀ i, u' i ∈ Icc 0 y := fun i ↦
          ⟨le_min hy.1 (hus i).1, min_le_left _ _⟩
        have hfin_hy : ePVariationOn p g (Icc 0 y) ≠ ⊤ :=
          hasFinitePVariationOn_iff.mp (hg_fin.mono (Icc_subset_Icc_right hy.2))
        have hle_hy : (∑ i ∈ Finset.range n, edist (g (u' (i + 1))) (g (u' i)) ^ p).toReal ≤ h y :=
          ENNReal.toReal_mono hfin_hy (ePVariationOn.sum_le hu'_mono hu'_mem)
        have hsum_eq : (∑ i ∈ Finset.range n,
            (edist (g (min y (u (i + 1)))) (g (min y (u i))) ^ p).toReal) =
            (∑ i ∈ Finset.range n, edist (g (u' (i + 1))) (g (u' i)) ^ p).toReal := by
          rw [ENNReal.toReal_sum]
          intro i _
          rw [edist_dist]
          exact ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
        have hlow : h x₀ - ε < h y := by
          have hball' : h x₀ - ε < ∑ i ∈ Finset.range n,
              (edist (g (min y (u (i + 1)))) (g (min y (u i))) ^ p).toReal := hball hyd
          linarith
        rw [abs_of_nonpos (sub_nonpos.mpr (hmono hy hx₀ hyx)), neg_sub]
        linarith
  have hright_lim : ∃ δ₂ > 0, ∀ y ∈ Icc (0 : ℝ) 1, x₀ ≤ y → y - x₀ < δ₂ → |h y - h x₀| < ε := by
    rcases eq_or_lt_of_le hx₀.2 with rfl | hx0_lt1
    · refine ⟨1, zero_lt_one, fun y hy hxy _ ↦ ?_⟩
      have : y = 1 := le_antisymm hy.2 hxy
      subst this; simp [hε]
    · have htend := ePVariationOn_Icc_tendsto_zero_right hp hg_cont hg_fin ⟨hx₀.1, hx0_lt1⟩
      have hrpow_tend : Tendsto (fun y : ℝ ↦ ((ePVariationOn p g (Icc x₀ y)).toReal) ^ (1 / p))
          (𝓝[>] x₀) (𝓝 0) := by
        simpa only [one_div, Real.zero_rpow (inv_ne_zero hp0.ne')] using
          htend.rpow_const (p := 1 / p) (Or.inr (by positivity))
      have hcont_err : Tendsto (fun y : ℝ ↦
          (ePVariationOn p g (Icc x₀ y)).toReal +
            p * K ^ (p - 1) * ((ePVariationOn p g (Icc x₀ y)).toReal) ^ (1 / p))
          (𝓝[>] x₀) (𝓝 0) := by
        simpa using htend.add (tendsto_const_nhds.mul hrpow_tend)
      rw [Metric.tendsto_nhdsWithin_nhds] at hcont_err
      obtain ⟨δ₂, hδ₂, hball⟩ := hcont_err (ε / 2) (by positivity)
      refine ⟨min δ₂ (1 - x₀), lt_min hδ₂ (sub_pos.mpr hx0_lt1), fun y hy hxy hyx ↦ ?_⟩
      rcases eq_or_lt_of_le hxy with rfl | hxy_lt
      · simp [hε]
      · have hy_mem_Ioi : y ∈ Ioi x₀ := hxy_lt
        have hy_dist : dist y x₀ < δ₂ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy_lt)]
          exact hyx.trans_le (min_le_left _ _)
        have herr_lt : (ePVariationOn p g (Icc x₀ y)).toReal +
            p * K ^ (p - 1) * ((ePVariationOn p g (Icc x₀ y)).toReal) ^ (1 / p) < ε / 2 := by
          have := hball hy_mem_Ioi hy_dist
          rw [Real.dist_eq, sub_zero, abs_of_nonneg] at this
          · exact this
          · have htr : 0 ≤ (ePVariationOn p g (Icc x₀ y)).toReal := ENNReal.toReal_nonneg
            positivity [htr, Real.rpow_nonneg htr (1 / p), Real.rpow_nonneg hK_pos.le (p - 1)]
        have hfin_y : ePVariationOn p g (Icc 0 y) ≠ ⊤ :=
          hasFinitePVariationOn_iff.mp (hg_fin.mono (Icc_subset_Icc_right hy.2))
        have hfin_x0 : ePVariationOn p g (Icc 0 x₀) ≠ ⊤ :=
          hasFinitePVariationOn_iff.mp (hg_fin.mono (Icc_subset_Icc_right hx₀.2))
        have hfin_xy : ePVariationOn p g (Icc x₀ y) ≠ ⊤ :=
          hasFinitePVariationOn_iff.mp (hg_fin.mono (Icc_subset_Icc hx₀.1 hy.2))
        have hy_bound : h y ≤ h x₀ + (ePVariationOn p g (Icc x₀ y)).toReal +
            p * K ^ (p - 1) * ((ePVariationOn p g (Icc x₀ y)).toReal) ^ (1 / p) := by
          dsimp [h]
          rw [ePVariationOn_def]
          have htr : 0 ≤ (ePVariationOn p g (Icc x₀ y)).toReal := ENNReal.toReal_nonneg
          refine ENNReal.toReal_le_of_le_ofReal (by
            positivity [htr, Real.rpow_nonneg htr (1 / p), Real.rpow_nonneg hK_pos.le (p - 1)]) ?_
          refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
          have hsum_fin : (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) ^ p) ≠ ⊤ :=
            ne_top_of_le_ne_top hfin_y (ePVariationOn.sum_le hu hus)
          rw [← ENNReal.ofReal_toReal hsum_fin, ENNReal.ofReal_le_ofReal_iff (by
            positivity [htr, Real.rpow_nonneg htr (1 / p), Real.rpow_nonneg hK_pos.le (p - 1)])]
          rw [ENNReal.toReal_sum (fun i _ ↦ by
            rw [edist_dist]; exact ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
          simp only [edist_dist, Real.dist_eq, ← ENNReal.toReal_rpow,
            ENNReal.toReal_ofReal (abs_nonneg _)]
          let S := Finset.filter (fun i ↦ u i ≤ x₀) (Finset.range (n + 1))
          by_cases hS : S.Nonempty
          · let k := S.max' hS
            have hk_mem : k ∈ S := S.max'_mem hS
            have hk_le_n : k ≤ n :=
              Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
            have huk_le : u k ≤ x₀ := (Finset.mem_filter.mp hk_mem).2
            rcases eq_or_lt_of_le hk_le_n with hk_eq_n | hk_lt_n
            · let u_left : ℕ → ℝ := fun i ↦ min x₀ (u i)
              have hul_mono : Monotone u_left := fun i j hij ↦ min_le_min_left x₀ (hu hij)
              have hul_mem : ∀ i, u_left i ∈ Icc 0 x₀ := fun i ↦
                ⟨le_min hx₀.1 (hus i).1, min_le_left _ _⟩
              have hul_eq : ∀ i ≤ k, u_left i = u i := fun i hik ↦
                min_eq_right ((hu hik).trans huk_le)
              have hle1 : (∑ i ∈ Finset.range k, |g (u (i + 1)) - g (u i)| ^ p) ≤ h x₀ := by
                have hcongr : ∑ i ∈ Finset.range k, |g (u (i + 1)) - g (u i)| ^ p =
                    (∑ i ∈ Finset.range k,
                      edist (g (u_left (i + 1))) (g (u_left i)) ^ p).toReal := by
                  rw [ENNReal.toReal_sum (fun i _ ↦ by
                    rw [edist_dist]
                    exact ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  have hi_lt : i < k := Finset.mem_range.mp hi
                  rw [hul_eq (i + 1) hi_lt, hul_eq i hi_lt.le, edist_dist, Real.dist_eq,
                    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)]
                rw [hcongr]
                exact ENNReal.toReal_mono hfin_x0 (ePVariationOn.sum_le hul_mono hul_mem)
              rw [hk_eq_n] at hle1
              dsimp [h] at hle1
              have hprod : 0 ≤ p * K ^ (p - 1) *
                  (ePVariationOn p g (Icc x₀ y)).toReal ^ (1 / p) := by
                positivity [hK_pos.le, Real.rpow_nonneg htr (1 / p),
                  Real.rpow_nonneg hK_pos.le (p - 1)]
              linarith
            · have hk1_not : k + 1 ∉ S := fun hm ↦
                Nat.not_lt.mpr (S.le_max' (k + 1) hm) (Nat.lt_succ_self k)
              have huk1_gt : x₀ < u (k + 1) := by
                rw [Finset.mem_filter, Finset.mem_range, not_and_or] at hk1_not
                rcases hk1_not with h1 | h2
                · exfalso; exact h1 (Nat.succ_lt_succ hk_lt_n)
                · exact lt_of_not_ge h2
              let u_left : ℕ → ℝ := fun i ↦ if i ≤ k then u i else x₀
              have hul_mono : Monotone u_left := by
                intro i j hij
                dsimp [u_left]
                split_ifs with hi hj hj
                · exact hu hij
                · exact (hu hi).trans huk_le
                · omega
                · exact le_rfl
              have hul_mem : ∀ i, u_left i ∈ Icc 0 x₀ := by
                intro i
                dsimp [u_left]
                split_ifs with hi
                · exact ⟨(hus i).1, (hu hi).trans huk_le⟩
                · exact ⟨hx₀.1, le_rfl⟩
              have hleft_sum : (∑ i ∈ Finset.range k, |g (u (i + 1)) - g (u i)| ^ p) +
                  |g x₀ - g (u k)| ^ p ≤ h x₀ := by
                have hcongr : (∑ i ∈ Finset.range k, |g (u (i + 1)) - g (u i)| ^ p) +
                    |g x₀ - g (u k)| ^ p =
                    (∑ i ∈ Finset.range (k + 1),
                      edist (g (u_left (i + 1))) (g (u_left i)) ^ p).toReal := by
                  rw [ENNReal.toReal_sum (fun i _ ↦ by
                    rw [edist_dist]
                    exact ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
                  rw [Finset.sum_range_succ]
                  congr 1
                  · refine Finset.sum_congr rfl fun i hi ↦ ?_
                    have hi_lt : i < k := Finset.mem_range.mp hi
                    have hi1_le : i + 1 ≤ k := hi_lt
                    have hi_le : i ≤ k := hi_lt.le
                    have h1 : u_left (i + 1) = u (i + 1) := by simp [u_left, hi1_le]
                    have h2 : u_left i = u i := by simp [u_left, hi_le]
                    rw [h1, h2, edist_dist, Real.dist_eq,
                      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)]
                  · have hk1_nle : ¬ (k + 1 ≤ k) := Nat.not_succ_le_self k
                    have h1 : u_left (k + 1) = x₀ := by simp [u_left, hk1_nle]
                    have h2 : u_left k = u k := by simp [u_left]
                    rw [h1, h2, edist_dist, Real.dist_eq,
                      ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)]
                rw [hcongr]
                exact ENNReal.toReal_mono hfin_x0 (ePVariationOn.sum_le hul_mono hul_mem)
              let u_right : ℕ → ℝ := fun i ↦ max x₀ (u i)
              have hur_mono : Monotone u_right := fun i j hij ↦ max_le_max_left x₀ (hu hij)
              have hur_mem : ∀ i, u_right i ∈ Icc x₀ y := fun i ↦
                ⟨le_max_left _ _, max_le hxy (hus i).2⟩
              let R := Finset.filter (fun i ↦ k + 1 ≤ i) (Finset.range n)
              have hright_sum : (∑ i ∈ R, |g (u (i + 1)) - g (u i)| ^ p) ≤
                  (ePVariationOn p g (Icc x₀ y)).toReal := by
                have hcongr : (∑ i ∈ R, |g (u (i + 1)) - g (u i)| ^ p) =
                    (∑ i ∈ R, edist (g (u_right (i + 1))) (g (u_right i)) ^ p).toReal := by
                  rw [ENNReal.toReal_sum (fun i _ ↦ by
                    rw [edist_dist]
                    exact ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  have hk1_i : k + 1 ≤ i := (Finset.mem_filter.mp hi).2
                  have h1 : u_right (i + 1) = u (i + 1) :=
                    max_eq_right (huk1_gt.le.trans (hu (hk1_i.trans (Nat.le_succ i))))
                  have h2 : u_right i = u i :=
                    max_eq_right (huk1_gt.le.trans (hu hk1_i))
                  rw [h1, h2, edist_dist, Real.dist_eq,
                    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)]
                rw [hcongr]
                have hsub_sum : (∑ i ∈ R, edist (g (u_right (i + 1))) (g (u_right i)) ^ p) ≤
                    ∑ i ∈ Finset.range n, edist (g (u_right (i + 1))) (g (u_right i)) ^ p :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ (Finset.range n))
                    (fun _ _ _ ↦ bot_le)
                exact ENNReal.toReal_mono hfin_xy
                  (hsub_sum.trans (ePVariationOn.sum_le hur_mono hur_mem))
              have hsplit_range : (∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| ^ p) =
                  (∑ i ∈ Finset.range k, |g (u (i + 1)) - g (u i)| ^ p) +
                    |g (u (k + 1)) - g (u k)| ^ p +
                    (∑ i ∈ R, |g (u (i + 1)) - g (u i)| ^ p) := by
                have hleft_eq : Finset.filter (fun i ↦ ¬ k + 1 ≤ i) (Finset.range n) =
                    Finset.range (k + 1) := by
                  ext i
                  simp only [Finset.mem_filter, Finset.mem_range, not_le]
                  omega
                have hpart : Finset.range n =
                    R ∪ Finset.filter (fun i ↦ ¬ k + 1 ≤ i) (Finset.range n) := by
                  ext i
                  simp only [R, Finset.mem_union, Finset.mem_filter]
                  tauto
                have hdisj : Disjoint R (Finset.filter (fun i ↦ ¬ k + 1 ≤ i) (Finset.range n)) :=
                  Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
                rw [hpart, Finset.sum_union hdisj, hleft_eq,
                  Finset.sum_range_succ, add_comm (∑ i ∈ R, _)]
              have hmid_diff : |g (u (k + 1)) - g (u k)| ^ p - |g x₀ - g (u k)| ^ p ≤
                  p * K ^ (p - 1) * |g (u (k + 1)) - g x₀| := by
                rcases le_or_gt |g (u (k + 1)) - g (u k)| |g x₀ - g (u k)| with hle | hgt
                · have hpow_le : |g (u (k + 1)) - g (u k)| ^ p ≤ |g x₀ - g (u k)| ^ p :=
                    Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
                  have hrhs : 0 ≤ p * K ^ (p - 1) * |g (u (k + 1)) - g x₀| := by
                    positivity [hK_pos.le, Real.rpow_nonneg hK_pos.le (p - 1)]
                  linarith
                · have hAK : |g (u (k + 1)) - g (u k)| ≤ K :=
                    hg_bound (u (k + 1)) ⟨(hus (k + 1)).1, (hus (k + 1)).2.trans hy.2⟩
                      (u k) ⟨(hus k).1, (hus k).2.trans hy.2⟩
                  have h1 := rpow_sub_rpow_le_mul hp (abs_nonneg _) hgt.le hAK
                  have hsub : |g (u (k + 1)) - g (u k)| - |g x₀ - g (u k)| ≤
                      |g (u (k + 1)) - g x₀| := by
                    have htri := abs_sub_abs_le_abs_sub (g (u (k + 1)) - g (u k)) (g x₀ - g (u k))
                    simpa [sub_sub_sub_cancel_right] using htri
                  have hcoeff : 0 ≤ p * K ^ (p - 1) := by
                    positivity [hK_pos.le, Real.rpow_nonneg hK_pos.le (p - 1)]
                  exact h1.trans (mul_le_mul_of_nonneg_left hsub hcoeff)
              have hstep_rpow : |g (u (k + 1)) - g x₀| ^ p ≤
                  (ePVariationOn p g (Icc x₀ y)).toReal := by
                have hed := edist_rpow_le_ePVariationOn (p := p) (f := g)
                  (left_mem_Icc.mpr hxy_lt.le)
                  (⟨huk1_gt.le, (hus (k + 1)).2⟩ : u (k + 1) ∈ Icc x₀ y)
                rw [edist_dist, Real.dist_eq, abs_sub_comm,
                  ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (g (u (k + 1)) - g x₀)) hp0.le] at hed
                exact (ENNReal.ofReal_le_iff_le_toReal hfin_xy).mp hed
              have hstep_le : |g (u (k + 1)) - g x₀| ≤
                  ((ePVariationOn p g (Icc x₀ y)).toReal) ^ (1 / p) := by
                calc |g (u (k + 1)) - g x₀|
                    = (|g (u (k + 1)) - g x₀| ^ p) ^ (1 / p) := by
                        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne',
                          Real.rpow_one]
                  _ ≤ ((ePVariationOn p g (Icc x₀ y)).toReal) ^ (1 / p) :=
                        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hstep_rpow
                          (by positivity)
              have hcoeff : 0 ≤ p * K ^ (p - 1) := by
                positivity [hK_pos.le, Real.rpow_nonneg hK_pos.le (p - 1)]
              have hmid_bound : |g (u (k + 1)) - g (u k)| ^ p - |g x₀ - g (u k)| ^ p ≤
                  p * K ^ (p - 1) * ((ePVariationOn p g (Icc x₀ y)).toReal) ^ (1 / p) :=
                hmid_diff.trans (mul_le_mul_of_nonneg_left hstep_le hcoeff)
              rw [hsplit_range]
              linarith
          · have hu0_gt : x₀ < u 0 := by
              by_contra hle
              rw [not_lt] at hle
              exact hS ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), hle⟩⟩
            have hus' : ∀ i, u i ∈ Icc x₀ y := fun i ↦
              ⟨hu0_gt.le.trans (hu (Nat.zero_le i)), (hus i).2⟩
            have hle_xy : (∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| ^ p) ≤
                (ePVariationOn p g (Icc x₀ y)).toReal := by
              have hcongr : (∑ i ∈ Finset.range n, |g (u (i + 1)) - g (u i)| ^ p) =
                  (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i)) ^ p).toReal := by
                rw [ENNReal.toReal_sum (fun i _ ↦ by
                  rw [edist_dist]
                  exact ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [edist_dist, Real.dist_eq, ← ENNReal.toReal_rpow,
                  ENNReal.toReal_ofReal (abs_nonneg _)]
              rw [hcongr]
              exact ENNReal.toReal_mono hfin_xy (ePVariationOn.sum_le hu hus')
            have hprod : 0 ≤ p * K ^ (p - 1) * (ePVariationOn p g (Icc x₀ y)).toReal ^ (1 / p) := by
              positivity [hK_pos.le, Real.rpow_nonneg htr (1 / p),
                Real.rpow_nonneg hK_pos.le (p - 1)]
            linarith [ENNReal.toReal_nonneg (a := ePVariationOn p g (Icc 0 x₀))]
        rw [abs_of_nonneg (sub_nonneg.mpr (hmono hx₀ hy hxy))]
        linarith
  obtain ⟨δ₁, hδ₁, hl⟩ := hleft_lim
  obtain ⟨δ₂, hδ₂, hr⟩ := hright_lim
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hyd ↦ ?_⟩
  rw [Real.dist_eq] at hyd
  rcases le_or_gt y x₀ with hyx | hxy
  · refine hl y hy hyx ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub] at hyd
    exact hyd.trans_le (min_le_left _ _)
  · refine hr y hy hxy.le ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hxy.le)] at hyd
    exact hyd.trans_le (min_le_right _ _)

/-! ### 3. Gluing an Endpoint-Fixing Interval Homeomorphism onto $\mathbb{S}^1$ -/

private noncomputable def circleMapOfIccHomeo (φ : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1)
    (u : UnitAddCircle) : UnitAddCircle :=
  let t := AddCircle.equivIco (1 : ℝ) 0 u
  have ht : t.1 ∈ Ico (0 : ℝ) 1 := by simpa using t.2
  ((φ ⟨t.1, Ico_subset_Icc_self ht⟩).1 : UnitAddCircle)

private lemma circleMapOfIccHomeo_coe (φ : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1)
    (hφ0 : φ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (hφ1 : φ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    circleMapOfIccHomeo φ (t : UnitAddCircle) = ((φ ⟨t, ht⟩).1 : UnitAddCircle) := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · have h10 : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
      simp
    have h0_ico : (AddCircle.equivIco (1 : ℝ) 0 ((0 : ℝ) : UnitAddCircle)).1 = 0 :=
      AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by norm_num)
    have harg : (⟨(AddCircle.equivIco (1 : ℝ) 0 ((0 : ℝ) : UnitAddCircle)).1,
        Ico_subset_Icc_self
          (by simpa using (AddCircle.equivIco (1 : ℝ) 0 ((0 : ℝ) : UnitAddCircle)).2)⟩ :
        Icc (0 : ℝ) 1) = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext h0_ico
    have h1_eq : (1 : Icc (0 : ℝ) 1) = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := rfl
    dsimp [circleMapOfIccHomeo]
    rw [h10, harg, hφ0, h1_eq, hφ1]
    exact h10.symm
  · have ht_ico : (AddCircle.equivIco (1 : ℝ) 0 (t : UnitAddCircle)).1 = t :=
      AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) ⟨ht.1, by linarith⟩
    have harg : (⟨(AddCircle.equivIco (1 : ℝ) 0 (t : UnitAddCircle)).1,
        Ico_subset_Icc_self
          (by simpa using (AddCircle.equivIco (1 : ℝ) 0 (t : UnitAddCircle)).2)⟩ :
        Icc (0 : ℝ) 1) = ⟨t, ht⟩ := Subtype.ext ht_ico
    dsimp [circleMapOfIccHomeo]
    rw [harg]

private noncomputable def homeoUnitAddCircleOfIccHomeo
    (φ : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1)
    (hφ0 : φ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (hφ1 : φ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩) :
    UnitAddCircle ≃ₜ UnitAddCircle := by
  have hsymm0 : φ.symm ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
    φ.symm_apply_eq.mpr hφ0.symm
  have hsymm1 : φ.symm ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
    φ.symm_apply_eq.mpr hφ1.symm
  let q : Icc (0 : ℝ) 1 → UnitAddCircle := fun t ↦ (t.1 : UnitAddCircle)
  have hq_cont : Continuous q :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val
  have hq_surj : Function.Surjective q := by
    intro u
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) u
    exact ⟨⟨t, Ico_subset_Icc_self ht⟩, rfl⟩
  have hq_quot : Topology.IsQuotientMap q := hq_cont.isClosedMap.isQuotientMap hq_cont hq_surj
  have hfwd_cont : Continuous (circleMapOfIccHomeo φ) := by
    rw [hq_quot.continuous_iff]
    have heq : circleMapOfIccHomeo φ ∘ q = fun t : Icc (0 : ℝ) 1 ↦ ((φ t).1 : UnitAddCircle) := by
      ext t
      exact circleMapOfIccHomeo_coe φ hφ0 hφ1 t.2
    rw [heq]
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp φ.continuous)
  have hinv_cont : Continuous (circleMapOfIccHomeo φ.symm) := by
    rw [hq_quot.continuous_iff]
    have heq : circleMapOfIccHomeo φ.symm ∘ q =
        fun t : Icc (0 : ℝ) 1 ↦ ((φ.symm t).1 : UnitAddCircle) := by
      ext t
      exact circleMapOfIccHomeo_coe φ.symm hsymm0 hsymm1 t.2
    rw [heq]
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp φ.symm.continuous)
  have hleft_inv : Function.LeftInverse (circleMapOfIccHomeo φ.symm) (circleMapOfIccHomeo φ) := by
    intro u
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) u
    rw [circleMapOfIccHomeo_coe φ hφ0 hφ1 (Ico_subset_Icc_self ht),
      circleMapOfIccHomeo_coe φ.symm hsymm0 hsymm1 (φ ⟨t, Ico_subset_Icc_self ht⟩).2]
    simp
  have hright_inv : Function.RightInverse (circleMapOfIccHomeo φ.symm) (circleMapOfIccHomeo φ) := by
    intro u
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) u
    rw [circleMapOfIccHomeo_coe φ.symm hsymm0 hsymm1 (Ico_subset_Icc_self ht),
      circleMapOfIccHomeo_coe φ hφ0 hφ1 (φ.symm ⟨t, Ico_subset_Icc_self ht⟩).2]
    simp
  exact
    { toFun := circleMapOfIccHomeo φ
      invFun := circleMapOfIccHomeo φ.symm
      left_inv := hleft_inv
      right_inv := hright_inv
      continuous_toFun := hfwd_cont
      continuous_invFun := hinv_cont }

/-! ### 4. Proposition 2.6(2): Finite $p$-Variation Admits a $(1/p)$-Hölder Time Change -/

/-- **Proposition 2.6(2)**: if $f \in C(\mathbb{S}^1)$ has finite
$p$-variation ($p \ge 1$), then there exists a homeomorphism
$\tau \colon \mathbb{S}^1 \to \mathbb{S}^1$ such that $f \circ \tau$ is $(1/p)$-Hölder. -/
theorem holder_timeChange_exists {p : ℝ} (hp : 1 ≤ p) {f : C(UnitAddCircle, ℝ)}
    (hf : HasFiniteCirclePVariation p f) :
    ∃ (C : ℝ≥0) (τ : UnitAddCircle ≃ₜ UnitAddCircle),
      HolderWith C ⟨1 / p, by positivity⟩ (f.comp ⟨τ, τ.continuous⟩) := by
  have hp0 : 0 < p := by linarith
  by_cases hconst : ∃ x y : UnitAddCircle, f x ≠ f y
  · let g := circleExcursion f
    let a₀ := circleMinPoint f
    have hg_cont : Continuous g := continuous_circleExcursion f
    have hg_fin : HasFinitePVariationOn p g (Icc 0 1) := hasFiniteCirclePVariation_iff.mp hf
    have hv_pos : 0 < ePVariationOn p g (Icc 0 1) := circlePVariation_pos_of_nontrivial hconst
    let v : ℝ := (ePVariationOn p g (Icc 0 1)).toReal
    have hv_real_pos : 0 < v := ENNReal.toReal_pos hv_pos.ne' (hasFinitePVariationOn_iff.mp hg_fin)
    let h : ℝ → ℝ := fun x ↦ (ePVariationOn p g (Icc 0 x)).toReal
    have hh0 : h 0 = 0 := by
      dsimp [h]
      rw [Icc_self, ePVariationOn_subsingleton hp0 g subsingleton_singleton, ENNReal.toReal_zero]
    have hh1 : h 1 = v := rfl
    have hh_mono : MonotoneOn h (Icc 0 1) := fun a _ b hb hab ↦
      ENNReal.toReal_mono (hasFinitePVariationOn_iff.mp (hg_fin.mono (Icc_subset_Icc_right hb.2)))
        (ePVariationOn.mono g (Icc_subset_Icc_right hab))
    have hh_cont : ContinuousOn h (Icc 0 1) :=
      continuousOn_ePVariationOn_Icc_zero hp hg_cont hg_fin
    have hh_diff : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
        |g y - g x| ^ p ≤ h y - h x := by
      intro x hx y hy hxy
      have hfin_y : ePVariationOn p g (Icc 0 y) ≠ ⊤ :=
        hasFinitePVariationOn_iff.mp (hg_fin.mono (Icc_subset_Icc_right hy.2))
      have hfin_x : ePVariationOn p g (Icc 0 x) ≠ ⊤ :=
        hasFinitePVariationOn_iff.mp (hg_fin.mono (Icc_subset_Icc_right hx.2))
      have hfin_xy : ePVariationOn p g (Icc x y) ≠ ⊤ :=
        hasFinitePVariationOn_iff.mp (hg_fin.mono (Icc_subset_Icc hx.1 hy.2))
      have hadd := ePVariationOn_Icc_add_Icc_le (p := p) g hx.1 hxy
      have hadd_real : h x + (ePVariationOn p g (Icc x y)).toReal ≤ h y := by
        rw [← ENNReal.toReal_add hfin_x hfin_xy]
        exact ENNReal.toReal_mono hfin_y hadd
      have hed := edist_rpow_le_ePVariationOn (p := p) (f := g)
        (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
      rw [edist_dist, Real.dist_eq, abs_sub_comm,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (g y - g x)) hp0.le] at hed
      have h1 : |g y - g x| ^ p ≤ (ePVariationOn p g (Icc x y)).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hfin_xy).mp hed
      linarith
    let h₁_fun : ℝ → ℝ := fun x ↦ h x / (2 * v) + x / 2
    have hh₁_0 : h₁_fun 0 = 0 := by simp [h₁_fun, hh0]
    have hh₁_1 : h₁_fun 1 = 1 := by
      dsimp [h₁_fun]
      rw [hh1]
      field_simp [hv_real_pos.ne']
      ring
    have hh₁_strictMono : StrictMonoOn h₁_fun (Icc 0 1) := by
      intro x hx y hy hxy
      dsimp [h₁_fun]
      have h1 : h x / (2 * v) ≤ h y / (2 * v) :=
        div_le_div_of_nonneg_right (hh_mono hx hy hxy.le) (by positivity)
      linarith
    have hh₁_cont : ContinuousOn h₁_fun (Icc 0 1) :=
      (hh_cont.div_const (2 * v)).add (continuousOn_id.div_const 2)
    have hh₁_maps : MapsTo h₁_fun (Icc 0 1) (Icc 0 1) := by
      intro x hx
      refine ⟨?_, ?_⟩
      · rw [← hh₁_0]
        exact hh₁_strictMono.monotoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1
      · rw [← hh₁_1]
        exact hh₁_strictMono.monotoneOn hx (right_mem_Icc.mpr zero_le_one) hx.2
    have hh₁_surj : SurjOn h₁_fun (Icc 0 1) (Icc 0 1) := by
      have hsub : Icc (h₁_fun 0) (h₁_fun 1) ⊆ h₁_fun '' Icc 0 1 :=
        intermediate_value_Icc zero_le_one hh₁_cont
      rw [hh₁_0, hh₁_1] at hsub
      exact hsub
    let φ_sub : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t ↦ ⟨h₁_fun t.1, hh₁_maps t.2⟩
    have hφ_cont : Continuous φ_sub :=
      (continuousOn_iff_continuous_domRestrict.mp hh₁_cont).codRestrict fun t ↦ hh₁_maps t.2
    have hφ_bij : Function.Bijective φ_sub := by
      refine ⟨fun x y hxy ↦ Subtype.ext (hh₁_strictMono.injOn x.2 y.2 (congrArg Subtype.val hxy)),
        fun w ↦ ?_⟩
      obtain ⟨t, ht, htw⟩ := hh₁_surj w.2
      exact ⟨⟨t, ht⟩, Subtype.ext htw⟩
    let φ : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 :=
      hφ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ_sub hφ_bij)
    have hφ0 : φ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = ⟨0, left_mem_Icc.mpr zero_le_one⟩ :=
      Subtype.ext hh₁_0
    have hφ1 : φ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = ⟨1, right_mem_Icc.mpr zero_le_one⟩ :=
      Subtype.ext hh₁_1
    let Φ₀ : UnitAddCircle ≃ₜ UnitAddCircle := homeoUnitAddCircleOfIccHomeo φ hφ0 hφ1
    let Φ : UnitAddCircle ≃ₜ UnitAddCircle :=
      (Homeomorph.addLeft (-a₀)).trans (Φ₀.trans (Homeomorph.addLeft a₀))
    let τ : UnitAddCircle ≃ₜ UnitAddCircle := Φ.symm
    let C : ℝ≥0 := ⟨2 * v ^ (1 / p), by positivity⟩
    refine ⟨C, τ, fun x y ↦ ?_⟩
    wlog hxy_le : (AddCircle.equivIco (1 : ℝ) 0 (x - a₀) : ℝ) ≤
        (AddCircle.equivIco (1 : ℝ) 0 (y - a₀) : ℝ) generalizing x y
    · rw [edist_comm, edist_comm x y]
      exact this y x (le_of_not_ge hxy_le)
    obtain ⟨u, hu, hu_eq⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) (x - a₀)
    obtain ⟨w, hw, hw_eq⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) (y - a₀)
    have huw : u ≤ w := by
      have hu' : (AddCircle.equivIco (1 : ℝ) 0 (x - a₀) : ℝ) = u := by
        rw [← hu_eq]
        exact AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by simpa using hu)
      have hw' : (AddCircle.equivIco (1 : ℝ) 0 (y - a₀) : ℝ) = w := by
        rw [← hw_eq]
        exact AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) (by simpa using hw)
      simpa [hu', hw'] using hxy_le
    let s₁ := φ.symm ⟨u, Ico_subset_Icc_self hu⟩
    let s₂ := φ.symm ⟨w, Ico_subset_Icc_self hw⟩
    have hs₁_eq : h₁_fun s₁.1 = u := congrArg Subtype.val (φ.apply_symm_apply _)
    have hs₂_eq : h₁_fun s₂.1 = w := congrArg Subtype.val (φ.apply_symm_apply _)
    have hs₁₂ : s₁.1 ≤ s₂.1 := by
      by_contra hlt
      rw [not_le] at hlt
      have : h₁_fun s₂.1 < h₁_fun s₁.1 := hh₁_strictMono s₂.2 s₁.2 hlt
      linarith
    have hτx : τ x = a₀ + (s₁.1 : UnitAddCircle) := by
      apply Φ.injective
      simp only [τ, Homeomorph.apply_symm_apply, Φ, Homeomorph.trans_apply,
        Homeomorph.coe_addLeft]
      change x = a₀ + circleMapOfIccHomeo φ (-a₀ + (a₀ + (s₁.1 : UnitAddCircle)))
      have hcancel : -a₀ + (a₀ + (s₁.1 : UnitAddCircle)) = (s₁.1 : UnitAddCircle) := by abel
      rw [hcancel, circleMapOfIccHomeo_coe φ hφ0 hφ1 s₁.2]
      have : φ s₁ = ⟨u, Ico_subset_Icc_self hu⟩ := φ.apply_symm_apply _
      rw [this, hu_eq]
      abel
    have hτy : τ y = a₀ + (s₂.1 : UnitAddCircle) := by
      apply Φ.injective
      simp only [τ, Homeomorph.apply_symm_apply, Φ, Homeomorph.trans_apply,
        Homeomorph.coe_addLeft]
      change y = a₀ + circleMapOfIccHomeo φ (-a₀ + (a₀ + (s₂.1 : UnitAddCircle)))
      have hcancel : -a₀ + (a₀ + (s₂.1 : UnitAddCircle)) = (s₂.1 : UnitAddCircle) := by abel
      rw [hcancel, circleMapOfIccHomeo_coe φ hφ0 hφ1 s₂.2]
      have : φ s₂ = ⟨w, Ico_subset_Icc_self hw⟩ := φ.apply_symm_apply _
      rw [this, hw_eq]
      abel
    have hval_diff : dist ((f.comp ⟨τ, τ.continuous⟩) x) ((f.comp ⟨τ, τ.continuous⟩) y) =
        |g s₂.1 - g s₁.1| := by
      have h1 : (f.comp ⟨τ, τ.continuous⟩) x = f (a₀ + (s₁.1 : UnitAddCircle)) := by
        change f (τ x) = _; rw [hτx]
      have h2 : (f.comp ⟨τ, τ.continuous⟩) y = f (a₀ + (s₂.1 : UnitAddCircle)) := by
        change f (τ y) = _; rw [hτy]
      rw [Real.dist_eq, h1, h2, abs_sub_comm]
      dsimp only [g, a₀]
      rw [circleExcursion_def, circleExcursion_def]
      ring_nf
    have harc1 : |g s₂.1 - g s₁.1| ^ p ≤ 2 ^ p * v * (w - u) := by
      have h1 := hh_diff s₁.1 s₁.2 s₂.1 s₂.2 hs₁₂
      have h2 : h s₂.1 - h s₁.1 ≤ 2 * v * (w - u) := by
        rw [← hs₂_eq, ← hs₁_eq]
        dsimp [h₁_fun]
        have : h s₂.1 / (2 * v) + s₂.1 / 2 - (h s₁.1 / (2 * v) + s₁.1 / 2) =
            (h s₂.1 - h s₁.1) / (2 * v) + (s₂.1 - s₁.1) / 2 := by ring
        rw [this, mul_add, mul_div_cancel₀ _ (by positivity)]
        nlinarith [hv_real_pos, hs₁₂]
      have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hp
      have h3 : 2 * v * (w - u) ≤ 2 ^ p * v * (w - u) := by
        have hw_u : 0 ≤ w - u := sub_nonneg.mpr huw
        have hvw : 0 ≤ v * (w - u) := mul_nonneg hv_real_pos.le hw_u
        nlinarith [h2_le, hvw]
      exact h1.trans (h2.trans h3)
    have harc2 : |g s₂.1 - g s₁.1| ^ p ≤ 2 ^ p * v * (1 - (w - u)) := by
      have hex := isExcursion_circleExcursion f
      have htri : |g s₂.1 - g s₁.1| ≤ |g 1 - g s₂.1| + |g s₁.1 - g 0| := by
        have hg0 : g 0 = 0 := hex.zero_eq
        have hg1 : g 1 = 0 := hex.one_eq
        calc |g s₂.1 - g s₁.1| = |(g s₂.1 - g 1) + (g 0 - g s₁.1)| := by
              rw [hg0, hg1]; ring_nf
          _ ≤ |g s₂.1 - g 1| + |g 0 - g s₁.1| := abs_add_le _ _
          _ = |g 1 - g s₂.1| + |g s₁.1 - g 0| := by rw [abs_sub_comm (g s₂.1), abs_sub_comm (g 0)]
      have hpow1 : |g s₂.1 - g s₁.1| ^ p ≤ (|g 1 - g s₂.1| + |g s₁.1 - g 0|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) htri hp0.le
      have hpow2 := add_rpow_le_two_rpow hp (abs_nonneg (g 1 - g s₂.1)) (abs_nonneg (g s₁.1 - g 0))
      have hdiff1 := hh_diff s₂.1 s₂.2 1 (right_mem_Icc.mpr zero_le_one) s₂.2.2
      have hdiff0 := hh_diff 0 (left_mem_Icc.mpr zero_le_one) s₁.1 s₁.2 s₁.2.1
      have hsum_h : (h 1 - h s₂.1) + (h s₁.1 - h 0) ≤ 2 * v * (1 - (w - u)) := by
        have hw_u_eq : 1 - (w - u) = (h₁_fun 1 - h₁_fun s₂.1) + (h₁_fun s₁.1 - h₁_fun 0) := by
          rw [hh₁_1, hh₁_0, hs₂_eq, hs₁_eq]; ring
        rw [hw_u_eq]
        dsimp [h₁_fun]
        have h_alg : (h 1 / (2 * v) + 1 / 2 - (h s₂.1 / (2 * v) + s₂.1 / 2)) +
            (h s₁.1 / (2 * v) + s₁.1 / 2 - (h 0 / (2 * v) + 0 / 2)) =
            ((h 1 - h s₂.1) + (h s₁.1 - h 0)) / (2 * v) + ((1 - s₂.1) + (s₁.1 - 0)) / 2 := by ring
        rw [h_alg, mul_add, mul_div_cancel₀ _ (by positivity)]
        nlinarith [hv_real_pos, s₁.2.1, s₂.2.2]
      calc |g s₂.1 - g s₁.1| ^ p
          ≤ 2 ^ (p - 1) * (|g 1 - g s₂.1| ^ p + |g s₁.1 - g 0| ^ p) := hpow1.trans hpow2
        _ ≤ 2 ^ (p - 1) * ((h 1 - h s₂.1) + (h s₁.1 - h 0)) := by gcongr
        _ ≤ 2 ^ (p - 1) * (2 * v * (1 - (w - u))) := by gcongr
        _ = (2 ^ (p - 1) * 2) * v * (1 - (w - u)) := by ring
        _ = 2 ^ p * v * (1 - (w - u)) := by
            rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
            ring
    have hdist_circ : min (w - u) (1 - (w - u)) ≤ dist x y := by
      have hdx : dist x y = dist (x - a₀) (y - a₀) := (dist_sub_right x y a₀).symm
      rw [hdx, ← hu_eq, ← hw_eq, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
      set d := w - u
      have h_neg : u - w = -d := by simp [d]
      rw [h_neg]
      have hd0 : 0 ≤ d := sub_nonneg.mpr huw
      have hd1 : d < 1 := by linarith [hu.1, hw.2]
      rcases le_or_gt d (1 / 2) with hd_half | hd_half
      · have hr : round (-d) = 0 := round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
        rw [hr, Int.cast_zero, sub_zero, abs_neg, abs_of_nonneg hd0]
        exact min_le_left _ _
      · have hr : round (-d) = -1 := by
          rw [round_eq_iff]
          constructor <;> linarith
        rw [hr, Int.cast_neg, Int.cast_one, sub_neg_eq_add,
          abs_of_nonneg (by linarith : 0 ≤ -d + 1)]
        have h_eq1 : -d + 1 = 1 - d := by ring
        rw [h_eq1]
        exact min_le_right _ _
    have hmain_rpow : dist ((f.comp ⟨τ, τ.continuous⟩) x) ((f.comp ⟨τ, τ.continuous⟩) y) ^ p ≤
        (2 * v ^ (1 / p)) ^ p * dist x y := by
      rw [hval_diff, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hv_real_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
      have hmin_bound : |g s₂.1 - g s₁.1| ^ p ≤ 2 ^ p * v * min (w - u) (1 - (w - u)) := by
        rw [mul_min_of_nonneg _ _ (by positivity)]
        exact le_min harc1 harc2
      exact hmin_bound.trans (mul_le_mul_of_nonneg_left hdist_circ (by positivity))
    have hmain_real : dist ((f.comp ⟨τ, τ.continuous⟩) x) ((f.comp ⟨τ, τ.continuous⟩) y) ≤
        (C : ℝ) * dist x y ^ (1 / p) := by
      have h1 : dist ((f.comp ⟨τ, τ.continuous⟩) x) ((f.comp ⟨τ, τ.continuous⟩) y) =
          (dist ((f.comp ⟨τ, τ.continuous⟩) x) ((f.comp ⟨τ, τ.continuous⟩) y) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
      rw [h1]
      calc (dist ((f.comp ⟨τ, τ.continuous⟩) x) ((f.comp ⟨τ, τ.continuous⟩) y) ^ p) ^ (1 / p)
          ≤ ((2 * v ^ (1 / p)) ^ p * dist x y) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) hmain_rpow (by positivity)
        _ = ((2 * v ^ (1 / p)) ^ p) ^ (1 / p) * dist x y ^ (1 / p) :=
            Real.mul_rpow (by positivity) dist_nonneg
        _ = (C : ℝ) * dist x y ^ (1 / p) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
            rfl
    rw [edist_dist, edist_dist]
    change ENNReal.ofReal (dist ((f.comp ⟨τ, τ.continuous⟩) x) ((f.comp ⟨τ, τ.continuous⟩) y)) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (1 / p)
    calc ENNReal.ofReal
          (dist ((f.comp ⟨τ, τ.continuous⟩) x) ((f.comp ⟨τ, τ.continuous⟩) y))
        ≤ ENNReal.ofReal ((C : ℝ) * dist x y ^ (1 / p)) :=
          ENNReal.ofReal_le_ofReal hmain_real
      _ = (C : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (1 / p) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity)]
  · push Not at hconst
    refine ⟨0, Homeomorph.refl UnitAddCircle, fun x y ↦ ?_⟩
    simp [hconst x y]

end Papers.arxiv_2401_08479

