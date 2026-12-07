module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Vardhan Makkuva, Marco Bondaschi,
   Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar, "Local to Global:
   Learning Dynamics and Effect of Initialization for Transformers", arXiv:2406.03072 (v2),
   https://arxiv.org/abs/2406.03072v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03072.CanonicalLoss

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt

/-!
# Canonical 2D Loss Landscape and Critical-Point Classification

This module formalizes, under standard Lean axioms, the complete 2D critical-point and loss
landscape classification for the optimal-bias canonical transformer loss `canonicalLoss` for
`p, q ∈ (0, 1)`, `p + q ≠ 1`, and `1 ≤ N`. It defines the global-minimum locus `thetaGlobalSet`,
suboptimal local-minimum locus `thetaLocalMinSet`, local-maximum locus `thetaLocalMaxSet`, and
strict-saddle locus `thetaSaddleSet`, establishes their optimal-bias embedding bridges to the 3D
critical sets in `CanonicalBiasLoss`, classifies all stationary points, global minima, bad local
minima, all local minima, local maxima, and strict saddle points, proves the strict entropy-rate vs
marginal-entropy loss ordering, and provides both the local-minimum terminology counterexample and
explicit non-vacuity witnesses in the low-switching (`p + q < 1`) and high-switching (`p + q > 1`)
regimes.

## Main declarations

- `thetaGlobalSet`, `mem_thetaGlobalSet_iff`, `thetaLocalMinSet`, `mem_thetaLocalMinSet_iff`,
  `thetaLocalMaxSet`, `mem_thetaLocalMaxSet_iff`, `thetaSaddleSet`, `mem_thetaSaddleSet_iff`:
  the four 2D critical-point loci.
- `embedOptimalBias_mem_gammaGlobalSet_iff`, `embedOptimalBias_mem_gammaLocalMinSet_iff`,
  `embedOptimalBias_mem_gammaSaddleSet_iff`: optimal-bias embedding equivalences between the 2D
  and 3D critical sets.
- `canonicalLoss_eq_entropyRate_of_mem_thetaGlobalSet`,
  `canonicalLoss_eq_marginalEntropy_of_mem_thetaLocalMinSet`,
  `canonicalLoss_eq_marginalEntropy_of_mem_thetaLocalMaxSet`,
  `canonicalLoss_eq_marginalEntropy_of_mem_thetaSaddleSet`, `entropyRate_le_canonicalLoss`,
  `canonicalLoss_strict_ordering`: loss evaluations, global lower bound, and strict loss ordering.
- `setOf_hasGradientAt_canonicalLoss`, `isMinOn_canonicalLoss_iff`,
  `isLocalMin_of_mem_thetaLocalMinSet`, `isLocalMax_of_mem_thetaLocalMaxSet`,
  `saddle_of_mem_thetaSaddleSet`, `isBadLocalMin_canonicalLoss_iff`,
  `isLocalMin_canonicalLoss_iff`, `isLocalMax_canonicalLoss_iff`, `isSaddle_canonicalLoss_iff`:
  complete 2D critical-point and extremum characterizations.
- `not_mem_thetaLocalMinSet_of_globalMin`, `canonical_nonvacuity_lowSwitch_witness`,
  `canonical_nonvacuity_highSwitch_witness`: formal counterexample and concrete regime witnesses.

## Source correspondence

- `arXiv:2406.03072v2`, `background.tex`.
- `arXiv:2406.03072v2`, `loss_wo_bias.tex`.

## Formalization Notes

In `arXiv:2406.03072v2`, `background.tex` (`\label{thm:all_character}`(ii)), `Θ_min(p, q)` is
described as "the set of all local minima" rather than "the set of all bad local minima", even
though global minima in `Θ_*(p, q)` are also local minima under the paper's own neighborhood
definition (`not_mem_thetaLocalMinSet_of_globalMin`). The full set of local minima is
`thetaGlobalSet p q ∪ thetaLocalMinSet p q` (`isLocalMin_canonicalLoss_iff`), whereas
`thetaLocalMinSet p q` characterizes all suboptimal local minima
(`isBadLocalMin_canonicalLoss_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2406_03072

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix RealInnerProductSpace InnerProductSpace

/-! ### Private 2D landscape helpers -/

section PrivateLandscapeHelpers

private lemma strictMono_one_add_two_mul_abs2D :
    StrictMono (fun w : ℝ ↦ 1 + 2 * w * |w|) := by
  intro a b hab
  have hmul : a * |a| < b * |b| := by
    rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]
      nlinarith
    · rw [abs_of_nonpos ha, abs_of_pos hb]
      nlinarith [sq_nonneg a, sq_nonneg b]
    · exact absurd (ha.trans hab) (not_lt.mpr hb)
    · rw [abs_of_pos ha, abs_of_pos hb]
      nlinarith
  linarith

private lemma one_add_two_mul_abs_eq_zero_iff2D (w : ℝ) :
    1 + 2 * w * |w| = 0 ↔ w = -1 / Real.sqrt 2 := by
  constructor
  · intro h
    have hw_neg : w < 0 := by
      by_contra hw
      have hw0 : 0 ≤ w := not_lt.mp hw
      have hpos : 0 < 1 + 2 * w * |w| := by
        rw [abs_of_nonneg hw0]
        nlinarith
      linarith
    rw [abs_of_neg hw_neg] at h
    have hsq : w ^ 2 = 1 / 2 := by linarith
    have hsqrt : Real.sqrt (w ^ 2) = Real.sqrt (1 / 2) := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hw_neg, Real.sqrt_div (by norm_num),
      Real.sqrt_one] at hsqrt
    rw [← neg_neg w, hsqrt]
    ring
  · rintro rfl
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hw_neg : (-1 / Real.sqrt 2 : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hsqrt_pos
    rw [abs_of_neg hw_neg]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hsqrt_pos.ne']
    linarith

private lemma norm_le_sum_abs2D {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ i : Fin n, |x i| := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin n, |x i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ∀ i ∈ Finset.univ, |x i| ^ 2 ≤ |x i| * ∑ j : Fin n, |x j| := fun i _ ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i))
        (abs_nonneg (x i))
    calc ∑ i : Fin n, ‖x i‖ ^ 2 = ∑ i : Fin n, |x i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ i : Fin n, |x i| * ∑ j : Fin n, |x j| := Finset.sum_le_sum hle
      _ = (∑ i : Fin n, |x i|) ^ 2 := by rw [← Finset.sum_mul, sq]
  nlinarith [norm_nonneg x, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (x i)]

private lemma deriv_phi_comp_nonneg2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {E : ℝ} (h : 0 ≤ (p + q - 1) * E) :
    phi p q 0 ≤ phi p q E := by
  have hpi : 0 < piZero p q * piOne p q := mul_pos (piZero_pos hp hq) (piOne_pos hp hq)
  have hd : HasDerivAt (phi p q) (deriv (phi p q) 0) 0 := by
    rw [deriv_phi hp hq 0]
    exact hasDerivAt_phi hp hq 0
  rcases lt_trichotomy E 0 with hlt | rfl | hgt
  · have hpq : p + q - 1 ≤ 0 := by nlinarith
    have hd0 : deriv (phi p q) 0 ≤ 0 := by
      rw [deriv_phi_zero hp hq]
      exact mul_nonpos_of_nonneg_of_nonpos hpi.le hpq
    have hs := (strictConvexOn_phi hp hq).slope_lt_of_hasDerivAt (Set.mem_univ E) (Set.mem_univ 0)
      hlt hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hs
    nlinarith
  · exact le_rfl
  · have hpq : 0 ≤ p + q - 1 := by nlinarith
    have hd0 : 0 ≤ deriv (phi p q) 0 := by
      rw [deriv_phi_zero hp hq]
      exact mul_nonneg hpi.le hpq
    have hs := (strictConvexOn_phi hp hq).lt_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ E)
      hgt hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hs
    nlinarith

private lemma eStar_pos_iff2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < eStar p q ↔ p + q < 1 := by
  rw [eStar_def, Real.log_pos_iff (div_pos (mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2))
    (mul_pos hp.1 hq.1)).le, one_lt_div (mul_pos hp.1 hq.1)]
  constructor <;> intro h <;> nlinarith

private lemma eStar_neg_iff2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : eStar p q < 0 ↔ 1 < p + q := by
  rw [eStar_def, Real.log_neg_iff (div_pos (mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2))
    (mul_pos hp.1 hq.1)), div_lt_one (mul_pos hp.1 hq.1)]
  constructor <;> intro h <;> nlinarith

private lemma eStar_ne_zero2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) : eStar p q ≠ 0 := by
  rcases lt_or_gt_of_ne hpq with h | h
  · exact ((eStar_pos_iff2D hp hq).mpr h).ne'
  · exact ((eStar_neg_iff2D hp hq).mpr h).ne

private lemma phi_le_phi_zero_local2D {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {E : ℝ}
    (h : (0 ≤ E ∧ E ≤ eStar p q) ∨ (eStar p q ≤ E ∧ E ≤ 0)) :
    phi p q E ≤ phi p q 0 := by
  rcases h with ⟨h0, he⟩ | ⟨he, h0⟩
  · by_cases hE0 : E = 0
    · rw [hE0]
    · by_cases hEe : E = eStar p q
      · rw [hEe]
        exact isMinOn_phi_eStar hp hq (Set.mem_univ 0)
      · have hlt0 : 0 < E := lt_of_le_of_ne h0 (Ne.symm hE0)
        have hltE : E < eStar p q := lt_of_le_of_ne he hEe
        have he_pos : 0 < eStar p q := hlt0.trans hltE
        let a := E / eStar p q
        have ha0 : 0 ≤ a := div_nonneg h0 he_pos.le
        have ha1 : a ≤ 1 := (div_le_one he_pos).mpr he
        have hconv := (strictConvexOn_phi hp hq).convexOn.2 (Set.mem_univ 0)
          (Set.mem_univ (eStar p q)) (sub_nonneg.mpr ha1) ha0 (by ring)
        have hcomb : (1 - a) • (0 : ℝ) + a • eStar p q = E := by
          simp only [smul_eq_mul, mul_zero, zero_add, a]
          exact div_mul_cancel₀ E he_pos.ne'
        rw [hcomb] at hconv
        simp only [smul_eq_mul] at hconv
        have hmin : phi p q (eStar p q) ≤ phi p q 0 := isMinOn_phi_eStar hp hq (Set.mem_univ 0)
        nlinarith [hmin]
  · by_cases hE0 : E = 0
    · rw [hE0]
    · by_cases hEe : E = eStar p q
      · rw [hEe]
        exact isMinOn_phi_eStar hp hq (Set.mem_univ 0)
      · have hlt0 : E < 0 := lt_of_le_of_ne h0 hE0
        have hltE : eStar p q < E := lt_of_le_of_ne he (Ne.symm hEe)
        have he_neg : eStar p q < 0 := hltE.trans hlt0
        let a := E / eStar p q
        have ha0 : 0 ≤ a := div_nonneg_of_nonpos h0 he_neg.le
        have ha1 : a ≤ 1 := by
          have h1 : (-E) / (-eStar p q) ≤ 1 :=
            (div_le_one (neg_pos.mpr he_neg)).mpr (neg_le_neg he)
          rwa [neg_div_neg_eq, ← show a = E / eStar p q from rfl] at h1
        have hconv := (strictConvexOn_phi hp hq).convexOn.2 (Set.mem_univ 0)
          (Set.mem_univ (eStar p q)) (sub_nonneg.mpr ha1) ha0 (by ring)
        have hcomb : (1 - a) • (0 : ℝ) + a • eStar p q = E := by
          simp only [smul_eq_mul, mul_zero, zero_add, a]
          exact div_mul_cancel₀ E he_neg.ne
        rw [hcomb] at hconv
        simp only [smul_eq_mul] at hconv
        have hmin : phi p q (eStar p q) ≤ phi p q 0 := isMinOn_phi_eStar hp hq (Set.mem_univ 0)
        nlinarith [hmin]

private lemma strictConvexOn_not_const_three {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    {x₁ x₂ x₃ v : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hv1 : f x₁ = v) (hv2 : f x₂ = v) (hv3 : f x₃ = v) : False := by
  have h13 : x₁ < x₃ := h12.trans h23
  let a : ℝ := (x₂ - x₁) / (x₃ - x₁)
  have ha0 : 0 < a := div_pos (sub_pos.mpr h12) (sub_pos.mpr h13)
  have ha1 : 0 < 1 - a := by
    have hlt1 : a < 1 := (div_lt_one (sub_pos.mpr h13)).mpr (by linarith)
    linarith
  have hconv := hf.2 (Set.mem_univ x₁) (Set.mem_univ x₃) h13.ne ha1 ha0 (by ring)
  have hcomb : (1 - a) • x₁ + a • x₃ = x₂ := by
    simp only [smul_eq_mul, a]
    field_simp [(sub_pos.mpr h13).ne']
    ring
  rw [hcomb, hv1, hv2, hv3] at hconv
  simp only [smul_eq_mul] at hconv
  linarith

private lemma not_eventually_canonicalLoss_eq_const {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    (θ : EuclideanSpace ℝ (Fin 2)) (v : ℝ) :
    ¬ ∀ᶠ x in 𝓝 θ, canonicalLoss p q hp hq N x = v := by
  rw [Metric.eventually_nhds_iff_ball]
  rintro ⟨r, hr, hball⟩
  obtain ⟨w', hw'_dist, hw'_ne⟩ : ∃ w' : ℝ, |w' - θ 1| < r / 2 ∧
      1 + 2 * w' * |w'| ≠ 0 := by
    by_cases h0 : 1 + 2 * θ 1 * |θ 1| = 0
    · refine ⟨θ 1 + r / 4, ?_, ?_⟩
      · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        linarith
      · rw [← h0]
        exact (strictMono_one_add_two_mul_abs2D (by linarith)).ne'
    · exact ⟨θ 1, by simp [hr], h0⟩
  set c := 1 + 2 * w' * |w'|
  have heval : ∀ e : ℝ, |e - θ 0| < r / 2 → phi p q (e ^ 2 * c) = v := by
    intro e he
    set x : EuclideanSpace ℝ (Fin 2) := !₂[e, w']
    have hx : x ∈ Metric.ball θ r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hle := norm_le_sum_abs2D (x - θ)
      rw [Fin.sum_univ_two] at hle
      have hc0 : |(x - θ) 0| = |e - θ 0| := rfl
      have hc1 : |(x - θ) 1| = |w' - θ 1| := rfl
      linarith
    have hval := hball x hx
    rwa [canonicalLoss_eq_phi hp hq hN x] at hval
  obtain ⟨s₁, s₂, s₃, hs12, hs23, hv1, hv2, hv3⟩ :
      ∃ s₁ s₂ s₃ : ℝ, s₁ < s₂ ∧ s₂ < s₃ ∧
        phi p q (s₁ * c) = v ∧ phi p q (s₂ * c) = v ∧ phi p q (s₃ * c) = v := by
    rcases le_or_gt 0 (θ 0) with h0 | h0
    · refine ⟨θ 0 ^ 2, (θ 0 + r / 6) ^ 2, (θ 0 + r / 3) ^ 2, by nlinarith, by nlinarith,
        heval (θ 0) (by simp [hr]),
        heval (θ 0 + r / 6) (by
          rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith),
        heval (θ 0 + r / 3) (by
          rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)⟩
    · refine ⟨θ 0 ^ 2, (θ 0 - r / 6) ^ 2, (θ 0 - r / 3) ^ 2, by nlinarith, by nlinarith,
        heval (θ 0) (by simp [hr]),
        heval (θ 0 - r / 6) (by
          rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith),
        heval (θ 0 - r / 3) (by
          rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; linarith)⟩
  rcases lt_or_gt_of_ne hw'_ne with hc_neg | hc_pos
  · exact strictConvexOn_not_const_three (strictConvexOn_phi hp hq)
      (mul_lt_mul_of_neg_right hs23 hc_neg) (mul_lt_mul_of_neg_right hs12 hc_neg) hv3 hv2 hv1
  · exact strictConvexOn_not_const_three (strictConvexOn_phi hp hq)
      (mul_lt_mul_of_pos_right hs12 hc_pos) (mul_lt_mul_of_pos_right hs23 hc_pos) hv1 hv2 hv3

end PrivateLandscapeHelpers

/-! ### 2D critical-point sets, 3D embedding bridges, and landscape classification -/

section CanonicalLandscape2D

/-- Set of 2D global minima `Θ_*(p, q) ⊆ ℝ²`. -/
noncomputable def thetaGlobalSet (p q : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|) = Real.log ((1 - p) * (1 - q) / (p * q))}

/-- Membership characterization for `thetaGlobalSet`. -/
@[simp, grind =]
theorem mem_thetaGlobalSet_iff (p q : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ thetaGlobalSet p q ↔
      θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|) = Real.log ((1 - p) * (1 - q) / (p * q)) :=
  Iff.rfl

/-- Set of 2D bad (suboptimal) local minima `Θ_min(p, q) ⊆ ℝ²`. -/
noncomputable def thetaLocalMinSet (p q : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 = 0 ∧ 0 < (p + q - 1) * (1 + 2 * θ 1 * |θ 1|)}

/-- Membership characterization for `thetaLocalMinSet`. -/
@[simp, grind =]
theorem mem_thetaLocalMinSet_iff (p q : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ thetaLocalMinSet p q ↔ θ 0 = 0 ∧ 0 < (p + q - 1) * (1 + 2 * θ 1 * |θ 1|) :=
  Iff.rfl

/-- Set of 2D local maxima `Θ_max(p, q) ⊆ ℝ²`. -/
noncomputable def thetaLocalMaxSet (p q : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 = 0 ∧ (p + q - 1) * (1 + 2 * θ 1 * |θ 1|) < 0}

/-- Membership characterization for `thetaLocalMaxSet`. -/
@[simp, grind =]
theorem mem_thetaLocalMaxSet_iff (p q : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ thetaLocalMaxSet p q ↔ θ 0 = 0 ∧ (p + q - 1) * (1 + 2 * θ 1 * |θ 1|) < 0 :=
  Iff.rfl

/-- Set of 2D saddle points `Θ_sad(p, q) = {(0, -1 / √2)} ⊆ ℝ²`. -/
noncomputable def thetaSaddleSet (_p _q : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 = 0 ∧ θ 1 = -1 / Real.sqrt 2}

/-- Membership characterization for `thetaSaddleSet`. -/
@[simp, grind =]
theorem mem_thetaSaddleSet_iff (p q : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    θ ∈ thetaSaddleSet p q ↔ θ 0 = 0 ∧ θ 1 = -1 / Real.sqrt 2 :=
  Iff.rfl

private lemma embedOptimalBias_coords (p q : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    (!₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] : EuclideanSpace ℝ (Fin 3)) 0 = θ 0 ∧
      (!₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] : EuclideanSpace ℝ (Fin 3)) 1 = θ 1 ∧
      (!₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] : EuclideanSpace ℝ (Fin 3)) 2 =
        optimalBias2D p q (θ 0) (θ 1) :=
  ⟨rfl, rfl, rfl⟩

/-- Optimal-bias embedding equivalence between `thetaGlobalSet` and `gammaGlobalSet`. -/
theorem embedOptimalBias_mem_gammaGlobalSet_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (θ : EuclideanSpace ℝ (Fin 2)) :
    !₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] ∈ gammaGlobalSet p q ↔
      θ ∈ thetaGlobalSet p q := by
  obtain ⟨h0, h1, h2⟩ := embedOptimalBias_coords p q θ
  rw [mem_gammaGlobalSet_iff, mem_thetaGlobalSet_iff, h0, h1, h2]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, optimalBias2D_target hp hq h⟩⟩

/-- Optimal-bias embedding equivalence between `thetaLocalMinSet` and `gammaLocalMinSet`. -/
theorem embedOptimalBias_mem_gammaLocalMinSet_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (θ : EuclideanSpace ℝ (Fin 2)) :
    !₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] ∈ gammaLocalMinSet p q ↔
      θ ∈ thetaLocalMinSet p q := by
  obtain ⟨h0, h1, h2⟩ := embedOptimalBias_coords p q θ
  rw [mem_gammaLocalMinSet_iff, mem_thetaLocalMinSet_iff, h0, h1, h2]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, ?_⟩⟩
  rw [h.1, optimalBias2D_zero_e hp hq]

/-- Optimal-bias embedding equivalence between `thetaLocalMaxSet ∪ thetaSaddleSet` and
`gammaSaddleSet` when `p + q ≠ 1`. -/
theorem embedOptimalBias_mem_gammaSaddleSet_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) (θ : EuclideanSpace ℝ (Fin 2)) :
    !₂[θ 0, θ 1, optimalBias2D p q (θ 0) (θ 1)] ∈ gammaSaddleSet p q ↔
      θ ∈ thetaLocalMaxSet p q ∪ thetaSaddleSet p q := by
  obtain ⟨h0, h1, h2⟩ := embedOptimalBias_coords p q θ
  rw [mem_gammaSaddleSet_iff, h0, h1, h2]
  constructor
  · rintro ⟨he0, hle, _⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨he0, hlt⟩
    · exact Or.inr ⟨he0, (one_add_two_mul_abs_eq_zero_iff2D (θ 1)).mp
        ((mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hpq))⟩
  · rintro (⟨he0, hlt⟩ | ⟨he0, hw⟩)
    · exact ⟨he0, hlt.le, by rw [he0, optimalBias2D_zero_e hp hq]⟩
    · refine ⟨he0, ?_, by rw [he0, optimalBias2D_zero_e hp hq]⟩
      rw [(one_add_two_mul_abs_eq_zero_iff2D (θ 1)).mpr hw, mul_zero]

/-- Every point of `thetaGlobalSet p q` evaluates to `entropyRate p q`. -/
theorem canonicalLoss_eq_entropyRate_of_mem_thetaGlobalSet {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ thetaGlobalSet p q) :
    canonicalLoss p q hp hq N θ = entropyRate p q := by
  rw [mem_thetaGlobalSet_iff] at hθ
  rw [canonicalLoss_eq_phi hp hq hN θ, hθ, ← eStar_def, phi_eStar_eq_entropyRate hp hq]

/-- Every point of `thetaLocalMinSet p q` evaluates to `marginalEntropy p q`. -/
theorem canonicalLoss_eq_marginalEntropy_of_mem_thetaLocalMinSet {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ thetaLocalMinSet p q) :
    canonicalLoss p q hp hq N θ = marginalEntropy p q := by
  rw [mem_thetaLocalMinSet_iff] at hθ
  rw [canonicalLoss_eq_phi hp hq hN θ, hθ.1]
  simp [phi_zero_eq_marginalEntropy hp hq]

/-- Every point of `thetaLocalMaxSet p q` evaluates to `marginalEntropy p q`. -/
theorem canonicalLoss_eq_marginalEntropy_of_mem_thetaLocalMaxSet {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ thetaLocalMaxSet p q) :
    canonicalLoss p q hp hq N θ = marginalEntropy p q := by
  rw [mem_thetaLocalMaxSet_iff] at hθ
  rw [canonicalLoss_eq_phi hp hq hN θ, hθ.1]
  simp [phi_zero_eq_marginalEntropy hp hq]

/-- Every point of `thetaSaddleSet p q` evaluates to `marginalEntropy p q`. -/
theorem canonicalLoss_eq_marginalEntropy_of_mem_thetaSaddleSet {p q : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ thetaSaddleSet p q) :
    canonicalLoss p q hp hq N θ = marginalEntropy p q := by
  rw [mem_thetaSaddleSet_iff] at hθ
  rw [canonicalLoss_eq_phi hp hq hN θ, hθ.1]
  simp [phi_zero_eq_marginalEntropy hp hq]

/-- Lower bound: `entropyRate p q ≤ canonicalLoss p q hp hq N θ` for all `θ : ℝ²`. -/
theorem entropyRate_le_canonicalLoss {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 2)) :
    entropyRate p q ≤ canonicalLoss p q hp hq N θ := by
  rw [canonicalLoss_eq_phi hp hq hN θ, ← phi_eStar_eq_entropyRate hp hq]
  exact isMinOn_phi_eStar hp hq (Set.mem_univ _)

/-- Complete 2D critical-point classification when `p + q ≠ 1` and `1 ≤ N`. -/
theorem setOf_hasGradientAt_canonicalLoss {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    {θ : EuclideanSpace ℝ (Fin 2) | HasGradientAt (canonicalLoss p q hp hq N) 0 θ} =
      thetaGlobalSet p q ∪ thetaLocalMinSet p q ∪ thetaLocalMaxSet p q ∪ thetaSaddleSet p q := by
  ext θ
  rw [Set.mem_ofPred_eq]
  constructor
  · intro hgrad
    have hzero := (hasGradientAt_canonicalLoss hp hq hN θ).unique hgrad
    rcases eq_or_ne (deriv (phi p q) (θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|))) 0 with hd0 | hdne
    · exact Or.inl (Or.inl (Or.inl ((deriv_phi_eq_zero_iff hp hq _).mp hd0)))
    · have hvec : !₂[2 * (1 + 2 * θ 1 * |θ 1|) * θ 0, 4 * θ 0 ^ 2 * |θ 1|] = 0 :=
        (smul_eq_zero.mp hzero).resolve_left hdne
      have hc0 : 2 * (1 + 2 * θ 1 * |θ 1|) * θ 0 = 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hvec
        simpa using this
      have hc1 : 4 * θ 0 ^ 2 * |θ 1| = 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hvec
        simpa using this
      by_cases he0 : θ 0 = 0
      · rcases lt_trichotomy ((p + q - 1) * (1 + 2 * θ 1 * |θ 1|)) 0 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨he0, hlt⟩)
        · exact Or.inr ⟨he0, (one_add_two_mul_abs_eq_zero_iff2D (θ 1)).mp
            ((mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hpq))⟩
        · exact Or.inl (Or.inl (Or.inr ⟨he0, hgt⟩))
      · have hw0 : θ 1 = 0 := by
          have h := (mul_eq_zero.mp hc1).resolve_left
            (mul_ne_zero (by norm_num) (pow_ne_zero 2 he0))
          exact abs_eq_zero.mp h
        rw [hw0, abs_zero, mul_zero, add_zero, mul_one] at hc0
        exact absurd ((mul_eq_zero.mp hc0).resolve_left (by norm_num)) he0
  · rintro (((h | h) | h) | h)
    · convert hasGradientAt_canonicalLoss hp hq hN θ using 1
      rw [mem_thetaGlobalSet_iff, ← eStar_def] at h
      rw [h, deriv_phi_eStar hp hq, zero_smul]
    · rw [mem_thetaLocalMinSet_iff] at h
      convert hasGradientAt_canonicalLoss hp hq hN θ using 1
      ext i
      fin_cases i <;> simp [h.1]
    · rw [mem_thetaLocalMaxSet_iff] at h
      convert hasGradientAt_canonicalLoss hp hq hN θ using 1
      ext i
      fin_cases i <;> simp [h.1]
    · rw [mem_thetaSaddleSet_iff] at h
      convert hasGradientAt_canonicalLoss hp hq hN θ using 1
      ext i
      fin_cases i <;> simp [h.1]

/-- Global minimality in 2D: `IsMinOn (canonicalLoss ...) Set.univ θ ↔ θ ∈ thetaGlobalSet p q`. -/
theorem isMinOn_canonicalLoss_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (θ : EuclideanSpace ℝ (Fin 2)) :
    IsMinOn (canonicalLoss p q hp hq N) Set.univ θ ↔ θ ∈ thetaGlobalSet p q := by
  have hex : ∃ θ₀ : EuclideanSpace ℝ (Fin 2), θ₀ ∈ thetaGlobalSet p q := by
    by_cases h0 : 0 ≤ eStar p q
    · refine ⟨!₂[Real.sqrt (eStar p q), 0], ?_⟩
      rw [mem_thetaGlobalSet_iff, ← eStar_def]
      simp [Real.sq_sqrt h0]
    · have hneg : 0 ≤ -eStar p q := by linarith
      refine ⟨!₂[Real.sqrt (-eStar p q), -1], ?_⟩
      rw [mem_thetaGlobalSet_iff, ← eStar_def]
      simp [Real.sq_sqrt hneg]
      ring
  constructor
  · intro hmin
    obtain ⟨θ₀, hθ₀⟩ := hex
    have hle : canonicalLoss p q hp hq N θ ≤ canonicalLoss p q hp hq N θ₀ :=
      hmin (Set.mem_univ θ₀)
    rw [canonicalLoss_eq_entropyRate_of_mem_thetaGlobalSet hp hq hN hθ₀,
      canonicalLoss_eq_phi hp hq hN θ, ← phi_eStar_eq_entropyRate hp hq] at hle
    exact (phi_eq_phi_eStar_iff hp hq _).mp
      (le_antisymm hle (isMinOn_phi_eStar hp hq (Set.mem_univ _)))
  · intro hθ θ' _
    rw [canonicalLoss_eq_entropyRate_of_mem_thetaGlobalSet hp hq hN hθ]
    exact entropyRate_le_canonicalLoss hp hq hN θ'

/-- Every point of `thetaLocalMinSet p q` is a local minimum of `canonicalLoss`. -/
theorem isLocalMin_of_mem_thetaLocalMinSet {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : θ ∈ thetaLocalMinSet p q) :
    IsLocalMin (canonicalLoss p q hp hq N) θ := by
  rw [mem_thetaLocalMinSet_iff] at hθ
  have hc : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (p + q - 1) * (1 + 2 * x 1 * |x 1|)) θ :=
    continuousAt_const.mul (continuousAt_const.add
      ((continuousAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt).mul
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt.abs))
  have hnb : ∀ᶠ x in 𝓝 θ, 0 < (p + q - 1) * (1 + 2 * x 1 * |x 1|) :=
    hc.eventually (lt_mem_nhds hθ.2)
  rw [IsLocalMin, IsMinFilter]
  filter_upwards [hnb] with x hx
  rw [canonicalLoss_eq_phi hp hq hN x, canonicalLoss_eq_phi hp hq hN θ, hθ.1]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
  refine deriv_phi_comp_nonneg2D hp hq ?_
  rw [show (p + q - 1) * (x 0 ^ 2 * (1 + 2 * x 1 * |x 1|)) =
    x 0 ^ 2 * ((p + q - 1) * (1 + 2 * x 1 * |x 1|)) by ring]
  exact mul_nonneg (sq_nonneg _) hx.le

/-- Every point of `thetaLocalMaxSet p q` is a local maximum of `canonicalLoss` when
`p + q ≠ 1`. -/
theorem isLocalMax_of_mem_thetaLocalMaxSet {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ thetaLocalMaxSet p q) :
    IsLocalMax (canonicalLoss p q hp hq N) θ := by
  rw [mem_thetaLocalMaxSet_iff] at hθ
  have hc1 : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (p + q - 1) * (1 + 2 * x 1 * |x 1|)) θ :=
    continuousAt_const.mul (continuousAt_const.add
      ((continuousAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt).mul
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt.abs))
  have hcE : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      |x 0 ^ 2 * (1 + 2 * x 1 * |x 1|)|) θ :=
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt.pow 2).mul
      (continuousAt_const.add ((continuousAt_const.mul
        (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt).mul
          (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.continuousAt.abs))).abs
  have hE0 : |θ 0 ^ 2 * (1 + 2 * θ 1 * |θ 1|)| < |eStar p q| := by
    rw [hθ.1]
    simpa using abs_pos.mpr (eStar_ne_zero2D hp hq hpq)
  have hnb : ∀ᶠ x in 𝓝 θ, (p + q - 1) * (1 + 2 * x 1 * |x 1|) < 0 ∧
      |x 0 ^ 2 * (1 + 2 * x 1 * |x 1|)| < |eStar p q| :=
    (hc1.eventually (gt_mem_nhds hθ.2)).and (hcE.eventually (gt_mem_nhds hE0))
  rw [IsLocalMax, IsMaxFilter]
  filter_upwards [hnb] with x ⟨hneg, hElt⟩
  rw [canonicalLoss_eq_phi hp hq hN x, canonicalLoss_eq_phi hp hq hN θ, hθ.1]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
  refine phi_le_phi_zero_local2D hp hq ?_
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hpq) with hpq_lt | hpq_gt
  · have hs_pos : 0 < 1 + 2 * x 1 * |x 1| :=
      (mul_neg_iff.mp hneg).elim (fun ⟨h1, _⟩ ↦ absurd hpq_lt h1.not_gt) (fun ⟨_, h2⟩ ↦ h2)
    have hE_nn : 0 ≤ x 0 ^ 2 * (1 + 2 * x 1 * |x 1|) := mul_nonneg (sq_nonneg _) hs_pos.le
    rw [abs_of_nonneg hE_nn, abs_of_pos ((eStar_pos_iff2D hp hq).mpr (by linarith))] at hElt
    exact Or.inl ⟨hE_nn, hElt.le⟩
  · have hs_neg : 1 + 2 * x 1 * |x 1| < 0 :=
      (mul_neg_iff.mp hneg).elim (fun ⟨_, h2⟩ ↦ h2) (fun ⟨h1, _⟩ ↦ absurd hpq_gt h1.not_gt)
    have hE_np : x 0 ^ 2 * (1 + 2 * x 1 * |x 1|) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hs_neg.le
    rw [abs_of_nonpos hE_np, abs_of_neg ((eStar_neg_iff2D hp hq).mpr (by linarith))] at hElt
    exact Or.inr ⟨by linarith, hE_np⟩

/-- Every point of `thetaSaddleSet p q` is a strict saddle point of `canonicalLoss` when
`p + q ≠ 1`. -/
theorem saddle_of_mem_thetaSaddleSet {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ thetaSaddleSet p q) :
    HasGradientAt (canonicalLoss p q hp hq N) 0 θ ∧
      ¬ IsLocalMin (canonicalLoss p q hp hq N) θ ∧
      ¬ IsLocalMax (canonicalLoss p q hp hq N) θ ∧
      (∀ r > 0, ∃ θ₁ ∈ Metric.ball θ r,
        canonicalLoss p q hp hq N θ₁ < canonicalLoss p q hp hq N θ) ∧
      (∀ r > 0, ∃ θ₂ ∈ Metric.ball θ r,
        canonicalLoss p q hp hq N θ < canonicalLoss p q hp hq N θ₂) := by
  have hmem := hθ
  rw [mem_thetaSaddleSet_iff] at hθ
  have hgrad : HasGradientAt (canonicalLoss p q hp hq N) 0 θ := by
    have hset := setOf_hasGradientAt_canonicalLoss hp hq hpq hN
    exact Set.mem_ofPred_eq.mp (hset.symm ▸ Or.inr hmem)
  have hw0 : 1 + 2 * θ 1 * |θ 1| = 0 := (one_add_two_mul_abs_eq_zero_iff2D (θ 1)).mpr hθ.2
  have hpi : 0 < piZero p q * piOne p q := mul_pos (piZero_pos hp hq) (piOne_pos hp hq)
  have hex_sign : ∀ (s : ℝ), s ≠ 0 → ∀ r > 0, ∃ θ' ∈ Metric.ball θ r,
      0 < s * (canonicalLoss p q hp hq N θ' - canonicalLoss p q hp hq N θ) := by
    intro s hs r hr
    have ⟨w', hw'_dist, hw'_sign⟩ : ∃ w' : ℝ, |w' - θ 1| < r / 2 ∧
        s * ((p + q - 1) * (1 + 2 * w' * |w'|)) > 0 := by
      rcases lt_or_gt_of_ne (mul_ne_zero hs (sub_ne_zero.mpr hpq)) with hlt | hgt
      · refine ⟨θ 1 - r / 4, ?_, ?_⟩
        · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
          linarith
        · have h1w : 1 + 2 * (θ 1 - r / 4) * |θ 1 - r / 4| < 0 := by
            rw [← hw0]
            exact strictMono_one_add_two_mul_abs2D (by linarith)
          nlinarith
      · refine ⟨θ 1 + r / 4, ?_, ?_⟩
        · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
          linarith
        · have h1w : 0 < 1 + 2 * (θ 1 + r / 4) * |θ 1 + r / 4| := by
            rw [← hw0]
            exact strictMono_one_add_two_mul_abs2D (by linarith)
          nlinarith
    set c := 1 + 2 * w' * |w'|
    have hslope : Tendsto (slope (fun t : ℝ ↦ s * (phi p q (t * c) - phi p q 0)) 0) (𝓝[≠] 0)
        (𝓝 (s * (piZero p q * piOne p q * ((p + q - 1) * c)))) := by
      have hphi0 : HasDerivAt (fun t : ℝ ↦ phi p q (t * c))
          (piZero p q * piOne p q * ((p + q - 1) * c)) 0 := by
        have hcomp := (hasDerivAt_phi hp hq (0 * c)).comp 0 ((hasDerivAt_id 0).mul_const c)
        rw [zero_mul, ← deriv_phi hp hq 0, deriv_phi_zero hp hq] at hcomp
        simpa [Function.comp_def, mul_assoc] using hcomp
      exact hasDerivAt_iff_tendsto_slope.mp ((hphi0.sub_const _).const_mul s)
    have hlim_pos : 0 < s * (piZero p q * piOne p q * ((p + q - 1) * c)) := by
      rw [show s * (piZero p q * piOne p q * ((p + q - 1) * c)) =
        (piZero p q * piOne p q) * (s * ((p + q - 1) * c)) by ring]
      exact mul_pos hpi hw'_sign
    have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < s * (phi p q (t * c) - phi p q 0) := by
      have hpos0 : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
          0 < slope (fun t : ℝ ↦ s * (phi p q (t * c) - phi p q 0)) 0 t :=
        hslope.eventually (lt_mem_nhds hlim_pos)
      filter_upwards [nhdsWithin_mono (0 : ℝ) (fun _ ht ↦ ne_of_gt ht) hpos0,
        eventually_mem_nhdsWithin] with t ht htpos
      rw [slope_def_field, zero_mul, sub_self, mul_zero, sub_zero, sub_zero,
        lt_div_iff₀ htpos, zero_mul] at ht
      exact ht
    have hsq_tend : Tendsto (fun e : ℝ ↦ e ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans
          (by simp))
        (eventually_mem_nhdsWithin.mono fun e (he : 0 < e) ↦ pow_pos he 2)
    have hev_e : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e < r / 2 :=
      ((continuousAt_id : ContinuousAt id (0 : ℝ)).eventually
        (gt_mem_nhds (by positivity))).filter_mono nhdsWithin_le_nhds
    obtain ⟨e, he_pos, he_lt, hphi_pos⟩ :=
      (eventually_mem_nhdsWithin.and (hev_e.and (hsq_tend.eventually hev_pos))).exists
    set θ' : EuclideanSpace ℝ (Fin 2) := !₂[e, w']
    refine ⟨θ', Metric.mem_ball.mpr ?_, ?_⟩
    · rw [dist_eq_norm]
      have hle := norm_le_sum_abs2D (θ' - θ)
      rw [Fin.sum_univ_two] at hle
      have hc0 : |(θ' - θ) 0| = e := by simp [θ', hθ.1, abs_of_pos he_pos]
      have hc1 : |(θ' - θ) 1| = |w' - θ 1| := rfl
      linarith
    · rw [canonicalLoss_eq_phi hp hq hN θ', canonicalLoss_eq_phi hp hq hN θ, hθ.1]
      simpa [θ', c] using hphi_pos
  have hlt_ball : ∀ r > 0, ∃ θ₁ ∈ Metric.ball θ r,
      canonicalLoss p q hp hq N θ₁ < canonicalLoss p q hp hq N θ := fun r hr ↦ by
    obtain ⟨θ₁, hmem1, hpos1⟩ := hex_sign (-1) (by norm_num) r hr
    exact ⟨θ₁, hmem1, by linarith⟩
  have hgt_ball : ∀ r > 0, ∃ θ₂ ∈ Metric.ball θ r,
      canonicalLoss p q hp hq N θ < canonicalLoss p q hp hq N θ₂ := fun r hr ↦ by
    obtain ⟨θ₂, hmem2, hpos2⟩ := hex_sign 1 one_ne_zero r hr
    exact ⟨θ₂, hmem2, by linarith⟩
  have hnotmin : ¬ IsLocalMin (canonicalLoss p q hp hq N) θ := fun hmin ↦ by
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff_ball] at hmin
    obtain ⟨r, hr, hball⟩ := hmin
    obtain ⟨θ₁, hmem1, hlt1⟩ := hlt_ball r hr
    exact not_lt.mpr (hball θ₁ hmem1) hlt1
  have hnotmax : ¬ IsLocalMax (canonicalLoss p q hp hq N) θ := fun hmax ↦ by
    rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff_ball] at hmax
    obtain ⟨r, hr, hball⟩ := hmax
    obtain ⟨θ₂, hmem2, hgt2⟩ := hgt_ball r hr
    exact not_lt.mpr (hball θ₂ hmem2) hgt2
  exact ⟨hgrad, hnotmin, hnotmax, hlt_ball, hgt_ball⟩

/-- Characterization of all bad (suboptimal) 2D local minima when `p + q ≠ 1`:
`(IsLocalMin L θ ∧ entropyRate p q < L θ) ↔ θ ∈ thetaLocalMinSet p q`. -/
theorem isBadLocalMin_canonicalLoss_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    (IsLocalMin (canonicalLoss p q hp hq N) θ ∧
        entropyRate p q < canonicalLoss p q hp hq N θ) ↔
      θ ∈ thetaLocalMinSet p q := by
  constructor
  · rintro ⟨hmin, hgt⟩
    have hg := hasGradientAt_canonicalLoss hp hq hN θ
    have hgrad0 : HasGradientAt (canonicalLoss p q hp hq N) 0 θ := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero,
        ← hmin.hasFDerivAt_eq_zero hg.differentiableAt.hasFDerivAt]
      exact hg.differentiableAt.hasFDerivAt
    have hmem : θ ∈ thetaGlobalSet p q ∪ thetaLocalMinSet p q ∪
        thetaLocalMaxSet p q ∪ thetaSaddleSet p q := by
      rw [← setOf_hasGradientAt_canonicalLoss hp hq hpq hN]
      exact hgrad0
    rcases hmem with ((h1 | h1) | h1) | h1
    · rw [canonicalLoss_eq_entropyRate_of_mem_thetaGlobalSet hp hq hN h1] at hgt
      exact absurd hgt (lt_irrefl _)
    · exact h1
    · exfalso
      have hmax := isLocalMax_of_mem_thetaLocalMaxSet hp hq hpq hN h1
      have hconst : ∀ᶠ x in 𝓝 θ, canonicalLoss p q hp hq N x = marginalEntropy p q := by
        filter_upwards [hmin, hmax] with x h1x h2x
        rw [canonicalLoss_eq_marginalEntropy_of_mem_thetaLocalMaxSet hp hq hN h1] at h1x h2x
        exact le_antisymm h2x h1x
      exact not_eventually_canonicalLoss_eq_const hp hq hN θ (marginalEntropy p q) hconst
    · exact absurd hmin (saddle_of_mem_thetaSaddleSet hp hq hpq hN h1).2.1
  · rintro hθ
    refine ⟨isLocalMin_of_mem_thetaLocalMinSet hp hq hN hθ, ?_⟩
    rw [canonicalLoss_eq_marginalEntropy_of_mem_thetaLocalMinSet hp hq hN hθ]
    exact entropyRate_lt_marginalEntropy hp hq hpq

/-- Complete characterization of all local minima in 2D when `p + q ≠ 1`:
`IsLocalMin L θ ↔ θ ∈ thetaGlobalSet p q ∪ thetaLocalMinSet p q`. -/
theorem isLocalMin_canonicalLoss_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    IsLocalMin (canonicalLoss p q hp hq N) θ ↔ θ ∈ thetaGlobalSet p q ∪ thetaLocalMinSet p q := by
  constructor
  · intro hmin
    rcases eq_or_lt_of_le (entropyRate_le_canonicalLoss hp hq hN θ) with hEq | hgt
    · left
      rw [canonicalLoss_eq_phi hp hq hN θ, ← phi_eStar_eq_entropyRate hp hq] at hEq
      exact (phi_eq_phi_eStar_iff hp hq _).mp hEq.symm
    · right
      exact (isBadLocalMin_canonicalLoss_iff hp hq hpq hN θ).mp ⟨hmin, hgt⟩
  · rintro (h | h)
    · exact ((isMinOn_canonicalLoss_iff hp hq hN θ).mpr h).isLocalMin Filter.univ_mem
    · exact isLocalMin_of_mem_thetaLocalMinSet hp hq hN h

/-- Complete characterization of 2D local maxima when `p + q ≠ 1`:
`IsLocalMax L θ ↔ θ ∈ thetaLocalMaxSet p q`. -/
theorem isLocalMax_canonicalLoss_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    IsLocalMax (canonicalLoss p q hp hq N) θ ↔ θ ∈ thetaLocalMaxSet p q := by
  constructor
  · intro hmax
    have hg := hasGradientAt_canonicalLoss hp hq hN θ
    have hgrad0 : HasGradientAt (canonicalLoss p q hp hq N) 0 θ := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero,
        ← hmax.hasFDerivAt_eq_zero hg.differentiableAt.hasFDerivAt]
      exact hg.differentiableAt.hasFDerivAt
    have hmem : θ ∈ thetaGlobalSet p q ∪ thetaLocalMinSet p q ∪
        thetaLocalMaxSet p q ∪ thetaSaddleSet p q := by
      rw [← setOf_hasGradientAt_canonicalLoss hp hq hpq hN]
      exact hgrad0
    rcases hmem with ((h1 | h1) | h1) | h1
    · exfalso
      have hconst : ∀ᶠ x in 𝓝 θ, canonicalLoss p q hp hq N x = entropyRate p q := by
        filter_upwards [hmax] with x hx
        rw [canonicalLoss_eq_entropyRate_of_mem_thetaGlobalSet hp hq hN h1] at hx
        exact le_antisymm hx (entropyRate_le_canonicalLoss hp hq hN x)
      exact not_eventually_canonicalLoss_eq_const hp hq hN θ (entropyRate p q) hconst
    · exfalso
      have hmin := isLocalMin_of_mem_thetaLocalMinSet hp hq hN h1
      have hconst : ∀ᶠ x in 𝓝 θ, canonicalLoss p q hp hq N x = marginalEntropy p q := by
        filter_upwards [hmin, hmax] with x h1x h2x
        rw [canonicalLoss_eq_marginalEntropy_of_mem_thetaLocalMinSet hp hq hN h1] at h1x h2x
        exact le_antisymm h2x h1x
      exact not_eventually_canonicalLoss_eq_const hp hq hN θ (marginalEntropy p q) hconst
    · exact h1
    · exact absurd hmax (saddle_of_mem_thetaSaddleSet hp hq hpq hN h1).2.2.1
  · exact isLocalMax_of_mem_thetaLocalMaxSet hp hq hpq hN

/-- Characterization of strict saddle points in 2D when `p + q ≠ 1`:
`(HasGradientAt L 0 θ ∧ ¬ IsLocalMin L θ ∧ ¬ IsLocalMax L θ) ↔ θ ∈ thetaSaddleSet p q`. -/
theorem isSaddle_canonicalLoss_iff {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    (HasGradientAt (canonicalLoss p q hp hq N) 0 θ ∧
        ¬ IsLocalMin (canonicalLoss p q hp hq N) θ ∧
        ¬ IsLocalMax (canonicalLoss p q hp hq N) θ) ↔
      θ ∈ thetaSaddleSet p q := by
  constructor
  · rintro ⟨hgrad, hnotmin, hnotmax⟩
    have hmem : θ ∈ thetaGlobalSet p q ∪ thetaLocalMinSet p q ∪
        thetaLocalMaxSet p q ∪ thetaSaddleSet p q := by
      rw [← setOf_hasGradientAt_canonicalLoss hp hq hpq hN]
      exact hgrad
    rcases hmem with ((h1 | h1) | h1) | h1
    · exact absurd (((isMinOn_canonicalLoss_iff hp hq hN θ).mpr h1).isLocalMin
        Filter.univ_mem) hnotmin
    · exact absurd (isLocalMin_of_mem_thetaLocalMinSet hp hq hN h1) hnotmin
    · exact absurd (isLocalMax_of_mem_thetaLocalMaxSet hp hq hpq hN h1) hnotmax
    · exact h1
  · intro hθ
    have hs := saddle_of_mem_thetaSaddleSet hp hq hpq hN hθ
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- Strict ordering of loss values across 2D critical sets when `p + q ≠ 1`:
`H(x_{n+1}|x_n) = L(θ_*) < L(θ_min) = L(θ_max) = L(θ_sad) = H(x_{n+1})`. -/
theorem canonicalLoss_strict_ordering {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p + q ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    {θStar θMin θMax θSad : EuclideanSpace ℝ (Fin 2)}
    (hStar : θStar ∈ thetaGlobalSet p q) (hMin : θMin ∈ thetaLocalMinSet p q)
    (hMax : θMax ∈ thetaLocalMaxSet p q) (hSad : θSad ∈ thetaSaddleSet p q) :
    entropyRate p q = canonicalLoss p q hp hq N θStar ∧
      canonicalLoss p q hp hq N θStar < canonicalLoss p q hp hq N θMin ∧
      canonicalLoss p q hp hq N θMin = canonicalLoss p q hp hq N θMax ∧
      canonicalLoss p q hp hq N θMax = canonicalLoss p q hp hq N θSad ∧
      canonicalLoss p q hp hq N θSad = marginalEntropy p q := by
  rw [canonicalLoss_eq_entropyRate_of_mem_thetaGlobalSet hp hq hN hStar,
    canonicalLoss_eq_marginalEntropy_of_mem_thetaLocalMinSet hp hq hN hMin,
    canonicalLoss_eq_marginalEntropy_of_mem_thetaLocalMaxSet hp hq hN hMax,
    canonicalLoss_eq_marginalEntropy_of_mem_thetaSaddleSet hp hq hN hSad]
  exact ⟨rfl, entropyRate_lt_marginalEntropy hp hq hpq, rfl, rfl, rfl⟩

end CanonicalLandscape2D

/-! ### Local-minimum statement counterexample and regime non-vacuity witnesses -/

section CounterexampleAndNonVacuity

/-- At `p = 1/4, q = 1/4, N = 1`, the global minimum `!₂[Real.sqrt (Real.log 9), 0]` is a local
minimum of `canonicalLoss` yet does not lie in `thetaLocalMinSet (1/4) (1/4)`. -/
theorem not_mem_thetaLocalMinSet_of_globalMin :
    let p : ℝ := 1 / 4
    let q : ℝ := 1 / 4
    let hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let θ₀ : EuclideanSpace ℝ (Fin 2) := !₂[Real.sqrt (Real.log 9), 0]
    IsLocalMin (canonicalLoss p q hp hq 1) θ₀ ∧ θ₀ ∉ thetaLocalMinSet p q := by
  intro p q hp hq θ₀
  have hmem : θ₀ ∈ thetaGlobalSet p q := by
    rw [mem_thetaGlobalSet_iff]
    have h0 : θ₀ 0 = Real.sqrt (Real.log 9) := rfl
    have h1 : θ₀ 1 = 0 := rfl
    have h9 : ((1 - p) * (1 - q) / (p * q)) = 9 := by dsimp [p, q]; norm_num
    rw [h0, h1, h9, Real.sq_sqrt (Real.log_nonneg (by norm_num))]
    ring
  refine ⟨((isMinOn_canonicalLoss_iff hp hq (N := 1) le_rfl θ₀).mpr hmem).isLocalMin
    Filter.univ_mem, ?_⟩
  intro hloc
  rw [mem_thetaLocalMinSet_iff] at hloc
  have h0 : θ₀ 0 = Real.sqrt (Real.log 9) := rfl
  rw [h0] at hloc
  have hpos : 0 < Real.sqrt (Real.log 9) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  linarith [hloc.1]

/-- Non-vacuity witness in the low-switching regime (`p = 1/4, q = 1/4, N = 1, d = 2`): explicit
inhabitants of all 3D and 2D landscape loci, forward-pass bridge check, and strict loss gap. -/
theorem canonical_nonvacuity_lowSwitch_witness :
    let p : ℝ := 1 / 4
    let q : ℝ := 1 / 4
    let hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let eStarVal := Real.sqrt (Real.log 9)
    let γStar : EuclideanSpace ℝ (Fin 3) :=
      !₂[eStarVal, 0, Real.log (1 / 3) + Real.log 9 / 2]
    let γMin : EuclideanSpace ℝ (Fin 3) := !₂[0, -1, 0]
    let γSad : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let θStar : EuclideanSpace ℝ (Fin 2) := !₂[eStarVal, 0]
    let θMin : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    let θMax : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let θSad : EuclideanSpace ℝ (Fin 2) := !₂[0, -1 / Real.sqrt 2]
    γStar ∈ gammaGlobalSet p q ∧ γMin ∈ gammaLocalMinSet p q ∧ γSad ∈ gammaSaddleSet p q ∧
      θStar ∈ thetaGlobalSet p q ∧ θMin ∈ thetaLocalMinSet p q ∧ θMax ∈ thetaLocalMaxSet p q ∧
      θSad ∈ thetaSaddleSet p q ∧
      populationLoss p q hp hq (canonicalParams 2 1 (by omega) eStarVal 0
        (Real.log (1 / 3) + Real.log 9 / 2)) = canonicalLossBias p q hp hq 1 γStar ∧
      canonicalLoss p q hp hq 1 θStar < canonicalLoss p q hp hq 1 θMin := by
  intro p q hp hq eStarVal γStar γMin γSad θStar θMin θMax θSad
  have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hsqrt9 : eStarVal ^ 2 = Real.log 9 := Real.sq_sqrt hlog9
  have hratio : (1 - p) * (1 - q) / (p * q) = 9 := by dsimp [p, q]; norm_num
  have hpr : p / (1 - p) = 1 / 3 := by dsimp [p]; norm_num
  have hpq1 : p / q = 1 := by dsimp [p, q]; norm_num
  have hpq_ne : p + q ≠ 1 := by dsimp [p, q]; norm_num
  have hγStar : γStar ∈ gammaGlobalSet p q := by
    rw [mem_gammaGlobalSet_iff, hratio, hpr]
    refine ⟨?_, ?_⟩
    · change eStarVal ^ 2 * (1 + 2 * 0 * |0|) = Real.log 9
      rw [hsqrt9]
      ring
    · change Real.log (1 / 3) + Real.log 9 / 2 - eStarVal ^ 2 / 2 = Real.log (1 / 3)
      rw [hsqrt9]
      ring
  have hγMin : γMin ∈ gammaLocalMinSet p q := by
    rw [mem_gammaLocalMinSet_iff, hpq1, Real.log_one]
    refine ⟨rfl, ?_, rfl⟩
    change 0 < (1 / 4 + 1 / 4 - 1) * (1 + 2 * (-1) * |-1|)
    norm_num
  have hγSad : γSad ∈ gammaSaddleSet p q := by
    rw [mem_gammaSaddleSet_iff, hpq1, Real.log_one]
    refine ⟨rfl, ?_, rfl⟩
    change (1 / 4 + 1 / 4 - 1) * (1 + 2 * 0 * |0|) ≤ 0
    norm_num
  have hθStar : θStar ∈ thetaGlobalSet p q := by
    rw [mem_thetaGlobalSet_iff, hratio]
    change eStarVal ^ 2 * (1 + 2 * 0 * |0|) = Real.log 9
    rw [hsqrt9]
    ring
  have hθMin : θMin ∈ thetaLocalMinSet p q := by
    rw [mem_thetaLocalMinSet_iff]
    refine ⟨rfl, ?_⟩
    change 0 < (1 / 4 + 1 / 4 - 1) * (1 + 2 * (-1) * |-1|)
    norm_num
  have hθMax : θMax ∈ thetaLocalMaxSet p q := by
    rw [mem_thetaLocalMaxSet_iff]
    refine ⟨rfl, ?_⟩
    change (1 / 4 + 1 / 4 - 1) * (1 + 2 * 0 * |0|) < 0
    norm_num
  have hθSad : θSad ∈ thetaSaddleSet p q := ⟨rfl, rfl⟩
  have hbridge : populationLoss p q hp hq (canonicalParams 2 1 (by omega) eStarVal 0
      (Real.log (1 / 3) + Real.log 9 / 2)) = canonicalLossBias p q hp hq 1 γStar :=
    populationLoss_canonicalParams (by omega) p q hp hq (Real.sqrt_nonneg _) _ _
  have hord := canonicalLoss_strict_ordering hp hq hpq_ne (N := 1) le_rfl
    hθStar hθMin hθMax hθSad
  exact ⟨hγStar, hγMin, hγSad, hθStar, hθMin, hθMax, hθSad, hbridge, hord.2.1⟩

/-- Non-vacuity witness in the high-switching regime (`p = 3/4, q = 3/4, N = 1, d = 2`): explicit
inhabitants of all 3D and 2D landscape loci, forward-pass bridge check, and strict loss gap. -/
theorem canonical_nonvacuity_highSwitch_witness :
    let p : ℝ := 3 / 4
    let q : ℝ := 3 / 4
    let hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let eStarVal := Real.sqrt (Real.log 9)
    let γStar : EuclideanSpace ℝ (Fin 3) :=
      !₂[eStarVal, -1, Real.log 3 + Real.log 9 / 2]
    let γMin : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let γSad : EuclideanSpace ℝ (Fin 3) := !₂[0, -1, 0]
    let θStar : EuclideanSpace ℝ (Fin 2) := !₂[eStarVal, -1]
    let θMin : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let θMax : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
    let θSad : EuclideanSpace ℝ (Fin 2) := !₂[0, -1 / Real.sqrt 2]
    γStar ∈ gammaGlobalSet p q ∧ γMin ∈ gammaLocalMinSet p q ∧ γSad ∈ gammaSaddleSet p q ∧
      θStar ∈ thetaGlobalSet p q ∧ θMin ∈ thetaLocalMinSet p q ∧ θMax ∈ thetaLocalMaxSet p q ∧
      θSad ∈ thetaSaddleSet p q ∧
      populationLoss p q hp hq (canonicalParams 2 1 (by omega) eStarVal (-1)
        (Real.log 3 + Real.log 9 / 2)) = canonicalLossBias p q hp hq 1 γStar ∧
      canonicalLoss p q hp hq 1 θStar < canonicalLoss p q hp hq 1 θMin := by
  intro p q hp hq eStarVal γStar γMin γSad θStar θMin θMax θSad
  have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hsqrt9 : eStarVal ^ 2 = Real.log 9 := Real.sq_sqrt hlog9
  have hratio : (1 - p) * (1 - q) / (p * q) = 1 / 9 := by dsimp [p, q]; norm_num
  have hlog_inv : Real.log (1 / 9 : ℝ) = -Real.log 9 := by
    rw [one_div, Real.log_inv]
  have hpr : p / (1 - p) = 3 := by dsimp [p]; norm_num
  have hpq1 : p / q = 1 := by dsimp [p, q]; norm_num
  have hpq_ne : p + q ≠ 1 := by dsimp [p, q]; norm_num
  have hγStar : γStar ∈ gammaGlobalSet p q := by
    rw [mem_gammaGlobalSet_iff, hratio, hlog_inv, hpr]
    refine ⟨?_, ?_⟩
    · change eStarVal ^ 2 * (1 + 2 * (-1) * |-1|) = -Real.log 9
      rw [abs_of_neg (by norm_num), hsqrt9]
      ring
    · change Real.log 3 + Real.log 9 / 2 - eStarVal ^ 2 / 2 = Real.log 3
      rw [hsqrt9]
      ring
  have hγMin : γMin ∈ gammaLocalMinSet p q := by
    rw [mem_gammaLocalMinSet_iff, hpq1, Real.log_one]
    refine ⟨rfl, ?_, rfl⟩
    change 0 < (3 / 4 + 3 / 4 - 1) * (1 + 2 * 0 * |0|)
    norm_num
  have hγSad : γSad ∈ gammaSaddleSet p q := by
    rw [mem_gammaSaddleSet_iff, hpq1, Real.log_one]
    refine ⟨rfl, ?_, rfl⟩
    change (3 / 4 + 3 / 4 - 1) * (1 + 2 * (-1) * |-1|) ≤ 0
    norm_num
  have hθStar : θStar ∈ thetaGlobalSet p q := by
    rw [mem_thetaGlobalSet_iff, hratio, hlog_inv]
    change eStarVal ^ 2 * (1 + 2 * (-1) * |-1|) = -Real.log 9
    rw [abs_of_neg (by norm_num), hsqrt9]
    ring
  have hθMin : θMin ∈ thetaLocalMinSet p q := by
    rw [mem_thetaLocalMinSet_iff]
    refine ⟨rfl, ?_⟩
    change 0 < (3 / 4 + 3 / 4 - 1) * (1 + 2 * 0 * |0|)
    norm_num
  have hθMax : θMax ∈ thetaLocalMaxSet p q := by
    rw [mem_thetaLocalMaxSet_iff]
    refine ⟨rfl, ?_⟩
    change (3 / 4 + 3 / 4 - 1) * (1 + 2 * (-1) * |-1|) < 0
    norm_num
  have hθSad : θSad ∈ thetaSaddleSet p q := ⟨rfl, rfl⟩
  have hbridge : populationLoss p q hp hq (canonicalParams 2 1 (by omega) eStarVal (-1)
      (Real.log 3 + Real.log 9 / 2)) = canonicalLossBias p q hp hq 1 γStar :=
    populationLoss_canonicalParams (by omega) p q hp hq (Real.sqrt_nonneg _) _ _
  have hord := canonicalLoss_strict_ordering hp hq hpq_ne (N := 1) le_rfl
    hθStar hθMin hθMax hθSad
  exact ⟨hγStar, hγMin, hγSad, hθStar, hθMin, hθMax, hθSad, hbridge, hord.2.1⟩

end CounterexampleAndNonVacuity

end Papers.arxiv_2406_03072
