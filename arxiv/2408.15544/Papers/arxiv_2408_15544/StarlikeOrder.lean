module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain, "Sharp
   radius of concavity for certain classes of analytic functions", arXiv:2408.15544,
   https://arxiv.org/abs/2408.15544v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15544.RootsAndMeromorphic
public import Papers.arxiv_2408_15544.MissingCoeffsDistortion
public import PaperLib.Analysis.UnivalentFunctions.Starlike

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Radius of Concavity for Starlike Functions of Order $\alpha$

This module formalizes Section 5 of Molla Basir Ahamed and Rajesh Hossain, *Sharp radius of
concavity for certain classes of analytic functions* (`arXiv:2408.15544v1`, lines 386–429), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_15544.re_logDerivNormalized_le_of_isStarlikeOfOrder`,
  `Papers.arxiv_2408_15544.norm_mul_deriv_div_le_of_isStarlikeOfOrder`,
  `Papers.arxiv_2408_15544.re_one_add_mul_deriv_deriv_div_le_of_isStarlikeOfOrder`: sharp
  Carathéodory real-part bound, logarithmic-derivative bound, and pre-Schwarzian upper bound on
  the canonical class `Complex.IsStarlikeOfOrder α` ($0 \le \alpha < 1$).
- `Papers.arxiv_2408_15544.starlikeConcavityCubic`,
  `Papers.arxiv_2408_15544.starlikeOrderRadius`,
  `Papers.arxiv_2408_15544.starlikeOrderRadius_spec`,
  `Papers.arxiv_2408_15544.starlikeConcavityCubic_starlikeOrderRadius`,
  `Papers.arxiv_2408_15544.existsUnique_root_starlikeConcavityCubic`: the repaired sharp radius
  cubic polynomial and its unique root in $(0, 1)$ for all $1 < A$ and $\alpha < 1$.
- `Papers.arxiv_2408_15544.starlikeOrderExtremal`,
  `Papers.arxiv_2408_15544.isStarlikeOfOrder_starlikeOrderExtremal`,
  `Papers.arxiv_2408_15544.re_concavityFun_starlikeOrderExtremal_neg_ofReal_eq`,
  `Papers.arxiv_2408_15544.re_concavityFun_starlikeOrderExtremal_neg_ofReal_lt_zero`,
  `Papers.arxiv_2408_15544.radiusOfConcavity_isStarlikeOfOrder`: the extremal function
  $z \mapsto z (1 + z)^{-2(1 - \alpha)} \in \mathcal{S}^*(\alpha)$ and the repaired sharp radius
  of concavity theorem for $\mathcal{S}^*(\alpha)$ ($1 < A$, $0 \le \alpha < 1$).
- `Papers.arxiv_2408_15544.starlikePaperPhi4`,
  `Papers.arxiv_2408_15544.starlikePaperPhi4_pos_of_le_half`,
  `Papers.arxiv_2408_15544.starlikePaperPhi4_two_zero_pos`,
  `Papers.arxiv_2408_15544.existsUnique_root_starlikePaperPhi4_two_three_quarters`,
  `Papers.arxiv_2408_15544.not_forall_isConcaveAtRadius_of_starlikePaperPhi4_two_three_quarters`:
  exact counterexamples refuting the source paper's quadratic $\Phi_4(r)$ in both regimes
  $0 \le \alpha \le 1/2$ (no root in $(0, 1)$) and $\alpha > 1/2$ (root exceeds the true radius).

## Source correspondence

In `main.tex` (Section 5, lines 386–429):

- Lines 387–391 (class $\mathcal{S}^*(\alpha)$): canonical carrier `Complex.IsStarlikeOfOrder`.
- Lines 394–400 and 402–428 (repaired sharp pre-Schwarzian bound, sharp cubic radius polynomial,
  extremal witness $z / (1 + z)^{2(1 - \alpha)}$, and sharp radius of concavity):
  `re_logDerivNormalized_le_of_isStarlikeOfOrder`, `norm_mul_deriv_div_le_of_isStarlikeOfOrder`,
  `re_one_add_mul_deriv_deriv_div_le_of_isStarlikeOfOrder`, `starlikeConcavityCubic`,
  `starlikeOrderRadius`, `starlikeOrderRadius_spec`,
  `starlikeConcavityCubic_starlikeOrderRadius`, `starlikeOrderExtremal`,
  `isStarlikeOfOrder_starlikeOrderExtremal`,
  `re_concavityFun_starlikeOrderExtremal_neg_ofReal_eq`,
  `re_concavityFun_starlikeOrderExtremal_neg_ofReal_lt_zero`,
  `radiusOfConcavity_isStarlikeOfOrder`.
- Lines 394–423 (refutation of the source paper's quadratic $\Phi_4(r)$):
  `starlikePaperPhi4`, `starlikePaperPhi4_pos_of_le_half`, `starlikePaperPhi4_two_zero_pos`,
  `existsUnique_root_starlikePaperPhi4_two_three_quarters`,
  `not_forall_isConcaveAtRadius_of_starlikePaperPhi4_two_three_quarters`.

## Formalization Notes

- In `arXiv:2408.15544v1` (Section 5, lines 394–428), the proof substitutes $z = +r$ rather than
  $z = -r$ into the pre-Schwarzian expression at $b = -1$ (lines 408–412, where lines 404 and 408
  also write $f(z)$ for $f'(z)$ in the denominator), obtaining the quadratic $\Phi_4(r)$ on
  line 397 instead of the sharp cubic `starlikeConcavityCubic`.
- Consequently, $\Phi_4(r)$ is strictly positive on $[0, 1)$ for all $1 < A$ and
  $0 \le \alpha \le 1/2$ (`starlikePaperPhi4_pos_of_le_half`, `starlikePaperPhi4_two_zero_pos`),
  having no root in $(0, 1)$. Moreover, even for $\alpha > 1/2$ where $\Phi_4$ has a unique root
  in $(0, 1)$ — for instance at $A = 2$, $\alpha = 3/4$ where its root lies in $(1/4, 1/2)$
  (`existsUnique_root_starlikePaperPhi4_two_three_quarters`) — the extremal function
  `starlikeOrderExtremal (3 / 4)` already violates concavity at $z = -1/4$
  (`not_forall_isConcaveAtRadius_of_starlikePaperPhi4_two_three_quarters`).
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2408_15544

/-! ### Sharp pre-Schwarzian distortion bounds on $\mathcal{S}^*(\alpha)$ -/

section StarlikeOrderDistortion

private lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := fun h0 ↦ by
  rw [(sub_eq_zero.mp h0).symm, norm_one] at hw
  exact lt_irrefl 1 hw

private lemma one_add_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := fun h0 ↦ by
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hw
  exact lt_irrefl 1 hw

private lemma cpow_eq_mul_cpow_sub_one {w c : ℂ} (hw : w ≠ 0) : w ^ c = w * w ^ (c - 1) := by
  calc w ^ c = w ^ (1 + (c - 1)) := by
        congr 1
        ring
    _ = w * w ^ (c - 1) := by rw [Complex.cpow_add _ _ hw, Complex.cpow_one]

private lemma re_one_add_div_one_sub_le_of_norm_le {w : ℂ} {r : ℝ} (hr : r < 1) (hw : ‖w‖ ≤ r) :
    ((1 + w) / (1 - w)).re ≤ (1 + r) / (1 - r) := by
  have hw1 : ‖w‖ < 1 := hw.trans_lt hr
  have h1w : 1 - w ≠ 0 := one_sub_ne_zero_of_norm_lt_one hw1
  have h1m_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
  have hre : ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
    rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add,
      Complex.sub_re, Complex.sub_im, zero_sub, mul_neg, neg_mul,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hns : Complex.normSq (1 - w) ≠ 0 := (Complex.normSq_pos.mpr h1w).ne'
    rw [Complex.normSq_apply] at hns
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hns ⊢
    field_simp [hns]
    ring
  have hden_le : (1 - ‖w‖) ^ 2 ≤ ‖1 - w‖ ^ 2 := by
    have htr : 1 - ‖w‖ ≤ ‖1 - w‖ := by simpa [norm_one] using norm_sub_norm_le (1 : ℂ) w
    nlinarith [norm_nonneg (1 - w)]
  rw [hre]
  calc (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2
      ≤ (1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ 2 :=
        div_le_div_of_nonneg_left (by nlinarith [norm_nonneg w]) (sq_pos_of_pos h1m_pos) hden_le
    _ = (1 + ‖w‖) / (1 - ‖w‖) := by
        field_simp [h1m_pos.ne']
        ring
    _ ≤ (1 + r) / (1 - r) := by
        rw [div_le_div_iff₀ h1m_pos (sub_pos.mpr hr)]
        nlinarith

private lemma norm_one_sub_mul_one_add_ge {c : ℝ} (hc_gt : -1 < c) (hc_le : c ≤ 1) {w : ℂ}
    (hw : ‖w‖ < 1) :
    (1 - ‖w‖) * (1 + c * ‖w‖) ≤ ‖(1 - w) * (1 + (c : ℂ) * w)‖ := by
  let ρ : ℝ := ‖w‖
  let t : ℝ := ρ - w.re
  have hρ0 : 0 ≤ ρ := norm_nonneg w
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hw
  have h1cρ : 0 < 1 + c * ρ := by nlinarith
  have hxy : w.re ^ 2 + w.im ^ 2 = ρ ^ 2 := by
    have h := Complex.normSq_eq_norm_sq w
    rw [Complex.normSq_apply] at h
    dsimp [ρ]
    linarith
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Complex.re_le_norm w)
  have ht2 : t ≤ 2 * ρ := by
    have hneg : -w.re ≤ ρ := by simpa [ρ] using Complex.re_le_norm (-w)
    dsimp [t]
    linarith
  have hnorm1 : ‖1 - w‖ ^ 2 = (1 - ρ) ^ 2 + 2 * t := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    dsimp [t]
    linear_combination hxy
  have hnorm2 : ‖1 + (c : ℂ) * w‖ ^ 2 = (1 + c * ρ) ^ 2 - 2 * c * t := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.add_im,
      Complex.one_im, Complex.im_ofReal_mul, zero_add]
    dsimp [t]
    linear_combination c ^ 2 * hxy
  have hbrack : 0 ≤ (1 + c * ρ) ^ 2 - c * (1 - ρ) ^ 2 - 2 * c * t := by
    by_cases hc0 : c ≤ 0
    · nlinarith [sq_nonneg (1 + c * ρ), sq_nonneg (1 - ρ)]
    · push Not at hc0
      rw [show (1 + c * ρ) ^ 2 - c * (1 - ρ) ^ 2 - 2 * c * t =
        (1 - c) * (1 - c * ρ ^ 2) + 2 * c * (2 * ρ - t) by ring]
      nlinarith [show 0 ≤ 1 - c * ρ ^ 2 by nlinarith [sq_nonneg ρ]]
  have hsq : ((1 - ρ) * (1 + c * ρ)) ^ 2 ≤ ‖(1 - w) * (1 + (c : ℂ) * w)‖ ^ 2 := by
    rw [norm_mul, mul_pow, mul_pow, hnorm1, hnorm2]
    have hdiff : ((1 - ρ) ^ 2 + 2 * t) * ((1 + c * ρ) ^ 2 - 2 * c * t) -
        (1 - ρ) ^ 2 * (1 + c * ρ) ^ 2 =
        2 * t * ((1 + c * ρ) ^ 2 - c * (1 - ρ) ^ 2 - 2 * c * t) := by ring
    nlinarith
  exact (sq_le_sq₀ (mul_nonneg h1ρ.le h1cρ.le) (norm_nonneg _)).mp hsq

private lemma exists_schwarz_of_isStarlikeOfOrder {α : ℝ} {f : ℂ → ℂ}
    (hf : Complex.IsStarlikeOfOrder α f) :
    ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.logDerivNormalized f z =
          (1 + ((1 - 2 * α : ℝ) : ℂ) * ω z) / (1 - ω z) := by
  have hα1 : α < 1 := hf.lt_one
  let p : ℂ → ℂ := Complex.logDerivNormalized f
  let c : ℝ := 1 - 2 * α
  let ω : ℂ → ℂ := fun z ↦ (p z - 1) / (p z + (c : ℂ))
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    Complex.differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos) hf.1.1 hf.2.1
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z + (c : ℂ) ≠ 0 := fun z hz h0 ↦ by
    have hre : 0 < (p z + (c : ℂ)).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      dsimp [c]
      linarith [hf.2.2 z hz]
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    (hp_diff.sub (differentiableOn_const 1)).div
      (hp_diff.add (differentiableOn_const (c : ℂ))) hden_ne
  have hω_maps : Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    dsimp [ω]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr (hden_ne z hz)),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    have hdiff : ((p z).re + c) * ((p z).re + c) + (p z).im * (p z).im -
        (((p z).re - 1) * ((p z).re - 1) + (p z).im * (p z).im) =
        4 * (1 - α) * ((p z).re - α) := by
      dsimp [c]
      ring
    nlinarith [hf.2.2 z hz]
  have hω0 : ω 0 = 0 := by
    dsimp [ω, p]
    rw [Complex.logDerivNormalized_zero, sub_self, zero_div]
  have hω : Complex.IsSchwarzMap ω := Complex.isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, hω0⟩
  refine ⟨ω, hω, fun z hz ↦ ?_⟩
  have h1ω : 1 - ω z ≠ 0 := one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))
  change p z = (1 + (c : ℂ) * ω z) / (1 - ω z)
  rw [eq_div_iff h1ω]
  dsimp [ω]
  field_simp [hden_ne z hz]
  ring

/-- **Carathéodory real-part upper bound for $\mathcal{S}^*(\alpha)$:** for
`f ∈ IsStarlikeOfOrder α` and `‖z‖ = r < 1`,
`(Complex.logDerivNormalized f z).re ≤ (1 + (1 - 2 * α) * r) / (1 - r)`. -/
theorem re_logDerivNormalized_le_of_isStarlikeOfOrder {α r : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hf : Complex.IsStarlikeOfOrder α f) (hr : r < 1) (hz : ‖z‖ = r) :
    (Complex.logDerivNormalized f z).re ≤ (1 + (1 - 2 * α) * r) / (1 - r) := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz]
    exact hr
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  obtain ⟨ω, hω, hp_eq⟩ := exists_schwarz_of_isStarlikeOfOrder hf
  have hω_le : ‖ω z‖ ≤ r := hz ▸ hω.norm_le_norm hz_ball
  have h1ω : 1 - ω z ≠ 0 := one_sub_ne_zero_of_norm_lt_one (hω_le.trans_lt hr)
  have hdecomp : Complex.logDerivNormalized f z =
      (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + ω z) / (1 - ω z)) := by
    rw [hp_eq z hz_ball]
    push_cast
    field_simp [h1ω]
    ring
  rw [hdecomp, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have hcalc : α + (1 - α) * ((1 + r) / (1 - r)) = (1 + (1 - 2 * α) * r) / (1 - r) := by
    field_simp [h1r.ne']
    ring
  nlinarith [sub_pos.mpr hf.lt_one, re_one_add_div_one_sub_le_of_norm_le hr hω_le]

/-- **Sharp logarithmic-derivative bound on $P(\alpha)$:** for `0 ≤ α < 1`,
`f ∈ IsStarlikeOfOrder α`, and `‖z‖ = r < 1`, with `p = Complex.logDerivNormalized f`,
`‖z * deriv p z / p z‖ ≤ 2 * (1 - α) * r / ((1 - r) * (1 + (1 - 2 * α) * r))`. -/
theorem norm_mul_deriv_div_le_of_isStarlikeOfOrder {α r : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hα0 : 0 ≤ α) (hf : Complex.IsStarlikeOfOrder α f) (hr : r < 1) (hz : ‖z‖ = r) :
    let p : ℂ → ℂ := Complex.logDerivNormalized f
    ‖z * deriv p z / p z‖ ≤ 2 * (1 - α) * r / ((1 - r) * (1 + (1 - 2 * α) * r)) := by
  intro p
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz]
    exact hr
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  have hα1 : α < 1 := hf.lt_one
  let c : ℝ := 1 - 2 * α
  have hc_gt : -1 < c := by
    dsimp [c]
    linarith
  have hc_le : c ≤ 1 := by
    dsimp [c]
    linarith
  obtain ⟨ω, hω, hp_eq⟩ := exists_schwarz_of_isStarlikeOfOrder hf
  let w : ℂ := ω z
  let ρ : ℝ := ‖w‖
  have hρ_le : ρ ≤ r := hz ▸ hω.norm_le_norm hz_ball
  have hρ0 : 0 ≤ ρ := norm_nonneg w
  have hρ1 : ρ < 1 := hρ_le.trans_lt hr
  have h1ω : 1 - w ≠ 0 := one_sub_ne_zero_of_norm_lt_one hρ1
  have h1cω : 1 + (c : ℂ) * w ≠ 0 := one_add_ne_zero_of_norm_lt_one <| by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left hρ0 (abs_le.mpr ⟨hc_gt.le, hc_le⟩)).trans_lt hρ1
  have hω_at : HasDerivAt ω (deriv ω z) z :=
    (hω.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz_ball)).hasDerivAt
  have hp_at : HasDerivAt p ((((2 * (1 - α) : ℝ) : ℂ) * deriv ω z) / (1 - w) ^ 2) z := by
    have hnum : HasDerivAt (fun u ↦ 1 + (c : ℂ) * ω u) ((c : ℂ) * deriv ω z) z := by
      simpa using (hω_at.const_mul (c : ℂ)).const_add (1 : ℂ)
    have hden : HasDerivAt (fun u ↦ 1 - ω u) (-deriv ω z) z := by
      simpa using hω_at.const_sub (1 : ℂ)
    refine ((hnum.fun_div hden h1ω).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_ball) fun u hu ↦
        hp_eq u hu)).congr_deriv ?_
    have hc2 : (1 : ℂ) + (c : ℂ) = ((2 * (1 - α) : ℝ) : ℂ) := by
      dsimp [c]
      push_cast
      ring
    congr 1
    linear_combination deriv ω z * hc2
  have hlog_eq : z * deriv p z / p z =
      ((2 * (1 - α) : ℝ) : ℂ) * (z * deriv ω z) / ((1 - w) * (1 + (c : ℂ) * w)) := by
    have hpz : p z = (1 + (c : ℂ) * w) / (1 - w) := hp_eq z hz_ball
    rw [hp_at.deriv, hpz]
    field_simp [h1ω, h1cω]
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hdω_le : ‖deriv ω z‖ ≤ (1 - ρ ^ 2) / (1 - r ^ 2) := by
    have hsp' : ‖deriv ω z‖ / (1 - ρ ^ 2) ≤ 1 / (1 - r ^ 2) := by
      simpa [w, ρ, hz] using
        TauCeti.norm_deriv_div_one_sub_norm_sq_le hω.differentiableOn hω.mapsTo hz_ball
    rw [div_le_div_iff₀ h1ρ2_pos h1r2_pos, one_mul] at hsp'
    exact (le_div_iff₀ h1r2_pos).mpr hsp'
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr
  have h1cρ_pos : 0 < 1 + c * ρ := by nlinarith
  have h1cr_pos : 0 < 1 + c * r := by nlinarith
  have hmon : (1 + ρ) / ((1 - r ^ 2) * (1 + c * ρ)) ≤ 1 / ((1 - r) * (1 + c * r)) := by
    rw [div_le_div_iff₀ (mul_pos h1r2_pos h1cρ_pos) (mul_pos h1r_pos h1cr_pos), one_mul]
    have hcross : (1 + ρ) * (1 + c * r) ≤ (1 + r) * (1 + c * ρ) := by
      nlinarith [show (1 + r) * (1 + c * ρ) - (1 + ρ) * (1 + c * r) = (1 - c) * (r - ρ) by ring,
        sub_nonneg.mpr hc_le, sub_nonneg.mpr hρ_le]
    rw [show (1 - r ^ 2) * (1 + c * ρ) = (1 - r) * ((1 + r) * (1 + c * ρ)) by ring]
    nlinarith
  rw [hlog_eq, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), hz]
  calc 2 * (1 - α) * (r * ‖deriv ω z‖) / ‖(1 - w) * (1 + (c : ℂ) * w)‖
      ≤ 2 * (1 - α) * (r * ((1 - ρ ^ 2) / (1 - r ^ 2))) / ((1 - ρ) * (1 + c * ρ)) :=
        div_le_div₀
          (mul_nonneg (by linarith) (mul_nonneg hr0 (div_nonneg h1ρ2_pos.le h1r2_pos.le)))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdω_le hr0) (by linarith))
          (mul_pos h1ρ_pos h1cρ_pos) (norm_one_sub_mul_one_add_ge hc_gt hc_le hρ1)
    _ = 2 * (1 - α) * r * ((1 + ρ) / ((1 - r ^ 2) * (1 + c * ρ))) := by
        field_simp [h1r2_pos.ne', h1ρ_pos.ne', h1cρ_pos.ne']
        ring
    _ ≤ 2 * (1 - α) * r * (1 / ((1 - r) * (1 + c * r))) :=
        mul_le_mul_of_nonneg_left hmon (mul_nonneg (by linarith) hr0)
    _ = 2 * (1 - α) * r / ((1 - r) * (1 + c * r)) := by ring

/-- **Sharp pre-Schwarzian real-part upper bound on $\mathcal{S}^*(\alpha)$:** for `0 ≤ α`,
`f ∈ Complex.IsStarlikeOfOrder α`, and `‖z‖ = r < 1`,
`(1 + z * deriv (deriv f) z / deriv f z).re ≤`
`(1 + (4 - 6 * α) * r + (1 - 2 * α) ^ 2 * r ^ 2) / ((1 - r) * (1 + (1 - 2 * α) * r))`. -/
theorem re_one_add_mul_deriv_deriv_div_le_of_isStarlikeOfOrder {α r : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hα0 : 0 ≤ α) (hf : Complex.IsStarlikeOfOrder α f) (hr : r < 1) (hz : ‖z‖ = r) :
    (1 + z * deriv (deriv f) z / deriv f z).re ≤
      (1 + (4 - 6 * α) * r + (1 - 2 * α) ^ 2 * r ^ 2) / ((1 - r) * (1 + (1 - 2 * α) * r)) := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz]
    exact hr
  have hr0 : 0 ≤ r := hz ▸ norm_nonneg z
  have hα1 : α < 1 := hf.lt_one
  have hid := one_add_mul_deriv_deriv_div_eq_logDerivNormalized
    (Complex.isNormalizedHolomorphicOn_ball_iff.mp hf.1) hf.2.1
    (fun _ hw ↦ hf.deriv_ne_zero hα0 hw) hz_ball
  have h1 := re_logDerivNormalized_le_of_isStarlikeOfOrder hf hr hz
  have h2 := (Complex.re_le_norm _).trans
    (norm_mul_deriv_div_le_of_isStarlikeOfOrder hα0 hf hr hz)
  have h1cr : 0 < 1 + (1 - 2 * α) * r := by nlinarith
  have hcomb : (1 + (1 - 2 * α) * r) / (1 - r) +
      2 * (1 - α) * r / ((1 - r) * (1 + (1 - 2 * α) * r)) =
      (1 + (4 - 6 * α) * r + (1 - 2 * α) ^ 2 * r ^ 2) / ((1 - r) * (1 + (1 - 2 * α) * r)) := by
    rw [show (1 + (1 - 2 * α) * r) / (1 - r) =
      (1 + (1 - 2 * α) * r) ^ 2 / ((1 - r) * (1 + (1 - 2 * α) * r)) by
        rw [sq, mul_div_mul_right _ _ h1cr.ne'], ← add_div]
    congr 1
    ring
  rw [hid, Complex.add_re]
  linarith

end StarlikeOrderDistortion

/-! ### Repaired sharp radius cubic and unique root in $(0, 1)$ -/

section StarlikeOrderRadius

/-- The repaired sharp cubic radius polynomial for $\mathcal{S}^*(\alpha)$ (Section 5 main
theorem, `main.tex:L394-L399`):
$$(A + 1)(1 - r)^2(1 + (1 - 2\alpha) r) - 2(1 + r)(1 + (4 - 6\alpha) r + (1 - 2\alpha)^2 r^2).$$ -/
def starlikeConcavityCubic (A α r : ℝ) : ℝ :=
  (A + 1) * (1 - r) ^ 2 * (1 + (1 - 2 * α) * r) -
    2 * (1 + r) * (1 + (4 - 6 * α) * r + (1 - 2 * α) ^ 2 * r ^ 2)

/-- Function-level unfolding of `starlikeConcavityCubic`. -/
theorem starlikeConcavityCubic_def (A α : ℝ) :
    starlikeConcavityCubic A α = fun r ↦
      (A + 1) * (1 - r) ^ 2 * (1 + (1 - 2 * α) * r) -
        2 * (1 + r) * (1 + (4 - 6 * α) * r + (1 - 2 * α) ^ 2 * r ^ 2) := by rfl

/-- Pointwise evaluation formula for `starlikeConcavityCubic`. -/
@[simp, grind =]
theorem starlikeConcavityCubic_apply (A α r : ℝ) :
    starlikeConcavityCubic A α r =
      (A + 1) * (1 - r) ^ 2 * (1 + (1 - 2 * α) * r) -
        2 * (1 + r) * (1 + (4 - 6 * α) * r + (1 - 2 * α) ^ 2 * r ^ 2) := by rfl

/-- Evaluation of `starlikeConcavityCubic` at `r = 0`: `starlikeConcavityCubic A α 0 = A - 1`. -/
theorem starlikeConcavityCubic_zero (A α : ℝ) : starlikeConcavityCubic A α 0 = A - 1 := by
  rw [starlikeConcavityCubic_apply]
  ring

/-- Evaluation of `starlikeConcavityCubic` at `r = 1`:
`starlikeConcavityCubic A α 1 = -8 * (1 - α) * (3 - 2 * α)`. -/
theorem starlikeConcavityCubic_one (A α : ℝ) :
    starlikeConcavityCubic A α 1 = -8 * (1 - α) * (3 - 2 * α) := by
  rw [starlikeConcavityCubic_apply]
  ring

/-- The unique root $R_{\alpha, \mathrm{Co}(A)} = \inf \{r \in (0, 1) \mid \text{cubic}(r) = 0\}$
giving the sharp radius of concavity of $\mathcal{S}^*(\alpha)$ (Section 5 main theorem,
`main.tex:L394-L399`). -/
noncomputable def starlikeOrderRadius (A α : ℝ) : ℝ :=
  sInf {r ∈ Set.Ioo 0 1 | starlikeConcavityCubic A α r = 0}

/-- Definitional unfolding of `starlikeOrderRadius`. -/
theorem starlikeOrderRadius_def (A α : ℝ) :
    starlikeOrderRadius A α = sInf {r ∈ Set.Ioo 0 1 | starlikeConcavityCubic A α r = 0} := by rfl

/-- Existence, uniqueness, least-root property, and strict sign-splitting of
`starlikeOrderRadius A α` in `(0, 1)` for all `1 < A` and `α < 1`. -/
theorem starlikeOrderRadius_spec {A α : ℝ} (hA : 1 < A) (hα1 : α < 1) :
    starlikeOrderRadius A α ∈ Set.Ioo 0 1 ∧
      IsLeast {r ∈ Set.Ioo 0 1 | starlikeConcavityCubic A α r = 0}
        (starlikeOrderRadius A α) ∧
      (∀ r ∈ Set.Ioo 0 1, starlikeConcavityCubic A α r = 0 ↔ r = starlikeOrderRadius A α) ∧
      (∀ r ∈ Set.Ico 0 (starlikeOrderRadius A α), 0 < starlikeConcavityCubic A α r) ∧
      ∀ r ∈ Set.Ioo (starlikeOrderRadius A α) 1, starlikeConcavityCubic A α r < 0 := by
  let c : ℝ := 1 - 2 * α
  have hc_gt : -1 < c := by
    dsimp [c]
    linarith
  let w : ℝ → ℝ := fun r ↦ 2 * (1 - r ^ 2) * (1 + c * r)
  let ψ : ℝ → ℝ := fun r ↦
    ((A + 1) / 2) * ((1 - r) / (1 + r)) -
      (1 + (4 - 6 * α) * r + c ^ 2 * r ^ 2) / ((1 - r) * (1 + c * r))
  have hw_pos : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < w r := fun r hr ↦ by
    have h1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h2 : 0 < 1 + c * r := by nlinarith [hr.1, hr.2]
    dsimp [w]
    positivity
  have hfactor : ∀ r ∈ Set.Ico (0 : ℝ) 1, starlikeConcavityCubic A α r = w r * ψ r := fun r hr ↦ by
    have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
    have h1pr : 1 + r ≠ 0 := by linarith [hr.1]
    have h1cr : 1 + c * r ≠ 0 := by nlinarith [hr.1, hr.2]
    have h1 : w r * (((A + 1) / 2) * ((1 - r) / (1 + r))) =
        (A + 1) * (1 - r) ^ 2 * (1 + c * r) := by
      dsimp [w]
      field_simp [h1pr]
      ring
    have h2 : w r * ((1 + (4 - 6 * α) * r + c ^ 2 * r ^ 2) / ((1 - r) * (1 + c * r))) =
        2 * (1 + r) * (1 + (4 - 6 * α) * r + c ^ 2 * r ^ 2) := by
      have hw_eq : w r = 2 * (1 + r) * ((1 - r) * (1 + c * r)) := by
        dsimp [w]
        ring
      rw [hw_eq, mul_assoc, mul_div_cancel₀ _ (mul_ne_zero h1r h1cr)]
    rw [starlikeConcavityCubic_apply, show ψ r = _ from rfl, mul_sub, h1, h2]
  have hcont_ψ : ContinuousOn ψ (Set.Ico 0 1) := by
    refine (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.add continuousOn_id) (fun r hr ↦ ?_))).sub ?_
    · dsimp
      linarith [hr.1]
    · refine ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).add
        (continuousOn_const.mul (continuousOn_id.pow 2))).div
        ((continuousOn_const.sub continuousOn_id).mul
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
        fun r hr ↦ mul_ne_zero (sub_pos.mpr hr.2).ne' ?_
      dsimp
      nlinarith [hr.1, hr.2]
  have hanti_ψ : StrictAntiOn ψ (Set.Ico 0 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have hsplit : ∀ r ∈ Set.Ico (0 : ℝ) 1,
        (1 + (4 - 6 * α) * r + c ^ 2 * r ^ 2) / ((1 - r) * (1 + c * r)) =
          (1 + c * r) / (1 - r) + 2 * (1 - α) * (r / ((1 - r) * (1 + c * r))) := fun r hr ↦ by
      have h1cr' : 1 + c * r ≠ 0 := by nlinarith [hr.1, hr.2]
      rw [show (1 + c * r) / (1 - r) = (1 + c * r) ^ 2 / ((1 - r) * (1 + c * r)) by
        rw [sq, mul_div_mul_right _ _ h1cr'], mul_div_assoc', ← add_div]
      congr 1
      dsimp [c]
      ring
    have hterm1 : ((A + 1) / 2) * ((1 - r₂) / (1 + r₂)) <
        ((A + 1) / 2) * ((1 - r₁) / (1 + r₁)) := by
      refine mul_lt_mul_of_pos_left ?_ (by linarith)
      rw [div_lt_div_iff₀ (by linarith [hr₂.1]) (by linarith [hr₁.1])]
      linarith
    have hterm2 : (1 + c * r₁) / (1 - r₁) < (1 + c * r₂) / (1 - r₂) := by
      rw [div_lt_div_iff₀ (sub_pos.mpr hr₁.2) (sub_pos.mpr hr₂.2)]
      nlinarith [show (1 + c * r₂) * (1 - r₁) - (1 + c * r₁) * (1 - r₂) = (1 + c) * (r₂ - r₁)
        by ring]
    have hterm3 : r₁ / ((1 - r₁) * (1 + c * r₁)) < r₂ / ((1 - r₂) * (1 + c * r₂)) := by
      rw [div_lt_div_iff₀ (mul_pos (sub_pos.mpr hr₁.2) (by nlinarith [hr₁.1, hr₁.2]))
        (mul_pos (sub_pos.mpr hr₂.2) (by nlinarith [hr₂.1, hr₂.2]))]
      have hpos_fac : 0 < 1 + c * r₁ * r₂ := by
        nlinarith [mul_nonneg hr₁.1 hr₂.1, hr₁.1, hr₁.2, hr₂.1, hr₂.2]
      nlinarith [show r₂ * ((1 - r₁) * (1 + c * r₁)) - r₁ * ((1 - r₂) * (1 + c * r₂)) =
        (r₂ - r₁) * (1 + c * r₁ * r₂) by ring]
    dsimp [ψ]
    rw [hsplit r₁ hr₁, hsplit r₂ hr₂]
    nlinarith [sub_pos.mpr hα1]
  have hcont_cub : Continuous (starlikeConcavityCubic A α) := by
    rw [starlikeConcavityCubic_def]
    fun_prop
  have hc_ex : ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1, starlikeConcavityCubic A α c₀ ≤ 0 := by
    have h1_neg : starlikeConcavityCubic A α 1 < 0 := by
      rw [starlikeConcavityCubic_one]
      nlinarith
    have hlim : Tendsto (starlikeConcavityCubic A α) (𝓝[<] 1)
        (𝓝 (starlikeConcavityCubic A α 1)) :=
      (hcont_cub.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    obtain ⟨c₀, hc₀_Ioo, hc₀_neg⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one) (hlim.eventually (gt_mem_nhds h1_neg)))
    exact ⟨c₀, hc₀_Ioo, hc₀_neg.le⟩
  have h0_pos : 0 < starlikeConcavityCubic A α 0 := by
    rw [starlikeConcavityCubic_zero]
    linarith
  obtain ⟨r₀, hr₀, hleast, huniq, hpos, hneg⟩ :=
    exists_unique_isLeast_root_Ioo_of_mul_strictAntiOn hfactor hw_pos hcont_ψ hanti_ψ h0_pos hc_ex
  rw [starlikeOrderRadius_def, hleast.csInf_eq]
  exact ⟨hr₀, hleast, huniq, hpos, hneg⟩

/-- Evaluation at the sharp radius: `starlikeConcavityCubic A α (starlikeOrderRadius A α) = 0`
for all `1 < A` and `α < 1`. -/
theorem starlikeConcavityCubic_starlikeOrderRadius {A α : ℝ} (hA : 1 < A) (hα1 : α < 1) :
    starlikeConcavityCubic A α (starlikeOrderRadius A α) = 0 :=
  (starlikeOrderRadius_spec hA hα1).2.1.1.2

/-- `ExistsUnique` characterization of the root of `starlikeConcavityCubic A α` in `(0, 1)`. -/
theorem existsUnique_root_starlikeConcavityCubic {A α : ℝ} (hA : 1 < A) (hα1 : α < 1) :
    ∃! r, r ∈ Set.Ioo 0 1 ∧ starlikeConcavityCubic A α r = 0 := by
  obtain ⟨hmem, hleast, huniq, -, -⟩ := starlikeOrderRadius_spec hA hα1
  exact ⟨starlikeOrderRadius A α, ⟨hmem, hleast.1.2⟩, fun r hr ↦ (huniq r hr.1).mp hr.2⟩

end StarlikeOrderRadius

/-! ### Extremal function $z / (1 + z)^{2(1 - \alpha)}$ and sharp radius theorem -/

section StarlikeOrderExtremalAndMain

/-- The rotated Koebe-type extremal function $z \mapsto z (1 + z)^{-2(1 - \alpha)}$ for
$\mathcal{S}^*(\alpha)$. -/
noncomputable def starlikeOrderExtremal (α : ℝ) (z : ℂ) : ℂ :=
  z * (1 + z) ^ (-(2 * (1 - α) : ℂ))

/-- Function-level unfolding of `starlikeOrderExtremal`. -/
theorem starlikeOrderExtremal_def (α : ℝ) :
    starlikeOrderExtremal α = fun z ↦ z * (1 + z) ^ (-(2 * (1 - α) : ℂ)) := by rfl

/-- Pointwise evaluation formula for `starlikeOrderExtremal`. -/
@[simp, grind =]
theorem starlikeOrderExtremal_apply (α : ℝ) (z : ℂ) :
    starlikeOrderExtremal α z = z * (1 + z) ^ (-(2 * (1 - α) : ℂ)) := by rfl

/-- At the origin, `starlikeOrderExtremal α 0 = 0`. -/
theorem starlikeOrderExtremal_zero (α : ℝ) : starlikeOrderExtremal α 0 = 0 := by
  simp [starlikeOrderExtremal_apply]

private lemma one_add_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.add_re, Complex.one_re]
  have hle : -z.re ≤ ‖z‖ := by simpa using Complex.re_le_norm (-z)
  linarith [mem_ball_zero_iff.mp hz]

private lemma hasDerivAt_starlikeOrderExtremal (α : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (starlikeOrderExtremal α)
      ((1 + (2 * (α : ℂ) - 1) * z) * (1 + z) ^ (-(2 * (1 - α) : ℂ) - 1)) z := by
  have hslit : 1 + z ∈ Complex.slitPlane := one_add_mem_slitPlane_of_mem_ball hz
  have hpow : HasDerivAt (fun w : ℂ ↦ (1 + w) ^ (-(2 * (1 - α) : ℂ)))
      (-(2 * (1 - α) : ℂ) * (1 + z) ^ (-(2 * (1 - α) : ℂ) - 1)) z := by
    simpa using ((hasDerivAt_id' z).const_add (1 : ℂ)).cpow_const (c := -(2 * (1 - α) : ℂ)) hslit
  have hprod : HasDerivAt (starlikeOrderExtremal α)
      (1 * (1 + z) ^ (-(2 * (1 - α) : ℂ)) +
        z * (-(2 * (1 - α) : ℂ) * (1 + z) ^ (-(2 * (1 - α) : ℂ) - 1))) z := by
    simpa [starlikeOrderExtremal_def] using (hasDerivAt_id' z).fun_mul hpow
  refine hprod.congr_deriv ?_
  rw [cpow_eq_mul_cpow_sub_one (Complex.slitPlane_ne_zero hslit)]
  ring

private lemma hasDerivAt_deriv_starlikeOrderExtremal (α : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (deriv (starlikeOrderExtremal α))
      (-2 * (1 - (α : ℂ)) * (2 + (2 * (α : ℂ) - 1) * z) *
        (1 + z) ^ (-(2 * (1 - α) : ℂ) - 2)) z := by
  have heq : deriv (starlikeOrderExtremal α) =ᶠ[𝓝 z]
      fun w ↦ (1 + (2 * (α : ℂ) - 1) * w) * (1 + w) ^ (-(2 * (1 - α) : ℂ) - 1) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
      (hasDerivAt_starlikeOrderExtremal α hw).deriv
  have hslit : 1 + z ∈ Complex.slitPlane := one_add_mem_slitPlane_of_mem_ball hz
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 + (2 * (α : ℂ) - 1) * w) (2 * (α : ℂ) - 1) z := by
    simpa using ((hasDerivAt_id' z).const_mul (2 * (α : ℂ) - 1)).const_add 1
  have hpow : HasDerivAt (fun w : ℂ ↦ (1 + w) ^ (-(2 * (1 - α) : ℂ) - 1))
      ((-(2 * (1 - α) : ℂ) - 1) * (1 + z) ^ (-(2 * (1 - α) : ℂ) - 1 - 1)) z := by
    simpa using ((hasDerivAt_id' z).const_add (1 : ℂ)).cpow_const
      (c := -(2 * (1 - α) : ℂ) - 1) hslit
  refine ((hlin.fun_mul hpow).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [cpow_eq_mul_cpow_sub_one (Complex.slitPlane_ne_zero hslit),
    show (-(2 * (1 - α) : ℂ) - 1 - 1) = -(2 * (1 - α) : ℂ) - 2 by ring]
  ring

/-- `starlikeOrderExtremal α` belongs to `Complex.IsNormalizedAnalytic` for every `α : ℝ`. -/
theorem isNormalizedAnalytic_starlikeOrderExtremal (α : ℝ) :
    Complex.IsNormalizedAnalytic (starlikeOrderExtremal α) := by
  refine Complex.isNormalizedAnalytic_iff.mpr ⟨fun z hz ↦
    (hasDerivAt_starlikeOrderExtremal α hz).differentiableAt.differentiableWithinAt,
    starlikeOrderExtremal_zero α, ?_⟩
  rw [(hasDerivAt_starlikeOrderExtremal α (mem_ball_self one_pos)).deriv]
  simp

/-- Exact normalized logarithmic derivative of `starlikeOrderExtremal α` on `Metric.ball 0 1`:
`Complex.logDerivNormalized (starlikeOrderExtremal α) z = (1 + (2 * α - 1) * z) / (1 + z)`. -/
theorem logDerivNormalized_starlikeOrderExtremal (α : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.logDerivNormalized (starlikeOrderExtremal α) z =
      (1 + (2 * (α : ℂ) - 1) * z) / (1 + z) := by
  have hnorm := isNormalizedAnalytic_starlikeOrderExtremal α
  have h1z : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_mem_ball hz)
  have hpow_ne : (1 + z) ^ (-(2 * (1 - α) : ℂ)) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h1z)
  have hdslope : dslope (starlikeOrderExtremal α) 0 z = (1 + z) ^ (-(2 * (1 - α) : ℂ)) := by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hnorm.dslope_zero]
      simp
    · rw [hnorm.dslope_eq_div hz0, starlikeOrderExtremal_apply, mul_div_cancel_left₀ _ hz0]
  rw [hnorm.logDerivNormalized_eq_deriv_div_dslope hz (hdslope ▸ hpow_ne),
    (hasDerivAt_starlikeOrderExtremal α hz).deriv, hdslope,
    show -(2 * (1 - α) : ℂ) - 1 = -(2 * (1 - α) : ℂ) + (-1 : ℂ) by ring,
    Complex.cpow_add _ _ h1z, Complex.cpow_neg_one]
  field_simp [hpow_ne, h1z]

/-- For every `α < 1`, the extremal function `starlikeOrderExtremal α` belongs to
`Complex.IsStarlikeOfOrder α`. -/
theorem isStarlikeOfOrder_starlikeOrderExtremal {α : ℝ} (hα1 : α < 1) :
    Complex.IsStarlikeOfOrder α (starlikeOrderExtremal α) := by
  have hnorm := isNormalizedAnalytic_starlikeOrderExtremal α
  refine Complex.isStarlikeOfOrder_iff.mpr
    ⟨Complex.isNormalizedHolomorphicOn_ball_iff.mpr hnorm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h1z : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_mem_ball hz)
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hnorm.dslope_zero]
      exact one_ne_zero
    · rw [hnorm.dslope_eq_div hz0, starlikeOrderExtremal_apply, mul_div_cancel_left₀ _ hz0]
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl h1z)
  · have h1z : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_mem_ball hz)
    have hdecomp : (1 + (2 * (α : ℂ) - 1) * z) / (1 + z) =
        (α : ℂ) + ((1 - α : ℝ) : ℂ) * ((1 + (-z)) / (1 - (-z))) := by
      push_cast
      have h1mz : 1 - (-z) ≠ 0 := by simpa [sub_neg_eq_add] using h1z
      field_simp [h1z, h1mz]
      ring
    rw [logDerivNormalized_starlikeOrderExtremal α hz, hdecomp, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofReal_mul]
    have hneg_ball : -z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
    have hpos : 0 < ((1 + (-z)) / (1 - (-z))).re :=
      (div_pos (sub_pos.mpr (mem_ball_zero_iff.mp hneg_ball))
        (by linarith [norm_nonneg (-z)])).trans_le (Complex.re_one_add_div_one_sub_ge hneg_ball)
    nlinarith [sub_pos.mpr hα1]

/-- Exact pre-Schwarzian identity for `starlikeOrderExtremal α` on `Metric.ball 0 1` whenever
`1 + (2 * α - 1) * z ≠ 0`:
`1 + z * (deriv (deriv f) z / deriv f z) =`
`(1 + (6 * α - 4) * z + (2 * α - 1) ^ 2 * z ^ 2) / ((1 + z) * (1 + (2 * α - 1) * z))`. -/
theorem one_add_mul_deriv_deriv_div_starlikeOrderExtremal (α : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hden : 1 + (2 * (α : ℂ) - 1) * z ≠ 0) :
    1 + z * (deriv (deriv (starlikeOrderExtremal α)) z / deriv (starlikeOrderExtremal α) z) =
      (1 + (6 * (α : ℂ) - 4) * z + (2 * (α : ℂ) - 1) ^ 2 * z ^ 2) /
        ((1 + z) * (1 + (2 * (α : ℂ) - 1) * z)) := by
  have h1z : 1 + z ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane_of_mem_ball hz)
  have hpow_ne : (1 + z) ^ (-(2 * (1 - α) : ℂ) - 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h1z)
  rw [(hasDerivAt_deriv_starlikeOrderExtremal α hz).deriv,
    (hasDerivAt_starlikeOrderExtremal α hz).deriv,
    cpow_eq_mul_cpow_sub_one (c := -(2 * (1 - α) : ℂ) - 1) h1z,
    show -(2 * (1 - α) : ℂ) - 1 - 1 = -(2 * (1 - α) : ℂ) - 2 by ring]
  have hcancel : (-2 * (1 - (α : ℂ)) * (2 + (2 * (α : ℂ) - 1) * z) *
      (1 + z) ^ (-(2 * (1 - α) : ℂ) - 2)) /
      ((1 + (2 * (α : ℂ) - 1) * z) * ((1 + z) * (1 + z) ^ (-(2 * (1 - α) : ℂ) - 2))) =
      (-2 * (1 - (α : ℂ)) * (2 + (2 * (α : ℂ) - 1) * z)) /
        ((1 + z) * (1 + (2 * (α : ℂ) - 1) * z)) := by
    rw [show (1 + (2 * (α : ℂ) - 1) * z) * ((1 + z) * (1 + z) ^ (-(2 * (1 - α) : ℂ) - 2)) =
      ((1 + z) * (1 + (2 * (α : ℂ) - 1) * z)) * (1 + z) ^ (-(2 * (1 - α) : ℂ) - 2) by ring,
      mul_div_mul_right _ _ hpow_ne]
  rw [hcancel, mul_div_assoc', one_add_div (mul_ne_zero h1z hden)]
  congr 1
  ring

/-- Exact negative-real radial evaluation of `concavityFun A (starlikeOrderExtremal α)` for
`α < 1` and `0 ≤ r < 1`:
`(concavityFun A (starlikeOrderExtremal α) (-(r : ℂ))).re =`
`starlikeConcavityCubic A α r / ((A - 1) * (1 - r ^ 2) * (1 + (1 - 2 * α) * r))`. -/
theorem re_concavityFun_starlikeOrderExtremal_neg_ofReal_eq {α r : ℝ} (hα1 : α < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (A : ℝ) :
    (concavityFun A (starlikeOrderExtremal α) (-(r : ℂ))).re =
      starlikeConcavityCubic A α r / ((A - 1) * (1 - r ^ 2) * (1 + (1 - 2 * α) * r)) := by
  have hz_ball : -(r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact hr1
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1pr : 0 < 1 + r := by linarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1cr : 0 < 1 + (1 - 2 * α) * r := by nlinarith
  have hden : 1 + (2 * (α : ℂ) - 1) * (-(r : ℂ)) ≠ 0 := by
    have hcast_den : 1 + (2 * (α : ℂ) - 1) * (-(r : ℂ)) =
        ((1 + (1 - 2 * α) * r : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast_den]
    exact_mod_cast h1cr.ne'
  have hval : (1 + (6 * (α : ℂ) - 4) * (-(r : ℂ)) +
      (2 * (α : ℂ) - 1) ^ 2 * (-(r : ℂ)) ^ 2) /
      ((1 + -(r : ℂ)) * (1 + (2 * (α : ℂ) - 1) * (-(r : ℂ)))) =
      (((1 + (4 - 6 * α) * r + (1 - 2 * α) ^ 2 * r ^ 2) /
        ((1 - r) * (1 + (1 - 2 * α) * r)) : ℝ) : ℂ) := by
    push_cast
    rw [show 1 + -(r : ℂ) = 1 - (r : ℂ) by ring,
      show 1 + (2 * (α : ℂ) - 1) * (-(r : ℂ)) = 1 + (1 - 2 * (α : ℂ)) * (r : ℂ) by ring]
    congr 1
    ring
  rw [re_concavityFun_neg_ofReal hr0 hr1,
    one_add_mul_deriv_deriv_div_starlikeOrderExtremal α hz_ball hden, hval, Complex.ofReal_re,
    starlikeConcavityCubic_apply]
  by_cases hA1 : A - 1 = 0
  · simp [hA1]
  · set d : ℝ := 1 + (1 - 2 * α) * r
    have hd : d ≠ 0 := h1cr.ne'
    field_simp [hA1, h1r.ne', h1pr.ne', h1r2.ne', hd]
    ring

/-- Strict negativity of `(concavityFun A (starlikeOrderExtremal α) (-(r : ℂ))).re` on
`Set.Ioo (starlikeOrderRadius A α) 1` for `1 < A` and `α < 1`. -/
theorem re_concavityFun_starlikeOrderExtremal_neg_ofReal_lt_zero {A α r : ℝ} (hA : 1 < A)
    (hα1 : α < 1) (hr : r ∈ Set.Ioo (starlikeOrderRadius A α) 1) :
    (concavityFun A (starlikeOrderExtremal α) (-(r : ℂ))).re < 0 := by
  obtain ⟨hR, -, -, -, hneg⟩ := starlikeOrderRadius_spec hA hα1
  have hr0 : 0 ≤ r := (hR.1.trans hr.1).le
  rw [re_concavityFun_starlikeOrderExtremal_neg_ofReal_eq hα1 hr0 hr.2 A]
  have hden : 0 < (A - 1) * (1 - r ^ 2) * (1 + (1 - 2 * α) * r) :=
    mul_pos (mul_pos (sub_pos.mpr hA) (by nlinarith [hr.2])) (by nlinarith [hr.2])
  exact div_neg_of_neg_of_pos (hneg r hr) hden

/-- **Sharp radius of concavity for starlike functions of order $\alpha$** (Section 5 main theorem,
`main.tex:L394-L399`): for every `1 < A` and `0 ≤ α < 1`, the radius of concavity
`radiusOfConcavity A {f : ℂ → ℂ | Complex.IsStarlikeOfOrder α f}` equals
`starlikeOrderRadius A α`, every `f ∈ Complex.IsStarlikeOfOrder α` satisfies
`IsConcaveAtRadius A f (starlikeOrderRadius A α)`, and no larger radius in
`Set.Ioc (starlikeOrderRadius A α) 1` is admissible. -/
theorem radiusOfConcavity_isStarlikeOfOrder {A α : ℝ} (hA : 1 < A) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    radiusOfConcavity A {f : ℂ → ℂ | Complex.IsStarlikeOfOrder α f} = starlikeOrderRadius A α ∧
      (∀ f, Complex.IsStarlikeOfOrder α f → IsConcaveAtRadius A f (starlikeOrderRadius A α)) ∧
      ∀ r ∈ Set.Ioc (starlikeOrderRadius A α) 1,
        ¬ ∀ f, Complex.IsStarlikeOfOrder α f → IsConcaveAtRadius A f r := by
  let R : ℝ := starlikeOrderRadius A α
  obtain ⟨hR, -, -, hpos, -⟩ := starlikeOrderRadius_spec hA hα1
  have hconc : ∀ f ∈ {f : ℂ → ℂ | Complex.IsStarlikeOfOrder α f}, IsConcaveAtRadius A f R := by
    intro f hf
    refine isConcaveAtRadius_of_upper_bound
      (U := fun s ↦ (1 + (4 - 6 * α) * s + (1 - 2 * α) ^ 2 * s ^ 2) /
        ((1 - s) * (1 + (1 - 2 * α) * s)))
      hA hR.2.le
      (fun _ hz ↦ hf.deriv_ne_zero hα0 (Metric.ball_subset_ball hR.2.le hz))
      (fun z hz ↦ by
        rw [← mul_div_assoc]
        exact re_one_add_mul_deriv_deriv_div_le_of_isStarlikeOfOrder hα0 hf
          ((mem_ball_zero_iff.mp hz).trans hR.2) rfl)
      (fun s hs ↦ ?_)
    have h1s : 0 < 1 - s := sub_pos.mpr (hs.2.trans hR.2)
    have h1ps : 0 < 1 + s := by linarith [hs.1]
    have h1cs : 0 < 1 + (1 - 2 * α) * s := by nlinarith [hs.1, hs.2.trans hR.2]
    have hcub := hpos s hs
    rw [starlikeConcavityCubic_apply] at hcub
    have hdiff : ((A + 1) / 2) * ((1 - s) / (1 + s)) -
        (1 + (4 - 6 * α) * s + (1 - 2 * α) ^ 2 * s ^ 2) / ((1 - s) * (1 + (1 - 2 * α) * s)) =
        ((A + 1) * (1 - s) ^ 2 * (1 + (1 - 2 * α) * s) -
          2 * (1 + s) * (1 + (4 - 6 * α) * s + (1 - 2 * α) ^ 2 * s ^ 2)) /
          (2 * (1 + s) * (1 - s) * (1 + (1 - 2 * α) * s)) := by
      set d : ℝ := 1 + (1 - 2 * α) * s
      have hd : d ≠ 0 := h1cs.ne'
      field_simp [h1s.ne', h1ps.ne', hd]
    have hpos_diff : 0 < ((A + 1) / 2) * ((1 - s) / (1 + s)) -
        (1 + (4 - 6 * α) * s + (1 - 2 * α) ^ 2 * s ^ 2) /
          ((1 - s) * (1 + (1 - 2 * α) * s)) := by
      rw [hdiff]
      exact div_pos hcub (by positivity)
    linarith
  simpa only [Set.mem_ofPred_eq] using
    radiusOfConcavity_eq_of_extremal_neg_radial hR le_rfl hconc
      (isStarlikeOfOrder_starlikeOrderExtremal hα1)
      fun s hs ↦ re_concavityFun_starlikeOrderExtremal_neg_ofReal_lt_zero hA hα1 hs

end StarlikeOrderExtremalAndMain

/-! ### Exact counterexamples to the source paper's quadratic $\Phi_4(r)$ -/

section StarlikePaperPhi4Counterexamples

/-- The quadratic polynomial $\Phi_4(r)$ for $\mathcal{S}^*(\alpha)$ (Section 5 main theorem,
`main.tex:L394-L399`):
$$(-8\alpha^2 + 6\alpha - 2A\alpha + A - 1) r^2 + (2A\alpha - 2A - 10\alpha + 6) r + A - 1.$$ -/
def starlikePaperPhi4 (A α r : ℝ) : ℝ :=
  (-8 * α ^ 2 + 6 * α - 2 * A * α + A - 1) * r ^ 2 +
    (2 * A * α - 2 * A - 10 * α + 6) * r + A - 1

/-- Function-level unfolding of `starlikePaperPhi4`. -/
theorem starlikePaperPhi4_def (A α : ℝ) :
    starlikePaperPhi4 A α = fun r ↦
      (-8 * α ^ 2 + 6 * α - 2 * A * α + A - 1) * r ^ 2 +
        (2 * A * α - 2 * A - 10 * α + 6) * r + A - 1 := by rfl

/-- Pointwise evaluation formula for `starlikePaperPhi4`. -/
@[simp, grind =]
theorem starlikePaperPhi4_apply (A α r : ℝ) :
    starlikePaperPhi4 A α r =
      (-8 * α ^ 2 + 6 * α - 2 * A * α + A - 1) * r ^ 2 +
        (2 * A * α - 2 * A - 10 * α + 6) * r + A - 1 := by rfl

/-- Evaluation of `starlikePaperPhi4` at `r = 0`: `starlikePaperPhi4 A α 0 = A - 1`. -/
theorem starlikePaperPhi4_zero (A α : ℝ) : starlikePaperPhi4 A α 0 = A - 1 := by
  rw [starlikePaperPhi4_apply]
  ring

/-- Evaluation of `starlikePaperPhi4` at `r = 1`:
`starlikePaperPhi4 A α 1 = -8 * α ^ 2 - 4 * α + 4`. -/
theorem starlikePaperPhi4_one (A α : ℝ) : starlikePaperPhi4 A α 1 = -8 * α ^ 2 - 4 * α + 4 := by
  rw [starlikePaperPhi4_apply]
  ring

/-- **Counterexample regime $0 \le \alpha \le 1/2$:** for every `1 < A`, `0 ≤ α ≤ 1 / 2`, and
`r ∈ Set.Ico 0 1`, `0 < starlikePaperPhi4 A α r`, so $\Phi_4$ has no root in `(0, 1)`. -/
theorem starlikePaperPhi4_pos_of_le_half {A α r : ℝ} (hA : 1 < A) (hα0 : 0 ≤ α)
    (hα_half : α ≤ 1 / 2) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    0 < starlikePaperPhi4 A α r := by
  have hfac : starlikePaperPhi4 A α r =
      (A - 1) * (1 - r) * (1 - (1 - 2 * α) * r) + 4 * (1 - 2 * α) * r * (1 + α * r) := by
    rw [starlikePaperPhi4_apply]
    ring
  rw [hfac]
  have h1 : 0 < (A - 1) * (1 - r) * (1 - (1 - 2 * α) * r) :=
    mul_pos (mul_pos (sub_pos.mpr hA) (sub_pos.mpr hr.2)) (by nlinarith [hr.1, hr.2])
  have h2 : 0 ≤ 4 * (1 - 2 * α) * r * (1 + α * r) := by
    have h12α : 0 ≤ 1 - 2 * α := by linarith
    have h1αr : 0 ≤ 1 + α * r := by nlinarith [hr.1]
    have hr0 : 0 ≤ r := hr.1
    positivity
  linarith

/-- Explicit specialization of `starlikePaperPhi4_pos_of_le_half` at `A = 2, α = 0`:
`starlikePaperPhi4 2 0 r = (r + 1) ^ 2 > 0` for all `r ∈ Set.Ioo 0 1`. -/
theorem starlikePaperPhi4_two_zero_pos : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < starlikePaperPhi4 2 0 r :=
  fun _ hr ↦ starlikePaperPhi4_pos_of_le_half (by norm_num) le_rfl (by norm_num) ⟨hr.1.le, hr.2⟩

/-- At `A = 2, α = 3 / 4` (where `α > 1 / 2`), `starlikePaperPhi4 2 (3 / 4)` has a unique root
in `(0, 1)`. -/
theorem existsUnique_root_starlikePaperPhi4_two_three_quarters :
    ∃! r, r ∈ Set.Ioo (0 : ℝ) 1 ∧ starlikePaperPhi4 2 (3 / 4) r = 0 := by
  have heq : ∀ r : ℝ, starlikePaperPhi4 2 (3 / 4) r = (-2) * r ^ 2 + (-5 / 2) * r + 1 := fun r ↦ by
    rw [starlikePaperPhi4_apply]
    ring
  obtain ⟨r₀, hr₀, hleast, huniq, -, -⟩ :=
    exists_unique_isLeast_root_Ioo_quadratic (a := (0 : ℝ)) (b := 1) (c₂ := -2) (c₁ := -5 / 2)
      (c₀ := 1) zero_lt_one (by norm_num) (by norm_num)
  refine ⟨r₀, ⟨hr₀, ?_⟩, fun r hr ↦ (huniq r hr.1).mp ?_⟩
  · rw [heq]
    exact hleast.1.2
  · dsimp only
    rw [← heq]
    exact hr.2

/-- **Counterexample regime $\alpha > 1/2$:** at `A = 2, α = 3 / 4`, every root `r₄ ∈ (0, 1)` of
`starlikePaperPhi4 2 (3 / 4)` satisfies `1 / 4 < r₄`, while the extremal starlike function
`starlikeOrderExtremal (3 / 4) ∈ Complex.IsStarlikeOfOrder (3 / 4)` already violates concavity at
`z = -(1 / 4 : ℂ)`, so concavity fails at radius `r₄`. -/
theorem not_forall_isConcaveAtRadius_of_starlikePaperPhi4_two_three_quarters {r₄ : ℝ}
    (hr₄ : r₄ ∈ Set.Ioo (0 : ℝ) 1) (hroot : starlikePaperPhi4 2 (3 / 4) r₄ = 0) :
    1 / 4 < r₄ ∧
      ¬ ∀ f, Complex.IsStarlikeOfOrder (3 / 4) f → IsConcaveAtRadius 2 f r₄ := by
  have hr₄_gt : 1 / 4 < r₄ := by
    by_contra hle
    push Not at hle
    have hpos : 0 < starlikePaperPhi4 2 (3 / 4) r₄ := by
      have hval : starlikePaperPhi4 2 (3 / 4) r₄ = -2 * r₄ ^ 2 - 5 / 2 * r₄ + 1 := by
        rw [starlikePaperPhi4_apply]
        ring
      rw [hval]
      nlinarith [hr₄.1]
    linarith
  refine ⟨hr₄_gt, fun hall ↦ ?_⟩
  have hconc := hall (starlikeOrderExtremal (3 / 4))
    (isStarlikeOfOrder_starlikeOrderExtremal (by norm_num))
  have hmem : (-(1 / 4 : ℂ)) ∈ Metric.ball (0 : ℂ) r₄ := by
    rw [mem_ball_zero_iff, norm_neg, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
    exact hr₄_gt
  have hpos := hconc.re_concavityFun_pos hmem
  have hre := re_concavityFun_starlikeOrderExtremal_neg_ofReal_eq (α := 3 / 4) (r := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) 2
  have hcast_q : -((1 / 4 : ℝ) : ℂ) = -(1 / 4 : ℂ) := by
    push_cast
    rfl
  rw [hcast_q] at hre
  have hneg : (concavityFun 2 (starlikeOrderExtremal (3 / 4)) (-(1 / 4 : ℂ))).re < 0 := by
    have hcub : starlikeConcavityCubic 2 (3 / 4) (1 / 4) = -3 / 4 := by
      rw [starlikeConcavityCubic_apply]
      norm_num
    rw [hre, hcub]
    norm_num
  linarith

end StarlikePaperPhi4Counterexamples

end Papers.arxiv_2408_15544
