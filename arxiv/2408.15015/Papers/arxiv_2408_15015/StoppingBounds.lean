module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v2,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15015.DualKKT

import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Parametric Lower Bounds and Stopping-Criterion Rate Bounds

Subgradient-parameterized and differentiable parametric lower bounds on the RDPF, stopping-
criterion upper and lower bounds ($R_U, R_L, \tilde{W}$) for Optimal, Newton, and Relaxed
Alternating Minimization (OAM/NAM/RAM) without requiring differentiability of the generator $f$,
and the general-RAM `R_L` counterexample.

## Main declarations
* `rdpf_param_lower_bound_aux_with`, `rdpf_param_lower_bound_aux`,
  `rdpfReal_param_lower_bound_of_bregman_with`, `rdpfReal_param_lower_bound_of_bregman`.
* `ramWFunctionalWith`, `ramWFunctional`, `ramRateUpperBoundWith`, `ramRateUpperBound`,
  `ramRateLowerBoundWith`, `ramRateLowerBound`, `ramWFunctionalWith_eq_bregman_add`,
  `ramWFunctional_eq_bregman_add`, `channelMutualInfoNat_eq_ramRateUpperBoundWith`,
  `channelMutualInfoNat_eq_ramRateUpperBound`, `rdpfReal_le_ramRateUpperBoundWith`,
  `rdpfReal_le_ramRateUpperBound`, `ramRateLowerBoundWith_sub_bregman_le_rdpfReal`,
  `ramRateLowerBound_sub_bregman_le_rdpfReal`, `ramRateLowerBoundWith_le_rdpfReal_of_fixedPoint`,
  `ramRateLowerBound_le_rdpfReal_of_fixedPoint`, `oam_rate_bounds`,
  `not_always_ramRateLowerBound_le_rdpfReal`.

## Source correspondence (`main.tex`)
* `\label{lemma: RDP lowerbound}` (`lines 1128–1166`, with positivity on $\mathrm{supp}(p_X)$ for
  finite logarithms): `rdpf_param_lower_bound_aux_with`,
  `rdpfReal_param_lower_bound_of_bregman_with`, and `deriv f` specializations.
* `\label{th: UpperAndLowerboundToRate}`, `\label{eq: Lowerbound Approximation}`,
  `\label{eq: Upperbound Approximation}`, `\label{eq: W_tilde_main_text}`, and
  `\label{proof: UpperAndLowerboundToRate}` (`lines 537–566, 1169–1186`): `ramWFunctionalWith`,
  `ramRateUpperBoundWith`, `ramRateLowerBoundWith`, `channelMutualInfoNat_eq_ramRateUpperBoundWith`,
  `rdpfReal_le_ramRateUpperBoundWith`, `ramRateLowerBoundWith_sub_bregman_le_rdpfReal`,
  `ramRateLowerBoundWith_le_rdpfReal_of_fixedPoint`, `oam_rate_bounds`, and
  `not_always_ramRateLowerBound_le_rdpfReal`.

## Formalization notes
* In `\label{th: UpperAndLowerboundToRate}` (`main.tex` lines 539–559), the lower bound
  $R(D, P) \ge R_L[\tilde{h}](D, P)$ holds **exactly as written** whenever $v[\tilde{h}] =
  \tilde{q}_Y[\tilde{h}]$ (OAM/NAM, `ramRateLowerBound_le_rdpfReal_of_fixedPoint` and
  `oam_rate_bounds`), but fails in general RAM when $v[\tilde{h}] \neq \tilde{q}_Y[\tilde{h}]$:
  replacing $D_f(p_X \Vert q_Y)$ with its tangent at $v$ omits the Bregman defect
  $s_P B_f(\tilde{q}_Y \Vert v; p_X)$ (`not_always_ramRateLowerBound_le_rdpfReal`, proved on `Bool`
  with $f(t) = (t - 1)^2$, positive `v : PMF Bool`, and Hamming distortion where
  $R(D, P) = 0 < R_L$). Subtracting $s_P B_f(\tilde{q}_Y \Vert v; p_X)$ yields the sharp universal
  lower bound `ramRateLowerBoundWith_sub_bregman_le_rdpfReal` for any convex subgradient selection
  `df` and all $v > 0$. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Parametric Lower Bound Lemma (`\label{lemma: RDP lowerbound}`) -/

section ParametricLowerBound
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- **Subgradient-generalized parametric lower bound (`\label{lemma: RDP lowerbound}`)**:
for $0 \le s_D$, $Q \in \mathcal{L}(D, P)$, any subgradient function `df : ℝ → ℝ`, any
$v : X \to \mathbb{R}$, and any $\lambda : X \to \mathbb{R}$ positive on $\mathrm{supp}(p_X)$ with
$\sum_x p_X(x) \lambda(x) A[v](x, y, s) \le 1$ for all $y$,
$\sum_x p_X(x) \log(\lambda(x)) - s_D D - s_P \sum_{x, y} p_X(x) Q(y \mid x) g_{\partial f}(p_X(y),
v(y)) \le I(p_X, Q)$. -/
theorem rdpf_param_lower_bound_aux_with {d : X → X → ℝ} {f df : ℝ → ℝ} {p_X : PMF X}
    {D P s_D s_P : ℝ} (hsD : 0 ≤ s_D) {Q : DiscreteChannel X X}
    (hQ : Q ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D P) (v lam : X → ℝ)
    (hlam_pos : ∀ x, p_X x ≠ 0 → 0 < lam x)
    (hlam_le : ∀ y : X,
      ∑ x : X, (p_X x).toReal * lam x * rdpfTiltAWith d f df p_X s_D s_P v x y ≤ 1) :
    (∑ x : X, (p_X x).toReal * Real.log (lam x)) - s_D * D -
        s_P * (∑ x : X, ∑ y : X,
          (p_X x).toReal * (Q x y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y)) ≤
      channelMutualInfoNat p_X Q := by
  set q := channelOutputPMF p_X Q
  have hdQ : expectedDistortion p_X Q d ≤ D := (mem_rdpfFeasibleSet_iff.mp hQ).1
  have hpt (x y : X) :
      (p_X x).toReal * (Q x y).toReal -
          (p_X x).toReal * (q y).toReal * lam x * rdpfTiltAWith d f df p_X s_D s_P v x y ≤
        (p_X x).toReal * (Q x y).toReal * Real.log ((Q x y).toReal / (q y).toReal) -
          (p_X x).toReal * (Q x y).toReal * Real.log (lam x) +
          s_D * ((p_X x).toReal * (Q x y).toReal * d x y) +
          s_P * ((p_X x).toReal * (Q x y).toReal *
            fDivDualTiltWith f df (p_X y).toReal (v y)) := by
    by_cases hpx : p_X x = 0; · simp [hpx]
    by_cases hQxy : Q x y = 0
    · simp only [hQxy, ENNReal.toReal_zero, mul_zero, zero_mul, sub_zero, add_zero, zero_sub]
      have hnn : 0 ≤ (p_X x).toReal * (q y).toReal * lam x *
          rdpfTiltAWith d f df p_X s_D s_P v x y :=
        mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (hlam_pos x hpx).le) (rdpfTiltAWith_pos ..).le
      linarith
    · have hpx_pos := ENNReal.toReal_pos hpx (p_X.apply_ne_top x)
      have hQ_pos := ENNReal.toReal_pos hQxy ((Q x).apply_ne_top y)
      have hlam := hlam_pos x hpx
      have hq_ne : q y ≠ 0 := fun h0 ↦ by
        dsimp [q] at h0; rw [channelOutputPMF_apply_fintype, Finset.sum_eq_zero_iff] at h0
        exact mul_ne_zero hpx hQxy (h0 x (Finset.mem_univ x))
      have hq_pos := ENNReal.toReal_pos hq_ne (q.apply_ne_top y)
      have hA_pos := rdpfTiltAWith_pos d f df p_X s_D s_P v x y
      let r : ℝ := (q y).toReal * lam x * rdpfTiltAWith d f df p_X s_D s_P v x y / (Q x y).toReal
      have hr_pos : 0 < r := div_pos (mul_pos (mul_pos hq_pos hlam) hA_pos) hQ_pos
      have hlog_r : Real.log r = -Real.log ((Q x y).toReal / (q y).toReal) + Real.log (lam x) -
          s_D * d x y - s_P * fDivDualTiltWith f df (p_X y).toReal (v y) := by
        dsimp [r]
        rw [Real.log_div (mul_pos (mul_pos hq_pos hlam) hA_pos).ne' hQ_pos.ne',
          Real.log_mul (mul_pos hq_pos hlam).ne' hA_pos.ne',
          Real.log_mul hq_pos.ne' hlam.ne', Real.log_div hQ_pos.ne' hq_pos.ne',
          log_rdpfTiltAWith]
        ring
      have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr_pos)
        (mul_pos hpx_pos hQ_pos).le
      have hr_mul : (p_X x).toReal * (Q x y).toReal * (r - 1) =
          (p_X x).toReal * (q y).toReal * lam x * rdpfTiltAWith d f df p_X s_D s_P v x y -
            (p_X x).toReal * (Q x y).toReal := by dsimp [r]; field_simp [hQ_pos.ne']
      rw [hlog_r, hr_mul] at hmul; linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun y _ ↦ hpt x y
  have hrhs : (∑ x : X, ∑ y : X,
      ((p_X x).toReal * (Q x y).toReal * Real.log ((Q x y).toReal / (q y).toReal) -
        (p_X x).toReal * (Q x y).toReal * Real.log (lam x) +
        s_D * ((p_X x).toReal * (Q x y).toReal * d x y) +
        s_P * ((p_X x).toReal * (Q x y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y)))) =
      channelMutualInfoNat p_X Q - (∑ x : X, (p_X x).toReal * Real.log (lam x)) +
        s_D * expectedDistortion p_X Q d +
        s_P * (∑ x : X, ∑ y : X,
          (p_X x).toReal * (Q x y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y)) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ x : X, ∑ y : X, (p_X x).toReal * (Q x y).toReal * Real.log (lam x) =
        ∑ x : X, (p_X x).toReal * Real.log (lam x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h2 : ∑ y : X, (p_X x).toReal * (Q x y).toReal * Real.log (lam x) =
          (p_X x).toReal * (∑ y : X, (Q x y).toReal) * Real.log (lam x) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [h2, (Q x).sum_toReal_eq_one, mul_one]
    have h2 : ∑ x : X, ∑ y : X, s_D * ((p_X x).toReal * (Q x y).toReal * d x y) =
        s_D * expectedDistortion p_X Q d := by
      rw [expectedDistortion_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    have h3 : ∑ x : X, ∑ y : X,
        s_P * ((p_X x).toReal * (Q x y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y)) =
        s_P * ∑ x : X, ∑ y : X,
          (p_X x).toReal * (Q x y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    rw [← channelMutualInfoNat_def, h1, h2, h3]
  have hlhs : (∑ x : X, ∑ y : X, ((p_X x).toReal * (Q x y).toReal -
      (p_X x).toReal * (q y).toReal * lam x * rdpfTiltAWith d f df p_X s_D s_P v x y)) =
      1 - ∑ y : X, (q y).toReal *
        (∑ x : X, (p_X x).toReal * lam x * rdpfTiltAWith d f df p_X s_D s_P v x y) := by
    simp_rw [Finset.sum_sub_distrib]
    have h1 : ∑ x : X, ∑ y : X, (p_X x).toReal * (Q x y).toReal = 1 := by
      simp_rw [← Finset.mul_sum, (Q _).sum_toReal_eq_one, mul_one]; exact p_X.sum_toReal_eq_one
    have h2 : ∑ x : X, ∑ y : X,
        (p_X x).toReal * (q y).toReal * lam x * rdpfTiltAWith d f df p_X s_D s_P v x y =
        ∑ y : X, (q y).toReal *
          (∑ x : X, (p_X x).toReal * lam x * rdpfTiltAWith d f df p_X s_D s_P v x y) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h1, h2]
  have hq_lam : ∑ y : X, (q y).toReal *
      (∑ x : X, (p_X x).toReal * lam x * rdpfTiltAWith d f df p_X s_D s_P v x y) ≤ 1 :=
    calc ∑ y : X, (q y).toReal *
          (∑ x : X, (p_X x).toReal * lam x * rdpfTiltAWith d f df p_X s_D s_P v x y)
        ≤ ∑ y : X, (q y).toReal * 1 := Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hlam_le y) ENNReal.toReal_nonneg
      _ = 1 := by simp [q.sum_toReal_eq_one]
  rw [hlhs, hrhs] at hsum; linarith [mul_le_mul_of_nonneg_left hdQ hsD]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
/-- **Auxiliary parametric lower bound (`\label{lemma: RDP lowerbound}`)**: `deriv f`
specialization of `rdpf_param_lower_bound_aux_with`. -/
theorem rdpf_param_lower_bound_aux {d : X → X → ℝ} {f : ℝ → ℝ} {p_X : PMF X} {D P s_D s_P : ℝ}
    (hsD : 0 ≤ s_D) {Q : DiscreteChannel X X} (hQ : Q ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D P)
    (v lam : X → ℝ) (hlam_pos : ∀ x, p_X x ≠ 0 → 0 < lam x)
    (hlam_le : ∀ y : X, ∑ x : X, (p_X x).toReal * lam x * rdpfTiltA d f p_X s_D s_P v x y ≤ 1) :
    (∑ x : X, (p_X x).toReal * Real.log (lam x)) - s_D * D -
        s_P * (∑ x : X, ∑ y : X,
          (p_X x).toReal * (Q x y).toReal * fDivDualTilt f (p_X y).toReal (v y)) ≤
      channelMutualInfoNat p_X Q := by
  simpa only [rdpfTiltAWith_deriv, fDivDualTiltWith_deriv] using
    rdpf_param_lower_bound_aux_with (df := deriv f) hsD hQ v lam hlam_pos
      fun y ↦ by simpa only [rdpfTiltAWith_deriv] using hlam_le y

/-- **Subgradient Bregman-dual lower bound on `rdpfReal`**: eliminating the $Q$-dependence in
`rdpf_param_lower_bound_aux_with` via `IsConvexSubgradOn` around any positive vector
$v : X \to (0, \infty)$ lower-bounds `rdpfReal p_X d (pmfFDiv f) D P` (without requiring
differentiability of `f`). -/
theorem rdpfReal_param_lower_bound_of_bregman_with {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hdf : IsConvexSubgradOn f df (Set.Ioi 0))
    {d : X → X → ℝ} {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0) {D P s_D s_P : ℝ}
    (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P)
    (hne : (rdpfFeasibleSet p_X d (pmfFDiv f) D P).Nonempty)
    {v : X → ℝ} (hv : ∀ y, 0 < v y) {lam : X → ℝ} (hlam_pos : ∀ x, p_X x ≠ 0 → 0 < lam x)
    (hlam_le : ∀ y : X,
      ∑ x : X, (p_X x).toReal * lam x * rdpfTiltAWith d f df p_X s_D s_P v x y ≤ 1) :
    (∑ x : X, (p_X x).toReal * Real.log (lam x)) - s_D * D - s_P * P +
        s_P * (∑ y : X, (p_X y).toReal * df ((p_X y).toReal / v y)) ≤
      rdpfReal p_X d (pmfFDiv f) D P := by
  rw [le_rdpfReal_iff hne]; intro Q hQ
  have haux := rdpf_param_lower_bound_aux_with hsD hQ v lam hlam_pos hlam_le
  obtain ⟨_, hP0, hpQ⟩ := mem_rdpfFeasibleSet_iff.mp hQ
  have hdiv_fin : pmfFDiv f p_X (channelOutputPMF p_X Q) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hpQ
  have hpQ_real : pmfFDivReal f p_X (channelOutputPMF p_X Q) ≤ P := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpQ
    rwa [ENNReal.toReal_ofReal hP0, ← pmfFDivReal_def] at htr
  have hbreg := coordSum_add_dualTiltWith_le_pmfFDivReal hf hf1 hdf hp hdiv_fin hv
  have hsum_q : (∑ x : X, ∑ y : X,
      (p_X x).toReal * (Q x y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y)) =
      ∑ y : X, (channelOutputPMF p_X Q y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [toReal_channelOutputPMF_apply, Finset.sum_mul]
  have hid : fDivCoordSum f (fun y ↦ (p_X y).toReal) v +
      (∑ y : X, ((channelOutputPMF p_X Q y).toReal - v y) *
        fDivDualTiltWith f df (p_X y).toReal (v y)) =
      (∑ y : X, (p_X y).toReal * df ((p_X y).toReal / v y)) +
        ∑ y : X, (channelOutputPMF p_X Q y).toReal *
          fDivDualTiltWith f df (p_X y).toReal (v y) := by
    rw [fDivCoordSum_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [fDivDualTiltWith_def]; field_simp [(hv y).ne']; ring
  rw [hid] at hbreg; rw [hsum_q] at haux
  linarith [mul_le_mul_of_nonneg_left (hbreg.trans hpQ_real) hsP]

/-- **Uniform Bregman-dual lower bound on `rdpfReal`** (`deriv f` specialization). -/
theorem rdpfReal_param_lower_bound_of_bregman {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    {d : X → X → ℝ} {p_X : PMF X} (hp : ∀ x, p_X x ≠ 0) {D P s_D s_P : ℝ}
    (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P)
    (hne : (rdpfFeasibleSet p_X d (pmfFDiv f) D P).Nonempty)
    {v : X → ℝ} (hv : ∀ y, 0 < v y) {lam : X → ℝ} (hlam_pos : ∀ x, p_X x ≠ 0 → 0 < lam x)
    (hlam_le : ∀ y : X, ∑ x : X, (p_X x).toReal * lam x * rdpfTiltA d f p_X s_D s_P v x y ≤ 1) :
    (∑ x : X, (p_X x).toReal * Real.log (lam x)) - s_D * D - s_P * P +
        s_P * (∑ y : X, (p_X y).toReal * deriv f ((p_X y).toReal / v y)) ≤
      rdpfReal p_X d (pmfFDiv f) D P := by
  simpa only [rdpfTiltAWith_deriv] using
    rdpfReal_param_lower_bound_of_bregman_with hf hf1 (isConvexSubgradOn_deriv hf hdiff) hp hsD hsP
      hne hv hlam_pos fun y ↦ by simpa only [rdpfTiltAWith_deriv] using hlam_le y
end ParametricLowerBound

/-! ### 2. Stopping-Criterion Upper and Lower Bounds and General-RAM Counterexample -/

section StoppingBoundsDefs
variable {X : Type*} [Fintype X]

/-- Subgradient-parameterized auxiliary functional $\tilde{W}[u, v]$
(`\label{eq: W_tilde_main_text}`) associated with prior $u : \mathrm{PMF}\,X$, auxiliary vector
$v : X \to \mathbb{R}$, and subgradient selection `df`. -/
def ramWFunctionalWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : PMF X) (v : X → ℝ) : ℝ :=
  -(∑ x : X, (p_X x).toReal *
      Real.log (∑ y : X, (u y).toReal * rdpfTiltAWith d f df p_X s_D s_P v x y)) +
    s_P * (∑ y : X, (rdpfTiltedMarginalWith d f df p_X s_D s_P u v y).toReal *
      ((p_X y).toReal / v y) * df ((p_X y).toReal / v y)) +
    s_P * (∑ y : X, (rdpfTiltedMarginalWith d f df p_X s_D s_P u v y).toReal *
      (f ((p_X y).toReal / (rdpfTiltedMarginalWith d f df p_X s_D s_P u v y).toReal) -
        f ((p_X y).toReal / v y)))

/-- Definitional unfolding of `ramWFunctionalWith`. -/
theorem ramWFunctionalWith_def (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : PMF X) (v : X → ℝ) : ramWFunctionalWith d f df p_X s_D s_P u v =
      -(∑ x : X, (p_X x).toReal *
          Real.log (∑ y : X, (u y).toReal * rdpfTiltAWith d f df p_X s_D s_P v x y)) +
        s_P * (∑ y : X, (rdpfTiltedMarginalWith d f df p_X s_D s_P u v y).toReal *
          ((p_X y).toReal / v y) * df ((p_X y).toReal / v y)) +
        s_P * (∑ y : X, (rdpfTiltedMarginalWith d f df p_X s_D s_P u v y).toReal *
          (f ((p_X y).toReal / (rdpfTiltedMarginalWith d f df p_X s_D s_P u v y).toReal) -
            f ((p_X y).toReal / v y))) := by rfl

/-- Auxiliary functional $\tilde{W}[u, v]$ (`\label{eq: W_tilde_main_text}`) specialized to
`deriv f`. -/
def ramWFunctional (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : PMF X) (v : X → ℝ) : ℝ :=
  ramWFunctionalWith d f (deriv f) p_X s_D s_P u v

/-- `ramWFunctionalWith` with `deriv f` coincides with `ramWFunctional`. -/
@[simp, grind =] theorem ramWFunctionalWith_deriv (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P : ℝ) (u : PMF X) (v : X → ℝ) :
    ramWFunctionalWith d f (deriv f) p_X s_D s_P u v = ramWFunctional d f p_X s_D s_P u v := by rfl

/-- Definitional unfolding of `ramWFunctional`. -/
theorem ramWFunctional_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P : ℝ)
    (u : PMF X) (v : X → ℝ) : ramWFunctional d f p_X s_D s_P u v =
      -(∑ x : X, (p_X x).toReal *
          Real.log (∑ y : X, (u y).toReal * rdpfTiltA d f p_X s_D s_P v x y)) +
        s_P * (∑ y : X, (rdpfTiltedMarginal d f p_X s_D s_P u v y).toReal *
          ((p_X y).toReal / v y) * deriv f ((p_X y).toReal / v y)) +
        s_P * (∑ y : X, (rdpfTiltedMarginal d f p_X s_D s_P u v y).toReal *
          (f ((p_X y).toReal / (rdpfTiltedMarginal d f p_X s_D s_P u v y).toReal) -
            f ((p_X y).toReal / v y))) := by
  simp only [ramWFunctional, ramWFunctionalWith_def, rdpfTiltAWith_deriv,
    rdpfTiltedMarginalWith_deriv]

/-- Subgradient-parameterized stopping-criterion upper bound $R_U[u, v](D, P)$
(`\label{eq: Upperbound Approximation}`). -/
def ramRateUpperBoundWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P D P : ℝ)
    (u : PMF X) (v : X → ℝ) : ℝ :=
  -s_D * D - s_P * P + ramWFunctionalWith d f df p_X s_D s_P u v -
    ∑ y : X, (u y).toReal * rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v y *
      Real.log (rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v y)

/-- Definitional unfolding of `ramRateUpperBoundWith`. -/
theorem ramRateUpperBoundWith_def (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P D P : ℝ)
    (u : PMF X) (v : X → ℝ) : ramRateUpperBoundWith d f df p_X s_D s_P D P u v =
      -s_D * D - s_P * P + ramWFunctionalWith d f df p_X s_D s_P u v -
        ∑ y : X, (u y).toReal * rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v y *
          Real.log (rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v y) := by rfl

/-- Stopping-criterion upper bound $R_U[u, v](D, P)$ specialized to `deriv f`. -/
def ramRateUpperBound (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P D P : ℝ)
    (u : PMF X) (v : X → ℝ) : ℝ :=
  ramRateUpperBoundWith d f (deriv f) p_X s_D s_P D P u v

/-- `ramRateUpperBoundWith` with `deriv f` coincides with `ramRateUpperBound`. -/
@[simp, grind =] theorem ramRateUpperBoundWith_deriv (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P D P : ℝ) (u : PMF X) (v : X → ℝ) :
    ramRateUpperBoundWith d f (deriv f) p_X s_D s_P D P u v =
      ramRateUpperBound d f p_X s_D s_P D P u v := by rfl

/-- Definitional unfolding of `ramRateUpperBound`. -/
theorem ramRateUpperBound_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P D P : ℝ)
    (u : PMF X) (v : X → ℝ) : ramRateUpperBound d f p_X s_D s_P D P u v =
      -s_D * D - s_P * P + ramWFunctional d f p_X s_D s_P u v -
        ∑ y : X, (u y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y *
          Real.log (rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y) := by
  simp only [ramRateUpperBound, ramRateUpperBoundWith_def, ramWFunctionalWith_deriv,
    rdpfCoeffCWith_deriv]

/-- Subgradient-parameterized stopping-criterion lower bound $R_L[u, v](D, P)$
(`\label{eq: Lowerbound Approximation}`). -/
def ramRateLowerBoundWith (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P D P : ℝ)
    (u : PMF X) (v : X → ℝ) : ℝ :=
  -s_D * D - s_P * P + ramWFunctionalWith d f df p_X s_D s_P u v -
    Real.log (rdpfCoeffCMaxWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v)

/-- Definitional unfolding of `ramRateLowerBoundWith`. -/
theorem ramRateLowerBoundWith_def (d : X → X → ℝ) (f df : ℝ → ℝ) (p_X : PMF X) (s_D s_P D P : ℝ)
    (u : PMF X) (v : X → ℝ) : ramRateLowerBoundWith d f df p_X s_D s_P D P u v =
      -s_D * D - s_P * P + ramWFunctionalWith d f df p_X s_D s_P u v -
        Real.log (rdpfCoeffCMaxWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v) := by rfl

/-- Stopping-criterion lower bound $R_L[u, v](D, P)$ specialized to `deriv f`. -/
def ramRateLowerBound (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P D P : ℝ)
    (u : PMF X) (v : X → ℝ) : ℝ :=
  ramRateLowerBoundWith d f (deriv f) p_X s_D s_P D P u v

/-- `ramRateLowerBoundWith` with `deriv f` coincides with `ramRateLowerBound`. -/
@[simp, grind =] theorem ramRateLowerBoundWith_deriv (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X)
    (s_D s_P D P : ℝ) (u : PMF X) (v : X → ℝ) :
    ramRateLowerBoundWith d f (deriv f) p_X s_D s_P D P u v =
      ramRateLowerBound d f p_X s_D s_P D P u v := by rfl

/-- Definitional unfolding of `ramRateLowerBound`. -/
theorem ramRateLowerBound_def (d : X → X → ℝ) (f : ℝ → ℝ) (p_X : PMF X) (s_D s_P D P : ℝ)
    (u : PMF X) (v : X → ℝ) : ramRateLowerBound d f p_X s_D s_P D P u v =
      -s_D * D - s_P * P + ramWFunctional d f p_X s_D s_P u v -
        Real.log (rdpfCoeffCMax d f p_X s_D s_P (fun i ↦ (u i).toReal) v) := by
  rw [ramRateLowerBound, ramRateLowerBoundWith_def, ramWFunctionalWith_deriv,
    rdpfCoeffCMaxWith_deriv]

/-- Exact algebraic difference between `ramWFunctionalWith` and the subgradient Bregman-dual
functional: $\tilde{W}[u, v]$ exceeds the Bregman-valid dual value by
$s_P \cdot B_{f, \partial f}(\tilde{q}_Y \Vert v; p_X)$. -/
theorem ramWFunctionalWith_eq_bregman_add {f : ℝ → ℝ} (df : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (d : X → X → ℝ) {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    (s_D s_P : ℝ) {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    let qhat := rdpfTiltedMarginalWith d f df p_X s_D s_P u v
    ramWFunctionalWith d f df p_X s_D s_P u v =
      -(∑ x : X, (p_X x).toReal *
          Real.log (∑ y : X, (u y).toReal * rdpfTiltAWith d f df p_X s_D s_P v x y)) +
        s_P * (∑ y : X, (p_X y).toReal * df ((p_X y).toReal / v y)) +
        s_P * pmfFDivBregmanWith f df p_X qhat v := by
  intro qhat
  have hq_ne : ∀ y, qhat y ≠ 0 := fun y h0 ↦
    hu y ((rdpfTiltedMarginalWith_eq_zero_iff d f df p_X s_D s_P u v y).mp h0)
  have hfdiv := (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hq_ne).2
  have hdiff : (∑ y : X, (qhat y).toReal * ((p_X y).toReal / v y) *
          df ((p_X y).toReal / v y)) +
      (∑ y : X, (qhat y).toReal *
          (f ((p_X y).toReal / (qhat y).toReal) - f ((p_X y).toReal / v y))) =
      (∑ y : X, (p_X y).toReal * df ((p_X y).toReal / v y)) +
        pmfFDivBregmanWith f df p_X qhat v := by
    rw [pmfFDivBregmanWith_def, hfdiv, fDivCoordSum_def, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [fDivDualTiltWith_def]; field_simp [(hv y).ne']; ring
  rw [ramWFunctionalWith_def]; linear_combination s_P * hdiff

/-- Exact algebraic difference between `ramWFunctional` and the Bregman-dual functional (`deriv f`
specialization). -/
theorem ramWFunctional_eq_bregman_add {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (d : X → X → ℝ) {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    (s_D s_P : ℝ) {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    let qhat := rdpfTiltedMarginal d f p_X s_D s_P u v
    ramWFunctional d f p_X s_D s_P u v =
      -(∑ x : X, (p_X x).toReal *
          Real.log (∑ y : X, (u y).toReal * rdpfTiltA d f p_X s_D s_P v x y)) +
        s_P * (∑ y : X, (p_X y).toReal * deriv f ((p_X y).toReal / v y)) +
        s_P * pmfFDivBregman f p_X qhat v := by
  simpa only [ramWFunctionalWith_deriv, rdpfTiltedMarginalWith_deriv, rdpfTiltAWith_deriv,
    pmfFDivBregmanWith_deriv] using
    ramWFunctionalWith_eq_bregman_add (deriv f) hf hf1 d hp hu s_D s_P hv
end StoppingBoundsDefs

section StoppingBoundsTheorems
variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Exact mutual-information identity for `ramRateUpperBoundWith`** (without differentiability):
at $D = \mathbb{E}_{\tilde{Q}}[d]$ and $P = D_{f,\mathbb{R}}(p_X \Vert \tilde{q}_Y)$,
`channelMutualInfoNat p_X Q_hat = ramRateUpperBoundWith d f df p_X s_D s_P D P u v`. -/
theorem channelMutualInfoNat_eq_ramRateUpperBoundWith {f : ℝ → ℝ} (df : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (d : X → X → ℝ) {p_X u : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0) (s_D s_P : ℝ) {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    let Qhat := rdpfTiltedChannelWith d f df p_X s_D s_P u v
    let qhat := rdpfTiltedMarginalWith d f df p_X s_D s_P u v
    let D := expectedDistortion p_X Qhat d
    let P := pmfFDivReal f p_X qhat
    channelMutualInfoNat p_X Qhat = ramRateUpperBoundWith d f df p_X s_D s_P D P u v := by
  intro Qhat qhat D P
  have hq_ne : ∀ y, qhat y ≠ 0 := fun y h0 ↦
    hu y ((rdpfTiltedMarginalWith_eq_zero_iff d f df p_X s_D s_P u v y).mp h0)
  have hgold := channelKL_eq_channelMutualInfoENN_add_klDiv p_X Qhat u
  rw [← rdpfTiltedMarginalWith_def] at hgold
  have hkl_qu_ne : klDiv qhat.toMeasure u.toMeasure ≠ ⊤ :=
    klDiv_ne_top (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun y ↦ by
      rw [u.toMeasure_apply_singleton y (measurableSet_singleton y)]; exact hu y)
      Integrable.of_finite
  have hkl_qu_val : (klDiv qhat.toMeasure u.toMeasure).toReal =
      ∑ y : X, (u y).toReal * rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v y *
        Real.log (rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v y) := by
    rw [toReal_klDiv_of_measure_eq (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero
      fun y ↦ by rw [u.toMeasure_apply_singleton y (measurableSet_singleton y)]; exact hu y)
      (by simp), integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; simp only [smul_eq_mul]
    have hq_real : qhat.toMeasure.real {y} = (qhat y).toReal := by
      rw [Measure.real, qhat.toMeasure_apply_singleton y (measurableSet_singleton y)]
    have hu_real : u.toMeasure.real {y} = (u y).toReal := by
      rw [Measure.real, u.toMeasure_apply_singleton y (measurableSet_singleton y)]
    have hu_meas_ne : u.toMeasure {y} ≠ 0 := by
      rw [u.toMeasure_apply_singleton y (measurableSet_singleton y)]; exact hu y
    rw [Measure.llr_eq_log_real_div_real_singleton qhat.toMeasure u.toMeasure y hu_meas_ne
        (measure_ne_top u.toMeasure _), hq_real, hu_real,
      rdpfTiltedMarginalWith_div_eq_rdpfCoeffCWith d f df p_X s_D s_P v (hu y),
      rdpfTiltedMarginalWith_toReal_eq_mul_rdpfCoeffCWith]
  have hmi_sub : channelMutualInfoNat p_X Qhat =
      (channelKL p_X Qhat u).toReal - (klDiv qhat.toMeasure u.toMeasure).toReal := by
    have htr := congrArg ENNReal.toReal hgold
    rw [ENNReal.toReal_add (channelMutualInfoENN_ne_top p_X Qhat) hkl_qu_ne,
      toReal_channelMutualInfoENN] at htr
    linarith
  have hKL_Q := (channelKL_rdpfTiltedChannelWith_toReal d f df p_X s_D s_P u v).2
  have hfdiv := (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hq_ne).2
  have hcancel : (∑ y : X, (qhat y).toReal * ((p_X y).toReal / v y) *
          df ((p_X y).toReal / v y)) +
      (∑ y : X, (qhat y).toReal *
          (f ((p_X y).toReal / (qhat y).toReal) - f ((p_X y).toReal / v y))) - P =
      -(∑ y : X, (qhat y).toReal * fDivDualTiltWith f df (p_X y).toReal (v y)) := by
    dsimp [P]
    rw [hfdiv, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [fDivDualTiltWith_def]; field_simp [(hv y).ne']; ring
  rw [hmi_sub, hKL_Q, hkl_qu_val, ramRateUpperBoundWith_def, ramWFunctionalWith_def]
  linear_combination -(s_P * hcancel)

/-- **Exact mutual-information identity for `ramRateUpperBound`** (`deriv f` specialization). -/
theorem channelMutualInfoNat_eq_ramRateUpperBound {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (d : X → X → ℝ) {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    (s_D s_P : ℝ) {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    let Qhat := rdpfTiltedChannel d f p_X s_D s_P u v
    let qhat := rdpfTiltedMarginal d f p_X s_D s_P u v
    let D := expectedDistortion p_X Qhat d
    let P := pmfFDivReal f p_X qhat
    channelMutualInfoNat p_X Qhat = ramRateUpperBound d f p_X s_D s_P D P u v := by
  simpa only [rdpfTiltedChannelWith_deriv, rdpfTiltedMarginalWith_deriv,
    ramRateUpperBoundWith_deriv] using
    channelMutualInfoNat_eq_ramRateUpperBoundWith (deriv f) hf hf1 d hp hu s_D s_P hv

/-- **Unconditional stopping-criterion upper bound** for arbitrary `df`:
`rdpfReal p_X d (pmfFDiv f) D P ≤ ramRateUpperBoundWith d f df p_X s_D s_P D P u v`. -/
theorem rdpfReal_le_ramRateUpperBoundWith {f : ℝ → ℝ} (df : ℝ → ℝ)
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (d : X → X → ℝ) {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    (s_D s_P : ℝ) {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    let Qhat := rdpfTiltedChannelWith d f df p_X s_D s_P u v
    let qhat := rdpfTiltedMarginalWith d f df p_X s_D s_P u v
    let D := expectedDistortion p_X Qhat d
    let P := pmfFDivReal f p_X qhat
    Qhat ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D P ∧
      rdpfReal p_X d (pmfFDiv f) D P ≤ ramRateUpperBoundWith d f df p_X s_D s_P D P u v := by
  intro Qhat qhat D P
  have hq_ne : ∀ y, qhat y ≠ 0 := fun y h0 ↦
    hu y ((rdpfTiltedMarginalWith_eq_zero_iff d f df p_X s_D s_P u v y).mp h0)
  have hdiv_fin := (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hq_ne).1
  have hfeas : Qhat ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D P := by
    rw [mem_rdpfFeasibleSet_iff]; refine ⟨le_rfl, pmfFDivReal_nonneg .., ?_⟩
    dsimp [Qhat, P]; rw [← rdpfTiltedMarginalWith_def, pmfFDivReal_def,
      ENNReal.ofReal_toReal hdiv_fin]
  refine ⟨hfeas, ?_⟩
  rw [← channelMutualInfoNat_eq_ramRateUpperBoundWith df hf hf1 d hp hu s_D s_P hv]
  exact rdpfReal_le_of_mem hfeas

/-- **Unconditional stopping-criterion upper bound (`\label{eq: Upperbound Approximation}`)**:
`rdpfReal p_X d (pmfFDiv f) D P ≤ ramRateUpperBound d f p_X s_D s_P D P u v`. -/
theorem rdpfReal_le_ramRateUpperBound {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (d : X → X → ℝ) {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    (s_D s_P : ℝ) {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    let Qhat := rdpfTiltedChannel d f p_X s_D s_P u v
    let qhat := rdpfTiltedMarginal d f p_X s_D s_P u v
    let D := expectedDistortion p_X Qhat d
    let P := pmfFDivReal f p_X qhat
    Qhat ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D P ∧
      rdpfReal p_X d (pmfFDiv f) D P ≤ ramRateUpperBound d f p_X s_D s_P D P u v := by
  simpa only [rdpfTiltedChannelWith_deriv, rdpfTiltedMarginalWith_deriv,
    ramRateUpperBoundWith_deriv] using
    rdpfReal_le_ramRateUpperBoundWith (deriv f) hf hf1 d hp hu s_D s_P hv

/-- **Sharp universal subgradient RAM stopping-criterion lower bound** (without differentiability):
subtracting $s_P B_{f,\partial f}(\tilde{q}_Y \Vert v; p_X)$ from `ramRateLowerBoundWith` yields a
lower bound on `rdpfReal p_X d (pmfFDiv f) D P` valid for all convex `f`, any supporting
subgradient selection `df`, all $0 \le s_D, 0 \le s_P$, and all $v > 0$. -/
theorem ramRateLowerBoundWith_sub_bregman_le_rdpfReal {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hdf : IsConvexSubgradOn f df (Set.Ioi 0))
    (d : X → X → ℝ) {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P) {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    let Qhat := rdpfTiltedChannelWith d f df p_X s_D s_P u v
    let qhat := rdpfTiltedMarginalWith d f df p_X s_D s_P u v
    let D := expectedDistortion p_X Qhat d
    let P := pmfFDivReal f p_X qhat
    ramRateLowerBoundWith d f df p_X s_D s_P D P u v - s_P * pmfFDivBregmanWith f df p_X qhat v ≤
      rdpfReal p_X d (pmfFDiv f) D P := by
  intro Qhat qhat D P
  have hfeas := (rdpfReal_le_ramRateUpperBoundWith df hf hf1 d hp hu s_D s_P hv).1
  set cmax := rdpfCoeffCMaxWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v
  have hcmax_pos : 0 < cmax :=
    lt_of_lt_of_le zero_lt_one (one_le_rdpfCoeffCMaxWith d f df p_X s_D s_P u v)
  let Z (x : X) : ℝ := ∑ i : X, (u i).toReal * rdpfTiltAWith d f df p_X s_D s_P v x i
  have hZ_pos (x : X) : 0 < Z x := sum_pmf_mul_rdpfTiltAWith_pos d f df p_X s_D s_P u v x
  let lam (x : X) : ℝ := (cmax * Z x)⁻¹
  have hlam_pos (x : X) (_ : p_X x ≠ 0) : 0 < lam x := inv_pos.mpr (mul_pos hcmax_pos (hZ_pos x))
  have hlam_le (y : X) :
      ∑ x : X, (p_X x).toReal * lam x * rdpfTiltAWith d f df p_X s_D s_P v x y ≤ 1 := by
    have heq : ∑ x : X, (p_X x).toReal * lam x * rdpfTiltAWith d f df p_X s_D s_P v x y =
        rdpfCoeffCWith d f df p_X s_D s_P (fun i ↦ (u i).toReal) v y / cmax := by
      rw [rdpfCoeffCWith_def, Finset.sum_div]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [lam, Z]; field_simp [hcmax_pos.ne', (hZ_pos x).ne']
    rw [heq]; exact (div_le_one hcmax_pos).mpr (le_rdpfCoeffCMaxWith d f df p_X s_D s_P _ v y)
  have hbd := rdpfReal_param_lower_bound_of_bregman_with hf hf1 hdf hp hsD hsP ⟨Qhat, hfeas⟩ hv
    hlam_pos hlam_le
  have hlog_lam : ∑ x : X, (p_X x).toReal * Real.log (lam x) =
      -(∑ x : X, (p_X x).toReal * Real.log (Z x)) - Real.log cmax := by
    have hpt (x : X) : (p_X x).toReal * Real.log (lam x) =
        -(p_X x).toReal * Real.log (Z x) - (p_X x).toReal * Real.log cmax := by
      dsimp [lam]; rw [Real.log_inv, Real.log_mul hcmax_pos.ne' (hZ_pos x).ne']; ring
    simp_rw [hpt, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul,
      p_X.sum_toReal_eq_one, one_mul]
  rw [ramRateLowerBoundWith_def, ramWFunctionalWith_eq_bregman_add df hf hf1 d hp hu s_D s_P hv]
  rw [hlog_lam] at hbd; linarith

/-- **Sharp universal RAM stopping-criterion lower bound** (`deriv f` specialization). -/
theorem ramRateLowerBound_sub_bregman_le_rdpfReal {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P) {v : X → ℝ} (hv : ∀ y, 0 < v y) :
    let Qhat := rdpfTiltedChannel d f p_X s_D s_P u v
    let qhat := rdpfTiltedMarginal d f p_X s_D s_P u v
    let D := expectedDistortion p_X Qhat d
    let P := pmfFDivReal f p_X qhat
    ramRateLowerBound d f p_X s_D s_P D P u v - s_P * pmfFDivBregman f p_X qhat v ≤
      rdpfReal p_X d (pmfFDiv f) D P := by
  simpa only [ramRateLowerBoundWith_deriv, pmfFDivBregmanWith_deriv, rdpfTiltedChannelWith_deriv,
    rdpfTiltedMarginalWith_deriv] using
    ramRateLowerBoundWith_sub_bregman_le_rdpfReal hf hf1 (isConvexSubgradOn_deriv hf hdiff) d hp hu
      hsD hsP hv

/-- **Exact stopping-criterion rate bounds at any implicit fixed point (`v = q_hat`)**:
subgradient-generalized version without requiring differentiability. -/
theorem ramRateLowerBoundWith_le_rdpfReal_of_fixedPoint {f df : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (hdf : IsConvexSubgradOn f df (Set.Ioi 0))
    (d : X → X → ℝ) {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P) {q : PMF X}
    (hq_fp : q = rdpfTiltedMarginalWith d f df p_X s_D s_P u (fun y ↦ (q y).toReal)) :
    let v : X → ℝ := fun y ↦ (q y).toReal
    let Qhat := rdpfTiltedChannelWith d f df p_X s_D s_P u v
    let D := expectedDistortion p_X Qhat d
    let P := pmfFDivReal f p_X q
    ramRateLowerBoundWith d f df p_X s_D s_P D P u v ≤ rdpfReal p_X d (pmfFDiv f) D P ∧
      rdpfReal p_X d (pmfFDiv f) D P ≤ ramRateUpperBoundWith d f df p_X s_D s_P D P u v := by
  intro v Qhat D P
  have hq_ne : ∀ y, q y ≠ 0 := fun y h0 ↦
    hu y ((rdpfTiltedMarginalWith_eq_zero_iff d f df p_X s_D s_P u v y).mp (hq_fp ▸ h0))
  have hv_pos : ∀ y, 0 < v y := fun y ↦ ENNReal.toReal_pos (hq_ne y) (q.apply_ne_top y)
  have hlow := ramRateLowerBoundWith_sub_bregman_le_rdpfReal hf hf1 hdf d hp hu hsD hsP hv_pos
  have hup := (rdpfReal_le_ramRateUpperBoundWith df hf hf1 d hp hu s_D s_P hv_pos).2
  have hbreg0 : pmfFDivBregmanWith f df p_X q v = 0 := by
    rw [pmfFDivBregmanWith_def, (pmfFDivReal_eq_sum_of_forall_ne_zero hf hf1 hp hq_ne).2,
      fDivCoordSum_def]; dsimp [v]; simp
  dsimp only at hlow hup
  rw [← hq_fp] at hlow hup; rw [hbreg0, mul_zero, sub_zero] at hlow
  exact ⟨hlow, hup⟩

/-- **Exact stopping-criterion rate bounds at any implicit fixed point (`v = q_hat`)**:
when $v = \tilde{q}_Y[u, v]$, `ramRateLowerBound ≤ rdpfReal ≤ ramRateUpperBound` holds **exactly
as written** in `\label{eq: Lowerbound Approximation}` and
`\label{eq: Upperbound Approximation}`. -/
theorem ramRateLowerBound_le_rdpfReal_of_fixedPoint {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hdiff : DifferentiableOn ℝ f (Set.Ioi 0))
    (d : X → X → ℝ) {p_X u : PMF X} (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0)
    {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P) {q : PMF X}
    (hq_fp : q = rdpfTiltedMarginal d f p_X s_D s_P u (fun y ↦ (q y).toReal)) :
    let v : X → ℝ := fun y ↦ (q y).toReal
    let Qhat := rdpfTiltedChannel d f p_X s_D s_P u v
    let D := expectedDistortion p_X Qhat d
    let P := pmfFDivReal f p_X q
    ramRateLowerBound d f p_X s_D s_P D P u v ≤ rdpfReal p_X d (pmfFDiv f) D P ∧
      rdpfReal p_X d (pmfFDiv f) D P ≤ ramRateUpperBound d f p_X s_D s_P D P u v := by
  simpa only [ramRateLowerBoundWith_deriv, ramRateUpperBoundWith_deriv,
    rdpfTiltedChannelWith_deriv] using
    ramRateLowerBoundWith_le_rdpfReal_of_fixedPoint hf hf1 (isConvexSubgradOn_deriv hf hdiff)
      d hp hu hsD hsP (by simpa only [rdpfTiltedMarginalWith_deriv] using hq_fp)

/-- **Exact OAM / NAM stopping-criterion rate bounds**: at every OAM iterate
`(oamNextChannel ... u, oamNextMarginal ... u)`, both `ramRateLowerBound` and `ramRateUpperBound`
bracket `rdpfReal p_X d (pmfFDiv f) D P` with stopping gap
`R_U - R_L = log c_max - ∑_y u(y) c(y) log c(y)`. -/
theorem oam_rate_bounds {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (hdiff : DifferentiableOn ℝ f (Set.Ioi 0)) (d : X → X → ℝ) {p_X u : PMF X}
    (hp : ∀ x, p_X x ≠ 0) (hu : ∀ y, u y ≠ 0) {s_D s_P : ℝ} (hsD : 0 ≤ s_D) (hsP : 0 ≤ s_P) :
    let q := oamNextMarginal d f p_X s_D s_P u
    let v : X → ℝ := fun y ↦ (q y).toReal
    let Q := oamNextChannel d f p_X s_D s_P u
    let D := expectedDistortion p_X Q d
    let P := pmfFDivReal f p_X q
    ramRateLowerBound d f p_X s_D s_P D P u v ≤ rdpfReal p_X d (pmfFDiv f) D P ∧
      rdpfReal p_X d (pmfFDiv f) D P ≤ ramRateUpperBound d f p_X s_D s_P D P u v ∧
      ramRateUpperBound d f p_X s_D s_P D P u v - ramRateLowerBound d f p_X s_D s_P D P u v =
        Real.log (rdpfCoeffCMax d f p_X s_D s_P (fun i ↦ (u i).toReal) v) -
          ∑ y : X, (u y).toReal * rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y *
            Real.log (rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) v y) := by
  intro q v Q D P
  have hfp := (oamNextMarginal_spec hf hf1 hdiff d (s_D := s_D) hsP hp hu).1
  obtain ⟨hlow, hup⟩ := ramRateLowerBound_le_rdpfReal_of_fixedPoint hf hf1 hdiff d hp hu hsD hsP hfp
  have hQ_eq : Q = rdpfTiltedChannel d f p_X s_D s_P u v := oamNextChannel_def ..
  refine ⟨by dsimp only [D, P]; rw [hQ_eq]; exact hlow,
    by dsimp only [D, P]; rw [hQ_eq]; exact hup, ?_⟩
  rw [ramRateUpperBound_def, ramRateLowerBound_def]; ring
end StoppingBoundsTheorems

/-! ### 3. General-RAM `R_L` Counterexample (`main.tex` eq. (19)) -/

section StoppingBoundsCounterexample

private lemma bool_pmf_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∑ x : Bool, (if x then ENNReal.ofReal a else ENNReal.ofReal b) = 1 := by
  rw [Fintype.sum_bool]; simp only [↓reduceIte, Bool.false_eq_true]
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

/-- **Counterexample (`main.tex` `\label{th: UpperAndLowerboundToRate}`, eq. (19))**:
when $v \neq \tilde{q}_Y[u, v]$ in general RAM, `ramRateLowerBound` can strictly exceed
`rdpfReal p_X d (pmfFDiv f) D P` even under all standing hypotheses ($d \ge 0$ and strictly
positive $v \in \mathrm{PMF}\,\mathrm{Bool}$). On `Bool` with $f(t) = (t - 1)^2$, Hamming
distortion, $p_X = (2/5, 3/5)$, $v = (1/5, 4/5)$, $u = (364/425, 61/425)$, $s_D = \log 2$, and
$s_P = \frac{16}{55} \log \frac{122}{91}$, we have $\tilde{q}_Y[u, v] = u$ (so $c[u, v] \equiv 1$
and $R_L = R_U = I(p_X, \tilde{Q}) > 0$), while $D = \frac{214}{425} \ge \frac{12}{25} =
\mathbb{E}_{p_X \otimes p_X}[d]$ forces $R(D, P) = 0 < R_L$. -/
theorem not_always_ramRateLowerBound_le_rdpfReal :
    ∃ (f : ℝ → ℝ) (d : Bool → Bool → ℝ) (p_X u v : PMF Bool) (s_D s_P : ℝ),
      ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧ DifferentiableOn ℝ f (Set.Ioi 0) ∧
      (∀ x y, 0 ≤ d x y) ∧
      (∀ x, p_X x ≠ 0) ∧ (∀ y, u y ≠ 0) ∧ (∀ y, v y ≠ 0) ∧ 0 ≤ s_D ∧ 0 ≤ s_P ∧
      let vr : Bool → ℝ := fun y ↦ (v y).toReal
      let Qhat := rdpfTiltedChannel d f p_X s_D s_P u vr
      let qhat := rdpfTiltedMarginal d f p_X s_D s_P u vr
      let D := expectedDistortion p_X Qhat d
      let P := pmfFDivReal f p_X qhat
      rdpfReal p_X d (pmfFDiv f) D P < ramRateLowerBound d f p_X s_D s_P D P u vr := by
  let f : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
  let d : Bool → Bool → ℝ := fun x y ↦ if x = y then 0 else 1
  let p_X : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal (2 / 5) else ENNReal.ofReal (3 / 5))
    (bool_pmf_sum (by norm_num) (by norm_num) (by norm_num))
  let u : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal (364 / 425) else ENNReal.ofReal (61 / 425))
    (bool_pmf_sum (by norm_num) (by norm_num) (by norm_num))
  let v : PMF Bool := PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal (1 / 5) else ENNReal.ofReal (4 / 5))
    (bool_pmf_sum (by norm_num) (by norm_num) (by norm_num))
  let vr : Bool → ℝ := fun b ↦ (v b).toReal
  let s_D : ℝ := Real.log 2
  let s_P : ℝ := (16 / 55 : ℝ) * Real.log (122 / 91)
  have hf_cvx : ConvexOn ℝ (Set.Ioi 0) f :=
    ((Even.convexOn_pow (by decide : Even 2)).comp_affineMap
      (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1)).subset (subset_univ _) (convex_Ioi 0)
  have hf1 : f 1 = 0 := by simp [f]
  have hf_diff : DifferentiableOn ℝ f (Set.Ioi 0) :=
    ((differentiable_id.sub (differentiable_const 1)).pow 2).differentiableOn
  have hd_nn : ∀ x y, 0 ≤ d x y := fun x y ↦ by dsimp [d]; split_ifs <;> norm_num
  have hpT : (p_X true).toReal = 2 / 5 := by simp [p_X]; norm_num
  have hpF : (p_X false).toReal = 3 / 5 := by simp [p_X]; norm_num
  have huT : (u true).toReal = 364 / 425 := by simp [u]; norm_num
  have huF : (u false).toReal = 61 / 425 := by simp [u]; norm_num
  have hvT : vr true = 1 / 5 := by dsimp [vr]; simp [v]
  have hvF : vr false = 4 / 5 := by dsimp [vr]; simp [v]; norm_num
  have hp_ne : ∀ x, p_X x ≠ 0 := by rintro (_ | _) <;> simp [p_X]
  have hu_ne : ∀ y, u y ≠ 0 := by rintro (_ | _) <;> simp [u]
  have hv_ne : ∀ y, v y ≠ 0 := by rintro (_ | _) <;> simp [v]
  have hv_pos : ∀ y, 0 < vr y := fun y ↦ ENNReal.toReal_pos (hv_ne y) (v.apply_ne_top y)
  have hsD : 0 ≤ s_D := Real.log_nonneg (by norm_num)
  have hsP : 0 ≤ s_P := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hderiv_f (t : ℝ) : deriv f t = 2 * (t - 1) := by
    have hd : HasDerivAt f (2 * (t - 1) ^ 1 * 1) t := ((hasDerivAt_id t).sub_const 1).pow 2
    simpa using hd.deriv
  have hgT : fDivDualTilt f (p_X true).toReal (vr true) = -3 := by
    rw [fDivDualTilt_def, hpT, hvT, hderiv_f]; dsimp [f]; norm_num
  have hgF : fDivDualTilt f (p_X false).toReal (vr false) = 7 / 16 := by
    rw [fDivDualTilt_def, hpF, hvF, hderiv_f]; dsimp [f]; norm_num
  have hexp_sD : Real.exp (-s_D) = 1 / 2 := by
    dsimp [s_D]; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  set eT := Real.exp (-s_P * (-3)); set eF := Real.exp (-s_P * (7 / 16))
  have heF_pos : 0 < eF := Real.exp_pos _
  have heT_eq : eT = (122 / 91 : ℝ) * eF := by
    refine (div_eq_iff heF_pos.ne').mp ?_
    dsimp [eT, eF]; rw [← Real.exp_sub, show -s_P * (-3) - -s_P * (7 / 16) =
      (55 / 16 : ℝ) * s_P by ring]
    dsimp [s_P]; rw [show (55 / 16 : ℝ) * ((16 / 55 : ℝ) * Real.log (122 / 91)) =
      Real.log (122 / 91) by ring, Real.exp_log (by norm_num)]
  have hA_TT : rdpfTiltA d f p_X s_D s_P vr true true = eT := by
    rw [rdpfTiltA_def, hgT]; simp [d, eT]
  have hA_TF : rdpfTiltA d f p_X s_D s_P vr true false = (1 / 2 : ℝ) * eF := by
    rw [rdpfTiltA_def, hgF]; simp only [d, Bool.true_eq_false, ↓reduceIte, mul_one]
    rw [sub_eq_add_neg, Real.exp_add, hexp_sD, ← neg_mul]
  have hA_FT : rdpfTiltA d f p_X s_D s_P vr false true = (1 / 2 : ℝ) * eT := by
    rw [rdpfTiltA_def, hgT]; simp only [d, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [sub_eq_add_neg, Real.exp_add, hexp_sD, ← neg_mul]
  have hA_FF : rdpfTiltA d f p_X s_D s_P vr false false = eF := by
    rw [rdpfTiltA_def, hgF]; simp [d, eF]
  let Qhat := rdpfTiltedChannel d f p_X s_D s_P u vr
  let qhat := rdpfTiltedMarginal d f p_X s_D s_P u vr
  have hQ_TT : (Qhat true true).toReal = 16 / 17 := by
    dsimp [Qhat]; rw [rdpfTiltedChannel_toReal, Fintype.sum_bool, hA_TT, hA_TF, huT, huF, heT_eq]
    field_simp [heF_pos.ne']; ring
  have hQ_TF : (Qhat true false).toReal = 1 / 17 := by
    dsimp [Qhat]; rw [rdpfTiltedChannel_toReal, Fintype.sum_bool, hA_TT, hA_TF, huT, huF, heT_eq]
    field_simp [heF_pos.ne']; ring
  have hQ_FT : (Qhat false true).toReal = 4 / 5 := by
    dsimp [Qhat]; rw [rdpfTiltedChannel_toReal, Fintype.sum_bool, hA_FT, hA_FF, huT, huF, heT_eq]
    field_simp [heF_pos.ne']; ring
  have hQ_FF : (Qhat false false).toReal = 1 / 5 := by
    dsimp [Qhat]; rw [rdpfTiltedChannel_toReal, Fintype.sum_bool, hA_FT, hA_FF, huT, huF, heT_eq]
    field_simp [heF_pos.ne']; ring
  have hq_eq_u : qhat = u := by
    ext y; refine (ENNReal.toReal_eq_toReal_iff' (qhat.apply_ne_top y) (u.apply_ne_top y)).mp ?_
    dsimp [qhat]; rw [rdpfTiltedMarginal_def, toReal_channelOutputPMF_apply, Fintype.sum_bool]
    cases y
    · change (p_X true).toReal * (Qhat true false).toReal +
        (p_X false).toReal * (Qhat false false).toReal = (u false).toReal
      rw [hpT, hpF, hQ_TF, hQ_FF, huF]; norm_num
    · change (p_X true).toReal * (Qhat true true).toReal +
        (p_X false).toReal * (Qhat false true).toReal = (u true).toReal
      rw [hpT, hpF, hQ_TT, hQ_FT, huT]; norm_num
  have hc_one (y : Bool) : rdpfCoeffC d f p_X s_D s_P (fun i ↦ (u i).toReal) vr y = 1 := by
    have hdiv := rdpfTiltedMarginal_div_eq_rdpfCoeffC d f p_X s_D s_P vr (hu_ne y)
    change (qhat y).toReal / (u y).toReal = _ at hdiv
    rw [hq_eq_u, div_self (ENNReal.toReal_pos (hu_ne y) (u.apply_ne_top y)).ne'] at hdiv
    exact hdiv.symm
  have hcmax_one : rdpfCoeffCMax d f p_X s_D s_P (fun i ↦ (u i).toReal) vr = 1 :=
    le_antisymm ((rdpfCoeffCMax_le_iff ..).mpr fun y ↦ (hc_one y).le)
      (one_le_rdpfCoeffCMax d f p_X s_D s_P u vr)
  let D := expectedDistortion p_X Qhat d
  let P := pmfFDivReal f p_X qhat
  have hRL_eq_MI : ramRateLowerBound d f p_X s_D s_P D P u vr = channelMutualInfoNat p_X Qhat := by
    rw [channelMutualInfoNat_eq_ramRateUpperBound hf_cvx hf1 d hp_ne hu_ne s_D s_P hv_pos,
      ramRateUpperBound_def, ramRateLowerBound_def, hcmax_one, Real.log_one]
    simp [hc_one, D, P, Qhat, qhat]
  have hMI_pos : 0 < channelMutualInfoNat p_X Qhat := by
    by_contra hle; push Not at hle
    have hmi0 : channelMutualInfoENN p_X Qhat = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp
        (by rw [toReal_channelMutualInfoENN]
            exact le_antisymm hle (channelMutualInfoNat_nonneg p_X Qhat))).resolve_right
        (channelMutualInfoENN_ne_top p_X Qhat)
    have hkl0 :
        klDiv (channelJointPMF p_X Qhat).toMeasure (p_X.toMeasure.prod qhat.toMeasure) = 0 := by
      have h1 := channelMutualInfoENN_eq_channelKL_outputPMF p_X Qhat
      rw [channelKL_def, ← rdpfTiltedMarginal_def] at h1
      exact h1.symm.trans hmi0
    have hmeas_eq := (klDiv_eq_zero_iff (μ := (channelJointPMF p_X Qhat).toMeasure)
      (ν := p_X.toMeasure.prod qhat.toMeasure)).mp hkl0
    have hsing := congrArg (fun m ↦ (m {(true, true)}).toReal) hmeas_eq
    have hL : ((channelJointPMF p_X Qhat).toMeasure {(true, true)}).toReal =
        (p_X true).toReal * (Qhat true true).toReal := by
      rw [(channelJointPMF p_X Qhat).toMeasure_apply_singleton _ (measurableSet_singleton _),
        channelJointPMF_apply, ENNReal.toReal_mul]
    have hR : ((p_X.toMeasure.prod qhat.toMeasure) {(true, true)}).toReal =
        (p_X true).toReal * (qhat true).toReal := by
      rw [← Set.singleton_prod_singleton, Measure.prod_prod,
        p_X.toMeasure_apply_singleton _ (measurableSet_singleton _),
        qhat.toMeasure_apply_singleton _ (measurableSet_singleton _), ENNReal.toReal_mul]
    rw [hL, hR, hq_eq_u, hpT, hQ_TT, huT] at hsing; norm_num at hsing
  have hD_val : D = 214 / 425 := by
    dsimp [D]; rw [expectedDistortion_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [d, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, mul_zero, mul_one]
    rw [hpT, hpF, hQ_TF, hQ_FT]; norm_num
  let Qind : DiscreteChannel Bool Bool := fun _ ↦ p_X
  have hQind_marg : channelOutputPMF p_X Qind = p_X := by
    ext y; rw [channelOutputPMF_apply_fintype]; simp_rw [Qind, ← Finset.sum_mul]
    rw [(tsum_fintype fun x ↦ p_X x).symm.trans p_X.tsum_coe, one_mul]
  have hQind_dist : expectedDistortion p_X Qind d = 12 / 25 := by
    rw [expectedDistortion_def, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [d, Qind, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, mul_zero, mul_one]
    rw [hpT, hpF]; norm_num
  have hQind_feas : Qind ∈ rdpfFeasibleSet p_X d (pmfFDiv f) D P := by
    rw [mem_rdpfFeasibleSet_iff, hQind_dist, hD_val, hQind_marg, pmfFDiv_self hf1]
    exact ⟨by norm_num, pmfFDivReal_nonneg .., bot_le⟩
  have hQind_MI : channelMutualInfoNat p_X Qind = 0 := by
    rw [channelMutualInfoNat_def, hQind_marg]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    dsimp [Qind]; rw [div_self (ENNReal.toReal_pos (hp_ne y) (p_X.apply_ne_top y)).ne',
      Real.log_one, mul_zero]
  have hrdpf_le0 : rdpfReal p_X d (pmfFDiv f) D P ≤ 0 := by
    simpa [hQind_MI] using rdpfReal_le_of_mem hQind_feas
  exact ⟨f, d, p_X, u, v, s_D, s_P, hf_cvx, hf1, hf_diff, hd_nn, hp_ne, hu_ne, hv_ne, hsD, hsP,
    by dsimp only; rw [hRL_eq_MI]; linarith⟩
end StoppingBoundsCounterexample

end Papers.arxiv_2408_15015
end
