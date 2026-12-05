module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Övgü Gürel Yılmaz, Sofiya Ostrovska, Mehmet
   Turan, "The impact of the limit $q$-Durrmeyer operator on continuous functions",
   arXiv:2401.01109, https://arxiv.org/abs/2401.01109. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Polynomial
public import Papers.arxiv_2401_01109.AsymptoticTools
public import Papers.arxiv_2401_01109.Continuation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Growth Estimates and Right-Differentiability Refinements for the Limit $q$-Durrmeyer Operator

This module formalizes the entire-function maximum-modulus growth estimates, moment and polynomial
preservation properties, and right-hand origin differentiability refinements for Gupta's limit
$q$-Durrmeyer operator $D_{\infty, q}$ ($q \in (0, 1)$) on $C([0, 1], \mathbb{C})$ in Lean with
standard axioms:

1. **Divided-difference decay and radius-of-analyticity growth estimates**: geometric decay
   $\lVert g[1; q; \dots; q^k] \rVert \le C q^{\lambda k}$ when the generating series $\rho$ is
   analytic on a neighborhood of $\Delta_R$ ($R > 1$), the refined maximum-modulus estimate
   $M(r; D_{\infty, q} f) = o((-r; q)_\infty / r^\lambda)$ for $\lambda < (\ln R) / \ln(1 / q)$,
   and the unconditional improvement $M(r; D_{\infty, q} f) = o((-r; q)_\infty)$ for every
   $f \in C([0, 1], \mathbb{C})$.
2. **Decay along geometric nodes $q^j$**: analyticity of $\rho$ on $\{z : |z| < q^{-1 - \alpha}\}$
   and growth $M(r; D_{\infty, q} f) = o(r^{-\lambda} (-r; q)_\infty)$ for $\lambda < 1 + \alpha$
   under $f(q^j) = O(q^{\alpha j})$ ($\alpha > 0$), as well as for all $\lambda \ge 0$ when
   $f(q^j) = o(q^{\alpha j})$ for every $\alpha > 0$.
3. **Explicit moments and degree-preserving polynomial action**: exact evaluations
   $(D_{\infty, q} c)(z) = c$ and $(D_{\infty, q} x)(z) = q z + (1 - q)$, and the theorem that
   $D_{\infty, q}$ maps every complex polynomial $P$ on $[0, 1]$ to a complex polynomial $Q$ on
   $\mathbb{C}$ of exact degree $\deg Q = \deg P$.
4. **Right-hand differentiability and analyticity at the origin**: the growth bound
   $M(r; D_{\infty, q} f) = o(r^{-\lambda} (-r; q)_\infty)$ for $\lambda < 1 + m$ whenever $f$ is
   $m$ times differentiable at $0$ from the right, and for all $\lambda > 0$ when $f$ is infinitely
   right-differentiable or real/complex analytic at $0$.
5. **Concrete witnesses**: non-degenerate flat-at-$0$ ($e^{-1/x}$) and analytic ($x^2$)
   continuous functions at $q = 1 / 2$ jointly inhabiting the hypotheses and conclusions of the
   main theorems and corollaries.

## Main declarations

* `Papers.arxiv_2401_01109.exists_norm_qDividedDiff_auxGenFun_le`: geometric decay of
  `qDividedDiff q (auxGenFun q f) k` when `rhoSeries q f` is analytic on `closedDisc R` (`1 < R`).
* `Papers.arxiv_2401_01109.isLittleO_maxModulus_of_analyticOnNhd_rhoSeries`,
  `Papers.arxiv_2401_01109.isLittleO_maxModulus_rpow_neg_of_analyticOnNhd_rhoSeries`: maximum
  modulus growth `M(r; D_{∞,q} f) = o((-r; q)_∞ / r ^ lam)` for `lam < log R / log (1 / q)`.
* `Papers.arxiv_2401_01109.isLittleO_maxModulus_limitQDurrmeyer`: unconditional little-$o$ bound
  `M(r; D_{∞,q} f) = o((-r; q)_∞)` for every `f ∈ C([0, 1], ℂ)`.
* `Papers.arxiv_2401_01109.analyticOnNhd_rhoSeries_ball_of_isBigO_qPow`,
  `Papers.arxiv_2401_01109.isLittleO_maxModulus_of_isBigO_qPow`,
  `Papers.arxiv_2401_01109.isLittleO_maxModulus_of_forall_isLittleO_qPow`: analyticity radius and
  growth refinements from geometric-node decay at `q ^ j`.
* `Papers.arxiv_2401_01109.limitQDurrmeyer_const`,
  `Papers.arxiv_2401_01109.limitQDurrmeyer_id`,
  `Papers.arxiv_2401_01109.exists_polynomial_limitQDurrmeyer_of_polynomial`: moment evaluations
  and exact degree preservation on polynomials.
* `Papers.arxiv_2401_01109.isLittleO_maxModulus_of_isRightDifferentiableAtZero`,
  `Papers.arxiv_2401_01109.isLittleO_maxModulus_of_forall_isRightDifferentiableAtZero`,
  `Papers.arxiv_2401_01109.isLittleO_maxModulus_of_analyticAt_zero_real`,
  `Papers.arxiv_2401_01109.isLittleO_maxModulus_of_analyticAt_zero_complex`: growth refinements
  from right-hand differentiability and analyticity at `0`.
* `Papers.arxiv_2401_01109.exists_flat_witness_forall_isLittleO_qPow_one_half`,
  `Papers.arxiv_2401_01109.exists_analytic_witness_growth_estimates_one_half`: concrete
  non-degenerate witnesses at `q = 1 / 2`.

## Source correspondence

Corresponds to `arXiv:2401.01109` (`main.tex`):
* Lemma 3.2 (`\label{growdivi}`, lines 251–292): `exists_norm_qDividedDiff_auxGenFun_le`.
* Theorem 2.4 (`\label{estimate}`, lines 157–163, 354–383):
  `isLittleO_maxModulus_of_analyticOnNhd_rhoSeries`,
  `isLittleO_maxModulus_rpow_neg_of_analyticOnNhd_rhoSeries`.
* Corollary 2.5 (`\label{cor1}`, lines 166–171): `isLittleO_maxModulus_limitQDurrmeyer`.
* Corollary 2.6 (`\label{coroestinf}`, lines 173–180):
  `analyticOnNhd_rhoSeries_ball_of_isBigO_qPow`, `isLittleO_maxModulus_of_isBigO_qPow`.
* Corollary 2.7 (`\label{cor3}`, lines 181–183): `isLittleO_maxModulus_of_forall_isLittleO_qPow`.
* Gupta [9, Remark 3] (`main.tex` line 428): `limitQDurrmeyer_const`, `limitQDurrmeyer_id`,
  `exists_polynomial_limitQDurrmeyer_of_polynomial`.
* Theorem 2.9 (`\label{teoestinf1}`, lines 195–201, 423–437):
  `isLittleO_maxModulus_of_isRightDifferentiableAtZero`.
* Corollary 2.10 (`main.tex` lines 203–206):
  `isLittleO_maxModulus_of_forall_isRightDifferentiableAtZero`,
  `isLittleO_maxModulus_of_analyticAt_zero_real`,
  `isLittleO_maxModulus_of_analyticAt_zero_complex`.
-/

@[expose] public section

namespace Papers.arxiv_2401_01109

open scoped Topology

/-! ### 1. Divided-difference decay and radius-of-analyticity growth estimates -/

/-- If `rhoSeries q f` (`0 < q < 1`) extends analytically to a neighborhood of `closedDisc R` with
`1 < R`, then for every `lam < log R / log (1 / q)` there exists `C > 0` such that
`‖qDividedDiff q (auxGenFun q f) k‖ ≤ C * q ^ (lam * k)` for all `k : ℕ`. -/
theorem exists_norm_qDividedDiff_auxGenFun_le {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {R : ℝ} (hR : 1 < R)
    (hρ : AnalyticOnNhd ℂ (rhoSeries q f) (closedDisc R)) {lam : ℝ}
    (hlam : lam < Real.log R / Real.log (1 / q)) :
    ∃ C > (0 : ℝ), ∀ k : ℕ,
      ‖qDividedDiff q (auxGenFun q f) k‖ ≤ C * q ^ (lam * (k : ℝ)) := by
  have hg : AnalyticOnNhd ℂ (auxGenFun q f) (Metric.closedBall 0 R) := by
    rw [← closedDisc_def]
    exact analyticOnNhd_auxGenFun_of_rhoSeries hq₀ hq₁ f hρ
  have hnode : qNode q = fun j : ℕ ↦ (q : ℂ) ^ j := funext (qNode_def q)
  simpa only [qDividedDiff_def, hnode] using
    exists_norm_dividedDiff_qPow_le hq₀ hq₁ hR hg hlam

private lemma maxModulus_limitQDurrmeyer_le_of_qDividedDiff_bound {q : ℝ} (hq₀ : 0 < q)
    (hq₁ : q < 1) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {C : ℝ} (hC : 0 ≤ C) (μ : ℝ)
    (hbound : ∀ k : ℕ, ‖qDividedDiff q (auxGenFun q f) k‖ ≤ C * q ^ (μ * (k : ℝ)))
    {r : ℝ} (hr : 0 ≤ r) :
    maxModulus r (limitQDurrmeyer q f) ≤
      C * TauCeti.qPochhammerInf (-(q ^ μ * r)) q := by
  have hq_real : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq₀.le]
    exact hq₁
  have hqμ_nn : 0 ≤ q ^ μ := (Real.rpow_pos_of_pos hq₀ μ).le
  have heuler : HasSum
      (fun k : ℕ ↦ q ^ k.choose 2 * (q ^ μ * r) ^ k / TauCeti.qPochhammer q q k)
      (TauCeti.qPochhammerInf (-(q ^ μ * r)) q) := by
    refine (QCalculus.hasSum_euler_qPochhammerInf hq_real (-(q ^ μ * r))).congr_fun fun k ↦ ?_
    rw [neg_pow (q ^ μ * r) k]
    have h1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    exact (calc (-1 : ℝ) ^ k * q ^ k.choose 2 * ((-1 : ℝ) ^ k * (q ^ μ * r) ^ k) /
            TauCeti.qPochhammer q q k
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (q ^ k.choose 2 * (q ^ μ * r) ^ k) /
            TauCeti.qPochhammer q q k := by ring
      _ = q ^ k.choose 2 * (q ^ μ * r) ^ k / TauCeti.qPochhammer q q k := by
          rw [h1, one_mul]).symm
  have hmaj : Summable fun k : ℕ ↦
      C * (q ^ k.choose 2 * (q ^ μ * r) ^ k / TauCeti.qPochhammer q q k) :=
    heuler.summable.mul_left C
  have hcont : ContinuousOn (limitQDurrmeyer q f) (closedDisc r) :=
    (differentiable_limitQDurrmeyer hq₀ hq₁ f).continuous.continuousOn
  rw [maxModulus_le_iff hr hcont]
  intro z hz
  rw [mem_closedDisc] at hz
  rw [limitQDurrmeyer_eq_tsum_dividedDiff hq₀ hq₁ f z]
  have hterm_le : ∀ k : ℕ,
      ‖(-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) *
          qDividedDiff q (auxGenFun q f) k * z ^ k‖ ≤
        C * (q ^ k.choose 2 * (q ^ μ * r) ^ k / TauCeti.qPochhammer q q k) := fun k ↦ by
    have hden_pos : 0 < TauCeti.qPochhammer q q k := TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le k
    have hden_le : TauCeti.qPochhammer q q k ≤ 1 := qPochhammer_self_le_one hq₀ hq₁ k
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le, norm_pow, ← Nat.choose_two_right k]
    have h1 : q ^ k.choose 2 * ‖qDividedDiff q (auxGenFun q f) k‖ * ‖z‖ ^ k ≤
        C * (q ^ k.choose 2 * (q ^ μ * r) ^ k) := by
      have hzk : ‖z‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg z) hz k
      have hk_rpow : q ^ (μ * (k : ℝ)) = (q ^ μ) ^ k := by
        rw [Real.rpow_mul hq₀.le, Real.rpow_natCast]
      calc q ^ k.choose 2 * ‖qDividedDiff q (auxGenFun q f) k‖ * ‖z‖ ^ k
          ≤ q ^ k.choose 2 * (C * q ^ (μ * (k : ℝ))) * r ^ k := by
            gcongr
            exact hbound k
        _ = C * (q ^ k.choose 2 * (q ^ μ * r) ^ k) := by
            rw [hk_rpow, mul_pow]
            ring
    have hnum_nn : 0 ≤ q ^ k.choose 2 * (q ^ μ * r) ^ k := by positivity
    have h2 : q ^ k.choose 2 * (q ^ μ * r) ^ k ≤
        q ^ k.choose 2 * (q ^ μ * r) ^ k / TauCeti.qPochhammer q q k :=
      (le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right hnum_nn hden_le)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC)
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
  refine (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm_le hmaj).trans_eq ?_)
  rw [tsum_mul_left, heuler.tsum_eq]

/-- Maximum-modulus growth estimate from the analyticity radius of `rhoSeries q f`: if `0 < q < 1`,
`1 < R`, and `rhoSeries q f` is analytic on a neighborhood of `closedDisc R`, then for every
`lam < log R / log (1 / q)`, `M(r; D_{∞,q} f) = o((-r; q)_∞ / r ^ lam)` as `r → ∞`. -/
theorem isLittleO_maxModulus_of_analyticOnNhd_rhoSeries {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {R : ℝ} (hR : 1 < R)
    (hρ : AnalyticOnNhd ℂ (rhoSeries q f) (closedDisc R)) {lam : ℝ}
    (hlam : lam < Real.log R / Real.log (1 / q)) :
    (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =o[Filter.atTop]
      (fun r : ℝ ↦ TauCeti.qPochhammerInf (-r) q / r ^ lam) := by
  obtain ⟨μ, hlam_μ, hμ_R⟩ := exists_between hlam
  obtain ⟨C, hC_pos, hdiv_le⟩ :=
    exists_norm_qDividedDiff_auxGenFun_le hq₀ hq₁ f hR hρ hμ_R
  obtain ⟨_, _, C₂, hC₂_pos, hshift⟩ := exists_qPochhammerInf_neg_mul_rpow_bounds hq₀ hq₁ μ
  have hbig : (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =O[Filter.atTop]
      (fun r : ℝ ↦ TauCeti.qPochhammerInf (-r) q / r ^ μ) := by
    refine Asymptotics.IsBigO.of_bound (C * C₂) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), hshift] with r hr₁ hr_shift
    have hr₀ : 0 ≤ r := zero_le_one.trans hr₁
    have hr_pos : 0 < r := zero_lt_one.trans_le hr₁
    have hrhs_nn : 0 ≤ TauCeti.qPochhammerInf (-r) q / r ^ μ :=
      div_nonneg (qPochhammerInf_neg_pos hq₀ hq₁ hr₀).le (Real.rpow_pos_of_pos hr_pos μ).le
    rw [Real.norm_of_nonneg (maxModulus_nonneg r _), Real.norm_of_nonneg hrhs_nn]
    calc maxModulus r (limitQDurrmeyer q f)
        ≤ C * TauCeti.qPochhammerInf (-(q ^ μ * r)) q :=
          maxModulus_limitQDurrmeyer_le_of_qDividedDiff_bound hq₀ hq₁ f hC_pos.le μ hdiv_le hr₀
      _ ≤ C * (C₂ * (TauCeti.qPochhammerInf (-r) q / r ^ μ)) :=
          mul_le_mul_of_nonneg_left hr_shift.2 hC_pos.le
      _ = C * C₂ * (TauCeti.qPochhammerInf (-r) q / r ^ μ) := by ring
  have hsmall : (fun r : ℝ ↦ TauCeti.qPochhammerInf (-r) q / r ^ μ) =o[Filter.atTop]
      (fun r : ℝ ↦ TauCeti.qPochhammerInf (-r) q / r ^ lam) := by
    have htend : Filter.Tendsto (fun r : ℝ ↦ r ^ (-(μ - lam))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (sub_pos.mpr hlam_μ)
    refine (((Asymptotics.isLittleO_one_iff ℝ).mpr htend).mul_isBigO
      (Asymptotics.isBigO_refl (fun r : ℝ ↦ TauCeti.qPochhammerInf (-r) q / r ^ lam)
        Filter.atTop)).congr' ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr₁
      have hr_pos : 0 < r := zero_lt_one.trans_le hr₁
      have hrlam_ne : r ^ lam ≠ 0 := (Real.rpow_pos_of_pos hr_pos lam).ne'
      rw [show -(μ - lam) = lam - μ by ring, Real.rpow_sub hr_pos]
      field_simp [hrlam_ne]
    · exact Filter.Eventually.of_forall fun r ↦ one_mul _
  exact hbig.trans_isLittleO hsmall

/-- Multiplicative `r ^ (-lam)` form of `isLittleO_maxModulus_of_analyticOnNhd_rhoSeries`: if
`0 < q < 1`, `1 < R`, and `rhoSeries q f` is analytic on a neighborhood of `closedDisc R`, then for
every `lam < log R / log (1 / q)`, `M(r; D_{∞,q} f) = o(r ^ (-lam) * (-r; q)_∞)` as `r → ∞`. -/
theorem isLittleO_maxModulus_rpow_neg_of_analyticOnNhd_rhoSeries {q : ℝ} (hq₀ : 0 < q)
    (hq₁ : q < 1) (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {R : ℝ} (hR : 1 < R)
    (hρ : AnalyticOnNhd ℂ (rhoSeries q f) (closedDisc R)) {lam : ℝ}
    (hlam : lam < Real.log R / Real.log (1 / q)) :
    (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =o[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-lam) * TauCeti.qPochhammerInf (-r) q) := by
  refine (isLittleO_maxModulus_of_analyticOnNhd_rhoSeries hq₀ hq₁ f hR hρ hlam).congr'
    Filter.EventuallyEq.rfl ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
  rw [Real.rpow_neg hr, div_eq_inv_mul]

/-- Unconditional maximum-modulus refinement: for `0 < q < 1` and every continuous function
`f : C(Set.Icc (0 : ℝ) 1, ℂ)`, `M(r; D_{∞,q} f) = o((-r; q)_∞)` as `r → ∞`. -/
theorem isLittleO_maxModulus_limitQDurrmeyer {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) :
    (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =o[Filter.atTop]
      (fun r : ℝ ↦ TauCeti.qPochhammerInf (-r) q) := by
  have h1q : 1 < 1 / q := one_lt_one_div hq₀ hq₁
  let R : ℝ := (1 + 1 / q) / 2
  have hR₁ : 1 < R := by dsimp only [R]; linarith
  have hR_lt : R < 1 / q := by dsimp only [R]; linarith
  have hsub : closedDisc R ⊆ Metric.ball 0 (1 / q) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    exact (mem_closedDisc.mp hz).trans_lt hR_lt
  have hρ : AnalyticOnNhd ℂ (rhoSeries q f) (closedDisc R) :=
    (analyticOnNhd_rhoSeries_ball hq₀ hq₁ f).mono hsub
  have hlam : (0 : ℝ) < Real.log R / Real.log (1 / q) :=
    div_pos (Real.log_pos hR₁) (Real.log_pos h1q)
  simpa using isLittleO_maxModulus_of_analyticOnNhd_rhoSeries hq₀ hq₁ f hR₁ hρ hlam

/-! ### 2. Decay along geometric nodes `q ^ j` -/

/-- If `0 < q < 1`, `0 < α`, and `f(q ^ j) = O(q ^ (α * j))` as `j → ∞`, then `rhoSeries q f` is
analytic on the open disc `Metric.ball 0 (q ^ (-1 - α))`. -/
theorem analyticOnNhd_rhoSeries_ball_of_isBigO_qPow {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {α : ℝ} (hα : 0 < α)
    (hf : (fun j : ℕ ↦ f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩) =O[Filter.atTop]
      (fun j : ℕ ↦ q ^ (α * (j : ℝ)))) :
    AnalyticOnNhd ℂ (rhoSeries q f) (Metric.ball 0 (q ^ (-1 - α))) := by
  obtain ⟨C₀, hC₀_ev⟩ := hf.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC₀_ev
  let B : ℝ := max (max C₀ 0) (‖f‖ / q ^ (α * (N : ℝ)))
  have hB_nn : 0 ≤ B := (le_max_right C₀ 0).trans (le_max_left _ _)
  have hf_le : ∀ j : ℕ, ‖f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩‖ ≤ B * q ^ (α * (j : ℝ)) := fun j ↦ by
    by_cases hj : N ≤ j
    · have h1 := hN j hj
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hq₀ _).le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left C₀ 0).trans (le_max_left _ _)) (Real.rpow_pos_of_pos hq₀ _).le)
    · have hj_le : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_not_ge hj)
      have hqN_pos : 0 < q ^ (α * (N : ℝ)) := Real.rpow_pos_of_pos hq₀ _
      have hq_mono : q ^ (α * (N : ℝ)) ≤ q ^ (α * (j : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁.le (mul_le_mul_of_nonneg_left hj_le hα.le)
      calc ‖f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩‖
          ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f _
        _ = (‖f‖ / q ^ (α * (N : ℝ))) * q ^ (α * (N : ℝ)) := (div_mul_cancel₀ _ hqN_pos.ne').symm
        _ ≤ B * q ^ (α * (j : ℝ)) :=
            mul_le_mul (le_max_right _ _) hq_mono hqN_pos.le hB_nn
  let c : ℕ → ℂ := fun j ↦
    f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hinf_pos : 0 < TauCeti.qPochhammerInf q q := qPochhammerInf_self_pos hq₀ hq₁
  have hrad_pos : 0 < q ^ (-1 - α) := Real.rpow_pos_of_pos hq₀ (-1 - α)
  have hrad : ENNReal.ofReal (q ^ (-1 - α)) ≤ p.radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r' _ hr' ↦ p.le_radius_of_summable ?_
    rw [ENNReal.coe_lt_ofReal] at hr'
    have hq1α_pos : 0 < q ^ (1 + α) := Real.rpow_pos_of_pos hq₀ (1 + α)
    have hqr_lt : q ^ (1 + α) * (r' : ℝ) < 1 := by
      calc q ^ (1 + α) * (r' : ℝ)
          < q ^ (1 + α) * q ^ (-1 - α) := mul_lt_mul_of_pos_left hr' hq1α_pos
        _ = 1 := by
            rw [← Real.rpow_add hq₀, show (1 + α) + (-1 - α) = 0 by ring, Real.rpow_zero]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hqr_lt).mul_left
        (B / TauCeti.qPochhammerInf q q))
    have hden_pos : 0 < TauCeti.qPochhammer q q j := TauCeti.qPochhammer_pos hq₁ hq₀.le hq₁.le j
    have hden_ge : TauCeti.qPochhammerInf q q ≤ TauCeti.qPochhammer q q j :=
      qPochhammer_le_qPochhammerInf_self hq₀ hq₁ j
    rw [FormalMultilinearSeries.ofScalars_norm]
    dsimp only [c]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le,
      ← ofReal_qPochhammer, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    have hpow_eq : q ^ (α * (j : ℝ)) * q ^ j * (r' : ℝ) ^ j = (q ^ (1 + α) * (r' : ℝ)) ^ j := by
      rw [Real.rpow_mul hq₀.le, Real.rpow_natCast, mul_pow, add_comm 1 α,
        Real.rpow_add_one hq₀.ne', mul_pow]
    calc ‖f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩‖ * q ^ j / TauCeti.qPochhammer q q j * (r' : ℝ) ^ j
        ≤ (B * q ^ (α * (j : ℝ))) * q ^ j / TauCeti.qPochhammerInf q q * (r' : ℝ) ^ j := by
          gcongr
          exact hf_le j
      _ = (B / TauCeti.qPochhammerInf q q) * (q ^ (α * (j : ℝ)) * q ^ j * (r' : ℝ) ^ j) := by ring
      _ = (B / TauCeti.qPochhammerInf q q) * (q ^ (1 + α) * (r' : ℝ)) ^ j := by rw [hpow_eq]
  have hball : HasFPowerSeriesOnBall (rhoSeries q f) p 0 (ENNReal.ofReal (q ^ (-1 - α))) := by
    refine ⟨hrad, ENNReal.ofReal_pos.mpr hrad_pos, fun {y} hy ↦ ?_⟩
    rw [zero_add, rhoSeries_eq_tsum hq₀ hq₁ f y]
    have hsum := p.hasSum (Metric.eball_subset_eball hrad hy)
    have hsum' : HasSum (fun j : ℕ ↦ c j * y ^ j) (p.sum y) :=
      hsum.congr_fun fun j ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
    rwa [← hsum'.tsum_eq] at hsum
  have han := hball.analyticOnNhd
  rwa [Metric.eball_ofReal] at han

/-- If `0 < q < 1`, `0 < α`, and `f(q ^ j) = O(q ^ (α * j))` as `j → ∞`, then
`M(r; D_{∞,q} f) = o(r ^ (-lam) * (-r; q)_∞)` as `r → ∞` for every `lam < 1 + α`. -/
theorem isLittleO_maxModulus_of_isBigO_qPow {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {α : ℝ} (hα : 0 < α)
    (hf : (fun j : ℕ ↦ f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩) =O[Filter.atTop]
      (fun j : ℕ ↦ q ^ (α * (j : ℝ))))
    {lam : ℝ} (hlam : lam < 1 + α) :
    (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =o[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-lam) * TauCeti.qPochhammerInf (-r) q) := by
  obtain ⟨β, hβ_lo, hβ_hi⟩ := exists_between (max_lt (add_pos zero_lt_one hα) hlam)
  have hβ₀ : 0 < β := (le_max_left 0 lam).trans_lt hβ_lo
  have hlam_β : lam < β := (le_max_right 0 lam).trans_lt hβ_lo
  let R : ℝ := q ^ (-β)
  have hR₁ : 1 < R := by
    calc (1 : ℝ) = q ^ (0 : ℝ) := (Real.rpow_zero q).symm
      _ < q ^ (-β) := Real.rpow_lt_rpow_of_exponent_gt hq₀ hq₁ (neg_lt_zero.mpr hβ₀)
  have hR_lt : R < q ^ (-1 - α) :=
    Real.rpow_lt_rpow_of_exponent_gt hq₀ hq₁ (by linarith)
  have hsub : closedDisc R ⊆ Metric.ball 0 (q ^ (-1 - α)) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    exact (mem_closedDisc.mp hz).trans_lt hR_lt
  have hρ : AnalyticOnNhd ℂ (rhoSeries q f) (closedDisc R) :=
    (analyticOnNhd_rhoSeries_ball_of_isBigO_qPow hq₀ hq₁ f hα hf).mono hsub
  have hlog_eq : Real.log R / Real.log (1 / q) = β := by
    have hlogq_ne : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq₀ hq₁.ne
    dsimp only [R]
    rw [Real.log_rpow hq₀, one_div, Real.log_inv]
    field_simp [hlogq_ne]
  exact isLittleO_maxModulus_rpow_neg_of_analyticOnNhd_rhoSeries hq₀ hq₁ f hR₁ hρ
    (hlog_eq.symm ▸ hlam_β)

/-- If `0 < q < 1` and `f(q ^ j) = o(q ^ (α * j))` as `j → ∞` for every `α > 0`, then
`M(r; D_{∞,q} f) = o(r ^ (-lam) * (-r; q)_∞)` as `r → ∞` for every `lam ≥ 0`. -/
theorem isLittleO_maxModulus_of_forall_isLittleO_qPow {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf : ∀ α : ℝ, 0 < α →
      (fun j : ℕ ↦ f ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩) =o[Filter.atTop]
        (fun j : ℕ ↦ q ^ (α * (j : ℝ))))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =o[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-lam) * TauCeti.qPochhammerInf (-r) q) := by
  have hα : 0 < lam + 1 := add_pos_of_nonneg_of_pos hlam zero_lt_one
  exact isLittleO_maxModulus_of_isBigO_qPow hq₀ hq₁ f hα (hf (lam + 1) hα).isBigO (by linarith)

/-! ### 3. Explicit moments and degree-preserving polynomial action -/

private def monoMap (d : ℕ) : C(Set.Icc (0 : ℝ) 1, ℂ) :=
  ⟨fun x ↦ ((x : ℝ) : ℂ) ^ d, (Complex.continuous_ofReal.comp continuous_subtype_val).pow d⟩

private lemma auxGenFun_monoMap_qPow {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (d k : ℕ) :
    auxGenFun q (monoMap d) ((q : ℂ) ^ k) =
      TauCeti.qPochhammer ((q : ℂ) * (q : ℂ) ^ k) (q : ℂ) d := by
  have hq : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hq₀.le]
    exact hq₁
  have hqdk : ‖(q : ℂ) ^ (d + k + 1)‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
    exact pow_lt_one₀ hq₀.le hq₁ (by omega)
  rw [← qDurrmeyerCoeff_eq_auxGenFun_pow hq₀ hq₁ (monoMap d) k,
    qDurrmeyerCoeff_eq_tsum hq₀ hq₁ (monoMap d) k]
  have hterm : ∀ j : ℕ,
      monoMap d ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩ * (q : ℂ) ^ ((k + 1) * j) /
          TauCeti.qPochhammer (q : ℂ) (q : ℂ) j =
        ((q : ℂ) ^ (d + k + 1)) ^ j / TauCeti.qPochhammer (q : ℂ) (q : ℂ) j := fun j ↦ by
    change (((q ^ j : ℝ) : ℂ) ^ d) * (q : ℂ) ^ ((k + 1) * j) /
      TauCeti.qPochhammer (q : ℂ) (q : ℂ) j = _
    rw [Complex.ofReal_pow, ← pow_mul, ← pow_add, ← pow_mul]
    congr 2
    ring
  simp_rw [hterm]
  rw [QCalculus.tsum_inv_qPochhammer_mul_pow hq hqdk]
  have h1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q : ℂ) k
  have h2 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq ((q : ℂ) * (q : ℂ) ^ k) d
  have hexp : (q : ℂ) * (q : ℂ) ^ k * (q : ℂ) ^ d = (q : ℂ) ^ (d + k + 1) := by
    rw [← pow_succ' (q : ℂ) k, ← pow_add]
    congr 1
    omega
  rw [hexp] at h2
  have hqqk_ne := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
  have hinf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hqdk
  rw [h1, h2]
  field_simp [hqqk_ne, hinf_ne]

private lemma qDividedDiff_monoMap_eq_sum {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (d k : ℕ) :
    qDividedDiff q (auxGenFun q (monoMap d)) k =
      ∑ m ∈ Finset.range (d + 1),
        ((-1 : ℂ) ^ m * (q : ℂ) ^ m.choose 2 * QAnalogue.qBinom (q : ℂ) d m * (q : ℂ) ^ m) *
          FiniteDifference.dividedDiff (Finset.range (k + 1)) (qNode q) (fun w ↦ w ^ m) := by
  rw [qDividedDiff_def]
  have hcongr : FiniteDifference.dividedDiff (Finset.range (k + 1)) (qNode q)
        (auxGenFun q (monoMap d)) =
      FiniteDifference.dividedDiff (Finset.range (k + 1)) (qNode q)
        (fun w ↦ ∑ m ∈ Finset.range (d + 1),
          ((-1 : ℂ) ^ m * (q : ℂ) ^ m.choose 2 * QAnalogue.qBinom (q : ℂ) d m * (q : ℂ) ^ m) *
            w ^ m) := by
    refine FiniteDifference.dividedDiff_congr fun j _ ↦ ?_
    rw [qNode_apply, auxGenFun_monoMap_qPow hq₀ hq₁ d j,
      QCalculus.qPochhammer_eq_sum_qBinom ((q : ℂ) * (q : ℂ) ^ j) (q : ℂ) d]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow]; ring
  rw [hcongr, FiniteDifference.dividedDiff_sum]
  exact Finset.sum_congr rfl fun m _ ↦ FiniteDifference.dividedDiff_const_mul _ _ _ _

private lemma qDividedDiff_monoMap_eq_zero_of_lt {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    {d k : ℕ} (hdk : d < k) :
    qDividedDiff q (auxGenFun q (monoMap d)) k = 0 := by
  rw [qDividedDiff_monoMap_eq_sum hq₀ hq₁ d k]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_lt : m + 1 < (Finset.range (k + 1)).card := by
    rw [Finset.card_range]
    have := Finset.mem_range.mp hm
    omega
  rw [FiniteDifference.dividedDiff_pow_eq_zero (injective_qNode hq₀ hq₁).injOn hm_lt, mul_zero]

private lemma qDividedDiff_monoMap_self {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (d : ℕ) :
    qDividedDiff q (auxGenFun q (monoMap d)) d =
      (-1 : ℂ) ^ d * (q : ℂ) ^ (d.choose 2 + d) := by
  have hinj : Set.InjOn (qNode q) (Finset.range (d + 1)) := (injective_qNode hq₀ hq₁).injOn
  have hne : (Finset.range (d + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d)⟩
  rw [qDividedDiff_monoMap_eq_sum hq₀ hq₁ d d, Finset.sum_range_succ]
  have hinit : (∑ m ∈ Finset.range d,
      ((-1 : ℂ) ^ m * (q : ℂ) ^ m.choose 2 * QAnalogue.qBinom (q : ℂ) d m * (q : ℂ) ^ m) *
        FiniteDifference.dividedDiff (Finset.range (d + 1)) (qNode q) (fun w ↦ w ^ m)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_lt : m + 1 < (Finset.range (d + 1)).card := by
      rw [Finset.card_range]
      exact Nat.succ_lt_succ (Finset.mem_range.mp hm)
    rw [FiniteDifference.dividedDiff_pow_eq_zero hinj hm_lt, mul_zero]
  rw [hinit, zero_add, QAnalogue.qBinom_self,
    FiniteDifference.dividedDiff_pow_eq_one hinj hne (Finset.card_range (d + 1)).symm,
    mul_one, mul_one, mul_assoc, ← pow_add]

private lemma choose_two_mul_two_add_eq_sq (d : ℕ) :
    d * (d - 1) / 2 + (d.choose 2 + d) = d ^ 2 := by
  rw [Nat.choose_two_right]
  rcases d.even_mul_pred_self.two_dvd with ⟨a, ha⟩
  rw [ha, Nat.mul_div_right _ (by decide)]
  have h2 : 2 * a + d = d ^ 2 := by
    rw [← ha]
    cases d with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel]
      ring
  omega

private noncomputable def monoPoly (q : ℝ) (d : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (d + 1),
    Polynomial.monomial k
      ((-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) *
        qDividedDiff q (auxGenFun q (monoMap d)) k)

private lemma eval_monoPoly_eq_limitQDurrmeyer {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (d : ℕ) (z : ℂ) :
    (monoPoly q d).eval z = limitQDurrmeyer q (monoMap d) z := by
  rw [limitQDurrmeyer_eq_tsum_dividedDiff hq₀ hq₁ (monoMap d) z,
    tsum_eq_sum (s := Finset.range (d + 1))]
  · simp [monoPoly, Polynomial.eval_finsetSum]
  · intro k hk
    have hlt : d < k := by
      simp only [Finset.mem_range, not_lt] at hk
      omega
    rw [qDividedDiff_monoMap_eq_zero_of_lt hq₀ hq₁ hlt, mul_zero, zero_mul]

private lemma coeff_monoPoly_of_gt (q : ℝ) {d m : ℕ} (hdm : d < m) :
    (monoPoly q d).coeff m = 0 := by
  rw [monoPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_lt := Finset.mem_range.mp hk
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs with h
  · omega
  · rfl

private lemma coeff_monoPoly_self {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (d : ℕ) :
    (monoPoly q d).coeff d = (q : ℂ) ^ (d ^ 2) := by
  rw [monoPoly, Polynomial.finsetSum_coeff, Finset.sum_range_succ]
  have hinit : ∑ k ∈ Finset.range d,
      (Polynomial.monomial k ((-1 : ℂ) ^ k * (q : ℂ) ^ (k * (k - 1) / 2) *
        qDividedDiff q (auxGenFun q (monoMap d)) k)).coeff d = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with h
    · omega
    · rfl
  rw [hinit, zero_add, Polynomial.coeff_monomial, Finsupp.single_eq_same,
    qDividedDiff_monoMap_self hq₀ hq₁ d]
  have h1 : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc (-1 : ℂ) ^ d * (q : ℂ) ^ (d * (d - 1) / 2) * ((-1 : ℂ) ^ d * (q : ℂ) ^ (d.choose 2 + d))
      = ((-1 : ℂ) ^ d * (-1 : ℂ) ^ d) *
          ((q : ℂ) ^ (d * (d - 1) / 2) * (q : ℂ) ^ (d.choose 2 + d)) := by ring
    _ = (q : ℂ) ^ (d ^ 2) := by
        rw [h1, one_mul, ← pow_add, choose_two_mul_two_add_eq_sq]

private lemma limitQDurrmeyer_sum {ι : Type*} {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (s : Finset ι) (g : ι → C(Set.Icc (0 : ℝ) 1, ℂ)) (z : ℂ) :
    limitQDurrmeyer q (∑ i ∈ s, g i) z = ∑ i ∈ s, limitQDurrmeyer q (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, limitQDurrmeyer_add hq₀ hq₁, ih, Finset.sum_insert ha]

/-- The limit $q$-Durrmeyer operator fixes every constant function on `[0, 1]` for `0 < q < 1`. -/
theorem limitQDurrmeyer_const {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (c : ℂ) (z : ℂ) :
    limitQDurrmeyer q (ContinuousMap.const (Set.Icc (0 : ℝ) 1) c) z = c := by
  have heq : ContinuousMap.const (Set.Icc (0 : ℝ) 1) c = c • monoMap 0 := by
    ext x
    simp [monoMap]
  rw [heq, limitQDurrmeyer_smul hq₀ hq₁, ← eval_monoPoly_eq_limitQDurrmeyer hq₀ hq₁ 0 z]
  simp [monoPoly, qDividedDiff_monoMap_self hq₀ hq₁ 0]

/-- Explicit first-moment evaluation: for `0 < q < 1` and `z : ℂ`,
$(D_{\infty, q} x)(z) = q z + (1 - q)$. -/
theorem limitQDurrmeyer_id {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (z : ℂ) :
    limitQDurrmeyer q
      ⟨fun x ↦ ((x : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩ z =
      (q : ℂ) * z + (1 - (q : ℂ)) := by
  have heq : (⟨fun x ↦ ((x : ℝ) : ℂ),
      Complex.continuous_ofReal.comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℂ)) =
      monoMap 1 := by
    ext x
    simp [monoMap]
  rw [heq, ← eval_monoPoly_eq_limitQDurrmeyer hq₀ hq₁ 1 z]
  have h0 : qDividedDiff q (auxGenFun q (monoMap 1)) 0 = 1 - (q : ℂ) := by
    rw [qDividedDiff_def, Finset.range_one, FiniteDifference.dividedDiff_singleton, qNode_apply,
      auxGenFun_monoMap_qPow hq₀ hq₁ 1 0, pow_zero, mul_one, TauCeti.qPochhammer_one]
  have h1 := qDividedDiff_monoMap_self hq₀ hq₁ 1
  rw [monoPoly, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.eval_add, Polynomial.eval_monomial, pow_zero, pow_one, mul_one, one_mul,
    h0, h1]
  norm_num
  ring

/-- Degree-preserving polynomial action of `limitQDurrmeyer`: for `0 < q < 1` and every complex
polynomial `P : Polynomial ℂ`, there exists `Q : Polynomial ℂ` with `Q.natDegree = P.natDegree`
such that `limitQDurrmeyer q (x ↦ P(x)) z = Q.eval z` for all `z : ℂ`. -/
theorem exists_polynomial_limitQDurrmeyer_of_polynomial {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (P : Polynomial ℂ) :
    ∃ Q : Polynomial ℂ, Q.natDegree = P.natDegree ∧
      ∀ z : ℂ, limitQDurrmeyer q ⟨fun x ↦ P.eval ((x : ℝ) : ℂ),
        P.continuous.comp (Complex.continuous_ofReal.comp continuous_subtype_val)⟩ z =
          Q.eval z := by
  by_cases hP : P = 0
  · subst hP
    refine ⟨0, rfl, fun z ↦ ?_⟩
    have hzero : (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ (0 : Polynomial ℂ).eval ((x : ℝ) : ℂ),
        (0 : Polynomial ℂ).continuous.comp
          (Complex.continuous_ofReal.comp continuous_subtype_val)⟩ :
        C(Set.Icc (0 : ℝ) 1, ℂ)) = 0 := by
      ext x
      simp
    rw [hzero, limitQDurrmeyer_zero, Polynomial.eval_zero]
  · let N : ℕ := P.natDegree
    let Q : Polynomial ℂ := ∑ d ∈ Finset.range (N + 1), Polynomial.C (P.coeff d) * monoPoly q d
    have hmap_eq : (⟨fun x : Set.Icc (0 : ℝ) 1 ↦ P.eval ((x : ℝ) : ℂ),
        P.continuous.comp (Complex.continuous_ofReal.comp continuous_subtype_val)⟩ :
        C(Set.Icc (0 : ℝ) 1, ℂ)) =
        ∑ d ∈ Finset.range (N + 1), P.coeff d • monoMap d := by
      ext x
      rw [ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
        Polynomial.eval_eq_sum_range]
      exact Finset.sum_congr rfl fun d _ ↦ by simp [monoMap]
    have heval : ∀ z : ℂ, limitQDurrmeyer q ⟨fun x ↦ P.eval ((x : ℝ) : ℂ),
        P.continuous.comp (Complex.continuous_ofReal.comp continuous_subtype_val)⟩ z =
        Q.eval z := fun z ↦ by
      rw [hmap_eq, limitQDurrmeyer_sum hq₀ hq₁]
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      exact Finset.sum_congr rfl fun d _ ↦ by
        rw [limitQDurrmeyer_smul hq₀ hq₁, eval_monoPoly_eq_limitQDurrmeyer hq₀ hq₁ d z]
    have hdeg_le : Q.natDegree ≤ N := by
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_)
      have hd_le : d ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
      refine Polynomial.natDegree_C_mul_le (P.coeff d) (monoPoly q d) |>.trans ?_
      refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
      exact (Polynomial.natDegree_monomial_le _).trans
        ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hd_le)
    have hcoeff_N : Q.coeff N ≠ 0 := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ]
      have hinit : ∑ d ∈ Finset.range N,
          (Polynomial.C (P.coeff d) * monoPoly q d).coeff N = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        rw [Polynomial.coeff_C_mul, coeff_monoPoly_of_gt q (Finset.mem_range.mp hd), mul_zero]
      rw [hinit, zero_add, Polynomial.coeff_C_mul, coeff_monoPoly_self hq₀ hq₁ N]
      have hlead : P.coeff N ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
      have hq_ne : (q : ℂ) ^ (N ^ 2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq₀.ne')
      exact mul_ne_zero hlead hq_ne
    exact ⟨Q, le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hcoeff_N), heval⟩

/-! ### 4. Right-hand differentiability and analyticity refinements at `0` -/

private lemma isLittleO_maxModulus_polynomial {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (Q : Polynomial ℂ) (lam : ℝ) :
    (fun r : ℝ ↦ maxModulus r (fun z ↦ Q.eval z)) =o[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-lam) * TauCeti.qPochhammerInf (-r) q) := by
  let C : ℝ := ∑ k ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff k‖
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hbig : (fun r : ℝ ↦ maxModulus r (fun z ↦ Q.eval z)) =O[Filter.atTop]
      (fun r : ℝ ↦ r ^ (Q.natDegree : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr₁
    have hr₀ : 0 ≤ r := zero_le_one.trans hr₁
    rw [Real.norm_of_nonneg (maxModulus_nonneg r _),
      Real.norm_of_nonneg (Real.rpow_nonneg hr₀ _), Real.rpow_natCast,
      maxModulus_le_iff hr₀ Q.continuous.continuousOn]
    intro z hz
    rw [mem_closedDisc] at hz
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [norm_mul, norm_pow]
    have hzk : ‖z‖ ^ k ≤ r ^ Q.natDegree :=
      (pow_le_pow_left₀ (norm_nonneg z) hz k).trans
        (pow_le_pow_right₀ hr₁ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    exact mul_le_mul_of_nonneg_left hzk (norm_nonneg _)
  have hsmall : (fun r : ℝ ↦ r ^ (Q.natDegree : ℝ)) =o[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-lam) * TauCeti.qPochhammerInf (-r) q) := by
    refine ((Asymptotics.isBigO_refl (fun r : ℝ ↦ r ^ (-lam)) Filter.atTop).mul_isLittleO
      (isLittleO_rpow_qPochhammerInf_neg hq₀ hq₁ ((Q.natDegree : ℝ) + lam))).congr' ?_
      Filter.EventuallyEq.rfl
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr₁
    rw [← Real.rpow_add (zero_lt_one.trans_le hr₁),
      show -lam + ((Q.natDegree : ℝ) + lam) = (Q.natDegree : ℝ) by ring]
  exact hbig.trans_isLittleO hsmall

private lemma isLittleO_maxModulus_of_isRightDifferentiableAtZero_pos {q : ℝ} (hq₀ : 0 < q)
    (hq₁ : q < 1) {m : ℕ} (hm : 0 < m) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf : IsRightDifferentiableAtZero m f) {lam : ℝ} (hlam : lam < 1 + (m : ℝ)) :
    (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =o[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-lam) * TauCeti.qPochhammerInf (-r) q) := by
  obtain ⟨P, S, _, hfPS, hS_o⟩ := exists_poly_add_isLittleO_of_isRightDifferentiableAtZero f hf
  let P_map : C(Set.Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun x ↦ P.eval ((x : ℝ) : ℂ),
      P.continuous.comp (Complex.continuous_ofReal.comp continuous_subtype_val)⟩
  have hf_eq : f = P_map + S := by
    ext x
    exact hfPS x
  obtain ⟨Q, _, hQ_eval⟩ := exists_polynomial_limitQDurrmeyer_of_polynomial hq₀ hq₁ P
  have hD_eq : ∀ z : ℂ, limitQDurrmeyer q f z = Q.eval z + limitQDurrmeyer q S z := fun z ↦ by
    rw [hf_eq, limitQDurrmeyer_add hq₀ hq₁ P_map S z, hQ_eval z]
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hS_qPow : (fun j : ℕ ↦ S ⟨q ^ j, q_pow_mem_Icc hq₀ hq₁ j⟩) =O[Filter.atTop]
      (fun j : ℕ ↦ q ^ ((m : ℝ) * (j : ℝ))) := by
    refine (isLittleO_qPow_of_isLittleO_IccExtend hS_o hq₀ hq₁).isBigO.congr'
      Filter.EventuallyEq.rfl (Filter.Eventually.of_forall fun j ↦ ?_)
    dsimp only
    rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul]
  have hQ_o := isLittleO_maxModulus_polynomial hq₀ hq₁ Q lam
  have hS_max_o := isLittleO_maxModulus_of_isBigO_qPow hq₀ hq₁ S hm_real hS_qPow hlam
  have hsum_o := hQ_o.add hS_max_o
  have hdom : (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =O[Filter.atTop]
      (fun r : ℝ ↦ maxModulus r (fun z ↦ Q.eval z) + maxModulus r (limitQDurrmeyer q S)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with r hr
    rw [Real.norm_of_nonneg (maxModulus_nonneg r _),
      Real.norm_of_nonneg (add_nonneg (maxModulus_nonneg r _) (maxModulus_nonneg r _)), one_mul,
      show limitQDurrmeyer q f = fun z ↦ Q.eval z + limitQDurrmeyer q S z from funext hD_eq]
    exact maxModulus_add_le hr Q.continuous.continuousOn
      (differentiable_limitQDurrmeyer hq₀ hq₁ S).continuous.continuousOn
  exact hdom.trans_isLittleO hsum_o

/-- Origin right-differentiability growth theorem: if `0 < q < 1` and `f ∈ C([0, 1], ℂ)` is `m`
times differentiable at `0` from the right, then
`M(r; D_{∞,q} f) = o(r ^ (-lam) * (-r; q)_∞)` as `r → ∞` for every `lam < 1 + m`. -/
theorem isLittleO_maxModulus_of_isRightDifferentiableAtZero {q : ℝ} (hq₀ : 0 < q)
    (hq₁ : q < 1) {m : ℕ} (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf : IsRightDifferentiableAtZero m f) {lam : ℝ} (hlam : lam < 1 + (m : ℝ)) :
    (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =o[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-lam) * TauCeti.qPochhammerInf (-r) q) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hlam₁ : lam < 1 := by simpa using hlam
    obtain ⟨β, hβ_lo, hβ_hi⟩ := exists_between (max_lt zero_lt_one hlam₁)
    have hβ₀ : 0 < β := (le_max_left 0 lam).trans_lt hβ_lo
    have hlam_β : lam < β := (le_max_right 0 lam).trans_lt hβ_lo
    let R : ℝ := q ^ (-β)
    have hR₁ : 1 < R := by
      calc (1 : ℝ) = q ^ (0 : ℝ) := (Real.rpow_zero q).symm
        _ < q ^ (-β) := Real.rpow_lt_rpow_of_exponent_gt hq₀ hq₁ (neg_lt_zero.mpr hβ₀)
    have hR_lt : R < 1 / q := by
      calc q ^ (-β) < q ^ (-1 : ℝ) := Real.rpow_lt_rpow_of_exponent_gt hq₀ hq₁ (by linarith)
        _ = 1 / q := by rw [Real.rpow_neg_one, one_div]
    have hsub : closedDisc R ⊆ Metric.ball 0 (1 / q) := fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact (mem_closedDisc.mp hz).trans_lt hR_lt
    have hρ : AnalyticOnNhd ℂ (rhoSeries q f) (closedDisc R) :=
      (analyticOnNhd_rhoSeries_ball hq₀ hq₁ f).mono hsub
    have hlog_eq : Real.log R / Real.log (1 / q) = β := by
      have hlogq_ne : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq₀ hq₁.ne
      dsimp only [R]
      rw [Real.log_rpow hq₀, one_div, Real.log_inv]
      field_simp [hlogq_ne]
    exact isLittleO_maxModulus_rpow_neg_of_analyticOnNhd_rhoSeries hq₀ hq₁ f hR₁ hρ
      (hlog_eq.symm ▸ hlam_β)
  · exact isLittleO_maxModulus_of_isRightDifferentiableAtZero_pos hq₀ hq₁ hm f hf hlam

/-- If `0 < q < 1` and `f ∈ C([0, 1], ℂ)` is infinitely differentiable at `0` from the right, then
`M(r; D_{∞,q} f) = o(r ^ (-lam) * (-r; q)_∞)` as `r → ∞` for every `lam > 0`. -/
theorem isLittleO_maxModulus_of_forall_isRightDifferentiableAtZero {q : ℝ} (hq₀ : 0 < q)
    (hq₁ : q < 1) (f : C(Set.Icc (0 : ℝ) 1, ℂ))
    (hf : ∀ m : ℕ, IsRightDifferentiableAtZero m f) {lam : ℝ} (hlam : 0 < lam) :
    (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =o[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-lam) * TauCeti.qPochhammerInf (-r) q) :=
  isLittleO_maxModulus_of_isRightDifferentiableAtZero_pos hq₀ hq₁ (Nat.ceil_pos.mpr hlam) f
    (hf ⌈lam⌉₊) ((Nat.le_ceil lam).trans_lt (by linarith))

/-- If `0 < q < 1` and `f ∈ C([0, 1], ℂ)` agrees on a right-hand neighborhood of `0` in `[0, 1]`
with a real-analytic function `G : ℝ → ℂ` at `0`, then
`M(r; D_{∞,q} f) = o(r ^ (-lam) * (-r; q)_∞)` as `r → ∞` for every `lam > 0`. -/
theorem isLittleO_maxModulus_of_analyticAt_zero_real {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {G : ℝ → ℂ} (hG : AnalyticAt ℝ G 0)
    (hfG : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Icc 0 1), Set.IccExtend zero_le_one f x = G x)
    {lam : ℝ} (hlam : 0 < lam) :
    (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =o[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-lam) * TauCeti.qPochhammerInf (-r) q) :=
  isLittleO_maxModulus_of_forall_isRightDifferentiableAtZero hq₀ hq₁ f
    (fun m ↦ isRightDifferentiableAtZero_of_analyticAt_real m hG hfG) hlam

/-- If `0 < q < 1` and `f ∈ C([0, 1], ℂ)` agrees on a right-hand neighborhood of `0` in `[0, 1]`
with the restriction of a complex-analytic function `G : ℂ → ℂ` at `0`, then
`M(r; D_{∞,q} f) = o(r ^ (-lam) * (-r; q)_∞)` as `r → ∞` for every `lam > 0`. -/
theorem isLittleO_maxModulus_of_analyticAt_zero_complex {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (f : C(Set.Icc (0 : ℝ) 1, ℂ)) {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0)
    (hfG : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Icc 0 1),
      Set.IccExtend zero_le_one f x = G (x : ℂ))
    {lam : ℝ} (hlam : 0 < lam) :
    (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer q f)) =o[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-lam) * TauCeti.qPochhammerInf (-r) q) :=
  isLittleO_maxModulus_of_forall_isRightDifferentiableAtZero hq₀ hq₁ f
    (fun m ↦ isRightDifferentiableAtZero_of_analyticAt_complex m hG hfG) hlam

/-! ### 5. Concrete witnesses -/

private noncomputable def flatExpReal (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-x⁻¹) else 0

private lemma flatExpReal_of_pos {x : ℝ} (hx : 0 < x) : flatExpReal x = Real.exp (-x⁻¹) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma flatExpReal_of_nonpos {x : ℝ} (hx : x ≤ 0) : flatExpReal x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)

private lemma flatExpReal_le_self {x : ℝ} (hx : 0 ≤ x) : flatExpReal x ≤ x := by
  dsimp only [flatExpReal]
  split_ifs with hpos
  · have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hpos
    have hexp_ge : x⁻¹ ≤ Real.exp x⁻¹ :=
      (lt_add_one x⁻¹).le.trans (by linarith [Real.add_one_le_exp x⁻¹])
    rw [Real.exp_neg]
    exact (inv_anti₀ hinv_pos hexp_ge).trans_eq (inv_inv x)
  · exact hx

private lemma continuous_flatExpReal : Continuous flatExpReal := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · exact continuousAt_const.congr (by
      filter_upwards [isOpen_Iio.mem_nhds hx_neg] with t ht
      exact (flatExpReal_of_nonpos ht.le).symm)
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {t} ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    rw [flatExpReal_of_nonpos le_rfl, Real.dist_eq, sub_zero]
    rcases le_or_gt t 0 with ht_le | ht_pos
    · simpa [flatExpReal_of_nonpos ht_le] using hε
    · have hnn : 0 ≤ flatExpReal t := by
        rw [flatExpReal_of_pos ht_pos]
        exact (Real.exp_pos _).le
      rw [abs_of_nonneg hnn]
      exact (flatExpReal_le_self ht_pos.le).trans_lt
        ((le_abs_self t).trans_lt ht)
  · have hcont : ContinuousAt (fun t : ℝ ↦ Real.exp (-t⁻¹)) x :=
      Real.continuous_exp.continuousAt.comp (continuousAt_id.inv₀ hx_pos.ne').neg
    exact hcont.congr (by
      filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with t ht
      exact (flatExpReal_of_pos ht).symm)

private lemma nat_sq_le_two_mul_two_pow (j : ℕ) : (j : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rcases lt_or_ge j 3 with hj | hj
    · interval_cases j <;> norm_num
    · have hj_real : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hquad : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (j : ℝ) ^ 2 := by
        push_cast
        nlinarith
      calc ((j + 1 : ℕ) : ℝ) ^ 2
          ≤ 2 * (j : ℝ) ^ 2 := hquad
        _ ≤ 2 * (2 * (2 : ℝ) ^ j) := by linarith
        _ = 2 * (2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring

/-- Non-degenerate flat-at-$0$ continuous witness at $q = 1 / 2$: the continuous function
$f(x) = e^{-1/x}$ ($x > 0$), $f(0) = 0$ on $[0, 1]$ vanishes at $0$, takes the nonzero value
$e^{-1}$ at $1$, satisfies $f((1/2)^j) = o((1/2)^{\alpha j})$ as $j \to \infty$ for every
$\alpha > 0$, and enjoys $M(r; D_{\infty, 1/2} f) = o(r^{-\lambda} (-r; 1/2)_\infty)$ for every
$\lambda \ge 0$. -/
theorem exists_flat_witness_forall_isLittleO_qPow_one_half :
    ∃ f : C(Set.Icc (0 : ℝ) 1, ℂ),
      f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 ∧
      f ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = (Real.exp (-1) : ℂ) ∧
      f ≠ 0 ∧
      (∀ α : ℝ, 0 < α →
        (fun j : ℕ ↦ f ⟨(1 / 2 : ℝ) ^ j, q_pow_mem_Icc (by norm_num) (by norm_num) j⟩) =o[
          Filter.atTop] (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (α * (j : ℝ)))) ∧
      (∀ lam : ℝ, 0 ≤ lam →
        (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer (1 / 2) f)) =o[Filter.atTop]
          (fun r : ℝ ↦ r ^ (-lam) * TauCeti.qPochhammerInf (-r) (1 / 2))) := by
  let f : C(Set.Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun x ↦ (flatExpReal (x : ℝ) : ℂ),
      Complex.continuous_ofReal.comp (continuous_flatExpReal.comp continuous_subtype_val)⟩
  have hf0 : f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
    simp [f, flatExpReal]
  have hf1 : f ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = (Real.exp (-1) : ℂ) := by
    simp [f, flatExpReal]
  have hf_ne : f ≠ 0 := fun h ↦ by
    have h1 : f ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 0 := by rw [h]; rfl
    rw [hf1, Complex.ofReal_eq_zero] at h1
    exact Real.exp_ne_zero (-1) h1
  have hdecay : ∀ α : ℝ, 0 < α →
      (fun j : ℕ ↦ f ⟨(1 / 2 : ℝ) ^ j, q_pow_mem_Icc (by norm_num) (by norm_num) j⟩) =o[
        Filter.atTop] (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (α * (j : ℝ))) := fun α hα ↦ by
    have hsmall : (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (α * (j : ℝ))) =o[Filter.atTop]
        (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (α * (j : ℝ))) := by
      have htend : Filter.Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine (((Asymptotics.isLittleO_one_iff ℝ).mpr htend).mul_isBigO
        (Asymptotics.isBigO_refl _ Filter.atTop)).congr' Filter.EventuallyEq.rfl
        (Filter.Eventually.of_forall fun _ ↦ one_mul _)
    have hbig : (fun j : ℕ ↦ f ⟨(1 / 2 : ℝ) ^ j, q_pow_mem_Icc (by norm_num) (by norm_num) j⟩) =O[
        Filter.atTop] (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (α * (j : ℝ))) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      let K : ℝ := 2 * (α + 1) * Real.log 2
      filter_upwards [Filter.eventually_ge_atTop (⌈K⌉₊ + 1)] with j hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hjK : K ≤ (j : ℝ) :=
        (Nat.le_ceil K).trans (by exact_mod_cast (Nat.le_succ ⌈K⌉₊).trans hj)
      have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := pow_pos (by norm_num) j
      have hf_eq : f ⟨(1 / 2 : ℝ) ^ j, q_pow_mem_Icc (by norm_num) (by norm_num) j⟩ =
          (Real.exp (-(2 : ℝ) ^ j) : ℂ) := by
        change (flatExpReal ((1 / 2 : ℝ) ^ j) : ℂ) = _
        rw [flatExpReal_of_pos hhalf_pos]
        congr 2
        rw [one_div, inv_pow, inv_inv]
      have hexp_le : (α + 1) * Real.log 2 * (j : ℝ) ≤ (2 : ℝ) ^ j := by
        have h1 : 2 * ((α + 1) * Real.log 2 * (j : ℝ)) ≤ (j : ℝ) ^ 2 := by
          calc 2 * ((α + 1) * Real.log 2 * (j : ℝ)) = K * (j : ℝ) := by dsimp only [K]; ring
            _ ≤ (j : ℝ) * (j : ℝ) := mul_le_mul_of_nonneg_right hjK hj_pos.le
            _ = (j : ℝ) ^ 2 := (sq (j : ℝ)).symm
        linarith [nat_sq_le_two_mul_two_pow j]
      have hprod_eq : (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (α * (j : ℝ)) =
          Real.exp (-((α + 1) * Real.log 2 * (j : ℝ))) := by
        have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        rw [← Real.rpow_natCast (1 / 2 : ℝ) j,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hlog_half]
        congr 1
        ring
      rw [hf_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, hprod_eq,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by linarith)
    exact hbig.trans_isLittleO hsmall
  exact ⟨f, hf0, hf1, hf_ne, hdecay, fun lam hlam ↦
    isLittleO_maxModulus_of_forall_isLittleO_qPow (by norm_num) (by norm_num) f hdecay hlam⟩

/-- Concrete analytic witness at $q = 1 / 2$: the quadratic function $f(x) = x^2$ on $[0, 1]$ is
nonzero, extends analytically to $\mathbb{C}$ at $0$, has `rhoSeries (1 / 2) f` analytic on
`closedDisc 4`, satisfies $f((1/2)^j) = O((1/2)^{2 j})$ and right-differentiability of every order
at $0$, maps under $D_{\infty, 1/2}$ to a polynomial of exact degree $2$, and enjoys
$M(r; D_{\infty, 1/2} f) = o(r^{-\lambda} (-r; 1/2)_\infty)$ for every $\lambda > 0$. -/
theorem exists_analytic_witness_growth_estimates_one_half :
    ∃ (f : C(Set.Icc (0 : ℝ) 1, ℂ)) (G : ℂ → ℂ) (Q : Polynomial ℂ),
      f ≠ 0 ∧
      AnalyticAt ℂ G 0 ∧
      (∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Icc 0 1),
        Set.IccExtend zero_le_one f x = G (x : ℂ)) ∧
      AnalyticOnNhd ℂ (rhoSeries (1 / 2) f) (closedDisc 4) ∧
      ((fun j : ℕ ↦ f ⟨(1 / 2 : ℝ) ^ j, q_pow_mem_Icc (by norm_num) (by norm_num) j⟩) =O[
        Filter.atTop] (fun j : ℕ ↦ (1 / 2 : ℝ) ^ ((2 : ℝ) * (j : ℝ)))) ∧
      (∀ m : ℕ, IsRightDifferentiableAtZero m f) ∧
      Q.natDegree = 2 ∧
      (∀ z : ℂ, limitQDurrmeyer (1 / 2) f z = Q.eval z) ∧
      (∀ lam : ℝ, 0 < lam →
        (fun r : ℝ ↦ maxModulus r (limitQDurrmeyer (1 / 2) f)) =o[Filter.atTop]
          (fun r : ℝ ↦ r ^ (-lam) * TauCeti.qPochhammerInf (-r) (1 / 2))) := by
  let P : Polynomial ℂ := Polynomial.X ^ 2
  have hP_deg : P.natDegree = 2 := Polynomial.natDegree_X_pow 2
  let f : C(Set.Icc (0 : ℝ) 1, ℂ) :=
    ⟨fun x ↦ P.eval ((x : ℝ) : ℂ),
      P.continuous.comp (Complex.continuous_ofReal.comp continuous_subtype_val)⟩
  have hf_ne : f ≠ 0 := fun h ↦ by
    have h1 : f ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 0 := by rw [h]; rfl
    simp [f, P] at h1
  have hf_bigO : (fun j : ℕ ↦ f ⟨(1 / 2 : ℝ) ^ j, q_pow_mem_Icc (by norm_num) (by norm_num) j⟩) =O[
      Filter.atTop] (fun j : ℕ ↦ (1 / 2 : ℝ) ^ ((2 : ℝ) * (j : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun j ↦ ?_)
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((2 : ℝ) * (j : ℝ)) :=
      Real.rpow_nonneg (by norm_num) _
    have hf_val : f ⟨(1 / 2 : ℝ) ^ j, q_pow_mem_Icc (by norm_num) (by norm_num) j⟩ =
        (((1 / 2 : ℝ) ^ j : ℝ) : ℂ) ^ 2 := by simp [f, P]
    rw [one_mul, Real.norm_of_nonneg hpos, hf_val, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (by norm_num) j), ← pow_mul, mul_comm j 2,
      ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  have hρ_ball := analyticOnNhd_rhoSeries_ball_of_isBigO_qPow (q := 1 / 2) (by norm_num)
    (by norm_num) f (by norm_num : (0 : ℝ) < 2) hf_bigO
  have hsub : closedDisc 4 ⊆ Metric.ball (0 : ℂ) ((1 / 2 : ℝ) ^ (-1 - (2 : ℝ))) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have h8 : (1 / 2 : ℝ) ^ (-1 - (2 : ℝ)) = 8 := by norm_num
    rw [h8]
    exact (mem_closedDisc.mp hz).trans_lt (by norm_num)
  have hG : AnalyticAt ℂ (fun z : ℂ ↦ z ^ 2) 0 := analyticAt_id.pow 2
  have hfG : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Icc 0 1),
      Set.IccExtend zero_le_one f x = ((x : ℂ) ^ 2) := by
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    rw [Set.IccExtend_of_mem zero_le_one f hx]
    simp [f, P]
  obtain ⟨Q, hQ_deg, hQ_eval⟩ :=
    exists_polynomial_limitQDurrmeyer_of_polynomial (q := 1 / 2) (by norm_num) (by norm_num) P
  rw [hP_deg] at hQ_deg
  exact ⟨f, fun z ↦ z ^ 2, Q, hf_ne, hG, hfG, hρ_ball.mono hsub, hf_bigO,
    fun m ↦ isRightDifferentiableAtZero_of_analyticAt_complex m hG hfG,
    hQ_deg, hQ_eval,
    fun lam hlam ↦ isLittleO_maxModulus_of_analyticAt_zero_complex (by norm_num) (by norm_num)
      f hG hfG hlam⟩

end Papers.arxiv_2401_01109
