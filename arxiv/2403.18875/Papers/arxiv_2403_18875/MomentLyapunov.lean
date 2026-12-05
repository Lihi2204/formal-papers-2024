module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ibrahim Bouzalmat, Benoîte de Saporta,
and Solym M. Manou-Abi, "Estimating parameters of continuous-time multi-chain hidden Markov
models for infectious diseases", arXiv:2403.18875 (v1), https://arxiv.org/abs/2403.18875.
Original paper copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2403.18875/README.md.
-/

public import Papers.arxiv_2403_18875.MomentEstimators
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Global Exponential Lyapunov Convergence and CTMC Theorem 1

This module formalizes the global exponential Lyapunov convergence proof of Theorem 1
(`\label{th3}`, Appendix A.2), the resulting convergence and parameter recovery guarantees on the
genuine continuous-time Markov chain semigroup expectations `eiyExpectation`, the Section 4.1
(`\label{sec:complete}`) finite-horizon truncation error bounds on `eiyExpectation`, and the
Section 4.1 (`\label{table1}`, `\label{fig2}`) benchmark verification of Bouzalmat, de Saporta,
and Manou-Abi (`arXiv:2403.18875v1`) under standard Lean axioms.

## Main declarations

* Global Lyapunov convergence (`\label{th3}`): `tendsto_of_satisfiesEIMomentODEOn`,
  `theorem1_ctmc_limit_moments`, and `theorem1_ctmc_parameter_recovery`.
* Section 4.1 CTMC horizon-truncation error bounds (`\label{sec:complete}`):
  `abs_eiyExpectation_obsExposed_sub_le`, `abs_eiyExpectation_obsInfected_sub_le`,
  `abs_eiyExpectation_obsCrossMoment_sub_le`, and `abs_eiyExpectation_obsIsolated_div_sub_le`.
* Section 4.1 benchmarks (`\label{table1}`, `\label{fig2}`): `section4_benchmark_limitMoments`
  and `theorem1_benchmark_nonvacuous`.

## Source correspondence

* `\label{sec:moment}`, `\label{th3}`, `\label{eq3.2}` (Section 3.2, Theorem 1, Appendix A.2):
  `tendsto_of_satisfiesEIMomentODEOn`, `theorem1_ctmc_limit_moments`,
  `theorem1_ctmc_parameter_recovery`.
* `\label{sec:complete}`, `\label{table1}`, `\label{fig2}` (Section 4.1):
  `abs_eiyExpectation_obsExposed_sub_le`, `abs_eiyExpectation_obsInfected_sub_le`,
  `abs_eiyExpectation_obsCrossMoment_sub_le`, `abs_eiyExpectation_obsIsolated_div_sub_le`,
  `section4_benchmark_limitMoments`, `theorem1_benchmark_nonvacuous`.
-/

public section

namespace Papers.arxiv_2403_18875

/-! ### Global Exponential Lyapunov Convergence and Theorem 1 (`\label{th3}`) on the CTMC -/

private theorem hasDerivAt_const_mul_exp_mul (c r t : ℝ) :
    HasDerivAt (fun u ↦ c * Real.exp (r * u)) (c * r * Real.exp (r * t)) t := by
  have hexp : HasDerivAt (fun u ↦ Real.exp (r * u)) (Real.exp (r * t) * (r * 1)) t :=
    HasDerivAt.exp ((hasDerivAt_id t).const_mul r)
  convert hexp.const_mul c using 1; ring

private theorem tendsto_const_mul_exp_neg_atTop (c : ℝ) {r : ℝ} (hr : r < 0) :
    Filter.Tendsto (fun t : ℝ ↦ c * Real.exp (r * t)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ ↦ r * t) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg hr Filter.tendsto_id
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul c

private theorem le_of_hasDerivWithinAt_nonpos {f f' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hnonpos : ∀ t : ℝ, 0 ≤ t → f' t ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    f t ≤ f 0 :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun x hx ↦ (hderiv x hx).continuousWithinAt)
    (fun x hx ↦ (hderiv x (interior_subset hx)).mono interior_subset)
    (fun x hx ↦ hnonpos x (interior_subset hx)) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht

private theorem ge_of_hasDerivWithinAt_nonneg {f f' : ℝ → ℝ}
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) :
    f 0 ≤ f t := by
  have h := le_of_hasDerivWithinAt_nonpos (f := fun u ↦ -f u) (f' := fun u ↦ -f' u)
    (fun u hu ↦ (hderiv u hu).neg) (fun u hu ↦ neg_nonpos.mpr (hnonneg u hu)) ht
  linarith

private theorem abs_sub_le_sqrt_mul_exp {x L D r t : ℝ} (hD : 0 ≤ D)
    (hbound : (x - L) ^ 2 ≤ D * Real.exp (-r * t)) :
    |x - L| ≤ Real.sqrt D * Real.exp (-(r / 2) * t) := by
  rw [← Real.sqrt_sq_eq_abs]
  calc
    Real.sqrt ((x - L) ^ 2) ≤ Real.sqrt (D * Real.exp (-r * t)) :=
      Real.sqrt_le_sqrt hbound
    _ = Real.sqrt D * Real.sqrt (Real.exp (-r * t)) := Real.sqrt_mul hD _
    _ = Real.sqrt D * Real.exp (-(r / 2) * t) := by
      congr 1
      rw [show -r * t = (-(r / 2) * t) + (-(r / 2) * t) by ring, Real.exp_add, ← sq,
        Real.sqrt_sq (Real.exp_pos _).le]

private theorem tendsto_of_sub_sq_le_mul_exp {f : ℝ → ℝ} {L D r : ℝ} (hD : 0 ≤ D) (hr : 0 < r)
    (hbound : ∀ t : ℝ, 0 ≤ t → (f t - L) ^ 2 ≤ D * Real.exp (-r * t)) :
    Filter.Tendsto f Filter.atTop (nhds L) := by
  have hlim := tendsto_const_mul_exp_neg_atTop (Real.sqrt D) (r := -(r / 2)) (by linarith)
  have h0 : Filter.Tendsto (fun t ↦ f t - L) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    exact abs_sub_le_sqrt_mul_exp hD (hbound t ht)
  simpa only [sub_add_cancel, zero_add] using h0.add (tendsto_const_nhds (x := L))

private theorem lyapunov_first_order_bound {lam mu alpha nu : ℝ}
    {mE mI mY mE2 mEI mI2 : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hlam_lt : lam < mu) (halpha : 0 < alpha)
    (hode : SatisfiesEIMomentODEOn lam mu alpha nu mE mI mY mE2 mEI mI2)
    {t : ℝ} (ht : 0 ≤ t) :
    alpha * (mE t - eiLimitExposed lam mu alpha nu) ^ 2 +
        mu * (mI t - eiLimitInfected lam mu alpha nu) ^ 2 ≤
      (alpha * (mE 0 - eiLimitExposed lam mu alpha nu) ^ 2 +
          mu * (mI 0 - eiLimitInfected lam mu alpha nu) ^ 2) *
        Real.exp (-(((mu - lam) / mu) * min alpha mu) * t) := by
  rw [satisfiesEIMomentODEOn_iff] at hode
  have hmu : 0 < mu := by linarith
  have hstat := stationary_algebra nu (ne_of_lt hlam_lt) (ne_of_gt halpha) (ne_of_gt hmu)
    (ne_of_gt (add_pos hmu halpha))
  set uE : ℝ → ℝ := fun s ↦ mE s - eiLimitExposed lam mu alpha nu
  set uI : ℝ → ℝ := fun s ↦ mI s - eiLimitInfected lam mu alpha nu
  set V1 : ℝ → ℝ := fun s ↦ alpha * (uE s) ^ 2 + mu * (uI s) ^ 2
  set c1 : ℝ := ((mu - lam) / mu) * min alpha mu
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt (fun u ↦ Real.exp (c1 * u) * V1 u)
      (Real.exp (c1 * s) * (c1 * V1 s + (2 * alpha * uE s * (-alpha * uE s + lam * uI s) +
        2 * mu * uI s * (alpha * uE s - mu * uI s)))) (Set.Ici 0) s := by
    intro s hs
    have h1 : HasDerivWithinAt uE (-alpha * uE s + lam * uI s) (Set.Ici 0) s :=
      ((hode s hs).1.sub_const _).congr_deriv (by dsimp only [uE, uI]; linarith [hstat.1])
    have h2 : HasDerivWithinAt uI (alpha * uE s - mu * uI s) (Set.Ici 0) s :=
      ((hode s hs).2.1.sub_const _).congr_deriv (by dsimp only [uE, uI]; linarith [hstat.2.1])
    have hV1 : HasDerivWithinAt V1 (2 * alpha * uE s * (-alpha * uE s + lam * uI s) +
        2 * mu * uI s * (alpha * uE s - mu * uI s)) (Set.Ici 0) s :=
      (((h1.pow 2).const_mul alpha).add ((h2.pow 2).const_mul mu)).congr_deriv (by ring)
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (c1 * u)) (c1 * Real.exp (c1 * s))
        (Set.Ici 0) s := by
      simpa only [one_mul] using (hasDerivAt_const_mul_exp_mul 1 c1 s).hasDerivWithinAt
    exact (hexp.mul hV1).congr_deriv (by ring)
  have hnonpos : ∀ s : ℝ, 0 ≤ s → Real.exp (c1 * s) * (c1 * V1 s +
      (2 * alpha * uE s * (-alpha * uE s + lam * uI s) +
        2 * mu * uI s * (alpha * uE s - mu * uI s))) ≤ 0 := by
    intro s _; have hmu_ne : mu ≠ 0 := ne_of_gt hmu
    have hid : 2 * alpha * uE s * (-alpha * uE s + lam * uI s) +
          2 * mu * uI s * (alpha * uE s - mu * uI s) =
        -((mu - lam) / mu) * (alpha ^ 2 * (uE s) ^ 2 + mu ^ 2 * (uI s) ^ 2) -
          ((mu + lam) / mu) * (alpha * uE s - mu * uI s) ^ 2 := by field_simp; ring
    have h1 := mul_le_mul_of_nonneg_right (min_le_left alpha mu)
      (by positivity : 0 ≤ alpha * (uE s) ^ 2)
    have h2 := mul_le_mul_of_nonneg_right (min_le_right alpha mu)
      (by positivity : 0 ≤ mu * (uI s) ^ 2)
    have hdom : min alpha mu * V1 s ≤ alpha ^ 2 * (uE s) ^ 2 + mu ^ 2 * (uI s) ^ 2 := by
      dsimp only [V1]; linarith
    have hp1 := mul_le_mul_of_nonneg_left hdom (div_pos (sub_pos.mpr hlam_lt) hmu).le
    have hp2 : 0 ≤ ((mu + lam) / mu) * (alpha * uE s - mu * uI s) ^ 2 :=
      mul_nonneg (div_nonneg (by linarith) hmu.le) (sq_nonneg _)
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    rw [hid]; dsimp only [c1]; linarith
  have hle := le_of_hasDerivWithinAt_nonpos hderiv hnonpos ht
  simp only [mul_zero, Real.exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-c1 * t)).le
  have hcancel : Real.exp (c1 * t) * V1 t * Real.exp (-c1 * t) = V1 t := by
    rw [mul_right_comm, ← Real.exp_add, show c1 * t + -c1 * t = 0 by ring, Real.exp_zero, one_mul]
  simpa only [hcancel] using hmul

private theorem isolated_div_sub_le_of_ode {lam mu alpha nu : ℝ}
    {mE mI mY mE2 mEI mI2 : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hlam_lt : lam < mu) (halpha : 0 < alpha)
    (hode : SatisfiesEIMomentODEOn lam mu alpha nu mE mI mY mE2 mEI mI2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      |mY t / t - eiLimitIsolatedRate lam mu alpha nu| ≤ C / t := by
  have hmu : 0 < mu := by linarith
  have hstat := stationary_algebra nu (ne_of_lt hlam_lt) (ne_of_gt halpha) (ne_of_gt hmu)
    (ne_of_gt (add_pos hmu halpha))
  set c1 : ℝ := ((mu - lam) / mu) * min alpha mu
  have hc1 : 0 < c1 := mul_pos (div_pos (sub_pos.mpr hlam_lt) hmu) (lt_min halpha hmu)
  set r : ℝ := c1 / 2; have hr : 0 < r := by positivity
  set V10 : ℝ := alpha * (mE 0 - eiLimitExposed lam mu alpha nu) ^ 2 +
    mu * (mI 0 - eiLimitInfected lam mu alpha nu) ^ 2
  have hV10 : 0 ≤ V10 := by positivity
  set M : ℝ := mu * Real.sqrt (V10 / mu)
  have huI_abs : ∀ s : ℝ, 0 ≤ s →
      |mu * (mI s - eiLimitInfected lam mu alpha nu)| ≤ M * Real.exp (-r * s) := by
    intro s hs
    have hV1 := lyapunov_first_order_bound hlam hlam_lt halpha hode hs
    have hsq : (mI s - eiLimitInfected lam mu alpha nu) ^ 2 ≤ (V10 / mu) * Real.exp (-c1 * s) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hmu]
      have : 0 ≤ alpha * (mE s - eiLimitExposed lam mu alpha nu) ^ 2 := by positivity
      linarith
    rw [abs_mul, abs_of_pos hmu]
    have hsqrt := abs_sub_le_sqrt_mul_exp (div_nonneg hV10 hmu.le) hsq
    have hrate : -(c1 / 2) * s = -r * s := rfl
    rw [hrate] at hsqrt
    simpa only [M, mul_assoc] using mul_le_mul_of_nonneg_left hsqrt hmu.le
  rw [satisfiesEIMomentODEOn_iff] at hode
  set g : ℝ → ℝ := fun u ↦ mY u - eiLimitIsolatedRate lam mu alpha nu * u
  have hg_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt g (mu * (mI s - eiLimitInfected lam mu alpha nu)) (Set.Ici 0) s :=
    fun s hs ↦
      ((hode s hs).2.2.1.sub (((hasDerivAt_id s).const_mul _).hasDerivWithinAt)).congr_deriv
        (by linarith [hstat.2.2.1])
  have hexp_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt (fun u ↦ (M / r) * Real.exp (-r * u)) (-M * Real.exp (-r * s))
        (Set.Ici 0) s := fun s _ ↦
    (hasDerivAt_const_mul_exp_mul (M / r) (-r) s).hasDerivWithinAt.congr_deriv
      (by have hr_ne : r ≠ 0 := ne_of_gt hr; field_simp)
  have hg_bound : ∀ t : ℝ, 0 ≤ t → |g t - g 0| ≤ M / r := by
    intro t ht
    have hup := le_of_hasDerivWithinAt_nonpos (f := fun u ↦ g u + (M / r) * Real.exp (-r * u))
      (fun s hs ↦ (hg_deriv s hs).add (hexp_deriv s hs))
      (fun s hs ↦ by linarith [(abs_le.mp (huI_abs s hs)).2]) ht
    have hlo := ge_of_hasDerivWithinAt_nonneg (f := fun u ↦ g u - (M / r) * Real.exp (-r * u))
      (fun s hs ↦ (hg_deriv s hs).sub (hexp_deriv s hs))
      (fun s hs ↦ by linarith [(abs_le.mp (huI_abs s hs)).1]) ht
    simp only [mul_zero, Real.exp_zero, mul_one] at hup hlo
    have hM_nn : 0 ≤ M := by positivity
    have hexp_nn : 0 ≤ (M / r) * Real.exp (-r * t) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hC_nn : 0 ≤ |g 0| + M / r := by
    have hM_nn : 0 ≤ M := by positivity
    positivity
  refine ⟨|g 0| + M / r, hC_nn, fun t ht ↦ ?_⟩
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hrew : mY t / t - eiLimitIsolatedRate lam mu alpha nu = g t / t := by
    dsimp only [g]; field_simp
  rw [hrew, abs_div, abs_of_pos ht]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have htri := abs_add_le (g t - g 0) (g 0); rw [sub_add_cancel] at htri
  linarith [hg_bound t ht.le]

private theorem tendsto_isolated_div_of_ode {lam mu alpha nu : ℝ}
    {mE mI mY mE2 mEI mI2 : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hlam_lt : lam < mu) (halpha : 0 < alpha)
    (hode : SatisfiesEIMomentODEOn lam mu alpha nu mE mI mY mE2 mEI mI2) :
    Filter.Tendsto (fun t ↦ mY t / t) Filter.atTop
      (nhds (eiLimitIsolatedRate lam mu alpha nu)) := by
  obtain ⟨C, _, hC⟩ := isolated_div_sub_le_of_ode hlam hlam_lt halpha hode
  have hsub_zero : Filter.Tendsto (fun t : ℝ ↦ mY t / t - eiLimitIsolatedRate lam mu alpha nu)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := C).div_atTop Filter.tendsto_id)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]; exact hC t ht
  simpa only [sub_add_cancel, zero_add] using
    hsub_zero.add (tendsto_const_nhds (x := eiLimitIsolatedRate lam mu alpha nu))

private theorem lyapunov_V2_hom_le {lam mu alpha : ℝ}
    (hlam : 0 ≤ lam) (hlam_lt : lam < mu) (halpha : 0 < alpha) (v1 v2 v3 : ℝ) :
    2 * alpha ^ 2 * v1 * (-2 * alpha * v1 + 2 * lam * v2) +
        4 * alpha * mu * v2 * (alpha * v1 - (mu + alpha) * v2 + lam * v3) +
        2 * mu ^ 2 * v3 * (2 * alpha * v2 - 2 * mu * v3) ≤
      -2 * (((mu - lam) / mu) * min alpha mu) *
        (alpha ^ 2 * v1 ^ 2 + 2 * alpha * mu * v2 ^ 2 + mu ^ 2 * v3 ^ 2) := by
  have hmu : 0 < mu := by linarith
  have hmu_ne : mu ≠ 0 := ne_of_gt hmu
  have hhom_id : 2 * alpha ^ 2 * v1 * (-2 * alpha * v1 + 2 * lam * v2) +
        4 * alpha * mu * v2 * (alpha * v1 - (mu + alpha) * v2 + lam * v3) +
        2 * mu ^ 2 * v3 * (2 * alpha * v2 - 2 * mu * v3) =
      -(2 * (mu - lam) / mu) *
          (alpha ^ 3 * v1 ^ 2 + alpha * mu * (alpha + mu) * v2 ^ 2 + mu ^ 3 * v3 ^ 2) -
        (2 * (mu + lam) / mu) *
          (alpha * (alpha * v1 - mu * v2) ^ 2 + mu * (alpha * v2 - mu * v3) ^ 2) := by
    field_simp; ring
  have h1 := mul_le_mul_of_nonneg_right (min_le_left alpha mu) (by positivity : 0 ≤
    alpha ^ 2 * v1 ^ 2)
  have h2 := mul_le_mul_of_nonneg_right
    (by linarith [min_le_left alpha mu, min_le_right alpha mu] : 2 * min alpha mu ≤ alpha + mu)
    (by positivity : 0 ≤ alpha * mu * v2 ^ 2)
  have h3 := mul_le_mul_of_nonneg_right (min_le_right alpha mu) (by positivity : 0 ≤
    mu ^ 2 * v3 ^ 2)
  have hdom : min alpha mu * (alpha ^ 2 * v1 ^ 2 + 2 * alpha * mu * v2 ^ 2 + mu ^ 2 * v3 ^ 2) ≤
      alpha ^ 3 * v1 ^ 2 + alpha * mu * (alpha + mu) * v2 ^ 2 + mu ^ 3 * v3 ^ 2 := by linarith
  have hp1 := mul_le_mul_of_nonneg_left hdom
    (div_pos (by linarith : 0 < 2 * (mu - lam)) hmu).le
  have hp2 : 0 ≤ (2 * (mu + lam) / mu) *
      (alpha * (alpha * v1 - mu * v2) ^ 2 + mu * (alpha * v2 - mu * v3) ^ 2) :=
    mul_nonneg (div_nonneg (by linarith) hmu.le) (by positivity)
  rw [hhom_id]
  have hrw : 2 * (((mu - lam) / mu) * min alpha mu) *
      (alpha ^ 2 * v1 ^ 2 + 2 * alpha * mu * v2 ^ 2 + mu ^ 2 * v3 ^ 2) =
      (2 * (mu - lam) / mu) *
        (min alpha mu * (alpha ^ 2 * v1 ^ 2 + 2 * alpha * mu * v2 ^ 2 + mu ^ 2 * v3 ^ 2)) := by
    ring
  linarith

private theorem lyapunov_V2_force_le {lam mu alpha nu c1 D1 e : ℝ}
    (halpha : 0 < alpha) (hmu : 0 < mu) (hc1 : 0 < c1)
    {uE uI v1 v2 v3 : ℝ} (hE : uE ^ 2 ≤ D1 * e) (hI : uI ^ 2 ≤ D1 * e) :
    2 * alpha ^ 2 * v1 * ((2 * nu + alpha) * uE + lam * uI) +
        4 * alpha * mu * v2 * (-alpha * uE + nu * uI) +
        2 * mu ^ 2 * v3 * (alpha * uE + mu * uI) ≤
      c1 * (alpha ^ 2 * v1 ^ 2 + 2 * alpha * mu * v2 ^ 2 + mu ^ 2 * v3 ^ 2) +
        ((alpha ^ 2 * (2 * ((2 * nu + alpha) ^ 2 + lam ^ 2) * D1) +
          2 * alpha * mu * (2 * ((-alpha) ^ 2 + nu ^ 2) * D1) +
          mu ^ 2 * (2 * (alpha ^ 2 + mu ^ 2) * D1)) / c1) * e := by
  have hyoung : ∀ (w v f : ℝ), 0 ≤ w → 2 * w * v * f ≤ c1 * (w * v ^ 2) + w * f ^ 2 / c1 := by
    intro w v f hw
    have hsq : 0 ≤ w * (c1 * v - f) ^ 2 := mul_nonneg hw (sq_nonneg _)
    have hdiv := div_le_div_of_nonneg_right
      (by nlinarith : 2 * w * v * f * c1 ≤ (c1 * (w * v ^ 2)) * c1 + w * f ^ 2) hc1.le
    have hc1_ne : c1 ≠ 0 := ne_of_gt hc1; field_simp at hdiv ⊢; linarith
  have hlin : ∀ a b : ℝ, (a * uE + b * uI) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) * D1 * e := fun a b ↦ by
    have h1 : (a * uE + b * uI) ^ 2 ≤ 2 * (a ^ 2 * uE ^ 2 + b ^ 2 * uI ^ 2) := by
      nlinarith [sq_nonneg (a * uE - b * uI)]
    linarith [mul_le_mul_of_nonneg_left hE (sq_nonneg a),
      mul_le_mul_of_nonneg_left hI (sq_nonneg b)]
  have hy1 := hyoung (alpha ^ 2) v1 ((2 * nu + alpha) * uE + lam * uI) (by positivity)
  have hy2 := hyoung (2 * alpha * mu) v2 (-alpha * uE + nu * uI) (by positivity)
  have hy3 := hyoung (mu ^ 2) v3 (alpha * uE + mu * uI) (by positivity)
  have hf1 := mul_le_mul_of_nonneg_left (hlin (2 * nu + alpha) lam) (by positivity : 0 ≤ alpha ^ 2)
  have hf2 := mul_le_mul_of_nonneg_left (hlin (-alpha) nu) (by positivity : 0 ≤ 2 * alpha * mu)
  have hf3 := mul_le_mul_of_nonneg_left (hlin alpha mu) (by positivity : 0 ≤ mu ^ 2)
  have hsum := div_le_div_of_nonneg_right (add_le_add (add_le_add hf1 hf2) hf3) hc1.le
  have hrw1 : (alpha ^ 2 * ((2 * nu + alpha) * uE + lam * uI) ^ 2 +
      2 * alpha * mu * (-alpha * uE + nu * uI) ^ 2 + mu ^ 2 * (alpha * uE + mu * uI) ^ 2) / c1 =
      alpha ^ 2 * ((2 * nu + alpha) * uE + lam * uI) ^ 2 / c1 +
      2 * alpha * mu * (-alpha * uE + nu * uI) ^ 2 / c1 +
      mu ^ 2 * (alpha * uE + mu * uI) ^ 2 / c1 := by ring
  have hrw2 : (alpha ^ 2 * (2 * ((2 * nu + alpha) ^ 2 + lam ^ 2) * D1 * e) +
      2 * alpha * mu * (2 * ((-alpha) ^ 2 + nu ^ 2) * D1 * e) +
      mu ^ 2 * (2 * (alpha ^ 2 + mu ^ 2) * D1 * e)) / c1 =
      ((alpha ^ 2 * (2 * ((2 * nu + alpha) ^ 2 + lam ^ 2) * D1) +
        2 * alpha * mu * (2 * ((-alpha) ^ 2 + nu ^ 2) * D1) +
        mu ^ 2 * (2 * (alpha ^ 2 + mu ^ 2) * D1)) / c1) * e := by ring
  linarith

private theorem lyapunov_second_order_bound {lam mu alpha nu : ℝ}
    {mE mI mY mE2 mEI mI2 : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hlam_lt : lam < mu) (halpha : 0 < alpha)
    (hode : SatisfiesEIMomentODEOn lam mu alpha nu mE mI mY mE2 mEI mI2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      alpha ^ 2 * (mE2 t - eiLimitExposedSq lam mu alpha nu) ^ 2 +
          2 * alpha * mu * (mEI t - eiLimitCrossMoment lam mu alpha nu) ^ 2 +
          mu ^ 2 * (mI2 t - eiLimitInfectedSq lam mu alpha nu) ^ 2 ≤
        K * Real.exp (-((((mu - lam) / mu) * min alpha mu) / 2) * t) := by
  have hmu : 0 < mu := by linarith
  have hstat := stationary_algebra nu (ne_of_lt hlam_lt) (ne_of_gt halpha) (ne_of_gt hmu)
    (ne_of_gt (add_pos hmu halpha))
  set uE : ℝ → ℝ := fun s ↦ mE s - eiLimitExposed lam mu alpha nu
  set uI : ℝ → ℝ := fun s ↦ mI s - eiLimitInfected lam mu alpha nu
  set v1 : ℝ → ℝ := fun s ↦ mE2 s - eiLimitExposedSq lam mu alpha nu
  set v2 : ℝ → ℝ := fun s ↦ mEI s - eiLimitCrossMoment lam mu alpha nu
  set v3 : ℝ → ℝ := fun s ↦ mI2 s - eiLimitInfectedSq lam mu alpha nu
  set V2 : ℝ → ℝ := fun s ↦ alpha ^ 2 * (v1 s) ^ 2 + 2 * alpha * mu * (v2 s) ^ 2 +
    mu ^ 2 * (v3 s) ^ 2
  set c1 : ℝ := ((mu - lam) / mu) * min alpha mu
  have hc1 : 0 < c1 := mul_pos (div_pos (sub_pos.mpr hlam_lt) hmu) (lt_min halpha hmu)
  set gam : ℝ := c1 / 2; have hgam : 0 < gam := by positivity
  set D1 : ℝ := (alpha * (uE 0) ^ 2 + mu * (uI 0) ^ 2) / min alpha mu
  have hD1 : 0 ≤ D1 := div_nonneg (by positivity) (lt_min halpha hmu).le
  have hu_sq : ∀ s : ℝ, 0 ≤ s →
      (uE s) ^ 2 ≤ D1 * Real.exp (-c1 * s) ∧ (uI s) ^ 2 ≤ D1 * Real.exp (-c1 * s) := by
    intro s hs
    have hV1 := lyapunov_first_order_bound hlam hlam_lt halpha hode hs
    have hmp : 0 < min alpha mu := lt_min halpha hmu
    have hrw : D1 * Real.exp (-c1 * s) =
        (alpha * (uE 0) ^ 2 + mu * (uI 0) ^ 2) * Real.exp (-c1 * s) / min alpha mu := by
      dsimp only [D1]; ring
    refine ⟨?_, ?_⟩
    · rw [hrw, le_div_iff₀ hmp]
      have h1 : (uE s) ^ 2 * min alpha mu ≤ alpha * (uE s) ^ 2 := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right (min_le_left alpha mu) (sq_nonneg _)
      have h2 : 0 ≤ mu * (uI s) ^ 2 := by positivity
      linarith
    · rw [hrw, le_div_iff₀ hmp]
      have h1 : (uI s) ^ 2 * min alpha mu ≤ mu * (uI s) ^ 2 := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right (min_le_right alpha mu) (sq_nonneg _)
      have h2 : 0 ≤ alpha * (uE s) ^ 2 := by positivity
      linarith
  rw [satisfiesEIMomentODEOn_iff] at hode
  set f1 : ℝ → ℝ := fun s ↦ (2 * nu + alpha) * uE s + lam * uI s
  set f2 : ℝ → ℝ := fun s ↦ -alpha * uE s + nu * uI s
  set f3 : ℝ → ℝ := fun s ↦ alpha * uE s + mu * uI s
  set F0 : ℝ := (alpha ^ 2 * (2 * ((2 * nu + alpha) ^ 2 + lam ^ 2) * D1) +
    2 * alpha * mu * (2 * ((-alpha) ^ 2 + nu ^ 2) * D1) +
    mu ^ 2 * (2 * (alpha ^ 2 + mu ^ 2) * D1)) / c1
  have hF0 : 0 ≤ F0 := by positivity
  set W : ℝ → ℝ := fun s ↦ Real.exp (gam * s) * V2 s + (F0 / gam) * Real.exp (-gam * s)
  have hW_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt W
      (Real.exp (gam * s) * (gam * V2 s +
        (2 * alpha ^ 2 * v1 s * (f1 s - 2 * alpha * v1 s + 2 * lam * v2 s) +
          4 * alpha * mu * v2 s * (f2 s + alpha * v1 s - (mu + alpha) * v2 s + lam * v3 s) +
          2 * mu ^ 2 * v3 s * (f3 s + 2 * alpha * v2 s - 2 * mu * v3 s))) -
        F0 * Real.exp (-gam * s)) (Set.Ici 0) s := by
    intro s hs
    have hv1 : HasDerivWithinAt v1 (f1 s - 2 * alpha * v1 s + 2 * lam * v2 s) (Set.Ici 0) s :=
      ((hode s hs).2.2.2.1.sub_const _).congr_deriv
        (by dsimp only [f1, uE, uI, v1, v2]; linarith [hstat.2.2.2.1])
    have hv2 : HasDerivWithinAt v2
        (f2 s + alpha * v1 s - (mu + alpha) * v2 s + lam * v3 s) (Set.Ici 0) s :=
      ((hode s hs).2.2.2.2.1.sub_const _).congr_deriv
        (by dsimp only [f2, uE, uI, v1, v2, v3]; linarith [hstat.2.2.2.2.1])
    have hv3 : HasDerivWithinAt v3 (f3 s + 2 * alpha * v2 s - 2 * mu * v3 s) (Set.Ici 0) s :=
      ((hode s hs).2.2.2.2.2.sub_const _).congr_deriv
        (by dsimp only [f3, uE, uI, v2, v3]; linarith [hstat.2.2.2.2.2])
    have hV2 : HasDerivWithinAt V2
        (2 * alpha ^ 2 * v1 s * (f1 s - 2 * alpha * v1 s + 2 * lam * v2 s) +
          4 * alpha * mu * v2 s * (f2 s + alpha * v1 s - (mu + alpha) * v2 s + lam * v3 s) +
          2 * mu ^ 2 * v3 s * (f3 s + 2 * alpha * v2 s - 2 * mu * v3 s)) (Set.Ici 0) s :=
      ((((hv1.pow 2).const_mul (alpha ^ 2)).add ((hv2.pow 2).const_mul (2 * alpha * mu))).add
        ((hv3.pow 2).const_mul (mu ^ 2))).congr_deriv (by ring)
    have hexp1 : HasDerivWithinAt (fun u ↦ Real.exp (gam * u)) (gam * Real.exp (gam * s))
        (Set.Ici 0) s := by
      simpa only [one_mul] using (hasDerivAt_const_mul_exp_mul 1 gam s).hasDerivWithinAt
    have hexp2 : HasDerivWithinAt (fun u ↦ (F0 / gam) * Real.exp (-gam * u))
        (-F0 * Real.exp (-gam * s)) (Set.Ici 0) s :=
      (hasDerivAt_const_mul_exp_mul (F0 / gam) (-gam) s).hasDerivWithinAt.congr_deriv
        (by have hgn : gam ≠ 0 := ne_of_gt hgam; field_simp)
    exact ((hexp1.mul hV2).add hexp2).congr_deriv (by ring)
  have hW_nonpos : ∀ s : ℝ, 0 ≤ s → Real.exp (gam * s) * (gam * V2 s +
      (2 * alpha ^ 2 * v1 s * (f1 s - 2 * alpha * v1 s + 2 * lam * v2 s) +
        4 * alpha * mu * v2 s * (f2 s + alpha * v1 s - (mu + alpha) * v2 s + lam * v3 s) +
        2 * mu ^ 2 * v3 s * (f3 s + 2 * alpha * v2 s - 2 * mu * v3 s))) -
      F0 * Real.exp (-gam * s) ≤ 0 := by
    intro s hs
    have hhom := lyapunov_V2_hom_le hlam hlam_lt halpha (v1 s) (v2 s) (v3 s)
    obtain ⟨hE, hI⟩ := hu_sq s hs
    have hfrc := lyapunov_V2_force_le (lam := lam) (nu := nu) (v1 := v1 s) (v2 := v2 s)
      (v3 := v3 s) halpha hmu hc1 hE hI
    have hV2_nn : 0 ≤ V2 s := by dsimp only [V2]; positivity
    have hgam_le : gam * V2 s ≤ c1 * V2 s :=
      mul_le_mul_of_nonneg_right (by dsimp only [gam]; linarith) hV2_nn
    have hsplit : 2 * alpha ^ 2 * v1 s * (f1 s - 2 * alpha * v1 s + 2 * lam * v2 s) +
          4 * alpha * mu * v2 s * (f2 s + alpha * v1 s - (mu + alpha) * v2 s + lam * v3 s) +
          2 * mu ^ 2 * v3 s * (f3 s + 2 * alpha * v2 s - 2 * mu * v3 s) =
        (2 * alpha ^ 2 * v1 s * (-2 * alpha * v1 s + 2 * lam * v2 s) +
          4 * alpha * mu * v2 s * (alpha * v1 s - (mu + alpha) * v2 s + lam * v3 s) +
          2 * mu ^ 2 * v3 s * (2 * alpha * v2 s - 2 * mu * v3 s)) +
        (2 * alpha ^ 2 * v1 s * f1 s + 4 * alpha * mu * v2 s * f2 s +
          2 * mu ^ 2 * v3 s * f3 s) := by ring
    have hinner : gam * V2 s + (2 * alpha ^ 2 * v1 s * (f1 s - 2 * alpha * v1 s + 2 * lam * v2 s) +
        4 * alpha * mu * v2 s * (f2 s + alpha * v1 s - (mu + alpha) * v2 s + lam * v3 s) +
        2 * mu ^ 2 * v3 s * (f3 s + 2 * alpha * v2 s - 2 * mu * v3 s)) ≤
      F0 * Real.exp (-c1 * s) := by rw [hsplit]; linarith
    have hmul := mul_le_mul_of_nonneg_left hinner (Real.exp_pos (gam * s)).le
    have hexp_eq : Real.exp (gam * s) * (F0 * Real.exp (-c1 * s)) = F0 * Real.exp (-gam * s) := by
      rw [mul_left_comm, ← Real.exp_add, show gam * s + -c1 * s =
        -gam * s by dsimp only [gam]; ring]
    linarith
  refine ⟨V2 0 + F0 / gam, by dsimp only [V2]; positivity, fun t ht ↦ ?_⟩
  have hle := le_of_hasDerivWithinAt_nonpos hW_deriv hW_nonpos ht
  have hbound : Real.exp (gam * t) * V2 t ≤ V2 0 + F0 / gam := by
    have hterm : 0 ≤ (F0 / gam) * Real.exp (-gam * t) := by positivity
    dsimp only [W] at hle; simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at hle; linarith
  have hmul := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-gam * t)).le
  have hcancel : Real.exp (gam * t) * V2 t * Real.exp (-gam * t) = V2 t := by
    rw [mul_right_comm, ← Real.exp_add, show gam * t + -gam * t = 0 by ring, Real.exp_zero, one_mul]
  simpa only [hcancel, V2, v1, v2, v3, gam, c1] using hmul

/-- Global exponential Lyapunov convergence for every solution of the six-dimensional moment ODE
system `SatisfiesEIMomentODEOn` under $0 \le \lambda < \mu$ and $\alpha > 0$ (for any
$\nu \in \mathbb{R}$): all six moment trajectories converge as $t \to +\infty$ to their stationary
limits $(E^*, I^*, N^\star, (E^2)^*, R^*, (I^2)^*)$ under standard Lean axioms. -/
theorem tendsto_of_satisfiesEIMomentODEOn {lam mu alpha nu : ℝ}
    {mE mI mY mE2 mEI mI2 : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hlam_lt : lam < mu) (halpha : 0 < alpha)
    (hode : SatisfiesEIMomentODEOn lam mu alpha nu mE mI mY mE2 mEI mI2) :
    Filter.Tendsto mE Filter.atTop (nhds (eiLimitExposed lam mu alpha nu)) ∧
      Filter.Tendsto mI Filter.atTop (nhds (eiLimitInfected lam mu alpha nu)) ∧
      Filter.Tendsto (fun t ↦ mY t / t) Filter.atTop
        (nhds (eiLimitIsolatedRate lam mu alpha nu)) ∧
      Filter.Tendsto mE2 Filter.atTop (nhds (eiLimitExposedSq lam mu alpha nu)) ∧
      Filter.Tendsto mEI Filter.atTop (nhds (eiLimitCrossMoment lam mu alpha nu)) ∧
      Filter.Tendsto mI2 Filter.atTop (nhds (eiLimitInfectedSq lam mu alpha nu)) := by
  have hmu : 0 < mu := by linarith
  have hc1 : 0 < ((mu - lam) / mu) * min alpha mu :=
    mul_pos (div_pos (sub_pos.mpr hlam_lt) hmu) (lt_min halpha hmu)
  have hgam : 0 < (((mu - lam) / mu) * min alpha mu) / 2 := by positivity
  set V10 : ℝ := alpha * (mE 0 - eiLimitExposed lam mu alpha nu) ^ 2 +
    mu * (mI 0 - eiLimitInfected lam mu alpha nu) ^ 2
  have hV10 : 0 ≤ V10 := by positivity
  obtain ⟨K, hK, hV2⟩ := lyapunov_second_order_bound hlam hlam_lt halpha hode
  refine ⟨?_, ?_, tendsto_isolated_div_of_ode hlam hlam_lt halpha hode, ?_, ?_, ?_⟩
  · refine tendsto_of_sub_sq_le_mul_exp (D := V10 / alpha) (by positivity) hc1 fun t ht ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ halpha]
    linarith [lyapunov_first_order_bound hlam hlam_lt halpha hode ht,
      show 0 ≤ mu * (mI t - eiLimitInfected lam mu alpha nu) ^ 2 by positivity]
  · refine tendsto_of_sub_sq_le_mul_exp (D := V10 / mu) (by positivity) hc1 fun t ht ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hmu]
    linarith [lyapunov_first_order_bound hlam hlam_lt halpha hode ht,
      show 0 ≤ alpha * (mE t - eiLimitExposed lam mu alpha nu) ^ 2 by positivity]
  · refine tendsto_of_sub_sq_le_mul_exp (D := K / alpha ^ 2) (by positivity) hgam fun t ht ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < alpha ^ 2)]
    linarith [hV2 t ht,
      show 0 ≤ 2 * alpha * mu * (mEI t - eiLimitCrossMoment lam mu alpha nu) ^ 2 by positivity,
      show 0 ≤ mu ^ 2 * (mI2 t - eiLimitInfectedSq lam mu alpha nu) ^ 2 by positivity]
  · refine tendsto_of_sub_sq_le_mul_exp (D := K / (2 * alpha * mu)) (by positivity) hgam
      fun t ht ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * alpha * mu)]
    linarith [hV2 t ht,
      show 0 ≤ alpha ^ 2 * (mE2 t - eiLimitExposedSq lam mu alpha nu) ^ 2 by positivity,
      show 0 ≤ mu ^ 2 * (mI2 t - eiLimitInfectedSq lam mu alpha nu) ^ 2 by positivity]
  · refine tendsto_of_sub_sq_le_mul_exp (D := K / mu ^ 2) (by positivity) hgam fun t ht ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < mu ^ 2)]
    linarith [hV2 t ht,
      show 0 ≤ alpha ^ 2 * (mE2 t - eiLimitExposedSq lam mu alpha nu) ^ 2 by positivity,
      show 0 ≤ 2 * alpha * mu * (mEI t - eiLimitCrossMoment lam mu alpha nu) ^ 2 by positivity]

/-- **Theorem 1 (`\label{th3}`) CTMC limit moments**: for $0 \le \lambda < \mu$, $\alpha > 0$,
$\nu \ge 0$, and any initial state $s = (e_0, i_0, y_0) \in \mathbb{N}^3$, the actual CTMC
semigroup expectations `eiyExpectation` converge as $t \to +\infty$ to the stationary limit moments
$(E^*, I^*, N^\star, R^*, (E^2)^*, (I^2)^*)$ under standard Lean axioms. -/
theorem theorem1_ctmc_limit_moments {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hlam_lt : lam < mu) (halpha : 0 < alpha) (hnu : 0 ≤ nu)
    (s : ℕ × ℕ × ℕ) :
    Filter.Tendsto (fun t ↦ eiyExpectation lam mu alpha nu obsExposed t s)
        Filter.atTop (nhds (eiLimitExposed lam mu alpha nu)) ∧
      Filter.Tendsto (fun t ↦ eiyExpectation lam mu alpha nu obsInfected t s)
        Filter.atTop (nhds (eiLimitInfected lam mu alpha nu)) ∧
      Filter.Tendsto (fun t ↦ eiyExpectation lam mu alpha nu obsIsolated t s / t)
        Filter.atTop (nhds (eiLimitIsolatedRate lam mu alpha nu)) ∧
      Filter.Tendsto (fun t ↦ eiyExpectation lam mu alpha nu obsExposedInfected t s)
        Filter.atTop (nhds (eiLimitCrossMoment lam mu alpha nu)) ∧
      Filter.Tendsto (fun t ↦ eiyExpectation lam mu alpha nu obsExposedSq t s)
        Filter.atTop (nhds (eiLimitExposedSq lam mu alpha nu)) ∧
      Filter.Tendsto (fun t ↦ eiyExpectation lam mu alpha nu obsInfectedSq t s)
        Filter.atTop (nhds (eiLimitInfectedSq lam mu alpha nu)) := by
  have hmu : 0 ≤ mu := by linarith
  have hode := satisfiesEIMomentODEOn_eiyExpectation hlam hmu halpha.le hnu s
  obtain ⟨hE, hI, hY, hE2, hEI, hI2⟩ := tendsto_of_satisfiesEIMomentODEOn hlam hlam_lt halpha hode
  exact ⟨hE, hI, hY, hEI, hE2, hI2⟩

/-- **Theorem 1 (`\label{th3}`, Eq. (3.2)) end-to-end CTMC parameter recovery**: for
$0 \le \lambda < \mu$, $\alpha > 0$, $\nu > 0$, and any initial state
$s = (e_0, i_0, y_0) \in \mathbb{N}^3$, the actual CTMC expectations converge as $t \to +\infty$
to $(E^*, I^*, N^\star, R^*)$, the closed-form estimators evaluated at $(E^*, I^*, N^\star, R^*)$
recover $(\lambda, \mu, \alpha, \nu)$, and the finite-horizon plug-in estimators evaluated along
$t \to +\infty$ on `eiyExpectation` converge to $(\lambda, \mu, \alpha, \nu)$ under standard Lean
axioms. -/
theorem theorem1_ctmc_parameter_recovery {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hlam_lt : lam < mu) (halpha : 0 < alpha) (hnu : 0 < nu)
    (s : ℕ × ℕ × ℕ) :
    Filter.Tendsto (fun t ↦ eiyExpectation lam mu alpha nu obsExposed t s)
        Filter.atTop (nhds (eiLimitExposed lam mu alpha nu)) ∧
      Filter.Tendsto (fun t ↦ eiyExpectation lam mu alpha nu obsInfected t s)
        Filter.atTop (nhds (eiLimitInfected lam mu alpha nu)) ∧
      Filter.Tendsto (fun t ↦ eiyExpectation lam mu alpha nu obsIsolated t s / t)
        Filter.atTop (nhds (eiLimitIsolatedRate lam mu alpha nu)) ∧
      Filter.Tendsto (fun t ↦ eiyExpectation lam mu alpha nu obsExposedInfected t s)
        Filter.atTop (nhds (eiLimitCrossMoment lam mu alpha nu)) ∧
      estimateLambda (eiLimitExposed lam mu alpha nu) (eiLimitInfected lam mu alpha nu)
        (eiLimitIsolatedRate lam mu alpha nu) (eiLimitCrossMoment lam mu alpha nu) = lam ∧
      estimateMu (eiLimitInfected lam mu alpha nu)
        (eiLimitIsolatedRate lam mu alpha nu) = mu ∧
      estimateAlpha (eiLimitExposed lam mu alpha nu)
        (eiLimitIsolatedRate lam mu alpha nu) = alpha ∧
      estimateNu (eiLimitExposed lam mu alpha nu) (eiLimitInfected lam mu alpha nu)
        (eiLimitIsolatedRate lam mu alpha nu) (eiLimitCrossMoment lam mu alpha nu) = nu ∧
      Filter.Tendsto (fun t ↦ estimateLambda
          (eiyExpectation lam mu alpha nu obsExposed t s)
          (eiyExpectation lam mu alpha nu obsInfected t s)
          (eiyExpectation lam mu alpha nu obsIsolated t s / t)
          (eiyExpectation lam mu alpha nu obsExposedInfected t s))
        Filter.atTop (nhds lam) ∧
      Filter.Tendsto (fun t ↦ estimateMu
          (eiyExpectation lam mu alpha nu obsInfected t s)
          (eiyExpectation lam mu alpha nu obsIsolated t s / t))
        Filter.atTop (nhds mu) ∧
      Filter.Tendsto (fun t ↦ estimateAlpha
          (eiyExpectation lam mu alpha nu obsExposed t s)
          (eiyExpectation lam mu alpha nu obsIsolated t s / t))
        Filter.atTop (nhds alpha) ∧
      Filter.Tendsto (fun t ↦ estimateNu
          (eiyExpectation lam mu alpha nu obsExposed t s)
          (eiyExpectation lam mu alpha nu obsInfected t s)
          (eiyExpectation lam mu alpha nu obsIsolated t s / t)
          (eiyExpectation lam mu alpha nu obsExposedInfected t s))
        Filter.atTop (nhds nu) := by
  have hmu : 0 < mu := by linarith
  obtain ⟨hE, hI, hY, hEI, _, _⟩ := theorem1_ctmc_limit_moments hlam hlam_lt halpha hnu.le s
  obtain ⟨rL, rM, rA, rN⟩ := theorem1_moment_parameter_recovery hlam_lt hmu halpha hnu
  obtain ⟨tL, tM, tA, tN⟩ := tendsto_moment_estimators hlam_lt hmu halpha hnu hE hI hY hEI
  exact ⟨hE, hI, hY, hEI, rL, rM, rA, rN, tL, tM, tA, tN⟩

/-! ### Section 4.1: CTMC Horizon-Truncation Error Bounds and Numerical Benchmarks -/

/-- **Section 4.1 (`\label{sec:complete}`) exponential truncation bound for $\mathbb{E}[E_t]$**:
for $0 \le \lambda < \mu$, $\alpha > 0$, $\nu \ge 0$, and any initial state $s \in \mathbb{N}^3$,
the CTMC exposed-population expectation satisfies
$|\mathbb{E}_s[E_t] - E^*| \le D \exp\left(-\frac{(\mu - \lambda)\min(\alpha,\mu)}{2\mu} t\right)$
for all $t \ge 0$. -/
theorem abs_eiyExpectation_obsExposed_sub_le {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hlam_lt : lam < mu) (halpha : 0 < alpha) (hnu : 0 ≤ nu)
    (s : ℕ × ℕ × ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 ≤ t →
      |eiyExpectation lam mu alpha nu obsExposed t s - eiLimitExposed lam mu alpha nu| ≤
        D * Real.exp (-(((mu - lam) / mu) * min alpha mu / 2) * t) := by
  have hmu : 0 < mu := by linarith
  have hode := satisfiesEIMomentODEOn_eiyExpectation hlam hmu.le halpha.le hnu s
  set V10 : ℝ :=
    alpha * (eiyExpectation lam mu alpha nu obsExposed 0 s - eiLimitExposed lam mu alpha nu) ^ 2 +
      mu * (eiyExpectation lam mu alpha nu obsInfected 0 s - eiLimitInfected lam mu alpha nu) ^ 2
  have hV10 : 0 ≤ V10 := by positivity
  refine ⟨Real.sqrt (V10 / alpha), Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  have hsq : (eiyExpectation lam mu alpha nu obsExposed t s -
      eiLimitExposed lam mu alpha nu) ^ 2 ≤
      (V10 / alpha) * Real.exp (-(((mu - lam) / mu) * min alpha mu) * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ halpha]
    linarith [lyapunov_first_order_bound hlam hlam_lt halpha hode ht,
      show 0 ≤ mu * (eiyExpectation lam mu alpha nu obsInfected t s -
        eiLimitInfected lam mu alpha nu) ^ 2 by positivity]
  exact abs_sub_le_sqrt_mul_exp (div_nonneg hV10 halpha.le) hsq

/-- **Section 4.1 (`\label{sec:complete}`) exponential truncation bound for $\mathbb{E}[I_t]$**:
for $0 \le \lambda < \mu$, $\alpha > 0$, $\nu \ge 0$, and any initial state $s \in \mathbb{N}^3$,
the CTMC infected-population expectation satisfies
$|\mathbb{E}_s[I_t] - I^*| \le D \exp\left(-\frac{(\mu - \lambda)\min(\alpha,\mu)}{2\mu} t\right)$
for all $t \ge 0$. -/
theorem abs_eiyExpectation_obsInfected_sub_le {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hlam_lt : lam < mu) (halpha : 0 < alpha) (hnu : 0 ≤ nu)
    (s : ℕ × ℕ × ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 ≤ t →
      |eiyExpectation lam mu alpha nu obsInfected t s - eiLimitInfected lam mu alpha nu| ≤
        D * Real.exp (-(((mu - lam) / mu) * min alpha mu / 2) * t) := by
  have hmu : 0 < mu := by linarith
  have hode := satisfiesEIMomentODEOn_eiyExpectation hlam hmu.le halpha.le hnu s
  set V10 : ℝ :=
    alpha * (eiyExpectation lam mu alpha nu obsExposed 0 s - eiLimitExposed lam mu alpha nu) ^ 2 +
      mu * (eiyExpectation lam mu alpha nu obsInfected 0 s - eiLimitInfected lam mu alpha nu) ^ 2
  have hV10 : 0 ≤ V10 := by positivity
  refine ⟨Real.sqrt (V10 / mu), Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  have hsq : (eiyExpectation lam mu alpha nu obsInfected t s -
      eiLimitInfected lam mu alpha nu) ^ 2 ≤
      (V10 / mu) * Real.exp (-(((mu - lam) / mu) * min alpha mu) * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hmu]
    linarith [lyapunov_first_order_bound hlam hlam_lt halpha hode ht,
      show 0 ≤ alpha * (eiyExpectation lam mu alpha nu obsExposed t s -
        eiLimitExposed lam mu alpha nu) ^ 2 by positivity]
  exact abs_sub_le_sqrt_mul_exp (div_nonneg hV10 hmu.le) hsq

/-- **Section 4.1 (`\label{sec:complete}`) exponential truncation bound for $\mathbb{E}[E_t I_t]$**:
for $0 \le \lambda < \mu$, $\alpha > 0$, $\nu \ge 0$, and any initial state $s \in \mathbb{N}^3$,
the CTMC cross-moment expectation satisfies
$|\mathbb{E}_s[E_t I_t] - R^*| \le D \exp\left(-\frac{(\mu - \lambda)\min(\alpha,\mu)}{4\mu}
t\right)$
for all $t \ge 0$. -/
theorem abs_eiyExpectation_obsCrossMoment_sub_le {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hlam_lt : lam < mu) (halpha : 0 < alpha) (hnu : 0 ≤ nu)
    (s : ℕ × ℕ × ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℝ, 0 ≤ t →
      |eiyExpectation lam mu alpha nu obsExposedInfected t s -
          eiLimitCrossMoment lam mu alpha nu| ≤
        D * Real.exp (-(((mu - lam) / mu) * min alpha mu / 4) * t) := by
  have hmu : 0 < mu := by linarith
  have hode := satisfiesEIMomentODEOn_eiyExpectation hlam hmu.le halpha.le hnu s
  obtain ⟨K, hK, hV2⟩ := lyapunov_second_order_bound hlam hlam_lt halpha hode
  refine ⟨Real.sqrt (K / (2 * alpha * mu)), Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  have hsq : (eiyExpectation lam mu alpha nu obsExposedInfected t s -
      eiLimitCrossMoment lam mu alpha nu) ^ 2 ≤
      (K / (2 * alpha * mu)) * Real.exp (-((((mu - lam) / mu) * min alpha mu) / 2) * t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * alpha * mu)]
    linarith [hV2 t ht,
      show 0 ≤ alpha ^ 2 * (eiyExpectation lam mu alpha nu obsExposedSq t s -
        eiLimitExposedSq lam mu alpha nu) ^ 2 by positivity,
      show 0 ≤ mu ^ 2 * (eiyExpectation lam mu alpha nu obsInfectedSq t s -
        eiLimitInfectedSq lam mu alpha nu) ^ 2 by positivity]
  have hsqrt := abs_sub_le_sqrt_mul_exp (div_nonneg hK (by positivity)) hsq
  convert hsqrt using 3
  ring

/-- **Section 4.1 (`\label{sec:complete}`, `\label{fig2}`) $O(1/t)$ bound for
$\mathbb{E}[Y_{(0,t]}]/t$**: for $0 \le \lambda < \mu$, $\alpha > 0$, $\nu \ge 0$, and any initial
state $s \in \mathbb{N}^3$, there exists $C \ge 0$ such that
$\left|\frac{1}{t}\mathbb{E}_s[Y_{(0,t]}] - N^\star\right| \le \frac{C}{t}$ for all $t > 0$. -/
theorem abs_eiyExpectation_obsIsolated_div_sub_le {lam mu alpha nu : ℝ}
    (hlam : 0 ≤ lam) (hlam_lt : lam < mu) (halpha : 0 < alpha) (hnu : 0 ≤ nu)
    (s : ℕ × ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      |eiyExpectation lam mu alpha nu obsIsolated t s / t - eiLimitIsolatedRate lam mu alpha nu| ≤
        C / t := by
  have hmu : 0 ≤ mu := by linarith
  exact isolated_div_sub_le_of_ode hlam hlam_lt halpha
    (satisfiesEIMomentODEOn_eiyExpectation hlam hmu halpha.le hnu s)

/-- Exact evaluation of the asymptotic limit moments $(E^*, I^*, N^\star, R^*) =
(1/5, 1/10, 1/50, 19/450) = (0.2, 0.1, 0.02, 0.04\overline{2})$ and inverse method-of-moments
parameter recovery on the benchmark parameters
$(\lambda, \mu, \alpha, \nu) = (1/20, 1/5, 1/10, 3/200) = (0.05, 0.2, 0.1, 0.015)$. -/
theorem section4_benchmark_limitMoments :
    eiLimitExposed (1 / 20) (1 / 5) (1 / 10) (3 / 200) = 1 / 5 ∧
      eiLimitInfected (1 / 20) (1 / 5) (1 / 10) (3 / 200) = 1 / 10 ∧
      eiLimitIsolatedRate (1 / 20) (1 / 5) (1 / 10) (3 / 200) = 1 / 50 ∧
      eiLimitCrossMoment (1 / 20) (1 / 5) (1 / 10) (3 / 200) = 19 / 450 ∧
      estimateLambda (1 / 5) (1 / 10) (1 / 50) (19 / 450) = 1 / 20 ∧
      estimateMu (1 / 10) (1 / 50) = 1 / 5 ∧
      estimateAlpha (1 / 5) (1 / 50) = 1 / 10 ∧
      estimateNu (1 / 5) (1 / 10) (1 / 50) (19 / 450) = 3 / 200 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [eiLimitExposed_def, eiLimitInfected_def, eiLimitIsolatedRate_def,
      eiLimitCrossMoment_def, estimateLambda_def, estimateMu_def, estimateAlpha_def,
      estimateNu_def]

/-- Non-vacuity instantiation of `theorem1_ctmc_parameter_recovery` on the Section 4.1 benchmark
parameters $(\lambda, \mu, \alpha, \nu) = (1/20, 1/5, 1/10, 3/200)$ with initial state
$(0, 0, 0)$: the genuine CTMC expectations converge to $(1/5, 1/10, 1/50, 19/450)$ and the
finite-horizon plug-in estimators converge to $(1/20, 1/5, 1/10, 3/200)$. -/
theorem theorem1_benchmark_nonvacuous :
    Filter.Tendsto (fun t ↦ eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200)
        obsExposed t (0, 0, 0)) Filter.atTop (nhds (1 / 5)) ∧
      Filter.Tendsto (fun t ↦ eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200)
        obsInfected t (0, 0, 0)) Filter.atTop (nhds (1 / 10)) ∧
      Filter.Tendsto (fun t ↦ eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200)
        obsIsolated t (0, 0, 0) / t) Filter.atTop (nhds (1 / 50)) ∧
      Filter.Tendsto (fun t ↦ eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200)
        obsExposedInfected t (0, 0, 0)) Filter.atTop (nhds (19 / 450)) ∧
      Filter.Tendsto (fun t ↦ estimateLambda
          (eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200) obsExposed t (0, 0, 0))
          (eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200) obsInfected t (0, 0, 0))
          (eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200) obsIsolated t (0, 0, 0) / t)
          (eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200) obsExposedInfected t (0, 0, 0)))
        Filter.atTop (nhds (1 / 20)) ∧
      Filter.Tendsto (fun t ↦ estimateMu
          (eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200) obsInfected t (0, 0, 0))
          (eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200) obsIsolated t (0, 0, 0) / t))
        Filter.atTop (nhds (1 / 5)) ∧
      Filter.Tendsto (fun t ↦ estimateAlpha
          (eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200) obsExposed t (0, 0, 0))
          (eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200) obsIsolated t (0, 0, 0) / t))
        Filter.atTop (nhds (1 / 10)) ∧
      Filter.Tendsto (fun t ↦ estimateNu
          (eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200) obsExposed t (0, 0, 0))
          (eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200) obsInfected t (0, 0, 0))
          (eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200) obsIsolated t (0, 0, 0) / t)
          (eiyExpectation (1 / 20) (1 / 5) (1 / 10) (3 / 200) obsExposedInfected t (0, 0, 0)))
        Filter.atTop (nhds (3 / 200)) := by
  obtain ⟨hE, hI, hY, hEI, _, _, _, _, tL, tM, tA, tN⟩ :=
    theorem1_ctmc_parameter_recovery (lam := 1 / 20) (mu := 1 / 5) (alpha := 1 / 10)
      (nu := 3 / 200) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (0, 0, 0)
  obtain ⟨bE, bI, bY, bEI, _, _, _, _⟩ := section4_benchmark_limitMoments
  rw [bE] at hE; rw [bI] at hI; rw [bY] at hY; rw [bEI] at hEI
  exact ⟨hE, hI, hY, hEI, tL, tM, tA, tN⟩

end Papers.arxiv_2403_18875

end
