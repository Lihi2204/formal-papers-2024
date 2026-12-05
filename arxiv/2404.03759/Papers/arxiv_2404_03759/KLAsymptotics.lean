module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Abolfazl Hashemi, "Localized
   Distributional Robustness in Submodular Multi-Task Subset Selection", arXiv:2404.03759 (v1),
   https://arxiv.org/abs/2404.03759v1, DOI: https://doi.org/10.1109/TSP.2024.3492165. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03759.Defs
public import Papers.arxiv_2404_03759.KLDuality

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extreme-`λ` Asymptotic Limits and Finite-`λ` Fixed-Point Characterization

Formalization of the asymptotic regimes `\lambda \to \infty` (`\eqref{eq:recovered-1}`) and
`\lambda \to 0^+` (`\eqref{eq:recovered-2}`), together with the exact finite-`\lambda` fixed-point
criterion for `P* = Q` (`\eqref{eq:optmalPi}`), from Section 4 (`L361–414`) of *Localized
Distributional Robustness in Submodular Multi-Task Subset Selection* (`arXiv:2404.03759v1`).

## Main declarations

* **Support-minimum and exponential decay helpers**: `support_image_bddBelow`,
  `exists_min_on_support`, `le_of_mem_support_sInf`, `tendsto_exp_neg_div_nhdsGT_zero`,
  `tendsto_div_mul_exp_neg_nhdsGT_zero`.
* **Large-regularization limits (`λ → ∞`)**: `tendsto_gibbsDist_atTop`,
  `tendsto_robustObj_atTop`.
* **Zero-regularization limits (`λ → 0⁺`)**: `supportMin_le_robustObj`,
  `robustObj_le_supportMin_sub_mul_log`, `tendsto_robustObj_nhdsGT_zero`,
  `supportMin_eq_inf'_filter`, `tendsto_robustObj_nhdsGT_zero_filter`, `supportMin_eq_univ_inf'`,
  `tendsto_robustObj_nhdsGT_zero_of_pos`, `tendsto_gibbsDist_nhdsGT_zero_of_gt`,
  `tendsto_gibbsDist_expect_nhdsGT_zero`, `tendsto_gibbsDist_expect_nhdsGT_zero_of_isLeast`.
* **Finite-`λ` fixed-point `P* = Q`**: `gibbsDist_eq_ref_iff`, `gibbsDist_eq_ref_iff_of_pos`,
  `finKlDiv_gibbsDist_eq_zero_iff`.

## Source correspondence

* `main.tex` (`arXiv:2404.03759v1`):
  Section 4, `\eqref{eq:recovered-1}` (`L361–376`), `\eqref{eq:optmalPi}` (`L377–399`), and
  `\eqref{eq:recovered-2}` (`L400–414`).

## Formalization Notes

* When `Q i = 0` for some tasks `i`, `P* i = 0 = Q i` identically for every `λ > 0`, so `P* = Q`
  only forces equality of `f i S` on the positive support `{i | 0 < Q i}`, and the right-hand limit
  as `λ → 0⁺` equals `min_{i : Q_i > 0} f_i(S)` rather than the global `min_i f_i(S)` (refuted by
  `exists_gibbsDist_eq_ref_distinct_tasks` and `exists_robustObj_limit_ne_global_min` in
  `ErrataAndCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2404_03759

open Filter ProbabilityTheory Set
open scoped BigOperators Topology

/-! ### Support minimum and exponential decay helpers -/

section SupportHelpers

variable {ι E : Type*}

/-- Boundedness below of the finite image of `i ↦ f i S` over `{i | 0 < Q i}`. -/
theorem support_image_bddBelow [Finite ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ) (S : Finset E) :
    BddBelow ((fun i : ι ↦ f i S) '' {i : ι | 0 < Q i}) :=
  ((Set.toFinite {i : ι | 0 < Q i}).image _).bddBelow

/-- Existence of a support minimizer `i₀` with `0 < Q i₀` attaining the support infimum. -/
theorem exists_min_on_support [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    (S : Finset E) :
    ∃ i₀ : ι, 0 < Q i₀ ∧
      f i₀ S = sInf ((fun i : ι ↦ f i S) '' {i : ι | 0 < Q i}) := by
  obtain ⟨j₀, hj₀⟩ := hQ.exists_pos
  have hne : ((fun i : ι ↦ f i S) '' {i : ι | 0 < Q i}).Nonempty := ⟨f j₀ S, j₀, hj₀, rfl⟩
  have hfin : ((fun i : ι ↦ f i S) '' {i : ι | 0 < Q i}).Finite :=
    (Set.toFinite {i : ι | 0 < Q i}).image _
  rcases hfin.isClosed.csInf_mem hne hfin.bddBelow with ⟨i₀, hi₀, heq⟩
  exact ⟨i₀, hi₀, heq⟩

/-- Every supported task value `f i S` (`0 < Q i`) is bounded below by the support infimum. -/
theorem le_of_mem_support_sInf [Finite ι] (f : ι → Finset E → ℝ) (Q : ι → ℝ) (S : Finset E)
    {i : ι} (hi : 0 < Q i) :
    sInf ((fun j : ι ↦ f j S) '' {j : ι | 0 < Q j}) ≤ f i S :=
  csInf_le (support_image_bddBelow f Q S) ⟨i, hi, rfl⟩

/-- Exponential decay `Real.exp (-d / lam) → 0` as `lam → 0⁺` for `0 < d`. -/
theorem tendsto_exp_neg_div_nhdsGT_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun lam : ℝ ↦ Real.exp (-d / lam)) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun lam : ℝ ↦ d / lam) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hd tendsto_inv_nhdsGT_zero
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv).congr fun lam ↦ ?_
  simp [neg_div]

/-- Decay `(d / lam) * Real.exp (-d / lam) → 0` as `lam → 0⁺` for `0 < d`. -/
theorem tendsto_div_mul_exp_neg_nhdsGT_zero {d : ℝ} (hd : 0 < d) :
    Tendsto (fun lam : ℝ ↦ (d / lam) * Real.exp (-d / lam)) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun lam : ℝ ↦ d / lam) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hd tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine (hmul.comp hinv).congr fun lam ↦ ?_
  simp [neg_div]

end SupportHelpers

/-! ### Asymptotic limits as `λ → ∞` and `λ → 0⁺` -/

section AsymptoticLimits

variable {ι E : Type*}

/-- As `λ → ∞`, the Gibbs distribution `gibbsDist f Q lam S` converges coordinatewise to `Q`. -/
theorem tendsto_gibbsDist_atTop [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E) (i : ι) :
    Tendsto (fun lam : ℝ ↦ gibbsDist f Q lam S i) atTop (𝓝 (Q i)) := by
  have hterm : ∀ j : ι,
      Tendsto (fun lam : ℝ ↦ Q j * Real.exp (-f j S / lam)) atTop (𝓝 (Q j)) := fun j ↦ by
    have hexp : Tendsto (fun lam : ℝ ↦ Real.exp (-f j S / lam)) atTop (𝓝 1) := by
      simpa [Real.exp_zero] using (tendsto_const_nhds.div_atTop tendsto_id).rexp
    simpa using tendsto_const_nhds.mul hexp
  have hden : Tendsto (fun lam : ℝ ↦ ∑ j : ι, Q j * Real.exp (-f j S / lam)) atTop (𝓝 1) := by
    simpa [hQ.sum_eq_one] using tendsto_finsetSum Finset.univ fun j _ ↦ hterm j
  have hdiv : Tendsto
      (fun lam : ℝ ↦ (Q i * Real.exp (-f i S / lam)) / ∑ j : ι, Q j * Real.exp (-f j S / lam))
      atTop (𝓝 (Q i / 1)) := (hterm i).div hden one_ne_zero
  simpa [gibbsDist_apply] using hdiv

/-- As `λ → ∞`, the dualized robust objective `robustObj f Q lam S` converges to the expected
value `∑ i, Q i * f i S` under the reference distribution `Q` (`\eqref{eq:recovered-1}`). -/
theorem tendsto_robustObj_atTop [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E) :
    Tendsto (fun lam : ℝ ↦ robustObj f Q lam S) atTop (𝓝 (∑ i : ι, Q i * f i S)) := by
  let phi : ℝ → ℝ := fun u ↦ ∑ i : ι, Q i * Real.exp (-u * f i S)
  have hphi0 : phi 0 = 1 := by simp [phi, hQ.sum_eq_one]
  have hphi_deriv : HasDerivAt phi (-∑ i : ι, Q i * f i S) 0 := by
    have hsum :
        HasDerivAt phi (∑ i : ι, Q i * (Real.exp (-0 * f i S) * -f i S)) 0 := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have harg : HasDerivAt (fun u : ℝ ↦ -u * f i S) (-f i S) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).neg.mul_const (f i S)
      exact harg.exp.const_mul (Q i)
    refine hsum.congr_deriv ?_
    simp [Finset.sum_neg_distrib, mul_neg]
  have hlog_deriv : HasDerivAt (fun u : ℝ ↦ Real.log (phi u)) (-∑ i : ι, Q i * f i S) 0 := by
    simpa [hphi0] using hphi_deriv.log (by rw [hphi0]; exact one_ne_zero)
  have hslope : Tendsto (fun u : ℝ ↦ -(Real.log (phi u) / u)) (𝓝[≠] 0)
      (𝓝 (∑ i : ι, Q i * f i S)) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hlog_deriv).neg
    simpa [slope_fun_def_field, hphi0, Real.log_one] using hs
  have hinv : Tendsto (fun lam : ℝ ↦ lam⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
      (Filter.eventually_atTop.mpr ⟨1, fun lam hlam ↦ inv_ne_zero (by linarith)⟩)
  refine (hslope.comp hinv).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with lam _
  simp only [Function.comp_apply, phi, robustObj_apply]
  have harg_eq : ∀ i : ι, -(lam⁻¹) * f i S = -f i S / lam := fun i ↦ by ring
  simp_rw [harg_eq]
  rw [div_inv_eq_mul]
  ring

/-- Lower bound by the support minimum: for all `0 < lam`,
`sInf ((fun i ↦ f i S) '' {i : ι | 0 < Q i}) ≤ robustObj f Q lam S`. -/
theorem supportMin_le_robustObj [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    sInf ((fun i : ι ↦ f i S) '' {i : ι | 0 < Q i}) ≤ robustObj f Q lam S := by
  set m : ℝ := sInf ((fun i : ι ↦ f i S) '' {i : ι | 0 < Q i})
  have hZ_pos : 0 < ∑ i : ι, Q i * Real.exp (-f i S / lam) := gibbsPartition_pos f hQ lam S
  have hZ_le : ∑ i : ι, Q i * Real.exp (-f i S / lam) ≤ Real.exp (-m / lam) := by
    have hterm : ∀ i : ι, Q i * Real.exp (-f i S / lam) ≤ Q i * Real.exp (-m / lam) := fun i ↦ by
      by_cases hi : 0 < Q i
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg (le_of_mem_support_sInf f Q S hi)) hlam.le))
          (hQ.nonneg i)
      · have hQi0 : Q i = 0 := le_antisymm (not_lt.mp hi) (hQ.nonneg i)
        simp [hQi0]
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (by rw [← Finset.sum_mul, hQ.sum_eq_one, one_mul])
  have hlog_le : Real.log (∑ i : ι, Q i * Real.exp (-f i S / lam)) ≤ -m / lam := by
    simpa [Real.log_exp] using Real.log_le_log hZ_pos hZ_le
  rw [robustObj_apply]
  have hmul := mul_le_mul_of_nonneg_left hlog_le hlam.le
  rw [mul_div_cancel₀ _ hlam.ne'] at hmul
  linarith

/-- Quantitative upper bound near `λ = 0⁺`: for any `i₀` with `0 < Q i₀` and `0 < lam`,
`robustObj f Q lam S ≤ f i₀ S - lam * Real.log (Q i₀)`. -/
theorem robustObj_le_supportMin_sub_mul_log [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) {lam : ℝ} (hlam : 0 < lam) (S : Finset E) {i₀ : ι} (hi₀ : 0 < Q i₀) :
    robustObj f Q lam S ≤ f i₀ S - lam * Real.log (Q i₀) := by
  have hterm : Q i₀ * Real.exp (-f i₀ S / lam) ≤ ∑ i : ι, Q i * Real.exp (-f i S / lam) :=
    Finset.single_le_sum (f := fun j ↦ Q j * Real.exp (-f j S / lam))
      (fun i _ ↦ mul_nonneg (hQ.nonneg i) (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hlog : Real.log (Q i₀) + (-f i₀ S / lam) ≤
      Real.log (∑ i : ι, Q i * Real.exp (-f i S / lam)) := by
    have hpos : 0 < Q i₀ * Real.exp (-f i₀ S / lam) := mul_pos hi₀ (Real.exp_pos _)
    have h := Real.log_le_log hpos hterm
    rwa [Real.log_mul hi₀.ne' (Real.exp_ne_zero _), Real.log_exp] at h
  rw [robustObj_apply]
  have hmul := mul_le_mul_of_nonneg_left hlog hlam.le
  rw [mul_add, mul_div_cancel₀ _ hlam.ne'] at hmul
  linarith

/-- **Zero-regularization limit (`λ → 0⁺`)**: `robustObj f Q lam S` converges to the minimum of
`f i S` over the support `{i : ι | 0 < Q i}` as `lam → 𝓝[>] 0` (`\eqref{eq:recovered-2}`). -/
theorem tendsto_robustObj_nhdsGT_zero [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E) :
    Tendsto (fun lam : ℝ ↦ robustObj f Q lam S) (𝓝[>] 0)
      (𝓝 (sInf ((fun i : ι ↦ f i S) '' {i : ι | 0 < Q i}))) := by
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := exists_min_on_support f hQ S
  set m : ℝ := sInf ((fun i : ι ↦ f i S) '' {i : ι | 0 < Q i})
  have hid : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
  have hupper : Tendsto (fun lam : ℝ ↦ m - lam * Real.log (Q i₀)) (𝓝[>] 0) (𝓝 m) := by
    simpa using tendsto_const_nhds.sub (hid.mul_const (Real.log (Q i₀)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact supportMin_le_robustObj f hQ hlam S
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    simpa [m, hi₀_eq] using robustObj_le_supportMin_sub_mul_log f hQ hlam S hi₀

/-- Equivalence between the support minimum `sInf ((fun i ↦ f i S) '' {i | 0 < Q i})` and the
explicit filtered `Finset.inf'`. -/
theorem supportMin_eq_inf'_filter [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    [DecidablePred (fun i : ι ↦ 0 < Q i)] (S : Finset E)
    (hsupp : (Finset.univ.filter fun i : ι ↦ 0 < Q i).Nonempty) :
    sInf ((fun i : ι ↦ f i S) '' {i : ι | 0 < Q i}) =
      (Finset.univ.filter fun i : ι ↦ 0 < Q i).inf' hsupp (fun i ↦ f i S) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hsupp (fun i ↦ f i S)
    rw [hi₀_eq]
    exact le_of_mem_support_sInf f Q S (Finset.mem_filter.mp hi₀).2
  · refine le_csInf ?_ ?_
    · obtain ⟨i₀, hi₀⟩ := hsupp
      exact ⟨f i₀ S, i₀, (Finset.mem_filter.mp hi₀).2, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩
      exact Finset.inf'_le (fun j ↦ f j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Filtered-`Finset.inf'` form of the zero-regularization limit `λ → 0⁺`. -/
theorem tendsto_robustObj_nhdsGT_zero_filter [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    [DecidablePred (fun i : ι ↦ 0 < Q i)] (hQ : IsProbDist Q) (S : Finset E)
    (hsupp : (Finset.univ.filter fun i : ι ↦ 0 < Q i).Nonempty) :
    Tendsto (fun lam : ℝ ↦ robustObj f Q lam S) (𝓝[>] 0)
      (𝓝 ((Finset.univ.filter fun i : ι ↦ 0 < Q i).inf' hsupp (fun i ↦ f i S))) := by
  rw [← supportMin_eq_inf'_filter f S hsupp]
  exact tendsto_robustObj_nhdsGT_zero f hQ S

/-- When `Q` has full support (`∀ i, 0 < Q i`), the support minimum equals the global minimum
`Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i S)`. -/
theorem supportMin_eq_univ_inf' [Fintype ι] [Nonempty ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQpos : ∀ i : ι, 0 < Q i) (S : Finset E) :
    sInf ((fun i : ι ↦ f i S) '' {i : ι | 0 < Q i}) =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i S) := by
  have huniv : {i : ι | 0 < Q i} = Set.univ := Set.eq_univ_iff_forall.mpr hQpos
  rw [huniv, Set.image_univ]
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ f i S)
    rw [hi₀_eq]
    exact csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨i₀, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    exact Finset.inf'_le (fun j ↦ f j S) (Finset.mem_univ i)

/-- Full-support specialization of the zero-regularization limit `λ → 0⁺`. -/
theorem tendsto_robustObj_nhdsGT_zero_of_pos [Fintype ι] [Nonempty ι] (f : ι → Finset E → ℝ)
    {Q : ι → ℝ} (hQ : IsProbDist Q) (hQpos : ∀ i : ι, 0 < Q i) (S : Finset E) :
    Tendsto (fun lam : ℝ ↦ robustObj f Q lam S) (𝓝[>] 0)
      (𝓝 (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i S))) := by
  rw [← supportMin_eq_univ_inf' f hQpos S]
  exact tendsto_robustObj_nhdsGT_zero f hQ S

/-- As `λ → 0⁺`, `gibbsDist f Q lam S i → 0` for every non-minimal task `i` whose value `f i S`
strictly exceeds the support minimum. -/
theorem tendsto_gibbsDist_nhdsGT_zero_of_gt [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E) {i : ι}
    (hi : sInf ((fun j : ι ↦ f j S) '' {j : ι | 0 < Q j}) < f i S) :
    Tendsto (fun lam : ℝ ↦ gibbsDist f Q lam S i) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨i₀, hi₀_pos, hi₀_eq⟩ := exists_min_on_support f hQ S
  set m : ℝ := sInf ((fun j : ι ↦ f j S) '' {j : ι | 0 < Q j})
  have hexp_zero : Tendsto (fun lam : ℝ ↦ (Q i / Q i₀) * Real.exp (-(f i S - m) / lam))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_exp_neg_div_nhdsGT_zero (sub_pos.mpr hi)
    simpa [mul_zero] using (tendsto_const_nhds (x := Q i / Q i₀)).mul h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with lam _
    exact gibbsDist_nonneg f hQ lam S i
  · filter_upwards [self_mem_nhdsWithin] with lam _
    have hden_ge : Q i₀ * Real.exp (-m / lam) ≤ ∑ j : ι, Q j * Real.exp (-f j S / lam) := by
      rw [← hi₀_eq]
      exact Finset.single_le_sum (f := fun j ↦ Q j * Real.exp (-f j S / lam))
        (fun j _ ↦ mul_nonneg (hQ.nonneg j) (Real.exp_pos _).le) (Finset.mem_univ i₀)
    have hden_pos : 0 < Q i₀ * Real.exp (-m / lam) := mul_pos hi₀_pos (Real.exp_pos _)
    rw [gibbsDist_apply]
    have hle := div_le_div_of_nonneg_left
      (mul_nonneg (hQ.nonneg i) (Real.exp_pos (-f i S / lam)).le) hden_pos hden_ge
    refine hle.trans_eq ?_
    rw [mul_div_mul_comm, ← Real.exp_sub]
    congr 2
    ring

/-- **Zero-regularization limit of the Gibbs expectation**: as `λ → 0⁺`, the primal expectation
`∑ i, gibbsDist f Q lam S i * f i S` converges to the essential minimum over `{i | 0 < Q i}`. -/
theorem tendsto_gibbsDist_expect_nhdsGT_zero [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E) :
    Tendsto (fun lam : ℝ ↦ ∑ i : ι, gibbsDist f Q lam S i * f i S) (𝓝[>] 0)
      (𝓝 (sInf ((fun j : ι ↦ f j S) '' {j : ι | 0 < Q j}))) := by
  set m : ℝ := sInf ((fun j : ι ↦ f j S) '' {j : ι | 0 < Q j})
  have hid : Tendsto (fun lam : ℝ ↦ ∑ i : ι, gibbsDist f Q lam S i * f i S) (𝓝[>] 0) (𝓝 m) ↔
      Tendsto (fun lam : ℝ ↦ ∑ i : ι, gibbsDist f Q lam S i * (f i S - m)) (𝓝[>] 0) (𝓝 0) := by
    have hdiff : ∀ lam : ℝ, ∑ i : ι, gibbsDist f Q lam S i * (f i S - m) =
        (∑ i : ι, gibbsDist f Q lam S i * f i S) - m := fun lam ↦ by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_gibbsDist f hQ lam S,
        one_mul]
    simp_rw [hdiff]
    constructor
    · intro h; simpa [sub_self] using h.sub (tendsto_const_nhds (x := m))
    · intro h; simpa [sub_add_cancel] using h.add (tendsto_const_nhds (x := m))
  rw [hid]
  have h0 : (0 : ℝ) = ∑ _i : ι, (0 : ℝ) := by simp
  conv_rhs => rw [h0]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  by_cases hQi : 0 < Q i
  · have hge : m ≤ f i S := le_of_mem_support_sInf f Q S hQi
    rcases hge.eq_or_lt with heq | hgt
    · simp [← heq]
    · simpa using (tendsto_gibbsDist_nhdsGT_zero_of_gt f hQ S hgt).mul_const (f i S - m)
  · have hQi0 : Q i = 0 := le_antisymm (not_lt.mp hQi) (hQ.nonneg i)
    refine tendsto_const_nhds.congr fun lam ↦ ?_
    rw [gibbsDist_absolutelyContinuous f Q lam S hQi0, zero_mul]

/-- `IsLeast` specialization of `tendsto_gibbsDist_expect_nhdsGT_zero`. -/
theorem tendsto_gibbsDist_expect_nhdsGT_zero_of_isLeast [Fintype ι] (f : ι → Finset E → ℝ)
    {Q : ι → ℝ} (hQ : IsProbDist Q) (S : Finset E) {m : ℝ}
    (hm : IsLeast ((fun i : ι ↦ f i S) '' {i : ι | 0 < Q i}) m) :
    Tendsto (fun lam : ℝ ↦ ∑ i : ι, gibbsDist f Q lam S i * f i S) (𝓝[>] 0) (𝓝 m) := by
  rw [← hm.csInf_eq]
  exact tendsto_gibbsDist_expect_nhdsGT_zero f hQ S

end AsymptoticLimits

/-! ### Finite-`λ` characterization of `P* = Q` -/

section FiniteLambdaFixedPoint

variable {ι E : Type*}

/-- **Exact finite-`λ` fixed-point characterization**: for `0 < lam` and `IsProbDist Q`,
`gibbsDist f Q lam S = Q` if and only if `f · S` is constant across the positive support
`{i | 0 < Q i}`. -/
theorem gibbsDist_eq_ref_iff [Fintype ι] {f : ι → Finset E → ℝ} {Q : ι → ℝ} (hQ : IsProbDist Q)
    {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    gibbsDist f Q lam S = Q ↔ ∀ i j : ι, 0 < Q i → 0 < Q j → f i S = f j S := by
  constructor
  · intro heq i j hQi hQj
    set Z : ℝ := ∑ k : ι, Q k * Real.exp (-f k S / lam)
    have hZ_pos : 0 < Z := gibbsPartition_pos f hQ lam S
    have hexp_eq : ∀ k : ι, 0 < Q k → Real.exp (-f k S / lam) = Z := fun k hQk ↦ by
      have hk := congrFun heq k
      rw [gibbsDist_apply, div_eq_iff hZ_pos.ne'] at hk
      exact mul_left_cancel₀ hQk.ne' (by simpa [Z, mul_comm (Q k)] using hk)
    have hexp := Real.exp_injective ((hexp_eq i hQi).trans (hexp_eq j hQj).symm)
    have hneg : -f i S = -f j S := by
      calc -f i S = (-f i S / lam) * lam := (div_mul_cancel₀ _ hlam.ne').symm
        _ = (-f j S / lam) * lam := by rw [hexp]
        _ = -f j S := div_mul_cancel₀ _ hlam.ne'
    exact neg_inj.mp hneg
  · intro hconst
    obtain ⟨i₀, hi₀⟩ := hQ.exists_pos
    have hZ : ∑ j : ι, Q j * Real.exp (-f j S / lam) = Real.exp (-f i₀ S / lam) := by
      have hterm : ∀ j : ι, Q j * Real.exp (-f j S / lam) = Q j * Real.exp (-f i₀ S / lam) :=
        fun j ↦ by
        by_cases hQj : 0 < Q j
        · rw [hconst j i₀ hQj hi₀]
        · have hQj0 : Q j = 0 := le_antisymm (not_lt.mp hQj) (hQ.nonneg j)
          simp [hQj0]
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul, hQ.sum_eq_one, one_mul]
    ext i
    rw [gibbsDist_apply, hZ]
    by_cases hQi : 0 < Q i
    · rw [hconst i i₀ hQi hi₀, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
    · have hQi0 : Q i = 0 := le_antisymm (not_lt.mp hQi) (hQ.nonneg i)
      simp [hQi0]

/-- Full-support corollary of `gibbsDist_eq_ref_iff`: when `∀ i, 0 < Q i`, `gibbsDist f Q lam S = Q`
if and only if `f i S = f j S` for all `i, j : ι`. -/
theorem gibbsDist_eq_ref_iff_of_pos [Fintype ι] {f : ι → Finset E → ℝ} {Q : ι → ℝ}
    (hQ : IsProbDist Q) (hQpos : ∀ i : ι, 0 < Q i) {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    gibbsDist f Q lam S = Q ↔ ∀ i j : ι, f i S = f j S := by
  rw [gibbsDist_eq_ref_iff hQ hlam S]
  exact ⟨fun h i j ↦ h i j (hQpos i) (hQpos j), fun h i j _ _ ↦ h i j⟩

/-- Equivalent relative-entropy vanishing criterion: for `0 < lam`,
`finKlDiv (gibbsDist f Q lam S) Q = 0` if and only if `f · S` is constant on `{i | 0 < Q i}`. -/
theorem finKlDiv_gibbsDist_eq_zero_iff [Fintype ι] {f : ι → Finset E → ℝ} {Q : ι → ℝ}
    (hQ : IsProbDist Q) {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    finKlDiv (gibbsDist f Q lam S) Q = 0 ↔ ∀ i j : ι, 0 < Q i → 0 < Q j → f i S = f j S := by
  rw [finKlDiv_eq_zero_iff (isProbDist_gibbsDist f hQ lam S) hQ
    (fun i ↦ gibbsDist_absolutelyContinuous f Q lam S), gibbsDist_eq_ref_iff hQ hlam S]

end FiniteLambdaFixedPoint

end Papers.arxiv_2404_03759
