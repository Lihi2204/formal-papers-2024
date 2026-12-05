module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Rodríguez-Arenas, Jochen
   Wengenroth, "Smirnov-decompositions of vector fields", arXiv:2405.13406,
   https://arxiv.org/abs/2405.13406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13406.CurveCompactness

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smirnov Decompositions of Vector Fields: Measurability and Weak Integral Extension

Borel measurability of the elementary curve pairing $\gamma \mapsto \langle [\gamma], \varphi
\rangle$ and variation $\gamma \mapsto \lvert\!\lvert[\gamma]\rvert\!\rvert(A)$ on $K_\ell$,
together with extension of weak Smirnov decompositions $\mu = \int_{K_\ell} [\gamma]\,d\nu(\gamma)$
from $\mathscr{D}(\mathbb{R}^n)^n$ to all bounded Borel measurable vector fields, from Section 2
of `arXiv:2405.13406` (Alberto Rodríguez-Arenas and Jochen Wengenroth,
*Smirnov-decompositions of vector fields*), proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2405_13406.riemannStieltjesSum`: Riemann–Stieltjes approximations to
  $\langle [\gamma], \varphi \rangle$ depending continuously on $\gamma \in K_\ell$.
* `Papers.arxiv_2405_13406.measurable_curveCharge_apply`,
  `Papers.arxiv_2405_13406.measurable_curveCharge_pair`: Borel measurability of
  $\gamma \mapsto [\gamma](A)$ and $\gamma \mapsto \langle [\gamma], \varphi \rangle$ for all
  Borel sets $A$ and bounded Borel vector fields $\varphi$.
* `Papers.arxiv_2405_13406.lowerSemicontinuous_curveCharge_variation_real_open`,
  `Papers.arxiv_2405_13406.measurable_curveCharge_variation`: lower semicontinuity on open sets
  and Borel measurability on all Borel sets for
  $\gamma \mapsto \lvert\!\lvert[\gamma]\rvert\!\rvert(A)$.
* `Papers.arxiv_2405_13406.IsCurveDecomp.chargePair_eq_integral`: extension of
  $\langle \mu, \varphi \rangle = \int_{K_\ell} \langle [\gamma], \varphi \rangle\,d\nu(\gamma)$
  from $\mathscr{D}(\mathbb{R}^n)^n$ to every bounded Borel measurable vector field $\varphi$.

## Source correspondence

* Section 2 (`SmirnovDecomposition-arxiv.tex`, lines 346–360): Riemann–Stieltjes approximation of
  $\langle [\gamma], \varphi \rangle$, monotone-class/Dynkin $\pi$-$\lambda$ measurability for
  bounded measurable test fields, and extension of the weak Smirnov integral identity.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Convolution Distributions ENNReal Filter Function InnerProductSpace
  MeasureTheory NNReal Topology
open Filter MeasureTheory Metric Set

namespace Papers.arxiv_2405_13406

/-! ### Local Helpers -/

section Helpers

private lemma isBounded_of_norm_le {α E : Type*} [SeminormedAddCommGroup E]
    {f : α → E} (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : Bornology.IsBounded (Set.range f) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC x

private lemma integrable_of_measurable_bounded {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsFiniteMeasure m] {g : α → ℝ}
    (hgm : Measurable g) (hgb : Bornology.IsBounded (Set.range g)) : Integrable g m := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hgb
  exact Integrable.of_bound hgm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ hC (g x) ⟨x, rfl⟩)

private lemma isBounded_testFunction {n : ℕ} (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) :
    Bornology.IsBounded (Set.range (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  exact isBounded_of_norm_le C hC

private lemma norm_deriv_curveExt_le {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    (t : ℝ) : ‖deriv (curveExt hℓ γ) t‖ ≤ 1 := by
  simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ)

/-- Euclidean curve length of any $1$-Lipschitz curve in $K_\ell$ is at most $\ell$. -/
theorem curveLength_le {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    curveLength hℓ γ ≤ ℓ := by
  rw [curveLength_def]
  calc ∫ t in (0 : ℝ)..ℓ, ‖deriv (curveExt hℓ γ) t‖
    _ ≤ ∫ _t in (0 : ℝ)..ℓ, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hℓ.le ?_ (intervalIntegrable_const (c := (1 : ℝ)))
        fun t _ ↦ norm_deriv_curveExt_le hℓ γ t
      refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
        (aestronglyMeasurable_deriv _ _).norm ?_
      filter_upwards with t
      simpa using norm_deriv_curveExt_le hℓ γ t
    _ = ℓ := by simp

/-- Uniform variation bound $\lvert\langle [\gamma], \varphi \rangle\rvert \le \ell \max(C, 0)$
for any curve $\gamma \in K_\ell$ and Borel field bounded by $C$. -/
theorem abs_chargePair_curveCharge_le {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) :
    |chargePair (curveCharge hℓ γ) φ| ≤ ℓ * max C 0 := by
  have hbd : Bornology.IsBounded (Set.range φ) := isBounded_of_norm_le C hC
  refine (abs_chargePair_le (curveCharge hℓ γ) hφm hbd).trans ?_
  calc ∫ x, ‖φ x‖ ∂(curveCharge hℓ γ).variation
    _ ≤ ∫ _x, max C 0 ∂(curveCharge hℓ γ).variation :=
      integral_mono (integrable_of_measurable_bounded _ hφm.norm
        (isBounded_of_norm_le (max C 0) fun x ↦ by simpa using (hC x).trans (le_max_left C 0)))
        (integrable_const _) (fun x ↦ (hC x).trans (le_max_left C 0))
    _ = max C 0 * totalVar (curveCharge hℓ γ) := by simp [smul_eq_mul, totalVar_def, mul_comm]
    _ ≤ max C 0 * curveLength hℓ γ :=
      mul_le_mul_of_nonneg_left (totalVar_curveCharge_le_curveLength hℓ γ) (le_max_right C 0)
    _ ≤ max C 0 * ℓ := mul_le_mul_of_nonneg_left (curveLength_le hℓ γ) (le_max_right C 0)
    _ = ℓ * max C 0 := mul_comm _ _

private lemma intervalIntegral_deriv_curveExt {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (γ : CurveSpace n ℓ) (a b : ℝ) :
    ∫ t in a..b, deriv (curveExt hℓ γ) t = curveExt hℓ γ b - curveExt hℓ γ a := by
  ext j
  have hint : IntervalIntegrable (deriv (curveExt hℓ γ)) volume a b :=
    IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
      (aestronglyMeasurable_deriv _ _) (Filter.Eventually.of_forall fun t ↦ by
        simpa using norm_deriv_curveExt_le hℓ γ t)
  rw [← coordCLM_apply n j, ← coordCLM_apply n j,
    ← ContinuousLinearMap.intervalIntegral_comp_comm (coordCLM n j) hint]
  have hj_lip : LipschitzWith 1 ((coordCLM n j) ∘ curveExt hℓ γ) := by
    have hc : LipschitzWith 1 (coordCLM n j) := LipschitzWith.mk_one fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, coordCLM_apply]
      exact PiLp.norm_apply_le (x - y) j
    simpa using hc.comp (curveExt_lipschitzWith hℓ γ)
  have hae : ∀ᵐ t, coordCLM n j (deriv (curveExt hℓ γ) t) =
      deriv ((coordCLM n j) ∘ curveExt hℓ γ) t := by
    filter_upwards [(curveExt_lipschitzWith hℓ γ).ae_differentiableAt] with t ht
    exact ((coordCLM n j).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv.symm
  rw [intervalIntegral.integral_congr_ae (hae.mono fun _ ht _ ↦ ht),
    hj_lip.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub]
  simp

private lemma simpleFunc_eq_sum_erase_zero {α : Type*} [MeasurableSpace α]
    {V : Type*} [AddCommMonoid V] [DecidableEq V] (s : SimpleFunc α V) (x : α) :
    s x = ∑ v ∈ s.range.erase 0, (s ⁻¹' {v}).indicator (fun _ ↦ v) x := by
  by_cases hx : s x = 0
  · rw [hx, Finset.sum_eq_zero]; intro v hv
    simp [Set.indicator, hx, Ne.symm (Finset.mem_erase.mp hv).1]
  · have hmem : s x ∈ s.range.erase 0 := Finset.mem_erase.mpr ⟨hx, s.mem_range_self x⟩
    rw [Finset.sum_eq_single (s x)]
    · simp
    · intro v _ hne; simp [Set.indicator, Ne.symm hne]
    · intro hnot; exact absurd hmem hnot

private lemma chargePair_simpleFunc {n : ℕ} (μ : Charge n)
    (s : SimpleFunc (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    chargePair μ s = ∑ v ∈ s.range.erase 0, ⟪μ (s ⁻¹' {v}), v⟫_ℝ := by
  rw [chargePair_congr μ (simpleFunc_eq_sum_erase_zero s)]
  have hsum :
      chargePair μ (fun x ↦ ∑ v ∈ s.range.erase 0, (s ⁻¹' {v}).indicator (fun _ ↦ v) x) =
        ∑ v ∈ s.range.erase 0, chargePair μ ((s ⁻¹' {v}).indicator (fun _ ↦ v)) := by
    induction s.range.erase 0 using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact chargePair_zero_right μ
    | @insert v S hv ih =>
      simp_rw [Finset.sum_insert hv]
      have hterm_m : Measurable ((s ⁻¹' {v}).indicator (fun _ ↦ v)) :=
        measurable_const.indicator (s.measurableSet_preimage {v})
      have hterm_b : Bornology.IsBounded
          (Set.range ((s ⁻¹' {v}).indicator (fun _ ↦ v))) :=
        isBounded_of_norm_le (f := (s ⁻¹' {v}).indicator (fun _ ↦ v)) ‖v‖ fun x ↦ by
          by_cases hx : x ∈ s ⁻¹' {v}
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
      have hrest_m : Measurable (fun x ↦ ∑ w ∈ S, (s ⁻¹' {w}).indicator (fun _ ↦ w) x) :=
        Finset.measurable_fun_sum S fun w _ ↦
          measurable_const.indicator (s.measurableSet_preimage {w})
      have hrest_b : Bornology.IsBounded
          (Set.range (fun x ↦ ∑ w ∈ S, (s ⁻¹' {w}).indicator (fun _ ↦ w) x)) :=
        isBounded_of_norm_le (f := fun x ↦ ∑ w ∈ S, (s ⁻¹' {w}).indicator (fun _ ↦ w) x)
          (∑ w ∈ S, ‖w‖) fun x ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ by
              by_cases hx : x ∈ s ⁻¹' {w}
              · rw [Set.indicator_of_mem hx]
              · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _)
      rw [chargePair_add_right μ hterm_m hterm_b hrest_m hrest_b, ih]
  rw [hsum]
  exact Finset.sum_congr rfl fun v _ ↦ chargePair_indicator_const μ (s.measurableSet_preimage {v}) v

private lemma exists_seq_continuous_hasCompactSupport_tendsto_open_indicator {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    ∃ g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, Continuous (g k)) ∧
      (∀ k, HasCompactSupport (g k)) ∧
      (∀ k x, 0 ≤ g k x) ∧
      (∀ k x, g k x ≤ 1) ∧
      (∀ x, Tendsto (fun k ↦ g k x) atTop (𝓝 (U.indicator (fun _ ↦ (1 : ℝ)) x))) := by
  let χ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun k ↦
    ⟨(k : ℝ) + 1, (k : ℝ) + 2, by positivity, by linarith⟩
  by_cases hUc : Uᶜ.Nonempty
  · let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
      (χ k x) * min 1 (((k : ℝ) + 1) * Metric.infDist x Uᶜ)
    refine ⟨g, fun k ↦ (χ k).continuous.mul
        (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))),
      fun k ↦ (χ k).hasCompactSupport.mul_right,
      fun k x ↦ mul_nonneg (χ k).nonneg
        (le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)),
      fun k x ↦ (mul_le_of_le_one_left
        (le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg))
        (χ k).le_one).trans (min_le_left _ _),
      fun x ↦ ?_⟩
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      have hx_not_clos : x ∉ closure Uᶜ := by
        rwa [hU.isClosed_compl.closure_eq, Set.mem_compl_iff, not_not]
      have hd_pos : 0 < Metric.infDist x Uᶜ :=
        lt_of_le_of_ne Metric.infDist_nonneg
          (Ne.symm fun h0 ↦ hx_not_clos ((Metric.mem_closure_iff_infDist_zero hUc).mpr h0))
      obtain ⟨N₁, hN₁⟩ := exists_nat_ge (‖x‖)
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 / Metric.infDist x Uᶜ)
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨max N₁ N₂, fun k hk ↦ ?_⟩)
      have hk1 : (k : ℝ) + 1 ≥ ‖x‖ := by
        have : (N₁ : ℝ) ≤ k := by exact_mod_cast (le_max_left N₁ N₂).trans hk
        linarith
      have hk2 : (k : ℝ) + 1 ≥ 1 / Metric.infDist x Uᶜ := by
        have : (N₂ : ℝ) ≤ k := by exact_mod_cast (le_max_right N₁ N₂).trans hk
        linarith
      have hχ1 : χ k x = 1 := (χ k).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hk1)
      have hmin1 : min 1 (((k : ℝ) + 1) * Metric.infDist x Uᶜ) = 1 :=
        min_eq_left ((div_le_iff₀ hd_pos).mp (by simpa [one_div] using hk2))
      simp [g, hχ1, hmin1]
    · rw [Set.indicator_of_notMem hx]
      have hd0 : Metric.infDist x Uᶜ = 0 :=
        (Metric.mem_closure_iff_infDist_zero hUc).mp (subset_closure hx)
      simp [g, hd0]
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
    subst hUc
    refine ⟨fun k x ↦ χ k x, fun k ↦ (χ k).continuous, fun k ↦ (χ k).hasCompactSupport,
      fun k x ↦ (χ k).nonneg, fun k x ↦ (χ k).le_one, fun x ↦ ?_⟩
    rw [Set.indicator_univ]
    obtain ⟨N, hN⟩ := exists_nat_ge (‖x‖)
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    have hk1 : (k : ℝ) + 1 ≥ ‖x‖ := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    exact ((χ k).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hk1)).symm

end Helpers

/-! ### Riemann–Stieltjes Sums and Borel Measurability -/

section Measurability

private noncomputable def rsGrid (ℓ : ℝ) (m k : ℕ) : ℝ :=
  (k : ℝ) * ℓ / ((m : ℝ) + 1)

private lemma rsGrid_zero (ℓ : ℝ) (m : ℕ) : rsGrid ℓ m 0 = 0 := by
  simp [rsGrid]

private lemma rsGrid_succ_self (ℓ : ℝ) (m : ℕ) : rsGrid ℓ m (m + 1) = ℓ := by
  simp only [rsGrid, Nat.cast_add, Nat.cast_one]
  field_simp

private lemma rsGrid_mono {ℓ : ℝ} (hℓ : 0 < ℓ) (m k : ℕ) :
    rsGrid ℓ m k ≤ rsGrid ℓ m (k + 1) := by
  simp only [rsGrid, Nat.cast_add, Nat.cast_one]
  gcongr; linarith

private lemma rsGrid_mem_Icc {ℓ : ℝ} (hℓ : 0 < ℓ) (m : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    rsGrid ℓ m k ∈ Set.Icc (0 : ℝ) ℓ := by
  refine ⟨by simp only [rsGrid]; positivity, ?_⟩
  simp only [rsGrid]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hm]
  have hk_cast : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hk
  nlinarith

private lemma rsGrid_step {ℓ : ℝ} (m k : ℕ) :
    rsGrid ℓ m (k + 1) - rsGrid ℓ m k = ℓ / ((m : ℝ) + 1) := by
  simp only [rsGrid, Nat.cast_add, Nat.cast_one]
  ring

/-- Uniform-partition Riemann–Stieltjes sum approximating
$\langle [\gamma], \varphi \rangle = \int_0^\ell \langle \varphi(\gamma(t)), \dot{\gamma}(t)
\rangle\,dt$. -/
noncomputable def riemannStieltjesSum {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (m : ℕ)
    (γ : CurveSpace n ℓ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    ⟪φ (curveExt hℓ γ (rsGrid ℓ m (k + 1))),
      curveExt hℓ γ (rsGrid ℓ m (k + 1)) - curveExt hℓ γ (rsGrid ℓ m k)⟫_ℝ

theorem continuous_riemannStieltjesSum {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hφc : Continuous φ) (m : ℕ) :
    Continuous (riemannStieltjesSum hℓ φ m) := by
  refine continuous_finsetSum _ fun k _ ↦ ?_
  have heval : ∀ r : ℝ, Continuous (fun γ : CurveSpace n ℓ ↦ curveExt hℓ γ r) := fun r ↦ by
    simp only [curveExt_def]
    exact (continuous_eval_const _).comp continuous_subtype_val
  exact (hφc.comp (heval (rsGrid ℓ m (k + 1)))).inner
    ((heval (rsGrid ℓ m (k + 1))).sub (heval (rsGrid ℓ m k)))

private lemma riemannStieltjesSum_eq_sum_integral {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (m : ℕ) (γ : CurveSpace n ℓ) :
    riemannStieltjesSum hℓ φ m γ =
      ∑ k ∈ Finset.range (m + 1),
        ∫ t in rsGrid ℓ m k..rsGrid ℓ m (k + 1),
          ⟪φ (curveExt hℓ γ (rsGrid ℓ m (k + 1))), deriv (curveExt hℓ γ) t⟫_ℝ := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← intervalIntegral_deriv_curveExt hℓ γ]
  have hint : IntervalIntegrable (deriv (curveExt hℓ γ)) volume
      (rsGrid ℓ m k) (rsGrid ℓ m (k + 1)) :=
    IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
      (aestronglyMeasurable_deriv _ _) (Filter.Eventually.of_forall fun t ↦ by
        simpa using norm_deriv_curveExt_le hℓ γ t)
  change (innerSL ℝ (φ (curveExt hℓ γ (rsGrid ℓ m (k + 1)))))
      (∫ t in rsGrid ℓ m k..rsGrid ℓ m (k + 1), deriv (curveExt hℓ γ) t) = _
  rw [← (innerSL ℝ (φ (curveExt hℓ γ (rsGrid ℓ m (k + 1))))).intervalIntegral_comp_comm hint]
  rfl

theorem tendsto_riemannStieltjesSum {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφc : Continuous φ) (hφb : Bornology.IsBounded (Set.range φ)) (γ : CurveSpace n ℓ) :
    Tendsto (fun m ↦ riemannStieltjesSum hℓ φ m γ) atTop
      (𝓝 (chargePair (curveCharge hℓ γ) φ)) := by
  rw [chargePair_curveCharge hℓ γ hφc.measurable hφb, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hφb
  have hC₀ : ∀ x, ‖φ x‖ ≤ max C 0 := fun x ↦ (hC _ ⟨x, rfl⟩).trans (le_max_left C 0)
  have hcomp_cont : Continuous (fun t ↦ φ (curveExt hℓ γ t)) :=
    hφc.comp (curveExt_lipschitzWith hℓ γ).continuous
  have huc : UniformContinuousOn (fun t ↦ φ (curveExt hℓ γ t)) (Set.Icc 0 ℓ) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcomp_cont.continuousOn
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (ℓ + 1))
    (div_pos hε (by positivity))
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hδ hℓ)
  rw [Filter.eventually_atTop]
  refine ⟨M, fun m hm ↦ ?_⟩
  have hstep_lt : ℓ / ((m : ℝ) + 1) < δ := by
    have hm1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by gcongr
    have h1 := lt_of_le_of_lt hm1 hM
    calc ℓ / ((m : ℝ) + 1) = ℓ * (1 / ((m : ℝ) + 1)) := by ring
      _ < ℓ * (δ / ℓ) := mul_lt_mul_of_pos_left h1 hℓ
      _ = δ := mul_div_cancel₀ δ hℓ.ne'
  have hint_full : ∀ a b : ℝ, IntervalIntegrable
      (fun t ↦ ⟪φ (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ) volume a b := fun a b ↦ by
    have hm_int : Measurable (fun t ↦ ⟪φ (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ) :=
      continuous_inner.measurable.comp (hcomp_cont.measurable.prodMk (measurable_deriv _))
    refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := max C 0))
      hm_int.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0)]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hC₀ _) (norm_deriv_curveExt_le hℓ γ t) (norm_nonneg _)
        (le_max_right C 0)).trans_eq (mul_one _))
  have hint_const : ∀ k : ℕ, IntervalIntegrable
      (fun t ↦ ⟪φ (curveExt hℓ γ (rsGrid ℓ m (k + 1))), deriv (curveExt hℓ γ) t⟫_ℝ) volume
      (rsGrid ℓ m k) (rsGrid ℓ m (k + 1)) := fun k ↦ by
    have hm_int : Measurable
        (fun t ↦ ⟪φ (curveExt hℓ γ (rsGrid ℓ m (k + 1))), deriv (curveExt hℓ γ) t⟫_ℝ) :=
      continuous_inner.measurable.comp (measurable_const.prodMk (measurable_deriv _))
    refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := max C 0))
      hm_int.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0)]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hC₀ _) (norm_deriv_curveExt_le hℓ γ t) (norm_nonneg _)
        (le_max_right C 0)).trans_eq (mul_one _))
  have hsplit :
      ∫ t in (0 : ℝ)..ℓ, ⟪φ (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ =
        ∑ k ∈ Finset.range (m + 1),
          ∫ t in rsGrid ℓ m k..rsGrid ℓ m (k + 1),
            ⟪φ (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := rsGrid ℓ m) (n := m + 1) (fun k _ ↦ hint_full (rsGrid ℓ m k) (rsGrid ℓ m (k + 1)))
    rw [rsGrid_zero, rsGrid_succ_self] at hsum
    exact hsum.symm
  rw [Real.dist_eq, riemannStieltjesSum_eq_sum_integral, hsplit, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      |(∫ t in rsGrid ℓ m k..rsGrid ℓ m (k + 1),
          ⟪φ (curveExt hℓ γ (rsGrid ℓ m (k + 1))), deriv (curveExt hℓ γ) t⟫_ℝ) -
        ∫ t in rsGrid ℓ m k..rsGrid ℓ m (k + 1),
          ⟪φ (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ| ≤
        (ε / (ℓ + 1)) * (rsGrid ℓ m (k + 1) - rsGrid ℓ m k) := fun k hk ↦ by
    have hk' : k + 1 ≤ m + 1 := Finset.mem_range.mp hk
    have hk0 : k ≤ m + 1 := Nat.le_of_succ_le hk'
    rw [← intervalIntegral.integral_sub (hint_const k) (hint_full _ _)]
    calc |∫ t in rsGrid ℓ m k..rsGrid ℓ m (k + 1),
          (⟪φ (curveExt hℓ γ (rsGrid ℓ m (k + 1))), deriv (curveExt hℓ γ) t⟫_ℝ -
            ⟪φ (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ)|
      _ ≤ ∫ t in rsGrid ℓ m k..rsGrid ℓ m (k + 1),
            |⟪φ (curveExt hℓ γ (rsGrid ℓ m (k + 1))), deriv (curveExt hℓ γ) t⟫_ℝ -
              ⟪φ (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ| :=
        intervalIntegral.abs_integral_le_integral_abs (rsGrid_mono hℓ m k)
      _ ≤ ∫ _t in rsGrid ℓ m k..rsGrid ℓ m (k + 1), (ε / (ℓ + 1)) := by
        refine intervalIntegral.integral_mono_on (rsGrid_mono hℓ m k)
          ((hint_const k).sub (hint_full _ _)).abs (intervalIntegrable_const (c := ε / (ℓ + 1)))
          fun t ht ↦ ?_
        rw [← inner_sub_left]
        have ht_Icc : t ∈ Set.Icc (0 : ℝ) ℓ :=
          ⟨(rsGrid_mem_Icc hℓ m hk0).1.trans ht.1, ht.2.trans (rsGrid_mem_Icc hℓ m hk').2⟩
        have htdist : dist (rsGrid ℓ m (k + 1)) t < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
          calc rsGrid ℓ m (k + 1) - t
            _ ≤ rsGrid ℓ m (k + 1) - rsGrid ℓ m k := sub_le_sub_left ht.1 _
            _ = ℓ / ((m : ℝ) + 1) := rsGrid_step m k
            _ < δ := hstep_lt
        have hφ_lt := hδ_spec (rsGrid ℓ m (k + 1)) (rsGrid_mem_Icc hℓ m hk') t ht_Icc htdist
        rw [dist_eq_norm] at hφ_lt
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul hφ_lt.le (norm_deriv_curveExt_le hℓ γ t) (norm_nonneg _)
            (div_pos hε (by positivity)).le).trans_eq (mul_one _))
      _ = (ε / (ℓ + 1)) * (rsGrid ℓ m (k + 1) - rsGrid ℓ m k) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc |∑ k ∈ Finset.range (m + 1),
        ((∫ t in rsGrid ℓ m k..rsGrid ℓ m (k + 1),
            ⟪φ (curveExt hℓ γ (rsGrid ℓ m (k + 1))), deriv (curveExt hℓ γ) t⟫_ℝ) -
          ∫ t in rsGrid ℓ m k..rsGrid ℓ m (k + 1),
            ⟪φ (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ)|
    _ ≤ ∑ k ∈ Finset.range (m + 1),
        |(∫ t in rsGrid ℓ m k..rsGrid ℓ m (k + 1),
            ⟪φ (curveExt hℓ γ (rsGrid ℓ m (k + 1))), deriv (curveExt hℓ γ) t⟫_ℝ) -
          ∫ t in rsGrid ℓ m k..rsGrid ℓ m (k + 1),
            ⟪φ (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (m + 1), (ε / (ℓ + 1)) * (rsGrid ℓ m (k + 1) - rsGrid ℓ m k) :=
      Finset.sum_le_sum hterm
    _ = (ε / (ℓ + 1)) * ∑ k ∈ Finset.range (m + 1), (rsGrid ℓ m (k + 1) - rsGrid ℓ m k) :=
      (Finset.mul_sum _ _ _).symm
    _ = (ε / (ℓ + 1)) * ℓ := by
      rw [Finset.sum_range_sub (rsGrid ℓ m), rsGrid_succ_self, rsGrid_zero, sub_zero]
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (by linarith) hε

/-- Borel measurability of $\gamma \mapsto \langle [\gamma], \varphi \rangle$ for every bounded
continuous vector field $\varphi$. -/
theorem measurable_curveCharge_pair_of_continuous_bounded {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφc : Continuous φ) (hφb : Bornology.IsBounded (Set.range φ)) :
    Measurable (fun γ : CurveSpace n ℓ ↦ chargePair (curveCharge hℓ γ) φ) :=
  measurable_of_tendsto_metrizable
    (fun m ↦ (continuous_riemannStieltjesSum hℓ hφc m).measurable)
    (tendsto_pi_nhds.mpr (tendsto_riemannStieltjesSum hℓ hφc hφb))

/-- Borel measurability of $\gamma \mapsto [\gamma](A)$ for every Borel set
$A \subseteq \mathbb{R}^n$. -/
theorem measurable_curveCharge_apply {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    Measurable (fun γ : CurveSpace n ℓ ↦ curveCharge hℓ γ A) := by
  have hinner : ∀ (v : EuclideanSpace ℝ (Fin n)) (B : Set (EuclideanSpace ℝ (Fin n))),
      MeasurableSet B → Measurable (fun γ : CurveSpace n ℓ ↦ ⟪curveCharge hℓ γ B, v⟫_ℝ) := by
    intro v B hB
    refine MeasurableSpace.induction_on_inter (s := {U | IsOpen U})
      BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_ B hB
    · simp [measurable_const]
    · intro U hU
      obtain ⟨g, hgc, _, hg0, hg1, hglim⟩ :=
        exists_seq_continuous_hasCompactSupport_tendsto_open_indicator hU
      refine measurable_of_tendsto_metrizable
        (f := fun k (γ : CurveSpace n ℓ) ↦ chargePair (curveCharge hℓ γ) fun x ↦ g k x • v)
        (fun k ↦ ?_) (tendsto_pi_nhds.mpr fun γ ↦ ?_)
      · exact measurable_curveCharge_pair_of_continuous_bounded hℓ
          ((hgc k).smul continuous_const)
          (isBounded_of_norm_le ‖v‖ fun x ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hg0 k x)]
            exact mul_le_of_le_one_left (norm_nonneg v) (hg1 k x))
      · rw [← chargePair_indicator_const (curveCharge hℓ γ) hU.measurableSet v,
          chargePair_curveCharge hℓ γ (measurable_const.indicator hU.measurableSet)
            (isBounded_of_norm_le ‖v‖ fun x ↦ by
              by_cases hx : x ∈ U <;> simp [hx])]
        simp_rw [fun k ↦ chargePair_curveCharge hℓ γ (φ := fun x ↦ g k x • v)
            ((hgc k).measurable.smul measurable_const)
            (isBounded_of_norm_le ‖v‖ fun x ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hg0 k x)]
              exact mul_le_of_le_one_left (norm_nonneg v) (hg1 k x)),
          intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc]
        refine tendsto_integral_of_dominated_convergence
          (fun _ ↦ ‖v‖)
          (fun k ↦ (continuous_inner.measurable.comp
            (((hgc k).measurable.smul measurable_const).comp
              (curveExt_lipschitzWith hℓ γ).continuous.measurable |>.prodMk
              (measurable_deriv _))).aestronglyMeasurable)
          (integrableOn_const (by simp))
          (fun k ↦ Filter.Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs]
            refine (abs_real_inner_le_norm _ _).trans ?_
            have hn : ‖g k (curveExt hℓ γ t) • v‖ ≤ ‖v‖ := by
              rw [norm_smul, Real.norm_of_nonneg (hg0 k _)]
              exact mul_le_of_le_one_left (norm_nonneg v) (hg1 k _)
            exact (mul_le_mul hn (norm_deriv_curveExt_le hℓ γ t) (norm_nonneg _)
              (norm_nonneg _)).trans_eq (mul_one _))
          (Filter.Eventually.of_forall fun t ↦ ?_)
        have hvec : Tendsto (fun k ↦ g k (curveExt hℓ γ t) • v) atTop
            (𝓝 (U.indicator (fun _ ↦ v) (curveExt hℓ γ t))) := by
          have heq : U.indicator (fun _ ↦ v) (curveExt hℓ γ t) =
              U.indicator (fun _ ↦ (1 : ℝ)) (curveExt hℓ γ t) • v := by
            by_cases hx : curveExt hℓ γ t ∈ U <;> simp [hx]
          rw [heq]
          exact (hglim (curveExt hℓ γ t)).smul tendsto_const_nhds
        exact hvec.inner tendsto_const_nhds
    · intro S hS hSm
      have hsub : (fun γ : CurveSpace n ℓ ↦ ⟪curveCharge hℓ γ Sᶜ, v⟫_ℝ) =
          fun γ ↦ ⟪curveCharge hℓ γ univ, v⟫_ℝ - ⟪curveCharge hℓ γ S, v⟫_ℝ := by
        ext γ
        have huniv : curveCharge hℓ γ univ = curveCharge hℓ γ S + curveCharge hℓ γ Sᶜ := by
          simpa [Set.union_compl_self] using
            VectorMeasure.of_union disjoint_compl_right hS hS.compl (v := curveCharge hℓ γ)
        rw [huniv, inner_add_left, add_sub_cancel_left]
      rw [hsub]
      have huniv_m : Measurable (fun γ : CurveSpace n ℓ ↦ ⟪curveCharge hℓ γ univ, v⟫_ℝ) := by
        have heq : (fun γ : CurveSpace n ℓ ↦ ⟪curveCharge hℓ γ univ, v⟫_ℝ) =
            fun γ ↦ chargePair (curveCharge hℓ γ) (fun _ ↦ v) := by
          ext γ
          simpa [Set.indicator_univ] using
            (chargePair_indicator_const (curveCharge hℓ γ) MeasurableSet.univ v).symm
        rw [heq]
        exact measurable_curveCharge_pair_of_continuous_bounded hℓ continuous_const
          (isBounded_of_norm_le ‖v‖ fun _ ↦ le_rfl)
      exact huniv_m.sub hSm
    · intro f hd hfm hf_meas
      have htsum : (fun γ : CurveSpace n ℓ ↦ ⟪curveCharge hℓ γ (⋃ i, f i), v⟫_ℝ) =
          fun γ ↦ ∑' i, ⟪curveCharge hℓ γ (f i), v⟫_ℝ := by
        ext γ
        simpa [real_inner_comm v] using
          ((innerSL ℝ v).hasSum ((curveCharge hℓ γ).m_iUnion hfm hd)).tsum_eq.symm
      rw [htsum]
      refine measurable_of_tendsto_metrizable
        (fun N ↦ Finset.measurable_fun_sum (Finset.range N) fun i _ ↦ hf_meas i)
        (tendsto_pi_nhds.mpr fun γ ↦ ?_)
      have hsum : HasSum (fun i ↦ ⟪curveCharge hℓ γ (f i), v⟫_ℝ)
          ⟪curveCharge hℓ γ (⋃ i, f i), v⟫_ℝ := by
        simpa [real_inner_comm v] using
          (innerSL ℝ v).hasSum ((curveCharge hℓ γ).m_iUnion hfm hd)
      rw [hsum.tsum_eq]
      exact hsum.tendsto_sum_nat
  have hpi : Measurable (fun γ : CurveSpace n ℓ ↦ WithLp.ofLp (curveCharge hℓ γ A)) := by
    rw [measurable_pi_iff]
    intro j
    have heq : (fun γ : CurveSpace n ℓ ↦ WithLp.ofLp (curveCharge hℓ γ A) j) =
        fun γ ↦ ⟪curveCharge hℓ γ A, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      ext γ
      simp [PiLp.inner_apply, PiLp.single_apply]
    rw [heq]
    exact hinner (EuclideanSpace.single j (1 : ℝ)) A hA
  exact (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp hpi

/-- Borel measurability of $\gamma \mapsto \langle [\gamma], \varphi \rangle$ for every bounded
Borel measurable vector field $\varphi$. -/
theorem measurable_curveCharge_pair {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) (hφb : Bornology.IsBounded (Set.range φ)) :
    Measurable (fun γ : CurveSpace n ℓ ↦ chargePair (curveCharge hℓ γ) φ) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hφb
  let C₀ : ℝ := max C 0
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 C₀
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ B := by simp [B, C₀]
  let sm : ℕ → SimpleFunc (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ SimpleFunc.approxOn φ hφm B 0 h0B m
  have hsm_le : ∀ m x, ‖sm m x‖ ≤ C₀ := fun m x ↦ by
    simpa [B] using SimpleFunc.approxOn_mem hφm h0B m x
  refine measurable_of_tendsto_metrizable
    (f := fun m (γ : CurveSpace n ℓ) ↦ chargePair (curveCharge hℓ γ) (sm m))
    (fun m ↦ ?_) (tendsto_pi_nhds.mpr fun γ ↦ ?_)
  · have heq : (fun γ : CurveSpace n ℓ ↦ chargePair (curveCharge hℓ γ) (sm m)) =
        fun γ ↦ ∑ v ∈ (sm m).range.erase 0, ⟪curveCharge hℓ γ (sm m ⁻¹' {v}), v⟫_ℝ :=
      funext fun γ ↦ chargePair_simpleFunc (curveCharge hℓ γ) (sm m)
    rw [heq]
    refine Finset.measurable_fun_sum _ fun v _ ↦ ?_
    exact continuous_inner.measurable.comp
      ((measurable_curveCharge_apply hℓ ((sm m).measurableSet_preimage {v})).prodMk
        measurable_const)
  · rw [chargePair_curveCharge hℓ γ hφm hφb]
    simp_rw [fun m ↦ chargePair_curveCharge hℓ γ (sm m).measurable
      (isBounded_of_norm_le C₀ (hsm_le m)),
      intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C₀)
      (fun m ↦ (continuous_inner.measurable.comp
        (((sm m).measurable.comp (curveExt_lipschitzWith hℓ γ).continuous.measurable).prodMk
          (measurable_deriv _))).aestronglyMeasurable)
      (integrableOn_const (by simp))
      (fun m ↦ Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul (hsm_le m _) (norm_deriv_curveExt_le hℓ γ t) (norm_nonneg _)
            (le_max_right C 0)).trans_eq (mul_one _)))
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hlim : Tendsto (fun m ↦ sm m (curveExt hℓ γ t)) atTop (𝓝 (φ (curveExt hℓ γ t))) :=
      SimpleFunc.tendsto_approxOn hφm h0B
        (subset_closure (by simp [B, C₀, (hC _ ⟨_, rfl⟩).trans (le_max_left C 0)]))
    exact hlim.inner tendsto_const_nhds

/-- Lower semicontinuity of $\gamma \mapsto \lvert\!\lvert[\gamma]\rvert\!\rvert(E)$ on $K_\ell$
for every open set $E \subseteq \mathbb{R}^n$. -/
theorem lowerSemicontinuous_curveCharge_variation_real_open {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E) :
    LowerSemicontinuous (fun γ : CurveSpace n ℓ ↦ (curveCharge hℓ γ).variation.real E) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  let S : Set (𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) :=
    {φ | tsupport φ ⊆ E ∧ ∀ x, ‖φ x‖ ≤ 1}
  have heq : (fun γ : CurveSpace n ℓ ↦ (curveCharge hℓ γ).variation.real E) ⁻¹' Set.Ioi c =
      ⋃ φ : S, {γ : CurveSpace n ℓ | c < chargeTestPair (curveCharge hℓ γ) φ.1} := by
    ext γ
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
    rw [variation_real_open_eq_sSup (curveCharge hℓ γ) hE]
    let R : Set ℝ := {r | ∃ φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n)),
      tsupport φ ⊆ E ∧ (∀ x, ‖φ x‖ ≤ 1) ∧ chargeTestPair (curveCharge hℓ γ) φ = r}
    have hR_ne : R.Nonempty := ⟨0, 0, by simp, fun _ ↦ by simp, chargeTestPair_zero_right _⟩
    have hR_bdd : BddAbove R := ⟨ℓ, by
      rintro r ⟨φ, _, hφ_norm, rfl⟩
      rw [chargeTestPair_def]
      exact (le_abs_self _).trans ((abs_chargePair_curveCharge_le hℓ γ φ.continuous.measurable
        hφ_norm).trans_eq (by simp))⟩
    rw [lt_csSup_iff hR_bdd hR_ne]
    constructor
    · rintro ⟨r, ⟨φ, hφ_s, hφ_n, rfl⟩, hcr⟩
      exact ⟨φ, ⟨hφ_s, hφ_n⟩, hcr⟩
    · rintro ⟨φ, ⟨hφ_s, hφ_n⟩, hcr⟩
      exact ⟨chargeTestPair (curveCharge hℓ γ) φ, ⟨φ, hφ_s, hφ_n, rfl⟩, hcr⟩
  rw [heq]
  refine isOpen_iUnion fun φ ↦ ?_
  have hcont : Continuous (fun γ : CurveSpace n ℓ ↦ chargeTestPair (curveCharge hℓ γ) φ.1) := by
    have hcomp : (fun γ : CurveSpace n ℓ ↦ chargeTestPair (curveCharge hℓ γ) φ.1) =
        fun γ ↦ compactCurvePair hℓ φ.1 (compactCurveEmbedToCompact hℓ γ) := by
      ext γ; simp
    rw [hcomp]
    exact (continuous_compactCurvePair hℓ φ.1).comp (compactCurveEmbedToCompact_continuous hℓ)
  exact isOpen_lt continuous_const hcont

/-- Borel measurability of $\gamma \mapsto \lvert\!\lvert[\gamma]\rvert\!\rvert(A)$ on $K_\ell$
for every Borel set $A \subseteq \mathbb{R}^n$. -/
theorem measurable_curveCharge_variation_real {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    Measurable (fun γ : CurveSpace n ℓ ↦ (curveCharge hℓ γ).variation.real A) := by
  refine MeasurableSpace.induction_on_inter (s := {U | IsOpen U})
    BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_ A hA
  · simp [measurable_const]
  · intro U hU
    exact (lowerSemicontinuous_curveCharge_variation_real_open hℓ hU).measurable
  · intro S hS hSm
    have hsub : (fun γ : CurveSpace n ℓ ↦ (curveCharge hℓ γ).variation.real Sᶜ) =
        fun γ ↦ (curveCharge hℓ γ).variation.real univ - (curveCharge hℓ γ).variation.real S := by
      ext γ
      rw [measureReal_compl hS]
    rw [hsub]
    exact (lowerSemicontinuous_curveCharge_variation_real_open hℓ isOpen_univ).measurable.sub hSm
  · intro f hd hfm hf_meas
    have hsum : ∀ γ : CurveSpace n ℓ,
        HasSum (fun i ↦ (curveCharge hℓ γ).variation.real (f i))
          ((curveCharge hℓ γ).variation.real (⋃ i, f i)) := fun γ ↦ by
      have hi := measure_iUnion hd hfm (μ := (curveCharge hℓ γ).variation)
      have hne_top : ∑' i, (curveCharge hℓ γ).variation (f i) ≠ (⊤ : ℝ≥0∞) := by
        rw [← hi]; exact measure_ne_top _ _
      simpa only [measureReal_def, hi, ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top _ (f i)]
        using ENNReal.hasSum_toReal hne_top
    have htsum : (fun γ : CurveSpace n ℓ ↦ (curveCharge hℓ γ).variation.real (⋃ i, f i)) =
        fun γ ↦ ∑' i, (curveCharge hℓ γ).variation.real (f i) :=
      funext fun γ ↦ (hsum γ).tsum_eq.symm
    rw [htsum]
    refine measurable_of_tendsto_metrizable
      (fun N ↦ Finset.measurable_fun_sum (Finset.range N) fun i _ ↦ hf_meas i)
      (tendsto_pi_nhds.mpr fun γ ↦ ?_)
    rw [(hsum γ).tsum_eq]
    exact (hsum γ).tendsto_sum_nat

/-- `ℝ≥0∞`-valued Borel measurability of $\gamma \mapsto \lvert\!\lvert[\gamma]\rvert\!\rvert(A)$
on $K_\ell$ for every Borel set $A \subseteq \mathbb{R}^n$. -/
theorem measurable_curveCharge_variation {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    Measurable (fun γ : CurveSpace n ℓ ↦ (curveCharge hℓ γ).variation A) := by
  have heq : (fun γ : CurveSpace n ℓ ↦ (curveCharge hℓ γ).variation A) =
      fun γ ↦ ENNReal.ofReal ((curveCharge hℓ γ).variation.real A) := by
    ext γ
    simp [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ A)]
  rw [heq]
  exact ENNReal.measurable_ofReal.comp (measurable_curveCharge_variation_real hℓ hA)

end Measurability

/-! ### Weak Integral Extension from $\mathscr{D}(\mathbb{R}^n)^n$ to Bounded Borel Fields -/

section WeakExtension

private lemma chargePair_eq_integral_of_continuous_hasCompactSupport {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {μ : Charge n} {ν : Measure (CurveSpace n ℓ)} (hdec : IsCurveDecomp hℓ μ ν)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφc : Continuous φ) (hφcs : HasCompactSupport φ) :
    chargePair μ φ = ∫ γ, chargePair (curveCharge hℓ γ) φ ∂ν := by
  have : IsFiniteMeasure ν := ((isCurveDecomp_iff hℓ μ ν).mp hdec).1
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hφcs
  let C₀ : ℝ := max C 0
  have hC₀ : ∀ x, ‖φ x‖ ≤ C₀ := fun x ↦ (hC x).trans (le_max_left C 0)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.lsmul ℝ ℝ
  let bump : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun k ↦
    ⟨1 / ((k : ℝ) + 2), 1 / ((k : ℝ) + 1), by positivity, by gcongr; linarith⟩
  let φk : ℕ → 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n)) := fun k ↦
    ⟨((bump k).normed volume) ⋆[L, volume] φ,
      (bump k).hasCompactSupport_normed.contDiff_convolution_left L
        ((bump k).contDiff_normed (n := (⊤ : ℕ∞))) hφc.locallyIntegrable,
      (bump k).hasCompactSupport_normed.convolution L hφcs, subset_univ _⟩
  have hφk_bound : ∀ k x, ‖φk k x‖ ≤ C₀ := fun k x ↦ by
    change ‖((bump k).normed volume ⋆[L, volume] φ) x‖ ≤ C₀
    rw [convolution_def]
    have hint_bd : Integrable (fun t ↦ (bump k).normed volume t * C₀) volume :=
      (bump k).integrable_normed.mul_const C₀
    have hint_val : Integrable (fun t ↦ L ((bump k).normed volume t) (φ (x - t))) volume := by
      have hc : Continuous (fun t ↦ L ((bump k).normed volume t) (φ (x - t))) :=
        ((bump k).continuous_normed (μ := volume)).smul
          (hφc.comp (continuous_const.sub continuous_id))
      refine Integrable.mono' hint_bd hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [L, ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ((bump k).nonneg_normed t)]
      exact mul_le_mul_of_nonneg_left (hC₀ _) ((bump k).nonneg_normed t)
    calc ‖∫ t, L ((bump k).normed volume t) (φ (x - t))‖
      _ ≤ ∫ t, ‖L ((bump k).normed volume t) (φ (x - t))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t, (bump k).normed volume t * C₀ := by
        refine integral_mono hint_val.norm hint_bd fun t ↦ ?_
        simp only [L, ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ((bump k).nonneg_normed t)]
        exact mul_le_mul_of_nonneg_left (hC₀ _) ((bump k).nonneg_normed t)
      _ = C₀ := by rw [integral_mul_const, (bump k).integral_normed, one_mul]
  have hφk_pt : ∀ x, Tendsto (fun k ↦ φk k x) atTop (𝓝 (φ x)) := fun x ↦ by
    simpa [φk, L] using ContDiffBump.convolution_tendsto_right_of_continuous
      tendsto_one_div_add_atTop_nhds_zero_nat hφc x
  have hdec_k : ∀ k, chargePair μ (φk k) = ∫ γ, chargePair (curveCharge hℓ γ) (φk k) ∂ν :=
    fun k ↦ by simpa [chargeTestPair_def] using ((isCurveDecomp_iff hℓ μ ν).mp hdec).2 (φk k)
  obtain ⟨f, hfm, hf_le, _, _, _, hpair⟩ := exists_polarDensity μ
  have hlhs_tend : Tendsto (fun k ↦ chargePair μ (φk k)) atTop (𝓝 (chargePair μ φ)) := by
    rw [hpair φ hφc.measurable (isBounded_of_norm_le C₀ hC₀)]
    simp_rw [fun k ↦ hpair (φk k) (φk k).continuous.measurable
      (isBounded_of_norm_le C₀ (hφk_bound k))]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C₀)
      (fun k ↦ (continuous_inner.measurable.comp
        (hfm.prodMk (φk k).continuous.measurable)).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul (hf_le x) (hφk_bound k x) (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)))
      (Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.inner (hφk_pt x))
  have hrhs_tend : Tendsto (fun k ↦ ∫ γ, chargePair (curveCharge hℓ γ) (φk k) ∂ν) atTop
      (𝓝 (∫ γ, chargePair (curveCharge hℓ γ) φ ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ℓ * C₀)
      (fun k ↦ (measurable_curveCharge_pair hℓ (φk k).continuous.measurable
        (isBounded_of_norm_le C₀ (hφk_bound k))).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ Filter.Eventually.of_forall fun γ ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_chargePair_curveCharge_le hℓ γ (φk k).continuous.measurable
          (hφk_bound k)).trans_eq (by simp [C₀]))
      (Filter.Eventually.of_forall fun γ ↦ ?_)
    rw [chargePair_curveCharge hℓ γ (hφc.measurable) (isBounded_of_norm_le C₀ hC₀)]
    simp_rw [fun k ↦ chargePair_curveCharge hℓ γ (φk k).continuous.measurable
      (isBounded_of_norm_le C₀ (hφk_bound k)),
      intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C₀)
      (fun k ↦ (continuous_inner.measurable.comp
        (((φk k).continuous.measurable.comp
          (curveExt_lipschitzWith hℓ γ).continuous.measurable).prodMk
          (measurable_deriv _))).aestronglyMeasurable)
      (integrableOn_const (by simp))
      (fun k ↦ Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul (hφk_bound k _) (norm_deriv_curveExt_le hℓ γ t) (norm_nonneg _)
            (le_max_right C 0)).trans_eq (mul_one _)))
      (Filter.Eventually.of_forall fun t ↦ (hφk_pt (curveExt hℓ γ t)).inner tendsto_const_nhds)
  exact tendsto_nhds_unique (hlhs_tend.congr fun k ↦ hdec_k k) hrhs_tend

private lemma chargePair_indicator_eq_integral {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {μ : Charge n} {ν : Measure (CurveSpace n ℓ)} (hdec : IsCurveDecomp hℓ μ ν)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (v : EuclideanSpace ℝ (Fin n)) :
    chargePair μ (A.indicator (fun _ ↦ v)) =
      ∫ γ, chargePair (curveCharge hℓ γ) (A.indicator (fun _ ↦ v)) ∂ν := by
  have : IsFiniteMeasure ν := ((isCurveDecomp_iff hℓ μ ν).mp hdec).1
  refine MeasurableSpace.induction_on_inter (s := {U | IsOpen U})
    BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_ A hA
  · simp only [Set.indicator_empty]
    rw [show (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n))) = 0 from rfl]
    simp
  · intro U hU
    obtain ⟨g, hgc, hgcs, hg0, hg1, hglim⟩ :=
      exists_seq_continuous_hasCompactSupport_tendsto_open_indicator hU
    let ψk : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun k x ↦ g k x • v
    have hψk_cont : ∀ k, Continuous (ψk k) := fun k ↦ (hgc k).smul continuous_const
    have hψk_cs : ∀ k, HasCompactSupport (ψk k) := fun k ↦ (hgcs k).smul_right
    have hψk_bd : ∀ k x, ‖ψk k x‖ ≤ ‖v‖ := fun k x ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hg0 k x)]
      exact mul_le_of_le_one_left (norm_nonneg v) (hg1 k x)
    have hdec_k : ∀ k, chargePair μ (ψk k) = ∫ γ, chargePair (curveCharge hℓ γ) (ψk k) ∂ν :=
      fun k ↦ chargePair_eq_integral_of_continuous_hasCompactSupport hℓ hdec (hψk_cont k) (hψk_cs k)
    obtain ⟨f, hfm, hf_le, _, _, _, hpair⟩ := exists_polarDensity μ
    have hlhs_tend : Tendsto (fun k ↦ chargePair μ (ψk k)) atTop
        (𝓝 (chargePair μ (U.indicator (fun _ ↦ v)))) := by
      rw [hpair (U.indicator (fun _ ↦ v)) (measurable_const.indicator hU.measurableSet)
        (isBounded_of_norm_le ‖v‖ fun x ↦ by by_cases hx : x ∈ U <;> simp [hx])]
      simp_rw [fun k ↦ hpair (ψk k) (hψk_cont k).measurable
        (isBounded_of_norm_le ‖v‖ (hψk_bd k))]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖v‖)
        (fun k ↦ (continuous_inner.measurable.comp
          (hfm.prodMk (hψk_cont k).measurable)).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul (hf_le x) (hψk_bd k x) (norm_nonneg _) zero_le_one).trans_eq
              (one_mul _)))
        (Filter.Eventually.of_forall fun x ↦ ?_)
      have hvec : Tendsto (fun k ↦ ψk k x) atTop (𝓝 (U.indicator (fun _ ↦ v) x)) := by
        have heq : U.indicator (fun _ ↦ v) x = U.indicator (fun _ ↦ (1 : ℝ)) x • v := by
          by_cases hx : x ∈ U <;> simp [hx]
        rw [heq]
        exact (hglim x).smul tendsto_const_nhds
      exact tendsto_const_nhds.inner hvec
    have hrhs_tend : Tendsto (fun k ↦ ∫ γ, chargePair (curveCharge hℓ γ) (ψk k) ∂ν) atTop
        (𝓝 (∫ γ, chargePair (curveCharge hℓ γ) (U.indicator (fun _ ↦ v)) ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ℓ * ‖v‖)
        (fun k ↦ (measurable_curveCharge_pair hℓ (hψk_cont k).measurable
          (isBounded_of_norm_le ‖v‖ (hψk_bd k))).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ Filter.Eventually.of_forall fun γ ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_chargePair_curveCharge_le hℓ γ (hψk_cont k).measurable
            (hψk_bd k)).trans_eq (by simp))
        (Filter.Eventually.of_forall fun γ ↦ ?_)
      rw [chargePair_curveCharge hℓ γ (measurable_const.indicator hU.measurableSet)
        (isBounded_of_norm_le ‖v‖ fun x ↦ by by_cases hx : x ∈ U <;> simp [hx])]
      simp_rw [fun k ↦ chargePair_curveCharge hℓ γ (hψk_cont k).measurable
        (isBounded_of_norm_le ‖v‖ (hψk_bd k)),
        intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖v‖)
        (fun k ↦ (continuous_inner.measurable.comp
          (((hψk_cont k).measurable.comp
            (curveExt_lipschitzWith hℓ γ).continuous.measurable).prodMk
            (measurable_deriv _))).aestronglyMeasurable)
        (integrableOn_const (by simp))
        (fun k ↦ Filter.Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul (hψk_bd k _) (norm_deriv_curveExt_le hℓ γ t) (norm_nonneg _)
              (norm_nonneg _)).trans_eq (mul_one _)))
        (Filter.Eventually.of_forall fun t ↦ ?_)
      have hvec : Tendsto (fun k ↦ ψk k (curveExt hℓ γ t)) atTop
          (𝓝 (U.indicator (fun _ ↦ v) (curveExt hℓ γ t))) := by
        have heq : U.indicator (fun _ ↦ v) (curveExt hℓ γ t) =
            U.indicator (fun _ ↦ (1 : ℝ)) (curveExt hℓ γ t) • v := by
          by_cases hx : curveExt hℓ γ t ∈ U <;> simp [hx]
        rw [heq]
        exact (hglim (curveExt hℓ γ t)).smul tendsto_const_nhds
      exact hvec.inner tendsto_const_nhds
    exact tendsto_nhds_unique (hlhs_tend.congr fun k ↦ hdec_k k) hrhs_tend
  · intro S hS hSeq
    have huniv : chargePair μ (Set.univ.indicator (fun _ ↦ v)) =
        ∫ γ, chargePair (curveCharge hℓ γ) (Set.univ.indicator (fun _ ↦ v)) ∂ν := by
      have g_eq : ∃ g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ k, Continuous (g k)) ∧ (∀ k, HasCompactSupport (g k)) ∧
          (∀ k x, 0 ≤ g k x) ∧ (∀ k x, g k x ≤ 1) ∧
          (∀ x, Tendsto (fun k ↦ g k x) atTop (𝓝 (1 : ℝ))) := by
        simpa [Set.indicator_univ] using
          exists_seq_continuous_hasCompactSupport_tendsto_open_indicator
            (n := n) isOpen_univ
      obtain ⟨g, hgc, hgcs, hg0, hg1, hglim⟩ := g_eq
      let ψk : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun k x ↦ g k x • v
      have hψk_meas : ∀ k, Measurable (ψk k) := fun k ↦ (hgc k).measurable.smul measurable_const
      have hψk_bd : ∀ k x, ‖ψk k x‖ ≤ ‖v‖ := fun k x ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hg0 k x)]
        exact mul_le_of_le_one_left (norm_nonneg v) (hg1 k x)
      have hdec_k : ∀ k, chargePair μ (ψk k) = ∫ γ, chargePair (curveCharge hℓ γ) (ψk k) ∂ν :=
        fun k ↦ chargePair_eq_integral_of_continuous_hasCompactSupport hℓ hdec
          ((hgc k).smul continuous_const) ((hgcs k).smul_right)
      obtain ⟨f, hfm, hf_le, _, _, _, hpair⟩ := exists_polarDensity μ
      have hlhs : Tendsto (fun k ↦ chargePair μ (ψk k)) atTop
          (𝓝 (chargePair μ (Set.univ.indicator (fun _ ↦ v)))) := by
        rw [hpair (Set.univ.indicator (fun _ ↦ v))
          (measurable_const.indicator MeasurableSet.univ)
          (isBounded_of_norm_le ‖v‖ fun _ ↦ by simp)]
        simp_rw [fun k ↦ hpair (ψk k) (hψk_meas k) (isBounded_of_norm_le ‖v‖ (hψk_bd k))]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖v‖)
          (fun k ↦ (continuous_inner.measurable.comp
            (hfm.prodMk (hψk_meas k))).aestronglyMeasurable)
          (integrable_const _) (fun k ↦ Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              ((mul_le_mul (hf_le x) (hψk_bd k x) (norm_nonneg _) zero_le_one).trans_eq
                (one_mul _)))
          (Filter.Eventually.of_forall fun x ↦ by
            simpa [ψk, Set.indicator_univ] using
              (tendsto_const_nhds (x := f x)).inner ((hglim x).smul (tendsto_const_nhds (x := v))))
      have hrhs : Tendsto (fun k ↦ ∫ γ, chargePair (curveCharge hℓ γ) (ψk k) ∂ν) atTop
          (𝓝 (∫ γ, chargePair (curveCharge hℓ γ) (Set.univ.indicator (fun _ ↦ v)) ∂ν)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ ℓ * ‖v‖)
          (fun k ↦ (measurable_curveCharge_pair hℓ (hψk_meas k)
            (isBounded_of_norm_le ‖v‖ (hψk_bd k))).aestronglyMeasurable)
          (integrable_const _) (fun k ↦ Filter.Eventually.of_forall fun γ ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_chargePair_curveCharge_le hℓ γ (hψk_meas k)
              (hψk_bd k)).trans_eq (by simp))
          (Filter.Eventually.of_forall fun γ ↦ ?_)
        rw [chargePair_curveCharge hℓ γ (measurable_const.indicator MeasurableSet.univ)
          (isBounded_of_norm_le ‖v‖ fun _ ↦ by simp)]
        simp_rw [fun k ↦ chargePair_curveCharge hℓ γ (hψk_meas k)
          (isBounded_of_norm_le ‖v‖ (hψk_bd k)),
          intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖v‖)
          (fun k ↦ (continuous_inner.measurable.comp
            (((hψk_meas k).comp
              (curveExt_lipschitzWith hℓ γ).continuous.measurable).prodMk
              (measurable_deriv _))).aestronglyMeasurable)
          (integrableOn_const (by simp))
          (fun k ↦ Filter.Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              ((mul_le_mul (hψk_bd k _) (norm_deriv_curveExt_le hℓ γ t) (norm_nonneg _)
                (norm_nonneg _)).trans_eq (mul_one _)))
          (Filter.Eventually.of_forall fun t ↦ by
            simpa [ψk, Set.indicator_univ] using
              ((hglim (curveExt hℓ γ t)).smul (tendsto_const_nhds (x := v))).inner
                (tendsto_const_nhds (x := deriv (curveExt hℓ γ) t)))
      exact tendsto_nhds_unique (hlhs.congr fun k ↦ hdec_k k) hrhs
    have hsplit_ind : ∀ x, Sᶜ.indicator (fun _ ↦ v) x =
        Set.univ.indicator (fun _ ↦ v) x - S.indicator (fun _ ↦ v) x := fun x ↦ by
      by_cases hx : x ∈ S <;> simp [hx]
    have hmU : Measurable (Set.univ.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ v)) :=
      measurable_const.indicator MeasurableSet.univ
    have hbU : Bornology.IsBounded
        (Set.range (Set.univ.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ v))) :=
      isBounded_of_norm_le ‖v‖ fun _ ↦ by simp
    have hmS : Measurable (S.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ v)) :=
      measurable_const.indicator hS
    have hbS : Bornology.IsBounded
        (Set.range (S.indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ v))) :=
      isBounded_of_norm_le ‖v‖ fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]
    have hintU : Integrable (fun γ ↦ chargePair (curveCharge hℓ γ)
        (Set.univ.indicator (fun _ ↦ v))) ν :=
      Integrable.of_bound (measurable_curveCharge_pair hℓ hmU hbU).aestronglyMeasurable (ℓ * ‖v‖)
        (Filter.Eventually.of_forall fun γ ↦ by
          simpa using abs_chargePair_curveCharge_le hℓ γ hmU (C := ‖v‖) fun _ ↦ by simp)
    have hintS : Integrable (fun γ ↦ chargePair (curveCharge hℓ γ)
        (S.indicator (fun _ ↦ v))) ν :=
      Integrable.of_bound (measurable_curveCharge_pair hℓ hmS hbS).aestronglyMeasurable (ℓ * ‖v‖)
        (Filter.Eventually.of_forall fun γ ↦ by
          simpa using abs_chargePair_curveCharge_le hℓ γ hmS (C := ‖v‖) fun x ↦ by
            by_cases hx : x ∈ S <;> simp [hx])
    rw [chargePair_congr μ hsplit_ind, chargePair_sub_right μ hmU hbU hmS hbS, huniv, hSeq,
      ← integral_sub hintU hintS]
    exact integral_congr_ae (Filter.Eventually.of_forall fun γ ↦ by
      dsimp only
      rw [← chargePair_sub_right (curveCharge hℓ γ) hmU hbU hmS hbS,
        ← chargePair_congr (curveCharge hℓ γ) hsplit_ind])
  · intro f hd hfm hfeq
    have hlhs_sum : chargePair μ ((⋃ i, f i).indicator (fun _ ↦ v)) =
        ∑' i, chargePair μ ((f i).indicator (fun _ ↦ v)) := by
      rw [chargePair_indicator_const μ (MeasurableSet.iUnion hfm) v]
      simp_rw [fun i ↦ chargePair_indicator_const μ (hfm i) v]
      simpa [real_inner_comm v] using
        ((innerSL ℝ v).hasSum (μ.m_iUnion hfm hd)).tsum_eq.symm
    have hcurve_sum : ∀ γ : CurveSpace n ℓ,
        chargePair (curveCharge hℓ γ) ((⋃ i, f i).indicator (fun _ ↦ v)) =
          ∑' i, chargePair (curveCharge hℓ γ) ((f i).indicator (fun _ ↦ v)) := fun γ ↦ by
      rw [chargePair_indicator_const _ (MeasurableSet.iUnion hfm) v]
      simp_rw [fun i ↦ chargePair_indicator_const (curveCharge hℓ γ) (hfm i) v]
      simpa [real_inner_comm v] using
        ((innerSL ℝ v).hasSum ((curveCharge hℓ γ).m_iUnion hfm hd)).tsum_eq.symm
    have hlhs_tend : Tendsto
        (fun N ↦ ∑ i ∈ Finset.range N, chargePair μ ((f i).indicator (fun _ ↦ v))) atTop
        (𝓝 (chargePair μ ((⋃ i, f i).indicator (fun _ ↦ v)))) := by
      rw [hlhs_sum]
      simp_rw [fun i ↦ chargePair_indicator_const μ (hfm i) v]
      have hsum : HasSum (fun i ↦ ⟪μ (f i), v⟫_ℝ) ⟪μ (⋃ i, f i), v⟫_ℝ := by
        simpa [real_inner_comm v] using (innerSL ℝ v).hasSum (μ.m_iUnion hfm hd)
      rw [hsum.tsum_eq]
      exact hsum.tendsto_sum_nat
    have hpart_bound : ∀ N (γ : CurveSpace n ℓ),
        ‖∑ i ∈ Finset.range N, chargePair (curveCharge hℓ γ) ((f i).indicator (fun _ ↦ v))‖ ≤
          ℓ * ‖v‖ := fun N γ ↦ by
      simp_rw [fun i ↦ chargePair_indicator_const (curveCharge hℓ γ) (hfm i) v]
      calc ‖∑ i ∈ Finset.range N, ⟪curveCharge hℓ γ (f i), v⟫_ℝ‖
        _ ≤ ∑ i ∈ Finset.range N, ‖⟪curveCharge hℓ γ (f i), v⟫_ℝ‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range N, (curveCharge hℓ γ).variation.real (f i) * ‖v‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right VectorMeasure.norm_measure_le_variation (norm_nonneg v))
        _ = (∑ i ∈ Finset.range N, (curveCharge hℓ γ).variation.real (f i)) * ‖v‖ :=
          (Finset.sum_mul _ _ _).symm
        _ = (curveCharge hℓ γ).variation.real (⋃ i ∈ Finset.range N, f i) * ‖v‖ := by
          rw [measureReal_biUnion_finset (fun i _ j _ hij ↦ hd hij) (fun i _ ↦ hfm i)]
        _ ≤ totalVar (curveCharge hℓ γ) * ‖v‖ := by
          rw [totalVar_def]
          exact mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _)) (norm_nonneg v)
        _ ≤ curveLength hℓ γ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (totalVar_curveCharge_le_curveLength hℓ γ) (norm_nonneg v)
        _ ≤ ℓ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (curveLength_le hℓ γ) (norm_nonneg v)
    have hrhs_tend : Tendsto (fun N ↦ ∑ i ∈ Finset.range N,
          ∫ γ, chargePair (curveCharge hℓ γ) ((f i).indicator (fun _ ↦ v)) ∂ν) atTop
        (𝓝 (∫ γ, chargePair (curveCharge hℓ γ) ((⋃ i, f i).indicator (fun _ ↦ v)) ∂ν)) := by
      have hint_i : ∀ i, Integrable
          (fun γ ↦ chargePair (curveCharge hℓ γ) ((f i).indicator (fun _ ↦ v))) ν := fun i ↦
        Integrable.of_bound
          (measurable_curveCharge_pair hℓ (measurable_const.indicator (hfm i))
            (isBounded_of_norm_le ‖v‖ fun x ↦ by
              by_cases hx : x ∈ f i <;> simp [hx])).aestronglyMeasurable
          (ℓ * ‖v‖)
          (Filter.Eventually.of_forall fun γ ↦ by
            simpa using abs_chargePair_curveCharge_le hℓ γ
              (φ := (f i).indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ v))
              (measurable_const.indicator (hfm i)) (C := ‖v‖)
              fun x ↦ by by_cases hx : x ∈ f i <;> simp [hx])
      have hrewrite : ∀ N,
          ∑ i ∈ Finset.range N,
            ∫ γ, chargePair (curveCharge hℓ γ) ((f i).indicator (fun _ ↦ v)) ∂ν =
          ∫ γ, ∑ i ∈ Finset.range N,
            chargePair (curveCharge hℓ γ) ((f i).indicator (fun _ ↦ v)) ∂ν := fun N ↦
        (integral_finsetSum (Finset.range N) fun i _ ↦ hint_i i).symm
      simp_rw [hrewrite]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ℓ * ‖v‖)
        (fun N ↦ (Finset.measurable_fun_sum (Finset.range N) fun i _ ↦
          measurable_curveCharge_pair hℓ (measurable_const.indicator (hfm i))
            (isBounded_of_norm_le ‖v‖ fun x ↦ by
              by_cases hx : x ∈ f i <;> simp [hx])).aestronglyMeasurable)
        (integrable_const _) (fun N ↦ Filter.Eventually.of_forall (hpart_bound N))
        (Filter.Eventually.of_forall fun γ ↦ ?_)
      rw [hcurve_sum γ]
      simp_rw [fun i ↦ chargePair_indicator_const (curveCharge hℓ γ) (hfm i) v]
      have hsum : HasSum (fun i ↦ ⟪curveCharge hℓ γ (f i), v⟫_ℝ)
          ⟪curveCharge hℓ γ (⋃ i, f i), v⟫_ℝ := by
        simpa [real_inner_comm v] using
          (innerSL ℝ v).hasSum ((curveCharge hℓ γ).m_iUnion hfm hd)
      rw [hsum.tsum_eq]
      exact hsum.tendsto_sum_nat
    have heq_part : ∀ N,
        ∑ i ∈ Finset.range N, chargePair μ ((f i).indicator (fun _ ↦ v)) =
          ∑ i ∈ Finset.range N,
            ∫ γ, chargePair (curveCharge hℓ γ) ((f i).indicator (fun _ ↦ v)) ∂ν := fun N ↦
      Finset.sum_congr rfl fun i _ ↦ hfeq i
    exact tendsto_nhds_unique (hlhs_tend.congr heq_part) hrhs_tend

/-- Weak Smirnov identity $\langle \mu, \varphi \rangle =
\int_{K_\ell} \langle [\gamma], \varphi \rangle\,d\nu(\gamma)$ extended to every bounded Borel
measurable vector field $\varphi : \mathbb{R}^n \to \mathbb{R}^n$. -/
theorem IsCurveDecomp.chargePair_eq_integral {n : ℕ} {ℓ : ℝ} {hℓ : 0 < ℓ}
    {μ : Charge n} {ν : Measure (CurveSpace n ℓ)} (hdec : IsCurveDecomp hℓ μ ν)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) (hφb : Bornology.IsBounded (Set.range φ)) :
    chargePair μ φ = ∫ γ, chargePair (curveCharge hℓ γ) φ ∂ν := by
  have : IsFiniteMeasure ν := ((isCurveDecomp_iff hℓ μ ν).mp hdec).1
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hφb
  let C₀ : ℝ := max C 0
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 C₀
  have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ B := by simp [B, C₀]
  let sm : ℕ → SimpleFunc (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ SimpleFunc.approxOn φ hφm B 0 h0B m
  have hsm_le : ∀ m x, ‖sm m x‖ ≤ C₀ := fun m x ↦ by
    simpa [B] using SimpleFunc.approxOn_mem hφm h0B m x
  have hdec_m : ∀ m, chargePair μ (sm m) = ∫ γ, chargePair (curveCharge hℓ γ) (sm m) ∂ν := by
    intro m
    rw [chargePair_simpleFunc μ (sm m)]
    have hint : ∀ v ∈ (sm m).range.erase 0,
        Integrable (fun γ : CurveSpace n ℓ ↦
          chargePair (curveCharge hℓ γ) ((sm m ⁻¹' {v}).indicator (fun _ ↦ v))) ν := fun v _ ↦
      Integrable.of_bound
        (measurable_curveCharge_pair hℓ
          (measurable_const.indicator ((sm m).measurableSet_preimage {v}))
          (isBounded_of_norm_le ‖v‖ fun x ↦ by
            by_cases hx : x ∈ sm m ⁻¹' {v} <;> simp [hx])).aestronglyMeasurable
        (ℓ * ‖v‖)
        (Filter.Eventually.of_forall fun γ ↦ by
          simpa using abs_chargePair_curveCharge_le hℓ γ
            (φ := (sm m ⁻¹' {v}).indicator (fun _ : EuclideanSpace ℝ (Fin n) ↦ v))
            (measurable_const.indicator ((sm m).measurableSet_preimage {v})) (C := ‖v‖)
            fun x ↦ by by_cases hx : x ∈ sm m ⁻¹' {v} <;> simp [hx])
    have hrhs_eq : ∫ γ, chargePair (curveCharge hℓ γ) (sm m) ∂ν =
        ∑ v ∈ (sm m).range.erase 0,
          ∫ γ, chargePair (curveCharge hℓ γ) ((sm m ⁻¹' {v}).indicator (fun _ ↦ v)) ∂ν := by
      simp_rw [fun γ ↦ chargePair_simpleFunc (curveCharge hℓ γ) (sm m),
        ← fun γ v ↦ chargePair_indicator_const (curveCharge hℓ γ)
          ((sm m).measurableSet_preimage {v}) v]
      exact integral_finsetSum _ hint
    rw [hrhs_eq]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← chargePair_indicator_const μ ((sm m).measurableSet_preimage {v}) v]
    exact chargePair_indicator_eq_integral hℓ hdec ((sm m).measurableSet_preimage {v}) v
  obtain ⟨f, hfm, hf_le, _, _, _, hpair⟩ := exists_polarDensity μ
  have hlhs_tend : Tendsto (fun m ↦ chargePair μ (sm m)) atTop (𝓝 (chargePair μ φ)) := by
    rw [hpair φ hφm hφb]
    simp_rw [fun m ↦ hpair (sm m) (sm m).measurable (isBounded_of_norm_le C₀ (hsm_le m))]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C₀)
      (fun m ↦ (continuous_inner.measurable.comp
        (hfm.prodMk (sm m).measurable)).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul (hf_le x) (hsm_le m x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
      (Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.inner
        (SimpleFunc.tendsto_approxOn hφm h0B
          (subset_closure (by simp [B, C₀, (hC _ ⟨_, rfl⟩).trans (le_max_left C 0)]))))
  have hrhs_tend : Tendsto (fun m ↦ ∫ γ, chargePair (curveCharge hℓ γ) (sm m) ∂ν) atTop
      (𝓝 (∫ γ, chargePair (curveCharge hℓ γ) φ ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ℓ * C₀)
      (fun m ↦ (measurable_curveCharge_pair hℓ (sm m).measurable
        (isBounded_of_norm_le C₀ (hsm_le m))).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ Filter.Eventually.of_forall fun γ ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_chargePair_curveCharge_le hℓ γ (sm m).measurable (hsm_le m)).trans_eq
          (by simp [C₀]))
      (Filter.Eventually.of_forall fun γ ↦ ?_)
    rw [chargePair_curveCharge hℓ γ hφm hφb]
    simp_rw [fun m ↦ chargePair_curveCharge hℓ γ (sm m).measurable
      (isBounded_of_norm_le C₀ (hsm_le m)),
      intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C₀)
      (fun m ↦ (continuous_inner.measurable.comp
        (((sm m).measurable.comp (curveExt_lipschitzWith hℓ γ).continuous.measurable).prodMk
          (measurable_deriv _))).aestronglyMeasurable)
      (integrableOn_const (by simp))
      (fun m ↦ Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul (hsm_le m _) (norm_deriv_curveExt_le hℓ γ t) (norm_nonneg _)
            (le_max_right C 0)).trans_eq (mul_one _)))
      (Filter.Eventually.of_forall fun t ↦
        (SimpleFunc.tendsto_approxOn hφm h0B
          (subset_closure (by simp [B, C₀, (hC _ ⟨_, rfl⟩).trans (le_max_left C 0)]))).inner
          tendsto_const_nhds)
  exact tendsto_nhds_unique (hlhs_tend.congr hdec_m) hrhs_tend

end WeakExtension

end Papers.arxiv_2405_13406
