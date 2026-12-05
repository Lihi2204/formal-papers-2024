module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Cabello Sánchez, Daniel Morales
   González, "A natural correspondence between quasiconcave functions and fuzzy norms",
   arXiv:2402.01283, https://arxiv.org/abs/2402.01283, DOI:
   https://doi.org/10.1016/j.fss.2022.10.005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_01283.Characterization

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Monotone

/-!
# Continuity and Convergence in Finite-Dimensional Fuzzy Normed Linear Spaces

This module formalizes Section 3.1 ("Finite-dimensional spaces", lines 248–415) of Javier Cabello
Sánchez and Daniel Morales González, *A natural correspondence between quasiconcave functions and
fuzzy norms* (`arXiv:2402.01283v1`), including self-contained proofs of Crouzeix's continuity
criteria for quasiconcave functions (Proposition 3.1 and Theorem 3.2), and establishing that on any
finite-dimensional Hausdorff topological vector space over `𝕜` (`ℝ` or `ℂ`):

1. **Crouzeix's quasiconcave continuity criteria (Proposition 3.1 & Theorem 3.2)**: line-propagation
   continuity when `f a < f b` with `f` continuous at `b`, and equivalence of continuity at `a` with
   directional continuity along every line through `a` on any finite-dimensional Hausdorff real TVS.
2. **Continuity at the origin (Lemma 3.7)**: for every scale parameter `t₀ ≥ 0` (and every `t₀ ∈ ℝ`
   for `extendReal`), the cross-section `x ↦ N(x, t₀)` is continuous at `x = 0` without assuming
   Conditions `(N6)` or `(N7)`.
3. **Equivalence of fuzzy convergence and topological convergence (Proposition 3.8)**: for every
   sequence `(uₙ)` in `X`, `N(uₙ, t) → 1` for all `t > 0` holds if and only if `uₙ → 0` in the
   unique Hausdorff linear topology on `X`; consequently, fuzzy convergence and fuzzy continuity of
   arbitrary maps between finite-dimensional fuzzy normed linear spaces coincide with topological
   convergence and continuity.
4. **Continuity and radial characterization of `N(·, t₀)` (Theorem 3.9)**: fuzzy continuity of
   `x ↦ N(x, t₀)` is equivalent to topological continuity for every `t₀ ≥ 0`, holds unconditionally
   at `x₀ = 0`, and for `t₀ > 0` with `N(x₀, t₀) < 1` is equivalent to continuity of the radial
   scale profile `t ↦ N(x₀, t)` (or `N.extendReal x₀`) at `t₀`.
5. **Boundary counterexample at `t₀ = 0` (`halfFloorStandard`) and Remark 3.10**: the `[1/2, 1]`
   rescaled standard fuzzy norm refutes extending the radial equivalence of Theorem 3.9 to `t₀ = 0`;
   `N_ℝ(·, t₀)` fails to be (fuzzy) continuous at `±t₀` for `t₀ > 0`; and under Condition `(N7)` on
   a finite-dimensional space, `x ↦ N(x, t₀)` is continuous whenever `N(x₀, t₀) < 1` (and `N` is
   jointly continuous at `(x₀, t₀)` whenever `t₀ > 0` and `N(x₀, t₀) < 1`).

## Main declarations

- Crouzeix's quasiconcave continuity criteria:
  `FuzzyNorm.quasiconcaveOn_continuousAt_of_lt_of_line`,
  `FuzzyNorm.quasiconcaveOn_continuousAt_iff_line_of_lt`,
  `FuzzyNorm.quasiconcaveOn_continuousAt_iff_forall_line`,
  `FuzzyNorm.quasiconcaveOn_continuousAt_pi_iff_forall_line`,
  `FuzzyNorm.quasiconcaveOn_continuousAt_euclideanSpace_iff_forall_line`.
- Continuity at zero: `FuzzyNorm.continuousAt_zero`, `FuzzyNorm.continuousAt_extendReal_zero`.
- Finite-dimensional convergence & mapping continuity: `FuzzyNorm.tendstoFuzzy_zero_iff_tendsto`,
  `FuzzyNorm.forall_pos_tendsto_one_iff_tendsto_zero`, `FuzzyNorm.tendstoFuzzy_iff_tendsto`,
  `FuzzyNorm.fuzzyContinuousAt_iff_continuousAt`, `FuzzyNorm.fuzzyContinuous_iff_continuous`.
- Section continuity & radial equivalence: `FuzzyNorm.fuzzyContinuousAt_eval_iff_continuousAt`,
  `FuzzyNorm.fuzzyContinuousAt_eval_scalarField_iff_continuousAt`,
  `FuzzyNorm.fuzzyContinuous_eval_iff_continuous`, `FuzzyNorm.fuzzyContinuousAt_eval_zero`,
  `FuzzyNorm.continuousAt_eval_iff_continuousAt_scale`,
  `FuzzyNorm.continuousAt_eval_iff_continuousAt_extendReal`,
  `FuzzyNorm.fuzzyContinuousAt_eval_iff_continuousAt_scale`.
- Boundary `t₀ = 0` counterexample: `FuzzyNorm.halfFloorStandard`,
  `FuzzyNorm.continuousAt_halfFloorStandard_eval_zero`,
  `FuzzyNorm.not_continuousAt_halfFloorStandard_one_zero`,
  `FuzzyNorm.not_continuousAt_extendReal_halfFloorStandard_one_zero`,
  `FuzzyNorm.halfFloorStandard_real_counterexample_at_zero`.
- Remark 3.10 (`N_ℝ` discontinuities & `(N7)` regularity):
  `FuzzyNorm.not_continuousAt_toAdmissibleQuasiconcave_scalarField_one`,
  `FuzzyNorm.not_continuousAt_toAdmissibleQuasiconcave_scalarField_neg_one`,
  `FuzzyNorm.not_fuzzyContinuousAt_toAdmissibleQuasiconcave_scalarField_one`,
  `FuzzyNorm.not_fuzzyContinuousAt_toAdmissibleQuasiconcave_scalarField_neg_one`,
  `FuzzyNorm.not_continuousAt_scalarField_eval_coe`,
  `FuzzyNorm.not_continuousAt_scalarField_eval_neg_coe`,
  `FuzzyNorm.not_fuzzyContinuousAt_scalarField_eval_coe`,
  `FuzzyNorm.not_fuzzyContinuousAt_scalarField_eval_neg_coe`,
  `FuzzyNorm.IsN7.continuousAt_eval_of_lt_one`,
  `FuzzyNorm.IsN7.continuousAt_uncurry_of_pos_of_lt_one`.

## Source correspondence

All references point to `QCfuzzyv2.tex` (`arXiv:2402.01283v1`); declarations reside in
`namespace Papers.arxiv_2402_01283`:

- Proposition 3.1 (Crouzeix line propagation, lines 265–269):
  `FuzzyNorm.quasiconcaveOn_continuousAt_of_lt_of_line`,
  `FuzzyNorm.quasiconcaveOn_continuousAt_iff_line_of_lt`.
- Theorem 3.2 (Crouzeix finite-dimensional directional continuity, lines 271–274):
  `FuzzyNorm.quasiconcaveOn_continuousAt_iff_forall_line`,
  `FuzzyNorm.quasiconcaveOn_continuousAt_pi_iff_forall_line`,
  `FuzzyNorm.quasiconcaveOn_continuousAt_euclideanSpace_iff_forall_line`.
- Lemma 3.7 (continuity of `N(·, t₀)` at `x = 0`, lines 313–327): `FuzzyNorm.continuousAt_zero`,
  `FuzzyNorm.continuousAt_extendReal_zero`.
- Proposition 3.8 (equivalence of fuzzy and topological convergence in finite dimensions,
  lines 329–378) and Section 3 opening claim (lines 245–246):
  `FuzzyNorm.tendstoFuzzy_zero_iff_tendsto`, `FuzzyNorm.forall_pos_tendsto_one_iff_tendsto_zero`,
  `FuzzyNorm.tendstoFuzzy_iff_tendsto`, `FuzzyNorm.fuzzyContinuousAt_iff_continuousAt`,
  `FuzzyNorm.fuzzyContinuous_iff_continuous`.
- Theorem 3.9 (continuity and radial scale characterization of `N(·, t₀)`, lines 380–398):
  `FuzzyNorm.fuzzyContinuousAt_eval_iff_continuousAt`,
  `FuzzyNorm.fuzzyContinuousAt_eval_scalarField_iff_continuousAt`,
  `FuzzyNorm.fuzzyContinuous_eval_iff_continuous`, `FuzzyNorm.fuzzyContinuousAt_eval_zero`,
  `FuzzyNorm.continuousAt_eval_iff_continuousAt_scale`,
  `FuzzyNorm.continuousAt_eval_iff_continuousAt_extendReal`,
  `FuzzyNorm.fuzzyContinuousAt_eval_iff_continuousAt_scale`.
- Remark 3.10 (`f_ℝ` and `N_ℝ(·, t₀)` discontinuities at `±1` / `±t₀` and continuity under `(N7)`,
  lines 400–414): `FuzzyNorm.not_continuousAt_toAdmissibleQuasiconcave_scalarField_one`,
  `FuzzyNorm.not_continuousAt_toAdmissibleQuasiconcave_scalarField_neg_one`,
  `FuzzyNorm.not_fuzzyContinuousAt_toAdmissibleQuasiconcave_scalarField_one`,
  `FuzzyNorm.not_fuzzyContinuousAt_toAdmissibleQuasiconcave_scalarField_neg_one`,
  `FuzzyNorm.not_continuousAt_scalarField_eval_coe`,
  `FuzzyNorm.not_continuousAt_scalarField_eval_neg_coe`,
  `FuzzyNorm.not_fuzzyContinuousAt_scalarField_eval_coe`,
  `FuzzyNorm.not_fuzzyContinuousAt_scalarField_eval_neg_coe`,
  `FuzzyNorm.IsN7.continuousAt_eval_of_lt_one`,
  `FuzzyNorm.IsN7.continuousAt_uncurry_of_pos_of_lt_one`.
-/

@[expose] public section

open Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2402_01283

namespace FuzzyNorm

/-! ### 0. Crouzeix's Quasiconcave Continuity Criteria (Proposition 3.1 & Theorem 3.2) -/

section QuasiconcaveContinuity

/-- Crouzeix's line-propagation continuity criterion (Proposition 3.1): if `f : E → ℝ` is
quasiconcave, `f a < f b`, `f` is continuous at `b`, and `t ↦ f (a + t • (a - b))` is continuous
at `0`, then `f` is continuous at `a`. -/
theorem quasiconcaveOn_continuousAt_of_lt_of_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {f : E → ℝ}
    (hf : QuasiconcaveOn ℝ Set.univ f) {a b : E} (hlt : f a < f b) (hb : ContinuousAt f b)
    (hline : ContinuousAt (fun t : ℝ ↦ f (a + t • (a - b))) 0) :
    ContinuousAt f a := by
  rw [ContinuousAt, tendsto_order]
  refine ⟨fun r hr ↦ ?_, fun R hR ↦ ?_⟩
  · have hr_b : r < f b := hr.trans hlt
    have hline_r : ∀ᶠ t : ℝ in 𝓝 0, r < f (a + t • (a - b)) :=
      hline.eventually (Ioi_mem_nhds (by simpa using hr))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hline_r
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ_pos
    have hfc : r < f (a + t • (a - b)) := by
      refine hδ ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self hδ_pos
    let c : E := a + t • (a - b)
    let y : E → E := fun x ↦ ((1 + t) / t) • x - (1 / t) • c
    have hy_cont : Continuous y :=
      (continuous_id.const_smul ((1 + t) / t)).sub continuous_const
    have hy_a : y a = b := by
      dsimp [y, c]
      rw [smul_add, smul_smul, smul_sub]
      have h1 : (1 + t) / t = 1 + 1 / t := by rw [add_div, div_self ht_pos.ne', add_comm]
      have h2 : (1 / t) * t = 1 := one_div_mul_cancel ht_pos.ne'
      rw [h1, h2, add_smul, one_smul, one_smul]
      abel
    have hy_ev : ∀ᶠ x in 𝓝 a, r < f (y x) := by
      have hU : ∀ᶠ z in 𝓝 (y a), r < f z := hy_a.symm ▸ hb.eventually (Ioi_mem_nhds hr_b)
      exact hy_cont.continuousAt.eventually hU
    filter_upwards [hy_ev] with x hfx
    have h1t_pos : 0 < 1 + t := by linarith
    have hu_nonneg : 0 ≤ 1 / (1 + t) := by positivity
    have hv_nonneg : 0 ≤ t / (1 + t) := by positivity
    have hsum : 1 / (1 + t) + t / (1 + t) = 1 := by rw [← add_div, div_self h1t_pos.ne']
    have hcomb : (1 / (1 + t)) • c + (t / (1 + t)) • y x = x := by
      dsimp [y]
      rw [smul_sub, smul_smul, smul_smul]
      have hc1 : (t / (1 + t)) * ((1 + t) / t) = 1 := by
        rw [div_mul_div_comm, mul_comm t, div_self (mul_ne_zero h1t_pos.ne' ht_pos.ne')]
      have hc2 : (t / (1 + t)) * (1 / t) = 1 / (1 + t) := by
        rw [div_mul_div_comm, mul_comm (1 + t) t, mul_div_mul_left 1 (1 + t) ht_pos.ne']
      rw [hc1, hc2, one_smul]
      abel
    have hmin := (quasiconcaveOn_iff_min_le.mp hf).2 (mem_univ c) (mem_univ (y x))
      hu_nonneg hv_nonneg hsum
    rw [hcomb] at hmin
    exact (lt_min hfc hfx).trans_le hmin
  · let R' : ℝ := min R ((f a + f b) / 2)
    have hfa_R' : f a < R' := lt_min hR (by linarith)
    have hR'_fb : R' < f b := (min_le_right _ _).trans_lt (by linarith)
    have hR'_R : R' ≤ R := min_le_left _ _
    have hline_R' : ∀ᶠ t : ℝ in 𝓝 0, f (a + t • (a - b)) < R' :=
      hline.eventually (Iio_mem_nhds (by simpa using hfa_R'))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hline_R'
    let t : ℝ := min (δ / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
    have ht_lt_one : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hfc : f (a + (-t) • (a - b)) < R' := by
      refine hδ ?_
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    let c : E := a + (-t) • (a - b)
    let y : E → E := fun x ↦ (1 / t) • c - ((1 - t) / t) • x
    have hy_cont : Continuous y :=
      continuous_const.sub (continuous_id.const_smul ((1 - t) / t))
    have hc_eq : c = (1 - t) • a + t • b := by
      dsimp [c]
      rw [neg_smul, smul_sub, sub_smul, one_smul]
      abel
    have hy_a : y a = b := by
      dsimp [y]
      rw [hc_eq, smul_add, smul_smul, smul_smul]
      have h1 : (1 / t) * (1 - t) = (1 - t) / t := by ring
      have h2 : (1 / t) * t = 1 := one_div_mul_cancel ht_pos.ne'
      rw [h1, h2, one_smul, add_sub_cancel_left]
    have hy_ev : ∀ᶠ x in 𝓝 a, R' < f (y x) := by
      have hU : ∀ᶠ z in 𝓝 (y a), R' < f z := hy_a.symm ▸ hb.eventually (Ioi_mem_nhds hR'_fb)
      exact hy_cont.continuousAt.eventually hU
    filter_upwards [hy_ev] with x hfx
    have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_lt_one.le
    have hsum : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hcomb : (1 - t) • x + t • y x = c := by
      dsimp [y]
      rw [smul_sub, smul_smul, smul_smul]
      have h1 : t * (1 / t) = 1 := mul_one_div_cancel ht_pos.ne'
      have h2 : t * ((1 - t) / t) = 1 - t := mul_div_cancel₀ (1 - t) ht_pos.ne'
      rw [h1, h2, one_smul]
      abel
    have hmin := (quasiconcaveOn_iff_min_le.mp hf).2 (mem_univ x) (mem_univ (y x))
      h1t_nonneg ht_pos.le hsum
    rw [hcomb] at hmin
    have hfx_lt : f x < R' := by
      by_contra hge
      push Not at hge
      have : R' ≤ min (f x) (f (y x)) := le_min hge hfx.le
      linarith [this.trans hmin, hfc]
    exact hfx_lt.trans_le hR'_R

/-- Equivalence form of Crouzeix's line-propagation criterion (Proposition 3.1): when `f a < f b`
and `f` is continuous at `b`, `f` is continuous at `a` if and only if `t ↦ f (a + t • (a - b))` is
continuous at `0`. -/
theorem quasiconcaveOn_continuousAt_iff_line_of_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {f : E → ℝ}
    (hf : QuasiconcaveOn ℝ Set.univ f) {a b : E} (hlt : f a < f b) (hb : ContinuousAt f b) :
    ContinuousAt f a ↔ ContinuousAt (fun t : ℝ ↦ f (a + t • (a - b))) 0 := by
  refine ⟨fun ha ↦ ?_, quasiconcaveOn_continuousAt_of_lt_of_line hf hlt hb⟩
  have haff : Continuous (fun t : ℝ ↦ a + t • (a - b)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ha' : ContinuousAt f (a + (0 : ℝ) • (a - b)) := by simpa using ha
  exact ContinuousAt.comp (f := fun t : ℝ ↦ a + t • (a - b)) ha' haff.continuousAt

/-- Crouzeix's finite-dimensional directional continuity theorem (Theorem 3.2): on any
finite-dimensional Hausdorff real topological vector space `E`, a quasiconcave function
`f : E → ℝ` is continuous at `a` if and only if `t ↦ f (a + t • b)` is continuous at `0` for every
`b : E`. -/
theorem quasiconcaveOn_continuousAt_iff_forall_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : QuasiconcaveOn ℝ Set.univ f) {a : E} :
    ContinuousAt f a ↔ ∀ b : E, ContinuousAt (fun t : ℝ ↦ f (a + t • b)) 0 := by
  refine ⟨fun hfa b ↦ ?_, fun hlines ↦ ?_⟩
  · have haff : Continuous (fun t : ℝ ↦ a + t • b) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hfa' : ContinuousAt f (a + (0 : ℝ) • b) := by simpa using hfa
    exact ContinuousAt.comp (f := fun t : ℝ ↦ a + t • b) hfa' haff.continuousAt
  · rw [ContinuousAt, tendsto_order]
    refine ⟨fun r hr ↦ ?_, fun R hR ↦ ?_⟩
    · let d : ℕ := Module.finrank ℝ E
      let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
      by_cases hd : d = 0
      · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd
        exact Eventually.of_forall fun x ↦ (Subsingleton.elim x a).symm ▸ hr
      · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
        have hex : ∀ i : Fin d, ∃ δ : ℝ, 0 < δ ∧
            ∀ t : ℝ, |t| < δ → r < f (a + t • b i) := by
          intro i
          have hev := (hlines (b i)).eventually (Ioi_mem_nhds (by simpa using hr))
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
          exact ⟨δ, hδ_pos, fun t ht ↦ hδ (by simpa [Real.dist_eq] using ht)⟩
        choose δ hδ_pos hδ using hex
        have huniv_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
          Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
        let δ₀ : ℝ := (Finset.univ.inf' huniv_ne δ) / 2
        have hδ₀_pos : 0 < δ₀ := by
          have hinf_pos : 0 < Finset.univ.inf' huniv_ne δ :=
            (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ hδ_pos i
          exact half_pos hinf_pos
        have hδ₀_lt : ∀ i : Fin d, δ₀ < δ i := fun i ↦
          (half_lt_self ((Finset.lt_inf'_iff huniv_ne).mpr fun j _ ↦ hδ_pos j)).trans_le
            (Finset.inf'_le δ (Finset.mem_univ i))
        have hS_conv : Convex ℝ {z : E | r < f z} := by
          have hset : {z ∈ (Set.univ : Set E) | r < f z} = {z : E | r < f z} := by ext; simp
          rw [← hset]
          exact hf.convex_gt r
        have hpos_mem : ∀ i : Fin d, a + δ₀ • b i ∈ {z : E | r < f z} := fun i ↦
          hδ i δ₀ (by rw [abs_of_pos hδ₀_pos]; exact hδ₀_lt i)
        have hneg_mem : ∀ i : Fin d, a + (-δ₀) • b i ∈ {z : E | r < f z} := fun i ↦
          hδ i (-δ₀) (by rw [abs_neg, abs_of_pos hδ₀_pos]; exact hδ₀_lt i)
        let L : E ≃L[ℝ] (Fin d → ℝ) := b.equivFunL
        have hU_nhds : ∀ᶠ x in 𝓝 a, ∀ i : Fin d, |L (x - a) i| < δ₀ / (d : ℝ) := by
          rw [eventually_all]
          intro i
          have hcont : Continuous (fun x : E ↦ |L (x - a) i|) :=
            continuous_abs.comp (((continuous_apply i).comp L.continuous).comp
              (continuous_id.sub continuous_const))
          have h0 : |L (a - a) i| < δ₀ / (d : ℝ) := by
            simp [div_pos hδ₀_pos hd_pos]
          exact hcont.continuousAt.eventually (Iio_mem_nhds h0)
        filter_upwards [hU_nhds] with x hx
        let c : Fin d → ℝ := fun i ↦ L (x - a) i
        let w : Fin d → ℝ := fun i ↦ |c i| / δ₀
        let w₀ : ℝ := 1 - ∑ i : Fin d, w i
        let p : Fin d → E := fun i ↦ if 0 ≤ c i then a + δ₀ • b i else a + (-δ₀) • b i
        have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (abs_nonneg _) hδ₀_pos.le
        have hsum_lt : ∑ i : Fin d, w i < 1 := by
          calc ∑ i : Fin d, w i
              < ∑ _i : Fin d, (1 / (d : ℝ)) := by
                refine Finset.sum_lt_sum_of_nonempty huniv_ne fun i _ ↦ ?_
                dsimp [w]
                rw [div_lt_iff₀ hδ₀_pos]
                have := hx i
                have hmul : (1 / (d : ℝ)) * δ₀ = δ₀ / (d : ℝ) := by ring
                rwa [hmul]
            _ = 1 := by simp [hd_pos.ne']
        have hw₀_nonneg : 0 ≤ w₀ := sub_nonneg.mpr hsum_lt.le
        let W : Option (Fin d) → ℝ := Option.elim' w₀ w
        let P : Option (Fin d) → E := Option.elim' a p
        have hW_nonneg : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ W o := by
          rintro (_ | i) _
          · exact hw₀_nonneg
          · exact hw_nonneg i
        have hW_sum : ∑ o : Option (Fin d), W o = 1 := by
          rw [Fintype.sum_option]
          dsimp [W, w₀]
          ring
        have hP_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin d))), P o ∈ {z : E | r < f z} := by
          rintro (_ | i) _
          · exact hr
          · dsimp [P, p]
            split_ifs
            · exact hpos_mem i
            · exact hneg_mem i
        have hcomb : ∑ o : Option (Fin d), W o • P o = x := by
          rw [Fintype.sum_option]
          dsimp [W, P]
          have hterm : ∀ i : Fin d, w i • p i = w i • a + c i • b i := by
            intro i
            dsimp [w, p]
            split_ifs with hci
            · rw [smul_add, smul_smul, abs_of_nonneg hci, div_mul_cancel₀ _ hδ₀_pos.ne']
            · push Not at hci
              rw [smul_add, smul_smul, abs_of_neg hci, neg_div, mul_neg, neg_mul, neg_neg,
                div_mul_cancel₀ _ hδ₀_pos.ne']
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
          have hcoef : w₀ • a + (∑ i : Fin d, w i) • a = a := by
            rw [← add_smul]
            have : w₀ + ∑ i : Fin d, w i = 1 := by dsimp [w₀]; ring
            rw [this, one_smul]
          have hbasis : ∑ i : Fin d, c i • b i = x - a := by
            simpa [c, L] using b.sum_repr (x - a)
          rw [← add_assoc, hcoef, hbasis, add_sub_cancel]
        have hmem := hS_conv.sum_mem hW_nonneg hW_sum hP_mem
        rwa [hcomb] at hmem
    · by_contra hnot
      let C : Set E := {y : E | R ≤ f (a + y)}
      have hC_conv : Convex ℝ C := by
        intro y₁ hy₁ y₂ hy₂ u v hu hv huv
        have hmin := (quasiconcaveOn_iff_min_le.mp hf).2 (mem_univ (a + y₁)) (mem_univ (a + y₂))
          hu hv huv
        have hcomb : u • (a + y₁) + v • (a + y₂) = a + (u • y₁ + v • y₂) := by
          rw [smul_add, smul_add]
          have ha : u • a + v • a = a := by rw [← add_smul, huv, one_smul]
          calc u • a + u • y₁ + (v • a + v • y₂)
              = (u • a + v • a) + (u • y₁ + v • y₂) := by abel
            _ = a + (u • y₁ + v • y₂) := by rw [ha]
        rw [hcomb] at hmin
        exact (le_min hy₁ hy₂).trans hmin
      have h0_not_mem : (0 : E) ∉ C := by
        intro h0
        change R ≤ f (a + 0) at h0
        rw [add_zero] at h0
        linarith
      have h0_clos : (0 : E) ∈ closure C := by
        rw [mem_closure_iff_frequently]
        have hfreq_a : ∃ᶠ x in 𝓝 a, R ≤ f x := by
          rw [Filter.Frequently]
          intro hev
          exact hnot (hev.mono fun x hx ↦ lt_of_not_ge hx)
        rw [← map_add_left_nhds_zero a, Filter.frequently_map] at hfreq_a
        exact hfreq_a
      obtain ⟨s, hsC, hspan_eq, hli⟩ := exists_linearIndependent ℝ C
      let V : Submodule ℝ E := Submodule.span ℝ C
      have hv_li :
          LinearIndependent ℝ (fun i : s ↦ (⟨i.1, Submodule.subset_span (hsC i.2)⟩ : V)) :=
        hli.of_comp V.subtype
      have hv_span : ⊤ ≤ Submodule.span ℝ
          (Set.range fun i : s ↦ (⟨i.1, Submodule.subset_span (hsC i.2)⟩ : V)) := by
        rintro ⟨x, hx⟩ _
        have hx' : x ∈ Submodule.span ℝ s := hspan_eq ▸ hx
        have hmap : Submodule.map V.subtype
            (Submodule.span ℝ (Set.range fun i : s ↦ (⟨i.1, Submodule.subset_span (hsC i.2)⟩ : V)))
            = Submodule.span ℝ s := by
          rw [Submodule.map_span]
          congr 1
          ext y
          constructor
          · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
            exact i.2
          · intro hy
            exact ⟨⟨y, Submodule.subset_span (hsC hy)⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
        rw [← hmap, Submodule.mem_map] at hx'
        obtain ⟨y, hy, hyx⟩ := hx'
        have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
        exact hy_eq ▸ hy
      let b : Module.Basis s ℝ V := Module.Basis.mk hv_li hv_span
      have _ : Finite s := Module.Finite.finite_basis b
      have _ : Fintype s := Fintype.ofFinite s
      have hs_ne : s.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hVbot : V = ⊥ := by
          dsimp [V]
          rw [← hspan_eq, hempty, Submodule.span_empty]
        have hCempty : C = ∅ := by
          ext y
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hyC
          have hyV : y ∈ V := Submodule.subset_span hyC
          rw [hVbot, Submodule.mem_bot] at hyV
          exact h0_not_mem (hyV ▸ hyC)
        rw [hCempty, closure_empty] at h0_clos
        exact h0_clos
      have _ : Nonempty s := hs_ne.to_subtype
      let d : ℕ := Fintype.card s
      have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      let x : E := (d : ℝ)⁻¹ • ∑ i : s, (i : E)
      let L : V ≃L[ℝ] (s → ℝ) := b.equivFunL
      have hray : ∀ t : ℝ, 0 < t → t < 1 → t • x ∈ C := by
        intro t ht0 ht1
        let ε : ℝ := min (1 / (4 * (d : ℝ))) (t / (4 * (d : ℝ) * (1 - t)))
        have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
        have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
        have hUV_open : IsOpen {v : V | ∀ i : s, |L v i| < ε} := by
          have hset : {v : V | ∀ i : s, |L v i| < ε} =
              ⋂ i : s, {v : V | |L v i| < ε} := by ext v; simp
          rw [hset]
          refine isOpen_iInter_of_finite fun i ↦ ?_
          exact isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply i).comp L.continuous))
        rw [isOpen_induced_iff] at hUV_open
        obtain ⟨U, hU_open, hUV_eq⟩ := hUV_open
        have h0_U : (0 : E) ∈ U := by
          have h0_V : (0 : V) ∈ {v : V | ∀ i : s, |L v i| < ε} := by
            intro i
            simp [hε_pos]
          rw [← hUV_eq] at h0_V
          exact h0_V
        obtain ⟨y, hyU, hyC⟩ := mem_closure_iff.mp h0_clos U hU_open h0_U
        let yV : V := ⟨y, Submodule.subset_span hyC⟩
        have hy_small : ∀ i : s, |L yV i| < ε := by
          have hyV_mem : yV ∈ ((↑) : V → E) ⁻¹' U := hyU
          rw [hUV_eq] at hyV_mem
          exact hyV_mem
        have hy_repr : ∑ i : s, L yV i • (i : E) = y := by
          have hrepr := congrArg ((↑) : V → E) (b.sum_repr yV)
          simpa [L, b] using hrepr
        let Sy : ℝ := ∑ i : s, L yV i
        have hSy_le : Sy ≤ 1 / 4 := by
          calc Sy ≤ ∑ i : s, |L yV i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
            _ ≤ ∑ _i : s, ε := Finset.sum_le_sum fun i _ ↦ (hy_small i).le
            _ = (d : ℝ) * ε := by simp [d]
            _ ≤ (d : ℝ) * (1 / (4 * (d : ℝ))) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) hd_pos.le
            _ = 1 / 4 := by field_simp [hd_pos.ne']
        have h1Sy_pos : 0 < 1 - Sy := by linarith
        let α : ℝ := (1 - t) / (1 - Sy)
        have hα_pos : 0 < α := div_pos h1t_pos h1Sy_pos
        have hα_lt : α < 2 * (1 - t) := by
          dsimp [α]
          rw [div_lt_iff₀ h1Sy_pos]
          nlinarith
        let β : s → ℝ := fun i ↦ t / (d : ℝ) - α * L yV i
        have hβ_nonneg : ∀ i : s, 0 ≤ β i := by
          intro i
          dsimp [β]
          have hprod : α * L yV i ≤ t / (2 * (d : ℝ)) := by
            calc α * L yV i ≤ α * |L yV i| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) hα_pos.le
              _ ≤ (2 * (1 - t)) * ε :=
                  mul_le_mul hα_lt.le (hy_small i).le (abs_nonneg _) (by positivity)
              _ ≤ (2 * (1 - t)) * (t / (4 * (d : ℝ) * (1 - t))) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
              _ = t / (2 * (d : ℝ)) := by field_simp [hd_pos.ne', h1t_pos.ne']; ring
          have hhalf : t / (2 * (d : ℝ)) ≤ t / (d : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hd_pos]
            nlinarith
          linarith
        let W : Option s → ℝ := Option.elim' α β
        let P : Option s → E := Option.elim' y (fun i : s ↦ (i : E))
        have hW_nonneg : ∀ o ∈ (Finset.univ : Finset (Option s)), 0 ≤ W o := by
          rintro (_ | i) _
          · exact hα_pos.le
          · exact hβ_nonneg i
        have hW_sum : ∑ o : Option s, W o = 1 := by
          rw [Fintype.sum_option]
          dsimp [W, β]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
          change α + ((d : ℝ) * (t / (d : ℝ)) - α * Sy) = 1
          have hdt : (d : ℝ) * (t / (d : ℝ)) = t := mul_div_cancel₀ t hd_pos.ne'
          rw [hdt]
          have hαSy : α * (1 - Sy) = 1 - t := div_mul_cancel₀ (1 - t) h1Sy_pos.ne'
          linarith
        have hP_mem : ∀ o ∈ (Finset.univ : Finset (Option s)), P o ∈ C := by
          rintro (_ | i) _
          · exact hyC
          · exact hsC i.2
        have hcomb : ∑ o : Option s, W o • P o = t • x := by
          rw [Fintype.sum_option]
          dsimp [W, P]
          rw [← hy_repr, Finset.smul_sum, ← Finset.sum_add_distrib]
          have hterm :
              ∀ i : s, α • (L yV i • (i : E)) + β i • (i : E) = (t / (d : ℝ)) • (i : E) := by
            intro i
            rw [smul_smul, ← add_smul]
            congr 1
            dsimp [β]
            ring
          simp_rw [hterm, ← Finset.smul_sum, div_eq_mul_inv, mul_smul]
          rfl
        have hmem := hC_conv.sum_mem hW_nonneg hW_sum hP_mem
        rwa [hcomb] at hmem
      have hline_R : ∀ᶠ t : ℝ in 𝓝 0, f (a + t • x) < R :=
        (hlines x).eventually (Iio_mem_nhds (by simpa using hR))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hline_R
      let t₀ : ℝ := min (δ / 2) (1 / 2)
      have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ_pos) (by norm_num)
      have ht₀_lt_one : t₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hge : R ≤ f (a + t₀ • x) := hray t₀ ht₀_pos ht₀_lt_one
      have hlt : f (a + t₀ • x) < R := by
        refine hδ ?_
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
      linarith

/-- Coordinate-space specialization of Crouzeix's directional continuity theorem (Theorem 3.2) on
`Fin n → ℝ`. -/
theorem quasiconcaveOn_continuousAt_pi_iff_forall_line {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : QuasiconcaveOn ℝ Set.univ f) {a : Fin n → ℝ} :
    ContinuousAt f a ↔ ∀ b : Fin n → ℝ, ContinuousAt (fun t : ℝ ↦ f (a + t • b)) 0 :=
  quasiconcaveOn_continuousAt_iff_forall_line hf

/-- Euclidean-space specialization of Crouzeix's directional continuity theorem (Theorem 3.2) on
`EuclideanSpace ℝ (Fin n)`. -/
theorem quasiconcaveOn_continuousAt_euclideanSpace_iff_forall_line {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : QuasiconcaveOn ℝ Set.univ f)
    {a : EuclideanSpace ℝ (Fin n)} :
    ContinuousAt f a ↔
      ∀ b : EuclideanSpace ℝ (Fin n), ContinuousAt (fun t : ℝ ↦ f (a + t • b)) 0 :=
  quasiconcaveOn_continuousAt_iff_forall_line hf

end QuasiconcaveContinuity

/-! ### Private Scalar-Restriction and Linear-Equivalence Transport Helpers -/

section PrivateTransport

@[nolint unusedArguments]
private def RealRestricted (_𝕜 X : Type*) : Type _ := X

private instance instAddCommGroupRealRestricted {𝕜 X : Type*} [AddCommGroup X] :
    AddCommGroup (RealRestricted 𝕜 X) :=
  ‹AddCommGroup X›

private instance instTopologicalSpaceRealRestricted {𝕜 X : Type*} [TopologicalSpace X] :
    TopologicalSpace (RealRestricted 𝕜 X) :=
  ‹TopologicalSpace X›

private instance instT2SpaceRealRestricted {𝕜 X : Type*} [TopologicalSpace X] [T2Space X] :
    T2Space (RealRestricted 𝕜 X) :=
  ‹T2Space X›

private instance instIsTopologicalAddGroupRealRestricted {𝕜 X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] :
    IsTopologicalAddGroup (RealRestricted 𝕜 X) :=
  ‹IsTopologicalAddGroup X›

private instance instModuleRealRealRestricted {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] : Module ℝ (RealRestricted 𝕜 X) :=
  Module.compHom X (algebraMap ℝ 𝕜)

private instance instContinuousSMulRealRestricted {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [ContinuousSMul 𝕜 X] :
    ContinuousSMul ℝ (RealRestricted 𝕜 X) where
  continuous_smul := by
    change Continuous (fun p : ℝ × X ↦ (algebraMap ℝ 𝕜 p.1) • p.2)
    exact ((RCLike.continuous_ofReal (K := 𝕜)).comp continuous_fst).smul continuous_snd

private instance instFiniteDimensionalRealRestricted {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [FiniteDimensional 𝕜 X] :
    FiniteDimensional ℝ (RealRestricted 𝕜 X) :=
  let _ : Module 𝕜 (RealRestricted 𝕜 X) := ‹Module 𝕜 X›
  let eL : X →ₗ[𝕜] RealRestricted 𝕜 X :=
    { toFun := fun x ↦ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let _ : Module.Finite 𝕜 (RealRestricted 𝕜 X) := Module.Finite.of_surjective eL fun y ↦ ⟨y, rfl⟩
  let _ : IsScalarTower ℝ 𝕜 (RealRestricted 𝕜 X) :=
    ⟨fun r c (x : X) ↦ by
      change (r • c) • x = algebraMap ℝ 𝕜 r • (c • x)
      rw [Algebra.smul_def, mul_smul]⟩
  let _ : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
  Module.Finite.trans 𝕜 (RealRestricted 𝕜 X)

private def toRealRestricted (𝕜 : Type*) {X : Type*} (x : X) : RealRestricted 𝕜 X := x

private def ofRealRestricted {𝕜 X : Type*} (x : RealRestricted 𝕜 X) : X := x

private def restrictToRealFuzzyNorm {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (N : FuzzyNorm 𝕜 X) : FuzzyNorm ℝ (RealRestricted 𝕜 X) where
  toFun x t := N (ofRealRestricted x) t
  nonneg' x t := N.nonneg (ofRealRestricted x) t
  le_one' x t := N.le_one (ofRealRestricted x) t
  apply_zero' x := N.apply_zero (ofRealRestricted x)
  eq_one_iff' _ := N.eq_one_iff
  smul' c x t hc := by
    change N ((algebraMap ℝ 𝕜 c) • ofRealRestricted x) t = N (ofRealRestricted x) (t / ‖c‖₊)
    rw [RCLike.algebraMap_eq_ofReal, N.map_ofReal_smul hc]
  min_le_add' x y t s := N.min_le_add (ofRealRestricted x) (ofRealRestricted y) t s
  tendsto_atTop' x := N.tendsto_atTop (ofRealRestricted x)

private def mapRealLinearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (N : FuzzyNorm ℝ E) (e : E ≃ₗ[ℝ] F) : FuzzyNorm ℝ F where
  toFun y t := N (e.symm y) t
  nonneg' y t := N.nonneg (e.symm y) t
  le_one' y t := N.le_one (e.symm y) t
  apply_zero' y := N.apply_zero (e.symm y)
  eq_one_iff' y := by rw [N.eq_one_iff, LinearEquiv.map_eq_zero_iff]
  smul' c y t hc := by rw [e.symm.map_smul, N.map_smul hc]
  min_le_add' x y t s := by rw [e.symm.map_add]; exact N.min_le_add (e.symm x) (e.symm y) t s
  tendsto_atTop' y := N.tendsto_atTop (e.symm y)

private lemma frechetUrysohnSpace_of_finiteDimensional (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [T2Space X]
    [FiniteDimensional 𝕜 X] : FrechetUrysohnSpace X := by
  let v := Module.Basis.ofVectorSpace 𝕜 X
  have _ : Finite (Module.Basis.ofVectorSpaceIndex 𝕜 X) := Module.Finite.finite_basis v
  let L : X ≃L[𝕜] Module.Basis.ofVectorSpaceIndex 𝕜 X → 𝕜 := v.equivFunL
  have _ : FirstCountableTopology X := L.toHomeomorph.isInducing.firstCountableTopology
  infer_instance

end PrivateTransport

/-! ### 1. Continuity at the Origin and Finite-Dimensional Convergence -/

section OriginAndConvergence

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [T2Space X] [FiniteDimensional 𝕜 X]

/-- In any finite-dimensional Hausdorff topological vector space `X` over `𝕜` (`ℝ` or `ℂ`), every
fuzzy norm cross-section `x ↦ N(x, t₀)` is continuous at `x = 0` for every `t₀ ≥ 0`. -/
theorem continuousAt_zero (N : FuzzyNorm 𝕜 X) (t₀ : ℝ≥0) :
    ContinuousAt (fun x : X ↦ N x t₀) 0 := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t₀) with rfl | ht₀
  · have hzero : (fun x : X ↦ N x 0) = fun _ ↦ 0 := by ext x; exact N.apply_zero x
    rw [hzero]
    exact continuousAt_const
  · let f : AdmissibleQuasiconcave ℝ (RealRestricted 𝕜 X) :=
      (restrictToRealFuzzyNorm N).toAdmissibleQuasiconcave
    have hf0 : ContinuousAt f (0 : RealRestricted 𝕜 X) := by
      refine (quasiconcaveOn_continuousAt_iff_forall_line f.quasiconcaveOn).mpr fun b ↦ ?_
      rw [ContinuousAt, zero_add, zero_smul, f.map_zero]
      exact (f.tendsto_zero b).congr fun t ↦ congrArg f (zero_add (t • b)).symm
    have hscale : Continuous (fun x : X ↦ ((t₀ : ℝ) : 𝕜)⁻¹ • x) :=
      continuous_id.const_smul (((t₀ : ℝ) : 𝕜)⁻¹)
    have hf0_zero : ContinuousAt (fun y : X ↦ N y 1) 0 := hf0
    have hf0X : ContinuousAt (fun y : X ↦ N y 1) (((t₀ : ℝ) : 𝕜)⁻¹ • (0 : X)) := by
      simpa [smul_zero] using hf0_zero
    have hcomp := ContinuousAt.comp (f := fun x : X ↦ ((t₀ : ℝ) : 𝕜)⁻¹ • x) hf0X hscale.continuousAt
    exact hcomp.congr (Eventually.of_forall fun x ↦ (N.apply_eq_inv_smul_one x ht₀).symm)

/-- In any finite-dimensional Hausdorff topological vector space `X` over `𝕜`, the real-extended
cross-section `x ↦ N.extendReal x t₀` is continuous at `x = 0` for every `t₀ : ℝ`. -/
theorem continuousAt_extendReal_zero (N : FuzzyNorm 𝕜 X) (t₀ : ℝ) :
    ContinuousAt (fun x : X ↦ N.extendReal x t₀) 0 :=
  N.continuousAt_zero t₀.toNNReal

private lemma tendsto_zero_euclideanSpace_of_tendstoFuzzy {d : ℕ}
    (M : FuzzyNorm ℝ (EuclideanSpace ℝ (Fin d))) {v : ℕ → EuclideanSpace ℝ (Fin d)}
    (hv : M.TendstoFuzzy v 0) :
    Tendsto v atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨δ, hδ_pos, hfreq⟩ := hnot
  simp_rw [dist_zero_right] at hfreq
  obtain ⟨φ, hφ_mono, hφ_norm⟩ := extraction_of_frequently_atTop hfreq
  let r : ℕ → ℝ := fun k ↦ δ / ‖v (φ k)‖
  have hr_pos : ∀ k, 0 < r k := fun k ↦ div_pos hδ_pos (hδ_pos.trans_le (hφ_norm k))
  have hr_le_one : ∀ k, r k ≤ 1 := fun k ↦
    (div_le_one (hδ_pos.trans_le (hφ_norm k))).mpr (hφ_norm k)
  let z : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ r k • v (φ k)
  have hz_sphere : ∀ k, z k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) δ := fun k ↦ by
    have hv_ne : ‖v (φ k)‖ ≠ 0 := (hδ_pos.trans_le (hφ_norm k)).ne'
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos k)]
    exact div_mul_cancel₀ δ hv_ne
  have hz_fuzzy : M.TendstoFuzzy z 0 := by
    rw [M.tendstoFuzzy_zero_iff]
    intro t ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (((M.tendstoFuzzy_zero_iff v).mp hv t ht).comp hφ_mono.tendsto_atTop)
      tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ M.le_one (z k) t)
    let rk : ℝ≥0 := ⟨r k, (hr_pos k).le⟩
    have hrk_pos : 0 < rk := Subtype.mk_lt_mk.mpr (hr_pos k)
    have hrk_le : rk ≤ 1 := Subtype.mk_le_mk.mpr (hr_le_one k)
    have hr_ne : r k ≠ 0 := (hr_pos k).ne'
    change M (v (φ k)) t ≤ M (r k • v (φ k)) t
    rw [M.map_smul hr_ne]
    have hnnnorm : ‖r k‖₊ = rk := by ext; exact abs_of_pos (hr_pos k)
    rw [hnnnorm]
    refine M.mono (v (φ k)) ?_
    rw [le_div_iff₀ hrk_pos]
    exact mul_le_of_le_one_right t.2 hrk_le
  obtain ⟨y, hy_sphere, ψ, hψ_mono, hzψ_conv⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) δ).tendsto_subseq hz_sphere
  have hy_norm : ‖y‖ = δ := by simpa [Metric.mem_sphere, dist_zero_right] using hy_sphere
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (hy_norm.trans_gt hδ_pos).ne'
  obtain ⟨s, hs_pos, hMys_lt⟩ := M.exists_lt_one_of_ne_zero hy_ne
  have hs_coe_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs_pos
  let w : EuclideanSpace ℝ (Fin d) := (2 / (s : ℝ)) • y
  let wm : ℕ → EuclideanSpace ℝ (Fin d) := fun m ↦ (2 / (s : ℝ)) • z (ψ m)
  have hwm_conv : Tendsto wm atTop (𝓝 w) :=
    (continuous_id.const_smul (2 / (s : ℝ))).continuousAt.tendsto.comp hzψ_conv
  let f : AdmissibleQuasiconcave ℝ (EuclideanSpace ℝ (Fin d)) := M.toAdmissibleQuasiconcave
  have hf_half_lt : f ((1 / 2 : ℝ) • w) < 1 := by
    have hhw : (1 / 2 : ℝ) • w = (s : ℝ)⁻¹ • y := by
      dsimp [w]; rw [smul_smul]; congr 1; field_simp [hs_coe_pos.ne']
    rw [hhw, ← M.apply_of_pos_eq_toAdmissibleQuasiconcave y hs_pos]
    exact hMys_lt
  have hwm_ray_one : ∀ {c : ℝ}, 0 < c → Tendsto (fun m ↦ f (c • wm m)) atTop (nhds 1) := by
    intro c hc
    let tc : ℝ≥0 := ⟨(s : ℝ) / (2 * c), by positivity⟩
    have htc_pos : 0 < tc := Subtype.mk_lt_mk.mpr (by positivity)
    have hlim := ((M.tendstoFuzzy_zero_iff z).mp hz_fuzzy tc htc_pos).comp hψ_mono.tendsto_atTop
    refine hlim.congr fun m ↦ ?_
    change M (z (ψ m)) tc = f (c • wm m)
    rw [M.apply_of_pos_eq_toAdmissibleQuasiconcave (z (ψ m)) htc_pos]
    have hsmul_eq : (tc : ℝ)⁻¹ • z (ψ m) = c • wm m := by
      have hcoef : (tc : ℝ)⁻¹ = c * (2 / (s : ℝ)) := by
        change ((s : ℝ) / (2 * c))⁻¹ = c * (2 / (s : ℝ))
        field_simp [hs_coe_pos.ne', hc.ne']
      rw [hcoef, mul_smul]
    rw [hsmul_eq]
  let g : ℝ → ℝ := fun c ↦ if 0 ≤ c then f (c • w) else 1
  have hg_anti : Antitone g := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := ha.trans hab
      simp only [g, ha, hb, ↓reduceIte]
      exact f.antitoneOn_smul_Ici w ha hb hab
    · push Not at ha
      simp only [g, not_le.mpr ha, ↓reduceIte]
      split_ifs
      · exact f.le_one (b • w)
      · exact le_rfl
  have h_not_cnt : ¬ (Set.Ioo (1 / 2 : ℝ) 1).Countable := by
    norm_num [Cardinal.Real.Ioo_countable_iff]
  have hex_cont : ∃ c₀ ∈ Set.Ioo (1 / 2 : ℝ) 1, ContinuousAt g c₀ := by
    by_contra! hnone
    exact h_not_cnt (hg_anti.countable_not_continuousAt.mono fun c hc ↦ hnone c hc)
  obtain ⟨c₀, hc₀_mem, hgc₀⟩ := hex_cont
  have hc₀_pos : 0 < c₀ := by linarith [hc₀_mem.1]
  have hfc₀_cont : ContinuousAt (fun c : ℝ ↦ f (c • w)) c₀ := by
    refine hgc₀.congr ?_
    filter_upwards [Ioi_mem_nhds hc₀_pos] with c hc
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (le_of_lt hc))
  let a : EuclideanSpace ℝ (Fin d) := c₀ • w
  have hfa_lt : f a < f 0 := by
    rw [f.map_zero]
    have hle : f (c₀ • w) ≤ f ((1 / 2 : ℝ) • w) :=
      f.antitoneOn_smul_Ici w (by norm_num : (0 : ℝ) ≤ 1 / 2) hc₀_pos.le hc₀_mem.1.le
    exact hle.trans_lt hf_half_lt
  have hf0_cont : ContinuousAt f 0 := M.continuousAt_zero 1
  have hline : ContinuousAt (fun t : ℝ ↦ f (a + t • (a - 0))) 0 := by
    have haff : Continuous (fun t : ℝ ↦ (1 + t) * c₀) := by fun_prop
    have hfc₀' : ContinuousAt (fun c : ℝ ↦ f (c • w)) (((1 : ℝ) + 0) * c₀) := by
      simpa using hfc₀_cont
    have hcomp := ContinuousAt.comp (f := fun t : ℝ ↦ (1 + t) * c₀) hfc₀' haff.continuousAt
    refine hcomp.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp [a]
    rw [sub_zero, mul_smul, add_smul, one_smul]
  have hfa_cont : ContinuousAt f a :=
    quasiconcaveOn_continuousAt_of_lt_of_line f.quasiconcaveOn hfa_lt hf0_cont hline
  have hc₀wm_conv : Tendsto (fun m ↦ c₀ • wm m) atTop (𝓝 a) :=
    (continuous_id.const_smul c₀).continuousAt.tendsto.comp hwm_conv
  have hlim1 : Tendsto (fun m ↦ f (c₀ • wm m)) atTop (nhds (f a)) :=
    hfa_cont.tendsto.comp hc₀wm_conv
  have hlim2 : Tendsto (fun m ↦ f (c₀ • wm m)) atTop (nhds 1) := hwm_ray_one hc₀_pos
  have hfa_eq_one : f a = 1 := tendsto_nhds_unique hlim1 hlim2
  exact (hfa_lt.trans_eq f.map_zero).ne hfa_eq_one

/-- In any finite-dimensional Hausdorff topological vector space `X` over `𝕜`, fuzzy convergence of
a sequence `u : ℕ → X` to `0` is equivalent to convergence `u → 0` in the linear topology of `X`. -/
theorem tendstoFuzzy_zero_iff_tendsto (N : FuzzyNorm 𝕜 X) {u : ℕ → X} :
    N.TendstoFuzzy u 0 ↔ Tendsto u atTop (𝓝 0) := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · let d : ℕ := Module.finrank ℝ (RealRestricted 𝕜 X)
    have hdim :
        Module.finrank ℝ (RealRestricted 𝕜 X) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]
    let e : RealRestricted 𝕜 X ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearEquiv.ofFinrankEq hdim
    let NR : FuzzyNorm ℝ (RealRestricted 𝕜 X) := restrictToRealFuzzyNorm N
    let NE : FuzzyNorm ℝ (EuclideanSpace ℝ (Fin d)) := mapRealLinearEquiv NR e.toLinearEquiv
    let uR : ℕ → RealRestricted 𝕜 X := fun n ↦ toRealRestricted 𝕜 (u n)
    have hv_fuzzy : NE.TendstoFuzzy (fun n ↦ e (uR n)) 0 := by
      rw [NE.tendstoFuzzy_zero_iff]
      intro t ht
      refine ((N.tendstoFuzzy_zero_iff u).mp hu t ht).congr fun n ↦ ?_
      change N (u n) t = NR (e.symm (e (uR n))) t
      rw [e.symm_apply_apply]
      rfl
    have hv_conv := tendsto_zero_euclideanSpace_of_tendstoFuzzy NE hv_fuzzy
    have hy_conv : Tendsto uR atTop (𝓝 (0 : RealRestricted 𝕜 X)) := by
      have hcomp : Tendsto (e.symm ∘ fun n ↦ e (uR n)) atTop (𝓝 (e.symm 0)) :=
        e.symm.continuous.continuousAt.tendsto.comp hv_conv
      rw [map_zero] at hcomp
      exact hcomp.congr fun n ↦ e.symm_apply_apply (uR n)
    exact hy_conv
  · rw [N.tendstoFuzzy_zero_iff]
    intro t ht
    rw [← N.zero_apply_of_pos ht]
    exact (N.continuousAt_zero t).tendsto.comp hu

/-- Explicit pointwise limit form of `tendstoFuzzy_zero_iff_tendsto`: `(∀ t > 0, N (u n) t → 1)`
holds if and only if `u n → 0` in `X`. -/
theorem forall_pos_tendsto_one_iff_tendsto_zero (N : FuzzyNorm 𝕜 X) {u : ℕ → X} :
    (∀ t : ℝ≥0, 0 < t → Tendsto (fun n ↦ N (u n) t) atTop (nhds 1)) ↔
      Tendsto u atTop (𝓝 0) := by
  rw [← N.tendstoFuzzy_zero_iff u, N.tendstoFuzzy_zero_iff_tendsto]

/-- In any finite-dimensional Hausdorff topological vector space `X` over `𝕜`, fuzzy convergence of
`u : ℕ → X` to `x₀ : X` is equivalent to topological convergence `u → x₀`. -/
theorem tendstoFuzzy_iff_tendsto (N : FuzzyNorm 𝕜 X) {u : ℕ → X} {x₀ : X} :
    N.TendstoFuzzy u x₀ ↔ Tendsto u atTop (𝓝 x₀) := by
  rw [← N.tendstoFuzzy_sub_zero_iff u x₀, N.tendstoFuzzy_zero_iff_tendsto]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using h.add (tendsto_const_nhds (x := x₀))
  · simpa using h.sub (tendsto_const_nhds (x := x₀))

end OriginAndConvergence

section FiniteDimensionalMappings

variable {𝕜₁ U 𝕜₂ V : Type*} [RCLike 𝕜₁] [AddCommGroup U] [Module 𝕜₁ U] [TopologicalSpace U]
  [IsTopologicalAddGroup U] [ContinuousSMul 𝕜₁ U] [T2Space U] [FiniteDimensional 𝕜₁ U]
  [RCLike 𝕜₂] [AddCommGroup V] [Module 𝕜₂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul 𝕜₂ V] [T2Space V] [FiniteDimensional 𝕜₂ V]

/-- Between any two finite-dimensional Hausdorff topological vector spaces `(U, N₁)` and `(V, N₂)`,
fuzzy continuity of `T : U → V` at `x₀` is equivalent to topological continuity at `x₀`. -/
theorem fuzzyContinuousAt_iff_continuousAt (N₁ : FuzzyNorm 𝕜₁ U) (N₂ : FuzzyNorm 𝕜₂ V)
    {T : U → V} {x₀ : U} :
    FuzzyContinuousAt N₁ N₂ T x₀ ↔ ContinuousAt T x₀ := by
  have _ : FrechetUrysohnSpace U := frechetUrysohnSpace_of_finiteDimensional 𝕜₁ U
  rw [fuzzyContinuousAt_iff_seqFuzzyContinuousAt, seqFuzzyContinuousAt_def, ContinuousAt,
    tendsto_nhds_iff_seq_tendsto]
  refine forall_congr' fun u ↦ ?_
  rw [N₁.tendstoFuzzy_iff_tendsto, N₂.tendstoFuzzy_iff_tendsto]

/-- Between any two finite-dimensional Hausdorff topological vector spaces `(U, N₁)` and `(V, N₂)`,
fuzzy continuity of `T : U → V` is equivalent to topological continuity. -/
theorem fuzzyContinuous_iff_continuous (N₁ : FuzzyNorm 𝕜₁ U) (N₂ : FuzzyNorm 𝕜₂ V) {T : U → V} :
    FuzzyContinuous N₁ N₂ T ↔ Continuous T := by
  rw [fuzzyContinuous_def, continuous_iff_continuousAt]
  exact forall_congr' fun x₀ ↦ fuzzyContinuousAt_iff_continuousAt N₁ N₂

end FiniteDimensionalMappings

/-! ### 2. Continuity and Radial Characterization of `N(·, t₀)` -/

section EvalContinuity

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [T2Space X] [FiniteDimensional 𝕜 X]

/-- On a finite-dimensional FNLS `(X, N)`, fuzzy continuity of `x ↦ N(x, t₀)` at `x₀` with respect
to any fuzzy norm `M` on `ℝ` is equivalent to topological continuity of `x ↦ N(x, t₀)` at `x₀`. -/
theorem fuzzyContinuousAt_eval_iff_continuousAt (N : FuzzyNorm 𝕜 X) (M : FuzzyNorm ℝ ℝ)
    (t₀ : ℝ≥0) (x₀ : X) :
    FuzzyContinuousAt N M (fun x : X ↦ N x t₀) x₀ ↔ ContinuousAt (fun x : X ↦ N x t₀) x₀ :=
  fuzzyContinuousAt_iff_continuousAt N M

/-- Specialization of `fuzzyContinuousAt_eval_iff_continuousAt` to the canonical scalar-field fuzzy
norm `FuzzyNorm.scalarField ℝ` (`N_ℝ`). -/
theorem fuzzyContinuousAt_eval_scalarField_iff_continuousAt (N : FuzzyNorm 𝕜 X) (t₀ : ℝ≥0)
    (x₀ : X) :
    FuzzyContinuousAt N (scalarField ℝ) (fun x : X ↦ N x t₀) x₀ ↔
      ContinuousAt (fun x : X ↦ N x t₀) x₀ :=
  N.fuzzyContinuousAt_eval_iff_continuousAt (scalarField ℝ) t₀ x₀

/-- Global equivalence between fuzzy continuity and topological continuity of `x ↦ N(x, t₀)` on a
finite-dimensional FNLS `(X, N)`. -/
theorem fuzzyContinuous_eval_iff_continuous (N : FuzzyNorm 𝕜 X) (M : FuzzyNorm ℝ ℝ) (t₀ : ℝ≥0) :
    FuzzyContinuous N M (fun x : X ↦ N x t₀) ↔ Continuous (fun x : X ↦ N x t₀) :=
  fuzzyContinuous_iff_continuous N M

/-- On a finite-dimensional FNLS `(X, N)`, `x ↦ N(x, t₀)` is always fuzzy continuous at `0` for
every `t₀ ≥ 0` and every codomain fuzzy norm `M` on `ℝ`. -/
theorem fuzzyContinuousAt_eval_zero (N : FuzzyNorm 𝕜 X) (M : FuzzyNorm ℝ ℝ) (t₀ : ℝ≥0) :
    FuzzyContinuousAt N M (fun x : X ↦ N x t₀) 0 :=
  (N.fuzzyContinuousAt_eval_iff_continuousAt M t₀ 0).mpr (N.continuousAt_zero t₀)

/-- Radial scale characterization of continuity on a finite-dimensional FNLS: for `t₀ > 0` and
`N x₀ t₀ < 1` (which automatically forces `x₀ ≠ 0`), `x ↦ N(x, t₀)` is continuous at `x₀` if and
only if the scale profile `t ↦ N(x₀, t)` is continuous at `t₀`. -/
theorem continuousAt_eval_iff_continuousAt_scale (N : FuzzyNorm 𝕜 X) {x₀ : X} {t₀ : ℝ≥0}
    (ht₀ : 0 < t₀) (hN : N x₀ t₀ < 1) :
    ContinuousAt (fun x : X ↦ N x t₀) x₀ ↔ ContinuousAt (N x₀) t₀ := by
  let N' : FuzzyNorm ℝ (RealRestricted 𝕜 X) := restrictToRealFuzzyNorm N
  let f : AdmissibleQuasiconcave ℝ (RealRestricted 𝕜 X) := N'.toAdmissibleQuasiconcave
  have ht₀_real : 0 < (t₀ : ℝ) := NNReal.coe_pos.mpr ht₀
  let y₀ : RealRestricted 𝕜 X := toRealRestricted 𝕜 x₀
  let a : RealRestricted 𝕜 X := (t₀ : ℝ)⁻¹ • y₀
  have hfa_eq : f a = N x₀ t₀ := (N'.apply_of_pos_eq_toAdmissibleQuasiconcave y₀ ht₀).symm
  have hfa_lt : f a < f 0 := by rw [hfa_eq, f.map_zero]; exact hN
  have hf0_cont : ContinuousAt f 0 := N.continuousAt_zero 1
  have heval_iff : ContinuousAt (fun x : X ↦ N x t₀) x₀ ↔ ContinuousAt f a := by
    let S : RealRestricted 𝕜 X ≃ₜ RealRestricted 𝕜 X :=
      Homeomorph.smulOfNeZero (t₀ : ℝ)⁻¹ (inv_ne_zero ht₀_real.ne')
    have hfun : (fun y : RealRestricted 𝕜 X ↦ N' y t₀) = f ∘ S := by
      ext y; exact N'.apply_of_pos_eq_toAdmissibleQuasiconcave y ht₀
    change ContinuousAt (fun y : RealRestricted 𝕜 X ↦ N' y t₀) y₀ ↔ ContinuousAt f (S y₀)
    rw [hfun]
    refine ⟨fun h ↦ ?_, fun h ↦ ContinuousAt.comp (f := S) h S.continuous.continuousAt⟩
    have hcomp := ContinuousAt.comp (f := S.symm)
      (by simpa [S.apply_symm_apply] using h : ContinuousAt (f ∘ S) (S.symm (S y₀)))
      S.symm.continuous.continuousAt
    exact hcomp.congr (Eventually.of_forall fun z ↦ by simp [Function.comp_apply])
  have hline_iff : ContinuousAt (fun s : ℝ ↦ f (a + s • (a - 0))) 0 ↔ ContinuousAt (N x₀) t₀ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hpos : (t₀ : ℝ) ∈ Set.Ioi (0 : ℝ) := ht₀_real
      have hdiv : ContinuousAt (fun r : ℝ ↦ (t₀ : ℝ) / r - 1) (t₀ : ℝ) :=
        (continuousAt_const.div continuousAt_id ht₀_real.ne').sub continuousAt_const
      have h0 : (t₀ : ℝ) / (t₀ : ℝ) - 1 = 0 := by field_simp [ht₀_real.ne']; ring
      have hcomp := ContinuousAt.comp (f := fun r : ℝ ↦ (t₀ : ℝ) / r - 1) (h0.symm ▸ h) hdiv
      have hreal : ContinuousAt (N.extendReal x₀) (t₀ : ℝ) := by
        refine hcomp.congr ?_
        filter_upwards [Ioi_mem_nhds hpos] with r hr
        let r_nn : ℝ≥0 := ⟨r, le_of_lt hr⟩
        have hr_nn_pos : 0 < r_nn := Subtype.mk_lt_mk.mpr hr
        have hr_to : r.toNNReal = r_nn := Real.toNNReal_of_nonneg (le_of_lt hr)
        rw [extendReal_def, hr_to]
        change f (a + ((t₀ : ℝ) / r - 1) • (a - 0)) = N' y₀ r_nn
        rw [N'.apply_of_pos_eq_toAdmissibleQuasiconcave y₀ hr_nn_pos]
        have hvec : a + ((t₀ : ℝ) / r - 1) • (a - 0) = (r_nn : ℝ)⁻¹ • y₀ := by
          have hlin : a + ((t₀ : ℝ) / r - 1) • (a - 0) = ((t₀ : ℝ) / r) • a := by module
          rw [hlin]
          dsimp [a]
          rw [smul_smul]
          congr 1
          change (t₀ : ℝ) / r * (t₀ : ℝ)⁻¹ = r⁻¹
          field_simp [ht₀_real.ne', ne_of_gt hr]
        rw [hvec]
      exact (N.continuousAt_extendReal_iff x₀ t₀).mp hreal
    · have hreal : ContinuousAt (N.extendReal x₀) (t₀ : ℝ) :=
        (N.continuousAt_extendReal_iff x₀ t₀).mpr h
      have hcurve : ContinuousAt (fun s : ℝ ↦ (t₀ : ℝ) / (1 + s)) 0 :=
        continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
      have h0 : (t₀ : ℝ) / (1 + (0 : ℝ)) = (t₀ : ℝ) := by simp
      have hcomp :=
        ContinuousAt.comp (f := fun s : ℝ ↦ (t₀ : ℝ) / (1 + s)) (h0.symm ▸ hreal) hcurve
      refine hcomp.congr ?_
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with s (hs : -1 < s)
      have h1s_pos : 0 < 1 + s := by linarith
      have hdiv_pos : 0 < (t₀ : ℝ) / (1 + s) := div_pos ht₀_real h1s_pos
      let r_nn : ℝ≥0 := ⟨(t₀ : ℝ) / (1 + s), hdiv_pos.le⟩
      have hr_nn_pos : 0 < r_nn := Subtype.mk_lt_mk.mpr hdiv_pos
      have hr_to : ((t₀ : ℝ) / (1 + s)).toNNReal = r_nn := Real.toNNReal_of_nonneg hdiv_pos.le
      rw [Function.comp_apply, extendReal_def, hr_to]
      change N' y₀ r_nn = f (a + s • (a - 0))
      rw [N'.apply_of_pos_eq_toAdmissibleQuasiconcave y₀ hr_nn_pos]
      have hvec : (r_nn : ℝ)⁻¹ • y₀ = a + s • (a - 0) := by
        have hlin : a + s • (a - 0) = (1 + s) • a := by module
        rw [hlin]
        dsimp [a]
        rw [smul_smul]
        congr 1
        change ((t₀ : ℝ) / (1 + s))⁻¹ = (1 + s) * (t₀ : ℝ)⁻¹
        field_simp [ht₀_real.ne', h1s_pos.ne']
      rw [hvec]
  rw [heval_iff, quasiconcaveOn_continuousAt_iff_line_of_lt f.quasiconcaveOn hfa_lt hf0_cont,
    hline_iff]

/-- Real-line extension variant of `continuousAt_eval_iff_continuousAt_scale`: for `t₀ > 0` and
`N x₀ t₀ < 1`, `x ↦ N(x, t₀)` is continuous at `x₀` if and only if `N.extendReal x₀ : ℝ → ℝ` is
continuous at `(t₀ : ℝ)`. -/
theorem continuousAt_eval_iff_continuousAt_extendReal (N : FuzzyNorm 𝕜 X) {x₀ : X} {t₀ : ℝ≥0}
    (ht₀ : 0 < t₀) (hN : N x₀ t₀ < 1) :
    ContinuousAt (fun x : X ↦ N x t₀) x₀ ↔ ContinuousAt (N.extendReal x₀) (t₀ : ℝ) :=
  (N.continuousAt_eval_iff_continuousAt_scale ht₀ hN).trans
    (N.continuousAt_extendReal_iff x₀ t₀).symm

/-- Fuzzy-continuity form of `continuousAt_eval_iff_continuousAt_scale`: for `t₀ > 0`,
`N x₀ t₀ < 1`, and any codomain fuzzy norm `M` on `ℝ`, `x ↦ N(x, t₀)` is fuzzy continuous at `x₀`
if and only if `N x₀` is continuous at `t₀`. -/
theorem fuzzyContinuousAt_eval_iff_continuousAt_scale (N : FuzzyNorm 𝕜 X) (M : FuzzyNorm ℝ ℝ)
    {x₀ : X} {t₀ : ℝ≥0} (ht₀ : 0 < t₀) (hN : N x₀ t₀ < 1) :
    FuzzyContinuousAt N M (fun x : X ↦ N x t₀) x₀ ↔ ContinuousAt (N x₀) t₀ :=
  (N.fuzzyContinuousAt_eval_iff_continuousAt M t₀ x₀).trans
    (N.continuousAt_eval_iff_continuousAt_scale ht₀ hN)

end EvalContinuity

/-! ### 3. Boundary Counterexample at `t₀ = 0` (`halfFloorStandard`) -/

/-- The `[1/2, 1]`-valued rescaling of the standard fuzzy norm on a normed space `X` over `𝕜`,
defined by `N(x, 0) = 0` and `N(x, t) = 1/2 + (1/2) * (t / (t + ‖x‖))` for `t > 0`. This genuine
fuzzy norm satisfies `(N1)`–`(N5)` while jumping from `0` to `1/2` at `t = 0`, refuting the boundary
case `t₀ = 0` of the radial continuity equivalence in Theorem 3.9. -/
noncomputable def halfFloorStandard (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : FuzzyNorm 𝕜 X where
  toFun x t := if t = 0 then 0 else (1 / 2 : ℝ) + (1 / 2 : ℝ) * ((t : ℝ) / ((t : ℝ) + ‖x‖))
  nonneg' x t := by
    split_ifs with ht
    · exact le_rfl
    · have hdiv : 0 ≤ (t : ℝ) / ((t : ℝ) + ‖x‖) := div_nonneg t.2 (add_nonneg t.2 (norm_nonneg x))
      linarith
  le_one' x t := by
    split_ifs with ht
    · exact zero_le_one
    · have hpos : 0 < (t : ℝ) + ‖x‖ :=
        add_pos_of_pos_of_nonneg (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)) (norm_nonneg x)
      have hdiv : (t : ℝ) / ((t : ℝ) + ‖x‖) ≤ 1 :=
        (div_le_one hpos).mpr (le_add_of_nonneg_right (norm_nonneg x))
      linarith
  apply_zero' _ := by simp
  eq_one_iff' x := by
    rw [← (standard 𝕜 X).eq_one_iff]
    refine forall_congr' fun t ↦ imp_congr_right fun ht ↦ ?_
    simp only [ht.ne', ↓reduceIte, standard_apply_of_pos x ht]
    constructor <;> intro h <;> linarith
  smul' c x t hc := by
    have hstd := (standard 𝕜 X).map_smul hc x t
    have hc_nn : ‖c‖₊ ≠ 0 := nnNorm_ne_zero_iff.mpr hc
    by_cases ht : t = 0
    · simp [ht]
    · have hdiv : t / ‖c‖₊ ≠ 0 := div_ne_zero ht hc_nn
      simp only [standard_apply, ht, hdiv, ↓reduceIte] at hstd
      simp [ht, hdiv, hstd]
  min_le_add' x y t s := by
    by_cases ht : t = 0
    · subst ht
      simp only [↓reduceIte, zero_add]
      refine (min_le_left 0 _).trans ?_
      split_ifs <;> positivity
    · by_cases hs : s = 0
      · subst hs
        simp only [ht, ↓reduceIte, add_zero]
        exact (min_le_right _ 0).trans (by positivity)
      · have hts : t + s ≠ 0 := add_ne_zero.mpr (Or.inl ht)
        have hstd := (standard 𝕜 X).min_le_add x y t s
        simp only [standard_apply, ht, hs, hts, ↓reduceIte] at hstd ⊢
        rcases le_total ((t : ℝ) / ((t : ℝ) + ‖x‖)) ((s : ℝ) / ((s : ℝ) + ‖y‖)) with hle | hle
        · rw [min_eq_left hle] at hstd
          rw [min_eq_left (by linarith)]
          linarith
        · rw [min_eq_right hle] at hstd
          rw [min_eq_right (by linarith)]
          linarith
  tendsto_atTop' x := by
    have hstd := (standard 𝕜 X).tendsto_atTop x
    have hlin : Tendsto (fun t : ℝ≥0 ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * standard 𝕜 X x t)
        atTop (nhds ((1 / 2 : ℝ) + (1 / 2 : ℝ) * 1)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hstd)
    norm_num at hlin
    refine hlin.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    have ht0 : t ≠ 0 := ne_of_gt (zero_lt_one.trans_le ht)
    simp [ht0]

section HalfFloorStandardAPI

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

lemma halfFloorStandard_def (x : X) (t : ℝ≥0) :
    halfFloorStandard 𝕜 X x t =
      if t = 0 then 0 else (1 / 2 : ℝ) + (1 / 2 : ℝ) * ((t : ℝ) / ((t : ℝ) + ‖x‖)) := rfl

@[simp, grind =] lemma halfFloorStandard_apply (x : X) (t : ℝ≥0) :
    halfFloorStandard 𝕜 X x t =
      if t = 0 then 0 else (1 / 2 : ℝ) + (1 / 2 : ℝ) * ((t : ℝ) / ((t : ℝ) + ‖x‖)) := rfl

lemma halfFloorStandard_apply_zero (x : X) : halfFloorStandard 𝕜 X x 0 = 0 :=
  (halfFloorStandard 𝕜 X).apply_zero x

/-- Evaluation of `halfFloorStandard 𝕜 X` at `t > 0`. -/
theorem halfFloorStandard_apply_of_pos (x : X) {t : ℝ≥0} (ht : 0 < t) :
    halfFloorStandard 𝕜 X x t = (1 / 2 : ℝ) + (1 / 2 : ℝ) * ((t : ℝ) / ((t : ℝ) + ‖x‖)) := by
  simp [ht.ne']

/-- At `t₀ = 0`, the cross-section `x ↦ halfFloorStandard 𝕜 X x 0` is identically `0` and hence
continuous at every `x₀ : X`. -/
theorem continuousAt_halfFloorStandard_eval_zero (x₀ : X) :
    ContinuousAt (fun x : X ↦ halfFloorStandard 𝕜 X x 0) x₀ := by
  have hzero : (fun x : X ↦ halfFloorStandard 𝕜 X x 0) = fun _ ↦ 0 := by ext x; simp
  rw [hzero]
  exact continuousAt_const

end HalfFloorStandardAPI

/-- On finite-dimensional `X = ℝ` at `x₀ = 1`, the scale profile `t ↦ halfFloorStandard ℝ ℝ 1 t` is
discontinuous at `0` because it jumps from `0` to values `≥ 1 / 2` on `(0, ∞)`. -/
theorem not_continuousAt_halfFloorStandard_one_zero :
    ¬ ContinuousAt (halfFloorStandard ℝ ℝ 1) 0 := by
  intro hcont
  have hev := hcont.eventually (Iio_mem_nhds (by simp : halfFloorStandard ℝ ℝ 1 0 < 1 / 4))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ≥0 := ⟨r / 2, (half_pos hr_pos).le⟩
  have hδ_pos : 0 < δ := Subtype.mk_lt_mk.mpr (half_pos hr_pos)
  have hδ_dist : dist δ 0 < r := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, show (δ : ℝ) = r / 2 from rfl,
      abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos
  have hlt : halfFloorStandard ℝ ℝ 1 δ < 1 / 4 := hr hδ_dist
  rw [halfFloorStandard_apply_of_pos 1 hδ_pos] at hlt
  have hdiv_nonneg : 0 ≤ (δ : ℝ) / ((δ : ℝ) + ‖(1 : ℝ)‖) := by positivity
  linarith

/-- On `X = ℝ` at `x₀ = 1`, the extended scale profile `(halfFloorStandard ℝ ℝ).extendReal 1` is
discontinuous at `0 : ℝ`. -/
theorem not_continuousAt_extendReal_halfFloorStandard_one_zero :
    ¬ ContinuousAt ((halfFloorStandard ℝ ℝ).extendReal 1) 0 := by
  change ¬ ContinuousAt ((halfFloorStandard ℝ ℝ).extendReal 1) ((0 : ℝ≥0) : ℝ)
  rw [(halfFloorStandard ℝ ℝ).continuousAt_extendReal_iff 1 0]
  exact not_continuousAt_halfFloorStandard_one_zero

/-- Complete boundary counterexample for Theorem 3.9 at `t₀ = 0`: on the
finite-dimensional real normed space `X = ℝ`, at `x₀ = 1` and `t₀ = 0`, we have `x₀ ≠ 0`,
`N(x₀, 0) = 0 < 1`, and continuity (and fuzzy continuity) of `x ↦ N(x, 0)` at `x₀`, yet neither
`N x₀` nor `N.extendReal x₀` is continuous at `0`. -/
theorem halfFloorStandard_real_counterexample_at_zero :
    (1 : ℝ) ≠ 0 ∧
      halfFloorStandard ℝ ℝ 1 0 < 1 ∧
      ContinuousAt (fun x : ℝ ↦ halfFloorStandard ℝ ℝ x 0) 1 ∧
      FuzzyContinuousAt (halfFloorStandard ℝ ℝ) (scalarField ℝ)
        (fun x : ℝ ↦ halfFloorStandard ℝ ℝ x 0) 1 ∧
      ¬ ContinuousAt (halfFloorStandard ℝ ℝ 1) 0 ∧
      ¬ ContinuousAt ((halfFloorStandard ℝ ℝ).extendReal 1) 0 :=
  ⟨one_ne_zero, by simp, continuousAt_halfFloorStandard_eval_zero 1,
    ((halfFloorStandard ℝ ℝ).fuzzyContinuousAt_eval_scalarField_iff_continuousAt 0 1).mpr
      (continuousAt_halfFloorStandard_eval_zero 1),
    not_continuousAt_halfFloorStandard_one_zero,
    not_continuousAt_extendReal_halfFloorStandard_one_zero⟩

/-! ### 4. Remark 3.10: Discontinuities of `N_ℝ` and Continuity Under `(N7)` -/

section Remark310

/-- For every `t₀ > 0`, the cross-section `x ↦ scalarField ℝ x t₀` (`N_ℝ(·, t₀)`) is not continuous
at `(t₀ : ℝ)`. -/
theorem not_continuousAt_scalarField_eval_coe {t₀ : ℝ≥0} (ht₀ : 0 < t₀) :
    ¬ ContinuousAt (fun x : ℝ ↦ scalarField ℝ x t₀) (t₀ : ℝ) := by
  have ht₀_real : 0 < (t₀ : ℝ) := NNReal.coe_pos.mpr ht₀
  intro hcont
  have hev := hcont.eventually
    (Iio_mem_nhds (by simp [abs_of_pos ht₀_real] : scalarField ℝ (t₀ : ℝ) t₀ < 1 / 2))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min (r / 2) ((t₀ : ℝ) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos ht₀_real)
  have hδ_lt_t₀ : δ < (t₀ : ℝ) := (min_le_right _ _).trans_lt (half_lt_self ht₀_real)
  have hdist : dist ((t₀ : ℝ) - δ) (t₀ : ℝ) < r := by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hlt := hr hdist
  have hnorm_lt : ‖(t₀ : ℝ) - δ‖ < (t₀ : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hδ_lt_t₀)]
    linarith
  rw [scalarField_apply_of_lt hnorm_lt] at hlt
  norm_num at hlt

/-- For every `t₀ > 0`, the cross-section `x ↦ scalarField ℝ x t₀` (`N_ℝ(·, t₀)`) is not continuous
at `-(t₀ : ℝ)`. -/
theorem not_continuousAt_scalarField_eval_neg_coe {t₀ : ℝ≥0} (ht₀ : 0 < t₀) :
    ¬ ContinuousAt (fun x : ℝ ↦ scalarField ℝ x t₀) (-(t₀ : ℝ)) := by
  intro hcont
  have hneg : ContinuousAt (fun x : ℝ ↦ scalarField ℝ (-x) t₀) (t₀ : ℝ) :=
    ContinuousAt.comp (f := fun x : ℝ ↦ -x) hcont continuous_neg.continuousAt
  simp only [map_neg] at hneg
  exact not_continuousAt_scalarField_eval_coe ht₀ hneg

/-- For every `t₀ > 0`, `x ↦ scalarField ℝ x t₀` is not fuzzy continuous at `(t₀ : ℝ)` with respect
to `scalarField ℝ`. -/
theorem not_fuzzyContinuousAt_scalarField_eval_coe {t₀ : ℝ≥0} (ht₀ : 0 < t₀) :
    ¬ FuzzyContinuousAt (scalarField ℝ) (scalarField ℝ)
        (fun x : ℝ ↦ scalarField ℝ x t₀) (t₀ : ℝ) := by
  rw [(scalarField ℝ).fuzzyContinuousAt_eval_scalarField_iff_continuousAt t₀ (t₀ : ℝ)]
  exact not_continuousAt_scalarField_eval_coe ht₀

/-- For every `t₀ > 0`, `x ↦ scalarField ℝ x t₀` is not fuzzy continuous at `-(t₀ : ℝ)` with respect
to `scalarField ℝ`. -/
theorem not_fuzzyContinuousAt_scalarField_eval_neg_coe {t₀ : ℝ≥0} (ht₀ : 0 < t₀) :
    ¬ FuzzyContinuousAt (scalarField ℝ) (scalarField ℝ)
        (fun x : ℝ ↦ scalarField ℝ x t₀) (-(t₀ : ℝ)) := by
  rw [(scalarField ℝ).fuzzyContinuousAt_eval_scalarField_iff_continuousAt t₀ (-(t₀ : ℝ))]
  exact not_continuousAt_scalarField_eval_neg_coe ht₀

/-- The associated quasiconcave function `f_ℝ = (scalarField ℝ).toAdmissibleQuasiconcave` is not
continuous at `1 : ℝ`. -/
theorem not_continuousAt_toAdmissibleQuasiconcave_scalarField_one :
    ¬ ContinuousAt (scalarField ℝ).toAdmissibleQuasiconcave (1 : ℝ) := by
  have hfun : ((scalarField ℝ).toAdmissibleQuasiconcave : ℝ → ℝ) =
      fun x : ℝ ↦ scalarField ℝ x 1 := rfl
  rw [hfun]
  simpa using not_continuousAt_scalarField_eval_coe (t₀ := 1) zero_lt_one

/-- The associated quasiconcave function `f_ℝ = (scalarField ℝ).toAdmissibleQuasiconcave` is not
continuous at `-1 : ℝ`. -/
theorem not_continuousAt_toAdmissibleQuasiconcave_scalarField_neg_one :
    ¬ ContinuousAt (scalarField ℝ).toAdmissibleQuasiconcave (-1 : ℝ) := by
  have hfun : ((scalarField ℝ).toAdmissibleQuasiconcave : ℝ → ℝ) =
      fun x : ℝ ↦ scalarField ℝ x 1 := rfl
  rw [hfun]
  simpa using not_continuousAt_scalarField_eval_neg_coe (t₀ := 1) zero_lt_one

/-- The associated quasiconcave function `f_ℝ = (scalarField ℝ).toAdmissibleQuasiconcave` is not
fuzzy continuous at `1 : ℝ` with respect to `scalarField ℝ`. -/
theorem not_fuzzyContinuousAt_toAdmissibleQuasiconcave_scalarField_one :
    ¬ FuzzyContinuousAt (scalarField ℝ) (scalarField ℝ)
        (scalarField ℝ).toAdmissibleQuasiconcave (1 : ℝ) := by
  rw [fuzzyContinuousAt_iff_continuousAt]
  exact not_continuousAt_toAdmissibleQuasiconcave_scalarField_one

/-- The associated quasiconcave function `f_ℝ = (scalarField ℝ).toAdmissibleQuasiconcave` is not
fuzzy continuous at `-1 : ℝ` with respect to `scalarField ℝ`. -/
theorem not_fuzzyContinuousAt_toAdmissibleQuasiconcave_scalarField_neg_one :
    ¬ FuzzyContinuousAt (scalarField ℝ) (scalarField ℝ)
        (scalarField ℝ).toAdmissibleQuasiconcave (-1 : ℝ) := by
  rw [fuzzyContinuousAt_iff_continuousAt]
  exact not_continuousAt_toAdmissibleQuasiconcave_scalarField_neg_one

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [T2Space X] [FiniteDimensional 𝕜 X]

/-- Under Condition `(N7)` on a finite-dimensional FNLS `(X, N)`, for every `t₀ ≥ 0` and `x₀ : X`
with `N(x₀, t₀) < 1`, the cross-section `x ↦ N(x, t₀)` is continuous at `x₀`. -/
theorem IsN7.continuousAt_eval_of_lt_one {N : FuzzyNorm 𝕜 X} (hN7 : N.IsN7) {x₀ : X} {t₀ : ℝ≥0}
    (hN : N x₀ t₀ < 1) :
    ContinuousAt (fun x : X ↦ N x t₀) x₀ := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t₀) with rfl | ht₀
  · have hzero : (fun x : X ↦ N x 0) = fun _ ↦ 0 := by ext x; exact N.apply_zero x
    rw [hzero]
    exact continuousAt_const
  · have hx₀ : x₀ ≠ 0 := N.ne_zero_of_lt_one ht₀ hN
    exact (N.continuousAt_eval_iff_continuousAt_scale ht₀ hN).mpr
      ((isN7_iff_nnreal.mp hN7 x₀ hx₀).1.continuousAt)

/-- Under Condition `(N7)` on a finite-dimensional FNLS `(X, N)`, `N` is jointly continuous at every
`(x₀, t₀) ∈ X × ℝ≥0` satisfying `t₀ > 0` and `N(x₀, t₀) < 1`. -/
theorem IsN7.continuousAt_uncurry_of_pos_of_lt_one {N : FuzzyNorm 𝕜 X} (hN7 : N.IsN7) {x₀ : X}
    {t₀ : ℝ≥0} (ht₀ : 0 < t₀) (hN : N x₀ t₀ < 1) :
    ContinuousAt (Function.uncurry N) (x₀, t₀) := by
  let g : X × ℝ≥0 → X := fun p ↦ (((p.2 : ℝ) : 𝕜)⁻¹ • p.1)
  have hsec : ContinuousAt (fun z : X ↦ N z 1) (g (x₀, t₀)) := by
    refine hN7.continuousAt_eval_of_lt_one ?_
    rwa [← N.apply_eq_inv_smul_one x₀ ht₀]
  have ht₀_real : 0 < (t₀ : ℝ) := NNReal.coe_pos.mpr ht₀
  have hmap : ContinuousAt g (x₀, t₀) := by
    have hinv : ContinuousAt (fun p : X × ℝ≥0 ↦ ((p.2 : ℝ) : 𝕜)⁻¹) (x₀, t₀) := by
      refine ContinuousAt.inv₀ ?_ (by exact_mod_cast ht₀_real.ne')
      exact (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.comp
        (NNReal.continuous_coe.continuousAt.comp continuous_snd.continuousAt)
    exact hinv.smul continuous_fst.continuousAt
  have hcomp : ContinuousAt ((fun z : X ↦ N z 1) ∘ g) (x₀, t₀) :=
    ContinuousAt.comp (f := g) hsec hmap
  refine hcomp.congr ?_
  have hopen : IsOpen {p : X × ℝ≥0 | (0 : ℝ≥0) < p.2} := isOpen_lt continuous_const continuous_snd
  filter_upwards [hopen.mem_nhds ht₀] with p hp
  exact (N.apply_eq_inv_smul_one p.1 hp).symm

end Remark310

end FuzzyNorm

end Papers.arxiv_2402_01283
