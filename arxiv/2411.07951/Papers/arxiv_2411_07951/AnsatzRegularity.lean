module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.AnsatzPointwise

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Differentiability and Asymptotics of `V(t)`, `Z_{k,t}`, and `P_{X_k}(Z_{k,t})`

`HasDerivAt` and `ContDiffOn ℝ 1` differentiability of `t ↦ VD1p0 k t β`, `t ↦ ZktD1p0 k t β`,
and `t ↦ P_{X_k}(Z_{k,t})` on `(0, 1 / (2 δ_β))` in `\dot{H}^1(ℝ³)`, exact derivative `d/dt V`,
inner product asymptotic `⟪Z_{k,t}, d/dt V⟫ = 15 √3 π² k / (64 t) + O(δ_β)`, and uniform bound
`‖d/dt Z_{k,t}‖ = O(1)` for Fernández–Medina–Pistoia (*Blowing-up solutions to competitive
critical systems in dimension 3*, `arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.dVD1p0_dt`, `dZktD1p0_dt`, `hasDerivAt_VD1p0`, `hasDerivAt_ZktD1p0`,
  `hasDerivAt_starProjection_Xk_ZktD1p0`, `contDiffOn_VD1p0`, `contDiffOn_ZktD1p0`,
  `contDiffOn_starProjection_Xk_ZktD1p0`:
  `C¹` regularity and explicit derivatives of `V`, `Z_{k,t}`, and `P_{X_k}(Z_{k,t})` in `t`.
* `dVD1p0_dt_eq`, `inner_ZktD1p0_dVD1p0_dt_sub_le`, `norm_dZktD1p0_dt_le`:
  explicit formula for `d/dt V`, asymptotic `⟪Z_{k,t}, d/dt V⟫ = 15√3π²k / (64t) + O(δ_β)`, and
  uniform bound `‖d/dt Z_{k,t}‖ = O(1)` on `[a, b]`.

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Proposition `\ref{P.nonlinear}` (`C^1` dependence on `t`): `contDiffOn_VD1p0`,
    `contDiffOn_ZktD1p0`, `contDiffOn_starProjection_Xk_ZktD1p0`.
  * Section `\ref{S.proofTh21}` (L1377–1405): `dVD1p0_dt_eq`, `inner_ZktD1p0_dVD1p0_dt_sub_le`,
    `norm_dZktD1p0_dt_le`.

## Formalization Notes

None in this module (see `SymmetryAndProjections.lean` and `Errata.lean` for `\eqref{E.Kk}`,
`\ref{T.mainResultIntro}`, and `\ref{P.reduction3}`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

/-! ### 1. `L^{6/5}` Convergence and Differentiability Helpers -/

private lemma hasDerivAt_toLp_of_eLpNorm {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} {t₀ : ℝ}
    [∀ t, Decidable (MemLp (f t) (Sobolev.sobolevDualExp 3) volume)]
    (hf : ∀ᶠ t in 𝓝[≠] t₀, MemLp (f t) (Sobolev.sobolevDualExp 3) volume)
    (hg : MemLp g (Sobolev.sobolevDualExp 3) volume)
    (h_eLp : Tendsto (fun t ↦ eLpNorm (fun x ↦ (t - t₀)⁻¹ * (f t x - f t₀ x) - g x)
        (Sobolev.sobolevDualExp 3) volume) (𝓝[≠] t₀) (𝓝 0))
    (hf₀ : MemLp (f t₀) (Sobolev.sobolevDualExp 3) volume) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    HasDerivAt
      (fun t ↦ if ht : MemLp (f t) (Sobolev.sobolevDualExp 3) volume then ht.toLp (f t) else 0)
      (hg.toLp g) t₀ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have h_toReal : Tendsto (fun t ↦ (eLpNorm (fun x ↦ (t - t₀)⁻¹ * (f t x - f t₀ x) - g x)
      (Sobolev.sobolevDualExp 3) volume).toReal) (𝓝[≠] t₀) (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_eLp
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
  filter_upwards [hf, (Metric.tendsto_nhds.mp h_toReal) ε hε] with t hft hlt
  have hdiff : MemLp (fun x ↦ (t - t₀)⁻¹ * (f t x - f t₀ x) - g x)
      (Sobolev.sobolevDualExp 3) volume :=
    ((hft.sub hf₀).const_mul (t - t₀)⁻¹).sub hg
  have h_eq : slope
      (fun s ↦ if hs : MemLp (f s) (Sobolev.sobolevDualExp 3) volume then hs.toLp (f s) else 0)
      t₀ t - hg.toLp g =
      hdiff.toLp (fun x ↦ (t - t₀)⁻¹ * (f t x - f t₀ x) - g x) := by
    rw [slope_def_module, dite_eq_left_of_eq_true (eq_true hft),
      dite_eq_left_of_eq_true (eq_true hf₀),
      ← MemLp.toLp_sub hft hf₀, ← MemLp.toLp_const_smul (t - t₀)⁻¹ (hft.sub hf₀),
      ← MemLp.toLp_sub]
    rfl
  rw [dist_eq_norm, h_eq, Lp.norm_toLp]
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using hlt

private lemma continuousAt_toLp_of_ae_tendsto {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {t₀ : ℝ} {bound : EuclideanSpace ℝ (Fin 3) → ℝ}
    [∀ t, Decidable (MemLp (f t) (Sobolev.sobolevDualExp 3) volume)]
    (hb : MemLp bound (Sobolev.sobolevDualExp 3) volume)
    (hf : ∀ᶠ t in 𝓝 t₀, MemLp (f t) (Sobolev.sobolevDualExp 3) volume)
    (hf₀ : MemLp (f t₀) (Sobolev.sobolevDualExp 3) volume)
    {C : ℝ≥0} (hbd : ∀ᶠ t in 𝓝 t₀, ∀ x, |f t x - f t₀ x| ≤ (C : ℝ) * |bound x|)
    (hlim : ∀ x, Tendsto (fun t ↦ f t x) (𝓝 t₀) (𝓝 (f t₀ x))) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    ContinuousAt
      (fun t ↦ if ht : MemLp (f t) (Sobolev.sobolevDualExp 3) volume then ht.toLp (f t) else 0)
      t₀ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  have h_eLp := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) (l := 𝓝 t₀)
    (q := Sobolev.sobolevDualExp 3)
    (by rw [Sobolev.sobolevDualExp_three]; exact ENNReal.ofReal_ne_top)
    (f := f) (g := f t₀) (hf.mono fun _ ht ↦ ht.aestronglyMeasurable) hb (C := C)
    (hbd.mono fun _ h ↦ ae_of_all _ fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (h x))
    (ae_of_all _ hlim)
  have h_toReal :
      Tendsto (fun t ↦ (eLpNorm (f t - f t₀) (Sobolev.sobolevDualExp 3) volume).toReal)
        (𝓝 t₀) (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_eLp
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
  rw [ContinuousAt, dite_eq_left_of_eq_true (eq_true hf₀), Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hf, (Metric.tendsto_nhds.mp h_toReal) ε hε] with t hft hlt
  rw [dite_eq_left_of_eq_true (eq_true hft), dist_eq_norm, ← MemLp.toLp_sub hft hf₀, Lp.norm_toLp]
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using hlt

private lemma continuousAt_sum_finset {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℝ → M} {t₀ : ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) t₀) :
    ContinuousAt (fun t ↦ ∑ i ∈ s, f i t) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_slope_Utj_pow_five {k : ℕ} {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β < -Real.sqrt 2)
    (htδ : t₀ * deltaBeta β < 1 / 2) (j : Fin k) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    HasDerivAt
      (fun t ↦ if ht : 0 < t then (memLp_Utj_pow_five ht hβ j).toLp _ else 0)
      ((memLp_five_Utj4_dUtj ht₀ hβ htδ.le j).toLp _) t₀ := by
  classical
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  have hδ := deltaBeta_pos hβ
  let c : ℝ := t₀ / 2
  let d : ℝ := min (3 * t₀ / 2) (1 / (2 * deltaBeta β))
  have hc : 0 < c := by positivity
  have h_td_lim : t₀ < 1 / (2 * deltaBeta β) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hd_gt : t₀ < d := lt_min (by linarith) h_td_lim
  have hc_lt : c < t₀ := by dsimp only [c]; linarith
  have hdδ : d * deltaBeta β ≤ 1 / 2 := by
    calc d * deltaBeta β ≤ (1 / (2 * deltaBeta β)) * deltaBeta β :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le
      _ = 1 / 2 := by field_simp [hδ.ne']
  have ht₀_mem : t₀ ∈ Icc c d := ⟨hc_lt.le, hd_gt.le⟩
  let M : ℝ := 2 * (d / c) ^ (3 / 2 : ℝ)
  let K₁ : ℝ := 5 * M ^ 5 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β)
  let K₂ : ℝ := 5 * (1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β)
  let K : ℝ := K₁ + K₂
  have hK : 0 ≤ K := by dsimp only [K, K₁, K₂, M]; positivity
  let C_nn : ℝ≥0 := ⟨K, hK⟩
  let f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦ Utj k t β j x ^ 5
  let slopeFn : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦ (t - t₀)⁻¹ * (f t x - f t₀ x)
  let derivFn : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x ↦ 5 * Utj k t₀ β j x ^ 4 * dUtj_dt k t₀ β j x
  have h_slope_mem : ∀ t ∈ Ioo c d, MemLp (slopeFn t) (Sobolev.sobolevDualExp 3) volume :=
    fun t ht ↦
      ((memLp_Utj_pow_five (hc.trans ht.1) hβ j).sub (memLp_Utj_pow_five ht₀ hβ j)).const_mul _
  have h_slope_bound : ∀ t ∈ Ioo c d, ∀ x : EuclideanSpace ℝ (Fin 3),
      |slopeFn t x| ≤ K₁ * Utj k t₀ β j x ^ 5 := fun t ht x ↦ by
    rcases eq_or_ne t t₀ with rfl | hne
    · simp only [slopeFn, sub_self, inv_zero, zero_mul, abs_zero]
      exact mul_nonneg (by dsimp only [K₁, M]; positivity)
        (pow_nonneg (Utj_nonneg ht₀.le hβ j x) 5)
    · have hcont : ContinuousOn (fun s ↦ Utj k s β j x ^ 5) (uIcc t₀ t) := fun s hs ↦ by
        have hspos : 0 < s := by
          rcases le_total t₀ t with hle | hle
          · rw [uIcc_of_le hle] at hs; exact ht₀.trans_le hs.1
          · rw [uIcc_of_ge hle] at hs; exact (hc.trans ht.1).trans_le hs.1
        have hsd : s * deltaBeta β < 1 := by
          have hs_le : s ≤ d := by
            rcases le_total t₀ t with hle | hle
            · rw [uIcc_of_le hle] at hs; exact hs.2.trans ht.2.le
            · rw [uIcc_of_ge hle] at hs; exact hs.2.trans hd_gt.le
          exact ((mul_le_mul_of_nonneg_right hs_le hδ.le).trans hdδ).trans_lt (by norm_num)
        exact ((hasDerivAt_Utj k hspos hβ hsd j x).fun_pow 5).continuousAt.continuousWithinAt
      have hdiff_s : ∀ s ∈ Ioo (min t₀ t) (max t₀ t),
          HasDerivAt (fun s ↦ Utj k s β j x ^ 5)
            (5 * Utj k s β j x ^ 4 * dUtj_dt k s β j x) s := by
        intro s hs
        have h_min : c ≤ min t₀ t := le_min hc_lt.le ht.1.le
        have hs_mem : s ∈ Icc c d :=
          ⟨h_min.trans hs.1.le, hs.2.le.trans (max_le hd_gt.le ht.2.le)⟩
        have hspos : 0 < s := hc.trans_le hs_mem.1
        have hsd : s * deltaBeta β < 1 :=
          ((mul_le_mul_of_nonneg_right hs_mem.2 hδ.le).trans hdδ).trans_lt (by norm_num)
        simpa only [Nat.cast_ofNat] using (hasDerivAt_Utj k hspos hβ hsd j x).fun_pow 5
      have hmvt : ∃ s ∈ Ioo (min t₀ t) (max t₀ t),
          5 * Utj k s β j x ^ 4 * dUtj_dt k s β j x = slopeFn t x := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [min_eq_right hlt.le, max_eq_left hlt.le]
          obtain ⟨s, hs, hsq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ Utj k s β j x ^ 5)
            (fun s ↦ 5 * Utj k s β j x ^ 4 * dUtj_dt k s β j x) hlt
            (by rw [← uIcc_of_ge hlt.le]; exact hcont)
            (fun s hs ↦ hdiff_s s (by rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact hs))
          refine ⟨s, hs, ?_⟩
          dsimp only [slopeFn, f]
          rw [hsq]; field_simp [sub_ne_zero.mpr hlt.ne]; ring
        · rw [min_eq_left hgt.le, max_eq_right hgt.le]
          obtain ⟨s, hs, hsq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ Utj k s β j x ^ 5)
            (fun s ↦ 5 * Utj k s β j x ^ 4 * dUtj_dt k s β j x) hgt
            (by rw [← uIcc_of_le hgt.le]; exact hcont)
            (fun s hs ↦ hdiff_s s (by rw [min_eq_left hgt.le, max_eq_right hgt.le]; exact hs))
          refine ⟨s, hs, ?_⟩
          dsimp only [slopeFn, f]
          rw [hsq]; field_simp [sub_ne_zero.mpr hgt.ne']
      obtain ⟨s, hs, hseq⟩ := hmvt
      have h_min : c ≤ min t₀ t := le_min hc_lt.le ht.1.le
      have hs_mem : s ∈ Icc c d :=
        ⟨h_min.trans hs.1.le, hs.2.le.trans (max_le hd_gt.le ht.2.le)⟩
      have hspos : 0 < s := hc.trans_le hs_mem.1
      have hsδ : s * deltaBeta β ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hs_mem.2 hδ.le).trans hdδ
      have hU_s := Utj_le_mul_Utj_of_mem_Icc hc hβ hdδ hs_mem ht₀_mem j x
      have hU_s_nn := Utj_nonneg hspos.le hβ j x
      have hsinv : s⁻¹ ≤ c⁻¹ := inv_anti₀ hc hs_mem.1
      rw [← hseq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_nonneg (pow_nonneg hU_s_nn 4)]
      calc 5 * Utj k s β j x ^ 4 * |dUtj_dt k s β j x|
          ≤ 5 * Utj k s β j x ^ 4 * ((1 / 2 * s⁻¹ + 4 / 3 * deltaBeta β) * Utj k s β j x) := by
            gcongr; exact abs_dUtj_dt_le hspos hβ hsδ j x
        _ = 5 * (1 / 2 * s⁻¹ + 4 / 3 * deltaBeta β) * Utj k s β j x ^ 5 := by ring
        _ ≤ 5 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β) * (M * Utj k t₀ β j x) ^ 5 := by
            gcongr
        _ = K₁ * Utj k t₀ β j x ^ 5 := by dsimp only [K₁, M]; rw [mul_pow]; ring
  have h_eLp := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) (l := 𝓝[≠] t₀)
    (q := Sobolev.sobolevDualExp 3)
    (by rw [Sobolev.sobolevDualExp_three]; exact ENNReal.ofReal_ne_top)
    (f := slopeFn) (g := derivFn)
    (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩)] with t ht
      exact (h_slope_mem t ht).aestronglyMeasurable)
    (memLp_Utj_pow_five ht₀ hβ j) (C := C_nn)
    (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩)] with t ht
      refine ae_of_all _ fun x ↦ ?_
      have hU0 := Utj_nonneg ht₀.le hβ j x
      have h_deriv_le : |derivFn x| ≤ K₂ * Utj k t₀ β j x ^ 5 := by
        dsimp only [derivFn, K₂]
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
          abs_of_nonneg (pow_nonneg hU0 4)]
        calc 5 * Utj k t₀ β j x ^ 4 * |dUtj_dt k t₀ β j x|
            ≤ 5 * Utj k t₀ β j x ^ 4 *
                ((1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β) * Utj k t₀ β j x) := by
              gcongr; exact abs_dUtj_dt_le ht₀ hβ htδ.le j x
          _ = _ := by ring
      have h_sub_le : |slopeFn t x - derivFn x| ≤ K * |Utj k t₀ β j x ^ 5| := by
        rw [abs_of_nonneg (pow_nonneg hU0 5)]
        calc |slopeFn t x - derivFn x|
            ≤ |slopeFn t x| + |derivFn x| := abs_sub _ _
          _ ≤ K₁ * Utj k t₀ β j x ^ 5 + K₂ * Utj k t₀ β j x ^ 5 :=
              add_le_add (h_slope_bound t ht x) h_deriv_le
          _ = K * Utj k t₀ β j x ^ 5 := by dsimp only [K]; ring
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_coe_nnreal (p := C_nn), ← ENNReal.ofReal_mul C_nn.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal h_sub_le)
    (by
      refine ae_of_all _ fun x ↦ ?_
      have hd := (hasDerivAt_Utj k ht₀ hβ (htδ.trans (by norm_num)) j x).fun_pow 5
      refine hd.tendsto_slope.congr fun t ↦ ?_
      dsimp only [slopeFn, f]
      rw [slope_def_field, div_eq_inv_mul])
  have hd_main := hasDerivAt_toLp_of_eLpNorm (f := f) (g := derivFn)
    (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht₀)] with t ht
      exact memLp_Utj_pow_five ht hβ j)
    (memLp_five_Utj4_dUtj ht₀ hβ htδ.le j) h_eLp (memLp_Utj_pow_five ht₀ hβ j)
  refine hd_main.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  rw [dite_eq_left_of_eq_true (eq_true ht_pos),
    dite_eq_left_of_eq_true (eq_true (memLp_Utj_pow_five ht_pos hβ j))]

private lemma tendsto_slope_five_Utj4_Z0tj {k : ℕ} {t₀ β : ℝ} (ht₀ : 0 < t₀)
    (hβ : β < -Real.sqrt 2) (htδ : t₀ * deltaBeta β < 1 / 2) (j : Fin k) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    HasDerivAt
      (fun t ↦ if ht : 0 < t then (memLp_five_Utj4_Z0tj ht hβ j).toLp _ else 0)
      ((memLp_five_dZkt_rhs ht₀ hβ htδ.le j).toLp _) t₀ := by
  classical
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  have hδ := deltaBeta_pos hβ
  let c : ℝ := t₀ / 2
  let d : ℝ := min (3 * t₀ / 2) (1 / (2 * deltaBeta β))
  have hc : 0 < c := by positivity
  have h_td_lim : t₀ < 1 / (2 * deltaBeta β) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hd_gt : t₀ < d := lt_min (by linarith) h_td_lim
  have hc_lt : c < t₀ := by dsimp only [c]; linarith
  have hdδ : d * deltaBeta β ≤ 1 / 2 := by
    calc d * deltaBeta β ≤ (1 / (2 * deltaBeta β)) * deltaBeta β :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le
      _ = 1 / 2 := by field_simp [hδ.ne']
  have ht₀_mem : t₀ ∈ Icc c d := ⟨hc_lt.le, hd_gt.le⟩
  let M : ℝ := 2 * (d / c) ^ (3 / 2 : ℝ)
  let K₁ : ℝ :=
    5 * M ^ 5 * (2 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β) + (5 * c⁻¹ + 4 * deltaBeta β))
  let K₂ : ℝ := 5 * (2 * (1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β) + (5 * t₀⁻¹ + 4 * deltaBeta β))
  let K : ℝ := K₁ + K₂
  have hK : 0 ≤ K := by dsimp only [K, K₁, K₂, M]; positivity
  let C_nn : ℝ≥0 := ⟨K, hK⟩
  let f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦ 5 * Utj k t β j x ^ 4 * Z0tj k t β j x
  let slopeFn : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦ (t - t₀)⁻¹ * (f t x - f t₀ x)
  let derivFn : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
    5 * (4 * Utj k t₀ β j x ^ 3 * dUtj_dt k t₀ β j x * Z0tj k t₀ β j x +
      Utj k t₀ β j x ^ 4 * dZ0tj_dt k t₀ β j x)
  have h_slope_mem : ∀ t ∈ Ioo c d, MemLp (slopeFn t) (Sobolev.sobolevDualExp 3) volume :=
    fun t ht ↦
      ((memLp_five_Utj4_Z0tj (hc.trans ht.1) hβ j).sub
        (memLp_five_Utj4_Z0tj ht₀ hβ j)).const_mul _
  have h_pt_deriv (s : ℝ) (hspos : 0 < s) (hsd : s * deltaBeta β < 1)
      (x : EuclideanSpace ℝ (Fin 3)) :
      HasDerivAt (fun r ↦ f r x)
        (5 * (4 * Utj k s β j x ^ 3 * dUtj_dt k s β j x * Z0tj k s β j x +
          Utj k s β j x ^ 4 * dZ0tj_dt k s β j x)) s := by
    have hU := (hasDerivAt_Utj k hspos hβ hsd j x).fun_pow 4
    have hZ := hasDerivAt_Z0tj k hspos hβ hsd j x
    have hm := (hU.fun_mul hZ).const_mul 5
    have heq : (fun r ↦ 5 * (Utj k r β j x ^ 4 * Z0tj k r β j x)) = fun r ↦ f r x := by
      ext r; dsimp only [f]; ring
    rw [heq] at hm
    refine hm.congr_deriv ?_
    simp only [Nat.cast_ofNat]
  have h_slope_bound : ∀ t ∈ Ioo c d, ∀ x : EuclideanSpace ℝ (Fin 3),
      |slopeFn t x| ≤ K₁ * Utj k t₀ β j x ^ 5 := fun t ht x ↦ by
    rcases eq_or_ne t t₀ with rfl | hne
    · simp only [slopeFn, sub_self, inv_zero, zero_mul, abs_zero]
      exact mul_nonneg (by dsimp only [K₁, M]; positivity)
        (pow_nonneg (Utj_nonneg ht₀.le hβ j x) 5)
    · have hcont : ContinuousOn (fun s ↦ f s x) (uIcc t₀ t) := fun s hs ↦ by
        have hspos : 0 < s := by
          rcases le_total t₀ t with hle | hle
          · rw [uIcc_of_le hle] at hs; exact ht₀.trans_le hs.1
          · rw [uIcc_of_ge hle] at hs; exact (hc.trans ht.1).trans_le hs.1
        have hsd : s * deltaBeta β < 1 := by
          have hs_le : s ≤ d := by
            rcases le_total t₀ t with hle | hle
            · rw [uIcc_of_le hle] at hs; exact hs.2.trans ht.2.le
            · rw [uIcc_of_ge hle] at hs; exact hs.2.trans hd_gt.le
          exact ((mul_le_mul_of_nonneg_right hs_le hδ.le).trans hdδ).trans_lt (by norm_num)
        exact (h_pt_deriv s hspos hsd x).continuousAt.continuousWithinAt
      have hdiff_s : ∀ s ∈ Ioo (min t₀ t) (max t₀ t),
          HasDerivAt (fun s ↦ f s x)
            (5 * (4 * Utj k s β j x ^ 3 * dUtj_dt k s β j x * Z0tj k s β j x +
              Utj k s β j x ^ 4 * dZ0tj_dt k s β j x)) s := by
        intro s hs
        have h_min : c ≤ min t₀ t := le_min hc_lt.le ht.1.le
        have hs_mem : s ∈ Icc c d :=
          ⟨h_min.trans hs.1.le, hs.2.le.trans (max_le hd_gt.le ht.2.le)⟩
        have hspos : 0 < s := hc.trans_le hs_mem.1
        have hsd : s * deltaBeta β < 1 :=
          ((mul_le_mul_of_nonneg_right hs_mem.2 hδ.le).trans hdδ).trans_lt (by norm_num)
        exact h_pt_deriv s hspos hsd x
      have hmvt : ∃ s ∈ Ioo (min t₀ t) (max t₀ t),
          5 * (4 * Utj k s β j x ^ 3 * dUtj_dt k s β j x * Z0tj k s β j x +
            Utj k s β j x ^ 4 * dZ0tj_dt k s β j x) = slopeFn t x := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [min_eq_right hlt.le, max_eq_left hlt.le]
          obtain ⟨s, hs, hsq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ f s x) _ hlt
            (by rw [← uIcc_of_ge hlt.le]; exact hcont)
            (fun s hs ↦ hdiff_s s (by rw [min_eq_right hlt.le, max_eq_left hlt.le]; exact hs))
          refine ⟨s, hs, ?_⟩
          dsimp only [slopeFn]
          rw [hsq]; field_simp [sub_ne_zero.mpr hlt.ne]; ring
        · rw [min_eq_left hgt.le, max_eq_right hgt.le]
          obtain ⟨s, hs, hsq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ f s x) _ hgt
            (by rw [← uIcc_of_le hgt.le]; exact hcont)
            (fun s hs ↦ hdiff_s s (by rw [min_eq_left hgt.le, max_eq_right hgt.le]; exact hs))
          refine ⟨s, hs, ?_⟩
          dsimp only [slopeFn]
          rw [hsq]; field_simp [sub_ne_zero.mpr hgt.ne']
      obtain ⟨s, hs, hseq⟩ := hmvt
      have h_min : c ≤ min t₀ t := le_min hc_lt.le ht.1.le
      have hs_mem : s ∈ Icc c d :=
        ⟨h_min.trans hs.1.le, hs.2.le.trans (max_le hd_gt.le ht.2.le)⟩
      have hspos : 0 < s := hc.trans_le hs_mem.1
      have hsδ : s * deltaBeta β ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hs_mem.2 hδ.le).trans hdδ
      have hU_s := Utj_le_mul_Utj_of_mem_Icc hc hβ hdδ hs_mem ht₀_mem j x
      have hU_s_nn := Utj_nonneg hspos.le hβ j x
      have hsinv : s⁻¹ ≤ c⁻¹ := inv_anti₀ hc hs_mem.1
      have hz_s : |Z0tj k s β j x| ≤ (1 / 2 : ℝ) * Utj k s β j x := by
        rw [Z0tj_def, Utj_def]; exact abs_Z0Bubble_le_half_bubble (mul_pos hspos hδ).le _ x
      have h1 : |4 * Utj k s β j x ^ 3 * dUtj_dt k s β j x * Z0tj k s β j x| ≤
          2 * (1 / 2 * s⁻¹ + 4 / 3 * deltaBeta β) * Utj k s β j x ^ 5 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_nonneg (pow_nonneg hU_s_nn 3)]
        calc 4 * Utj k s β j x ^ 3 * |dUtj_dt k s β j x| * |Z0tj k s β j x|
            ≤ 4 * Utj k s β j x ^ 3 * ((1 / 2 * s⁻¹ + 4 / 3 * deltaBeta β) * Utj k s β j x) *
                ((1 / 2 : ℝ) * Utj k s β j x) := by
              gcongr; exact abs_dUtj_dt_le hspos hβ hsδ j x
          _ = 2 * (1 / 2 * s⁻¹ + 4 / 3 * deltaBeta β) * Utj k s β j x ^ 5 := by ring
      have h2 : |Utj k s β j x ^ 4 * dZ0tj_dt k s β j x| ≤
          (5 * s⁻¹ + 4 * deltaBeta β) * Utj k s β j x ^ 5 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hU_s_nn 4)]
        calc Utj k s β j x ^ 4 * |dZ0tj_dt k s β j x|
            ≤ Utj k s β j x ^ 4 * ((5 * s⁻¹ + 4 * deltaBeta β) * Utj k s β j x) := by
              gcongr; exact abs_dZ0tj_dt_le hspos hβ hsδ j x
          _ = (5 * s⁻¹ + 4 * deltaBeta β) * Utj k s β j x ^ 5 := by ring
      rw [← hseq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
      calc 5 * |4 * Utj k s β j x ^ 3 * dUtj_dt k s β j x * Z0tj k s β j x +
              Utj k s β j x ^ 4 * dZ0tj_dt k s β j x|
          ≤ 5 * (|4 * Utj k s β j x ^ 3 * dUtj_dt k s β j x * Z0tj k s β j x| +
              |Utj k s β j x ^ 4 * dZ0tj_dt k s β j x|) := by gcongr; exact abs_add_le _ _
        _ ≤ 5 * (2 * (1 / 2 * s⁻¹ + 4 / 3 * deltaBeta β) * Utj k s β j x ^ 5 +
              (5 * s⁻¹ + 4 * deltaBeta β) * Utj k s β j x ^ 5) := by gcongr
        _ = 5 * (2 * (1 / 2 * s⁻¹ + 4 / 3 * deltaBeta β) + (5 * s⁻¹ + 4 * deltaBeta β)) *
              Utj k s β j x ^ 5 := by ring
        _ ≤ 5 * (2 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β) + (5 * c⁻¹ + 4 * deltaBeta β)) *
              (M * Utj k t₀ β j x) ^ 5 := by
            gcongr
        _ = K₁ * Utj k t₀ β j x ^ 5 := by dsimp only [K₁, M]; rw [mul_pow]; ring
  have h_eLp := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (m := volume) (l := 𝓝[≠] t₀)
    (q := Sobolev.sobolevDualExp 3)
    (by rw [Sobolev.sobolevDualExp_three]; exact ENNReal.ofReal_ne_top)
    (f := slopeFn) (g := derivFn)
    (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩)] with t ht
      exact (h_slope_mem t ht).aestronglyMeasurable)
    (memLp_Utj_pow_five ht₀ hβ j) (C := C_nn)
    (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩)] with t ht
      refine ae_of_all _ fun x ↦ ?_
      have hU0 := Utj_nonneg ht₀.le hβ j x
      have hz0 : |Z0tj k t₀ β j x| ≤ (1 / 2 : ℝ) * Utj k t₀ β j x := by
        rw [Z0tj_def, Utj_def]; exact abs_Z0Bubble_le_half_bubble (mul_pos ht₀ hδ).le _ x
      have h1 : |4 * Utj k t₀ β j x ^ 3 * dUtj_dt k t₀ β j x * Z0tj k t₀ β j x| ≤
          2 * (1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β) * Utj k t₀ β j x ^ 5 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_nonneg (pow_nonneg hU0 3)]
        calc 4 * Utj k t₀ β j x ^ 3 * |dUtj_dt k t₀ β j x| * |Z0tj k t₀ β j x|
            ≤ 4 * Utj k t₀ β j x ^ 3 * ((1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β) * Utj k t₀ β j x) *
                ((1 / 2 : ℝ) * Utj k t₀ β j x) := by
              gcongr; exact abs_dUtj_dt_le ht₀ hβ htδ.le j x
          _ = 2 * (1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β) * Utj k t₀ β j x ^ 5 := by ring
      have h2 : |Utj k t₀ β j x ^ 4 * dZ0tj_dt k t₀ β j x| ≤
          (5 * t₀⁻¹ + 4 * deltaBeta β) * Utj k t₀ β j x ^ 5 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hU0 4)]
        calc Utj k t₀ β j x ^ 4 * |dZ0tj_dt k t₀ β j x|
            ≤ Utj k t₀ β j x ^ 4 * ((5 * t₀⁻¹ + 4 * deltaBeta β) * Utj k t₀ β j x) := by
              gcongr; exact abs_dZ0tj_dt_le ht₀ hβ htδ.le j x
          _ = (5 * t₀⁻¹ + 4 * deltaBeta β) * Utj k t₀ β j x ^ 5 := by ring
      have h_deriv_le : |derivFn x| ≤ K₂ * Utj k t₀ β j x ^ 5 := by
        dsimp only [derivFn, K₂]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
        calc 5 * |4 * Utj k t₀ β j x ^ 3 * dUtj_dt k t₀ β j x * Z0tj k t₀ β j x +
                Utj k t₀ β j x ^ 4 * dZ0tj_dt k t₀ β j x|
            ≤ 5 * (|4 * Utj k t₀ β j x ^ 3 * dUtj_dt k t₀ β j x * Z0tj k t₀ β j x| +
                |Utj k t₀ β j x ^ 4 * dZ0tj_dt k t₀ β j x|) := by gcongr; exact abs_add_le _ _
          _ ≤ 5 * (2 * (1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β) * Utj k t₀ β j x ^ 5 +
                (5 * t₀⁻¹ + 4 * deltaBeta β) * Utj k t₀ β j x ^ 5) := by gcongr
          _ = K₂ * Utj k t₀ β j x ^ 5 := by dsimp only [K₂]; ring
      have h_sub_le : |slopeFn t x - derivFn x| ≤ K * |Utj k t₀ β j x ^ 5| := by
        rw [abs_of_nonneg (pow_nonneg hU0 5)]
        calc |slopeFn t x - derivFn x|
            ≤ |slopeFn t x| + |derivFn x| := abs_sub _ _
          _ ≤ K₁ * Utj k t₀ β j x ^ 5 + K₂ * Utj k t₀ β j x ^ 5 :=
              add_le_add (h_slope_bound t ht x) h_deriv_le
          _ = K * Utj k t₀ β j x ^ 5 := by dsimp only [K]; ring
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_coe_nnreal (p := C_nn), ← ENNReal.ofReal_mul C_nn.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal h_sub_le)
    (by
      refine ae_of_all _ fun x ↦ ?_
      have hd := h_pt_deriv t₀ ht₀ (htδ.trans (by norm_num)) x
      refine hd.tendsto_slope.congr fun t ↦ ?_
      dsimp only [slopeFn, f]
      rw [slope_def_field, div_eq_inv_mul])
  have hd_main := hasDerivAt_toLp_of_eLpNorm (f := f) (g := derivFn)
    (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds ht₀)] with t ht
      exact memLp_five_Utj4_Z0tj ht hβ j)
    (memLp_five_dZkt_rhs ht₀ hβ htδ.le j) h_eLp (memLp_five_Utj4_Z0tj ht₀ hβ j)
  refine hd_main.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  rw [dite_eq_left_of_eq_true (eq_true ht_pos),
    dite_eq_left_of_eq_true (eq_true (memLp_five_Utj4_Z0tj ht_pos hβ j))]

/-! ### 2. `HasDerivAt` and `ContDiffOn ℝ 1` in `\dot{H}^1(ℝ³)` for `V`, `Z_{k,t}`, `P_{X_k}` -/

/-- Explicit `t`-derivative of `VD1p0 k t β` in `\dot{H}^1(ℝ³)`. -/
def dVD1p0_dt (k : ℕ) (t β : ℝ) : DotH1 :=
  if ht : 0 < t then
    if hβ : β < -Real.sqrt 2 then
      if htδ : t * deltaBeta β ≤ 1 / 2 then
        ∑ j : Fin k, rieszInv ((memLp_five_Utj4_dUtj ht hβ htδ j).toLp _)
      else 0
    else 0
  else 0

/-- Unfolding lemma for `dVD1p0_dt`. -/
theorem dVD1p0_dt_def (k : ℕ) (t β : ℝ) :
    dVD1p0_dt k t β =
      if ht : 0 < t then
        if hβ : β < -Real.sqrt 2 then
          if htδ : t * deltaBeta β ≤ 1 / 2 then
            ∑ j : Fin k, rieszInv ((memLp_five_Utj4_dUtj ht hβ htδ j).toLp _)
          else 0
        else 0
      else 0 := by rfl

/-- Explicit `t`-derivative of `ZktD1p0 k t β` in `\dot{H}^1(ℝ³)`. -/
def dZktD1p0_dt (k : ℕ) (t β : ℝ) : DotH1 :=
  if ht : 0 < t then
    if hβ : β < -Real.sqrt 2 then
      if htδ : t * deltaBeta β ≤ 1 / 2 then
        ∑ j : Fin k, rieszInv ((memLp_five_dZkt_rhs ht hβ htδ j).toLp _)
      else 0
    else 0
  else 0

/-- Unfolding lemma for `dZktD1p0_dt`. -/
theorem dZktD1p0_dt_def (k : ℕ) (t β : ℝ) :
    dZktD1p0_dt k t β =
      if ht : 0 < t then
        if hβ : β < -Real.sqrt 2 then
          if htδ : t * deltaBeta β ≤ 1 / 2 then
            ∑ j : Fin k, rieszInv ((memLp_five_dZkt_rhs ht hβ htδ j).toLp _)
          else 0
        else 0
      else 0 := by rfl

/-- `HasDerivAt` for `t ↦ VD1p0 k t β` in `\dot{H}^1(ℝ³)` when `0 < t₀` and `t₀ δ_β < 1 / 2`. -/
theorem hasDerivAt_VD1p0 (k : ℕ) {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β < -Real.sqrt 2)
    (htδ : t₀ * deltaBeta β < 1 / 2) :
    HasDerivAt (fun t ↦ VD1p0 k t β) (dVD1p0_dt k t₀ β) t₀ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  have hsum : HasDerivAt
      (fun t ↦ ∑ j : Fin k,
        rieszInv (if ht : 0 < t then (memLp_Utj_pow_five ht hβ j).toLp _ else 0))
      (∑ j : Fin k, rieszInv ((memLp_five_Utj4_dUtj ht₀ hβ htδ.le j).toLp _)) t₀ :=
    HasDerivAt.fun_sum fun j _ ↦
      rieszInv.hasFDerivAt.comp_hasDerivAt t₀ (tendsto_slope_Utj_pow_five ht₀ hβ htδ j)
  rw [dVD1p0_dt_def, dite_eq_left_of_eq_true (eq_true ht₀),
    dite_eq_left_of_eq_true (eq_true hβ), dite_eq_left_of_eq_true (eq_true htδ.le)]
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  rw [VD1p0_eq_rieszInv ht_pos hβ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dite_eq_left_of_eq_true (eq_true ht_pos)]

/-- `HasDerivAt` for `t ↦ ZktD1p0 k t β` in `\dot{H}^1(ℝ³)` when `0 < t₀` and `t₀ δ_β < 1 / 2`. -/
theorem hasDerivAt_ZktD1p0 (k : ℕ) {t₀ β : ℝ} (ht₀ : 0 < t₀) (hβ : β < -Real.sqrt 2)
    (htδ : t₀ * deltaBeta β < 1 / 2) :
    HasDerivAt (fun t ↦ ZktD1p0 k t β) (dZktD1p0_dt k t₀ β) t₀ := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  have hsum : HasDerivAt
      (fun t ↦ ∑ j : Fin k,
        rieszInv (if ht : 0 < t then (memLp_five_Utj4_Z0tj ht hβ j).toLp _ else 0))
      (∑ j : Fin k, rieszInv ((memLp_five_dZkt_rhs ht₀ hβ htδ.le j).toLp _)) t₀ :=
    HasDerivAt.fun_sum fun j _ ↦
      rieszInv.hasFDerivAt.comp_hasDerivAt t₀ (tendsto_slope_five_Utj4_Z0tj ht₀ hβ htδ j)
  rw [dZktD1p0_dt_def, dite_eq_left_of_eq_true (eq_true ht₀),
    dite_eq_left_of_eq_true (eq_true hβ), dite_eq_left_of_eq_true (eq_true htδ.le)]
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  rw [ZktD1p0_eq_rieszInv ht_pos hβ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dite_eq_left_of_eq_true (eq_true ht_pos)]

/-- `HasDerivAt` for `t ↦ P_{X_k}(Z_{k,t})` in `X_k` when `0 < t₀` and `t₀ δ_β < 1 / 2`. -/
theorem hasDerivAt_starProjection_Xk_ZktD1p0 (k : ℕ) {t₀ β : ℝ} (ht₀ : 0 < t₀)
    (hβ : β < -Real.sqrt 2) (htδ : t₀ * deltaBeta β < 1 / 2) :
    HasDerivAt (fun t ↦ (Xk k).starProjection (ZktD1p0 k t β))
      ((Xk k).starProjection (dZktD1p0_dt k t₀ β)) t₀ :=
  (Xk k).starProjection.hasFDerivAt.comp_hasDerivAt t₀ (hasDerivAt_ZktD1p0 k ht₀ hβ htδ)

private lemma continuous_pt_Utj {k : ℕ} {β : ℝ} (hβ : β < -Real.sqrt 2) (j : Fin k)
    (x : EuclideanSpace ℝ (Fin 3)) {t₀ : ℝ} (ht₀ : 0 < t₀) (htδ : t₀ * deltaBeta β < 1) :
    ContinuousAt (fun t ↦ Utj k t β j x) t₀ :=
  (hasDerivAt_Utj k ht₀ hβ htδ j x).continuousAt

private lemma continuous_pt_Z0tj {k : ℕ} {β : ℝ} (hβ : β < -Real.sqrt 2) (j : Fin k)
    (x : EuclideanSpace ℝ (Fin 3)) {t₀ : ℝ} (ht₀ : 0 < t₀) (htδ : t₀ * deltaBeta β < 1) :
    ContinuousAt (fun t ↦ Z0tj k t β j x) t₀ :=
  (hasDerivAt_Z0tj k ht₀ hβ htδ j x).continuousAt

private lemma continuous_pt_dUtj_dt {k : ℕ} {β : ℝ} (hβ : β < -Real.sqrt 2) (j : Fin k)
    (x : EuclideanSpace ℝ (Fin 3)) {t₀ : ℝ} (ht₀ : 0 < t₀) (htδ : t₀ * deltaBeta β < 1) :
    ContinuousAt (fun t ↦ dUtj_dt k t β j x) t₀ := by
  have hZ := continuous_pt_Z0tj hβ j x ht₀ htδ
  have h1 : ContinuousAt (fun t ↦ t⁻¹ * Z0tj k t β j x) t₀ :=
    (continuousAt_id.inv₀ ht₀.ne').fun_mul hZ
  have h_r : ContinuousAt (fun t ↦ rScale t β) t₀ := by
    simp_rw [rScale_def]
    exact (continuousAt_const.fun_sub
      ((continuousAt_id.fun_pow 2).fun_mul continuousAt_const)).sqrt
  have h_xi : ContinuousAt (fun t ↦ xi k t β j) t₀ := by
    simp_rw [xi_eq_rScale_smul_eDir]; exact h_r.fun_smul continuousAt_const
  have hs_ne : t₀ ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t₀ β j‖ ^ 2 ≠ 0 :=
    (sDistSq_pos ht₀ hβ j x).ne'
  have h_1ne : 1 - t₀ ^ 2 * deltaBeta β ^ 2 ≠ 0 := by
    have := mul_pos ht₀ (deltaBeta_pos hβ); nlinarith
  have h_s : ContinuousAt (fun t ↦ t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) t₀ :=
    ((continuousAt_id.fun_pow 2).fun_mul continuousAt_const).fun_add
      (((continuousAt_const.fun_sub h_xi).norm).fun_pow 2)
  have h_in : ContinuousAt (fun t ↦ ⟪x - xi k t β j, xi k t β j⟫_ℝ) t₀ :=
    (continuousAt_const.fun_sub h_xi).inner h_xi
  have h_num : ContinuousAt
      (fun t ↦ (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
        (1 - t ^ 2 * deltaBeta β ^ 2) * ⟪x - xi k t β j, xi k t β j⟫_ℝ) t₀ := by
    have h_td : (t₀ * deltaBeta β) ≠ 0 := (mul_pos ht₀ (deltaBeta_pos hβ)).ne'
    have hr1 : ContinuousAt (fun t ↦ (t * deltaBeta β) ^ (3 / 2 : ℝ)) t₀ :=
      (continuousAt_id.fun_mul continuousAt_const).rpow_const (Or.inl h_td)
    have hq : ContinuousAt
        (fun t ↦ (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
          (1 - t ^ 2 * deltaBeta β ^ 2)) t₀ :=
      ContinuousAt.div ((continuousAt_const.fun_mul hr1).fun_mul continuousAt_const)
        (continuousAt_const.fun_sub ((continuousAt_id.fun_pow 2).fun_mul continuousAt_const))
        h_1ne
    exact hq.fun_mul h_in
  have h_den : ContinuousAt
      (fun t ↦ (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ)) t₀ :=
    h_s.rpow_const (Or.inl hs_ne)
  have h_quot : ContinuousAt
      (fun t ↦ ((3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
          (1 - t ^ 2 * deltaBeta β ^ 2) * ⟪x - xi k t β j, xi k t β j⟫_ℝ) /
        (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ)) t₀ :=
    ContinuousAt.div h_num h_den (Real.rpow_pos_of_pos (sDistSq_pos ht₀ hβ j x) _).ne'
  simpa only [dUtj_dt_def] using h1.fun_sub h_quot

private lemma continuous_pt_dZ0tj_dt {k : ℕ} {β : ℝ} (hβ : β < -Real.sqrt 2) (j : Fin k)
    (x : EuclideanSpace ℝ (Fin 3)) {t₀ : ℝ} (ht₀ : 0 < t₀) (htδ : t₀ * deltaBeta β < 1) :
    ContinuousAt (fun t ↦ dZ0tj_dt k t β j x) t₀ := by
  have hs_ne : t₀ ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t₀ β j‖ ^ 2 ≠ 0 :=
    (sDistSq_pos ht₀ hβ j x).ne'
  have h_1ne : 1 - t₀ ^ 2 * deltaBeta β ^ 2 ≠ 0 := by
    have := mul_pos ht₀ (deltaBeta_pos hβ); nlinarith
  have h_r : ContinuousAt (fun t ↦ rScale t β) t₀ := by
    simp_rw [rScale_def]
    exact (continuousAt_const.fun_sub
      ((continuousAt_id.fun_pow 2).fun_mul continuousAt_const)).sqrt
  have h_xi : ContinuousAt (fun t ↦ xi k t β j) t₀ := by
    simp_rw [xi_eq_rScale_smul_eDir]; exact h_r.fun_smul continuousAt_const
  have h_s : ContinuousAt (fun t ↦ t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) t₀ :=
    ((continuousAt_id.fun_pow 2).fun_mul continuousAt_const).fun_add
      (((continuousAt_const.fun_sub h_xi).norm).fun_pow 2)
  have h_in : ContinuousAt (fun t ↦ ⟪x - xi k t β j, xi k t β j⟫_ℝ) t₀ :=
    (continuousAt_const.fun_sub h_xi).inner h_xi
  have h_t1 : ContinuousAt (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) t₀ :=
    continuousAt_id.rpow_const (Or.inl ht₀.ne')
  have h_t2 : ContinuousAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) t₀ :=
    continuousAt_id.rpow_const (Or.inl ht₀.ne')
  have h_s3 : ContinuousAt
      (fun t ↦ (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(3 / 2 : ℝ))) t₀ :=
    h_s.rpow_const (Or.inl hs_ne)
  have h_s5 : ContinuousAt
      (fun t ↦ (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (-(5 / 2 : ℝ))) t₀ :=
    h_s.rpow_const (Or.inl hs_ne)
  have h_ds_div : ContinuousAt (fun t ↦ ⟪x - xi k t β j, xi k t β j⟫_ℝ /
      (1 - t ^ 2 * deltaBeta β ^ 2)) t₀ :=
    ContinuousAt.div h_in
      (continuousAt_const.fun_sub ((continuousAt_id.fun_pow 2).fun_mul continuousAt_const)) h_1ne
  have h_ds : ContinuousAt (fun t ↦ 2 * t * deltaBeta β ^ 2 *
      (1 + ⟪x - xi k t β j, xi k t β j⟫_ℝ / (1 - t ^ 2 * deltaBeta β ^ 2))) t₀ :=
    ((continuousAt_const.fun_mul continuousAt_id).fun_mul continuousAt_const).fun_mul
      (continuousAt_const.fun_add h_ds_div)
  have h_num : ContinuousAt (fun t ↦ (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) -
      2 * t ^ 2 * deltaBeta β ^ 2) t₀ :=
    h_s.fun_sub ((continuousAt_const.fun_mul (continuousAt_id.fun_pow 2)).fun_mul
      continuousAt_const)
  simp only [dZ0tj_dt_def]
  exact continuousAt_const.fun_mul
    ((((continuousAt_const.fun_mul h_t1).fun_mul h_num).fun_mul h_s3).fun_add
      ((h_t2.fun_mul (h_ds.fun_sub
        ((continuousAt_const.fun_mul continuousAt_id).fun_mul continuousAt_const))).fun_mul
        h_s3)
      |>.fun_add ((h_t2.fun_mul h_num).fun_mul ((continuousAt_const.fun_mul h_s5).fun_mul h_ds)))

/-- `t ↦ VD1p0 k t β` is `C¹` on `Ioo 0 (1 / (2 * δ_β))`. -/
theorem contDiffOn_VD1p0 (k : ℕ) {β : ℝ} (hβ : β < -Real.sqrt 2) :
    ContDiffOn ℝ 1 (fun t ↦ VD1p0 k t β) (Ioo 0 (1 / (2 * deltaBeta β))) := by
  classical
  let S := Ioo (0 : ℝ) (1 / (2 * deltaBeta β))
  have hS : IsOpen S := isOpen_Ioo
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen hS]
  have hδ := deltaBeta_pos hβ
  have h_diff : DifferentiableOn ℝ (fun t ↦ VD1p0 k t β) S := fun t ht ↦ by
    have htδ : t * deltaBeta β < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * deltaBeta β)).mp ht.2; linarith
    exact (hasDerivAt_VD1p0 k ht.1 hβ htδ).differentiableAt.differentiableWithinAt
  refine ⟨h_diff, by simp, contDiffOn_zero.mpr fun t₀ ht₀ ↦ ContinuousAt.continuousWithinAt ?_⟩
  have ht₀_pos : 0 < t₀ := ht₀.1
  have htδ : t₀ * deltaBeta β < 1 / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * deltaBeta β)).mp ht₀.2; linarith
  have h_deriv_eq : ∀ᶠ t in 𝓝 t₀, deriv (fun s ↦ VD1p0 k s β) t = dVD1p0_dt k t β := by
    filter_upwards [hS.mem_nhds ht₀] with t ht
    have htd : t * deltaBeta β < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * deltaBeta β)).mp ht.2; linarith
    exact (hasDerivAt_VD1p0 k ht.1 hβ htd).deriv
  refine ContinuousAt.congr_of_eventuallyEq
    (?_ : ContinuousAt (fun t ↦ dVD1p0_dt k t β) t₀) h_deriv_eq
  let c : ℝ := t₀ / 2
  let d : ℝ := (t₀ + 1 / (2 * deltaBeta β)) / 2
  have hc : 0 < c := by dsimp only [c]; linarith
  have hc_lt : c < t₀ := by dsimp only [c]; linarith
  have hd_gt : t₀ < d := by dsimp only [d]; linarith [ht₀.2]
  have hdδ : d * deltaBeta β < 1 / 2 := by
    have hd_lt : d < 1 / (2 * deltaBeta β) := by dsimp only [d]; linarith [ht₀.2]
    calc d * deltaBeta β < (1 / (2 * deltaBeta β)) * deltaBeta β :=
          mul_lt_mul_of_pos_right hd_lt hδ
      _ = 1 / 2 := by field_simp [hδ.ne']
  have ht₀_mem : t₀ ∈ Icc c d := ⟨hc_lt.le, hd_gt.le⟩
  let M : ℝ := 2 * (d / c) ^ (3 / 2 : ℝ)
  let K : ℝ := 5 * M ^ 5 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β) +
    5 * (1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β)
  have hK : 0 ≤ K := by dsimp only [K, M]; positivity
  let C_nn : ℝ≥0 := ⟨K, hK⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  have h_sum_cont : ContinuousAt
      (fun t ↦ ∑ j : Fin k, rieszInv (if ht : MemLp (fun x ↦ 5 * Utj k t β j x ^ 4 *
          dUtj_dt k t β j x) (Sobolev.sobolevDualExp 3) volume then ht.toLp _ else 0)) t₀ := by
    have h_each : ∀ j ∈ (Finset.univ : Finset (Fin k)), ContinuousAt
        (fun t ↦ rieszInv (if ht : MemLp (fun x ↦ 5 * Utj k t β j x ^ 4 *
          dUtj_dt k t β j x) (Sobolev.sobolevDualExp 3) volume then ht.toLp _ else 0)) t₀ := by
      intro j _
      refine rieszInv.continuous.continuousAt.comp ?_
      refine continuousAt_toLp_of_ae_tendsto (memLp_Utj_pow_five ht₀.1 hβ j)
        (by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩] with t ht
          have htd : t * deltaBeta β ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_right ht.2.le hδ.le).trans hdδ.le
          exact memLp_five_Utj4_dUtj (hc.trans ht.1) hβ htd j)
        (memLp_five_Utj4_dUtj ht₀.1 hβ htδ.le j) (C := C_nn)
        (by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩] with t ht
          intro x
          have ht_mem : t ∈ Icc c d := ⟨ht.1.le, ht.2.le⟩
          have htd : t * deltaBeta β ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_right ht.2.le hδ.le).trans hdδ.le
          have hU_t := Utj_le_mul_Utj_of_mem_Icc hc hβ hdδ.le ht_mem ht₀_mem j x
          have hU_t_nn := Utj_nonneg (hc.trans ht.1).le hβ j x
          have hU_0_nn := Utj_nonneg ht₀.1.le hβ j x
          have h_tinv : t⁻¹ ≤ c⁻¹ := inv_anti₀ hc ht.1.le
          have h1 : |5 * Utj k t β j x ^ 4 * dUtj_dt k t β j x| ≤
              5 * M ^ 5 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β) * Utj k t₀ β j x ^ 5 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
              abs_of_nonneg (pow_nonneg hU_t_nn 4)]
            calc 5 * Utj k t β j x ^ 4 * |dUtj_dt k t β j x|
                ≤ 5 * Utj k t β j x ^ 4 *
                    ((1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * Utj k t β j x) := by
                  gcongr; exact abs_dUtj_dt_le (hc.trans ht.1) hβ htd j x
              _ = 5 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * Utj k t β j x ^ 5 := by ring
              _ ≤ 5 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β) * (M * Utj k t₀ β j x) ^ 5 := by
                  gcongr
              _ = _ := by dsimp only [M]; rw [mul_pow]; ring
          have h2 : |5 * Utj k t₀ β j x ^ 4 * dUtj_dt k t₀ β j x| ≤
              5 * (1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β) * Utj k t₀ β j x ^ 5 := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
              abs_of_nonneg (pow_nonneg hU_0_nn 4)]
            calc 5 * Utj k t₀ β j x ^ 4 * |dUtj_dt k t₀ β j x|
                ≤ 5 * Utj k t₀ β j x ^ 4 *
                    ((1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β) * Utj k t₀ β j x) := by
                  gcongr; exact abs_dUtj_dt_le ht₀.1 hβ htδ.le j x
              _ = _ := by ring
          rw [abs_of_nonneg (pow_nonneg hU_0_nn 5)]
          calc |5 * Utj k t β j x ^ 4 * dUtj_dt k t β j x -
                5 * Utj k t₀ β j x ^ 4 * dUtj_dt k t₀ β j x|
              ≤ |5 * Utj k t β j x ^ 4 * dUtj_dt k t β j x| +
                  |5 * Utj k t₀ β j x ^ 4 * dUtj_dt k t₀ β j x| := abs_sub _ _
            _ ≤ K * Utj k t₀ β j x ^ 5 := by dsimp only [K, C_nn]; linarith)
        (fun x ↦ ((continuousAt_const.fun_mul ((continuous_pt_Utj hβ j x ht₀.1
          (htδ.trans (by norm_num))).fun_pow 4)).fun_mul
          (continuous_pt_dUtj_dt hβ j x ht₀.1 (htδ.trans (by norm_num)))).tendsto)
    exact continuousAt_sum_finset (Finset.univ : Finset (Fin k)) h_each
  refine h_sum_cont.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩] with t ht
  have htd : t * deltaBeta β ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht.2.le hδ.le).trans hdδ.le
  rw [dVD1p0_dt_def, dite_eq_left_of_eq_true (eq_true (hc.trans ht.1)),
    dite_eq_left_of_eq_true (eq_true hβ), dite_eq_left_of_eq_true (eq_true htd)]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg rieszInv ?_
  rw [dite_eq_left_of_eq_true (eq_true (memLp_five_Utj4_dUtj (hc.trans ht.1) hβ htd j))]

/-- `t ↦ ZktD1p0 k t β` is `C¹` on `Ioo 0 (1 / (2 * δ_β))`. -/
theorem contDiffOn_ZktD1p0 (k : ℕ) {β : ℝ} (hβ : β < -Real.sqrt 2) :
    ContDiffOn ℝ 1 (fun t ↦ ZktD1p0 k t β) (Ioo 0 (1 / (2 * deltaBeta β))) := by
  classical
  let S := Ioo (0 : ℝ) (1 / (2 * deltaBeta β))
  have hS : IsOpen S := isOpen_Ioo
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen hS]
  have hδ := deltaBeta_pos hβ
  have h_diff : DifferentiableOn ℝ (fun t ↦ ZktD1p0 k t β) S := fun t ht ↦ by
    have htδ : t * deltaBeta β < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * deltaBeta β)).mp ht.2; linarith
    exact (hasDerivAt_ZktD1p0 k ht.1 hβ htδ).differentiableAt.differentiableWithinAt
  refine ⟨h_diff, by simp, contDiffOn_zero.mpr fun t₀ ht₀ ↦ ContinuousAt.continuousWithinAt ?_⟩
  have ht₀_pos : 0 < t₀ := ht₀.1
  have htδ : t₀ * deltaBeta β < 1 / 2 := by
    have := (lt_div_iff₀ (by positivity : 0 < 2 * deltaBeta β)).mp ht₀.2; linarith
  have h_deriv_eq : ∀ᶠ t in 𝓝 t₀, deriv (fun s ↦ ZktD1p0 k s β) t = dZktD1p0_dt k t β := by
    filter_upwards [hS.mem_nhds ht₀] with t ht
    have htd : t * deltaBeta β < 1 / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * deltaBeta β)).mp ht.2; linarith
    exact (hasDerivAt_ZktD1p0 k ht.1 hβ htd).deriv
  refine ContinuousAt.congr_of_eventuallyEq
    (?_ : ContinuousAt (fun t ↦ dZktD1p0_dt k t β) t₀) h_deriv_eq
  let c : ℝ := t₀ / 2
  let d : ℝ := (t₀ + 1 / (2 * deltaBeta β)) / 2
  have hc : 0 < c := by dsimp only [c]; linarith
  have hc_lt : c < t₀ := by dsimp only [c]; linarith
  have hd_gt : t₀ < d := by dsimp only [d]; linarith [ht₀.2]
  have hdδ : d * deltaBeta β < 1 / 2 := by
    have hd_lt : d < 1 / (2 * deltaBeta β) := by dsimp only [d]; linarith [ht₀.2]
    calc d * deltaBeta β < (1 / (2 * deltaBeta β)) * deltaBeta β :=
          mul_lt_mul_of_pos_right hd_lt hδ
      _ = 1 / 2 := by field_simp [hδ.ne']
  have ht₀_mem : t₀ ∈ Icc c d := ⟨hc_lt.le, hd_gt.le⟩
  let M : ℝ := 2 * (d / c) ^ (3 / 2 : ℝ)
  let K : ℝ :=
    5 * M ^ 5 * (2 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β) + (5 * c⁻¹ + 4 * deltaBeta β)) +
      5 * (2 * (1 / 2 * t₀⁻¹ + 4 / 3 * deltaBeta β) + (5 * t₀⁻¹ + 4 * deltaBeta β))
  have hK : 0 ≤ K := by dsimp only [K, M]; positivity
  let C_nn : ℝ≥0 := ⟨K, hK⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  have h_sum_cont : ContinuousAt
      (fun t ↦ ∑ j : Fin k, rieszInv (if ht : MemLp (fun x ↦
          5 * (4 * Utj k t β j x ^ 3 * dUtj_dt k t β j x * Z0tj k t β j x +
            Utj k t β j x ^ 4 * dZ0tj_dt k t β j x))
          (Sobolev.sobolevDualExp 3) volume then ht.toLp _ else 0)) t₀ := by
    have h_each : ∀ j ∈ (Finset.univ : Finset (Fin k)), ContinuousAt
        (fun t ↦ rieszInv (if ht : MemLp (fun x ↦
          5 * (4 * Utj k t β j x ^ 3 * dUtj_dt k t β j x * Z0tj k t β j x +
            Utj k t β j x ^ 4 * dZ0tj_dt k t β j x))
          (Sobolev.sobolevDualExp 3) volume then ht.toLp _ else 0)) t₀ := by
      intro j _
      refine rieszInv.continuous.continuousAt.comp ?_
      refine continuousAt_toLp_of_ae_tendsto (memLp_Utj_pow_five ht₀.1 hβ j)
        (by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩] with t ht
          have htd : t * deltaBeta β ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_right ht.2.le hδ.le).trans hdδ.le
          exact memLp_five_dZkt_rhs (hc.trans ht.1) hβ htd j)
        (memLp_five_dZkt_rhs ht₀.1 hβ htδ.le j) (C := C_nn)
        (by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩] with t ht
          intro x
          have ht_mem : t ∈ Icc c d := ⟨ht.1.le, ht.2.le⟩
          have htpos := hc.trans ht.1
          have htd : t * deltaBeta β ≤ 1 / 2 :=
            (mul_le_mul_of_nonneg_right ht.2.le hδ.le).trans hdδ.le
          have hU_t := Utj_le_mul_Utj_of_mem_Icc hc hβ hdδ.le ht_mem ht₀_mem j x
          have hU_t_nn := Utj_nonneg htpos.le hβ j x
          have hU_0_nn := Utj_nonneg ht₀.1.le hβ j x
          have h_tinv : t⁻¹ ≤ c⁻¹ := inv_anti₀ hc ht.1.le
          have h_bd_eval (s : ℝ) (hs : 0 < s) (hsd : s * deltaBeta β ≤ 1 / 2) :
              |5 * (4 * Utj k s β j x ^ 3 * dUtj_dt k s β j x * Z0tj k s β j x +
                  Utj k s β j x ^ 4 * dZ0tj_dt k s β j x)| ≤
                5 * (2 * (1 / 2 * s⁻¹ + 4 / 3 * deltaBeta β) + (5 * s⁻¹ + 4 * deltaBeta β)) *
                  Utj k s β j x ^ 5 := by
            have hUs := Utj_nonneg hs.le hβ j x
            have hzs : |Z0tj k s β j x| ≤ (1 / 2 : ℝ) * Utj k s β j x := by
              rw [Z0tj_def, Utj_def]; exact abs_Z0Bubble_le_half_bubble (mul_pos hs hδ).le _ x
            have ha1 : |4 * Utj k s β j x ^ 3 * dUtj_dt k s β j x * Z0tj k s β j x| ≤
                2 * (1 / 2 * s⁻¹ + 4 / 3 * deltaBeta β) * Utj k s β j x ^ 5 := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
                abs_of_nonneg (pow_nonneg hUs 3)]
              calc 4 * Utj k s β j x ^ 3 * |dUtj_dt k s β j x| * |Z0tj k s β j x|
                  ≤ 4 * Utj k s β j x ^ 3 * ((1 / 2 * s⁻¹ + 4 / 3 * deltaBeta β) * Utj k s β j x) *
                      ((1 / 2 : ℝ) * Utj k s β j x) := by
                    gcongr; exact abs_dUtj_dt_le hs hβ hsd j x
                _ = _ := by ring
            have ha2 : |Utj k s β j x ^ 4 * dZ0tj_dt k s β j x| ≤
                (5 * s⁻¹ + 4 * deltaBeta β) * Utj k s β j x ^ 5 := by
              rw [abs_mul, abs_of_nonneg (pow_nonneg hUs 4)]
              calc Utj k s β j x ^ 4 * |dZ0tj_dt k s β j x|
                  ≤ Utj k s β j x ^ 4 * ((5 * s⁻¹ + 4 * deltaBeta β) * Utj k s β j x) := by
                    gcongr; exact abs_dZ0tj_dt_le hs hβ hsd j x
                _ = _ := by ring
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
            calc 5 * |4 * Utj k s β j x ^ 3 * dUtj_dt k s β j x * Z0tj k s β j x +
                    Utj k s β j x ^ 4 * dZ0tj_dt k s β j x|
                ≤ 5 * (|4 * Utj k s β j x ^ 3 * dUtj_dt k s β j x * Z0tj k s β j x| +
                    |Utj k s β j x ^ 4 * dZ0tj_dt k s β j x|) := by gcongr; exact abs_add_le _ _
              _ ≤ _ := by linarith
          have h1 : |5 * (4 * Utj k t β j x ^ 3 * dUtj_dt k t β j x * Z0tj k t β j x +
                Utj k t β j x ^ 4 * dZ0tj_dt k t β j x)| ≤
              5 * M ^ 5 * (2 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β) + (5 * c⁻¹ + 4 * deltaBeta β)) *
                Utj k t₀ β j x ^ 5 := by
            calc _ ≤ 5 * (2 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) + (5 * t⁻¹ + 4 * deltaBeta β)) *
                    Utj k t β j x ^ 5 := h_bd_eval t htpos htd
              _ ≤ 5 * (2 * (1 / 2 * c⁻¹ + 4 / 3 * deltaBeta β) + (5 * c⁻¹ + 4 * deltaBeta β)) *
                    (M * Utj k t₀ β j x) ^ 5 := by
                  gcongr
              _ = _ := by dsimp only [M]; rw [mul_pow]; ring
          have h2 := h_bd_eval t₀ ht₀.1 htδ.le
          rw [abs_of_nonneg (pow_nonneg hU_0_nn 5)]
          calc |5 * (4 * Utj k t β j x ^ 3 * dUtj_dt k t β j x * Z0tj k t β j x +
                  Utj k t β j x ^ 4 * dZ0tj_dt k t β j x) -
                5 * (4 * Utj k t₀ β j x ^ 3 * dUtj_dt k t₀ β j x * Z0tj k t₀ β j x +
                  Utj k t₀ β j x ^ 4 * dZ0tj_dt k t₀ β j x)|
              ≤ |5 * (4 * Utj k t β j x ^ 3 * dUtj_dt k t β j x * Z0tj k t β j x +
                    Utj k t β j x ^ 4 * dZ0tj_dt k t β j x)| +
                  |5 * (4 * Utj k t₀ β j x ^ 3 * dUtj_dt k t₀ β j x * Z0tj k t₀ β j x +
                    Utj k t₀ β j x ^ 4 * dZ0tj_dt k t₀ β j x)| := abs_sub _ _
            _ ≤ K * Utj k t₀ β j x ^ 5 := by dsimp only [K, C_nn]; linarith)
        (fun x ↦ by
          have hU := continuous_pt_Utj hβ j x ht₀.1 (htδ.trans (by norm_num))
          have hZ := continuous_pt_Z0tj hβ j x ht₀.1 (htδ.trans (by norm_num))
          have hdU := continuous_pt_dUtj_dt hβ j x ht₀.1 (htδ.trans (by norm_num))
          have hdZ := continuous_pt_dZ0tj_dt hβ j x ht₀.1 (htδ.trans (by norm_num))
          exact (continuousAt_const.fun_mul
            ((((continuousAt_const.fun_mul (hU.fun_pow 3)).fun_mul hdU).fun_mul hZ).fun_add
              ((hU.fun_pow 4).fun_mul hdZ))).tendsto)
    exact continuousAt_sum_finset (Finset.univ : Finset (Fin k)) h_each
  refine h_sum_cont.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ⟨hc_lt, hd_gt⟩] with t ht
  have htd : t * deltaBeta β ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht.2.le hδ.le).trans hdδ.le
  rw [dZktD1p0_dt_def, dite_eq_left_of_eq_true (eq_true (hc.trans ht.1)),
    dite_eq_left_of_eq_true (eq_true hβ), dite_eq_left_of_eq_true (eq_true htd)]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg rieszInv ?_
  rw [dite_eq_left_of_eq_true (eq_true (memLp_five_dZkt_rhs (hc.trans ht.1) hβ htd j))]

/-- `t ↦ P_{X_k}(Z_{k,t})` is `C¹` on `Ioo 0 (1 / (2 * δ_β))`. -/
theorem contDiffOn_starProjection_Xk_ZktD1p0 (k : ℕ) {β : ℝ} (hβ : β < -Real.sqrt 2) :
    ContDiffOn ℝ 1 (fun t ↦ (Xk k).starProjection (ZktD1p0 k t β))
      (Ioo 0 (1 / (2 * deltaBeta β))) :=
  (Xk k).starProjection.contDiff.comp_contDiffOn (contDiffOn_ZktD1p0 k hβ)

/-! ### 3. Exact Derivative `d/dt V`, Inner Asymptotic, and `‖d/dt Z_{k,t}‖ = O(1)` -/

private lemma memLp_Utj_pow_five_norm_eq {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (j : Fin k) :
    let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
      ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
    ‖(memLp_Utj_pow_five ht hβ j).toLp _‖ =
      (∫ y : EuclideanSpace ℝ (Fin 3), U y ^ (6 : ℝ)) ^ (5 / 6 : ℝ) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  have htd : 0 < t * deltaBeta β := mul_pos ht (deltaBeta_pos hβ)
  have hp : (Sobolev.sobolevDualExp 3).toReal = 6 / 5 := by
    rw [Sobolev.sobolevDualExp_three, ENNReal.toReal_ofReal (by norm_num)]
  have hU6 : ∫ x : EuclideanSpace ℝ (Fin 3), (Utj k t β j x ^ 5) ^ (6 / 5 : ℝ) =
      ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ (6 : ℝ) := by
    have hpt : ∀ x, (Utj k t β j x ^ 5) ^ (6 / 5 : ℝ) =
        (t * deltaBeta β) ^ (-(3 : ℝ)) *
          U ((t * deltaBeta β)⁻¹ • (x - xi k t β j)) ^ (6 : ℝ) := fun x ↦ by
      rw [Utj_def, bubble_def, mul_pow,
        ← Real.rpow_natCast ((t * deltaBeta β) ^ (-(1 / 2 : ℝ))) 5,
        ← Real.rpow_mul htd.le, Real.mul_rpow (by positivity) (pow_nonneg (U_nonneg _) 5),
        ← Real.rpow_mul htd.le, ← Real.rpow_natCast (U _) 5, ← Real.rpow_mul (U_nonneg _)]
      norm_num
    simp_rw [hpt, integral_const_mul, TauCeti.integral_comp_inv_smul_sub htd (xi k t β j)
      (fun y ↦ U y ^ (6 : ℝ)), ← mul_assoc, ← Real.rpow_add htd]
    norm_num
  have hint_pos : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin 3), U y ^ (6 : ℝ) :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (U_nonneg y) _
  rw [Lp.norm_toLp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by rw [Sobolev.sobolevDualExp_three]; simp)
      (by rw [Sobolev.sobolevDualExp_three]; exact ENNReal.ofReal_ne_top)
      (memLp_Utj_pow_five ht hβ j).aestronglyMeasurable, hp]
  have h_lint : ∫⁻ x : EuclideanSpace ℝ (Fin 3), ‖Utj k t β j x ^ 5‖ₑ ^ (6 / 5 : ℝ) =
      ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin 3), U y ^ (6 : ℝ)) := by
    rw [← hU6]
    have hfi :
        Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (Utj k t β j x ^ 5) ^ (6 / 5 : ℝ)) := by
      have hm := (memLp_Utj_pow_five ht hβ j).integrable_norm_rpow
        (by rw [Sobolev.sobolevDualExp_three]; simp)
        (by rw [Sobolev.sobolevDualExp_three]; exact ENNReal.ofReal_ne_top)
      refine hm.congr (ae_of_all _ fun x ↦ ?_)
      change ‖Utj k t β j x ^ 5‖ ^ (Sobolev.sobolevDualExp 3).toReal =
        (Utj k t β j x ^ 5) ^ (6 / 5 : ℝ)
      rw [hp, Real.norm_of_nonneg (pow_nonneg (Utj_nonneg ht.le hβ j x) 5)]
    rw [ofReal_integral_eq_lintegral_ofReal hfi
      (ae_of_all _ fun x ↦ Real.rpow_nonneg (pow_nonneg (Utj_nonneg ht.le hβ j x) 5) _)]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.eNorm_of_nonneg (pow_nonneg (Utj_nonneg ht.le hβ j x) 5),
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (Utj_nonneg ht.le hβ j x) 5) (by norm_num)]
  rw [h_lint, ENNReal.ofReal_rpow_of_nonneg hint_pos (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint_pos _)]
  norm_num

/-- Exact weak formula for `d/dt V`. -/
theorem dVD1p0_dt_eq {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1 / 2) (w : DotH1) :
    ⟪dVD1p0_dt k t β - t⁻¹ • ZktD1p0 k t β, w⟫_ℝ =
      -5 * ∑ j : Fin k, ∫ x : EuclideanSpace ℝ (Fin 3),
        Utj k t β j x ^ 4 *
          ((3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
            (1 - t ^ 2 * deltaBeta β ^ 2) *
            ⟪x - xi k t β j, xi k t β j⟫_ℝ /
            (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ)) *
          embVal w x := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  rw [dVD1p0_dt_def, dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true hβ),
    dite_eq_left_of_eq_true (eq_true htδ), ZktD1p0_eq_rieszInv ht hβ, inner_sub_left,
    real_inner_smul_left, sum_inner, sum_inner, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_rieszInv_toLp, inner_rieszInv_toLp, ← integral_const_mul, ← integral_const_mul]
  have hi1 :
      Integrable (fun x ↦ (5 * Utj k t β j x ^ 4 * dUtj_dt k t β j x) * embVal w x) volume :=
    integrable_mul_embVal (memLp_five_Utj4_dUtj ht hβ htδ j) w
  have hi2 :
      Integrable (fun x ↦ t⁻¹ * (5 * Utj k t β j x ^ 4 * Z0tj k t β j x * embVal w x)) volume :=
    (integrable_mul_embVal (memLp_five_Utj4_Z0tj ht hβ j) w).const_mul t⁻¹
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [dUtj_dt_def]; ring

/-- Uniform `O(δ_β)` asymptotic for `⟪Z_{k,t}, d/dt V⟫ = 15 √3 π² k / (64 t) + O(δ_β)`
on `t ∈ Icc a b` (L1383). -/
theorem inner_ZktD1p0_dVD1p0_dt_sub_le {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → b * deltaBeta β ≤ 1 / 2 →
      ∀ t ∈ Icc a b,
        |⟪ZktD1p0 k t β, dVD1p0_dt k t β⟫_ℝ -
            (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / (64 * t))| ≤
          C * deltaBeta β := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  have hS : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀, hZ⟩ := norm_sq_ZktD1p0_sub_le hk ha hab
  let C_U : ℝ := (∫ y : EuclideanSpace ℝ (Fin 3), U y ^ (6 : ℝ)) ^ (5 / 6 : ℝ)
  have hC_U_nn : 0 ≤ C_U :=
    Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (U_nonneg y) _) _
  let M_Z : ℝ := Real.sqrt ((k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64) + C₀ * Real.exp (-2))
  let C₁ : ℝ := 20 / 3 * (k : ℝ) * TauCeti.sharpSobolevConst 3 2 * C_U * M_Z
  refine ⟨C₀ / a + C₁ + 1, by dsimp only [C₁, M_Z]; positivity, fun {β} hβ hbδ t ht ↦ ?_⟩
  have htpos : 0 < t := ha.trans_le ht.1
  have htd : t * deltaBeta β ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right ht.2 (deltaBeta_pos hβ).le).trans hbδ
  have hδ := deltaBeta_pos hβ
  have hZ_sq := hZ hβ hbδ t ht
  have hZ_norm : ‖ZktD1p0 k t β‖ ≤ M_Z := by
    have h1 : ‖ZktD1p0 k t β‖ ^ 2 ≤
        (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64) + C₀ * Real.exp (-2) := by
      have h2 := (abs_le.mp hZ_sq).2
      have h3 : deltaBeta β ≤ Real.exp (-2) := (deltaBeta_lt_exp_neg_two hβ).le
      nlinarith
    exact Real.le_sqrt_of_sq_le h1
  have hdiff_id : ⟪ZktD1p0 k t β, dVD1p0_dt k t β⟫_ℝ -
      (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / (64 * t)) =
      t⁻¹ * (‖ZktD1p0 k t β‖ ^ 2 - (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64)) +
        ⟪dVD1p0_dt k t β - t⁻¹ • ZktD1p0 k t β, ZktD1p0 k t β⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm (dVD1p0_dt k t β) (ZktD1p0 k t β)]
    field_simp [htpos.ne']; ring
  have h_part1 : |t⁻¹ * (‖ZktD1p0 k t β‖ ^ 2 - (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64))| ≤
      C₀ / a * deltaBeta β := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr htpos)]
    have htinv : t⁻¹ ≤ a⁻¹ := inv_anti₀ ha ht.1
    calc t⁻¹ * |‖ZktD1p0 k t β‖ ^ 2 - (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64)|
        ≤ a⁻¹ * (C₀ * deltaBeta β) := by gcongr
      _ = C₀ / a * deltaBeta β := by ring
  have h_rem_j (j : Fin k) :
      |5 * ∫ x : EuclideanSpace ℝ (Fin 3),
        Utj k t β j x ^ 4 *
          ((3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
            (1 - t ^ 2 * deltaBeta β ^ 2) *
            ⟪x - xi k t β j, xi k t β j⟫_ℝ /
            (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ)) *
          embVal (ZktD1p0 k t β) x| ≤
      (20 / 3 * deltaBeta β) * TauCeti.sharpSobolevConst 3 2 * C_U * M_Z := by
    let rj : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      (3 : ℝ) ^ (1 / 4 : ℝ) * (t * deltaBeta β) ^ (3 / 2 : ℝ) * deltaBeta β /
        (1 - t ^ 2 * deltaBeta β ^ 2) *
        ⟪x - xi k t β j, xi k t β j⟫_ℝ /
        (t ^ 2 * deltaBeta β ^ 2 + ‖x - xi k t β j‖ ^ 2) ^ (3 / 2 : ℝ)
    have h_rj_le (x : EuclideanSpace ℝ (Fin 3)) : |rj x| ≤ 4 / 3 * deltaBeta β * Utj k t β j x :=
      abs_dUtj_dt_rem_le htpos hβ htd j x
    have h_rj_mem :
        MemLp (fun x ↦ Utj k t β j x ^ 4 * rj x) (Sobolev.sobolevDualExp 3) volume := by
      have hmeas : AEStronglyMeasurable (fun x ↦ Utj k t β j x ^ 4 * rj x) volume := by
        have hU := measurable_Utj k t β j
        have h_in : Measurable fun x : EuclideanSpace ℝ (Fin 3) ↦
            ⟪x - xi k t β j, xi k t β j⟫_ℝ :=
          ((continuous_id.sub continuous_const).inner continuous_const).measurable
        have h_rj : Measurable rj := by dsimp only [rj]; fun_prop
        exact ((hU.pow_const 4).mul h_rj).aestronglyMeasurable
      refine memLp_dual_of_le_abs
        ((memLp_Utj_pow_five htpos hβ j).const_mul (4 / 3 * deltaBeta β)) hmeas
        (ae_of_all _ fun x ↦ ?_)
      have hU := Utj_nonneg htpos.le hβ j x
      have h_pos_del : 0 ≤ 4 / 3 * deltaBeta β := by positivity
      rw [abs_mul, abs_of_nonneg (pow_nonneg hU 4), abs_mul, abs_of_nonneg h_pos_del,
        abs_of_nonneg (pow_nonneg hU 5)]
      calc Utj k t β j x ^ 4 * |rj x|
          ≤ Utj k t β j x ^ 4 * (4 / 3 * deltaBeta β * Utj k t β j x) := by
            gcongr; exact h_rj_le x
        _ = 4 / 3 * deltaBeta β * Utj k t β j x ^ 5 := by ring
    have h_int := abs_integral_mul_embVal_le h_rj_mem (ZktD1p0 k t β)
    have h_norm_rj : ‖h_rj_mem.toLp _‖ ≤ 4 / 3 * deltaBeta β * C_U := by
      have h_le_norm : ‖h_rj_mem.toLp _‖ ≤
          ‖((memLp_Utj_pow_five htpos hβ j).const_mul (4 / 3 * deltaBeta β)).toLp _‖ := by
        rw [Lp.norm_toLp, Lp.norm_toLp]
        refine ENNReal.toReal_mono
          ((memLp_Utj_pow_five htpos hβ j).const_mul (4 / 3 * deltaBeta β)).eLpNorm_ne_top
          (eLpNorm_mono_ae h_rj_mem.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_))
        have hU := Utj_nonneg htpos.le hβ j x
        have h_pos_del : 0 ≤ 4 / 3 * deltaBeta β := by positivity
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hU 4),
          abs_mul, abs_of_nonneg h_pos_del, abs_of_nonneg (pow_nonneg hU 5)]
        calc Utj k t β j x ^ 4 * |rj x|
            ≤ Utj k t β j x ^ 4 * (4 / 3 * deltaBeta β * Utj k t β j x) := by
              gcongr; exact h_rj_le x
          _ = 4 / 3 * deltaBeta β * Utj k t β j x ^ 5 := by ring
      have h_smul_eq :
          ((memLp_Utj_pow_five htpos hβ j).const_mul (4 / 3 * deltaBeta β)).toLp
            (fun x ↦ (4 / 3 * deltaBeta β) * (Utj k t β j x ^ 5)) =
          (4 / 3 * deltaBeta β) • (memLp_Utj_pow_five htpos hβ j).toLp _ := rfl
      rw [h_smul_eq, norm_smul, Real.norm_of_nonneg (by positivity),
        memLp_Utj_pow_five_norm_eq htpos hβ j] at h_le_norm
      exact h_le_norm
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    calc 5 * |∫ x, Utj k t β j x ^ 4 * rj x * embVal (ZktD1p0 k t β) x|
        ≤ 5 * (TauCeti.sharpSobolevConst 3 2 * ‖h_rj_mem.toLp _‖ * ‖ZktD1p0 k t β‖) := by gcongr
      _ ≤ 5 * (TauCeti.sharpSobolevConst 3 2 * (4 / 3 * deltaBeta β * C_U) * M_Z) := by
          gcongr
      _ = (20 / 3 * deltaBeta β) * TauCeti.sharpSobolevConst 3 2 * C_U * M_Z := by ring
  have h_part2 : |⟪dVD1p0_dt k t β - t⁻¹ • ZktD1p0 k t β, ZktD1p0 k t β⟫_ℝ| ≤
      C₁ * deltaBeta β := by
    rw [dVD1p0_dt_eq htpos hβ htd (ZktD1p0 k t β), show -5 * ∑ j : Fin k,
        ∫ x, Utj k t β j x ^ 4 * _ * embVal (ZktD1p0 k t β) x =
      -(∑ j : Fin k, 5 * ∫ x, Utj k t β j x ^ 4 * _ * embVal (ZktD1p0 k t β) x) by
      rw [← Finset.mul_sum]; ring, abs_neg]
    calc |∑ j : Fin k, 5 * ∫ x, Utj k t β j x ^ 4 * _ * embVal (ZktD1p0 k t β) x|
        ≤ ∑ j : Fin k, |5 * ∫ x, Utj k t β j x ^ 4 * _ * embVal (ZktD1p0 k t β) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, (20 / 3 * deltaBeta β) * TauCeti.sharpSobolevConst 3 2 * C_U * M_Z :=
          Finset.sum_le_sum fun j _ ↦ h_rem_j j
      _ = C₁ * deltaBeta β := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C₁]
          ring
  rw [hdiff_id]
  calc |t⁻¹ * (‖ZktD1p0 k t β‖ ^ 2 - (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64)) +
        ⟪dVD1p0_dt k t β - t⁻¹ • ZktD1p0 k t β, ZktD1p0 k t β⟫_ℝ|
      ≤ |t⁻¹ * (‖ZktD1p0 k t β‖ ^ 2 - (k : ℝ) * (15 * Real.sqrt 3 * Real.pi ^ 2 / 64))| +
          |⟪dVD1p0_dt k t β - t⁻¹ • ZktD1p0 k t β, ZktD1p0 k t β⟫_ℝ| := abs_add_le _ _
    _ ≤ C₀ / a * deltaBeta β + C₁ * deltaBeta β := add_le_add h_part1 h_part2
    _ ≤ (C₀ / a + C₁ + 1) * deltaBeta β := by linarith [deltaBeta_pos hβ]

/-- Uniform `O(1)` bound `‖d/dt Z_{k,t}‖ ≤ C` on `t ∈ Icc a b` (L1400). -/
theorem norm_dZktD1p0_dt_le {k : ℕ} (_hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ∃ C > 0, ∀ {β : ℝ}, β < -Real.sqrt 2 → b * deltaBeta β ≤ 1 / 2 →
      ∀ t ∈ Icc a b, ‖dZktD1p0_dt k t β‖ ≤ C := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
    ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩
  have hS : 0 < TauCeti.sharpSobolevConst 3 2 :=
    TauCeti.sharpSobolevConst_pos (by norm_num) (by norm_num)
  let C_U : ℝ := (∫ y : EuclideanSpace ℝ (Fin 3), U y ^ (6 : ℝ)) ^ (5 / 6 : ℝ)
  have hC_U_nn : 0 ≤ C_U :=
    Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (U_nonneg y) _) _
  let K : ℝ := 5 * (2 * (1 / 2 * a⁻¹ + 4 / 3 * Real.exp (-2)) + (5 * a⁻¹ + 4 * Real.exp (-2)))
  refine ⟨(k : ℝ) * TauCeti.sharpSobolevConst 3 2 * K * C_U + 1, by dsimp only [K]; positivity,
    fun {β} hβ hbδ t ht ↦ ?_⟩
  have htpos : 0 < t := ha.trans_le ht.1
  have htd : t * deltaBeta β ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right ht.2 (deltaBeta_pos hβ).le).trans hbδ
  have hδ := deltaBeta_pos hβ
  have h_inv : t⁻¹ ≤ a⁻¹ := inv_anti₀ ha ht.1
  have h_del : deltaBeta β ≤ Real.exp (-2) := (deltaBeta_lt_exp_neg_two hβ).le
  let Kt : ℝ := 5 * (2 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) + (5 * t⁻¹ + 4 * deltaBeta β))
  have hKt_le : Kt ≤ K := by dsimp only [Kt, K]; gcongr
  have h_term_le (j : Fin k) : ‖rieszInv ((memLp_five_dZkt_rhs htpos hβ htd j).toLp _)‖ ≤
      TauCeti.sharpSobolevConst 3 2 * K * C_U := by
    refine (norm_rieszInv_le _).trans ?_
    have h_lp_le : ‖(memLp_five_dZkt_rhs htpos hβ htd j).toLp _‖ ≤ Kt * C_U := by
      have h_le_norm : ‖(memLp_five_dZkt_rhs htpos hβ htd j).toLp _‖ ≤
          ‖((memLp_Utj_pow_five htpos hβ j).const_mul Kt).toLp _‖ := by
        rw [Lp.norm_toLp, Lp.norm_toLp]
        refine ENNReal.toReal_mono
          ((memLp_Utj_pow_five htpos hβ j).const_mul Kt).eLpNorm_ne_top
          (eLpNorm_mono_ae (memLp_five_dZkt_rhs htpos hβ htd j).aestronglyMeasurable
            (ae_of_all _ fun x ↦ ?_))
        have hU := Utj_nonneg htpos.le hβ j x
        have hz : |Z0tj k t β j x| ≤ (1 / 2 : ℝ) * Utj k t β j x := by
          rw [Z0tj_def, Utj_def]; exact abs_Z0Bubble_le_half_bubble (mul_pos htpos hδ).le _ x
        have h1 : |4 * Utj k t β j x ^ 3 * dUtj_dt k t β j x * Z0tj k t β j x| ≤
            2 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * Utj k t β j x ^ 5 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_nonneg (pow_nonneg hU 3)]
          calc 4 * Utj k t β j x ^ 3 * |dUtj_dt k t β j x| * |Z0tj k t β j x|
              ≤ 4 * Utj k t β j x ^ 3 * ((1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * Utj k t β j x) *
                  ((1 / 2 : ℝ) * Utj k t β j x) := by
                gcongr; exact abs_dUtj_dt_le htpos hβ htd j x
            _ = _ := by ring
        have h2 : |Utj k t β j x ^ 4 * dZ0tj_dt k t β j x| ≤
            (5 * t⁻¹ + 4 * deltaBeta β) * Utj k t β j x ^ 5 := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hU 4)]
          calc Utj k t β j x ^ 4 * |dZ0tj_dt k t β j x|
              ≤ Utj k t β j x ^ 4 * ((5 * t⁻¹ + 4 * deltaBeta β) * Utj k t β j x) := by
                gcongr; exact abs_dZ0tj_dt_le htpos hβ htd j x
            _ = _ := by ring
        have hKt_nn : 0 ≤ Kt := by dsimp only [Kt]; positivity
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
          abs_mul, abs_of_nonneg hKt_nn, abs_of_nonneg (pow_nonneg hU 5)]
        calc 5 * |4 * Utj k t β j x ^ 3 * dUtj_dt k t β j x * Z0tj k t β j x +
                Utj k t β j x ^ 4 * dZ0tj_dt k t β j x|
            ≤ 5 * (|4 * Utj k t β j x ^ 3 * dUtj_dt k t β j x * Z0tj k t β j x| +
                |Utj k t β j x ^ 4 * dZ0tj_dt k t β j x|) := by gcongr; exact abs_add_le _ _
          _ ≤ 5 * (2 * (1 / 2 * t⁻¹ + 4 / 3 * deltaBeta β) * Utj k t β j x ^ 5 +
                (5 * t⁻¹ + 4 * deltaBeta β) * Utj k t β j x ^ 5) := by gcongr
          _ = Kt * Utj k t β j x ^ 5 := by dsimp only [Kt]; ring
      have h_smul_eq :
          ((memLp_Utj_pow_five htpos hβ j).const_mul Kt).toLp (fun x ↦ Kt * Utj k t β j x ^ 5) =
          Kt • (memLp_Utj_pow_five htpos hβ j).toLp _ := rfl
      rw [h_smul_eq, norm_smul, Real.norm_of_nonneg (by dsimp only [Kt]; positivity),
        memLp_Utj_pow_five_norm_eq htpos hβ j] at h_le_norm
      exact h_le_norm
    calc TauCeti.sharpSobolevConst 3 2 * ‖(memLp_five_dZkt_rhs htpos hβ htd j).toLp _‖
        ≤ TauCeti.sharpSobolevConst 3 2 * (Kt * C_U) := by gcongr
      _ ≤ TauCeti.sharpSobolevConst 3 2 * (K * C_U) := by gcongr
      _ = TauCeti.sharpSobolevConst 3 2 * K * C_U := by ring
  rw [dZktD1p0_dt_def, dite_eq_left_of_eq_true (eq_true htpos),
    dite_eq_left_of_eq_true (eq_true hβ), dite_eq_left_of_eq_true (eq_true htd)]
  calc ‖∑ j : Fin k, rieszInv ((memLp_five_dZkt_rhs htpos hβ htd j).toLp _)‖
      ≤ ∑ j : Fin k, ‖rieszInv ((memLp_five_dZkt_rhs htpos hβ htd j).toLp _)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j : Fin k, TauCeti.sharpSobolevConst 3 2 * K * C_U :=
        Finset.sum_le_sum fun j _ ↦ h_term_le j
    _ = (k : ℝ) * TauCeti.sharpSobolevConst 3 2 * K * C_U := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (k : ℝ) * TauCeti.sharpSobolevConst 3 2 * K * C_U + 1 := by linarith

end Papers.arxiv_2411_07951
