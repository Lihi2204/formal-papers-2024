module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Tommaso Lorenzi, and
   Fiona R. Macfarlane, "Spatial segregation across travelling fronts in individual-based and
   continuum models for the growth of heterogeneous cell populations", arXiv:2412.08535v3 (source
   dated 2025-04-03), https://arxiv.org/abs/2412.08535v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2412_08535.SingularFlux

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Singular Phase-Plane ODE Existence and Canonical Selector

Existence under standard Lean axioms of positive solutions to `Y'(s) = h(s) / Y(s) - γ` with
`Y(0) = 0` on `[0, b)` via regularized Lipschitz nonautonomous flows `ODE.nonautFlow`, together
with the canonical selector `singularFluxSol` and its specification API.

## Main declarations

- `exists_isSingularFluxSol`: global existence on `[0, b)` by uniform monotone convergence of
  regularized flows glued across an exhaustion `[0, d_n]`.
- `singularFluxSol`, `singularFluxSol_spec`, `singularFluxSol_unique`, `singularFluxSol_zero`,
  `singularFluxSol_pos`, `singularFluxSol_continuousOn`, `singularFluxSol_hasDerivAt`,
  `singularFluxSol_strictAnti_param`, `singularFluxSol_sub_lt_param`, `singularFluxSol_energy`,
  `singularFluxSol_le_linear`.

## Source correspondence

Corresponds to `ArxivVersion.tex` (`arXiv:2412.08535v3`):
- Section 3 (`\label{sec:section4}`, Steps 1 and 8 of `\label{th:theo1}`).

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Real Set Topology
open scoped intervalIntegral

namespace Papers.arxiv_2412_08535

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Ioo a b, f' t ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
    (fun t ht ↦ (hf' t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht' : t ∈ Ioo a b := by simpa [interior_Icc] using ht
      rw [(hf' t ht').deriv]; exact hle t ht')

private lemma monotoneOn_Icc_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hge : ∀ t ∈ Ioo a b, 0 ≤ f' t) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
    (fun t ht ↦ (hf' t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht' : t ∈ Ioo a b := by simpa [interior_Icc] using ht
      rw [(hf' t ht').deriv]; exact hge t ht')

/-- Last zero `s₀ ∈ [a, b)` of a continuous function `D` with `D a ≤ 0` and `0 < D b`. -/
private lemma exists_last_nonpos {D : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hD_cont : ContinuousOn D (Icc a b)) (hDa : D a ≤ 0) (hDb : 0 < D b) :
    ∃ s₀ ∈ Ico a b, D s₀ = 0 ∧ ∀ u ∈ Ioc s₀ b, 0 < D u := by
  let S : Set ℝ := {u ∈ Icc a b | D u ≤ 0}
  have hS_ne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, hDa⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hu ↦ hu.1.2⟩
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ Icc a b :=
    ⟨le_csSup hS_bdd ⟨⟨le_rfl, hab⟩, hDa⟩, csSup_le hS_ne fun _ hu ↦ hu.1.2⟩
  have hS_closed : IsClosed S := by
    have : S = Icc a b ∩ (Icc a b ∩ D ⁻¹' Iic 0) := by ext u; simp [S]
    rw [this]
    exact isClosed_Icc.inter (hD_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have hs₀_S : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < b := lt_of_le_of_ne hs₀_mem.2 fun heq ↦ by linarith [heq ▸ hs₀_S.2]
  have hD_pos : ∀ u ∈ Ioc s₀ b, 0 < D u := fun u hu ↦ by
    by_contra hle; push Not at hle
    exact not_le.mpr hu.1 (le_csSup hS_bdd ⟨⟨hs₀_mem.1.trans hu.1.le, hu.2⟩, hle⟩)
  have hD_s₀ : D s₀ = 0 := by
    refine le_antisymm hs₀_S.2 ?_
    have hmem : Icc a b ∈ 𝓝[>] s₀ :=
      Filter.mem_of_superset (Icc_mem_nhdsGT hs₀_lt) (Icc_subset_Icc_left hs₀_mem.1)
    exact ge_of_tendsto ((hD_cont s₀ hs₀_mem).mono_left (nhdsWithin_le_of_mem hmem)) (by
      filter_upwards [Ioc_mem_nhdsGT hs₀_lt] with u hu; exact (hD_pos u hu).le)
  exact ⟨s₀, ⟨hs₀_mem.1, hs₀_lt⟩, hD_s₀, hD_pos⟩

/-! ### 2. Existence via Regularized Nonautonomous Flows -/

private lemma inv_max_lipschitz {m : ℝ} (hm : 0 < m) (x y : ℝ) :
    |(max x m)⁻¹ - (max y m)⁻¹| ≤ m⁻¹ ^ 2 * |x - y| := by
  have hx : m ≤ max x m := le_max_right x m
  have hy : m ≤ max y m := le_max_right y m
  have hx_pos : 0 < max x m := hm.trans_le hx
  have hy_pos : 0 < max y m := hm.trans_le hy
  rw [show (max x m)⁻¹ - (max y m)⁻¹ = (max y m - max x m) / (max x m * max y m) by field_simp,
    abs_div, abs_of_pos (mul_pos hx_pos hy_pos), div_eq_mul_inv]
  have hnum : |max y m - max x m| ≤ |x - y| := by
    rw [abs_sub_comm]; exact abs_max_sub_max_le_abs x y m
  have hden : (max x m * max y m)⁻¹ ≤ m⁻¹ ^ 2 := by
    rw [sq, ← mul_inv]; exact inv_anti₀ (mul_pos hm hm) (mul_le_mul hx hy hm.le hx_pos.le)
  calc |max y m - max x m| * (max x m * max y m)⁻¹
      ≤ |x - y| * m⁻¹ ^ 2 := mul_le_mul hnum hden
        (inv_nonneg.mpr (mul_pos hx_pos hy_pos).le) (abs_nonneg _)
    _ = m⁻¹ ^ 2 * |x - y| := mul_comm _ _

private lemma tendsto_intervalIntegral_of_tendstoUniformlyOn {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hunif : TendstoUniformlyOn f g atTop (Icc a b))
    (hf_int : ∀ n, IntervalIntegrable (f n) volume a b)
    (hg_int : IntervalIntegrable g volume a b) :
    Tendsto (fun n ↦ ∫ u in a..b, f n u) atTop (𝓝 (∫ u in a..b, g u)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hlen : 0 < b - a + 1 := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / (b - a + 1)) (div_pos hε hlen))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hf_int n) hg_int]
  have hbound : |∫ u in a..b, (f n u - g u)| ≤ (ε / (b - a + 1)) * (b - a) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := ε / (b - a + 1)) (f := fun u ↦ f n u - g u) fun u hu ↦ by
        rw [uIoc_of_le hab] at hu
        have hd := hN n hn u (Ioc_subset_Icc_self hu)
        rw [Real.norm_eq_abs, abs_sub_comm]; exact (by simpa [Real.dist_eq] using hd.le)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hnorm
  exact hbound.trans_lt (by rw [div_mul_eq_mul_div, div_lt_iff₀ hlen]; nlinarith)

private lemma regularized_lower_barrier {h Y : ℝ → ℝ} {d γ c₀ a ε m : ℝ}
    (hγ : 0 < γ) (ha_pos : 0 < a) (hε : 0 < ε)
    (ha_eq : a ^ 2 + γ * a = c₀) (hm_eq : m = a * ε / (2 * (a + γ)))
    (hh_lin : ∀ s ∈ Icc 0 d, c₀ * s ≤ h s) (hY_cont : ContinuousOn Y (Icc 0 d))
    (hY_deriv : ∀ s ∈ Ioo 0 d, HasDerivAt Y (h s / max (Y s) m - γ) s)
    (hY_ge_lin : ∀ s ∈ Icc 0 d, ε - γ * s ≤ Y s) :
    ∀ s ∈ Icc 0 d, a * s ≤ Y s := fun s hs ↦ by
  let sstar : ℝ := ε / (a + γ)
  have hsstar_pos : 0 < sstar := by dsimp [sstar]; positivity
  rcases le_or_gt s sstar with hle | hgt
  · have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ a + γ)
    rw [show (a + γ) * sstar = ε by dsimp [sstar]; field_simp] at hmul
    exact (by linarith : a * s ≤ ε - γ * s).trans (hY_ge_lin s hs)
  · have h_sub : ∀ δ ∈ Ioo 0 (a / 2), (a - δ) * s ≤ Y s := fun δ hδ ↦ by
      by_contra hlt; push Not at hlt
      have hY_star : a * sstar ≤ Y sstar := by
        have heq : ε - γ * sstar = a * sstar := by dsimp [sstar]; field_simp; ring
        exact heq ▸ hY_ge_lin sstar ⟨hsstar_pos.le, hgt.le.trans hs.2⟩
      let D : ℝ → ℝ := fun u ↦ (a - δ) * u - Y u
      have hD_cont : ContinuousOn D (Icc sstar s) :=
        ((continuousOn_const.mul continuousOn_id).sub hY_cont).mono
          (Icc_subset_Icc hsstar_pos.le hs.2)
      have hD_star : D sstar < 0 := by
        linarith [mul_lt_mul_of_pos_right (by linarith [hδ.1] : a - δ < a) hsstar_pos, hY_star]
      obtain ⟨s₁, hs₁, hD_s₁, hD_pos⟩ :=
        exists_last_nonpos hgt.le hD_cont hD_star.le (by linarith)
      have hs₁_gt : sstar < s₁ := lt_of_le_of_ne hs₁.1 fun heq ↦ by rw [← heq] at hD_s₁; linarith
      have hs₁_oo : s₁ ∈ Ioo 0 d := ⟨hsstar_pos.trans hs₁_gt, hs₁.2.trans_le hs.2⟩
      have hY_s₁ : Y s₁ = (a - δ) * s₁ := by linarith [hD_s₁]
      have h_ad_pos : 0 < a - δ := by linarith [hδ.2]
      have hm_le : m ≤ Y s₁ := by
        rw [hY_s₁]
        have h2 : a / 2 * sstar = m := by rw [hm_eq]; dsimp [sstar]; field_simp
        calc m = a / 2 * sstar := h2.symm
          _ ≤ (a - δ) * sstar := mul_le_mul_of_nonneg_right (by linarith [hδ.2]) hsstar_pos.le
          _ ≤ (a - δ) * s₁ := mul_le_mul_of_nonneg_left hs₁.1 h_ad_pos.le
      have hD_deriv_s₁ : HasDerivAt D ((a - δ) - (h s₁ / Y s₁ - γ)) s₁ := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (a - δ) * u) (a - δ) s₁ := by
          simpa using (hasDerivAt_id s₁).const_mul (a - δ)
        have h2 := hY_deriv s₁ hs₁_oo; rw [max_eq_left hm_le] at h2; exact h1.sub h2
      have hderiv_neg : (a - δ) - (h s₁ / Y s₁ - γ) < 0 := by
        have hc₀_le : c₀ / (a - δ) ≤ h s₁ / Y s₁ := by
          rw [hY_s₁, div_le_div_iff₀ h_ad_pos (mul_pos h_ad_pos hs₁_oo.1)]
          nlinarith [hh_lin s₁ (Ioo_subset_Icc_self hs₁_oo)]
        have ha_lt : a < c₀ / (a - δ) - γ := by
          rw [lt_sub_iff_add_lt, lt_div_iff₀ h_ad_pos]; nlinarith [ha_eq, hδ.1]
        linarith [hδ.1]
      have hslope_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (D (s₁ + t) - D s₁) < 0 := by
        simpa only [smul_eq_mul] using
          hD_deriv_s₁.tendsto_slope_zero_right.eventually (gt_mem_nhds hderiv_neg)
      have hmem_gt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (s - s₁) :=
        Ioo_mem_nhdsGT (sub_pos.mpr hs₁.2)
      obtain ⟨t, ht_oo, ht_neg⟩ := (hmem_gt.and hslope_ev).exists
      have hDs₁t : 0 < D (s₁ + t) := hD_pos (s₁ + t) ⟨by linarith [ht_oo.1], by linarith [ht_oo.2]⟩
      have hslope_pos : 0 < t⁻¹ * (D (s₁ + t) - D s₁) := by
        rw [hD_s₁, sub_zero]; exact mul_pos (inv_pos.mpr ht_oo.1) hDs₁t
      linarith
    have htend : Tendsto (fun δ : ℝ ↦ (a - δ) * s) (𝓝[>] 0) (𝓝 ((a - 0) * s)) :=
      (((continuous_const.sub continuous_id).mul continuous_const).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using le_of_tendsto htend (by
      filter_upwards [Ioo_mem_nhdsGT (half_pos ha_pos)] with δ hδ; exact h_sub δ hδ)

private lemma regularized_contractive_order {h Y₁ Y₂ : ℝ → ℝ} {d γ M m₁ m₂ ε₁ ε₂ : ℝ}
    (hd : 0 < d) (hM_nn : 0 ≤ M) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hε₁₂ : ε₁ < ε₂)
    (hh_nn : ∀ s ∈ Icc 0 d, 0 ≤ h s) (hh_le : ∀ s ∈ Icc 0 d, h s ≤ M)
    (hY₁_cont : ContinuousOn Y₁ (Icc 0 d)) (hY₂_cont : ContinuousOn Y₂ (Icc 0 d))
    (hY₁_zero : Y₁ 0 = ε₁) (hY₂_zero : Y₂ 0 = ε₂)
    (hY₁_ge : ∀ s ∈ Icc 0 d, m₁ ≤ Y₁ s) (hY₂_ge : ∀ s ∈ Icc 0 d, m₂ ≤ Y₂ s)
    (hY₁_ode : ∀ s ∈ Ioo 0 d, HasDerivAt Y₁ (h s / Y₁ s - γ) s)
    (hY₂_ode : ∀ s ∈ Ioo 0 d, HasDerivAt Y₂ (h s / Y₂ s - γ) s) :
    ∀ s ∈ Icc 0 d, 0 ≤ Y₂ s - Y₁ s ∧ Y₂ s - Y₁ s ≤ ε₂ - ε₁ := by
  let D : ℝ → ℝ := fun u ↦ Y₂ u - Y₁ u
  have hD_cont : ContinuousOn D (Icc 0 d) := hY₂_cont.sub hY₁_cont
  have hD_deriv : ∀ u ∈ Ioo 0 d, HasDerivAt D (-(h u * D u / (Y₁ u * Y₂ u))) u := fun u hu ↦ by
    have h1 : Y₁ u ≠ 0 := (hm₁.trans_le (hY₁_ge u (Ioo_subset_Icc_self hu))).ne'
    have h2 : Y₂ u ≠ 0 := (hm₂.trans_le (hY₂_ge u (Ioo_subset_Icc_self hu))).ne'
    convert (hY₂_ode u hu).sub (hY₁_ode u hu) using 1; dsimp [D]; field_simp; ring
  have hpos_diff : ∀ s ∈ Icc 0 d, 0 < D s := fun s hs ↦ by
    by_contra hle0; push Not at hle0
    have hD0 : 0 < D 0 := by simp [D, hY₁_zero, hY₂_zero]; linarith
    let S : Set ℝ := {u ∈ Icc 0 s | D u ≤ 0}
    have hS_ne : S.Nonempty := ⟨s, ⟨hs.1, le_rfl⟩, hle0⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1.1⟩
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ Icc 0 s :=
      ⟨le_csInf hS_ne fun _ hu ↦ hu.1.1, csInf_le hS_bdd ⟨⟨hs.1, le_rfl⟩, hle0⟩⟩
    have hS_closed : IsClosed S := by
      have : S = Icc 0 s ∩ (Icc 0 s ∩ D ⁻¹' Iic 0) := by ext u; simp [S]
      rw [this]
      exact isClosed_Icc.inter
        ((hD_cont.mono (Icc_subset_Icc_right hs.2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic)
    have hs₀_S : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 fun heq ↦ by
      have h0le : D 0 ≤ 0 := heq ▸ hs₀_S.2; linarith
    have hD_pos_lt : ∀ u ∈ Ico 0 s₀, 0 < D u := fun u hu ↦ by
      by_contra hle; push Not at hle
      exact not_le.mpr hu.2 (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hs₀_mem.2⟩, hle⟩)
    let L : ℝ := M / (m₁ * m₂)
    let W : ℝ → ℝ := fun u ↦ D u * exp (L * u)
    have hW_mono : MonotoneOn W (Icc 0 s₀) := monotoneOn_Icc_of_hasDerivAt_nonneg
      (f' := fun u ↦ (L - h u / (Y₁ u * Y₂ u)) * D u * exp (L * u))
      ((hD_cont.mono (Icc_subset_Icc_right (hs₀_mem.2.trans hs.2))).mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun u hu ↦ by
        have hdexp : HasDerivAt (fun t : ℝ ↦ exp (L * t)) (L * exp (L * u)) u := by
          simpa [mul_comm] using ((hasDerivAt_id u).const_mul L).exp
        convert (hD_deriv u ⟨hu.1, hu.2.trans_le (hs₀_mem.2.trans hs.2)⟩).mul hdexp using 1; ring)
      (fun u hu ↦ by
        have hu_d : u ∈ Icc 0 d := ⟨hu.1.le, hu.2.le.trans (hs₀_mem.2.trans hs.2)⟩
        have hfrac_le : h u / (Y₁ u * Y₂ u) ≤ L :=
          (div_le_div_of_nonneg_right (hh_le u hu_d)
            (mul_pos (hm₁.trans_le (hY₁_ge u hu_d)) (hm₂.trans_le (hY₂_ge u hu_d))).le).trans
            (div_le_div_of_nonneg_left hM_nn (mul_pos hm₁ hm₂)
              (mul_le_mul (hY₁_ge u hu_d) (hY₂_ge u hu_d) hm₂.le
                (hm₁.trans_le (hY₁_ge u hu_d)).le))
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hfrac_le)
          (hD_pos_lt u (Ioo_subset_Ico_self hu)).le) (exp_pos _).le)
    have hW0_le : W 0 ≤ W s₀ := hW_mono ⟨le_rfl, hs₀_pos.le⟩ ⟨hs₀_pos.le, le_rfl⟩ hs₀_pos.le
    have hW0_pos : 0 < W 0 := by simp [W, hD0]
    have hWs₀_nonpos : W s₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs₀_S.2 (exp_pos _).le
    linarith
  have hD_anti : AntitoneOn D (Icc 0 d) := antitoneOn_Icc_of_hasDerivAt_nonpos hD_cont hD_deriv
    fun u hu ↦ by
      have hu_d := Ioo_subset_Icc_self hu
      have hnn : 0 ≤ h u * D u / (Y₁ u * Y₂ u) :=
        div_nonneg (mul_nonneg (hh_nn u hu_d) (hpos_diff u hu_d).le)
          (mul_pos (hm₁.trans_le (hY₁_ge u hu_d)) (hm₂.trans_le (hY₂_ge u hu_d))).le
      linarith
  intro s hs
  refine ⟨(hpos_diff s hs).le, ?_⟩
  simpa [D, hY₁_zero, hY₂_zero] using hD_anti ⟨le_rfl, hd.le⟩ hs hs.1

private lemma exists_isSingularFluxSolOn {h : ℝ → ℝ} {d γ c₀ : ℝ}
    (hd : 0 < d) (hγ : 0 < γ) (hc₀ : 0 < c₀)
    (hh_cont : ContinuousOn h (Icc 0 d)) (hh_lin : ∀ s ∈ Icc 0 d, c₀ * s ≤ h s) :
    ∃ Y : ℝ → ℝ, IsSingularFluxSolOn h d γ Y := by
  have hh_nn : ∀ s ∈ Icc 0 d, 0 ≤ h s := fun s hs ↦ (mul_nonneg hc₀.le hs.1).trans (hh_lin s hs)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hh_cont.abs).bddAbove
  have hM_nn : 0 ≤ M := (abs_nonneg (h 0)).trans (hM ⟨0, ⟨le_rfl, hd.le⟩, rfl⟩)
  have h_abs_le : ∀ s ∈ Icc 0 d, |h s| ≤ M := fun s hs ↦ hM ⟨s, hs, rfl⟩
  let a : ℝ := (-γ + √(γ ^ 2 + 4 * c₀)) / 2
  have ha_pos : 0 < a := by
    have h1 : √(γ ^ 2) < √(γ ^ 2 + 4 * c₀) := sqrt_lt_sqrt (sq_nonneg γ) (by linarith)
    rw [sqrt_sq hγ.le] at h1; dsimp [a]; linarith
  have ha_eq : a ^ 2 + γ * a = c₀ := by
    have hsq : (√(γ ^ 2 + 4 * c₀)) ^ 2 = γ ^ 2 + 4 * c₀ := sq_sqrt (by positivity)
    dsimp [a]; nlinarith [hsq]
  let m : ℝ → ℝ := fun ε ↦ a * ε / (2 * (a + γ))
  have hm_pos : ∀ {ε}, 0 < ε → 0 < m ε := fun hε ↦ by dsimp [m]; positivity
  let F : ℝ → ℝ → ℝ → ℝ := fun ε s y ↦ h s / max y (m ε) - γ
  have hF_cont : ∀ {ε}, 0 < ε → ContinuousOn (uncurry (F ε)) (Icc 0 d ×ˢ univ) := fun {ε} hε ↦ by
    have hfst : MapsTo Prod.fst (Icc 0 d ×ˢ (univ : Set ℝ)) (Icc 0 d) := fun _ hp ↦ hp.1
    exact ((hh_cont.comp continuousOn_fst hfst).div
      (continuous_snd.max continuous_const).continuousOn
      fun _ _ ↦ ((hm_pos hε).trans_le (le_max_right _ _)).ne').sub continuousOn_const
  have hF_lip : ∀ {ε}, 0 < ε →
      ∀ s ∈ Icc 0 d, ∀ x y, ‖F ε s x - F ε s y‖ ≤ (M * (m ε)⁻¹ ^ 2) * ‖x - y‖ := by
    intro ε hε s hs x y
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show F ε s x - F ε s y = h s * ((max x (m ε))⁻¹ - (max y (m ε))⁻¹) by dsimp [F]; ring,
      abs_mul]
    calc |h s| * |(max x (m ε))⁻¹ - (max y (m ε))⁻¹|
        ≤ M * ((m ε)⁻¹ ^ 2 * |x - y|) :=
          mul_le_mul (h_abs_le s hs) (inv_max_lipschitz (hm_pos hε) x y) (abs_nonneg _) hM_nn
      _ = M * (m ε)⁻¹ ^ 2 * |x - y| := by ring
  let Yε : ℝ → ℝ → ℝ := fun ε ↦ ODE.nonautFlow (F ε) 0 d 0 ε
  have h0_mem : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have hYε_cont : ∀ {ε}, 0 < ε → ContinuousOn (Yε ε) (Icc 0 d) :=
    fun {ε} hε ↦ ODE.continuousOn_nonautFlow h0_mem (hF_cont hε) (hF_lip hε) ε
  have hYε_zero : ∀ ε, Yε ε 0 = ε := fun ε ↦ ODE.nonautFlow_init (F ε) h0_mem ε
  have hYε_deriv : ∀ {ε}, 0 < ε → ∀ s ∈ Ioo 0 d, HasDerivAt (Yε ε) (F ε s (Yε ε s)) s :=
    fun {ε} hε _ hs ↦ ODE.hasDerivAt_nonautFlow h0_mem (hF_cont hε) (hF_lip hε) ε hs
  have hYε_ge_lin : ∀ {ε}, 0 < ε → ∀ s ∈ Icc 0 d, ε - γ * s ≤ Yε ε s := fun {ε} hε s hs ↦ by
    let g : ℝ → ℝ := fun t ↦ Yε ε t - (ε - γ * t)
    have hg_mono : MonotoneOn g (Icc 0 d) := monotoneOn_Icc_of_hasDerivAt_nonneg
      ((hYε_cont hε).sub (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)))
      (fun t ht ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ ε - γ * u) (-γ) t := by
          simpa using ((hasDerivAt_id t).const_mul γ).const_sub ε
        convert (hYε_deriv hε t ht).sub hlin using 1; dsimp [F]; ring)
      (fun t ht ↦ div_nonneg (hh_nn t (Ioo_subset_Icc_self ht))
        ((hm_pos hε).trans_le (le_max_right _ _)).le)
    have h0le : g 0 ≤ g s := hg_mono h0_mem hs hs.1
    have hg0 : g 0 = 0 := by simp [g, hYε_zero]
    linarith
  have hYε_ge_a : ∀ {ε}, 0 < ε → ∀ s ∈ Icc 0 d, a * s ≤ Yε ε s := fun hε ↦
    regularized_lower_barrier hγ ha_pos hε ha_eq rfl hh_lin
      (hYε_cont hε) (hYε_deriv hε) (hYε_ge_lin hε)
  have hYε_ge_m : ∀ {ε}, 0 < ε → ∀ s ∈ Icc 0 d, m ε ≤ Yε ε s := fun {ε} hε s hs ↦ by
    have hcomb : (a + γ) * (2 * m ε) = a * ε := by dsimp [m]; field_simp
    have h2m : 2 * m ε ≤ Yε ε s := by
      nlinarith [mul_le_mul_of_nonneg_left (hYε_ge_lin hε s hs) ha_pos.le,
        mul_le_mul_of_nonneg_left (hYε_ge_a hε s hs) hγ.le]
    linarith [hm_pos hε]
  have hYε_ode : ∀ {ε}, 0 < ε → ∀ s ∈ Ioo 0 d, HasDerivAt (Yε ε) (h s / Yε ε s - γ) s := by
    intro ε hε s hs; have hd := hYε_deriv hε s hs; dsimp [F] at hd
    rwa [max_eq_left (hYε_ge_m hε s (Ioo_subset_Icc_self hs))] at hd
  have hYε_order : ∀ {ε₁ ε₂}, 0 < ε₁ → ε₁ < ε₂ → ∀ s ∈ Icc 0 d,
      0 ≤ Yε ε₂ s - Yε ε₁ s ∧ Yε ε₂ s - Yε ε₁ s ≤ ε₂ - ε₁ := fun hε₁ hε₁₂ ↦
    regularized_contractive_order hd hM_nn (hm_pos hε₁) (hm_pos (hε₁.trans hε₁₂)) hε₁₂
      hh_nn (fun s hs ↦ (le_abs_self _).trans (h_abs_le s hs))
      (hYε_cont hε₁) (hYε_cont (hε₁.trans hε₁₂)) (hYε_zero _) (hYε_zero _)
      (hYε_ge_m hε₁) (hYε_ge_m (hε₁.trans hε₁₂)) (hYε_ode hε₁) (hYε_ode (hε₁.trans hε₁₂))
  let seq : ℕ → ℝ → ℝ := fun n ↦ Yε (1 / ((n : ℝ) + 1))
  have hseq_eps : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun _ ↦ by positivity
  have hseq_anti : ∀ s ∈ Icc 0 d, Antitone (fun n : ℕ ↦ seq n s) := fun s hs i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hlt_eps : (1 : ℝ) / ((j : ℝ) + 1) < 1 / ((i : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hlt)
      linarith [(hYε_order (hseq_eps j) hlt_eps s hs).1]
  have hseq_bdd : ∀ s ∈ Icc 0 d, BddBelow (range fun n : ℕ ↦ seq n s) :=
    fun s hs ↦ ⟨a * s, by rintro _ ⟨n, rfl⟩; exact hYε_ge_a (hseq_eps n) s hs⟩
  let Y : ℝ → ℝ := fun s ↦ ⨅ n : ℕ, seq n s
  have hY_le_seq : ∀ n : ℕ, ∀ s ∈ Icc 0 d, Y s ≤ seq n s :=
    fun n s hs ↦ ciInf_le (hseq_bdd s hs) n
  have hY_ge_a : ∀ s ∈ Icc 0 d, a * s ≤ Y s := fun s hs ↦
    le_ciInf fun n ↦ hYε_ge_a (hseq_eps n) s hs
  have hseq_sub_Y : ∀ n : ℕ, ∀ s ∈ Icc 0 d, seq n s - Y s ≤ 1 / ((n : ℝ) + 1) := fun n s hs ↦ by
    have hbound : seq n s - 1 / ((n : ℝ) + 1) ≤ Y s := le_ciInf fun k ↦ by
      rcases le_or_gt k n with hkn | hnk
      · exact (sub_le_self _ (hseq_eps n).le).trans (hseq_anti s hs hkn)
      · have hlt_eps : (1 : ℝ) / ((k : ℝ) + 1) < 1 / ((n : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.succ_lt_succ hnk)
        linarith [(hYε_order (hseq_eps k) hlt_eps s hs).2, hseq_eps k]
    linarith
  have hY_unif : TendstoUniformlyOn seq Y atTop (Icc 0 d) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    filter_upwards [Filter.eventually_ge_atTop N] with n hn s hs
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hY_le_seq n s hs)), neg_sub]
    exact (hseq_sub_Y n s hs).trans_lt <|
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
  have hY_cont : ContinuousOn Y (Icc 0 d) :=
    hY_unif.continuousOn (Frequently.of_forall fun n ↦ hYε_cont (hseq_eps n))
  have hY_zero : Y 0 = 0 := le_antisymm
    (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ by
      simpa [seq, hYε_zero] using hY_le_seq n 0 h0_mem)
    (by simpa using hY_ge_a 0 h0_mem)
  have hY_pos : ∀ s ∈ Ioc 0 d, 0 < Y s := fun s hs ↦
    (mul_pos ha_pos hs.1).trans_le (hY_ge_a s (Ioc_subset_Icc_self hs))
  refine ⟨Y, hY_cont, hY_zero, hY_pos, fun s hs ↦ ?_⟩
  let s₁ : ℝ := s / 2; let s₂ : ℝ := (s + d) / 2
  have hs₁_pos : 0 < s₁ := half_pos hs.1
  have hs₁_lt_s : s₁ < s := half_lt_self hs.1
  have hs_lt_s₂ : s < s₂ := by dsimp [s₂]; linarith [hs.2]
  have hs₂_lt_d : s₂ < d := by dsimp [s₂]; linarith [hs.2]
  have hsub : Icc s₁ s₂ ⊆ Icc 0 d := Icc_subset_Icc hs₁_pos.le hs₂_lt_d.le
  have hg_cont : ContinuousOn (fun u ↦ h u / Y u - γ) (Icc s₁ s₂) :=
    ((hh_cont.mono hsub).div (hY_cont.mono hsub) fun u hu ↦
      (hY_pos u ⟨hs₁_pos.trans_le hu.1, hu.2.trans hs₂_lt_d.le⟩).ne').sub continuousOn_const
  have hY_int_eq : ∀ t ∈ Icc s₁ s₂, Y t = Y s₁ + ∫ u in s₁..t, (h u / Y u - γ) := fun t ht ↦ by
    have hsub_t : Icc s₁ t ⊆ Icc 0 d := Icc_subset_Icc hs₁_pos.le (ht.2.trans hs₂_lt_d.le)
    have hfn_cont : ∀ n, ContinuousOn (fun u ↦ h u / seq n u - γ) (Icc s₁ t) := fun n ↦
      ((hh_cont.mono hsub_t).div ((hYε_cont (hseq_eps n)).mono hsub_t) fun u hu ↦
        ((mul_pos ha_pos (hs₁_pos.trans_le hu.1)).trans_le
          (hYε_ge_a (hseq_eps n) u (hsub_t hu))).ne').sub continuousOn_const
    have hseq_int : ∀ n, seq n t = seq n s₁ + ∫ u in s₁..t, (h u / seq n u - γ) := fun n ↦ by
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        ((hYε_cont (hseq_eps n)).mono hsub_t)
        (fun u hu ↦ hYε_ode (hseq_eps n) u
          ⟨hs₁_pos.trans hu.1, hu.2.trans_le (ht.2.trans hs₂_lt_d.le)⟩)
        ((hfn_cont n).intervalIntegrable_of_Icc ht.1)]
    have h_unif_int : TendstoUniformlyOn (fun n u ↦ h u / seq n u - γ)
        (fun u ↦ h u / Y u - γ) atTop (Icc s₁ t) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
      have hlower : 0 < a * s₁ := mul_pos ha_pos hs₁_pos
      have hC : 0 < M / (a * s₁) ^ 2 + 1 := by positivity
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ hC)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn u hu
      have hu_d : u ∈ Icc 0 d := hsub_t hu
      have hYu : a * s₁ ≤ Y u := (mul_le_mul_of_nonneg_left hu.1 ha_pos.le).trans (hY_ge_a u hu_d)
      have hseq_u : a * s₁ ≤ seq n u := hYu.trans (hY_le_seq n u hu_d)
      have hYu_pos : 0 < Y u := hlower.trans_le hYu
      have hseq_u_pos : 0 < seq n u := hlower.trans_le hseq_u
      have hdiff_eq : (h u / Y u - γ) - (h u / seq n u - γ) =
          h u * (seq n u - Y u) / (Y u * seq n u) := by
        have h1ne : Y u ≠ 0 := hYu_pos.ne'; have h2ne : seq n u ≠ 0 := hseq_u_pos.ne'
        field_simp; ring
      rw [Real.dist_eq, hdiff_eq, abs_div, abs_mul, abs_of_pos (mul_pos hYu_pos hseq_u_pos),
        abs_of_nonneg (sub_nonneg.mpr (hY_le_seq n u hu_d))]
      have hstep1 : |h u| * (seq n u - Y u) / (Y u * seq n u) ≤
          M * (1 / ((n : ℝ) + 1)) / (a * s₁) ^ 2 :=
        (div_le_div_of_nonneg_right
          (mul_le_mul (h_abs_le u hu_d) (hseq_sub_Y n u hu_d)
            (sub_nonneg.mpr (hY_le_seq n u hu_d)) hM_nn)
          (mul_pos hYu_pos hseq_u_pos).le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hM_nn (hseq_eps n).le)
            (sq_pos_of_pos hlower) (by rw [sq]; exact mul_le_mul hYu hseq_u hlower.le hYu_pos.le))
      have hstep2 : 1 / ((n : ℝ) + 1) < δ / (M / (a * s₁) ^ 2 + 1) :=
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
      have hstep3 : M * (1 / ((n : ℝ) + 1)) / (a * s₁) ^ 2 ≤
          (M / (a * s₁) ^ 2 + 1) * (1 / ((n : ℝ) + 1)) := by
        rw [show M * (1 / ((n : ℝ) + 1)) / (a * s₁) ^ 2 =
          (M / (a * s₁) ^ 2) * (1 / ((n : ℝ) + 1)) by ring]
        nlinarith [hseq_eps n]
      have hstep4 : (M / (a * s₁) ^ 2 + 1) * (1 / ((n : ℝ) + 1)) < δ := by
        have := mul_lt_mul_of_pos_left hstep2 hC; rwa [mul_div_cancel₀ _ hC.ne'] at this
      linarith
    have hRHS2 := tendsto_intervalIntegral_of_tendstoUniformlyOn ht.1 h_unif_int
      (fun n ↦ (hfn_cont n).intervalIntegrable_of_Icc ht.1)
      ((hg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    exact tendsto_nhds_unique (hY_unif.tendsto_at (hsub ht))
      (((hY_unif.tendsto_at (hsub ⟨le_rfl, hs₁_lt_s.le.trans hs_lt_s₂.le⟩)).add hRHS2).congr
        fun n ↦ (hseq_int n).symm)
  have hs_mem : s ∈ Ioo s₁ s₂ := ⟨hs₁_lt_s, hs_lt_s₂⟩
  have hprim : HasDerivAt (fun t ↦ Y s₁ + ∫ u in s₁..t, (h u / Y u - γ)) (h s / Y s - γ) s :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (Icc_subset_Icc_right hs_lt_s₂.le)).intervalIntegrable_of_Icc hs₁_lt_s.le)
      ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs_mem)
      (hg_cont.continuousAt (Icc_mem_nhds hs_mem.1 hs_mem.2))).const_add (Y s₁)
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hs_mem.1 hs_mem.2] with t ht; exact hY_int_eq t ht

/-- **Existence on `[0, b)`**: under continuity of `h` on `[0, b]`, positivity on `(0, b)`, and a
local linear lower bound on every `[0, d] ⊂ [0, b)`, there exists a positive solution `Y` of
`Y'(s) = h(s) / Y(s) - γ` with `Y(0) = 0` on `[0, b)`. -/
theorem exists_isSingularFluxSol {h : ℝ → ℝ} {b γ : ℝ}
    (hb : 0 < b) (hγ : 0 < γ)
    (hh_cont : ContinuousOn h (Icc 0 b))
    (hh_pos : ∀ s ∈ Ioo 0 b, 0 < h s)
    (hh_lin : ∀ d ∈ Ioo 0 b, ∃ c₀ > 0, ∀ s ∈ Icc 0 d, c₀ * s ≤ h s) :
    ∃ Y : ℝ → ℝ, IsSingularFluxSol h b γ Y := by
  have h_ex_on : ∀ d ∈ Ioo 0 b, ∃ Yd : ℝ → ℝ, IsSingularFluxSolOn h d γ Yd := fun d hd ↦ by
    obtain ⟨c₀, hc₀, hlin⟩ := hh_lin d hd
    exact exists_isSingularFluxSolOn hd.1 hγ hc₀ (hh_cont.mono (Icc_subset_Icc_right hd.2.le)) hlin
  let dn : ℕ → ℝ := fun n ↦ b * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hdn_mem : ∀ n : ℕ, dn n ∈ Ioo 0 b := fun n ↦
    ⟨by dsimp [dn]; positivity, by dsimp [dn]; rw [div_lt_iff₀ (by positivity)]; nlinarith⟩
  have hdn_mono : Monotone dn := fun m n hmn ↦ by
    dsimp [dn]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    nlinarith
  have h_exhaust : ∀ s ∈ Ico 0 b, ∃ n : ℕ, s < dn n := fun s hs ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (b / (b - s))
    refine ⟨n, ?_⟩
    dsimp [dn]; rw [lt_div_iff₀ (by positivity)]
    have hlt : b < (n : ℝ) * (b - s) := (div_lt_iff₀ (sub_pos.mpr hs.2)).mp hn
    nlinarith [hs.2]
  choose Yn hYn using fun n ↦ h_ex_on (dn n) (hdn_mem n)
  have hYn_agree : ∀ m n : ℕ, m ≤ n → EqOn (Yn m) (Yn n) (Icc 0 (dn m)) := fun m n hmn ↦
    eqOn_of_isSingularFluxSolOn (fun s hs ↦ hh_pos s ⟨hs.1, hs.2.trans (hdn_mem m).2⟩) (hYn m)
      ⟨(hYn n).1.mono (Icc_subset_Icc_right (hdn_mono hmn)), (hYn n).2.1,
        fun s hs ↦ (hYn n).2.2.1 s ⟨hs.1, hs.2.trans (hdn_mono hmn)⟩,
        fun s hs ↦ (hYn n).2.2.2 s ⟨hs.1, hs.2.trans_le (hdn_mono hmn)⟩⟩
  classical
  let Y : ℝ → ℝ := fun s ↦
    if hs : s ∈ Ico 0 b then Yn (Classical.choose (h_exhaust s hs)) s else 0
  have hY_eq_Yn : ∀ n : ℕ, EqOn Y (Yn n) (Icc 0 (dn n)) := fun n s hs ↦ by
    have hs_co : s ∈ Ico 0 b := ⟨hs.1, hs.2.trans_lt (hdn_mem n).2⟩
    simp only [Y, dite_eq_left hs_co]
    let k := Classical.choose (h_exhaust s hs_co)
    have hk : s < dn k := Classical.choose_spec (h_exhaust s hs_co)
    rcases le_total k n with hkn | hnk
    · exact hYn_agree k n hkn ⟨hs.1, hk.le⟩
    · exact (hYn_agree n k hnk hs).symm
  refine ⟨Y, ?_, ?_, ?_, ?_⟩
  · intro s hs; obtain ⟨n, hn⟩ := h_exhaust s hs
    have hmem : Ico 0 (dn n) ∈ 𝓝[Ico 0 b] s :=
      mem_nhdsWithin.mpr ⟨Iio (dn n), isOpen_Iio, hn, fun t ⟨ht1, ht2⟩ ↦ ⟨ht2.1, ht1⟩⟩
    refine ((((hYn n).1 s ⟨hs.1, hn.le⟩).mono Ico_subset_Icc_self).mono_of_mem_nhdsWithin
      hmem).congr_of_eventuallyEq ?_ (hY_eq_Yn n ⟨hs.1, hn.le⟩)
    filter_upwards [hmem] with t ht; exact hY_eq_Yn n ⟨ht.1, ht.2.le⟩
  · rw [hY_eq_Yn 0 ⟨le_rfl, (hdn_mem 0).1.le⟩, (hYn 0).2.1]
  · intro s hs; obtain ⟨n, hn⟩ := h_exhaust s (Ioo_subset_Ico_self hs)
    rw [hY_eq_Yn n ⟨hs.1.le, hn.le⟩]; exact (hYn n).2.2.1 s ⟨hs.1, hn.le⟩
  · intro s hs; obtain ⟨n, hn⟩ := h_exhaust s (Ioo_subset_Ico_self hs)
    have hdn_oo : s ∈ Ioo 0 (dn n) := ⟨hs.1, hn⟩
    have hd := (hYn n).2.2.2 s hdn_oo
    rw [← hY_eq_Yn n ⟨hs.1.le, hn.le⟩] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hdn_oo.1 hdn_oo.2] with t ht; exact hY_eq_Yn n ht

/-! ### 3. Canonical Selector `singularFluxSol` and API -/

/-- **Canonical singular flux solution** on `[0, b)`: selects the unique solution of
`IsSingularFluxSol h b γ Y` when one exists, and defaults to `fun _ ↦ 0` otherwise. -/
noncomputable def singularFluxSol (h : ℝ → ℝ) (b γ : ℝ) : ℝ → ℝ :=
  @dite _ (∃ Y : ℝ → ℝ, IsSingularFluxSol h b γ Y)
    (Classical.propDecidable _) (fun hex ↦ Classical.choose hex) (fun _ _ ↦ 0)

/-- Defining equality for `singularFluxSol`. -/
theorem singularFluxSol_def (h : ℝ → ℝ) (b γ : ℝ) :
    singularFluxSol h b γ =
      @dite _ (∃ Y : ℝ → ℝ, IsSingularFluxSol h b γ Y)
        (Classical.propDecidable _) (fun hex ↦ Classical.choose hex) (fun _ _ ↦ 0) := by rfl

/-- Specification theorem for `singularFluxSol`. -/
theorem singularFluxSol_spec {h : ℝ → ℝ} {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hh_cont : ContinuousOn h (Icc 0 b))
    (hh_pos : ∀ s ∈ Ioo 0 b, 0 < h s)
    (hh_lin : ∀ d ∈ Ioo 0 b, ∃ c₀ > 0, ∀ s ∈ Icc 0 d, c₀ * s ≤ h s) :
    IsSingularFluxSol h b γ (singularFluxSol h b γ) := by
  have hex := exists_isSingularFluxSol hb hγ hh_cont hh_pos hh_lin
  rw [singularFluxSol_def, dite_eq_left hex]; exact Classical.choose_spec hex

/-- Any solution of `IsSingularFluxSol h b γ Y` coincides with `singularFluxSol h b γ`
on `[0, b)`. -/
theorem singularFluxSol_unique {h : ℝ → ℝ} {b γ : ℝ} {Y : ℝ → ℝ}
    (hh_pos : ∀ s ∈ Ioo 0 b, 0 < h s) (hY : IsSingularFluxSol h b γ Y) :
    EqOn Y (singularFluxSol h b γ) (Ico 0 b) := by
  have hex : ∃ Z : ℝ → ℝ, IsSingularFluxSol h b γ Z := ⟨Y, hY⟩
  rw [singularFluxSol_def, dite_eq_left hex]
  exact eqOn_of_isSingularFluxSol hh_pos hY (Classical.choose_spec hex)

/-- Initial value `singularFluxSol h b γ 0 = 0` unconditionally. -/
@[simp, grind =]
theorem singularFluxSol_zero (h : ℝ → ℝ) (b γ : ℝ) : singularFluxSol h b γ 0 = 0 := by
  rw [singularFluxSol_def]
  by_cases hex : ∃ Y : ℝ → ℝ, IsSingularFluxSol h b γ Y
  · rw [dite_eq_left hex]; exact (Classical.choose_spec hex).2.1
  · rw [dite_eq_right hex]

/-- Strict positivity of `singularFluxSol h b γ` on `(0, b)`. -/
theorem singularFluxSol_pos {h : ℝ → ℝ} {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hh_cont : ContinuousOn h (Icc 0 b)) (hh_pos : ∀ s ∈ Ioo 0 b, 0 < h s)
    (hh_lin : ∀ d ∈ Ioo 0 b, ∃ c₀ > 0, ∀ s ∈ Icc 0 d, c₀ * s ≤ h s) {s : ℝ} (hs : s ∈ Ioo 0 b) :
    0 < singularFluxSol h b γ s :=
  (singularFluxSol_spec hb hγ hh_cont hh_pos hh_lin).2.2.1 s hs

/-- Continuity of `singularFluxSol h b γ` on `[0, b)`. -/
theorem singularFluxSol_continuousOn {h : ℝ → ℝ} {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hh_cont : ContinuousOn h (Icc 0 b)) (hh_pos : ∀ s ∈ Ioo 0 b, 0 < h s)
    (hh_lin : ∀ d ∈ Ioo 0 b, ∃ c₀ > 0, ∀ s ∈ Icc 0 d, c₀ * s ≤ h s) :
    ContinuousOn (singularFluxSol h b γ) (Ico 0 b) :=
  (singularFluxSol_spec hb hγ hh_cont hh_pos hh_lin).1

/-- Interior derivative of `singularFluxSol h b γ` on `(0, b)`. -/
theorem singularFluxSol_hasDerivAt {h : ℝ → ℝ} {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hh_cont : ContinuousOn h (Icc 0 b)) (hh_pos : ∀ s ∈ Ioo 0 b, 0 < h s)
    (hh_lin : ∀ d ∈ Ioo 0 b, ∃ c₀ > 0, ∀ s ∈ Icc 0 d, c₀ * s ≤ h s) {s : ℝ} (hs : s ∈ Ioo 0 b) :
    HasDerivAt (singularFluxSol h b γ) (h s / singularFluxSol h b γ s - γ) s :=
  (singularFluxSol_spec hb hγ hh_cont hh_pos hh_lin).2.2.2 s hs

/-- Strict parameter antitone monotonicity of `singularFluxSol h b`. -/
theorem singularFluxSol_strictAnti_param {h : ℝ → ℝ} {b γ₁ γ₂ : ℝ} (hb : 0 < b) (hγ₁ : 0 < γ₁)
    (hγ : γ₁ < γ₂) (hh_cont : ContinuousOn h (Icc 0 b))
    (hh_pos : ∀ s ∈ Ioo 0 b, 0 < h s)
    (hh_lin : ∀ d ∈ Ioo 0 b, ∃ c₀ > 0, ∀ s ∈ Icc 0 d, c₀ * s ≤ h s) {s : ℝ} (hs : s ∈ Ioo 0 b) :
    singularFluxSol h b γ₂ s < singularFluxSol h b γ₁ s :=
  isSingularFluxSol_strictAnti_param hγ hh_pos
    (singularFluxSol_spec hb hγ₁ hh_cont hh_pos hh_lin)
    (singularFluxSol_spec hb (hγ₁.trans hγ) hh_cont hh_pos hh_lin) hs

/-- Global parameter Lipschitz bound for `singularFluxSol h b`. -/
theorem singularFluxSol_sub_lt_param {h : ℝ → ℝ} {b γ₁ γ₂ : ℝ} (hb : 0 < b) (hγ₁ : 0 < γ₁)
    (hγ : γ₁ < γ₂) (hh_cont : ContinuousOn h (Icc 0 b))
    (hh_pos : ∀ s ∈ Ioo 0 b, 0 < h s)
    (hh_lin : ∀ d ∈ Ioo 0 b, ∃ c₀ > 0, ∀ s ∈ Icc 0 d, c₀ * s ≤ h s) {s : ℝ} (hs : s ∈ Ioo 0 b) :
    singularFluxSol h b γ₁ s - singularFluxSol h b γ₂ s < (γ₂ - γ₁) * s :=
  isSingularFluxSol_sub_lt_param hγ hh_pos
    (singularFluxSol_spec hb hγ₁ hh_cont hh_pos hh_lin)
    (singularFluxSol_spec hb (hγ₁.trans hγ) hh_cont hh_pos hh_lin) hs

/-- Energy balance for `singularFluxSol h b γ`. -/
theorem singularFluxSol_energy {h : ℝ → ℝ} {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hh_cont : ContinuousOn h (Icc 0 b)) (hh_pos : ∀ s ∈ Ioo 0 b, 0 < h s)
    (hh_lin : ∀ d ∈ Ioo 0 b, ∃ c₀ > 0, ∀ s ∈ Icc 0 d, c₀ * s ≤ h s) {s : ℝ} (hs : s ∈ Ico 0 b) :
    (1 / 2 : ℝ) * (singularFluxSol h b γ s) ^ 2 +
        γ * ∫ t in (0 : ℝ)..s, singularFluxSol h b γ t = ∫ t in (0 : ℝ)..s, h t :=
  isSingularFluxSol_energy hh_cont (singularFluxSol_spec hb hγ hh_cont hh_pos hh_lin) hs

/-- Linear upper bound for `singularFluxSol h b γ`. -/
theorem singularFluxSol_le_linear {h : ℝ → ℝ} {b γ C₁ : ℝ} (hb : 0 < b) (hγ : 0 < γ) (hC₁ : 0 ≤ C₁)
    (hh_cont : ContinuousOn h (Icc 0 b)) (hh_pos : ∀ s ∈ Ioo 0 b, 0 < h s)
    (hh_lin : ∀ d ∈ Ioo 0 b, ∃ c₀ > 0, ∀ s ∈ Icc 0 d, c₀ * s ≤ h s)
    (hh_le : ∀ t ∈ Icc 0 b, h t ≤ C₁ * t) {s : ℝ} (hs : s ∈ Ico 0 b) :
    singularFluxSol h b γ s ≤ √C₁ * s :=
  isSingularFluxSol_le_linear hγ.le hC₁ hh_cont hh_le
    (singularFluxSol_spec hb hγ hh_cont hh_pos hh_lin) hs


end Papers.arxiv_2412_08535
