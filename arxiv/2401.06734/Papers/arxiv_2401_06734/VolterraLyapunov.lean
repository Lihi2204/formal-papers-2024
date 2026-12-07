module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuvojit Mondal and Nandadulal Bairagi,
"On the stability of fractional order Leslie-Gower type model with non-monotone functional
response of intermediate predator", arXiv:2401.06734 (v2), https://arxiv.org/abs/2401.06734.
Original paper copyright (c) 2024 Shuvojit Mondal and Nandadulal Bairagi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/


public import Papers.arxiv_2401_06734.Equilibria

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Volterra–Goh Lyapunov Function, Sublevel Compactness, and Derivative Pairing

Formalizes Lemma 6, the Volterra–Goh Lyapunov functions $V_w$ and $V$ with
compactness and quadratic lower bounds on sublevel sets, the exact algebraic derivative pairing
identity, the repaired box dissipation bounds, and the universal
non-dissipativity theorem showing that `P.volterraLyapunovPairing` cannot remain nonpositive on
any open neighborhood of an interior equilibrium (`arXiv:2401.06734v2`, Section 3).

## Main declarations

- **Lemma 6**: `paper_lemma6_volterra_lyapunov`,
  `paper_lemma6_volterra_lyapunov_le`, `paper_lemma6_volterra_lyapunov_of_contDiffOn`.
- **Volterra–Goh Lyapunov functions**: `volterraLogTerm`, `volterraLogTerm_def`,
  `volterraLyapunovW`, `volterraLyapunovW_self_eq_zero`, `volterraLyapunovW_nonneg`,
  `volterraLyapunovW_eq_zero_iff`, `isCompact_sublevel_volterraLyapunovW`,
  `exists_sublevel_subset_ball_and_quad_lower_volterraLyapunovW`, `Params.volterraLyapunov`,
  `Params.volterraLyapunov_eq_sum`, `continuousAt_volterraLyapunov`, and `Params.IsPositive.*`.
- **Derivative pairings, repaired bounds, and non-dissipativity**: `volterraLyapunovPairingW`,
  `Params.volterraLyapunovPairing`,
  `Params.IsPositive.volterraLyapunovPairing_eq_of_isInteriorEq`, `Params.lyapCoeffX`,
  `Params.lyapCrossYZMax`, `Params.lyapCoeffYBox`, `Params.lyapCoeffZBox`,
  `Params.GlobalStabilityCondPaper`, `Params.GlobalStabilityCondBox`,
  `Params.IsPositive.volterraLyapunovPairing_le_on_box`,
  `Params.IsPositive.lyapCoeffYBox_pos_of_isInteriorEq`,
  `Params.IsPositive.not_volterraLyapunovPairing_nonpos_on_nhds_of_isInteriorEq`.

## Source correspondence & errata

- Source: `Paper_6_Arxiv_January_24.tex` (`arXiv:2401.06734v2`,
  Section 3, lines 525–596).
- Errata resolved:
  (1) Cross-term denominator in line 572 cancels $({x^*}^2 + a)$ rather than $(x^2 + a)$,
  yielding $-\frac{s x x^*}{a (x^2 + a)} (x - x^*)(y - y^*)$; (2) `\label{cond_2}` substitutes the
  impossible trapping condition `\label{cond_1}` (`not_trapping_cond_of_isInteriorEq`), omits
  the absolute value in the $(y - y^*)(z - z^*)$ cross-term, and retains a strictly positive
  $(y - y^*)^2$ coefficient and zero $(z - z^*)^2$ coefficient—making $C_y^{\mathrm{abs}}(B_z),
  C_z^{\mathrm{abs}}(B_z) > 0$ universally (`lyapCoeffYBox_pos_of_isInteriorEq`) and causing
  `P.volterraLyapunovPairing` to take positive values on every neighborhood of $E^*$
  (`not_volterraLyapunovPairing_nonpos_on_nhds_of_isInteriorEq`).
-/

public section

open Filter MeasureTheory PaperLib PaperLib.MeasureTheory Set
open scoped ContDiff ENNReal Real Topology

namespace Papers.arxiv_2401_06734

/-! ### 1. Lemma 6: Volterra–Lyapunov Caputo Inequality -/

/-- **Paper Lemma 6 (`\label{Global}`, $L^1$-derivative form)**: for $0 < m \le 1$,
$t \in (t_0, T)$, $x^* > 0$, and positive continuous $x \in C^1((t_0, T))$ with $x' \in L^1$,
$({}^C_{t_0} D^m (s \mapsto x(s) - x^* - x^* \log(x(s) / x^*)))(t) \le
(1 - x^* / x(t)) ({}^C_{t_0} D^m x)(t)$. -/
theorem paper_lemma6_volterra_lyapunov {m t₀ T t xstar : ℝ} {x : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioo t₀ T) (hxstar : 0 < xstar)
    (hx_cont : ContinuousOn x (Icc t₀ T)) (hx_pos : ∀ s ∈ Icc t₀ T, 0 < x s)
    (hx_cd : ContDiffOn ℝ 1 x (Ioo t₀ T)) (hxd_int : IntegrableOn (deriv x) (Ioo t₀ T)) :
    (∃ x' v' : ℝ, HasCaputoDerivAt m t₀ x x' t ∧
        HasCaputoDerivAt m t₀ (fun s ↦ x s - xstar - xstar * Real.log (x s / xstar)) v' t) ∧
      caputoRegularizedDeriv m t₀ (fun s ↦ x s - xstar - xstar * Real.log (x s / xstar)) t ≤
        (1 - xstar / x t) * caputoRegularizedDeriv m t₀ x t := by
  have ht₀T : t₀ < T := ht.1.trans ht.2
  have hxt_pos : 0 < x t := hx_pos t (Ioo_subset_Icc_self ht)
  let v : ℝ → ℝ := fun s ↦ x s - xstar - xstar * Real.log (x s / xstar)
  let v' : ℝ → ℝ := fun s ↦ (1 - xstar / x s) * deriv x s
  have hx_deriv : ∀ s ∈ Ioo t₀ T, HasDerivAt x (deriv x s) s := fun s hs ↦
    ((hx_cd.contDiffAt (Ioo_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero).hasDerivAt
  have hxd_cont : ContinuousOn (deriv x) (Ioo t₀ T) :=
    (hx_cd.continuousOn_derivWithin isOpen_Ioo.uniqueDiffOn le_rfl).congr fun s hs ↦
      (derivWithin_of_isOpen isOpen_Ioo hs).symm
  have hxd_contAt : ContinuousAt (deriv x) t := hxd_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2)
  have hv_cont : ContinuousOn v (Icc t₀ T) := by
    refine (hx_cont.sub continuousOn_const).sub (continuousOn_const.mul ?_)
    exact (hx_cont.div_const xstar).log fun s hs ↦ (div_pos (hx_pos s hs) hxstar).ne'
  have hv_deriv : ∀ s ∈ Ioo t₀ T, HasDerivAt v (v' s) s := fun s hs ↦ by
    have hxs : 0 < x s := hx_pos s (Ioo_subset_Icc_self hs)
    have hdx := hx_deriv s hs
    have hlog := (hdx.div_const xstar).log (div_pos hxs hxstar).ne'
    refine ((hdx.sub_const xstar).sub (hlog.const_mul xstar)).congr_deriv ?_
    dsimp only [v']; field_simp [hxstar.ne', hxs.ne']
  obtain ⟨u_min, hu_min_mem, hu_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht₀T.le) hx_cont
  have humin_pos : 0 < x u_min := hx_pos u_min hu_min_mem
  have hv'_cont : ContinuousOn v' (Ioo t₀ T) := by
    refine (continuousOn_const.sub (continuousOn_const.div (hx_cont.mono Ioo_subset_Icc_self)
      fun s hs ↦ (hx_pos s (Ioo_subset_Icc_self hs)).ne')).mul hxd_cont
  have hv'_int : IntegrableOn v' (Ioo t₀ T) := by
    have hbd : ∀ᵐ s ∂volume.restrict (Ioo t₀ T),
        ‖(1 - xstar / x s : ℝ)‖ ≤ 1 + xstar / x u_min := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hxs : 0 < x s := hx_pos s (Ioo_subset_Icc_self hs)
      have hle : x u_min ≤ x s := hu_min (Ioo_subset_Icc_self hs)
      have hdiv : xstar / x s ≤ xstar / x u_min := div_le_div_of_nonneg_left hxstar.le humin_pos hle
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [div_nonneg hxstar.le hxs.le]
    have hmeas : AEStronglyMeasurable (fun s ↦ (1 - xstar / x s : ℝ))
        (volume.restrict (Ioo t₀ T)) :=
      (continuousOn_const.sub (continuousOn_const.div (hx_cont.mono Ioo_subset_Icc_self)
        fun s hs ↦ (hx_pos s (Ioo_subset_Icc_self hs)).ne')).aestronglyMeasurable measurableSet_Ioo
    exact hxd_int.bdd_mul hmeas hbd
  have hx_cap := hasCaputoDerivAt_of_continuousOn_integrableOn_deriv hm1 ht hx_cont hx_deriv
    hxd_int hxd_contAt
  have hv_cap := hasCaputoDerivAt_of_continuousOn_integrableOn_deriv hm1 ht hv_cont hv_deriv
    hv'_int (hv'_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2))
  refine ⟨⟨_, _, hx_cap, hv_cap⟩, ?_⟩
  rw [hx_cap.caputoRegularizedDeriv, hv_cap.caputoRegularizedDeriv]
  rcases hm1.eq_or_lt with rfl | hm_lt
  · simp only [↓reduceIte, v']; exact le_rfl
  · simp only [hm_lt.ne, ↓reduceIte]
    have h1m : 0 < 1 - m := sub_pos.mpr hm_lt
    have hG : 0 < Real.Gamma (1 - m) := Real.Gamma_pos_of_pos h1m
    let g : ℝ → ℝ := fun s ↦ x s - x t - x t * Real.log (x s / x t)
    let g' : ℝ → ℝ := fun s ↦ (1 - x t / x s) * deriv x s
    have hg_nn : ∀ s ∈ Icc t₀ T, 0 ≤ g s := fun s hs ↦ by
      dsimp only [g]
      have hlog := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (hx_pos s hs) hxt_pos)) hxt_pos.le
      have hmul : x t * (x s / x t - 1) = x s - x t := by field_simp [hxt_pos.ne']
      linarith
    have hg_t : g t = 0 := by dsimp only [g]; simp [div_self hxt_pos.ne']
    have hg_cont : ContinuousOn g (Icc t₀ T) :=
      (hx_cont.sub continuousOn_const).sub
        (continuousOn_const.mul ((hx_cont.div_const (x t)).log
          fun s hs ↦ (div_pos (hx_pos s hs) hxt_pos).ne'))
    have hg_deriv : ∀ s ∈ Ioo t₀ T, HasDerivAt g (g' s) s := fun s hs ↦ by
      have hxs : 0 < x s := hx_pos s (Ioo_subset_Icc_self hs)
      have hdx := hx_deriv s hs
      have hlog := (hdx.div_const (x t)).log (div_pos hxs hxt_pos).ne'
      refine ((hdx.sub_const (x t)).sub (hlog.const_mul (x t))).congr_deriv ?_
      dsimp only [g']; field_simp [hxt_pos.ne', hxs.ne']
    have hg'_t : g' t = 0 := by dsimp only [g']; simp [div_self hxt_pos.ne']
    have hg'_cont : ContinuousOn g' (Ioo t₀ T) :=
      (continuousOn_const.sub (continuousOn_const.div (hx_cont.mono Ioo_subset_Icc_self)
        fun s hs ↦ (hx_pos s (Ioo_subset_Icc_self hs)).ne')).mul hxd_cont
    have hg'_int : IntegrableOn g' (Ioo t₀ T) := by
      have hbd : ∀ᵐ s ∂volume.restrict (Ioo t₀ T),
          ‖(1 - x t / x s : ℝ)‖ ≤ 1 + x t / x u_min := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hxs : 0 < x s := hx_pos s (Ioo_subset_Icc_self hs)
        have hdiv : x t / x s ≤ x t / x u_min :=
          div_le_div_of_nonneg_left hxt_pos.le humin_pos (hu_min (Ioo_subset_Icc_self hs))
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [div_nonneg hxt_pos.le hxs.le]
      have hmeas : AEStronglyMeasurable (fun s ↦ (1 - x t / x s : ℝ))
          (volume.restrict (Ioo t₀ T)) :=
        (continuousOn_const.sub (continuousOn_const.div (hx_cont.mono Ioo_subset_Icc_self)
          fun s hs ↦ (hx_pos s (Ioo_subset_Icc_self hs)).ne')).aestronglyMeasurable
          measurableSet_Ioo
      exact hxd_int.bdd_mul hmeas hbd
    have hrl_x := riemannLiouvilleIntegrable_of_integrableOn_continuousAt h1m ht hxd_int hxd_contAt
    have hrl_v := riemannLiouvilleIntegrable_of_integrableOn_continuousAt h1m ht hv'_int
      (hv'_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2))
    have hrl_g := riemannLiouvilleIntegrable_of_integrableOn_continuousAt h1m ht hg'_int
      (hg'_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2))
    have hdiff_eq : riemannLiouvilleIntegral (1 - m) t₀ v' t -
        (1 - xstar / x t) * riemannLiouvilleIntegral (1 - m) t₀ (deriv x) t =
        (xstar / x t) * riemannLiouvilleIntegral (1 - m) t₀ g' t := by
      rw [← smul_eq_mul (1 - xstar / x t), ← riemannLiouvilleIntegral_const_smul,
        ← riemannLiouvilleIntegral_sub hrl_v (hrl_x.smul _),
        ← smul_eq_mul (xstar / x t), ← riemannLiouvilleIntegral_const_smul]
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hxs : 0 < x s := hx_pos s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
      dsimp only [v', g', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hxt_pos.ne', hxs.ne']; ring
    suffices hle : riemannLiouvilleIntegral (1 - m) t₀ g' t ≤ 0 by
      have hmul : (xstar / x t) * riemannLiouvilleIntegral (1 - m) t₀ g' t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg hxstar.le hxt_pos.le) hle
      linarith
    rw [riemannLiouvilleIntegral_def]
    let H : ℝ → ℝ := fun s ↦ ((t - s) ^ (1 - m - 1) / Real.Gamma (1 - m)) * g' s
    have hH_int : IntegrableOn H (Ioo t₀ t) := hrl_g
    have hbound : ∀ ε ∈ Ioo (0 : ℝ) (t - t₀),
        ∫ s in Ioo t₀ (t - ε), H s ≤ (ε ^ (-m) / Real.Gamma (1 - m)) * g (t - ε) := by
      intro ε hε
      have htb : t₀ < t - ε := by linarith [hε.2]
      have hbt : t - ε < t := by linarith [hε.1]
      let φ : ℝ → ℝ := fun s ↦ ((t - s) ^ (-m) / Real.Gamma (1 - m)) * g s
      let φ₁ : ℝ → ℝ := fun s ↦ (m * (t - s) ^ (-m - 1) / Real.Gamma (1 - m)) * g s
      have hφ_cont : ContinuousOn φ (Icc t₀ (t - ε)) := by
        refine (((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
          Or.inl (by linarith [hs.2, hε.1] : t - s ≠ 0)).div_const _).mul
          (hg_cont.mono (Icc_subset_Icc_right (hbt.le.trans ht.2.le)))
      have hφ_deriv : ∀ s ∈ Ioo t₀ (t - ε), HasDerivAt φ (φ₁ s + H s) s := fun s hs ↦ by
        have hts : 0 < t - s := by linarith [hs.2, hε.1]
        have hpow : HasDerivAt (fun r ↦ (t - r) ^ (-m)) (m * (t - s) ^ (-m - 1)) s := by
          have h1 := ((hasDerivAt_id' s).const_sub t).rpow_const (p := -m) (Or.inl hts.ne')
          refine h1.congr_deriv ?_; ring
        have hd := ((hpow.div_const (Real.Gamma (1 - m))).mul
          (hg_deriv s ⟨hs.1, hs.2.trans (hbt.trans ht.2)⟩))
        refine hd.congr_deriv ?_
        dsimp only [φ₁, H]; rw [show (1 : ℝ) - m - 1 = -m by ring]
      have hφ₁_cont : ContinuousOn φ₁ (Icc t₀ (t - ε)) := by
        refine ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const
          fun s hs ↦ Or.inl (by linarith [hs.2, hε.1] : t - s ≠ 0))).div_const _).mul
          (hg_cont.mono (Icc_subset_Icc_right (hbt.le.trans ht.2.le)))
      have hφ₁_int : IntegrableOn φ₁ (Ioo t₀ (t - ε)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le htb.le).mp
          (hφ₁_cont.intervalIntegrable_of_Icc htb.le)
      have hH_sub : IntegrableOn H (Ioo t₀ (t - ε)) :=
        hH_int.mono_set (Ioo_subset_Ioo_right hbt.le)
      have hftc : ∫ s in t₀..(t - ε), (φ₁ s + H s) = φ (t - ε) - φ t₀ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htb.le hφ_cont hφ_deriv
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le htb.le).mpr (hφ₁_int.add hH_sub))
      rw [intervalIntegral.integral_of_le htb.le, integral_Ioc_eq_integral_Ioo,
        integral_add hφ₁_int hH_sub] at hftc
      have hφ₁_nn : 0 ≤ ∫ s in Ioo t₀ (t - ε), φ₁ s := by
        refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
        have hts : 0 < t - s := by linarith [hs.2, hε.1]
        have hg_s : 0 ≤ g s := hg_nn s ⟨hs.1.le, hs.2.le.trans (hbt.le.trans ht.2.le)⟩
        dsimp only [φ₁]; positivity
      have hφt₀_nn : 0 ≤ φ t₀ := by
        have htt₀ : 0 < t - t₀ := sub_pos.mpr ht.1
        have hg_t₀ : 0 ≤ g t₀ := hg_nn t₀ ⟨le_rfl, ht₀T.le⟩
        dsimp only [φ]; positivity
      have hφ_end : φ (t - ε) = (ε ^ (-m) / Real.Gamma (1 - m)) * g (t - ε) := by
        dsimp only [φ]; rw [sub_sub_cancel]
      linarith
    have htend_lhs : Filter.Tendsto (fun ε : ℝ ↦ ∫ s in Ioo t₀ (t - ε), H s)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in Ioo t₀ t, H s)) := by
      have hind_tend : Filter.Tendsto
          (fun ε : ℝ ↦ ∫ s in Ioo t₀ t, (Ioo t₀ (t - ε)).indicator H s)
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in Ioo t₀ t, H s)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖H s‖)
          (Eventually.of_forall fun ε ↦ hH_int.aestronglyMeasurable.indicator measurableSet_Ioo)
          (Eventually.of_forall fun ε ↦ Eventually.of_forall fun s ↦
            norm_indicator_le_norm_self H s)
          hH_int.norm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs.2)] with ε hε
        rw [indicator_of_mem (show s ∈ Ioo t₀ (t - ε) from ⟨hs.1, by linarith [hε.2]⟩)]
      refine hind_tend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_right (Ioo_subset_Ioo_right (by linarith))]
    have htend_rhs : Filter.Tendsto (fun ε : ℝ ↦ (ε ^ (-m) / Real.Gamma (1 - m)) * g (t - ε))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hgd : HasDerivAt g 0 t := by rw [← hg'_t]; exact hg_deriv t ht
      have hslope : Filter.Tendsto (fun ε : ℝ ↦ g (t - ε) / ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hgd
        have hneg : Filter.Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            exact neg_ne_zero.mpr hε.ne'
        have hcomp := (h1.comp hneg).neg
        simp only [neg_zero] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        simp only [Function.comp_apply, smul_eq_mul, hg_t, sub_zero]
        rw [← sub_eq_add_neg]; field_simp [hε.ne']
      have hpow : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (1 - m) / Real.Gamma (1 - m))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : ContinuousAt (fun ε : ℝ ↦ ε ^ (1 - m) / Real.Gamma (1 - m)) 0 :=
          (Real.continuous_rpow_const h1m.le).continuousAt.div_const _
        simpa [Real.zero_rpow h1m.ne'] using h0.tendsto.mono_left nhdsWithin_le_nhds
      have hprod : Filter.Tendsto
          (fun ε : ℝ ↦ (ε ^ (1 - m) / Real.Gamma (1 - m)) * (g (t - ε) / ε))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hpow.mul hslope
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hp : ε ^ (1 - m) / ε = ε ^ (-m) := by
        rw [← Real.rpow_sub_one hε.ne']; congr 1; ring
      calc (ε ^ (1 - m) / Real.Gamma (1 - m)) * (g (t - ε) / ε)
          = ((ε ^ (1 - m) / ε) / Real.Gamma (1 - m)) * g (t - ε) := by ring
        _ = (ε ^ (-m) / Real.Gamma (1 - m)) * g (t - ε) := by rw [hp]
    have hev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ s in Ioo t₀ (t - ε), H s ≤ (ε ^ (-m) / Real.Gamma (1 - m)) * g (t - ε) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.1)] with ε hε
      exact hbound ε hε
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hev_le

/-- Inequality projection of `paper_lemma6_volterra_lyapunov`. -/
theorem paper_lemma6_volterra_lyapunov_le {m t₀ T t xstar : ℝ} {x : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioo t₀ T) (hxstar : 0 < xstar)
    (hx_cont : ContinuousOn x (Icc t₀ T)) (hx_pos : ∀ s ∈ Icc t₀ T, 0 < x s)
    (hx_cd : ContDiffOn ℝ 1 x (Ioo t₀ T)) (hxd_int : IntegrableOn (deriv x) (Ioo t₀ T)) :
    caputoRegularizedDeriv m t₀ (fun s ↦ x s - xstar - xstar * Real.log (x s / xstar)) t ≤
      (1 - xstar / x t) * caputoRegularizedDeriv m t₀ x t :=
  (paper_lemma6_volterra_lyapunov hm0 hm1 ht hxstar hx_cont hx_pos hx_cd hxd_int).2

/-- **Paper Lemma 6 (`\label{Global}`, $C^1([t_0, T])$ form)**. -/
theorem paper_lemma6_volterra_lyapunov_of_contDiffOn {m t₀ T t xstar : ℝ} {x : ℝ → ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1) (ht : t ∈ Ioo t₀ T) (hxstar : 0 < xstar)
    (hx_cd : ContDiffOn ℝ 1 x (Icc t₀ T)) (hx_pos : ∀ s ∈ Icc t₀ T, 0 < x s) :
    caputoRegularizedDeriv m t₀ (fun s ↦ x s - xstar - xstar * Real.log (x s / xstar)) t ≤
      (1 - xstar / x t) * caputoRegularizedDeriv m t₀ x t := by
  have ht₀T : t₀ < T := ht.1.trans ht.2
  have hdw_cont : ContinuousOn (derivWithin x (Icc t₀ T)) (Icc t₀ T) :=
    hx_cd.continuousOn_derivWithin (uniqueDiffOn_Icc ht₀T) le_rfl
  have hxd_int : IntegrableOn (deriv x) (Ioo t₀ T) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀T.le).mp
      (hdw_cont.intervalIntegrable_of_Icc ht₀T.le)).congr_fun
        (fun s hs ↦ derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)) measurableSet_Ioo
  exact paper_lemma6_volterra_lyapunov_le hm0 hm1 ht hxstar hx_cd.continuousOn hx_pos
    (hx_cd.mono Ioo_subset_Icc_self) hxd_int

/-! ### 2. Volterra–Goh Lyapunov Functions $V_w$ and $V$ and Sublevel Compactness -/

/-- Scalar Volterra–Goh logarithmic divergence $\psi(x^*, x) = x - x^* - x^* \log(x / x^*)$. -/
noncomputable def volterraLogTerm (xstar x : ℝ) : ℝ :=
  x - xstar - xstar * Real.log (x / xstar)

lemma volterraLogTerm_def (xstar x : ℝ) :
    volterraLogTerm xstar x = x - xstar - xstar * Real.log (x / xstar) := by
  delta volterraLogTerm; rfl

private lemma volterraLogTerm_self (xstar : ℝ) (hxstar : xstar ≠ 0) :
    volterraLogTerm xstar xstar = 0 := by simp [volterraLogTerm, div_self hxstar]

private lemma volterraLogTerm_nonneg {xstar x : ℝ} (hxstar : 0 < xstar) (hx : 0 < x) :
    0 ≤ volterraLogTerm xstar x := by
  have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hxstar)) hxstar.le
  rw [mul_sub, mul_div_cancel₀ _ hxstar.ne', mul_one] at hmul
  dsimp only [volterraLogTerm]; linarith

private lemma volterraLogTerm_eq_zero_iff {xstar x : ℝ} (hxstar : 0 < xstar) (hx : 0 < x) :
    volterraLogTerm xstar x = 0 ↔ x = xstar := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ volterraLogTerm_self xstar hxstar.ne'⟩
  by_contra hne
  have hmul := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hx hxstar) fun h1 ↦
    hne ((div_eq_one_iff_eq hxstar.ne').mp h1)) hxstar
  rw [mul_sub, mul_div_cancel₀ _ hxstar.ne', mul_one] at hmul
  dsimp only [volterraLogTerm] at h; linarith

private lemma volterraLogTerm_bounds_of_le {xstar x M : ℝ} (hxstar : 0 < xstar) (hx : 0 < x)
    (hM : volterraLogTerm xstar x ≤ M) :
    xstar * Real.exp (-(M + xstar) / xstar) ≤ x ∧ x ≤ 2 * (M + xstar) := by
  dsimp only [volterraLogTerm] at hM; refine ⟨?_, ?_⟩
  · have hexp := Real.exp_le_exp.mpr ((div_le_iff₀ hxstar).mpr (by nlinarith) :
      -(M + xstar) / xstar ≤ Real.log (x / xstar))
    rw [Real.exp_log (div_pos hx hxstar), le_div_iff₀ hxstar] at hexp; linarith
  · have hhalf : 0 < x / (2 * xstar) := by positivity
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
    have hsplit : Real.log (x / xstar) = Real.log 2 + Real.log (x / (2 * xstar)) := by
      rw [← Real.log_mul two_ne_zero hhalf.ne']; congr 1; field_simp [hxstar.ne']
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos hhalf, hlog2, hsplit] :
        Real.log (x / xstar) ≤ x / (2 * xstar)) hxstar.le
    have hsimp : xstar * (x / (2 * xstar)) = x / 2 := by field_simp [hxstar.ne']
    linarith

private lemma abs_volterraLogTerm_sub_le {lo xstar a b : ℝ} (hlo : 0 < lo) (hxstar : 0 < xstar)
    (ha : lo ≤ a) (hb : lo ≤ b) :
    |volterraLogTerm xstar a - volterraLogTerm xstar b| ≤ (1 + xstar / lo) * |a - b| := by
  have hd : ∀ u ∈ Ici lo, HasDerivWithinAt (volterraLogTerm xstar) (1 - xstar / u) (Ici lo) u :=
    fun u hu ↦ by
      have hu0 : 0 < u := hlo.trans_le hu
      refine (((hasDerivAt_id' u).sub_const xstar).sub
        ((((hasDerivAt_id' u).div_const xstar).log (div_ne_zero hu0.ne' hxstar.ne')).const_mul
          xstar)).hasDerivWithinAt.congr_deriv ?_
      field_simp [hu0.ne', hxstar.ne']
  have hbd : ∀ u ∈ Ici lo, ‖1 - xstar / u‖ ≤ 1 + xstar / lo := fun u hu ↦ by
    rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_of_pos (div_pos hxstar (hlo.trans_le hu))]
    have : xstar / u ≤ xstar / lo := div_le_div_of_nonneg_left hxstar.le hlo hu
    linarith
  simpa only [Real.norm_eq_abs] using
    (convex_Ici lo).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd hb ha

private lemma volterraLogTerm_quad_lower {xstar x : ℝ} (hxstar : 0 < xstar) (hx0 : 0 < x)
    (hx2 : x ≤ 3 * xstar) :
    (1 / (18 * xstar)) * (x - xstar) ^ 2 ≤ volterraLogTerm xstar x := by
  let g : ℝ → ℝ := fun u ↦ u - 1 - (1 / 18 : ℝ) * (u - 1) ^ 2 - Real.log u
  have hg1 : g 1 = 0 := by simp [g]
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt g ((u - 1) * (9 - u) / (9 * u)) u := fun u hu ↦ by
    have hsq : HasDerivAt (fun v : ℝ ↦ (1 / 18 : ℝ) * (v - 1) ^ 2) ((1 / 9 : ℝ) * (u - 1)) u :=
      (((hasDerivAt_pow 2 (u - 1)).comp u ((hasDerivAt_id' u).sub_const 1)).const_mul
        (1 / 18)).congr_deriv (by simp; ring)
    refine ((((hasDerivAt_id' u).sub_const 1).sub hsq).sub
      (Real.hasDerivAt_log hu.ne')).congr_deriv ?_
    field_simp [hu.ne']; ring
  have hu0 : 0 < x / xstar := div_pos hx0 hxstar
  have hu3 : x / xstar ≤ 3 := (div_le_iff₀ hxstar).mpr hx2
  have hg_nn : 0 ≤ g (x / xstar) := by
    rcases le_or_gt (x / xstar) 1 with hle | hgt
    · have hanti : AntitoneOn g (Ioc 0 1) := antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun u hu ↦ (hd u hu.1).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hd u (interior_subset hu).1).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          rw [interior_Ioc] at hu; rw [(hd u hu.1).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (by linarith [hu.2]) (by linarith [hu.2])) (by positivity [hu.1])
      simpa only [hg1] using hanti ⟨hu0, hle⟩ ⟨zero_lt_one, le_rfl⟩ hle
    · have hmono : MonotoneOn g (Icc 1 3) := monotoneOn_of_deriv_nonneg (convex_Icc 1 3)
        (fun u hu ↦ (hd u (zero_lt_one.trans_le hu.1)).continuousAt.continuousWithinAt)
        (fun u hu ↦
          let hdu := hd u (zero_lt_one.trans_le (interior_subset hu).1)
          hdu.differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          rw [interior_Icc] at hu; rw [(hd u (zero_lt_one.trans hu.1)).deriv]
          exact div_nonneg (mul_nonneg (by linarith [hu.1]) (by linarith [hu.2]))
            (by positivity [hu.1])
      simpa only [hg1] using hmono ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hu3⟩ hgt.le
  have hmul := mul_le_mul_of_nonneg_left hg_nn hxstar.le
  dsimp only [g] at hmul; dsimp only [volterraLogTerm]
  have hsub1 : xstar * (x / xstar - 1) = x - xstar := by field_simp [hxstar.ne']
  have hsub2 : xstar * ((1 / 18 : ℝ) * (x / xstar - 1) ^ 2) =
      (1 / (18 * xstar)) * (x - xstar) ^ 2 := by field_simp [hxstar.ne']
  nlinarith [hsub1, hsub2]

/-- General positive-weight Volterra–Goh Lyapunov function
$V_w(u) = \sum_{i=0}^2 w_i (u_i - u^*_i - u^*_i \log(u_i / u^*_i))$. -/
noncomputable def volterraLyapunovW (w ustar u : Fin 3 → ℝ) : ℝ :=
  w 0 * (u 0 - ustar 0 - ustar 0 * Real.log (u 0 / ustar 0)) +
    w 1 * (u 1 - ustar 1 - ustar 1 * Real.log (u 1 / ustar 1)) +
    w 2 * (u 2 - ustar 2 - ustar 2 * Real.log (u 2 / ustar 2))

lemma volterraLyapunovW_def (w ustar u : Fin 3 → ℝ) :
    volterraLyapunovW w ustar u =
      w 0 * (u 0 - ustar 0 - ustar 0 * Real.log (u 0 / ustar 0)) +
        w 1 * (u 1 - ustar 1 - ustar 1 * Real.log (u 1 / ustar 1)) +
        w 2 * (u 2 - ustar 2 - ustar 2 * Real.log (u 2 / ustar 2)) := by
  delta volterraLyapunovW; rfl

@[simp] theorem volterraLyapunovW_apply (w ustar u : Fin 3 → ℝ) :
    volterraLyapunovW w ustar u =
      w 0 * (u 0 - ustar 0 - ustar 0 * Real.log (u 0 / ustar 0)) +
        w 1 * (u 1 - ustar 1 - ustar 1 * Real.log (u 1 / ustar 1)) +
        w 2 * (u 2 - ustar 2 - ustar 2 * Real.log (u 2 / ustar 2)) :=
  volterraLyapunovW_def w ustar u

private lemma volterraLyapunovW_eq_sum (w ustar u : Fin 3 → ℝ) :
    volterraLyapunovW w ustar u =
      w 0 * volterraLogTerm (ustar 0) (u 0) + w 1 * volterraLogTerm (ustar 1) (u 1) +
        w 2 * volterraLogTerm (ustar 2) (u 2) :=
  volterraLyapunovW_def w ustar u

private lemma continuousOn_volterraLyapunovW (w : Fin 3 → ℝ) {ustar : Fin 3 → ℝ}
    (hustar : ustar ∈ posOctant) :
    ContinuousOn (volterraLyapunovW w ustar) posOctant := by
  have hc : ContinuousOn (fun u : Fin 3 → ℝ ↦
      w 0 * volterraLogTerm (ustar 0) (u 0) + w 1 * volterraLogTerm (ustar 1) (u 1) +
        w 2 * volterraLogTerm (ustar 2) (u 2)) posOctant := by
    have hlog : ∀ i : Fin 3, 0 < ustar i →
        ContinuousOn (fun u : Fin 3 → ℝ ↦ w i * volterraLogTerm (ustar i) (u i)) posOctant :=
      fun i hi ↦ by
        have hc_i : Continuous (fun u : Fin 3 → ℝ ↦ u i) := continuous_apply i
        have hc_div : ContinuousOn (fun u : Fin 3 → ℝ ↦ u i / ustar i) posOctant :=
          (hc_i.div_const (ustar i)).continuousOn
        exact continuousOn_const.mul
          (((hc_i.continuousOn.sub continuousOn_const).sub
            (continuousOn_const.mul (hc_div.log fun u hu ↦
              div_ne_zero (match i with | 0 => hu.1.ne' | 1 => hu.2.1.ne' | 2 => hu.2.2.ne')
                hi.ne'))))
    exact ((hlog 0 hustar.1).add (hlog 1 hustar.2.1)).add (hlog 2 hustar.2.2)
  exact hc.congr fun _ _ ↦ volterraLyapunovW_eq_sum w ustar _

private lemma continuousAt_volterraLyapunovW (w : Fin 3 → ℝ) {ustar u : Fin 3 → ℝ}
    (hustar : ustar ∈ posOctant) (hu : u ∈ posOctant) :
    ContinuousAt (volterraLyapunovW w ustar) u :=
  (continuousOn_volterraLyapunovW w hustar).continuousAt (isOpen_posOctant.mem_nhds hu)

/-- `volterraLyapunovW w ustar ustar = 0` for any `ustar ∈ posOctant`. -/
theorem volterraLyapunovW_self_eq_zero (w : Fin 3 → ℝ) {ustar : Fin 3 → ℝ}
    (hustar : ustar ∈ posOctant) :
    volterraLyapunovW w ustar ustar = 0 := by
  rw [volterraLyapunovW_eq_sum, volterraLogTerm_self (ustar 0) hustar.1.ne',
    volterraLogTerm_self (ustar 1) hustar.2.1.ne', volterraLogTerm_self (ustar 2) hustar.2.2.ne']
  ring

/-- Nonnegativity of `volterraLyapunovW` on `posOctant` when `w ∈ posOctant`. -/
theorem volterraLyapunovW_nonneg {w ustar u : Fin 3 → ℝ} (hw : w ∈ posOctant)
    (hustar : ustar ∈ posOctant) (hu : u ∈ posOctant) :
    0 ≤ volterraLyapunovW w ustar u := by
  rw [volterraLyapunovW_eq_sum]
  have := volterraLogTerm_nonneg hustar.1 hu.1; have := volterraLogTerm_nonneg hustar.2.1 hu.2.1
  have := volterraLogTerm_nonneg hustar.2.2 hu.2.2
  have := hw.1; have := hw.2.1; have := hw.2.2; positivity

/-- Vanishing characterization `volterraLyapunovW w ustar u = 0 ↔ u = ustar` on `posOctant`. -/
theorem volterraLyapunovW_eq_zero_iff {w ustar u : Fin 3 → ℝ} (hw : w ∈ posOctant)
    (hustar : ustar ∈ posOctant) (hu : u ∈ posOctant) :
    volterraLyapunovW w ustar u = 0 ↔ u = ustar := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact volterraLyapunovW_self_eq_zero w hustar⟩
  have := volterraLogTerm_nonneg hustar.1 hu.1; have := volterraLogTerm_nonneg hustar.2.1 hu.2.1
  have := volterraLogTerm_nonneg hustar.2.2 hu.2.2
  rw [volterraLyapunovW_eq_sum] at h; have := hw.1; have := hw.2.1; have := hw.2.2
  exact funext (forall_fin3
    ((volterraLogTerm_eq_zero_iff hustar.1 hu.1).mp (by nlinarith))
    ((volterraLogTerm_eq_zero_iff hustar.2.1 hu.2.1).mp (by nlinarith))
    ((volterraLogTerm_eq_zero_iff hustar.2.2 hu.2.2).mp (by nlinarith)))

/-- Compactness of every sublevel set `{u ∈ posOctant | volterraLyapunovW w ustar u ≤ M}`. -/
theorem isCompact_sublevel_volterraLyapunovW {w ustar : Fin 3 → ℝ} (hw : w ∈ posOctant)
    (hustar : ustar ∈ posOctant) (M : ℝ) :
    IsCompact {u ∈ posOctant | volterraLyapunovW w ustar u ≤ M} := by
  let M' := max M 0
  let lo : Fin 3 → ℝ := fun i ↦ ustar i * Real.exp (-(M' / w i + ustar i) / ustar i)
  let hi : Fin 3 → ℝ := fun i ↦ 2 * (M' / w i + ustar i)
  let box : Set (Fin 3 → ℝ) := Set.univ.pi fun i : Fin 3 ↦ Icc (lo i) (hi i)
  have hxi : ∀ i : Fin 3, 0 < ustar i := fun i ↦
    match i with | 0 => hustar.1 | 1 => hustar.2.1 | 2 => hustar.2.2
  have hlo : ∀ i : Fin 3, 0 < lo i := fun i ↦ mul_pos (hxi i) (Real.exp_pos _)
  have hbox_pos : box ⊆ posOctant := fun _ hu ↦
    ⟨(hlo 0).trans_le (hu 0 trivial).1, (hlo 1).trans_le (hu 1 trivial).1,
      (hlo 2).trans_le (hu 2 trivial).1⟩
  have hsub : {u ∈ posOctant | volterraLyapunovW w ustar u ≤ M} ⊆ box := by
    intro u ⟨hu, hle⟩ i _
    have hle' : volterraLyapunovW w ustar u ≤ M' := hle.trans (le_max_left _ _)
    rw [volterraLyapunovW_eq_sum] at hle'
    have h0 := mul_nonneg hw.1.le (volterraLogTerm_nonneg hustar.1 hu.1)
    have h1 := mul_nonneg hw.2.1.le (volterraLogTerm_nonneg hustar.2.1 hu.2.1)
    have h2 := mul_nonneg hw.2.2.le (volterraLogTerm_nonneg hustar.2.2 hu.2.2)
    dsimp only
    refine forall_fin3 (P := fun j : Fin 3 ↦ u j ∈ Icc (lo j) (hi j)) ?_ ?_ ?_ i
    · exact volterraLogTerm_bounds_of_le hustar.1 hu.1
        ((le_div_iff₀' hw.1).mpr (by linarith))
    · exact volterraLogTerm_bounds_of_le hustar.2.1 hu.2.1
        ((le_div_iff₀' hw.2.1).mpr (by linarith))
    · exact volterraLogTerm_bounds_of_le hustar.2.2 hu.2.2
        ((le_div_iff₀' hw.2.2).mpr (by linarith))
  have heq : {u ∈ posOctant | volterraLyapunovW w ustar u ≤ M} =
      {u ∈ box | volterraLyapunovW w ustar u ≤ M} :=
    Set.ext fun _ ↦ ⟨fun h ↦ ⟨hsub h, h.2⟩, fun ⟨hb, hl⟩ ↦ ⟨hbox_pos hb, hl⟩⟩
  have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  rw [heq]; exact IsCompact.of_isClosed_subset hbox_comp
    (((continuousOn_volterraLyapunovW w hustar).mono hbox_pos).preimage_isClosed_of_isClosed
      hbox_comp.isClosed isClosed_Iic) fun _ h ↦ h.1

/-- Small sublevel sets of `volterraLyapunovW` lie inside `Metric.ball ustar ε`, admit a strictly
positive quadratic lower bound, and contain an open ball `Metric.ball ustar δ`. -/
theorem exists_sublevel_subset_ball_and_quad_lower_volterraLyapunovW {w ustar : Fin 3 → ℝ}
    (hw : w ∈ posOctant) (hustar : ustar ∈ posOctant) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∃ δ > 0, ∃ c_low > 0,
      Metric.ball ustar δ ⊆ {u ∈ posOctant | volterraLyapunovW w ustar u ≤ M} ∧
      {u ∈ posOctant | volterraLyapunovW w ustar u ≤ M} ⊆ Metric.ball ustar ε ∧
      ∀ u ∈ {u ∈ posOctant | volterraLyapunovW w ustar u ≤ M},
        c_low * ‖u - ustar‖ ^ 2 ≤ volterraLyapunovW w ustar u := by
  have hwi : ∀ i : Fin 3, 0 < w i := fun i ↦ match i with | 0 => hw.1 | 1 => hw.2.1 | 2 => hw.2.2
  have hxi : ∀ i : Fin 3, 0 < ustar i := fun i ↦
    match i with | 0 => hustar.1 | 1 => hustar.2.1 | 2 => hustar.2.2
  let c : Fin 3 → ℝ := fun i ↦ w i / (18 * ustar i)
  have hc : ∀ i : Fin 3, 0 < c i := fun i ↦ div_pos (hwi i) (mul_pos (by norm_num) (hxi i))
  let c_low : ℝ := min (c 0) (min (c 1) (c 2))
  have hc_low : 0 < c_low := lt_min (hc 0) (lt_min (hc 1) (hc 2))
  let M : ℝ := min (min (w 0 * ustar 0 / 16) (min (w 1 * ustar 1 / 16) (w 2 * ustar 2 / 16)))
    (c_low * (ε / 2) ^ 2)
  have hM : 0 < M := lt_min (lt_min (by positivity [hw.1, hustar.1])
    (lt_min (by positivity [hw.2.1, hustar.2.1]) (by positivity [hw.2.2, hustar.2.2])))
    (by positivity)
  obtain ⟨δ, hδ, hball_nhds⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (isOpen_posOctant.mem_nhds hustar)
    ((continuousAt_volterraLyapunovW w hustar hustar).eventually
      (Iio_mem_nhds (volterraLyapunovW_self_eq_zero w hustar ▸ hM))))
  have hquad : ∀ u ∈ {u ∈ posOctant | volterraLyapunovW w ustar u ≤ M},
      c_low * ‖u - ustar‖ ^ 2 ≤ volterraLyapunovW w ustar u := fun u ⟨hu, hle⟩ ↦ by
    have hnn : ∀ j : Fin 3, 0 ≤ w j * volterraLogTerm (ustar j) (u j) := fun j ↦
      mul_nonneg (hwi j).le (volterraLogTerm_nonneg (hxi j)
        (match j with | 0 => hu.1 | 1 => hu.2.1 | 2 => hu.2.2))
    rw [volterraLyapunovW_eq_sum] at hle
    have hqi : ∀ i : Fin 3,
        c i * (u i - ustar i) ^ 2 ≤ w i * volterraLogTerm (ustar i) (u i) := fun i ↦ by
      have hui : 0 < u i := match i with | 0 => hu.1 | 1 => hu.2.1 | 2 => hu.2.2
      have hM_i : M ≤ w i * ustar i / 16 :=
        (min_le_left _ _).trans (match i with
          | 0 => min_le_left _ _
          | 1 => (min_le_right _ _).trans (min_le_left _ _)
          | 2 => (min_le_right _ _).trans (min_le_right _ _))
      have hterm_le : w i * volterraLogTerm (ustar i) (u i) ≤ M :=
        match i with
        | 0 => by linarith [hnn 1, hnn 2]
        | 1 => by linarith [hnn 0, hnn 2]
        | 2 => by linarith [hnn 0, hnn 1]
      have ht : volterraLogTerm (ustar i) (u i) ≤ ustar i / 16 :=
        le_of_mul_le_mul_left (by linarith [hterm_le, hM_i]) (hwi i)
      have hlow := mul_le_mul_of_nonneg_left (volterraLogTerm_quad_lower (hxi i) hui
        (by linarith [(volterraLogTerm_bounds_of_le (hxi i) hui ht).2])) (hwi i).le
      dsimp only [c]; linarith [show w i / (18 * ustar i) * (u i - ustar i) ^ 2 =
        w i * (1 / (18 * ustar i) * (u i - ustar i) ^ 2) by ring]
    have hnsq : ‖u - ustar‖ ^ 2 ≤
        (u 0 - ustar 0) ^ 2 + (u 1 - ustar 1) ^ 2 + (u 2 - ustar 2) ^ 2 := by
      have hnorm : ‖u - ustar‖ ≤
          Real.sqrt ((u 0 - ustar 0) ^ 2 + (u 1 - ustar 1) ^ 2 + (u 2 - ustar 2) ^ 2) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (forall_fin3 ?_ ?_ ?_)
        · rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt
            (by linarith [sq_nonneg (u 1 - ustar 1), sq_nonneg (u 2 - ustar 2)])
        · rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt
            (by linarith [sq_nonneg (u 0 - ustar 0), sq_nonneg (u 2 - ustar 2)])
        · rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt
            (by linarith [sq_nonneg (u 0 - ustar 0), sq_nonneg (u 1 - ustar 1)])
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    rw [volterraLyapunovW_eq_sum]
    have hc0 : c_low ≤ c 0 := min_le_left _ _
    have hc1 : c_low ≤ c 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hc2 : c_low ≤ c 2 := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [hqi 0, hqi 1, hqi 2, sq_nonneg (u 0 - ustar 0), sq_nonneg (u 1 - ustar 1),
      sq_nonneg (u 2 - ustar 2)]
  refine ⟨M, hM, δ, hδ, c_low, hc_low,
    fun u hu ↦ ⟨(hball_nhds hu).1, (hball_nhds hu).2.le⟩, fun u hu ↦ ?_, hquad⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖u - ustar‖ ^ 2 ≤ (ε / 2) ^ 2 :=
    le_of_mul_le_mul_left ((hquad u hu).trans (hu.2.trans (min_le_right _ _))) hc_low
  nlinarith [norm_nonneg (u - ustar)]

/-- Volterra–Goh Lyapunov function $V(x, y, z) = (x - x^* - x^* \log(x / x^*)) +
\frac{{x^*}^2 + a}{a \beta} (y - y^* - y^* \log(y / y^*)) +
(y^* + r) (z - z^* - z^* \log(z / z^*))$. -/
noncomputable def Params.volterraLyapunov (P : Params) (ustar u : Fin 3 → ℝ) : ℝ :=
  (u 0 - ustar 0 - ustar 0 * Real.log (u 0 / ustar 0)) +
    ((ustar 0 ^ 2 + P.a) / (P.a * P.β)) * (u 1 - ustar 1 - ustar 1 * Real.log (u 1 / ustar 1)) +
    (ustar 1 + P.r) * (u 2 - ustar 2 - ustar 2 * Real.log (u 2 / ustar 2))

lemma Params.volterraLyapunov_def (P : Params) (ustar u : Fin 3 → ℝ) :
    P.volterraLyapunov ustar u =
      (u 0 - ustar 0 - ustar 0 * Real.log (u 0 / ustar 0)) +
        ((ustar 0 ^ 2 + P.a) / (P.a * P.β)) *
          (u 1 - ustar 1 - ustar 1 * Real.log (u 1 / ustar 1)) +
        (ustar 1 + P.r) * (u 2 - ustar 2 - ustar 2 * Real.log (u 2 / ustar 2)) := by
  delta Params.volterraLyapunov; rfl

@[simp] theorem Params.volterraLyapunov_apply (P : Params) (ustar u : Fin 3 → ℝ) :
    P.volterraLyapunov ustar u =
      (u 0 - ustar 0 - ustar 0 * Real.log (u 0 / ustar 0)) +
        ((ustar 0 ^ 2 + P.a) / (P.a * P.β)) *
          (u 1 - ustar 1 - ustar 1 * Real.log (u 1 / ustar 1)) +
        (ustar 1 + P.r) * (u 2 - ustar 2 - ustar 2 * Real.log (u 2 / ustar 2)) :=
  Params.volterraLyapunov_def P ustar u

theorem Params.volterraLyapunov_eq_sum (P : Params) (ustar u : Fin 3 → ℝ) :
    P.volterraLyapunov ustar u =
      volterraLogTerm (ustar 0) (u 0) +
        ((ustar 0 ^ 2 + P.a) / (P.a * P.β)) * volterraLogTerm (ustar 1) (u 1) +
        (ustar 1 + P.r) * volterraLogTerm (ustar 2) (u 2) := by
  rw [P.volterraLyapunov_def]; simp_rw [volterraLogTerm_def]

private lemma Params.volterraLyapunov_eq_w (P : Params) (ustar u : Fin 3 → ℝ) :
    P.volterraLyapunov ustar u =
      volterraLyapunovW ![1, (ustar 0 ^ 2 + P.a) / (P.a * P.β), ustar 1 + P.r] ustar u := by
  rw [Params.volterraLyapunov_apply, volterraLyapunovW_apply]; simp

private lemma Params.IsPositive.lyapWeights_mem_posOctant {P : Params} (hP : P.IsPositive)
    {ustar : Fin 3 → ℝ} (hustar : ustar ∈ posOctant) :
    (![1, (ustar 0 ^ 2 + P.a) / (P.a * P.β), ustar 1 + P.r] : Fin 3 → ℝ) ∈ posOctant := by
  simp only [mem_posOctant_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact ⟨zero_lt_one, by positivity [hP.a_pos, hP.β_pos], by linarith [hustar.2.1, hP.r_pos]⟩

/-- `P.volterraLyapunov ustar` is continuous at every point of `posOctant`. -/
theorem continuousAt_volterraLyapunov (P : Params) {ustar u : Fin 3 → ℝ}
    (hustar : ustar ∈ posOctant) (hu : u ∈ posOctant) :
    ContinuousAt (P.volterraLyapunov ustar) u := by
  have hfun : P.volterraLyapunov ustar =
      volterraLyapunovW ![1, (ustar 0 ^ 2 + P.a) / (P.a * P.β), ustar 1 + P.r] ustar :=
    funext (P.volterraLyapunov_eq_w ustar)
  rw [hfun]; exact continuousAt_volterraLyapunovW _ hustar hu

/-- `P.volterraLyapunov ustar ustar = 0` for any `ustar ∈ posOctant`. -/
theorem Params.IsPositive.volterraLyapunov_self_eq_zero {P : Params}
    {ustar : Fin 3 → ℝ} (hustar : ustar ∈ posOctant) :
    P.volterraLyapunov ustar ustar = 0 := by
  rw [P.volterraLyapunov_eq_w]; exact volterraLyapunovW_self_eq_zero _ hustar

/-- Nonnegativity of `P.volterraLyapunov ustar u` on `posOctant`. -/
theorem Params.IsPositive.volterraLyapunov_nonneg {P : Params} (hP : P.IsPositive)
    {ustar u : Fin 3 → ℝ} (hustar : ustar ∈ posOctant) (hu : u ∈ posOctant) :
    0 ≤ P.volterraLyapunov ustar u := by
  rw [P.volterraLyapunov_eq_w]
  exact volterraLyapunovW_nonneg (hP.lyapWeights_mem_posOctant hustar) hustar hu

/-- Vanishing characterization `P.volterraLyapunov ustar u = 0 ↔ u = ustar` on `posOctant`. -/
theorem Params.IsPositive.volterraLyapunov_eq_zero_iff {P : Params} (hP : P.IsPositive)
    {ustar u : Fin 3 → ℝ} (hustar : ustar ∈ posOctant) (hu : u ∈ posOctant) :
    P.volterraLyapunov ustar u = 0 ↔ u = ustar := by
  rw [P.volterraLyapunov_eq_w]
  exact volterraLyapunovW_eq_zero_iff (hP.lyapWeights_mem_posOctant hustar) hustar hu

/-- Strict positivity `0 < P.volterraLyapunov ustar u` for `u ∈ posOctant` with `u ≠ ustar`. -/
theorem Params.IsPositive.volterraLyapunov_pos_of_ne {P : Params} (hP : P.IsPositive)
    {ustar u : Fin 3 → ℝ} (hustar : ustar ∈ posOctant) (hu : u ∈ posOctant) (hne : u ≠ ustar) :
    0 < P.volterraLyapunov ustar u :=
  lt_of_le_of_ne (hP.volterraLyapunov_nonneg hustar hu)
    (fun h ↦ hne ((hP.volterraLyapunov_eq_zero_iff hustar hu).mp h.symm))

/-- Compactness of every sublevel set `{u ∈ posOctant | P.volterraLyapunov ustar u ≤ M}`. -/
theorem Params.IsPositive.isCompact_sublevel_volterraLyapunov {P : Params} (hP : P.IsPositive)
    {ustar : Fin 3 → ℝ} (hustar : ustar ∈ posOctant) (M : ℝ) :
    IsCompact {u ∈ posOctant | P.volterraLyapunov ustar u ≤ M} := by
  simp_rw [P.volterraLyapunov_eq_w]
  exact isCompact_sublevel_volterraLyapunovW (hP.lyapWeights_mem_posOctant hustar) hustar M

/-- Small sublevel sets of `P.volterraLyapunov ustar` lie in `Metric.ball ustar ε`, admit a
quadratic lower bound, and contain an open ball `Metric.ball ustar δ`. -/
theorem Params.IsPositive.exists_sublevel_subset_ball_and_quad_lower {P : Params}
    (hP : P.IsPositive) {ustar : Fin 3 → ℝ} (hustar : ustar ∈ posOctant) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∃ δ > 0, ∃ c_low > 0,
      Metric.ball ustar δ ⊆ {u ∈ posOctant | P.volterraLyapunov ustar u ≤ M} ∧
      {u ∈ posOctant | P.volterraLyapunov ustar u ≤ M} ⊆ Metric.ball ustar ε ∧
      ∀ u ∈ {u ∈ posOctant | P.volterraLyapunov ustar u ≤ M},
        c_low * ‖u - ustar‖ ^ 2 ≤ P.volterraLyapunov ustar u := by
  simp_rw [P.volterraLyapunov_eq_w]
  exact exists_sublevel_subset_ball_and_quad_lower_volterraLyapunovW
    (hP.lyapWeights_mem_posOctant hustar) hustar hε

/-! ### 3. Exact Algebraic Lyapunov Pairing Identity, Repaired Bounds & Impossibility -/

/-- General weighted Volterra–Goh Lyapunov derivative pairing
$\sum_{i=0}^2 w_i \frac{u_i - u^*_i}{u_i} F_i(u)$. -/
noncomputable def volterraLyapunovPairingW (w ustar : Fin 3 → ℝ)
    (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (u : Fin 3 → ℝ) : ℝ :=
  w 0 * ((u 0 - ustar 0) / u 0) * F u 0 + w 1 * ((u 1 - ustar 1) / u 1) * F u 1 +
    w 2 * ((u 2 - ustar 2) / u 2) * F u 2

lemma volterraLyapunovPairingW_def (w ustar : Fin 3 → ℝ)
    (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (u : Fin 3 → ℝ) :
    volterraLyapunovPairingW w ustar F u =
      w 0 * ((u 0 - ustar 0) / u 0) * F u 0 + w 1 * ((u 1 - ustar 1) / u 1) * F u 1 +
        w 2 * ((u 2 - ustar 2) / u 2) * F u 2 := by
  delta volterraLyapunovPairingW; rfl

@[simp] theorem volterraLyapunovPairingW_apply (w ustar : Fin 3 → ℝ)
    (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (u : Fin 3 → ℝ) :
    volterraLyapunovPairingW w ustar F u =
      w 0 * ((u 0 - ustar 0) / u 0) * F u 0 + w 1 * ((u 1 - ustar 1) / u 1) * F u 1 +
        w 2 * ((u 2 - ustar 2) / u 2) * F u 2 :=
  volterraLyapunovPairingW_def w ustar F u

/-- Instantaneous Volterra–Goh Lyapunov derivative pairing. -/
noncomputable def Params.volterraLyapunovPairing (P : Params) (ustar u : Fin 3 → ℝ) : ℝ :=
  ((u 0 - ustar 0) / u 0) * P.vectorField u 0 +
    ((ustar 0 ^ 2 + P.a) / (P.a * P.β)) * ((u 1 - ustar 1) / u 1) * P.vectorField u 1 +
    (ustar 1 + P.r) * ((u 2 - ustar 2) / u 2) * P.vectorField u 2

lemma Params.volterraLyapunovPairing_def (P : Params) (ustar u : Fin 3 → ℝ) :
    P.volterraLyapunovPairing ustar u =
      ((u 0 - ustar 0) / u 0) * P.vectorField u 0 +
        ((ustar 0 ^ 2 + P.a) / (P.a * P.β)) * ((u 1 - ustar 1) / u 1) * P.vectorField u 1 +
        (ustar 1 + P.r) * ((u 2 - ustar 2) / u 2) * P.vectorField u 2 := by
  delta Params.volterraLyapunovPairing; rfl

@[simp] theorem Params.volterraLyapunovPairing_apply (P : Params) (ustar u : Fin 3 → ℝ) :
    P.volterraLyapunovPairing ustar u =
      ((u 0 - ustar 0) / u 0) * P.vectorField u 0 +
        ((ustar 0 ^ 2 + P.a) / (P.a * P.β)) * ((u 1 - ustar 1) / u 1) * P.vectorField u 1 +
        (ustar 1 + P.r) * ((u 2 - ustar 2) / u 2) * P.vectorField u 2 :=
  Params.volterraLyapunovPairing_def P ustar u

private lemma Params.volterraLyapunovPairing_eq_w (P : Params) (ustar u : Fin 3 → ℝ) :
    P.volterraLyapunovPairing ustar u =
      volterraLyapunovPairingW ![1, (ustar 0 ^ 2 + P.a) / (P.a * P.β), ustar 1 + P.r]
        ustar P.vectorField u := by
  rw [Params.volterraLyapunovPairing_apply, volterraLyapunovPairingW_apply]; simp

/-- **Exact algebraic Lyapunov pairing identity**: for positive `P`,
interior equilibrium `ustar`, and `u ∈ posOctant`, the Volterra–Goh derivative pairing simplifies
identically to a quadratic form with zero `(u 2 - ustar 2) ^ 2` term. -/
theorem Params.IsPositive.volterraLyapunovPairing_eq_of_isInteriorEq {P : Params}
    (hP : P.IsPositive) {ustar u : Fin 3 → ℝ} (hustar : P.IsInteriorEq ustar)
    (hu : u ∈ posOctant) :
    P.volterraLyapunovPairing ustar u =
      (P.s * ustar 1 * (u 0 + ustar 0) / ((u 0 ^ 2 + P.a) * (ustar 0 ^ 2 + P.a)) - 1) *
          (u 0 - ustar 0) ^ 2 -
        (P.s * u 0 * ustar 0 / (P.a * (u 0 ^ 2 + P.a))) * (u 0 - ustar 0) * (u 1 - ustar 1) +
        ((ustar 0 ^ 2 + P.a) * ustar 2 / (P.a * P.β * (u 1 + P.d) * (ustar 1 + P.d))) *
          (u 1 - ustar 1) ^ 2 +
        (P.q * u 2 / (u 1 + P.r) - (ustar 0 ^ 2 + P.a) / (P.a * P.β * (u 1 + P.d))) *
          (u 1 - ustar 1) * (u 2 - ustar 2) := by
  have ha := hP.a_pos; have hβ := hP.β_pos; have hd := hP.d_pos
  have hp := hP.p_pos; have hr := hP.r_pos; have hs := hP.s_pos
  obtain ⟨⟨hxstar, hystar_pos, hzstar⟩, heq⟩ := hustar
  obtain ⟨heq0, heq1, heq2⟩ := Params.isEquilibrium_iff_coords.mp heq
  obtain ⟨hx, hy, hz⟩ := hu
  have hxa : u 0 ^ 2 + P.a ≠ 0 := by positivity
  have hxsa : ustar 0 ^ 2 + P.a ≠ 0 := by positivity
  have hyd : u 1 + P.d ≠ 0 := by positivity
  have hysd : ustar 1 + P.d ≠ 0 := by positivity
  have hyr : u 1 + P.r ≠ 0 := by positivity
  have hysr : ustar 1 + P.r ≠ 0 := by positivity
  have heq0' : 1 - ustar 0 = P.s * ustar 1 / (ustar 0 ^ 2 + P.a) := by
    have hmul : (ustar 0 * (1 - ustar 0) - P.s * ustar 0 * ustar 1 / (ustar 0 ^ 2 + P.a)) *
        (ustar 0 ^ 2 + P.a) = 0 := by rw [heq0, zero_mul]
    have hprod : ustar 0 * ((1 - ustar 0) * (ustar 0 ^ 2 + P.a) - P.s * ustar 1) = 0 := by
      linear_combination (norm := (field_simp; ring)) hmul
    rw [eq_div_iff hxsa]; linarith [(mul_eq_zero.mp hprod).resolve_left hxstar.ne']
  have heq1' : P.s * ustar 0 / (ustar 0 ^ 2 + P.a) - P.b / P.β =
      ustar 2 / (P.β * (ustar 1 + P.d)) := by
    rw [P.c_eq_β_mul_s hs.ne'] at heq1
    have hmul : (P.β * P.s * ustar 0 * ustar 1 / (ustar 0 ^ 2 + P.a) - P.b * ustar 1 -
        ustar 1 * ustar 2 / (ustar 1 + P.d)) * ((ustar 0 ^ 2 + P.a) * (ustar 1 + P.d)) = 0 := by
      rw [heq1, zero_mul]
    have hprod : ustar 1 * ((P.β * P.s * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) *
        (ustar 1 + P.d) - ustar 2 * (ustar 0 ^ 2 + P.a)) = 0 := by
      linear_combination (norm := (field_simp; ring)) hmul
    have := (mul_eq_zero.mp hprod).resolve_left hystar_pos.ne'
    field_simp [hxsa, hysd, hβ.ne']; linarith
  have heq2' : P.p = P.q / (ustar 1 + P.r) := by
    have hmul : (P.p * ustar 2 ^ 2 - P.q * ustar 2 ^ 2 / (ustar 1 + P.r)) *
        (ustar 1 + P.r) = 0 := by rw [heq2, zero_mul]
    have hprod : ustar 2 ^ 2 * (P.p * (ustar 1 + P.r) - P.q) = 0 := by
      linear_combination (norm := (field_simp; ring)) hmul
    rw [eq_div_iff hysr]; linarith [(mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hzstar.ne')]
  rw [Params.volterraLyapunovPairing_apply, Params.vectorField_apply_zero,
    Params.vectorField_apply_one, Params.vectorField_apply_two, P.c_eq_β_mul_s hs.ne']
  have ht0 : ((u 0 - ustar 0) / u 0) * (u 0 * (1 - u 0) - P.s * u 0 * u 1 / (u 0 ^ 2 + P.a)) =
      (u 0 - ustar 0) * ((ustar 0 - u 0) + P.s * ustar 1 / (ustar 0 ^ 2 + P.a) -
        P.s * u 1 / (u 0 ^ 2 + P.a)) := by
    rw [show 1 - u 0 = (ustar 0 - u 0) + (1 - ustar 0) by ring, heq0']
    field_simp [hx.ne', hxa, hxsa]
  have ht1 : ((ustar 0 ^ 2 + P.a) / (P.a * P.β)) * ((u 1 - ustar 1) / u 1) *
      (P.β * P.s * u 0 * u 1 / (u 0 ^ 2 + P.a) - P.b * u 1 - u 1 * u 2 / (u 1 + P.d)) =
      ((ustar 0 ^ 2 + P.a) / P.a) * (u 1 - ustar 1) *
        (P.s * u 0 / (u 0 ^ 2 + P.a) - P.s * ustar 0 / (ustar 0 ^ 2 + P.a) +
          ustar 2 / (P.β * (ustar 1 + P.d)) - u 2 / (P.β * (u 1 + P.d))) := by
    have hsub : P.s * u 0 / (u 0 ^ 2 + P.a) - P.b / P.β - u 2 / (P.β * (u 1 + P.d)) =
        P.s * u 0 / (u 0 ^ 2 + P.a) - P.s * ustar 0 / (ustar 0 ^ 2 + P.a) +
          ustar 2 / (P.β * (ustar 1 + P.d)) - u 2 / (P.β * (u 1 + P.d)) := by linarith [heq1']
    rw [show ((ustar 0 ^ 2 + P.a) / (P.a * P.β)) * ((u 1 - ustar 1) / u 1) *
        (P.β * P.s * u 0 * u 1 / (u 0 ^ 2 + P.a) - P.b * u 1 - u 1 * u 2 / (u 1 + P.d)) =
      ((ustar 0 ^ 2 + P.a) / P.a) * (u 1 - ustar 1) *
        (P.s * u 0 / (u 0 ^ 2 + P.a) - P.b / P.β - u 2 / (P.β * (u 1 + P.d))) by
      field_simp [ha.ne', hβ.ne', hy.ne', hxa, hyd], hsub]
  have ht2 : (ustar 1 + P.r) * ((u 2 - ustar 2) / u 2) *
      (P.p * u 2 ^ 2 - P.q * u 2 ^ 2 / (u 1 + P.r)) =
      (P.q * u 2 / (u 1 + P.r)) * (u 1 - ustar 1) * (u 2 - ustar 2) := by
    rw [heq2']; field_simp [hz.ne', hysr, hyr]; ring
  rw [ht0, ht1, ht2]; field_simp [ha.ne', hβ.ne', hxa, hxsa, hyd, hysd, hyr]; ring

/-- Prey quadratic upper-bound coefficient
$C_x = \frac{2 s y^*}{a ({x^*}^2 + a)} + \frac{s}{2 a^2} - 1$ (`\label{cond_2}` `(i)`). -/
noncomputable def Params.lyapCoeffX (P : Params) (ustar : Fin 3 → ℝ) : ℝ :=
  2 * P.s * ustar 1 / (P.a * (ustar 0 ^ 2 + P.a)) + P.s / (2 * P.a ^ 2) - 1

lemma Params.lyapCoeffX_def (P : Params) (ustar : Fin 3 → ℝ) :
    P.lyapCoeffX ustar =
      2 * P.s * ustar 1 / (P.a * (ustar 0 ^ 2 + P.a)) + P.s / (2 * P.a ^ 2) - 1 := by
  delta Params.lyapCoeffX; rfl

@[simp] theorem Params.lyapCoeffX_apply (P : Params) (ustar : Fin 3 → ℝ) :
    P.lyapCoeffX ustar =
      2 * P.s * ustar 1 / (P.a * (ustar 0 ^ 2 + P.a)) + P.s / (2 * P.a ^ 2) - 1 :=
  Params.lyapCoeffX_def P ustar

/-- Repaired box bound $K_{yz}^{\max}(B_z) = \max\bigl(\frac{q B_z}{r},\,
\frac{{x^*}^2 + a}{a \beta d}\bigr)$ on the $(y - y^*)(z - z^*)$ cross-coefficient. -/
noncomputable def Params.lyapCrossYZMax (P : Params) (ustar : Fin 3 → ℝ) (Bz : ℝ) : ℝ :=
  max (P.q * Bz / P.r) ((ustar 0 ^ 2 + P.a) / (P.a * P.β * P.d))

lemma Params.lyapCrossYZMax_def (P : Params) (ustar : Fin 3 → ℝ) (Bz : ℝ) :
    P.lyapCrossYZMax ustar Bz =
      max (P.q * Bz / P.r) ((ustar 0 ^ 2 + P.a) / (P.a * P.β * P.d)) := by
  delta Params.lyapCrossYZMax; rfl

@[simp] theorem Params.lyapCrossYZMax_apply (P : Params) (ustar : Fin 3 → ℝ) (Bz : ℝ) :
    P.lyapCrossYZMax ustar Bz =
      max (P.q * Bz / P.r) ((ustar 0 ^ 2 + P.a) / (P.a * P.β * P.d)) :=
  Params.lyapCrossYZMax_def P ustar Bz

/-- Repaired intermediate-predator quadratic coefficient $C_y^{\mathrm{abs}}(B_z)$. -/
noncomputable def Params.lyapCoeffYBox (P : Params) (ustar : Fin 3 → ℝ) (Bz : ℝ) : ℝ :=
  (P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) / (P.a * P.β * P.d) +
    P.s / (2 * P.a ^ 2) + (1 / 2) * P.lyapCrossYZMax ustar Bz

lemma Params.lyapCoeffYBox_def (P : Params) (ustar : Fin 3 → ℝ) (Bz : ℝ) :
    P.lyapCoeffYBox ustar Bz =
      (P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) / (P.a * P.β * P.d) +
        P.s / (2 * P.a ^ 2) + (1 / 2) * P.lyapCrossYZMax ustar Bz := by
  delta Params.lyapCoeffYBox; rfl

@[simp] theorem Params.lyapCoeffYBox_apply (P : Params) (ustar : Fin 3 → ℝ) (Bz : ℝ) :
    P.lyapCoeffYBox ustar Bz =
      (P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) / (P.a * P.β * P.d) +
        P.s / (2 * P.a ^ 2) + (1 / 2) * P.lyapCrossYZMax ustar Bz :=
  Params.lyapCoeffYBox_def P ustar Bz

/-- Repaired top-predator AM-GM cross-term coefficient $C_z^{\mathrm{abs}}(B_z)$. -/
noncomputable def Params.lyapCoeffZBox (P : Params) (ustar : Fin 3 → ℝ) (Bz : ℝ) : ℝ :=
  (1 / 2) * P.lyapCrossYZMax ustar Bz

lemma Params.lyapCoeffZBox_def (P : Params) (ustar : Fin 3 → ℝ) (Bz : ℝ) :
    P.lyapCoeffZBox ustar Bz = (1 / 2) * P.lyapCrossYZMax ustar Bz := by
  delta Params.lyapCoeffZBox; rfl

@[simp] theorem Params.lyapCoeffZBox_apply (P : Params) (ustar : Fin 3 → ℝ) (Bz : ℝ) :
    P.lyapCoeffZBox ustar Bz = (1 / 2) * P.lyapCrossYZMax ustar Bz :=
  Params.lyapCoeffZBox_def P ustar Bz

/-- Verbatim printed sufficient conditions `(i)`, `(ii)`, `(iii)` of Theorem 5 in
`arXiv:2401.06734v2`. -/
def Params.GlobalStabilityCondPaper (P : Params) (ustar : Fin 3 → ℝ) : Prop :=
  let term3 := P.q / (4 * P.b * P.r * P.α *
      (P.q - P.p * (P.β + P.β / (4 * P.b) + P.r))) -
    (ustar 0 ^ 2 + P.a) / (P.a * P.β * (P.β + P.β / (4 * P.b) + P.d))
  2 * P.s * ustar 1 / (P.a * (ustar 0 ^ 2 + P.a)) + P.s / (2 * P.a ^ 2) - 1 < 0 ∧
    (P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) / (P.a * P.β * P.d) +
      P.s / (2 * P.a ^ 2) + (1 / 2) * term3 < 0 ∧
    term3 < 0

lemma Params.globalStabilityCondPaper_def (P : Params) (ustar : Fin 3 → ℝ) :
    P.GlobalStabilityCondPaper ustar =
      let term3 := P.q / (4 * P.b * P.r * P.α *
          (P.q - P.p * (P.β + P.β / (4 * P.b) + P.r))) -
        (ustar 0 ^ 2 + P.a) / (P.a * P.β * (P.β + P.β / (4 * P.b) + P.d))
      (2 * P.s * ustar 1 / (P.a * (ustar 0 ^ 2 + P.a)) + P.s / (2 * P.a ^ 2) - 1 < 0 ∧
        (P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) / (P.a * P.β * P.d) +
          P.s / (2 * P.a ^ 2) + (1 / 2) * term3 < 0 ∧
        term3 < 0) := by
  delta Params.GlobalStabilityCondPaper; rfl

@[simp, grind =] theorem Params.globalStabilityCondPaper_iff (P : Params) (ustar : Fin 3 → ℝ) :
    P.GlobalStabilityCondPaper ustar ↔
      (2 * P.s * ustar 1 / (P.a * (ustar 0 ^ 2 + P.a)) + P.s / (2 * P.a ^ 2) - 1 < 0 ∧
        (P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) / (P.a * P.β * P.d) +
          P.s / (2 * P.a ^ 2) + (1 / 2) * (P.q / (4 * P.b * P.r * P.α *
            (P.q - P.p * (P.β + P.β / (4 * P.b) + P.r))) -
          (ustar 0 ^ 2 + P.a) / (P.a * P.β * (P.β + P.β / (4 * P.b) + P.d))) < 0 ∧
        P.q / (4 * P.b * P.r * P.α * (P.q - P.p * (P.β + P.β / (4 * P.b) + P.r))) -
          (ustar 0 ^ 2 + P.a) / (P.a * P.β * (P.β + P.β / (4 * P.b) + P.d)) < 0) := by
  delta Params.GlobalStabilityCondPaper; exact Iff.rfl

/-- Repaired strict prey and intermediate-predator quadratic dissipation condition
$C_x < 0 \wedge C_y^{\mathrm{abs}}(B_z) < 0$ on $0 < x \le 1$, $0 < y$, $0 < z \le B_z$. -/
def Params.GlobalStabilityCondBox (P : Params) (ustar : Fin 3 → ℝ) (Bz : ℝ) : Prop :=
  P.lyapCoeffX ustar < 0 ∧ P.lyapCoeffYBox ustar Bz < 0

lemma Params.globalStabilityCondBox_def (P : Params) (ustar : Fin 3 → ℝ) (Bz : ℝ) :
    P.GlobalStabilityCondBox ustar Bz =
      (P.lyapCoeffX ustar < 0 ∧ P.lyapCoeffYBox ustar Bz < 0) := by
  delta Params.GlobalStabilityCondBox; rfl

@[simp, grind =] theorem Params.globalStabilityCondBox_iff (P : Params) (ustar : Fin 3 → ℝ)
    (Bz : ℝ) :
    P.GlobalStabilityCondBox ustar Bz ↔
      (P.lyapCoeffX ustar < 0 ∧ P.lyapCoeffYBox ustar Bz < 0) := by
  delta Params.GlobalStabilityCondBox; exact Iff.rfl

/-- **Repaired AM-GM upper bound on the Volterra–Goh Lyapunov derivative pairing** over any
positive box $\{u \in \mathrm{Int}(\mathbb{R}^3_+) \mid u_0 \le 1 \wedge u_2 \le B_z\}$. -/
theorem Params.IsPositive.volterraLyapunovPairing_le_on_box {P : Params} (hP : P.IsPositive)
    {ustar u : Fin 3 → ℝ} (hustar : P.IsInteriorEq ustar) (hu : u ∈ posOctant)
    {Bz : ℝ} (hBz : 0 < Bz) (hx1 : u 0 ≤ 1) (hzB : u 2 ≤ Bz) :
    P.volterraLyapunovPairing ustar u ≤
      P.lyapCoeffX ustar * (u 0 - ustar 0) ^ 2 +
        P.lyapCoeffYBox ustar Bz * (u 1 - ustar 1) ^ 2 +
        P.lyapCoeffZBox ustar Bz * (u 2 - ustar 2) ^ 2 := by
  have ha := hP.a_pos; have hβ := hP.β_pos; have hd := hP.d_pos
  have hr := hP.r_pos; have hs := hP.s_pos; have hq := hP.q_pos
  obtain ⟨_, hy_eq, ⟨hxstar0, hxstar1⟩, _, _, hzstar_eq⟩ := (isInteriorEq_iff_coords hP).mp hustar
  have hy1_pos : 0 < ustar 1 := hustar.1.2.1; have hzstar : 0 < ustar 2 := hustar.1.2.2
  have ⟨hx0, hy0, hz0⟩ := hu
  rw [hP.volterraLyapunovPairing_eq_of_isInteriorEq hustar hu]
  have hxsa_pos : 0 < ustar 0 ^ 2 + P.a := by positivity
  have haβ_pos : 0 < P.a * P.β := mul_pos ha hβ
  have ht1 : (P.s * ustar 1 * (u 0 + ustar 0) / ((u 0 ^ 2 + P.a) * (ustar 0 ^ 2 + P.a)) - 1) *
      (u 0 - ustar 0) ^ 2 ≤
      (2 * P.s * ustar 1 / (P.a * (ustar 0 ^ 2 + P.a)) - 1) * (u 0 - ustar 0) ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hd1 : P.s * ustar 1 * (u 0 + ustar 0) / ((u 0 ^ 2 + P.a) * (ustar 0 ^ 2 + P.a)) ≤
        (2 * P.s * ustar 1) / ((u 0 ^ 2 + P.a) * (ustar 0 ^ 2 + P.a)) :=
      div_le_div_of_nonneg_right (by nlinarith [mul_pos hs hy1_pos]) (by positivity)
    have hd2 : (2 * P.s * ustar 1) / ((u 0 ^ 2 + P.a) * (ustar 0 ^ 2 + P.a)) ≤
        (2 * P.s * ustar 1) / (P.a * (ustar 0 ^ 2 + P.a)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos ha hxsa_pos)
        (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (u 0)]) hxsa_pos.le)
    linarith
  have ht2 : -(P.s * u 0 * ustar 0 / (P.a * (u 0 ^ 2 + P.a))) * (u 0 - ustar 0) * (u 1 - ustar 1) ≤
      (P.s / (2 * P.a ^ 2)) * ((u 0 - ustar 0) ^ 2 + (u 1 - ustar 1) ^ 2) := by
    have hcoeff_nn : 0 ≤ P.s * u 0 * ustar 0 / (P.a * (u 0 ^ 2 + P.a)) := by positivity
    have hcoeff_le : P.s * u 0 * ustar 0 / (P.a * (u 0 ^ 2 + P.a)) ≤ P.s / P.a ^ 2 := by
      have hnum : P.s * u 0 * ustar 0 ≤ P.s := by
        nlinarith [mul_le_mul hx1 hxstar1.le hxstar0.le zero_le_one]
      have hden : P.a ^ 2 ≤ P.a * (u 0 ^ 2 + P.a) := by nlinarith [sq_nonneg (u 0)]
      exact div_le_div₀ hs.le hnum (sq_pos_of_pos ha) hden
    have hamgm : -((u 0 - ustar 0) * (u 1 - ustar 1)) ≤
        ((u 0 - ustar 0) ^ 2 + (u 1 - ustar 1) ^ 2) / 2 := by
      nlinarith [sq_nonneg ((u 0 - ustar 0) + (u 1 - ustar 1))]
    calc -(P.s * u 0 * ustar 0 / (P.a * (u 0 ^ 2 + P.a))) * (u 0 - ustar 0) * (u 1 - ustar 1)
        = (P.s * u 0 * ustar 0 / (P.a * (u 0 ^ 2 + P.a))) *
            (-((u 0 - ustar 0) * (u 1 - ustar 1))) := by ring
      _ ≤ (P.s / P.a ^ 2) * (((u 0 - ustar 0) ^ 2 + (u 1 - ustar 1) ^ 2) / 2) :=
            (mul_le_mul_of_nonneg_left hamgm hcoeff_nn).trans
              (mul_le_mul_of_nonneg_right hcoeff_le (by positivity))
      _ = (P.s / (2 * P.a ^ 2)) * ((u 0 - ustar 0) ^ 2 + (u 1 - ustar 1) ^ 2) := by ring
  have ht3 : ((ustar 0 ^ 2 + P.a) * ustar 2 / (P.a * P.β * (u 1 + P.d) * (ustar 1 + P.d))) *
      (u 1 - ustar 1) ^ 2 ≤
      ((P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) / (P.a * P.β * P.d)) * (u 1 - ustar 1) ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hysd_pos : 0 < ustar 1 + P.d := by linarith
    have hden_le : P.a * P.β * P.d * (ustar 1 + P.d) ≤
        P.a * P.β * (u 1 + P.d) * (ustar 1 + P.d) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) haβ_pos.le) hysd_pos.le
    have hstep := div_le_div_of_nonneg_left (by positivity : 0 ≤ (ustar 0 ^ 2 + P.a) * ustar 2)
      (mul_pos (mul_pos haβ_pos hd) hysd_pos) hden_le
    have hident : (ustar 0 ^ 2 + P.a) * ustar 2 / (P.a * P.β * P.d * (ustar 1 + P.d)) =
        (P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) / (P.a * P.β * P.d) := by
      rw [hzstar_eq, Params.zstarOf_def, ← hy_eq, add_comm P.a (ustar 0 ^ 2)]
      field_simp [ha.ne', hβ.ne', hd.ne', hxsa_pos.ne', hysd_pos.ne']; ring
    rwa [hident] at hstep
  have ht4 : (P.q * u 2 / (u 1 + P.r) - (ustar 0 ^ 2 + P.a) / (P.a * P.β * (u 1 + P.d))) *
      (u 1 - ustar 1) * (u 2 - ustar 2) ≤
      (1 / 2) * P.lyapCrossYZMax ustar Bz * ((u 1 - ustar 1) ^ 2 + (u 2 - ustar 2) ^ 2) := by
    set K := P.q * u 2 / (u 1 + P.r) - (ustar 0 ^ 2 + P.a) / (P.a * P.β * (u 1 + P.d))
    have hK_abs : |K| ≤ P.lyapCrossYZMax ustar Bz := by
      rw [abs_le, Params.lyapCrossYZMax_def]; refine ⟨?_, ?_⟩
      · have hpos1 : 0 ≤ P.q * u 2 / (u 1 + P.r) := by positivity
        have hle2 : (ustar 0 ^ 2 + P.a) / (P.a * P.β * (u 1 + P.d)) ≤
            (ustar 0 ^ 2 + P.a) / (P.a * P.β * P.d) :=
          div_le_div_of_nonneg_left hxsa_pos.le (mul_pos haβ_pos hd)
            (mul_le_mul_of_nonneg_left (by linarith) haβ_pos.le)
        linarith [le_max_right (P.q * Bz / P.r) ((ustar 0 ^ 2 + P.a) / (P.a * P.β * P.d))]
      · have hpos2 : 0 ≤ (ustar 0 ^ 2 + P.a) / (P.a * P.β * (u 1 + P.d)) := by positivity
        have hle1 : P.q * u 2 / (u 1 + P.r) ≤ P.q * Bz / P.r :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzB hq.le)
            (by positivity : 0 ≤ u 1 + P.r)).trans
            (div_le_div_of_nonneg_left (mul_nonneg hq.le hBz.le) hr (by linarith))
        linarith [le_max_left (P.q * Bz / P.r) ((ustar 0 ^ 2 + P.a) / (P.a * P.β * P.d))]
    have hamgm : |(u 1 - ustar 1) * (u 2 - ustar 2)| ≤
        ((u 1 - ustar 1) ^ 2 + (u 2 - ustar 2) ^ 2) / 2 := by
      rw [abs_mul]; nlinarith only [(sq_abs (u 1 - ustar 1)).symm,
        (sq_abs (u 2 - ustar 2)).symm, sq_nonneg (|u 1 - ustar 1| - |u 2 - ustar 2|)]
    have hKmax_nn : 0 ≤ P.lyapCrossYZMax ustar Bz :=
      (div_nonneg (mul_nonneg hq.le hBz.le) hr.le).trans (le_max_left _ _)
    calc K * (u 1 - ustar 1) * (u 2 - ustar 2)
        ≤ |K * ((u 1 - ustar 1) * (u 2 - ustar 2))| := by rw [← mul_assoc]; exact le_abs_self _
      _ = |K| * |(u 1 - ustar 1) * (u 2 - ustar 2)| := abs_mul _ _
      _ ≤ P.lyapCrossYZMax ustar Bz * (((u 1 - ustar 1) ^ 2 + (u 2 - ustar 2) ^ 2) / 2) :=
            mul_le_mul hK_abs hamgm (abs_nonneg _) hKmax_nn
      _ = (1 / 2) * P.lyapCrossYZMax ustar Bz * ((u 1 - ustar 1) ^ 2 + (u 2 - ustar 2) ^ 2) := by
            ring
  rw [Params.lyapCoeffX_def, Params.lyapCoeffYBox_def, Params.lyapCoeffZBox_def]; linarith

/-- **Universal positivity of the repaired box coefficients at any interior equilibrium**:
$C_y^{\mathrm{abs}}(B_z) > 0$ and $C_z^{\mathrm{abs}}(B_z) > 0$ for all $B_z \in \mathbb{R}$. -/
theorem Params.IsPositive.lyapCoeffYBox_pos_of_isInteriorEq {P : Params} (hP : P.IsPositive)
    {ustar : Fin 3 → ℝ} (hustar : P.IsInteriorEq ustar) (Bz : ℝ) :
    0 < P.lyapCoeffYBox ustar Bz ∧ 0 < P.lyapCoeffZBox ustar Bz ∧
      ¬ P.GlobalStabilityCondBox ustar Bz := by
  have ha := hP.a_pos; have hβ := hP.β_pos; have hd := hP.d_pos; have hs := hP.s_pos
  obtain ⟨_, heq1, _⟩ := Params.isEquilibrium_iff_coords.mp hustar.2
  have hxsa_pos : 0 < ustar 0 ^ 2 + P.a := by positivity
  have hysd_pos : 0 < ustar 1 + P.d := by linarith [hustar.1.2.1]
  have hmul : (P.c * ustar 0 * ustar 1 / (ustar 0 ^ 2 + P.a) - P.b * ustar 1 -
      ustar 1 * ustar 2 / (ustar 1 + P.d)) * ((ustar 0 ^ 2 + P.a) * (ustar 1 + P.d)) = 0 := by
    rw [heq1, zero_mul]
  have hprod : ustar 1 * ((P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) * (ustar 1 + P.d) -
      ustar 2 * (ustar 0 ^ 2 + P.a)) = 0 := by
    linear_combination (norm := (field_simp; ring)) hmul
  have hnum_pos : 0 < P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a) := by
    have heq_cb : (P.c * ustar 0 - P.b * (ustar 0 ^ 2 + P.a)) * (ustar 1 + P.d) =
        ustar 2 * (ustar 0 ^ 2 + P.a) := by
      linarith [(mul_eq_zero.mp hprod).resolve_left hustar.1.2.1.ne']
    have hpos : 0 < ustar 2 * (ustar 0 ^ 2 + P.a) := mul_pos hustar.1.2.2 hxsa_pos
    nlinarith
  have hcross_pos : 0 < P.lyapCrossYZMax ustar Bz :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hY : 0 < P.lyapCoeffYBox ustar Bz := by rw [Params.lyapCoeffYBox_def]; positivity
  refine ⟨hY, by rw [Params.lyapCoeffZBox_def]; positivity,
    fun h ↦ by rw [Params.globalStabilityCondBox_def] at h; linarith [h.2, hY]⟩

/-- **Universal non-dissipativity of the paper's Volterra–Goh pairing near $E^*$**:
on every open neighborhood `U` of `ustar`, `P.volterraLyapunovPairing ustar` takes strictly
positive values at $(x^*, y^* + \delta, z^*)$. -/
theorem Params.IsPositive.not_volterraLyapunovPairing_nonpos_on_nhds_of_isInteriorEq
    {P : Params} (hP : P.IsPositive) {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {ustar : Fin 3 → ℝ} (hustar : P.IsInteriorEq ustar) (hustar_U : ustar ∈ U) :
    ∃ u ∈ U ∩ posOctant, 0 < P.volterraLyapunovPairing ustar u := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hustar_U)
  let δ : ℝ := r / 2; have hδ : 0 < δ := half_pos hr
  let u : Fin 3 → ℝ := ![ustar 0, ustar 1 + δ, ustar 2]
  have hu_ball : u ∈ Metric.ball ustar r := by
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
    intro i; fin_cases i
    · simp [u, hr]
    · simp [u, δ, Real.norm_eq_abs, abs_of_pos hr, half_lt_self hr]
    · simp [u, hr]
  have hu_pos : u ∈ posOctant := by
    simp only [u, mem_posOctant_iff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact ⟨hustar.1.1, by linarith [hustar.1.2.1], hustar.1.2.2⟩
  refine ⟨u, ⟨hball hu_ball, hu_pos⟩, ?_⟩
  rw [hP.volterraLyapunovPairing_eq_of_isInteriorEq hustar hu_pos]
  change 0 < (P.s * ustar 1 * (ustar 0 + ustar 0) /
        ((ustar 0 ^ 2 + P.a) * (ustar 0 ^ 2 + P.a)) - 1) * (ustar 0 - ustar 0) ^ 2 -
      (P.s * ustar 0 * ustar 0 / (P.a * (ustar 0 ^ 2 + P.a))) *
        (ustar 0 - ustar 0) * (ustar 1 + δ - ustar 1) +
      ((ustar 0 ^ 2 + P.a) * ustar 2 / (P.a * P.β * (ustar 1 + δ + P.d) * (ustar 1 + P.d))) *
        (ustar 1 + δ - ustar 1) ^ 2 +
      (P.q * ustar 2 / (ustar 1 + δ + P.r) -
        (ustar 0 ^ 2 + P.a) / (P.a * P.β * (ustar 1 + δ + P.d))) *
        (ustar 1 + δ - ustar 1) * (ustar 2 - ustar 2)
  have ha := hP.a_pos; have hβ := hP.β_pos; have hd := hP.d_pos
  have hy1 := hustar.1.2.1; have hz1 := hustar.1.2.2
  have hterm : 0 < ((ustar 0 ^ 2 + P.a) * ustar 2 /
      (P.a * P.β * (ustar 1 + δ + P.d) * (ustar 1 + P.d))) * δ ^ 2 := by positivity
  linarith [hterm]


end Papers.arxiv_2401_06734

end
