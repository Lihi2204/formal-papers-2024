module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v2),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02785.ResidualConsistency
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Discrete Operator Consistency for the Price-Formation MFG

This module formalizes Section 7.2 Part 1 (Lemma 7.6 `\label{lem:consistency}`, lines 1521–1584)
and the cross-term Fokker–Planck consistency needed for Proposition 7.7 (`\label{prop:convergence}`,
lines 1603–1640) of `arXiv:2403.02785v2`, proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_02785.tendsto_discreteFPRes_gridLipschitz_pairing`: cross-term pairing
  consistency for discrete Fokker–Planck residuals against uniformly grid-Lipschitz sequences
  converging uniformly on compact sets.
* `Papers.arxiv_2403_02785.continuousWeakPairing_zero_eq`,
  `Papers.arxiv_2403_02785.tendsto_discreteMFGPairing_self_consistency`: Lemma 7.6 full
  discrete-to-continuous self-pairing consistency.
* `Papers.arxiv_2403_02785.exists_consistency_witness`: joint non-degenerate witness.

## Source correspondence

* Section 7.2, Lemma `\label{lem:consistency}` (lines 1525–1584) and Proposition
  `\label{prop:convergence}` consistency steps (lines 1603–1640).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2403_02785

open MeasureTheory

/-! ### Section 1: Cross-Term Fokker–Planck Consistency for Grid-Lipschitz Sequences -/

private lemma fp_control_swap_le {ρ h R R_α M_m L_z η_c : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hh : 0 < h) (hR : 0 ≤ R) (hRα : 0 ≤ R_α)
    (hM_m : 0 ≤ M_m) (hLz : 0 ≤ L_z) (hηc : 0 ≤ η_c)
    {m : ℕ → ℤ → ℝ} {z : ℤ → ℝ} {μ : ℕ → ℤ → ProbabilityMeasure ℝ} {αDet : ℕ → ℤ → ℝ} {k : ℕ}
    (hm_supp : ∀ l, ∀ j : ℤ, R < |gridX ρ j| → m l j = 0)
    (hm_bd : ∀ j : ℤ, |gridX ρ j| ≤ R → |m k j| ≤ M_m)
    (hz_lip : ∀ i₁ i₂ : ℤ, |z i₁ - z i₂| ≤ L_z * |gridX ρ i₁ - gridX ρ i₂|)
    (hμ_supp : ∀ j : ℤ, ((μ k j : Measure ℝ) (Set.Icc (-R_α) R_α)ᶜ) = 0)
    (hα_bd : ∀ j : ℤ, |αDet k j| ≤ R_α)
    (hctrl : ∀ j : ℤ, |gridX ρ j| ≤ R → (∫ α, |α - αDet k j| ∂(μ k j : Measure ℝ)) ≤ η_c) :
    |ρ * (∑' i : ℤ, (discreteFPRes ρ h m μ k i / h) * z i) -
      ρ * (∑' i : ℤ, (discreteFPRes ρ h m (diracControlSelection αDet) k i / h) * z i)| ≤
      (2 * R + 3) * M_m * (L_z * η_c) := by
  have hdet_supp : ∀ j : ℤ,
      ((diracControlSelection αDet k j : Measure ℝ) (Set.Icc (-R_α) R_α)ᶜ) = 0 := fun j ↦ by
    rw [coe_diracControlSelection, Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl]
    have hmem : αDet k j ∈ Set.Icc (-R_α) R_α := abs_le.mp (hα_bd j); simp [hmem]
  rw [fpRes_duality_eq hρ hh hRα hm_supp hμ_supp, fpRes_duality_eq hρ hh hRα hm_supp hdet_supp]
  let err : ℤ → ℝ := fun i ↦
    ((∫ α, p1Interp ρ z (charFoot ρ h i α) ∂(diracControlSelection αDet k i : Measure ℝ)) -
      (∫ α, p1Interp ρ z (charFoot ρ h i α) ∂(μ k i : Measure ℝ))) / h
  have hdiff_eq : (∑' i : ℤ, (((m (k + 1) i - m k i) / h) * z i -
        m k i * (((∫ α, p1Interp ρ z (charFoot ρ h i α) ∂(μ k i : Measure ℝ)) - z i) / h)) * ρ) -
      (∑' i : ℤ, (((m (k + 1) i - m k i) / h) * z i -
        m k i * (((∫ α, p1Interp ρ z (charFoot ρ h i α)
          ∂(diracControlSelection αDet k i : Measure ℝ)) - z i) / h)) * ρ) =
      ∑' i : ℤ, (err i * m k i) * ρ := by
    rw [tsum_eq_sum_ceil_Icc hρ _ fun j hj ↦ by rw [hm_supp _ j hj, hm_supp _ j hj]; ring,
      tsum_eq_sum_ceil_Icc hρ _ fun j hj ↦ by rw [hm_supp _ j hj, hm_supp _ j hj]; ring,
      tsum_eq_sum_ceil_Icc hρ _ fun j hj ↦ by rw [hm_supp _ j hj, mul_zero, zero_mul],
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [err]; ring
  rw [hdiff_eq]
  have herr_bd : ∀ i : ℤ, |gridX ρ i| ≤ R → |err i * m k i| ≤ M_m * (L_z * η_c) := fun i hi ↦ by
    have hp_int : Integrable (fun α ↦ p1Interp ρ z (charFoot ρ h i α)) (μ k i : Measure ℝ) :=
      integrable_of_continuous_of_support
        ((continuous_p1Interp hρ z).comp
          (show Continuous (charFoot ρ h i) by rw [charFoot_def]; fun_prop)) (hμ_supp i)
    have hint_abs := (integrable_of_continuous_of_support continuous_id' (hμ_supp i)).sub
      (integrable_const (αDet k i)) |>.abs
    have hnum_eq : p1Interp ρ z (charFoot ρ h i (αDet k i)) -
        (∫ α, p1Interp ρ z (charFoot ρ h i α) ∂(μ k i : Measure ℝ)) =
        ∫ α, (p1Interp ρ z (charFoot ρ h i (αDet k i)) - p1Interp ρ z (charFoot ρ h i α))
          ∂(μ k i : Measure ℝ) := by
      rw [integral_sub (integrable_const _) hp_int, integral_const]; simp [Measure.real]
    have hpt_le : ∀ α : ℝ,
        |p1Interp ρ z (charFoot ρ h i (αDet k i)) - p1Interp ρ z (charFoot ρ h i α)| ≤
          L_z * h * |α - αDet k i| := fun α ↦ by
      have hp := abs_p1Interp_sub_le_of_gridLipschitz hρ hz_lip
        (charFoot ρ h i (αDet k i)) (charFoot ρ h i α)
      rw [charFoot_apply, charFoot_apply, show (gridX ρ i + h * αDet k i) - (gridX ρ i + h * α) =
        -(h * (α - αDet k i)) by ring, abs_neg, abs_mul, abs_of_pos hh] at hp
      rw [charFoot_apply, charFoot_apply]; exact hp.trans_eq (by ring)
    have herr_i : |err i| ≤ L_z * η_c := by
      dsimp only [err]; rw [integral_diracControlSelection, hnum_eq, abs_div, abs_of_pos hh,
        div_le_iff₀ hh]
      have h1 : |∫ α, (p1Interp ρ z (charFoot ρ h i (αDet k i)) - p1Interp ρ z (charFoot ρ h i α))
          ∂(μ k i : Measure ℝ)| ≤ ∫ α, (L_z * h * |α - αDet k i|) ∂(μ k i : Measure ℝ) :=
        abs_integral_le_integral_abs.trans
          (integral_mono ((integrable_const _).sub hp_int).abs
            (hint_abs.const_mul (L_z * h)) hpt_le)
      rw [integral_const_mul] at h1
      exact h1.trans
        ((mul_le_mul_of_nonneg_left (hctrl i hi) (mul_nonneg hLz hh.le)).trans_eq (by ring))
    rw [abs_mul, mul_comm M_m]
    exact mul_le_mul herr_i (hm_bd i hi) (abs_nonneg _) (mul_nonneg hLz hηc)
  exact (abs_tsum_compact_le hρ hρ1 hR (by positivity)
    (fun i hi ↦ by rw [hm_supp k i hi, mul_zero]) herr_bd).trans_eq (by ring)

private lemma detFPRes_l1_bound {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T R : ℝ} {m u : ℝ → ℝ → ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hm : ContDiff ℝ 2 (Function.uncurry m)) (hm_supp : ∀ t x : ℝ, R < |x| → m x t = 0)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0)) :
    let αDet := fun n k j ↦ -deriv (H (gridX (ρ n) j))
      (ϖ (gridT (h n) k) + deriv (fun y ↦ u y (gridT (h n) k)) (gridX (ρ n) j))
    ∃ M_det ≥ 0, ∀ᶠ n in Filter.atTop, ∀ k < N n,
      (∀ i : ℤ, R + 2 < |gridX (ρ n) i| →
        discreteFPRes (ρ n) (h n) (fun k' j ↦ m (gridX (ρ n) j) (gridT (h n) k'))
          (diracControlSelection (αDet n)) k i = 0) ∧
      (∀ i : ℤ, |gridX (ρ n) i| ≤ R + 2 →
        |discreteFPRes (ρ n) (h n) (fun k' j ↦ m (gridX (ρ n) j) (gridT (h n) k'))
          (diracControlSelection (αDet n)) k i / h n| ≤ M_det) := by
  intro αDet
  let aFun : ℝ → ℝ → ℝ := fun x t ↦
    smoothSpatialCutoff R x * (-deriv (H x) (ϖ t + deriv (fun y ↦ u y t) x))
  have ha_c1 : ContDiff ℝ 1 (Function.uncurry aFun) :=
    (((contDiff_two_smoothSpatialCutoff R).of_le (by norm_cast)).comp contDiff_fst).mul
      (flux_c1_and_cont hLeg hϖ hu).neg
  have ha_supp : ∀ t x : ℝ, R + 1 < |x| → aFun x t = 0 := fun t x hx ↦ by
    dsimp only [aFun]; rw [smoothSpatialCutoff_of_add_one_le_abs hx.le, zero_mul]
  have hax_supp : ∀ t x : ℝ, R + 1 < |x| → deriv (fun y ↦ aFun y t) x = 0 :=
    fun t x hx ↦ deriv_eq_zero_of_abs_gt (ha_supp t) hx
  obtain ⟨M_a, _, ha_bd⟩ := compact_supp_bound (T := T) ha_c1.continuous ha_supp
  obtain ⟨L_a, hLa0, hax_bd⟩ :=
    compact_supp_bound (T := T) (partial_x_continuous_of_c1 ha_c1) hax_supp
  have hm_x_supp : ∀ t x : ℝ, R < |x| → deriv (fun y ↦ m y t) x = 0 :=
    fun t x hx ↦ deriv_eq_zero_of_abs_gt (hm_supp t) hx
  have hm_xx_supp : ∀ t x : ℝ, R < |x| → iteratedDeriv 2 (fun y ↦ m y t) x = 0 :=
    fun t x hx ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact deriv_eq_zero_of_abs_gt (hm_x_supp t) hx
  have hmt_supp : ∀ t x : ℝ, R < |x| → deriv (fun s ↦ m x s) t = 0 := fun t x hx ↦ by
    rw [funext fun s ↦ hm_supp s x hx, deriv_const]
  obtain ⟨M_m, _, hm_bd⟩ := compact_supp_bound (T := T) hm.continuous hm_supp
  obtain ⟨M_mx, hMmx0, hmx_bd⟩ := compact_supp_bound (T := T)
    (partial_x_contDiff hm).continuous hm_x_supp
  obtain ⟨M_mxx, _, hmxx_bd⟩ := compact_supp_bound (T := T) (partial_xx_continuous hm) hm_xx_supp
  obtain ⟨M_mt, _, hmt_bd⟩ :=
    compact_supp_bound (T := T) (partial_t_contDiff hm).continuous hmt_supp
  let M_det : ℝ := M_mt + M_mx * (M_a + 1) + (1 / 8) * M_mxx + 18 * L_a * M_m
  refine ⟨M_det, by positivity, ?_⟩
  filter_upwards [(tendsto_order.mp hρ0).2 1 zero_lt_one,
    (tendsto_order.mp hh0).2 (1 / (M_a + 1)) (by positivity),
    (tendsto_order.mp hh0).2 (1 / (2 * (L_a + 1))) (by positivity),
    (tendsto_order.mp hratio).2 1 zero_lt_one] with n hρ1 hh_Ma hh_La hrat1 k hk
  have hhMa1 : h n * (M_a + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hh_Ma
  have hhLa_half : h n * L_a ≤ 1 / 2 := by
    have h1 : h n * (2 * (L_a + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hh_La
    nlinarith [hh n, hLa0]
  set t₀ := gridT (h n) k
  have ht₀ := gridT_mem_Icc (hh n) (hNh n) hk.le
  let a : ℝ → ℝ := fun x ↦ aFun x t₀
  have ha_lip : ∀ x₁ x₂ : ℝ, |a x₁ - a x₂| ≤ L_a * |x₁ - x₂| := fun x₁ x₂ ↦ by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le (f := a)
      (fun z _ ↦ (hasDerivAt_slice_x ha_c1 z t₀).differentiableAt)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hax_bd t₀ ht₀ z) trivial trivial
  have hterm_eq : ∀ i j : ℤ,
      (∫ α, p1Basis (ρ n) i (charFoot (ρ n) (h n) j α)
        ∂(diracControlSelection (αDet n) k j : Measure ℝ)) * m (gridX (ρ n) j) t₀ =
      p1Basis (ρ n) i (gridX (ρ n) j + h n * a (gridX (ρ n) j)) * m (gridX (ρ n) j) t₀ := by
    intro i j; rw [integral_diracControlSelection, charFoot_apply]
    rcases le_or_gt |gridX (ρ n) j| R with hj | hj
    · dsimp only [a, aFun, αDet]; rw [smoothSpatialCutoff_of_abs_le hj, one_mul]
    · rw [hm_supp _ _ hj, mul_zero, mul_zero]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [discreteFPRes_apply, hm_supp _ _ (by linarith), sub_eq_zero]
    symm; convert tsum_zero with j; rw [hterm_eq i j]
    rcases le_or_gt |gridX (ρ n) j| R with hj | hj
    · have hfoot : |gridX (ρ n) j + h n * a (gridX (ρ n) j)| ≤ R + 1 := by
        have h1 : |h n * a (gridX (ρ n) j)| ≤ 1 := by
          rw [abs_mul, abs_of_pos (hh n)]
          have := mul_le_mul_of_nonneg_left (ha_bd t₀ ht₀ (gridX (ρ n) j)) (hh n).le
          dsimp only [a]; nlinarith [hh n, hhMa1]
        linarith [abs_add_le (gridX (ρ n) j) (h n * a (gridX (ρ n) j))]
      have hdist : ρ n ≤ |(gridX (ρ n) j + h n * a (gridX (ρ n) j)) - gridX (ρ n) i| := by
        have htri := abs_sub_abs_le_abs_sub
          (gridX (ρ n) i) (gridX (ρ n) j + h n * a (gridX (ρ n) j))
        rw [abs_sub_comm] at htri; linarith
      rw [p1Basis_eq_zero_of_abs_ge (hρ n) hdist, zero_mul]
    · rw [hm_supp _ _ hj, mul_zero]
  · set x_i := gridX (ρ n) i; let R_a : ℝ := M_a + 1
    have hRa_pos : 0 < R_a := by dsimp [R_a]; positivity
    let ψ : ℝ → ℝ := fun z ↦ z + h n * a z
    have hψ_cont : Continuous ψ := continuous_id'.add
      (continuous_const.mul (ha_c1.continuous.comp (continuous_id'.prodMk continuous_const)))
    have hψ_lo : ψ (x_i - h n * R_a) ≤ x_i := by
      dsimp only [ψ, a]; have hbd := (abs_le.mp (ha_bd t₀ ht₀ (x_i - h n * R_a))).2
      dsimp only [R_a] at *; nlinarith [hh n]
    have hψ_hi : x_i ≤ ψ (x_i + h n * R_a) := by
      dsimp only [ψ, a]; have hbd := (abs_le.mp (ha_bd t₀ ht₀ (x_i + h n * R_a))).1
      dsimp only [R_a] at *; nlinarith [hh n]
    obtain ⟨z_i, hz_mem, hz_eq⟩ := intermediate_value_Icc
      (by nlinarith [hh n, hRa_pos] : x_i - h n * R_a ≤ x_i + h n * R_a)
      hψ_cont.continuousOn ⟨hψ_lo, hψ_hi⟩
    have hz_dist : |x_i - z_i| ≤ h n * R_a :=
      abs_le.mpr ⟨by linarith [hz_mem.2], by linarith [hz_mem.1]⟩
    have hz_step : h n * a z_i = x_i - z_i := by dsimp only [ψ] at hz_eq; linarith
    have hbasis_shift : ∀ j : ℤ,
        p1Basis (ρ n) i (gridX (ρ n) j + h n * a z_i) = p1Basis (ρ n) j z_i := fun j ↦ by
      rw [hz_step, p1Basis_apply, p1Basis_apply,
        show gridX (ρ n) j + (x_i - z_i) - x_i = -(z_i - gridX (ρ n) j) by ring, abs_neg]
    have hsum_zi : (∑' j : ℤ,
          p1Basis (ρ n) i (gridX (ρ n) j + h n * a z_i) * m (gridX (ρ n) j) t₀) =
        p1Interp (ρ n) (fun j ↦ m (gridX (ρ n) j) t₀) z_i := by
      rw [p1Interp_apply]; exact tsum_congr fun j ↦ by rw [hbasis_shift j, mul_comm]
    let q : ℤ := ⌊z_i / ρ n⌋; let S_z : Finset ℤ := Finset.Icc (q - 2) (q + 3)
    have hq_lo : (q : ℝ) * ρ n ≤ z_i := (le_div_iff₀ (hρ n)).mp (Int.floor_le _)
    have hq_hi : z_i < ((q : ℝ) + 1) * ρ n := (div_lt_iff₀ (hρ n)).mp (Int.lt_floor_add_one _)
    have hB_out : ∀ j ∉ S_z, p1Basis (ρ n) i (gridX (ρ n) j + h n * a (gridX (ρ n) j)) = 0 ∧
        p1Basis (ρ n) i (gridX (ρ n) j + h n * a z_i) = 0 := fun j hj ↦ by
      simp only [S_z, Finset.mem_Icc, not_and_or, not_le] at hj
      have hj_dist : 2 * ρ n ≤ |gridX (ρ n) j - z_i| := by
        rw [gridX_apply]; rcases hj with hlt | hgt
        · have hj_le : (j : ℝ) ≤ (q : ℝ) - 3 := by exact_mod_cast (by omega : j ≤ q - 3)
          rw [abs_of_nonpos (by nlinarith [hρ n])]; nlinarith [hρ n]
        · have hj_ge : (q : ℝ) + 4 ≤ (j : ℝ) := by exact_mod_cast (by omega : q + 4 ≤ j)
          rw [abs_of_nonneg (by nlinarith [hρ n])]; nlinarith [hρ n]
      have hd1 : ρ n ≤ |(gridX (ρ n) j + h n * a (gridX (ρ n) j)) - x_i| := by
        rw [show (gridX (ρ n) j + h n * a (gridX (ρ n) j)) - x_i =
          (gridX (ρ n) j - z_i) + h n * (a (gridX (ρ n) j) - a z_i) by linarith [hz_step]]
        have htri := abs_sub_abs_le_abs_sub (gridX (ρ n) j - z_i)
          (-(h n * (a (gridX (ρ n) j) - a z_i)))
        rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos (hh n)] at htri
        have hlip_j := mul_le_mul_of_nonneg_left (ha_lip (gridX (ρ n) j) z_i) (hh n).le
        have hhalf := mul_le_mul_of_nonneg_right hhLa_half (abs_nonneg (gridX (ρ n) j - z_i))
        linarith
      have hd2 : ρ n ≤ |(gridX (ρ n) j + h n * a z_i) - x_i| := by
        rw [hz_step, show gridX (ρ n) j + (x_i - z_i) - x_i = gridX (ρ n) j - z_i by ring]
        linarith [hρ n]
      exact ⟨p1Basis_eq_zero_of_abs_ge (hρ n) hd1, p1Basis_eq_zero_of_abs_ge (hρ n) hd2⟩
    have hsplit_sum : (∑' j : ℤ, p1Basis (ρ n) i (gridX (ρ n) j + h n * a (gridX (ρ n) j)) *
          m (gridX (ρ n) j) t₀) - p1Interp (ρ n) (fun j ↦ m (gridX (ρ n) j) t₀) z_i =
        ∑ j ∈ S_z, (p1Basis (ρ n) i (gridX (ρ n) j + h n * a (gridX (ρ n) j)) -
          p1Basis (ρ n) i (gridX (ρ n) j + h n * a z_i)) * m (gridX (ρ n) j) t₀ := by
      rw [← hsum_zi, tsum_eq_sum (s := S_z) fun j hj ↦ by rw [(hB_out j hj).1, zero_mul],
        tsum_eq_sum (s := S_z) fun j hj ↦ by rw [(hB_out j hj).2, zero_mul],
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hB_le : |∑ j ∈ S_z, (p1Basis (ρ n) i (gridX (ρ n) j + h n * a (gridX (ρ n) j)) -
          p1Basis (ρ n) i (gridX (ρ n) j + h n * a z_i)) * m (gridX (ρ n) j) t₀| ≤
        18 * L_a * M_m * h n := by
      have hterm_le : ∀ j ∈ S_z, |(p1Basis (ρ n) i (gridX (ρ n) j + h n * a (gridX (ρ n) j)) -
          p1Basis (ρ n) i (gridX (ρ n) j + h n * a z_i)) * m (gridX (ρ n) j) t₀| ≤
          3 * L_a * M_m * h n := fun j hj ↦ by
        simp only [S_z, Finset.mem_Icc] at hj
        have hj_lo : ((q : ℝ) - 2) * ρ n ≤ gridX (ρ n) j := by
          rw [gridX_apply]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.1) (hρ n).le
        have hj_hi : gridX (ρ n) j ≤ ((q : ℝ) + 3) * ρ n := by
          rw [gridX_apply]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.2) (hρ n).le
        have hj_z : |gridX (ρ n) j - z_i| ≤ 3 * ρ n := abs_le.mpr ⟨by linarith, by linarith⟩
        have hb := abs_p1Basis_sub_le (hρ n) i
          (gridX (ρ n) j + h n * a (gridX (ρ n) j)) (gridX (ρ n) j + h n * a z_i)
        rw [show (gridX (ρ n) j + h n * a (gridX (ρ n) j)) - (gridX (ρ n) j + h n * a z_i) =
          h n * (a (gridX (ρ n) j) - a z_i) by ring, abs_mul, abs_of_pos (hh n)] at hb
        have hb' : |p1Basis (ρ n) i (gridX (ρ n) j + h n * a (gridX (ρ n) j)) -
            p1Basis (ρ n) i (gridX (ρ n) j + h n * a z_i)| ≤ 3 * L_a * h n := by
          have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((ha_lip _ _).trans (mul_le_mul_of_nonneg_left hj_z hLa0)) (hh n).le) (hρ n).le
          exact hb.trans (h1.trans_eq (by have := (hρ n).ne'; field_simp))
        rw [abs_mul]
        exact (mul_le_mul hb' (hm_bd t₀ ht₀ _) (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) hLa0) (hh n).le)).trans_eq (by ring)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_le).trans ?_)
      rw [Finset.sum_const, show S_z.card = 6 by dsimp [S_z]; rw [Int.card_Icc]; omega,
        nsmul_eq_mul]; push_cast; linarith
    have hmt_step := slice_time_lip (hm.of_le (by norm_cast)) (hh n) (hNh n) hk hmt_bd x_i
    have hmx_step : |m x_i t₀ - m z_i t₀| ≤ M_mx * (h n * R_a) :=
      (slice_lip_of_deriv_bound hm hmx_bd ht₀ x_i z_i).trans
        (mul_le_mul_of_nonneg_left hz_dist hMmx0)
    have hp1_m := abs_p1Interp_sub_le_c2 (hρ n) (hm.comp (contDiff_id.prodMk contDiff_const))
      (hmxx_bd t₀ ht₀) z_i
    rw [discreteFPRes_apply, funext (hterm_eq i), abs_div, abs_of_pos (hh n), div_le_iff₀ (hh n)]
    have hfull_eq : m x_i (gridT (h n) (k + 1)) - (∑' j : ℤ, p1Basis (ρ n) i
        (gridX (ρ n) j + h n * a (gridX (ρ n) j)) * m (gridX (ρ n) j) t₀) =
        (m x_i (gridT (h n) (k + 1)) - m x_i t₀) + (m x_i t₀ - m z_i t₀) -
          (p1Interp (ρ n) (fun j ↦ m (gridX (ρ n) j) t₀) z_i - m z_i t₀) -
          ((∑' j : ℤ, p1Basis (ρ n) i (gridX (ρ n) j + h n * a (gridX (ρ n) j)) *
            m (gridX (ρ n) j) t₀) - p1Interp (ρ n) (fun j ↦ m (gridX (ρ n) j) t₀) z_i) := by ring
    rw [hfull_eq, hsplit_sum]
    have hrat_h : (ρ n) ^ 2 ≤ h n := (div_le_one (hh n)).mp hrat1.le
    have hp1_m' : |p1Interp (ρ n) (fun j ↦ m (gridX (ρ n) j) t₀) z_i - m z_i t₀| ≤
        (1 / 8) * M_mxx * h n := hp1_m.trans (mul_le_mul_of_nonneg_left hrat_h (by positivity))
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hmt_step hmx_step)) hp1_m')) hB_le) |>.trans_eq ?_
    dsimp only [M_det, R_a]; ring

/-- Cross-term pairing consistency of `discreteFPRes` against any sequence `wSeq` of uniformly
spatially grid-Lipschitz functions converging uniformly on compact sets to a continuous `wLim`. -/
theorem tendsto_discreteFPRes_gridLipschitz_pairing {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T M_ux R L_w : ℝ} {m u wLim : ℝ → ℝ → ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {μSeq : ℕ → ℕ → ℤ → ProbabilityMeasure ℝ} {wSeq : ℕ → ℕ → ℤ → ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hm : ContDiff ℝ 2 (Function.uncurry m)) (hm_supp : ∀ t x : ℝ, R < |x| → m x t = 0)
    (hR : 0 < R) (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) (hT : 0 < T)
    (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u y t) x| ≤ M_ux)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hμ : ∀ n, IsRelaxedControlSelection l₀ V (ρ n) (h n) (N n)
      (fun k i ↦ u (gridX (ρ n) i) (gridT (h n) k)) (fun k ↦ ϖ (gridT (h n) k)) (μSeq n))
    (hw_lip : ∀ n, ∀ k ≤ N n, ∀ i j : ℤ,
      |wSeq n k i - wSeq n k j| ≤ L_w * |gridX (ρ n) i - gridX (ρ n) j|)
    (hw_lim : ∀ K > 0, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ k ≤ N n, ∀ i : ℤ,
      |gridX (ρ n) i| ≤ K → |wSeq n k i - wLim (gridX (ρ n) i) (gridT (h n) k)| < ε)
    (hw_cont : Continuous (Function.uncurry wLim)) :
    Filter.Tendsto
      (fun n ↦ ∑ k ∈ Finset.range (N n), h n * ((ρ n) * ∑' i : ℤ,
        (discreteFPRes (ρ n) (h n) (fun k' j ↦ m (gridX (ρ n) j) (gridT (h n) k'))
            (μSeq n) k i / h n) * wSeq n (k + 1) i))
      Filter.atTop
      (nhds (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m u ϖ x t * wLim x t)) := by
  let flux : ℝ → ℝ → ℝ := fun x t ↦ deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x) * m x t
  have hflux_c1 : ContDiff ℝ 1 (Function.uncurry flux) :=
    (flux_c1_and_cont hLeg hϖ hu).mul (hm.of_le (by norm_cast))
  have hfp_cont : Continuous (Function.uncurry fun x t ↦ continuousFPResidual H m u ϖ x t) := by
    have heq : (Function.uncurry fun x t ↦ continuousFPResidual H m u ϖ x t) =
        fun z : ℝ × ℝ ↦ deriv (fun s ↦ m z.1 s) z.2 - deriv (fun y ↦ flux y z.2) z.1 := by
      ext ⟨x, t⟩; rfl
    rw [heq]; exact (partial_t_contDiff hm).continuous.sub (partial_x_continuous_of_c1 hflux_c1)
  have hfp_supp : ∀ t x : ℝ, R < |x| → continuousFPResidual H m u ϖ x t = 0 := fun t x hx ↦ by
    rw [continuousFPResidual_apply, funext fun s ↦ hm_supp s x hx, deriv_const,
      deriv_eq_zero_of_abs_gt (fun y hy ↦ by rw [hm_supp t y hy, mul_zero]) hx, sub_self]
  obtain ⟨M_fp, hMfp0, hfp_bd⟩ := compact_supp_bound (T := T) hfp_cont hfp_supp
  obtain ⟨M_m, hMm0, hm_bd⟩ := compact_supp_bound (T := T) hm.continuous hm_supp
  obtain ⟨R_α, hRα_pos, hfb_bd, hcoerc⟩ := sampled_coercive_bound hLeg hu hϖ hT hu_dx
  let αDet := fun n k j ↦ -deriv (H (gridX (ρ n) j))
    (ϖ (gridT (h n) k) + deriv (fun y ↦ u y (gridT (h n) k)) (gridX (ρ n) j))
  obtain ⟨M_det, hMdet0, hev_det⟩ :=
    detFPRes_l1_bound hLeg hm hm_supp hu hϖ hρ hh hNh hρ0 hh0 hratio
  let L_w0 : ℝ := max L_w 0; have hLw0 : 0 ≤ L_w0 := le_max_right _ _
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / (8 * T * ((2 * R + 7) * (M_det + M_fp + 1)))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨w_δ, hw_δ_c2, hw_δ_err⟩ :=
    exists_contDiff_two_approx_on_box hw_cont (B_x := R + 3) (T := T) hδ
  let v_δ : ℝ → ℝ → ℝ := fun x t ↦ smoothSpatialCutoff (R + 3) x * w_δ x t
  have hv_δ_c2 : ContDiff ℝ 2 (Function.uncurry v_δ) :=
    ((contDiff_two_smoothSpatialCutoff (R + 3)).comp contDiff_fst).mul hw_δ_c2
  have hv_δ_on : ∀ x : ℝ, |x| ≤ R + 3 → ∀ t ∈ Set.Icc 0 T, |v_δ x t - wLim x t| ≤ δ := by
    intro x hx t ht; dsimp only [v_δ]; rw [smoothSpatialCutoff_of_abs_le hx, one_mul]
    exact hw_δ_err x (abs_le.mp hx) t ht
  have hv_δx_supp : ∀ t x : ℝ, R + 4 < |x| → deriv (fun y ↦ v_δ y t) x = 0 := fun t x hx ↦
    deriv_eq_zero_of_abs_gt (fun y hy ↦ by
      dsimp only [v_δ]; rw [smoothSpatialCutoff_of_add_one_le_abs (by linarith), zero_mul]) hx
  obtain ⟨L_δ, hLδ0, hv_δ_dx⟩ :=
    compact_supp_bound (T := T) (partial_x_contDiff hv_δ_c2).continuous hv_δx_supp
  let η_c : ℝ := ε / (8 * T * ((2 * R + 3) * (M_m + 1) * (L_w0 + L_δ + 1)))
  have hηc : 0 < η_c := div_pos hε (by positivity)
  have hsm := (Metric.tendsto_atTop.mp (tendsto_discreteFPRes_smooth_pairing hLeg hm hm_supp hR
    hu hϖ hT hu_dx hv_δ_c2 hρ hh hNh hρ0 hh0 hratio hμ)) (ε / 8) (by positivity)
  rcases hsm with ⟨N₁, hN₁⟩
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (((tendsto_order.mp hρ0).2 1 zero_lt_one).and
    ((hev_det.and (hw_lim (R + 2) (by positivity) δ hδ)).and
      (tendsto_relaxedControl_to_feedback (K := R) hLeg hu hϖ hT hu_dx hρ hh hNh hρ0 hh0 hratio
        hμ hηc)))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hsm_n := hN₁ n ((le_max_left _ _).trans hn)
  rcases hN₂ n ((le_max_right _ _).trans hn) with ⟨hρ1, ⟨hdet_n, hw_n⟩, hctrl_n⟩
  rw [Real.dist_eq] at hsm_n ⊢
  let mGrid : ℕ → ℤ → ℝ := fun k' j ↦ m (gridX (ρ n) j) (gridT (h n) k')
  let vGrid : ℕ → ℤ → ℝ := fun k' j ↦ v_δ (gridX (ρ n) j) (gridT (h n) k')
  let S_step := fun (μ : ℕ → ℤ → ProbabilityMeasure ℝ) (z : ℕ → ℤ → ℝ) (k : ℕ) ↦
    ρ n * ∑' i : ℤ, (discreteFPRes (ρ n) (h n) mGrid μ k i / h n) * z (k + 1) i
  have hstep_err : ∀ k ∈ Finset.range (N n),
      |S_step (μSeq n) (wSeq n) k - S_step (μSeq n) vGrid k| ≤ (3 * ε) / (4 * T) := by
    intro k hk; rw [Finset.mem_range] at hk
    set t₀ := gridT (h n) k; set t₁ := gridT (h n) (k + 1)
    have ht₀ := gridT_mem_Icc (hh n) (hNh n) hk.le
    have ht₁ := gridT_mem_Icc (hh n) (hNh n) (Nat.succ_le_of_lt hk)
    have hsupp_μ : ∀ j : ℤ, ((μSeq n k j : Measure ℝ) (Set.Icc (-R_α) R_α)ᶜ) = 0 :=
      fun j ↦ relaxed_support_of_coercive (hcoerc (hρ n) (hh n) (hNh n)) (hμ n) hk j
    have hswap1 := fp_control_swap_le (m := mGrid) (z := wSeq n (k + 1)) (αDet := αDet n)
      (hρ n) hρ1.le (hh n) hR.le hRα_pos.le hMm0 hLw0 hηc.le
      (fun l j hj ↦ hm_supp _ _ hj) (fun j _ ↦ hm_bd t₀ ht₀ _)
      (fun i₁ i₂ ↦ (hw_lip n (k + 1) (Nat.succ_le_of_lt hk) i₁ i₂).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
      hsupp_μ (fun j ↦ hfb_bd t₀ ht₀ _) (fun j hj ↦ (hctrl_n k hk j hj).2.le)
    have hswap2 := fp_control_swap_le (m := mGrid) (z := vGrid (k + 1)) (αDet := αDet n)
      (hρ n) hρ1.le (hh n) hR.le hRα_pos.le hMm0 hLδ0 hηc.le
      (fun l j hj ↦ hm_supp _ _ hj) (fun j _ ↦ hm_bd t₀ ht₀ _)
      (fun i₁ i₂ ↦ slice_lip_of_deriv_bound hv_δ_c2 hv_δ_dx ht₁ _ _)
      hsupp_μ (fun j ↦ hfb_bd t₀ ht₀ _) (fun j hj ↦ (hctrl_n k hk j hj).2.le)
    rw [abs_sub_comm] at hswap2
    have hmid : |S_step (diracControlSelection (αDet n)) (wSeq n) k -
        S_step (diracControlSelection (αDet n)) vGrid k| ≤
        (2 * (R + 2) + 3) * M_det * (2 * δ) := by
      dsimp only [S_step]
      let detR : ℤ → ℝ :=
        fun i ↦ discreteFPRes (ρ n) (h n) mGrid (diracControlSelection (αDet n)) k i / h n
      have hdet_out : ∀ i : ℤ, R + 2 < |gridX (ρ n) i| → detR i = 0 := fun i hi ↦ by
        dsimp only [detR]; rw [(hdet_n k hk).1 i hi, zero_div]
      have hdiff_s : ρ n * (∑' i : ℤ, detR i * wSeq n (k + 1) i) -
          ρ n * (∑' i : ℤ, detR i * vGrid (k + 1) i) =
          ∑' i : ℤ, (detR i * (wSeq n (k + 1) i - vGrid (k + 1) i)) * ρ n := by
        rw [tsum_eq_sum_ceil_Icc (hρ n) (R := R + 2) _ fun i hi ↦ by rw [hdet_out i hi, zero_mul],
          tsum_eq_sum_ceil_Icc (hρ n) (R := R + 2) _ fun i hi ↦ by rw [hdet_out i hi, zero_mul],
          tsum_eq_sum_ceil_Icc (hρ n) (R := R + 2) _
            fun i hi ↦ by rw [hdet_out i hi, zero_mul, zero_mul],
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hdiff_s]
      refine (abs_tsum_compact_le (hρ n) hρ1.le (R := R + 2) (C := M_det * (2 * δ))
        (by positivity) (by positivity) (fun i hi ↦ by rw [hdet_out i hi, zero_mul])
        fun i hi ↦ ?_).trans_eq (by ring)
      have hwv : |wSeq n (k + 1) i - vGrid (k + 1) i| ≤ 2 * δ := by
        have h1 := (hw_n (k + 1) (Nat.succ_le_of_lt hk) i hi).le
        have h2 := hv_δ_on (gridX (ρ n) i) (by linarith) t₁ ht₁
        dsimp only [vGrid]; linarith [abs_sub_le (wSeq n (k + 1) i)
          (wLim (gridX (ρ n) i) t₁) (v_δ (gridX (ρ n) i) t₁),
          abs_sub_comm (v_δ (gridX (ρ n) i) t₁) (wLim (gridX (ρ n) i) t₁)]
      rw [abs_mul]; dsimp only [detR]
      exact mul_le_mul ((hdet_n k hk).2 i hi) hwv (abs_nonneg _) hMdet0
    have h1_lt : (2 * R + 3) * M_m * (L_w0 * η_c) ≤ ε / (4 * T) := by
      dsimp only [η_c]; rw [show (2 * R + 3) * M_m * (L_w0 *
        (ε / (8 * T * ((2 * R + 3) * (M_m + 1) * (L_w0 + L_δ + 1))))) =
        ((2 * R + 3) * M_m * L_w0 * ε) /
          (8 * T * ((2 * R + 3) * (M_m + 1) * (L_w0 + L_δ + 1))) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hx : 0 ≤ (2 * R + 3) * T * ε * ((M_m + 1) * (L_w0 + 2 * L_δ + 2) + L_w0) := by
        positivity
      linarith
    have h2_lt : (2 * R + 3) * M_m * (L_δ * η_c) ≤ ε / (4 * T) := by
      dsimp only [η_c]; rw [show (2 * R + 3) * M_m * (L_δ *
        (ε / (8 * T * ((2 * R + 3) * (M_m + 1) * (L_w0 + L_δ + 1))))) =
        ((2 * R + 3) * M_m * L_δ * ε) /
          (8 * T * ((2 * R + 3) * (M_m + 1) * (L_w0 + L_δ + 1))) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hx : 0 ≤ (2 * R + 3) * T * ε * ((M_m + 1) * (2 * L_w0 + L_δ + 2) + L_δ) := by
        positivity
      linarith
    have hmid_lt : (2 * (R + 2) + 3) * M_det * (2 * δ) ≤ ε / (4 * T) := by
      dsimp only [δ]; rw [show (2 * (R + 2) + 3) * M_det *
        (2 * (ε / (8 * T * ((2 * R + 7) * (M_det + M_fp + 1))))) =
        (2 * (2 * R + 7) * M_det * ε) / (8 * T * ((2 * R + 7) * (M_det + M_fp + 1))) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 ≤ T * (2 * R + 7) * (M_fp + 1) * ε := by positivity
      linarith
    have htri1 := abs_sub_le (S_step (μSeq n) (wSeq n) k)
      (S_step (diracControlSelection (αDet n)) (wSeq n) k) (S_step (μSeq n) vGrid k)
    have htri2 := abs_sub_le (S_step (diracControlSelection (αDet n)) (wSeq n) k)
      (S_step (diracControlSelection (αDet n)) vGrid k) (S_step (μSeq n) vGrid k)
    dsimp only [S_step] at htri1 htri2
    have hsum3 : ε / (4 * T) + (ε / (4 * T) + ε / (4 * T)) = (3 * ε) / (4 * T) := by ring
    exact htri1.trans ((add_le_add hswap1 (htri2.trans (add_le_add hmid hswap2))).trans
      ((add_le_add h1_lt (add_le_add hmid_lt h2_lt)).trans_eq hsum3))
  have hdisc_diff : |(∑ k ∈ Finset.range (N n), h n * S_step (μSeq n) (wSeq n) k) -
      (∑ k ∈ Finset.range (N n), h n * S_step (μSeq n) vGrid k)| ≤ (3 * ε) / 4 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ h n * ((3 * ε) / (4 * T))) fun k hk ↦ ?_).trans_eq ?_)
    · rw [← mul_sub, abs_mul, abs_of_pos (hh n)]
      exact mul_le_mul_of_nonneg_left (hstep_err k hk) (hh n).le
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        show (N n : ℝ) * (h n * ((3 * ε) / (4 * T))) = ((N n : ℝ) * h n) * ((3 * ε) / (4 * T))
          by ring, hNh n]
      field_simp [hT.ne']
  have hcont_diff : |(∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m u ϖ x t * v_δ x t) -
      (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m u ϖ x t * wLim x t)| < ε / 8 := by
    have hFG : ∀ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) →
        Continuous (fun t : ℝ ↦ ∫ x : ℝ, continuousFPResidual H m u ϖ x t * f x t) := fun f hf ↦ by
      rw [show (fun t : ℝ ↦ ∫ x : ℝ, continuousFPResidual H m u ϖ x t * f x t) =
        fun t ↦ ∫ x in (-R - 1)..(R + 1), continuousFPResidual H m u ϖ x t * f x t from
        funext fun t ↦ integral_real_eq_intervalIntegral_of_support hR.le fun x hx ↦ by
          rw [hfp_supp t x hx, zero_mul]]
      exact continuous_intervalIntegral_swap (hfp_cont.mul hf)
    rw [← intervalIntegral.integral_sub ((hFG v_δ hv_δ_c2.continuous).intervalIntegrable 0 T)
      ((hFG wLim hw_cont).intervalIntegrable 0 T)]
    have hbd_t : ∀ t ∈ Set.uIoc 0 T,
        ‖(∫ x : ℝ, continuousFPResidual H m u ϖ x t * v_δ x t) -
          (∫ x : ℝ, continuousFPResidual H m u ϖ x t * wLim x t)‖ ≤ (2 * R + 2) * M_fp * δ := by
      intro t ht; rw [Set.uIoc_of_le hT.le] at ht; have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2⟩
      have hc1 : Continuous fun x : ℝ ↦ continuousFPResidual H m u ϖ x t * v_δ x t :=
        (hfp_cont.mul hv_δ_c2.continuous).comp (continuous_id'.prodMk continuous_const)
      have hc2 : Continuous fun x : ℝ ↦ continuousFPResidual H m u ϖ x t * wLim x t :=
        (hfp_cont.mul hw_cont).comp (continuous_id'.prodMk continuous_const)
      rw [integral_real_eq_intervalIntegral_of_support hR.le
          (fun x hx ↦ by rw [hfp_supp t x hx, zero_mul]),
        integral_real_eq_intervalIntegral_of_support hR.le
          (fun x hx ↦ by rw [hfp_supp t x hx, zero_mul]),
        ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
      have hbd_x : ∀ x ∈ Set.uIoc (-R - 1) (R + 1),
          ‖continuousFPResidual H m u ϖ x t * v_δ x t -
            continuousFPResidual H m u ϖ x t * wLim x t‖ ≤ M_fp * δ := fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith)] at hx; rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        exact mul_le_mul (hfp_bd t ht_Icc x)
          (hv_δ_on x (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) t ht_Icc)
          (abs_nonneg _) hMfp0
      simpa [Real.norm_eq_abs, show R + 1 - (-R - 1) = 2 * R + 2 by ring,
        abs_of_pos (by positivity : 0 < 2 * R + 2), mul_assoc, mul_comm (2 * R + 2)] using
        intervalIntegral.norm_integral_le_of_norm_le_const hbd_x
    have hit := intervalIntegral.norm_integral_le_of_norm_le_const hbd_t
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hit; refine hit.trans_lt ?_
    dsimp only [δ]; rw [show (2 * R + 2) * M_fp *
      (ε / (8 * T * ((2 * R + 7) * (M_det + M_fp + 1)))) * T =
      ((2 * R + 2) * M_fp * T * ε) / (8 * T * ((2 * R + 7) * (M_det + M_fp + 1))) by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hT hε, mul_nonneg (by positivity : 0 ≤ 2 * R + 7) hMdet0]
  have htri1 := abs_sub_le (∑ k ∈ Finset.range (N n), h n * S_step (μSeq n) (wSeq n) k)
    (∑ k ∈ Finset.range (N n), h n * S_step (μSeq n) vGrid k)
    (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m u ϖ x t * wLim x t)
  have htri2 := abs_sub_le (∑ k ∈ Finset.range (N n), h n * S_step (μSeq n) vGrid k)
    (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m u ϖ x t * v_δ x t)
    (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m u ϖ x t * wLim x t)
  dsimp only [S_step, mGrid, vGrid] at hdisc_diff htri1 htri2; linarith

/-! ### Section 2: Lemma 7.6 Self-Pairing Consistency and Non-Degenerate Witness -/

/-- At zero reference triple `(0, 0, 0)`, `continuousWeakPairing` reduces to the continuous
self-pairing $\langle \mathcal{A}[\varphi], \varphi \rangle$. -/
theorem continuousWeakPairing_zero_eq (H : ℝ → ℝ → ℝ) (Q : ℝ → ℝ) (T : ℝ)
    (m u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ) :
    continuousWeakPairing H Q T 0 (fun _ _ ↦ 0) (fun _ ↦ 0) m u ϖ =
      (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H u ϖ x t * m x t) +
      (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m u ϖ x t * u x t) +
      (∫ t in (0 : ℝ)..T, continuousBalResidual H Q m u ϖ t * ϖ t) := by
  simp [continuousWeakPairing_def]

/-- **Lemma 7.6** of `arXiv:2403.02785v2`: for any smooth triple
`(m, u, ϖ)` with compactly supported `m` and globally bounded `u_x`, and any relaxed control
selection sequence `μSeq n ∈ ℳ[uGrid n]`, the rescaled discrete self-pairing
`discreteMFGPairing ... / h n` converges as `(ρ n, h n, ρ n ^ 2 / h n) → 0` to the continuous
self-pairing $\langle \mathcal{A}[m, u, \varpi], (m, u, \varpi) \rangle$. -/
theorem tendsto_discreteMFGPairing_self_consistency {l₀ V Q ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T M_ux R : ℝ} {m u : ℝ → ℝ → ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {μSeq : ℕ → ℕ → ℤ → ProbabilityMeasure ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hV : Continuous V)
    (hQ : ContinuousOn Q (Set.Icc 0 T))
    (hm : ContDiff ℝ 2 (Function.uncurry m)) (hm_supp : ∀ t x : ℝ, R < |x| → m x t = 0)
    (hR : 0 < R) (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) (hT : 0 < T)
    (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u y t) x| ≤ M_ux)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hμ : ∀ n, IsRelaxedControlSelection l₀ V (ρ n) (h n) (N n)
      (fun k i ↦ u (gridX (ρ n) i) (gridT (h n) k)) (fun k ↦ ϖ (gridT (h n) k)) (μSeq n)) :
    Filter.Tendsto
      (fun n ↦
        let mGrid := fun k i ↦ m (gridX (ρ n) i) (gridT (h n) k)
        let uGrid := fun k i ↦ u (gridX (ρ n) i) (gridT (h n) k)
        let ϖGrid := fun k ↦ ϖ (gridT (h n) k)
        discreteMFGPairing l₀ V Q (ρ n) (h n) (N n) mGrid uGrid ϖGrid (μSeq n)
          mGrid uGrid ϖGrid / h n)
      Filter.atTop
      (nhds ((∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H u ϖ x t * m x t) +
        (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m u ϖ x t * u x t) +
        (∫ t in (0 : ℝ)..T, continuousBalResidual H Q m u ϖ t * ϖ t))) := by
  have hhj := tendsto_discreteHJRes_smooth_pairing hLeg hV hm.continuous hm_supp hR
    hu hϖ hT hu_dx hρ hh hNh hρ0 hh0 hratio hμ
  have hfp := tendsto_discreteFPRes_smooth_pairing (v := u) hLeg hm hm_supp hR
    hu hϖ hT hu_dx hu hρ hh hNh hρ0 hh0 hratio hμ
  let flux : ℝ → ℝ → ℝ := fun x t ↦ deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x) * m x t
  have hflux_cont : Continuous (Function.uncurry flux) :=
    (flux_c1_and_cont hLeg hϖ hu).continuous.mul hm.continuous
  have hbal_cont : ContinuousOn (fun t ↦ continuousBalResidual H Q m u ϖ t * ϖ t)
      (Set.Icc 0 T) := by
    have hI : Continuous (fun t : ℝ ↦ ∫ x : ℝ, flux x t) := by
      rw [show (fun t : ℝ ↦ ∫ x : ℝ, flux x t) = fun t ↦ ∫ x in (-R - 1)..(R + 1), flux x t from
        funext fun t ↦ integral_real_eq_intervalIntegral_of_support hR.le fun x hx ↦ by
          dsimp only [flux]; rw [hm_supp t x hx, mul_zero]]
      exact continuous_intervalIntegral_swap hflux_cont
    exact (hI.continuousOn.add hQ).mul hϖ.continuous.continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T)
    hϖ.continuous.continuousOn
  let M_ϖ : ℝ := max M₀ 0; have hMϖ0 : 0 ≤ M_ϖ := le_max_right _ _
  have hbal : Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range (N n), h n *
      ((discreteBalRes Q (ρ n) (h n) (fun k' j ↦ m (gridX (ρ n) j) (gridT (h n) k'))
        (μSeq n) k / h n) * ϖ (gridT (h n) k))) Filter.atTop
      (nhds (∫ t in (0 : ℝ)..T, continuousBalResidual H Q m u ϖ t * ϖ t)) := by
    refine tendsto_riemann_sum_Icc hT hbal_cont hh hNh hh0 fun ε hε ↦ ?_
    filter_upwards [uniform_discreteBalRes_consistency hLeg hm.continuous hm_supp hR hu hϖ hT
      hu_dx hρ hh hNh hρ0 hh0 hratio hμ (div_pos hε (by positivity : 0 < M_ϖ + 1))] with n hbn k hk
    have ht₀ := gridT_mem_Icc (hh n) (hNh n) hk.le
    have hϖ_bd : |ϖ (gridT (h n) k)| ≤ M_ϖ :=
      (by simpa [Real.norm_eq_abs] using hM₀ _ ht₀ : |ϖ _| ≤ M₀).trans (le_max_left _ _)
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul (hbn k hk).le hϖ_bd (abs_nonneg _) (by positivity)).trans_lt
      (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)
  refine ((hhj.add hfp).add hbal).congr fun n ↦ ?_
  dsimp only; rw [discreteMFGPairing_def, mul_div_cancel_left₀ _ (hh n).ne',
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
    · rw [show h n * (ρ n * ∑' i : ℤ, (discreteHJRes l₀ V (ρ n) (h n) _ _ (μSeq n) k i /
          h n) * m (gridX (ρ n) i) (gridT (h n) k)) =
        ρ n * (h n * ∑' i : ℤ, (discreteHJRes l₀ V (ρ n) (h n) _ _ (μSeq n) k i / h n) *
          m (gridX (ρ n) i) (gridT (h n) k)) by ring, ← tsum_mul_left]
      exact congrArg (ρ n * ·) (tsum_congr fun i ↦ by field_simp [(hh n).ne'])
    · rw [show h n * (ρ n * ∑' i : ℤ, (discreteFPRes (ρ n) (h n) _ (μSeq n) k i / h n) *
          u (gridX (ρ n) i) (gridT (h n) (k + 1))) =
        ρ n * (h n * ∑' i : ℤ, (discreteFPRes (ρ n) (h n) _ (μSeq n) k i / h n) *
          u (gridX (ρ n) i) (gridT (h n) (k + 1))) by ring, ← tsum_mul_left]
      exact congrArg (ρ n * ·) (tsum_congr fun i ↦ by field_simp [(hh n).ne'])
  · exact Finset.sum_congr rfl fun k _ ↦ by field_simp [(hh n).ne']

/-- Joint non-degenerate intended-domain witness for Lemma 7.6: explicit non-constant model data,
admissible smooth compactly supported test triple `(m, u, ϖ)`, vanishing mesh sequence with
`ρ n ^ 2 / h n → 0`, and relaxed control selections satisfying all hypotheses and conclusion of
`tendsto_discreteMFGPairing_self_consistency`. -/
theorem exists_consistency_witness :
    ∃ (l₀ V Q uBar mBar ϖ : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (κ T R : ℝ) (m u : ℝ → ℝ → ℝ)
      (ρ h : ℕ → ℝ) (N : ℕ → ℕ) (μSeq : ℕ → ℕ → ℤ → ProbabilityMeasure ℝ),
      V 0 ≠ V 1 ∧ uBar 0 ≠ uBar 1 ∧ m 0 0 ≠ m 1 0 ∧ Q 0 ≠ Q 1 ∧
      IsLegendreMFGHamiltonian l₀ V H κ ∧
      IsSmoothCompactTestTriple mBar uBar T R m u ϖ ∧
      (∀ n, 0 < ρ n ∧ 0 < h n ∧ (N n : ℝ) * h n = T) ∧
      Filter.Tendsto ρ Filter.atTop (nhds 0) ∧
      Filter.Tendsto h Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0) ∧
      (∀ n, IsRelaxedControlSelection l₀ V (ρ n) (h n) (N n)
        (fun k i ↦ u (gridX (ρ n) i) (gridT (h n) k)) (fun k ↦ ϖ (gridT (h n) k)) (μSeq n)) ∧
      Filter.Tendsto
        (fun n ↦
          let mGrid := fun k i ↦ m (gridX (ρ n) i) (gridT (h n) k)
          let uGrid := fun k i ↦ u (gridX (ρ n) i) (gridT (h n) k)
          let ϖGrid := fun k ↦ ϖ (gridT (h n) k)
          discreteMFGPairing l₀ V Q (ρ n) (h n) (N n) mGrid uGrid ϖGrid (μSeq n)
            mGrid uGrid ϖGrid / h n)
        Filter.atTop
        (nhds (continuousWeakPairing H Q T 0 (fun _ _ ↦ 0) (fun _ ↦ 0) m u ϖ)) := by
  obtain ⟨l₀, V, uBar, mBar, Q, H, κ, _, _, C_d, R, T, _, _,
    hV_nc, hu_nc, hm_nc, hQ_nc, hLeg, _, hC2, _, hQ_c1, hm_prob⟩ :=
    exists_joint_nondegenerate_assumptions
  rcases hC2 with ⟨hV_c2, huBar_c2, hmBar_c2, _, hd_bds⟩
  have hT_pos : 0 < T := hQ_c1.1
  let m : ℝ → ℝ → ℝ := fun x _ ↦ mBar x
  let u : ℝ → ℝ → ℝ := fun x t ↦ uBar x + (T - t)
  let ϖ : ℝ → ℝ := fun t ↦ t
  have hm_c2 : ContDiff ℝ 2 (Function.uncurry m) := hmBar_c2.comp contDiff_fst
  have hu_c2 : ContDiff ℝ 2 (Function.uncurry u) :=
    (huBar_c2.comp contDiff_fst).add (contDiff_const.sub contDiff_snd)
  have hm_supp : ∀ t x : ℝ, R < |x| → m x t = 0 := fun _ x hx ↦ hm_prob.eq_zero_of_abs_gt hx
  have hw : IsSmoothCompactTestTriple mBar uBar T R m u ϖ :=
    ⟨hT_pos, hm_prob.1, hm_c2, hu_c2, contDiff_id, fun _ ↦ rfl,
      fun x ↦ by dsimp [u]; ring, fun _ _ x ↦ hm_prob.2.1 x, hm_supp⟩
  have hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u y t) x| ≤ C_d := fun t _ x ↦ by
    dsimp only [u]; rw [deriv_add_const]; exact (hd_bds x).2.2.1
  let N : ℕ → ℕ := fun n ↦ n + 1
  let h : ℕ → ℝ := fun n ↦ T * ((n + 1 : ℕ) : ℝ)⁻¹
  let ρ : ℕ → ℝ := fun n ↦ (h n) ^ 2
  have hh : ∀ n, 0 < h n := fun n ↦ mul_pos hT_pos (inv_pos.mpr (by positivity))
  have hρ : ∀ n, 0 < ρ n := fun n ↦ pow_pos (hh n) 2
  have hNh : ∀ n, (N n : ℝ) * h n = T := fun n ↦ by
    dsimp only [N, h]; rw [mul_comm T, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hh0 : Filter.Tendsto h Filter.atTop (nhds 0) :=
    ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_add_atTop_nat 1))).const_mul T).congr'
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.trans (by simp)
  have hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0) := by simpa using hh0.pow 2
  have hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0) := by
    refine (show Filter.Tendsto (fun n ↦ (h n) ^ 3) Filter.atTop (nhds 0) by
      simpa using hh0.pow 3).congr fun n ↦ ?_
    dsimp only [ρ]; have := (hh n).ne'; field_simp
  obtain ⟨_, _, hsel⟩ := exists_sampled_isRelaxedControlSelection hLeg hu_c2 contDiff_id
    hT_pos hu_dx hρ hh hNh
  refine ⟨l₀, V, Q, uBar, mBar, ϖ, H, κ, T, R, m, u, ρ, h, N,
    (fun n ↦ diracControlSelection fun k i ↦ slMinSelector l₀ V (ρ n) (h n)
      (ϖ (gridT (h n) k)) (fun j ↦ u (gridX (ρ n) j) (gridT (h n) (k + 1))) i),
    hV_nc, hu_nc, hm_nc, hQ_nc, hLeg, hw, fun n ↦ ⟨hρ n, hh n, hNh n⟩,
    hρ0, hh0, hratio, fun n ↦ (hsel n).1, ?_⟩
  rw [continuousWeakPairing_zero_eq]
  exact tendsto_discreteMFGPairing_self_consistency hLeg hV_c2.continuous
    hQ_c1.continuousOn hm_c2 hm_supp hm_prob.1 hu_c2 contDiff_id hT_pos
    hu_dx hρ hh hNh hρ0 hh0 hratio fun n ↦ (hsel n).1

end Papers.arxiv_2403_02785
