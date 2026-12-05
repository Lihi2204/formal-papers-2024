module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi,
   "Strong solution and approximation of time-dependent radial Dunkl processes with
   multiplicative noise", arXiv:2410.10457, https://arxiv.org/abs/2410.10457. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10457.ThetaSchemeBounds

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiIto
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Uniform $L^2$-Supremum Error Bounds and Theorem `main_3` (`arXiv:2410.10457`)

This module completes Section 3 (lines 1446–1935) of Do, Ngo, and Taguchi,
*Strong solution and approximation of time-dependent radial Dunkl processes with multiplicative
noise* (`arXiv:2410.10457`), establishing the uniform $L^2$-supremum convergence bounds and
`Theorem \ref{main_3}` via the continuous-time martingale representation and Burkholder–Davis–Gundy
inequality.
-/

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability

namespace Papers.arxiv_2410_10457

public section

variable {d r : ℕ}

/-! ### Section 1: Itô Integral Factorization, Horizon Truncation, and Disjoint Sums -/

/-- If `Z` is `ℱ a`-strongly measurable in `L²(P)` and `H` is bounded and supported on `(a, b]`,
then `fun s ω ↦ Z ω * H s ω` is `BrownianIntegrable`. -/
lemma brownianIntegrable_mul_of_stronglyMeasurable_Ioc
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} [IsFiniteMeasure P] {a b : ℝ≥0} (_hab : a ≤ b)
    {Z : Ω → ℝ} (hZ_sm : StronglyMeasurable[ℱ a] Z) (hZ_lp : MemLp Z 2 P)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (hH_supp : ∀ s ω, H s ω ≠ 0 → a < s ∧ s ≤ b)
    {C_H : ℝ} (hC_H : 0 ≤ C_H) (hH_bdd : ∀ s ω, |H s ω| ≤ C_H) :
    BrownianIntegrable ℱ P (fun s ω ↦ Z ω * H s ω) := by
  let τ₀ : ℕ → ℝ≥0 := fun k ↦ if k = 0 then a else b
  let S₀ : ℝ≥0 → Ω → ℝ := simpleHolding τ₀ 1 (fun _ ↦ Z)
  have hS₀_bi : BrownianIntegrable ℱ P S₀ :=
    brownianIntegrable_simpleHolding
      (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hZ_sm) (fun _ _ ↦ hZ_lp)
  have heq : (fun s ω ↦ Z ω * H s ω) = S₀ * H := by
    ext s ω; simp only [Pi.mul_apply]
    by_cases hHs : H s ω = 0
    · simp [hHs]
    · have hs := hH_supp s ω hHs
      have hS₀ : S₀ s ω = Z ω := by
        simp [S₀, simpleHolding_def, τ₀, hs]
      rw [hS₀]
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ Z ω * H s ω) := by
    rw [heq]; exact hS₀_bi.isStronglyPredictable.mul hH.isStronglyPredictable
  refine ⟨hpred, fun T' ↦ ?_⟩
  have hZ_sm' : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ Z p.2) :=
    (hZ_sm.mono (ℱ.le a)).comp_measurable measurable_snd
  have hZ_prod : MemLp (fun p : ℝ≥0 × Ω ↦ Z p.2) 2 ((timeMeasure T').prod P) := by
    rw [memLp_two_iff_integrable_sq_norm hZ_sm'.aestronglyMeasurable]
    have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ (1 : ℝ) * ‖Z p.2‖ ^ 2) ((timeMeasure T').prod P) :=
      (integrable_const (1 : ℝ)).mul_prod hZ_lp.norm.integrable_sq
    simpa only [one_mul] using h1
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine (hZ_prod.const_mul C_H).mono (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (.of_forall fun ⟨s, ω⟩ ↦ ?_)
  change ‖Z ω * H s ω‖ ≤ ‖C_H * Z ω‖
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hC_H, mul_comm C_H]
  exact mul_le_mul_of_nonneg_left (hH_bdd s ω) (abs_nonneg _)

private lemma abs_clamp_sub_le (C x y : ℝ) :
    |max (-C) (min x C) - max (-C) (min y C)| ≤ |x - y| := by
  rw [min_def, min_def, max_def, max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (x - y), neg_abs_le (x - y)]

private lemma clamp_eq_self {C x : ℝ} (hx : |x| ≤ C) : max (-C) (min x C) = x := by
  rw [min_eq_left (le_of_abs_le hx), max_eq_right (neg_le_of_abs_le hx)]

private lemma sum_ite_eq_single_of_strictMono {n : ℕ} {τ : ℕ → ℝ≥0}
    (hτ : StrictMonoOn τ (Set.Iic n)) (f : ℕ → ℝ) (s : ℝ≥0) :
    (∀ j < n, s ∉ Set.Ioc (τ j) (τ (j + 1)) →
      (∑ k ∈ Finset.range n, (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ f k) s) =
        ∑ k ∈ Finset.range n, (Set.Ioc (τ k) (τ (k + 1))).indicator (fun _ ↦ f k) s) ∧
    (∀ j₁ < n, ∀ j₂ < n, j₁ ≠ j₂ →
      s ∈ Set.Ioc (τ j₁) (τ (j₁ + 1)) → s ∉ Set.Ioc (τ j₂) (τ (j₂ + 1))) := by
  refine ⟨fun _ _ _ ↦ rfl, fun j₁ hj₁ j₂ hj₂ hne hs1 hs2 ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle := (hτ.monotoneOn (by simp; omega) (by simp; omega) (Nat.succ_le_of_lt hlt))
    exact not_lt_of_ge (hs1.2.trans hle) hs2.1
  · have hle := (hτ.monotoneOn (by simp; omega) (by simp; omega) (Nat.succ_le_of_lt hlt))
    exact not_lt_of_ge (hs2.2.trans hle) hs1.1

private lemma eLpNorm_snd_mul_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (t : ℝ≥0)
    {Z : Ω → ℝ} (hZ_sm : StronglyMeasurable Z) (hZ_lp : MemLp Z 2 P)
    {D : ℕ → ℝ≥0 × Ω → ℝ} (hD_sm : ∀ k, StronglyMeasurable (D k))
    {C_D : ℝ} (_hC_D : 0 ≤ C_D) (hD_bdd : ∀ k p, |D k p| ≤ C_D)
    (htend : Tendsto (fun k ↦ eLpNorm (D k) 2 ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ Z p.2 * D k p) 2 ((timeMeasure t).prod P))
      atTop (𝓝 0) := by
  set μ := (timeMeasure t).prod P
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨εr, _, hεr_pos, hεr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (lt_min hε (zero_lt_one : (0 : ℝ≥0∞) < 1))
  have hεr_pos' : 0 < εr := ENNReal.ofReal_pos.mp hεr_pos
  have hεr_le' : ENNReal.ofReal εr ≤ ε := hεr_lt.le.trans (min_le_left _ _)
  let f : ℕ → Ω → ℝ := fun M ω ↦ if (M : ℝ) < |Z ω| then ‖Z ω‖ ^ 2 else 0
  have hf_m : ∀ M, Measurable (f M) := fun M ↦
    Measurable.ite (measurableSet_lt measurable_const hZ_sm.norm.measurable)
      (hZ_sm.norm.measurable.pow_const 2) measurable_const
  have hf_lim : ∀ ω, Tendsto (fun M ↦ f M ω) atTop (𝓝 0) := fun ω ↦ by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt |Z ω|
    exact tendsto_atTop_of_eventually_const fun M hM ↦
      ite_eq_right (not_lt_of_ge (hM₀.le.trans (by exact_mod_cast hM)))
  have hf_bdd : ∀ M ω, ‖f M ω‖ ≤ ‖Z ω‖ ^ 2 := fun M ω ↦ by
    dsimp only [f]; split_ifs
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
    · simp [sq_nonneg]
  have hf_tend : Tendsto (fun M ↦ ∫ ω, f M ω ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Z ω‖ ^ 2)
      (fun M ↦ (hf_m M).aestronglyMeasurable) hZ_lp.norm.integrable_sq
      (fun M ↦ .of_forall (hf_bdd M)) (.of_forall hf_lim)
  have hscale_tend : Tendsto (fun M ↦ C_D ^ 2 * ((timeMeasure t).real Set.univ * ∫ ω, f M ω ∂P))
      atTop (𝓝 0) := by
    simpa using (hf_tend.const_mul ((timeMeasure t).real Set.univ)).const_mul (C_D ^ 2)
  obtain ⟨M, hM⟩ := (hscale_tend.eventually (ge_mem_nhds (by positivity :
    0 < (εr / 2) ^ 2))).exists
  have hD_small : ∀ᶠ k in atTop,
      ENNReal.ofReal (M : ℝ) * eLpNorm (D k) 2 μ ≤ ENNReal.ofReal (εr / 2) := by
    have h1 : Tendsto (fun k ↦ ENNReal.ofReal (M : ℝ) * eLpNorm (D k) 2 μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (M : ℝ)) htend
        (Or.inr ENNReal.ofReal_ne_top)
    exact h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hεr_pos')))
  filter_upwards [hD_small] with k hk
  let g₁ : ℝ≥0 × Ω → ℝ := fun p ↦ if |Z p.2| ≤ (M : ℝ) then Z p.2 * D k p else 0
  let g₂ : ℝ≥0 × Ω → ℝ := fun p ↦ if (M : ℝ) < |Z p.2| then Z p.2 * D k p else 0
  have hsplit : (fun p : ℝ≥0 × Ω ↦ Z p.2 * D k p) = g₁ + g₂ := by
    ext p; simp only [Pi.add_apply, g₁, g₂]
    by_cases hp : |Z p.2| ≤ (M : ℝ)
    · rw [ite_eq_left hp, ite_eq_right (not_lt_of_ge hp), add_zero]
    · rw [ite_eq_right hp, ite_eq_left (lt_of_not_ge hp), zero_add]
  have hg₁_sm : StronglyMeasurable g₁ :=
    StronglyMeasurable.ite (measurableSet_le (hZ_sm.norm.measurable.comp measurable_snd)
      measurable_const)
      ((hZ_sm.comp_measurable measurable_snd).mul (hD_sm k)) stronglyMeasurable_const
  have hg₂_sm : StronglyMeasurable g₂ :=
    StronglyMeasurable.ite (measurableSet_lt measurable_const
      (hZ_sm.norm.measurable.comp measurable_snd))
      ((hZ_sm.comp_measurable measurable_snd).mul (hD_sm k)) stronglyMeasurable_const
  have hg₁_le : eLpNorm g₁ 2 μ ≤ ENNReal.ofReal (εr / 2) := by
    have hmono : eLpNorm g₁ 2 μ ≤ eLpNorm (fun p ↦ (M : ℝ) * D k p) 2 μ :=
      eLpNorm_mono_ae hg₁_sm.aestronglyMeasurable (.of_forall fun p ↦ by
        dsimp only [g₁]; split_ifs with hp
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hp.trans (le_abs_self _)) (abs_nonneg _)
        · simp only [norm_zero, Real.norm_eq_abs, abs_mul]; positivity)
    have hcmul : eLpNorm (fun p ↦ (M : ℝ) * D k p) 2 μ ≤ ENNReal.ofReal M * eLpNorm (D k) 2 μ := by
      change eLpNorm ((M : ℝ) • D k) 2 μ ≤ _
      simpa [Real.eNorm_eq_ofReal (Nat.cast_nonneg (α := ℝ) M)] using
        (eLpNorm_const_smul_le (c := (M : ℝ)) (f := D k) (p := 2) (μ := μ))
    exact hmono.trans (hcmul.trans hk)
  have hg₂_le : eLpNorm g₂ 2 μ ≤ ENNReal.ofReal (εr / 2) := by
    have hf_int_P : Integrable (f M) P :=
      hZ_lp.norm.integrable_sq.mono' (hf_m M).aestronglyMeasurable (.of_forall (hf_bdd M))
    have hf_prod_int : Integrable (fun p : ℝ≥0 × Ω ↦ C_D ^ 2 * f M p.2) μ := by
      have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ (1 : ℝ) * f M p.2) μ :=
        (integrable_const (1 : ℝ)).mul_prod hf_int_P
      simpa only [one_mul] using h1.const_mul (C_D ^ 2)
    have hg₂_sq_int : Integrable (fun p ↦ ‖g₂ p‖ ^ 2) μ :=
      hf_prod_int.mono' (hg₂_sm.norm.pow 2).aestronglyMeasurable (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        dsimp only [g₂, f]; split_ifs with hp
        · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow, mul_comm (C_D ^ 2)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hD_bdd k p) 2) (sq_nonneg _)
        · simp)
    have hsq_le : ∫ p, ‖g₂ p‖ ^ 2 ∂μ ≤ (εr / 2) ^ 2 := by
      have hmul_eq : ∫ a : ℝ≥0 × Ω, f M a.2 ∂μ = (timeMeasure t).real Set.univ * ∫ ω, f M ω ∂P := by
        simpa [integral_const, smul_eq_mul] using
          integral_prod_mul (μ := timeMeasure t) (ν := P) (f := fun _ : ℝ≥0 ↦ (1 : ℝ)) (g := f M)
      calc ∫ p, ‖g₂ p‖ ^ 2 ∂μ ≤ ∫ p, C_D ^ 2 * f M p.2 ∂μ :=
            integral_mono hg₂_sq_int hf_prod_int fun p ↦ by
              dsimp only [g₂, f]; split_ifs with hp
              · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow, mul_comm (C_D ^ 2)]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (abs_nonneg _) (hD_bdd k p) 2) (sq_nonneg _)
              · simp
        _ = C_D ^ 2 * ((timeMeasure t).real Set.univ * ∫ ω, f M ω ∂P) := by
            rw [integral_const_mul, hmul_eq]
        _ ≤ (εr / 2) ^ 2 := hM
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top, eLpNorm'_eq_lintegral_eNorm]
    swap
    · exact hg₂_sm.aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat]
    have hlint_eq : ∫⁻ p, ‖g₂ p‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ p, ‖g₂ p‖ ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg₂_sq_int (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun p ↦ ?_
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hlint_eq]
    calc (ENNReal.ofReal (∫ p, ‖g₂ p‖ ^ 2 ∂μ)) ^ ((1 : ℝ) / 2)
        ≤ (ENNReal.ofReal ((εr / 2) ^ 2)) ^ ((1 : ℝ) / 2) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hsq_le) (by positivity)
      _ = ENNReal.ofReal (εr / 2) := by
          rw [ENNReal.ofReal_pow (half_pos hεr_pos').le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          norm_num
  rw [hsplit]
  refine (eLpNorm_add_le one_le_two).trans ?_
  calc eLpNorm g₁ 2 μ + eLpNorm g₂ 2 μ
      ≤ ENNReal.ofReal (εr / 2) + ENNReal.ofReal (εr / 2) := add_le_add hg₁_le hg₂_le
    _ = ENNReal.ofReal εr := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    _ ≤ ε := hεr_le'

/-- Pulling an `ℱ a`-strongly measurable `L²(P)` factor out of an Itô integral supported on
`(a, b]`. -/
lemma itoIntegral_mul_of_stronglyMeasurable_Ioc
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a b : ℝ≥0} (hab : a ≤ b)
    {Z : Ω → ℝ} (hZ_sm : StronglyMeasurable[ℱ a] Z) (hZ_lp : MemLp Z 2 P)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (hH_supp : ∀ s ω, H s ω ≠ 0 → a < s ∧ s ≤ b)
    {C_H : ℝ} (hC_H : 0 ≤ C_H) (hH_bdd : ∀ s ω, |H s ω| ≤ C_H) (t : ℝ≥0) :
    hW.itoIntegral (fun s ω ↦ Z ω * H s ω) t =ᵐ[P] fun ω ↦ Z ω * hW.itoIntegral H t ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hZH_bi := brownianIntegrable_mul_of_stronglyMeasurable_Ioc hab hZ_sm hZ_lp hH hH_supp
    hC_H hH_bdd
  obtain ⟨n, τ, a_k, _, _, hτ_sm, ha_sm, _, htend⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  let clampH : ℝ → ℝ := fun x ↦ max (-C_H) (min x C_H)
  let τ' : ℕ → ℕ → ℝ≥0 := fun k j ↦ max a (min (τ k j) b)
  let a' : ℕ → ℕ → Ω → ℝ := fun k j ω ↦ if τ k j < b then clampH (a_k k j ω) else 0
  have hτ'_mono (k : ℕ) : MonotoneOn (τ' k) (Set.Iic (n k)) := fun i hi j hj hij ↦
    max_le_max_left a (min_le_min_right b ((hτ_sm k).monotoneOn hi hj hij))
  have ha_le_τ' (k j : ℕ) : a ≤ τ' k j := le_max_left a _
  have ha'_sm (k j : ℕ) (hj : j < n k) : StronglyMeasurable[ℱ (τ' k j)] (a' k j) := by
    by_cases hjb : τ k j < b
    · have hle : τ k j ≤ τ' k j := (min_eq_left hjb.le).symm.trans_le (le_max_right a _)
      have h1 : StronglyMeasurable[ℱ (τ' k j)] (a_k k j) := (ha_sm k j hj).mono (ℱ.mono hle)
      have h2 : StronglyMeasurable[ℱ (τ' k j)] (fun ω ↦ clampH (a_k k j ω)) :=
        (continuous_const.max (continuous_id.min continuous_const)).comp_stronglyMeasurable h1
      simpa only [a', hjb, ↓reduceIte] using h2
    · simpa only [a', hjb, ↓reduceIte] using
        (stronglyMeasurable_const : StronglyMeasurable[ℱ (τ' k j)] (fun _ : Ω ↦ (0 : ℝ)))
  have ha'_bdd (k j : ℕ) (ω : Ω) : |a' k j ω| ≤ C_H := by
    dsimp only [a', clampH]; split_ifs
    · exact abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hC_H) (min_le_right _ _)⟩
    · simp [hC_H]
  have ha'_lp (k j : ℕ) (hj : j < n k) : MemLp (a' k j) 2 P :=
    MemLp.of_bound ((ha'_sm k j hj).mono (ℱ.le _)).aestronglyMeasurable C_H
      (.of_forall fun ω ↦ ha'_bdd k j ω)
  have hZa'_sm (k j : ℕ) (hj : j < n k) :
      StronglyMeasurable[ℱ (τ' k j)] (fun ω ↦ Z ω * a' k j ω) :=
    (hZ_sm.mono (ℱ.mono (ha_le_τ' k j))).mul (ha'_sm k j hj)
  have hZa'_lp (k j : ℕ) (hj : j < n k) : MemLp (fun ω ↦ Z ω * a' k j ω) 2 P :=
    (hZ_lp.const_mul C_H).mono
      (((hZ_sm.mono (ℱ.le a)).mul ((ha'_sm k j hj).mono (ℱ.le _))).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hC_H, mul_comm C_H]
        exact mul_le_mul_of_nonneg_left (ha'_bdd k j ω) (abs_nonneg _))
  let S' : ℕ → ℝ≥0 → Ω → ℝ := fun k ↦ simpleHolding (τ' k) (n k) (a' k)
  let ZS' : ℕ → ℝ≥0 → Ω → ℝ := fun k ↦ simpleHolding (τ' k) (n k) (fun j ω ↦ Z ω * a' k j ω)
  have hZS'_eq (k : ℕ) (s : ℝ≥0) (ω : Ω) : ZS' k s ω = Z ω * S' k s ω := by
    simp only [ZS', S', simpleHolding_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hs : s ∈ Set.Ioc (τ' k j) (τ' k (j + 1)) <;> simp [hs]
  have hS'_bdd (k : ℕ) (s : ℝ≥0) (ω : Ω) : |S' k s ω| ≤ C_H := by
    simp only [S', simpleHolding_def]
    by_cases hex : ∃ j ∈ Finset.range (n k), s ∈ Set.Ioc (τ' k j) (τ' k (j + 1))
    · obtain ⟨j₀, hj₀, hs₀⟩ := hex
      have hj₀' : j₀ < n k := Finset.mem_range.mp hj₀
      have huniq : ∀ j ∈ Finset.range (n k), j ≠ j₀ → s ∉ Set.Ioc (τ' k j) (τ' k (j + 1)) :=
        fun j hj hne hsj ↦ by
          have hj' : j < n k := Finset.mem_range.mp hj
          have hm := hτ'_mono k
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact not_lt_of_ge (hsj.2.trans (hm (by simp; omega) (by simp; omega)
              (Nat.succ_le_of_lt hlt))) hs₀.1
          · exact not_lt_of_ge (hs₀.2.trans (hm (by simp; omega) (by simp; omega)
              (Nat.succ_le_of_lt hlt))) hsj.1
      rw [Finset.sum_eq_single j₀ (fun j hj hne ↦ Set.indicator_of_notMem (huniq j hj hne) _)
        (fun h ↦ False.elim (h hj₀)), Set.indicator_of_mem hs₀]
      exact ha'_bdd k j₀ ω
    · push Not at hex
      rw [Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _]
      simp [hC_H]
  have hS'_sub (k : ℕ) (s : ℝ≥0) (ω : Ω) :
      |S' k s ω - H s ω| ≤ |simpleHolding (τ k) (n k) (a_k k) s ω - H s ω| := by
    by_cases hs : a < s ∧ s ≤ b
    · have hIoc_iff (j : ℕ) :
          s ∈ Set.Ioc (τ' k j) (τ' k (j + 1)) ↔ s ∈ Set.Ioc (τ k j) (τ k (j + 1)) := by
        simp only [Set.mem_Ioc, τ', max_lt_iff, min_lt_iff, le_max_iff, le_min_iff]
        have h1 : ¬ (b < s) := not_lt_of_ge hs.2
        have h2 : ¬ (s ≤ a) := not_le_of_gt hs.1
        tauto
      have hclamp0 : clampH 0 = 0 := clamp_eq_self (by simpa using hC_H)
      have hS'_clamp : S' k s ω = clampH (simpleHolding (τ k) (n k) (a_k k) s ω) := by
        simp only [S', simpleHolding_def]
        by_cases hex : ∃ j ∈ Finset.range (n k), s ∈ Set.Ioc (τ k j) (τ k (j + 1))
        · obtain ⟨j₀, hj₀, hs₀⟩ := hex
          have huniq := (sum_ite_eq_single_of_strictMono (hτ_sm k) (fun _ ↦ (0 : ℝ)) s).2
          rw [Finset.sum_eq_single j₀ (fun j hj hne ↦ Set.indicator_of_notMem
            (fun h ↦ huniq j₀ (Finset.mem_range.mp hj₀) j (Finset.mem_range.mp hj) hne.symm
              hs₀ ((hIoc_iff j).mp h)) _) (fun h ↦ False.elim (h hj₀)),
            Finset.sum_eq_single j₀ (fun j hj hne ↦ Set.indicator_of_notMem
              (huniq j₀ (Finset.mem_range.mp hj₀) j (Finset.mem_range.mp hj) hne.symm hs₀) _)
              (fun h ↦ False.elim (h hj₀)),
            Set.indicator_of_mem ((hIoc_iff j₀).mpr hs₀), Set.indicator_of_mem hs₀]
          have hj₀b : τ k j₀ < b := hs₀.1.trans_le hs.2
          simp [a', hj₀b]
        · push Not at hex
          rw [Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem
            (fun h ↦ hex j hj ((hIoc_iff j).mp h)) _,
            Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _, hclamp0]
      rw [hS'_clamp]
      conv_lhs => rw [← clamp_eq_self (hH_bdd s ω)]
      exact abs_clamp_sub_le C_H _ _
    · have hH0 : H s ω = 0 := by
        by_contra hne; exact hs (hH_supp s ω hne)
      have hS'0 : S' k s ω = 0 := by
        simp only [S', simpleHolding_def]
        refine Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun h ↦ hs ?_) _
        exact ⟨(le_max_left a _).trans_lt h.1, h.2.trans (max_le hab (min_le_right _ _))⟩
      simp [hS'0, hH0]
  have hS'_bi (k : ℕ) : BrownianIntegrable ℱ P (S' k) :=
    brownianIntegrable_simpleHolding (ha'_sm k) (ha'_lp k)
  have hZS'_bi (k : ℕ) : BrownianIntegrable ℱ P (ZS' k) :=
    brownianIntegrable_simpleHolding (hZa'_sm k) (hZa'_lp k)
  have hS'_tend : Tendsto (fun k ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ S' k p.1 p.2 - H p.1 p.2) 2
      ((timeMeasure t).prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (htend t)
      (Eventually.of_forall fun _ ↦ bot_le)
      (Eventually.of_forall fun k ↦ eLpNorm_mono_ae
        (((hS'_bi k).isStronglyPredictable.mono ℱ.predictable_le_prod).sub
          (hH.isStronglyPredictable.mono ℱ.predictable_le_prod)).aestronglyMeasurable
        (.of_forall fun p ↦ hS'_sub k p.1 p.2))
  let G : ℕ → Ω → ℝ := fun k ↦ simpleGains (τ' k) (n k) (a' k) W t
  have hG_tend : Tendsto (fun k ↦ eLpNorm (hW.itoIntegral H t - G k) 2 P) atTop (𝓝 0) := by
    have heq : ∀ k, eLpNorm (hW.itoIntegral H t - G k) 2 P =
        eLpNorm (fun p : ℝ≥0 × Ω ↦ S' k p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure t).prod P) := fun k ↦ by
      have hae : hW.itoIntegral H t - G k =ᵐ[P] hW.itoIntegral (H - S' k) t := by
        filter_upwards [(hW.itoIntegral_sub_indist hc hH (hS'_bi k)).ae_eq_eval t,
          (hW.itoIntegral_simpleHolding_indist hc (hτ'_mono k) (ha'_sm k)
            (ha'_lp k)).ae_eq_eval t] with ω h1 h2
        simp only [Pi.sub_apply] at h1 h2 ⊢; rw [h1, h2]
      rw [eLpNorm_congr_ae hae, hW.eLpNorm_itoIntegral_eq hc (hH.sub (hS'_bi k)) t]
      exact eLpNorm_congr_norm_ae
        ((hH.sub (hS'_bi k)).isStronglyPredictable.mono
          ℱ.predictable_le_prod).aestronglyMeasurable
        (((hS'_bi k).isStronglyPredictable.mono ℱ.predictable_le_prod).sub
          (hH.isStronglyPredictable.mono ℱ.predictable_le_prod)).aestronglyMeasurable
        (.of_forall fun p ↦ by
          simp only [Function.uncurry, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm])
    simp_rw [heq]; exact hS'_tend
  have hZG_tend : Tendsto
      (fun k ↦ eLpNorm (hW.itoIntegral (fun s ω ↦ Z ω * H s ω) t - fun ω ↦ Z ω * G k ω) 2 P)
      atTop (𝓝 0) := by
    have heq : ∀ k, eLpNorm (hW.itoIntegral (fun s ω ↦ Z ω * H s ω) t - fun ω ↦ Z ω * G k ω) 2 P =
        eLpNorm (fun p : ℝ≥0 × Ω ↦ Z p.2 * (S' k p.1 p.2 - H p.1 p.2)) 2
          ((timeMeasure t).prod P) := fun k ↦ by
      have hG_mul : (fun ω ↦ Z ω * G k ω) =
          simpleGains (τ' k) (n k) (fun j ω ↦ Z ω * a' k j ω) W t := by
        ext ω; simp only [G, simpleGains_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hae : (hW.itoIntegral (fun s ω ↦ Z ω * H s ω) t - fun ω ↦ Z ω * G k ω) =ᵐ[P]
          hW.itoIntegral ((fun s ω ↦ Z ω * H s ω) - ZS' k) t := by
        filter_upwards [(hW.itoIntegral_sub_indist hc hZH_bi (hZS'_bi k)).ae_eq_eval t,
          (hW.itoIntegral_simpleHolding_indist hc (hτ'_mono k) (hZa'_sm k)
            (hZa'_lp k)).ae_eq_eval t] with ω h1 h2
        simp only [Pi.sub_apply] at h1 h2 ⊢; rw [h1, congr_fun hG_mul ω, h2]
      rw [eLpNorm_congr_ae hae, hW.eLpNorm_itoIntegral_eq hc (hZH_bi.sub (hZS'_bi k)) t]
      exact eLpNorm_congr_norm_ae
        ((hZH_bi.sub (hZS'_bi k)).isStronglyPredictable.mono
          ℱ.predictable_le_prod).aestronglyMeasurable
        (((hZ_sm.mono (ℱ.le a)).comp_measurable measurable_snd).mul
          (((hS'_bi k).isStronglyPredictable.mono ℱ.predictable_le_prod).sub
            (hH.isStronglyPredictable.mono ℱ.predictable_le_prod))).aestronglyMeasurable
        (.of_forall fun p ↦ by
          simp only [Function.uncurry, Pi.sub_apply, hZS'_eq, Real.norm_eq_abs]
          rw [← mul_sub, abs_mul, abs_sub_comm, ← abs_mul])
    simp_rw [heq]
    exact eLpNorm_snd_mul_tendsto_zero t (hZ_sm.mono (ℱ.le a)) hZ_lp
      (fun k ↦ ((hS'_bi k).isStronglyPredictable.mono ℱ.predictable_le_prod).sub
        (hH.isStronglyPredictable.mono ℱ.predictable_le_prod))
      (C_D := 2 * C_H) (by positivity)
      (fun k p ↦ (abs_sub _ _).trans (by linarith [hS'_bdd k p.1 p.2, hH_bdd p.1 p.2]))
      hS'_tend
  have h1_zero : eLpNorm
      (hW.itoIntegral (fun s ω ↦ Z ω * H s ω) t - fun ω ↦ Z ω * hW.itoIntegral H t ω) 1 P = 0 := by
    have ht1 : Tendsto (fun k ↦
        eLpNorm (hW.itoIntegral (fun s ω ↦ Z ω * H s ω) t - fun ω ↦ Z ω * G k ω) 1 P)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hZG_tend
        (Eventually.of_forall fun _ ↦ bot_le)
        (Eventually.of_forall fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
    have hG_lp (k : ℕ) : MemLp (G k) 2 P :=
      (hW.memLp_itoIntegral hc (hS'_bi k) t).ae_eq
        ((hW.itoIntegral_simpleHolding_indist hc (hτ'_mono k) (ha'_sm k)
          (ha'_lp k)).ae_eq_eval t)
    have ht2 : Tendsto (fun k ↦
        eLpNorm (fun ω ↦ Z ω * G k ω - Z ω * hW.itoIntegral H t ω) 1 P) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k ↦ eLpNorm Z 2 P * eLpNorm (hW.itoIntegral H t - G k) 2 P)
          atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul hG_tend (Or.inr hZ_lp.eLpNorm_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
        (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun k ↦ ?_)
      have hdiff_asm : AEStronglyMeasurable (G k - hW.itoIntegral H t) P :=
        (hG_lp k).aestronglyMeasurable.sub (hW.memLp_itoIntegral hc hH t).aestronglyMeasurable
      have hheq : (fun ω ↦ Z ω * G k ω - Z ω * hW.itoIntegral H t ω) =
          Z * (G k - hW.itoIntegral H t) := by ext ω; simp only [Pi.mul_apply, Pi.sub_apply]; ring
      rw [hheq, eLpNorm_one_eq_lintegral_eNorm (hZ_lp.aestronglyMeasurable.mul hdiff_asm),
        show eLpNorm (hW.itoIntegral H t - G k) 2 P = eLpNorm (G k - hW.itoIntegral H t) 2 P
          from eLpNorm_sub_comm _ _ 2 P,
        eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top,
        eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top,
        eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
      · simp only [ENNReal.toReal_ofNat, Pi.mul_apply, eNorm_mul]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
          hZ_lp.aestronglyMeasurable.eNorm hdiff_asm.eNorm
      · exact hdiff_asm
      · exact hZ_lp.aestronglyMeasurable
    have hconst_le : ∀ k, eLpNorm
        (hW.itoIntegral (fun s ω ↦ Z ω * H s ω) t - fun ω ↦ Z ω * hW.itoIntegral H t ω) 1 P ≤
        eLpNorm (hW.itoIntegral (fun s ω ↦ Z ω * H s ω) t - fun ω ↦ Z ω * G k ω) 1 P +
        eLpNorm (fun ω ↦ Z ω * G k ω - Z ω * hW.itoIntegral H t ω) 1 P := fun k ↦ by
      have hsum : (hW.itoIntegral (fun s ω ↦ Z ω * H s ω) t - fun ω ↦ Z ω * hW.itoIntegral H t ω) =
          (hW.itoIntegral (fun s ω ↦ Z ω * H s ω) t - fun ω ↦ Z ω * G k ω) +
          (fun ω ↦ Z ω * G k ω - Z ω * hW.itoIntegral H t ω) := by
        ext ω; simp only [Pi.sub_apply, Pi.add_apply]; ring
      rw [hsum]
      exact eLpNorm_add_le le_rfl
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using ht1.add ht2) hconst_le) bot_le
  exact ((eLpNorm_eq_zero_iff one_ne_zero).mp h1_zero).mono fun ω hω ↦
    sub_eq_zero.mp hω

/-- If `H` vanishes strictly past `b`, then
`hW.itoIntegral H t =ᵐ[P] hW.itoIntegral H (min t b)`. -/
lemma itoIntegral_eq_at_horizon_of_vanish_gt
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {b : ℝ≥0} {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (hzero : ∀ s ω, b < s → H s ω = 0) (t : ℝ≥0) :
    hW.itoIntegral H t =ᵐ[P] hW.itoIntegral H (min t b) := by
  have heq : (fun s ω ↦ if s ≤ b then H s ω else 0) = H := by
    ext s ω; by_cases hs : s ≤ b
    · simp [hs]
    · simp [hs, hzero s ω (lt_of_not_ge hs)]
  have hind := (hW.itoIntegral_indicator_Iic_indist hc hH b).ae_eq_eval t
  rwa [heq] at hind

private lemma brownianIntegrable_finset_sum {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {ι : Type*}
    (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ k ∈ s, BrownianIntegrable ℱ P (H k)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ k ∈ s, H k t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨stronglyMeasurable_const, fun _ ↦ ?_⟩
    exact MemLp.zero
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk))

private lemma itoIntegral_finset_sum {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ι : Type*} (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ k ∈ s, BrownianIntegrable ℱ P (H k)) (t : ℝ≥0) :
    hW.itoIntegral (fun u ω ↦ ∑ k ∈ s, H k u ω) t =ᵐ[P]
      fun ω ↦ ∑ k ∈ s, hW.itoIntegral (H k) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [(hW.itoIntegral_zero_indist hc).ae_eq_eval t] with ω hω
    simpa only [Finset.sum_empty] using (show hW.itoIntegral (fun _ _ ↦ 0) t ω = 0 from hω)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum_bi := brownianIntegrable_finset_sum s fun k hk ↦ hH k (Finset.mem_insert_of_mem hk)
    filter_upwards [(hW.itoIntegral_add_indist hc (hH a (Finset.mem_insert_self a s))
        hsum_bi).ae_eq_eval t,
      ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk)] with ω h1 h2
    change hW.itoIntegral (H a + fun t ω ↦ ∑ k ∈ s, H k t ω) t ω = _
    simp only [Pi.add_apply] at h1
    rw [h1, h2]

/-! ### Section 2: Continuous-Time Martingale Representation and Pathwise Supremum Domination -/

section
variable {Ω : Type*} [MeasurableSpace Ω]
  {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
  {B : Fin r → ℝ≥0 → Ω → ℝ} {hB : IsFilteredIndepPreBrownian ℱ B P}
  {T : ℝ≥0} {D : Set (EuclideanSpace ℝ (Fin d))}
  {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
  {g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ξ : EuclideanSpace ℝ (Fin d)} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
  {Lbs h₀ : ℝ}

/-- Continuous-time martingale integrand `H^{(n,θ)}_j(s, ω)` on `[0, T]` for channel `j`. -/
noncomputable def thetaMartIntegrand (B : Fin r → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (D : Set (EuclideanSpace ℝ (Fin d)))
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ξ : EuclideanSpace ℝ (Fin d)) (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (θ : ℝ) (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ m ∈ Finset.range n, ∑ i : Fin d,
    (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
      stepDiffIntegrand B T D b σ g ξ V n θ m i j s ω

private lemma approxErr_coord_sm_lp (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {m : ℕ} (hm : m ≤ n) (i : Fin d) :
    StronglyMeasurable[ℱ (gridTime T n m)]
      (fun ω ↦ (approxErr B T D b σ g ξ V n θ m ω).ofLp i) ∧
    MemLp (fun ω ↦ (approxErr B T D b σ g ξ V n θ m ω).ofLp i) 2 P := by
  have hsm : StronglyMeasurable[ℱ (gridTime T n m)]
      (fun ω ↦ (approxErr B T D b σ g ξ V n θ m ω).ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable
      (approxErr_stronglyMeasurable hA hn hh hθ0 hθ1 hm)
  refine ⟨hsm, (approxErr_memLp_two hc hA hn hh hθ0 hθ1 hm).norm.mono
    (hsm.mono (ℱ.le _)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
  exact PiLp.norm_apply_le (approxErr B T D b σ g ξ V n θ m ω) i

/-- `BrownianIntegrable` for each channel `j` of `thetaMartIntegrand`. -/
lemma brownianIntegrable_thetaMartIntegrand
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) (j : Fin r) :
    BrownianIntegrable ℱ P (thetaMartIntegrand B T D b σ g ξ V n θ j) := by
  have := hB.isProbabilityMeasure
  refine brownianIntegrable_finset_sum (Finset.range n) fun m hm ↦ ?_
  have hm_lt : m < n := Finset.mem_range.mp hm
  refine brownianIntegrable_finset_sum Finset.univ fun i _ ↦ ?_
  obtain ⟨hsm, hlp⟩ := approxErr_coord_sm_lp hc hA hn hh hθ0 hθ1 hm_lt.le i
  refine brownianIntegrable_mul_of_stronglyMeasurable_Ioc (gridTime_mono T n (Nat.le_succ m))
    hsm hlp (brownianIntegrable_stepDiffIntegrand hA hn hh hθ0 hθ1 hm_lt i j)
    (fun s ω hne ↦ by
      by_contra hnot
      simp only [stepDiffIntegrand_def, hnot, ↓reduceIte] at hne
      exact hne rfl)
    (by positivity [hA.hLbs_pos.le]) (fun s ω ↦ abs_stepDiffIntegrand_le hA hm_lt θ i j s ω)

/-- At each grid node `t_ℓ` (`ℓ ≤ n`), `indepMultiIto hB (thetaMartIntegrand ...) t_ℓ` equals
`∑ m ∈ Finset.range ℓ, ⟪approxErr ... m, Rsigma ... m + rSigma ... m⟫` almost surely. -/
lemma indepMultiIto_thetaMartIntegrand_gridTime_ae
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    indepMultiIto hB (thetaMartIntegrand B T D b σ g ξ V n θ) (gridTime T n ℓ) =ᵐ[P]
      fun ω ↦ ∑ m ∈ Finset.range ℓ, ⟪approxErr B T D b σ g ξ V n θ m ω,
        Rsigma B T D b σ g ξ V n θ m ω + rSigma hB T σ V n m ω⟫_ℝ := by
  have := hB.isProbabilityMeasure
  set tℓ := gridTime T n ℓ
  have hterm_bi (m : ℕ) (hm : m < n) (i : Fin d) (j : Fin r) :
      BrownianIntegrable ℱ P (fun s ω ↦ (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
        stepDiffIntegrand B T D b σ g ξ V n θ m i j s ω) := by
    obtain ⟨hsm, hlp⟩ := approxErr_coord_sm_lp hc hA hn hh hθ0 hθ1 hm.le i
    exact brownianIntegrable_mul_of_stronglyMeasurable_Ioc (gridTime_mono T n (Nat.le_succ m))
      hsm hlp (brownianIntegrable_stepDiffIntegrand hA hn hh hθ0 hθ1 hm i j)
      (fun s ω hne ↦ by
        by_contra hnot; simp only [stepDiffIntegrand_def, hnot, ↓reduceIte] at hne; exact hne rfl)
      (by positivity [hA.hLbs_pos.le]) (fun s ω ↦ abs_stepDiffIntegrand_le hA hm θ i j s ω)
  have hcoord (j : Fin r) :
      (hB.coord_isFilteredPreBrownianReal j).itoIntegral
        (thetaMartIntegrand B T D b σ g ξ V n θ j) tℓ =ᵐ[P]
      fun ω ↦ ∑ m ∈ Finset.range ℓ, ∑ i : Fin d,
        (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (stepDiffIntegrand B T D b σ g ξ V n θ m i j) (gridTime T n (m + 1)) ω := by
    let hW := hB.coord_isFilteredPreBrownianReal j
    have hsum1 := itoIntegral_finset_sum hW (hc j) (Finset.range n)
      (fun m hm ↦ brownianIntegrable_finset_sum Finset.univ
        fun i _ ↦ hterm_bi m (Finset.mem_range.mp hm) i j) tℓ
    have hsum2 (m : ℕ) (hm : m < n) := itoIntegral_finset_sum hW (hc j) Finset.univ
      (fun i _ ↦ hterm_bi m hm i j) tℓ
    have hlt (m : ℕ) (hm : m < ℓ) (i : Fin d) :
        hW.itoIntegral (fun s ω ↦ (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
          stepDiffIntegrand B T D b σ g ξ V n θ m i j s ω) tℓ =ᵐ[P]
        fun ω ↦ (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
          hW.itoIntegral (stepDiffIntegrand B T D b σ g ξ V n θ m i j)
            (gridTime T n (m + 1)) ω := by
      have hmn : m < n := hm.trans_le hℓ
      obtain ⟨hsm, hlp⟩ := approxErr_coord_sm_lp hc hA hn hh hθ0 hθ1 hmn.le i
      have hmul := itoIntegral_mul_of_stronglyMeasurable_Ioc hW (hc j)
        (gridTime_mono T n (Nat.le_succ m)) hsm hlp
        (brownianIntegrable_stepDiffIntegrand hA hn hh hθ0 hθ1 hmn i j)
        (fun s ω hne ↦ by
          by_contra hnot; simp only [stepDiffIntegrand_def, hnot, ↓reduceIte] at hne; exact hne rfl)
        (by positivity [hA.hLbs_pos.le]) (fun s ω ↦ abs_stepDiffIntegrand_le hA hmn θ i j s ω) tℓ
      have hhor := itoIntegral_eq_at_horizon_of_vanish_gt hW (hc j)
        (brownianIntegrable_stepDiffIntegrand hA hn hh hθ0 hθ1 hmn i j)
        (fun s ω hs ↦ stepDiffIntegrand_vanish_gt _ _ _ _ _ _ _ _ _ _ _ _ _ hs ω) tℓ
      rw [min_eq_right (gridTime_mono T n hm)] at hhor
      filter_upwards [hmul, hhor] with ω h1 h2; rw [h1, h2]
    have hge (m : ℕ) (hm : m < n) (hmℓ : ¬ m < ℓ) (i : Fin d) :
        hW.itoIntegral (fun s ω ↦ (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
          stepDiffIntegrand B T D b σ g ξ V n θ m i j s ω) tℓ =ᵐ[P] 0 :=
      itoIntegral_eq_zero_of_vanish_le hW (hc j) (hterm_bi m hm i j) fun u ω hu ↦ by
        rw [stepDiffIntegrand_vanish_le _ _ _ _ _ _ _ _ _ _ _ _ _
          (hu.trans (gridTime_mono T n (le_of_not_gt hmℓ))) ω, mul_zero]
    have hall_m : ∀ᵐ ω ∂P, ∀ m < n,
        hW.itoIntegral (fun u ω' ↦ ∑ i : Fin d, (approxErr B T D b σ g ξ V n θ m ω').ofLp i *
          stepDiffIntegrand B T D b σ g ξ V n θ m i j u ω') tℓ ω =
        if m < ℓ then ∑ i : Fin d, (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
          hW.itoIntegral (stepDiffIntegrand B T D b σ g ξ V n θ m i j)
            (gridTime T n (m + 1)) ω else 0 := by
      rw [ae_all_iff]; intro m
      by_cases hmn : m < n
      · by_cases hmℓ : m < ℓ
        · filter_upwards [hsum2 m hmn, ae_all_iff.mpr (hlt m hmℓ)] with ω hs hi _
          rw [ite_eq_left hmℓ, hs]
          exact Finset.sum_congr rfl fun i _ ↦ hi i
        · filter_upwards [hsum2 m hmn, ae_all_iff.mpr (hge m hmn hmℓ)] with ω hs hi _
          rw [ite_eq_right hmℓ, hs]
          exact Finset.sum_eq_zero fun i _ ↦ hi i
      · exact .of_forall fun ω h ↦ False.elim (hmn h)
    filter_upwards [hsum1, hall_m] with ω hs1 hm_eq
    change hW.itoIntegral (thetaMartIntegrand B T D b σ g ξ V n θ j) tℓ ω = _
    rw [show thetaMartIntegrand B T D b σ g ξ V n θ j = fun u ω' ↦ ∑ m ∈ Finset.range n,
      ∑ i : Fin d, (approxErr B T D b σ g ξ V n θ m ω').ofLp i *
        stepDiffIntegrand B T D b σ g ξ V n θ m i j u ω' from rfl, hs1]
    rw [Finset.sum_congr rfl fun m hm ↦ hm_eq m (Finset.mem_range.mp hm)]
    rw [← Finset.sum_filter,
      show (Finset.range n).filter (· < ℓ) = Finset.range ℓ from
        Finset.ext fun m ↦ by simp only [Finset.mem_filter, Finset.mem_range]; omega]
  have hstep_ae : ∀ m i, ∀ᵐ ω ∂P, m < n →
      indepMultiIto hB (stepDiffIntegrand B T D b σ g ξ V n θ m i) (gridTime T n (m + 1)) ω =
        (Rsigma B T D b σ g ξ V n θ m ω + rSigma hB T σ V n m ω).ofLp i := fun m i ↦
    if hm : m < n then
      (indepMultiIto_stepDiffIntegrand_ae hc hA hn hh hθ0 hθ1 hm i).mono fun _ hω _ ↦ hω
    else .of_forall fun _ h ↦ False.elim (hm h)
  filter_upwards [ae_all_iff.mpr hcoord,
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr (hstep_ae m)] with ω hj hstep
  simp only [indepMultiIto_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m < n := (Finset.mem_range.mp hm).trans_le hℓ
  rw [Finset.sum_comm, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, RCLike.inner_apply, conj_trivial, mul_comm]
  congr 1
  simpa [indepMultiIto_apply] using hstep m i hmn

/-- Pathwise supremum domination inequality for the discrete approximation error. -/
lemma thetaScheme_exists_pathwise_sup_dom
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ θ₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ₀) (hθ₀_1 : θ₀ < 1 / 2) :
    ∀ᵐ ω ∂P, ∀ ℓ ≤ n,
      ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2 ≤
        2 * sSup ((fun t ↦
          |indepMultiIto hB (thetaMartIntegrand B T D b σ g ξ V n θ) t ω|) '' Set.Icc 0 T) +
        ∑ m ∈ Finset.range n, thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω := by
  have hθ1 : θ < 1 / 2 := hθ.trans_lt hθ₀_1
  have hLbs : 0 ≤ Lbs := hA.hLbs_pos.le
  have hM_bi : ∀ j, BrownianIntegrable ℱ P (thetaMartIntegrand B T D b σ g ξ V n θ j) :=
    brownianIntegrable_thetaMartIntegrand hc hA hn hh hθ0 hθ1
  have hae_tel : ∀ᵐ ω ∂P, ∀ ℓ ≤ n,
      ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2 +
        (1 - θ) ^ 2 * ‖Rg B T D b σ g ξ V n θ ℓ ω‖ ^ 2 ≤
      2 * ∑ m ∈ Finset.range ℓ, ⟪approxErr B T D b σ g ξ V n θ m ω,
          Rsigma B T D b σ g ξ V n θ m ω + rSigma hB T σ V n m ω⟫_ℝ +
        ∑ m ∈ Finset.range ℓ, thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω := by
    rw [ae_all_iff]; intro ℓ
    by_cases hℓ : ℓ ≤ n
    · exact (thetaScheme_pathwise_telescope_ae hc hA hn hh hθ0 hθ hθ₀_1 hℓ).mono
        fun ω hω _ ↦ hω
    · exact .of_forall fun ω h ↦ False.elim (hℓ h)
  have hae_mart : ∀ᵐ ω ∂P, ∀ ℓ ≤ n,
      indepMultiIto hB (thetaMartIntegrand B T D b σ g ξ V n θ) (gridTime T n ℓ) ω =
        ∑ m ∈ Finset.range ℓ, ⟪approxErr B T D b σ g ξ V n θ m ω,
          Rsigma B T D b σ g ξ V n θ m ω + rSigma hB T σ V n m ω⟫_ℝ := by
    rw [ae_all_iff]; intro ℓ
    by_cases hℓ : ℓ ≤ n
    · exact (indepMultiIto_thetaMartIntegrand_gridTime_ae hc hA hn hh hθ0 hθ1 hℓ).mono
        fun ω hω _ ↦ hω
    · exact .of_forall fun ω h ↦ False.elim (hℓ h)
  filter_upwards [hae_tel, hae_mart, hB.ae_continuous_indepMultiIto hc hM_bi] with
    ω htel hmart hcont ℓ hℓ
  have hRg_nn : 0 ≤ (1 - θ) ^ 2 * ‖Rg B T D b σ g ξ V n θ ℓ ω‖ ^ 2 := by positivity
  have htel_ℓ := htel ℓ hℓ
  have hmart_ℓ := hmart ℓ hℓ
  have hbdd : BddAbove ((fun t ↦
      |indepMultiIto hB (thetaMartIntegrand B T D b σ g ξ V n θ) t ω|) '' Set.Icc 0 T) :=
    (isCompact_Icc.image (continuous_abs.comp hcont)).bddAbove
  have htℓ_mem : gridTime T n ℓ ∈ Set.Icc 0 T := ⟨zero_le, gridTime_le_T hℓ⟩
  have hM_le : ∑ m ∈ Finset.range ℓ, ⟪approxErr B T D b σ g ξ V n θ m ω,
      Rsigma B T D b σ g ξ V n θ m ω + rSigma hB T σ V n m ω⟫_ℝ ≤
      sSup ((fun t ↦
        |indepMultiIto hB (thetaMartIntegrand B T D b σ g ξ V n θ) t ω|) '' Set.Icc 0 T) := by
    rw [← hmart_ℓ]
    exact (le_abs_self _).trans (le_csSup hbdd ⟨gridTime T n ℓ, htℓ_mem, rfl⟩)
  have hrem_le : ∑ m ∈ Finset.range ℓ,
      thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω ≤
      ∑ m ∈ Finset.range n, thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hℓ)
      fun m _ _ ↦ thetaStepNonnegRem_nonneg hLbs θ₀ hθ₀_1 n θ m ω
  linarith

/-! ### Section 3: Uniform $L^2$-Supremum Bounds and `Theorem main_3` -/

private lemma stronglyMeasurable_finset_sup' {ι : Type*}
    (S : Finset ι) (hS : S.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ S, StronglyMeasurable (f i)) :
    StronglyMeasurable (fun ω ↦ S.sup' hS (fun i ↦ f i ω)) := by
  classical
  induction S using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | cons a s ha ih =>
    by_cases hs : s.Nonempty
    · have heq : (fun ω ↦ (Finset.cons a s ha).sup' hS (fun i ↦ f i ω)) =
          fun ω ↦ max (f a ω) (s.sup' hs (fun i ↦ f i ω)) := by
        ext ω; exact Finset.sup'_cons hs (fun i ↦ f i ω)
      rw [heq]
      exact (hf a (Finset.mem_cons_self a s)).sup
        (ih hs fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simpa using hf a (Finset.mem_cons_self a _)

/-- The finite supremum of `‖approxErr ... ℓ ω‖ ^ 2` over `ℓ ∈ Icc 0 n` is `P`-integrable. -/
lemma integrable_finsetSup'_sq_approxErr
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) :
    Integrable (fun ω ↦ (Finset.Icc 0 n).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
      (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2)) P := by
  have := hB.isProbabilityMeasure
  let S : Finset ℕ := Finset.Icc 0 n
  have hS : S.Nonempty := ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
  have hmeas : StronglyMeasurable (fun ω ↦ S.sup' hS
      (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2)) :=
    stronglyMeasurable_finset_sup' S hS fun ℓ hℓ ↦
      ((approxErr_stronglyMeasurable hA hn hh hθ0 hθ1
        (Finset.mem_Icc.mp hℓ).2).mono (ℱ.le _)).norm.pow 2
  have hdom : Integrable (fun ω ↦ ∑ ℓ ∈ S, ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2) P :=
    integrable_finsetSum S fun ℓ hℓ ↦
      integrable_sq_approxErr hc hA hn hh hθ0 hθ1 (Finset.mem_Icc.mp hℓ).2
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ S.sup' hS (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2) :=
    (sq_nonneg _).trans (Finset.le_sup' (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2)
      (Finset.left_mem_Icc.mpr (Nat.zero_le n)))
  rw [Real.norm_of_nonneg hnn]
  exact Finset.sup'_le hS _ fun ℓ hℓ ↦
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (‖approxErr B T D b σ g ξ V n θ k ω‖)) hℓ

/-- The finite supremum of `‖approxErr ... ℓ ω‖ ^ 2` over `ℓ ∈ Icc 1 n` (`1 ≤ n`) is
`P`-integrable and equals the `Icc 0 n` supremum almost surely. -/
lemma integrable_finsetSup'_Icc_sq_approxErr
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) :
    Integrable (fun ω ↦ (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2)) P := by
  have := hB.isProbabilityMeasure
  have hmeas : StronglyMeasurable (fun ω ↦
      (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2)) :=
    stronglyMeasurable_finset_sup' (Finset.Icc 1 n) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      fun ℓ hℓ ↦ ((approxErr_stronglyMeasurable hA hn hh hθ0 hθ1
        (Finset.mem_Icc.mp hℓ).2).mono (ℱ.le _)).norm.pow 2
  refine (integrable_finsetSup'_sq_approxErr hc hA hn hh hθ0 hθ1).mono'
    hmeas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2) :=
    (sq_nonneg _).trans (Finset.le_sup' (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2)
      (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
  rw [Real.norm_of_nonneg hnn]
  exact Finset.sup'_le _ _ fun ℓ hℓ ↦
    Finset.le_sup' (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le ℓ, (Finset.mem_Icc.mp hℓ).2⟩)

private lemma setIntegral_Ioc_indicator (a b t : ℝ≥0) (hbt : b ≤ t) (f : ℝ≥0 → ℝ) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t, (if a < s ∧ s ≤ b then f s else 0) ∂nnvolume =
      ∫ s in Set.Ioc a b, f s ∂nnvolume := by
  have hEq : Set.EqOn (fun s ↦ if a < s ∧ s ≤ b then f s else 0)
      ((Set.Ioc a b).indicator f) (Set.Ioc (0 : ℝ≥0) t) := fun s _ ↦ by
    dsimp only; split_ifs with h
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
  rw [setIntegral_congr_fun measurableSet_Ioc hEq, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc zero_le hbt)]

private lemma integral_Ioc_V_sub_sq_le' (hA : Assump2 hB T D b σ g ξ V Lbs h₀) (n ℓ : ℕ) {B_V : ℝ}
    (hVdiff : ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      Integrable (fun ω ↦ ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2) P ∧
      ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ B_V) :
    Integrable (fun p : ℝ≥0 × Ω ↦
        ‖V p.1 p.2 - V (gridTime T n ℓ) p.2‖ ^ 2 + |(p.1 : ℝ) - (gridTime T n ℓ : ℝ)|)
      ((nnvolume.restrict (Set.Ioc (gridTime T n ℓ) (gridTime T n (ℓ + 1)))).prod P) ∧
    ∫ p : ℝ≥0 × Ω,
        (‖V p.1 p.2 - V (gridTime T n ℓ) p.2‖ ^ 2 + |(p.1 : ℝ) - (gridTime T n ℓ : ℝ)|)
      ∂((nnvolume.restrict (Set.Ioc (gridTime T n ℓ) (gridTime T n (ℓ + 1)))).prod P) ≤
      (B_V + gridStep T n) * gridStep T n := by
  have := hB.isProbabilityMeasure
  set tℓ := gridTime T n ℓ; set tℓ1 := gridTime T n (ℓ + 1)
  set μ := nnvolume.restrict (Set.Ioc tℓ tℓ1)
  have htℓ_le : tℓ ≤ tℓ1 := gridTime_mono T n (Nat.le_succ ℓ)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hμ_real : μ.real Set.univ = gridStep T n := by
    rw [Measure.real, Measure.restrict_apply_univ, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub htℓ_le, gridTime_succ_sub]
  let F : ℝ≥0 × Ω → ℝ := fun p ↦ ‖V p.1 p.2 - V tℓ p.2‖ ^ 2 + |(p.1 : ℝ) - (tℓ : ℝ)|
  have hm : Measurable F :=
    ((((hA.isSol.isStronglyPredictable.measurable.mono ℱ.predictable_le_prod le_rfl).comp
      (measurable_fst.prodMk measurable_snd)).sub
      (((hA.isSol.isStronglyPredictable.stronglyAdapted tℓ).mono
        (ℱ.le tℓ)).measurable.comp measurable_snd)).norm.pow_const 2).add
      (continuous_abs.measurable.comp
        ((NNReal.continuous_coe.measurable.comp measurable_fst).sub measurable_const))
  have hF_nn : ∀ p : ℝ≥0 × Ω, 0 ≤ F p := fun p ↦ by positivity
  have hslice_int (s : ℝ≥0) (hs : s ∈ Set.Ioc tℓ tℓ1) :
      Integrable (fun ω ↦ F (s, ω)) P ∧ ∫ ω, F (s, ω) ∂P ≤ B_V + gridStep T n := by
    obtain ⟨hs_int, hs_le⟩ := hVdiff s ⟨hs.1.le, hs.2⟩
    have hc_int : Integrable (fun _ : Ω ↦ |(s : ℝ) - (tℓ : ℝ)|) P := integrable_const _
    have hdt : |(s : ℝ) - (tℓ : ℝ)| ≤ gridStep T n := by
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
      linarith [(NNReal.coe_le_coe.mpr hs.2), gridTime_succ_sub T n ℓ]
    refine ⟨hs_int.add hc_int, ?_⟩
    rw [integral_add hs_int hc_int, integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith
  have hF_int : Integrable F (μ.prod P) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
    have hle : ∀ s ∈ Set.Ioc tℓ tℓ1, ∫⁻ ω, ‖F (s, ω)‖ₑ ∂P ≤
        ENNReal.ofReal (B_V + gridStep T n) := fun s hs ↦ by
      have hae : (fun ω ↦ ‖F (s, ω)‖ₑ) = fun ω ↦ ENNReal.ofReal (F (s, ω)) :=
        funext fun ω ↦ Real.eNorm_eq_ofReal (hF_nn (s, ω))
      rw [hae, ← ofReal_integral_eq_lintegral_ofReal (hslice_int s hs).1
        (.of_forall fun ω ↦ hF_nn (s, ω))]
      exact ENNReal.ofReal_le_ofReal (hslice_int s hs).2
    calc ∫⁻ s, ∫⁻ ω, ‖F (s, ω)‖ₑ ∂P ∂μ
        ≤ ∫⁻ _s, ENNReal.ofReal (B_V + gridStep T n) ∂μ := setLIntegral_mono' measurableSet_Ioc hle
      _ = ENNReal.ofReal (B_V + gridStep T n) * μ Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine ⟨hF_int, ?_⟩
  rw [integral_prod F hF_int]
  have hae_le : (fun s ↦ ∫ ω, F (s, ω) ∂P) ≤ᵐ[μ] fun _ ↦ B_V + gridStep T n :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ (hslice_int s hs).2
  exact (integral_mono_ae hF_int.integral_prod_left (integrable_const _) hae_le).trans_eq
    (by rw [integral_const, smul_eq_mul, hμ_real, mul_comm])

private lemma sq_add3_le (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

/-- Uniform $L^2(P)$ supremum squared error bound over `ℓ ∈ Icc 0 n`. -/
theorem thetaScheme_sup_sq_error_uniform (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ θ₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ₀) (hθ₀_1 : θ₀ < 1 / 2) {C : ℝ} (hC : 0 ≤ C)
    (hrg : ∀ ℓ < n, Integrable (fun ω ↦ ‖rg T g V n θ ℓ ω‖ ^ 2) P ∧
      ∫ ω, ‖rg T g V n θ ℓ ω‖ ^ 2 ∂P ≤ C * (gridStep T n) ^ 3)
    (hVdiff : ∀ ℓ < n, ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ C * gridStep T n) :
    ∫ ω, (Finset.Icc 0 n).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
        (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2) ∂P ≤
      thetaSchemeSupSqFactor T Lbs C θ₀ * gridStep T n := by
  have := hB.isProbabilityMeasure
  have hθ1 : θ < 1 / 2 := hθ.trans_lt hθ₀_1
  have hLbs : 0 ≤ Lbs := hA.hLbs_pos.le
  set Δt := gridStep T n
  have hΔt : 0 ≤ Δt := gridStep_nonneg T n
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn_dt : (n : ℝ) * Δt = (T : ℝ) := by
    dsimp only [Δt]; rw [gridStep_def, mul_div_cancel₀ _ hn_ne]
  let S_idx : Finset ℕ := Finset.Icc 0 n
  have hS_idx : S_idx.Nonempty := ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
  let E_max : Ω → ℝ := fun ω ↦ S_idx.sup' hS_idx
    (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2)
  let H : Fin r → ℝ≥0 → Ω → ℝ := thetaMartIntegrand B T D b σ g ξ V n θ
  let S_mart : Ω → ℝ := fun ω ↦ sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T)
  let Dsum : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.range n,
    thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω
  have hH_bi : ∀ j, BrownianIntegrable ℱ P (H j) :=
    brownianIntegrable_thetaMartIntegrand hc hA hn hh hθ0 hθ1
  have hE_int : Integrable E_max P := integrable_finsetSup'_sq_approxErr hc hA hn hh hθ0 hθ1
  have hS_int : Integrable S_mart P :=
    ((hB.martingale_indepMultiIto hc hH_bi).memLp_sSup_abs_Icc
      (hB.ae_continuous_indepMultiIto hc hH_bi) T
      (hB.memLp_indepMultiIto hc hH_bi T)).mono_exponent one_le_two |>.integrable le_rfl
  have hD_int : Integrable Dsum P := integrable_finsetSum (Finset.range n) fun m hm ↦
    integrable_thetaStepNonnegRem hc hA hn hh hθ0 hθ1 θ₀ (Finset.mem_range.mp hm)
      (hrg m (Finset.mem_range.mp hm)).1
  have hdom_ae : E_max ≤ᵐ[P] fun ω ↦ 2 * S_mart ω + Dsum ω := by
    filter_upwards [thetaScheme_exists_pathwise_sup_dom hc hA hn hh hθ0 hθ hθ₀_1] with ω hω
    exact Finset.sup'_le hS_idx _ fun ℓ hℓ ↦ hω ℓ (Finset.mem_Icc.mp hℓ).2
  have hE_le_SD : ∫ ω, E_max ω ∂P ≤ 2 * ∫ ω, S_mart ω ∂P + ∫ ω, Dsum ω ∂P := by
    refine (integral_mono_ae hE_int ((hS_int.const_mul 2).add hD_int) hdom_ae).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (hS_int.const_mul 2) hD_int, integral_const_mul]
  have hKpt_nn : 0 ≤ thetaSchemePointwiseSqFactor T Lbs C θ₀ := by
    have hY : 0 ≤ thetaYoungFactor θ₀ := zero_le_one.trans (one_le_thetaYoungFactor hθ₀_1)
    rw [thetaSchemePointwiseSqFactor_def, stepForcingFactor_def]; positivity
  have hpt (m : ℕ) (hm : m ≤ n) :
      ∫ ω, ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P ≤
        thetaSchemePointwiseSqFactor T Lbs C θ₀ * Δt :=
    thetaScheme_pointwise_sq_error_uniform hc hA hn hh hθ0 hθ hθ₀_1 hC hrg hVdiff hm
  have hD_le : ∫ ω, Dsum ω ∂P ≤
      (gronwallRate T Lbs θ₀ * (T : ℝ) * thetaSchemePointwiseSqFactor T Lbs C θ₀ +
        (T : ℝ) * stepForcingFactor T Lbs C θ₀) * Δt := by
    have hD_eq : ∫ ω, Dsum ω ∂P = ∑ m ∈ Finset.range n,
        ∫ ω, thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω ∂P :=
      integral_finsetSum _ fun m hm ↦ integrable_thetaStepNonnegRem hc hA hn hh hθ0 hθ1 θ₀
        (Finset.mem_range.mp hm) (hrg m (Finset.mem_range.mp hm)).1
    have hterm_le : ∑ m ∈ Finset.range n,
        ∫ ω, thetaStepNonnegRem (hB := hB) B T D b σ g ξ V Lbs θ₀ n θ m ω ∂P ≤
        ∑ _m ∈ Finset.range n,
          (gronwallRate T Lbs θ₀ * Δt * (thetaSchemePointwiseSqFactor T Lbs C θ₀ * Δt) +
            stepForcingFactor T Lbs C θ₀ * Δt ^ 2) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hY : 0 ≤ thetaYoungFactor θ₀ := zero_le_one.trans (one_le_thetaYoungFactor hθ₀_1)
      have hgr_nn : 0 ≤ gronwallRate T Lbs θ₀ * Δt := by
        rw [gronwallRate_def]; positivity
      exact (integral_thetaStepNonnegRem_le hc hA hn hh hθ0 hθ hθ₀_1 hC hm_lt
        (hrg m hm_lt) (hVdiff m hm_lt)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (hpt m hm_lt.le) hgr_nn) le_rfl)
    rw [hD_eq]
    refine hterm_le.trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (n : ℝ) * (gronwallRate T Lbs θ₀ * Δt * (thetaSchemePointwiseSqFactor T Lbs C θ₀ * Δt) +
            stepForcingFactor T Lbs C θ₀ * Δt ^ 2)
        = (gronwallRate T Lbs θ₀ * ((n : ℝ) * Δt) * thetaSchemePointwiseSqFactor T Lbs C θ₀ +
            ((n : ℝ) * Δt) * stepForcingFactor T Lbs C θ₀) * Δt := by ring
      _ = (gronwallRate T Lbs θ₀ * (T : ℝ) * thetaSchemePointwiseSqFactor T Lbs C θ₀ +
            (T : ℝ) * stepForcingFactor T Lbs C θ₀) * Δt := by rw [hn_dt]
  have hIoc_V (m : ℕ) (hm : m < n) := integral_Ioc_V_sub_sq_le' hA n m fun s hs ↦
    ⟨((hA.memLp_two_V hc (hs.2.trans (gridTime_le_T hm))).sub
      (hA.memLp_two_V hc ((gridTime_mono T n (Nat.le_succ m)).trans
        (gridTime_le_T hm)))).norm.integrable_sq, hVdiff m hm s hs⟩
  let Q : Ω → ℝ := fun ω ↦ 3 * Lbs ^ 2 * ∑ m ∈ Finset.range n,
    ((∫ s in Set.Ioc (gridTime T n m) (gridTime T n (m + 1)),
      (‖V s ω - V (gridTime T n m) ω‖ ^ 2 + |(s : ℝ) - (gridTime T n m : ℝ)|) ∂nnvolume) +
      Δt * ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2)
  have hQ_m (m : ℕ) (hm : m ∈ Finset.range n) : Integrable (fun ω ↦
      (∫ s in Set.Ioc (gridTime T n m) (gridTime T n (m + 1)),
        (‖V s ω - V (gridTime T n m) ω‖ ^ 2 + |(s : ℝ) - (gridTime T n m : ℝ)|) ∂nnvolume) +
        Δt * ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2) P :=
    (hIoc_V m (Finset.mem_range.mp hm)).1.integral_prod_right.add
      ((integrable_sq_approxErr hc hA hn hh hθ0 hθ1
        (Finset.mem_range.mp hm).le).const_mul Δt)
  have hQ_int : Integrable Q P :=
    (integrable_finsetSum (Finset.range n) hQ_m).const_mul (3 * Lbs ^ 2)
  have hQ_le : ∫ ω, Q ω ∂P ≤
      3 * Lbs ^ 2 * (1 + C + thetaSchemePointwiseSqFactor T Lbs C θ₀) * (T : ℝ) * Δt := by
    rw [integral_const_mul, integral_finsetSum (Finset.range n) hQ_m]
    have hsum_le : ∑ m ∈ Finset.range n, ∫ ω,
        ((∫ s in Set.Ioc (gridTime T n m) (gridTime T n (m + 1)),
          (‖V s ω - V (gridTime T n m) ω‖ ^ 2 + |(s : ℝ) - (gridTime T n m : ℝ)|) ∂nnvolume) +
          Δt * ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2) ∂P ≤
        ∑ _m ∈ Finset.range n, ((1 + C + thetaSchemePointwiseSqFactor T Lbs C θ₀) * Δt ^ 2) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hm_lt : m < n := Finset.mem_range.mp hm
      have h1 := (hIoc_V m hm_lt).1.integral_prod_right
      have h2 := (integrable_sq_approxErr hc hA hn hh hθ0 hθ1 hm_lt.le).const_mul Δt
      rw [integral_add h1 h2, integral_const_mul, ← integral_prod_symm _ (hIoc_V m hm_lt).1]
      have hA1 : ∫ p : ℝ≥0 × Ω,
          (‖V p.1 p.2 - V (gridTime T n m) p.2‖ ^ 2 + |(p.1 : ℝ) - (gridTime T n m : ℝ)|)
          ∂((nnvolume.restrict (Set.Ioc (gridTime T n m) (gridTime T n (m + 1)))).prod P) ≤
          (C * Δt + Δt) * Δt := (hIoc_V m hm_lt).2
      have hA2 : Δt * ∫ ω, ‖approxErr B T D b σ g ξ V n θ m ω‖ ^ 2 ∂P ≤
          Δt * (thetaSchemePointwiseSqFactor T Lbs C θ₀ * Δt) :=
        mul_le_mul_of_nonneg_left (hpt m hm_lt.le) hΔt
      linarith
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc 3 * Lbs ^ 2 * ((n : ℝ) * ((1 + C + thetaSchemePointwiseSqFactor T Lbs C θ₀) * Δt ^ 2))
        = 3 * Lbs ^ 2 * (1 + C + thetaSchemePointwiseSqFactor T Lbs C θ₀) *
            ((n : ℝ) * Δt) * Δt := by ring
      _ = 3 * Lbs ^ 2 * (1 + C + thetaSchemePointwiseSqFactor T Lbs C θ₀) * (T : ℝ) * Δt := by
          rw [hn_dt]
  have hqv_ae : ∀ᵐ ω ∂P, multiItoQuadVar H T ω ≤ E_max ω * Q ω := by
    have hV_m : Measurable (Function.uncurry V) :=
      hA.isSol.isStronglyPredictable.measurable.mono ℱ.predictable_le_prod le_rfl
    filter_upwards [hA.isSol.ae_continuous] with ω hcont
    obtain ⟨Mω, hMω⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
      hcont.continuousOn
    let Mω' : ℝ := max Mω 0
    have hVs_le : ∀ s ≤ T, ‖V s ω‖ ≤ Mω' := fun s hs ↦
      (hMω s ⟨zero_le, hs⟩).trans (le_max_left _ _)
    have hfinT : nnvolume (Set.Ioc (0 : ℝ≥0) T) < ⊤ := by
      rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top
    have hH_meas (j : Fin r) : Measurable (fun s ↦ (H j s ω) ^ 2) :=
      (((hH_bi j).isStronglyPredictable.measurable.mono ℱ.predictable_le_prod le_rfl).comp
        (measurable_id.prodMk measurable_const)).pow_const 2
    have hH_on (j : Fin r) : IntegrableOn (fun s ↦ (H j s ω) ^ 2) (Set.Ioc 0 T) nnvolume := by
      let B_H : ℝ := ∑ m ∈ Finset.range n, ∑ _i : Fin d,
        ‖approxErr B T D b σ g ξ V n θ m ω‖ * (2 * Lbs)
      refine IntegrableOn.of_bound hfinT (hH_meas j).aestronglyMeasurable (B_H ^ 2)
        (.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      rw [abs_mul]
      exact mul_le_mul (PiLp.norm_apply_le (approxErr B T D b σ g ξ V n θ m ω) i)
        (abs_stepDiffIntegrand_le hA (Finset.mem_range.mp hm) θ i j s ω)
        (abs_nonneg _) (norm_nonneg (approxErr B T D b σ g ξ V n θ m ω))
    let G_m : ℕ → ℝ≥0 → ℝ := fun m s ↦
      if gridTime T n m < s ∧ s ≤ gridTime T n (m + 1) then
        ∑ j : Fin r, (∑ i : Fin d, (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
          (σ s (V s ω) i j - σ (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω) i j)) ^ 2
      else 0
    have hGm_meas (m : ℕ) : Measurable (G_m m) := by
      refine Measurable.ite (measurableSet_lt measurable_const measurable_id |>.inter
        (measurableSet_le measurable_id measurable_const)) ?_ measurable_const
      exact Finset.measurable_sum Finset.univ fun j _ ↦ (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (((hA.sigma_meas i j).comp
          (measurable_id.prodMk (hV_m.comp (measurable_id.prodMk measurable_const)))).sub
          measurable_const)).pow_const 2
    have hGm_on (m : ℕ) (hm_lt : m < n) : IntegrableOn (G_m m) (Set.Ioc 0 T) nnvolume := by
      refine IntegrableOn.of_bound hfinT (hGm_meas m).aestronglyMeasurable
        ((r : ℝ) * (((d : ℝ) * ‖approxErr B T D b σ g ξ V n θ m ω‖) * (2 * Lbs)) ^ 2)
        (.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (by dsimp only [G_m]; split_ifs <;> positivity)]
      dsimp only [G_m]; split_ifs with hs
      · have htm1_T : gridTime T n (m + 1) ≤ T := gridTime_le_T hm_lt
        have hsT : s ≤ T := hs.2.trans htm1_T
        have htm_T : gridTime T n m ≤ T := (gridTime_mono T n (Nat.le_succ m)).trans htm1_T
        refine (Finset.sum_le_card_nsmul Finset.univ _
          ((((d : ℝ) * ‖approxErr B T D b σ g ξ V n θ m ω‖) * (2 * Lbs)) ^ 2)
          fun j _ ↦ ?_).trans_eq (by simp)
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
        calc ∑ i : Fin d, |(approxErr B T D b σ g ξ V n θ m ω).ofLp i *
              (σ s (V s ω) i j - σ (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω) i j)|
            ≤ ∑ i : Fin d, |(approxErr B T D b σ g ξ V n θ m ω).ofLp i| * (2 * Lbs) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (by
                have ha := (abs_entry_le_frobNorm (σ s (V s ω)) i j).trans
                  (hA.coeff_reg s hsT s hsT (V s ω) 0).2.2.2.2
                have hb := (abs_entry_le_frobNorm
                  (σ (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω)) i j).trans
                  (hA.coeff_reg _ htm_T _ htm_T _ 0).2.2.2.2
                exact (abs_sub _ _).trans (by linarith)) (abs_nonneg _)
          _ = (∑ i : Fin d, |(approxErr B T D b σ g ξ V n θ m ω).ofLp i|) * (2 * Lbs) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ ((d : ℝ) * ‖approxErr B T D b σ g ξ V n θ m ω‖) * (2 * Lbs) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact (Finset.sum_le_card_nsmul Finset.univ _ ‖approxErr B T D b σ g ξ V n θ m ω‖
                fun i _ ↦ PiLp.norm_apply_le _ i).trans_eq (by simp)
      · positivity
    have hsum_s (s : ℝ≥0) : ∑ j : Fin r, (H j s ω) ^ 2 = ∑ m ∈ Finset.range n, G_m m s := by
      have hdisj : ∀ m₁ ∈ Finset.range n, ∀ m₂ ∈ Finset.range n, m₁ ≠ m₂ →
          ¬ ((gridTime T n m₁ < s ∧ s ≤ gridTime T n (m₁ + 1)) ∧
            (gridTime T n m₂ < s ∧ s ≤ gridTime T n (m₂ + 1))) := fun m₁ _ m₂ _ hne h ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact not_lt_of_ge (h.1.2.trans (gridTime_mono T n (Nat.succ_le_of_lt hlt))) h.2.1
        · exact not_lt_of_ge (h.2.2.trans (gridTime_mono T n (Nat.succ_le_of_lt hlt))) h.1.1
      have hterm_j (j : Fin r) : (H j s ω) ^ 2 = ∑ m ∈ Finset.range n,
          if gridTime T n m < s ∧ s ≤ gridTime T n (m + 1) then
            (∑ i : Fin d, (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
              (σ s (V s ω) i j - σ (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω) i j)) ^ 2
          else 0 := by
        have hH_eq : H j s ω = ∑ m ∈ Finset.range n,
            if gridTime T n m < s ∧ s ≤ gridTime T n (m + 1) then
              ∑ i : Fin d, (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
                (σ s (V s ω) i j - σ (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω) i j)
            else 0 := by
          dsimp only [H, thetaMartIntegrand]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [stepDiffIntegrand_def]
          split_ifs with hs
          · rfl
          · simp
        rw [hH_eq]
        by_cases hex : ∃ m ∈ Finset.range n, gridTime T n m < s ∧ s ≤ gridTime T n (m + 1)
        · obtain ⟨m₀, hm₀, hsm₀⟩ := hex
          rw [Finset.sum_eq_single m₀ (fun m hm hne ↦ ite_eq_right fun h ↦
                hdisj m₀ hm₀ m hm hne.symm ⟨hsm₀, h⟩) (fun h ↦ False.elim (h hm₀)),
            Finset.sum_eq_single m₀ (fun m hm hne ↦ ite_eq_right fun h ↦
                hdisj m₀ hm₀ m hm hne.symm ⟨hsm₀, h⟩) (fun h ↦ False.elim (h hm₀)),
            ite_eq_left hsm₀, ite_eq_left hsm₀]
        · have hnone : ∀ m ∈ Finset.range n, ¬(gridTime T n m < s ∧ s ≤ gridTime T n (m + 1)) :=
            fun m hm h ↦ hex ⟨m, hm, h⟩
          rw [Finset.sum_eq_zero fun m hm ↦ ite_eq_right (hnone m hm),
            Finset.sum_eq_zero fun m hm ↦ ite_eq_right (hnone m hm), sq, mul_zero]
      simp_rw [hterm_j]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [G_m]
      split_ifs with hs
      · rfl
      · simp
    have hqv_eq : multiItoQuadVar H T ω = ∑ m ∈ Finset.range n,
        ∫ s in Set.Ioc (gridTime T n m) (gridTime T n (m + 1)),
          (∑ j : Fin r, (∑ i : Fin d, (approxErr B T D b σ g ξ V n θ m ω).ofLp i *
            (σ s (V s ω) i j -
              σ (gridTime T n m) (thetaScheme B T D b σ g ξ n θ m ω) i j)) ^ 2) ∂nnvolume := by
      simp_rw [multiItoQuadVar_apply, itoQuadVar_apply]
      rw [← integral_finsetSum _ fun j _ ↦ hH_on j]
      simp_rw [hsum_s]
      rw [integral_finsetSum _ fun m hm ↦ hGm_on m (Finset.mem_range.mp hm)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt : m < n := Finset.mem_range.mp hm
      have htm1_T : gridTime T n (m + 1) ≤ T := gridTime_le_T hm_lt
      exact setIntegral_Ioc_indicator (gridTime T n m) (gridTime T n (m + 1)) T htm1_T _
    rw [hqv_eq]
    simp only [Q, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    have hm_lt : m < n := Finset.mem_range.mp hm
    set tm := gridTime T n m; set tm1 := gridTime T n (m + 1)
    have htm_le : tm ≤ tm1 := gridTime_mono T n (Nat.le_succ m)
    have htm1_T : tm1 ≤ T := gridTime_le_T hm_lt
    have htm_T : tm ≤ T := htm_le.trans htm1_T
    set em := approxErr B T D b σ g ξ V n θ m ω
    have hem_le : ‖em‖ ^ 2 ≤ E_max ω :=
      Finset.le_sup' (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm_lt.le⟩)
    have hpt_s (s : ℝ≥0) (hs : s ∈ Set.Ioc tm tm1) :
        (∑ j : Fin r, (∑ i : Fin d, em.ofLp i *
          (σ s (V s ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j)) ^ 2) ≤
        E_max ω * (3 * Lbs ^ 2 *
          ((‖V s ω - V tm ω‖ ^ 2 + |(s : ℝ) - (tm : ℝ)|) + ‖em‖ ^ 2)) := by
      have hsT : s ≤ T := hs.2.trans htm1_T
      have hcs : (∑ j : Fin r, (∑ i : Fin d, em.ofLp i *
          (σ s (V s ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j)) ^ 2) ≤
          ‖em‖ ^ 2 * frobNorm (σ s (V s ω) - σ tm (thetaScheme B T D b σ g ξ n θ m ω)) ^ 2 := by
        rw [frobNorm_sq, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 : ∑ i : Fin d, em.ofLp i *
            (σ s (V s ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j) =
            ⟪em, WithLp.toLp 2 fun i : Fin d ↦
              σ s (V s ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j⟫_ℝ := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.inner_apply, conj_trivial, mul_comm]
        rw [h1]
        have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm em
          (WithLp.toLp 2 fun i : Fin d ↦
            σ s (V s ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j)) 2
        have hnorm2 : ‖WithLp.toLp 2 fun i : Fin d ↦
            σ s (V s ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j‖ ^ 2 =
            ∑ i : Fin d, (σ s (V s ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [sq_abs, mul_pow, hnorm2] at h2
        exact h2
      have hfrob : frobNorm (σ s (V s ω) - σ tm (thetaScheme B T D b σ g ξ n θ m ω)) ^ 2 ≤
          3 * Lbs ^ 2 * ((‖V s ω - V tm ω‖ ^ 2 + |(s : ℝ) - (tm : ℝ)|) + ‖em‖ ^ 2) := by
        have hsplit : σ s (V s ω) - σ tm (thetaScheme B T D b σ g ξ n θ m ω) =
            (σ s (V s ω) - σ s (V tm ω)) + (σ s (V tm ω) - σ tm (V tm ω)) +
            (σ tm (V tm ω) - σ tm (thetaScheme B T D b σ g ξ n θ m ω)) := by
          ext i j; simp [sub_eq_add_neg]
        have htri : frobNorm (σ s (V s ω) - σ tm (thetaScheme B T D b σ g ξ n θ m ω)) ≤
            Lbs * ‖V s ω - V tm ω‖ + Lbs * Real.sqrt |(s : ℝ) - (tm : ℝ)| + Lbs * ‖em‖ := by
          rw [hsplit]
          exact (frobNorm_add_le _ _).trans (add_le_add
            ((frobNorm_add_le _ _).trans (add_le_add
              (hA.coeff_reg s hsT s hsT (V s ω) (V tm ω)).2.2.2.1
              (hA.coeff_reg tm htm_T s hsT (V tm ω) (V tm ω)).2.2.1))
            (hA.coeff_reg tm htm_T tm htm_T (V tm ω)
              (thetaScheme B T D b σ g ξ n θ m ω)).2.2.2.1)
        have hsq := (pow_le_pow_left₀ (frobNorm_nonneg _) htri 2).trans
          (sq_add3_le (Lbs * ‖V s ω - V tm ω‖) (Lbs * Real.sqrt |(s : ℝ) - (tm : ℝ)|) (Lbs * ‖em‖))
        have hsq_alg : 3 * ((Lbs * ‖V s ω - V tm ω‖) ^ 2 +
            (Lbs * Real.sqrt |(s : ℝ) - (tm : ℝ)|) ^ 2 + (Lbs * ‖em‖) ^ 2) =
            3 * Lbs ^ 2 * ((‖V s ω - V tm ω‖ ^ 2 + |(s : ℝ) - (tm : ℝ)|) + ‖em‖ ^ 2) := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
        exact hsq.trans_eq hsq_alg
      have hfrob_nn : 0 ≤ 3 * Lbs ^ 2 *
          ((‖V s ω - V tm ω‖ ^ 2 + |(s : ℝ) - (tm : ℝ)|) + ‖em‖ ^ 2) := by positivity
      exact hcs.trans ((mul_le_mul_of_nonneg_left hfrob (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hem_le hfrob_nn))
    have hint_lhs : IntegrableOn (fun s ↦ ∑ j : Fin r, (∑ i : Fin d, em.ofLp i *
        (σ s (V s ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j)) ^ 2)
        (Set.Ioc tm tm1) nnvolume := by
      have hm1 : Measurable (fun s ↦ ∑ j : Fin r, (∑ i : Fin d, em.ofLp i *
          (σ s (V s ω) i j - σ tm (thetaScheme B T D b σ g ξ n θ m ω) i j)) ^ 2) :=
        Finset.measurable_sum Finset.univ fun j _ ↦ (Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (((hA.sigma_meas i j).comp
            (measurable_id.prodMk (hV_m.comp (measurable_id.prodMk measurable_const)))).sub
            measurable_const)).pow_const 2
      refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        hm1.aestronglyMeasurable
        (E_max ω * (3 * Lbs ^ 2 * (((2 * Mω') ^ 2 + (T : ℝ)) + ‖em‖ ^ 2)))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      have hsT : s ≤ T := hs.2.trans htm1_T
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine (hpt_s s hs).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add ?_ ?_) le_rfl) (by positivity))
        ((sq_nonneg _).trans hem_le))
      · exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (by linarith [hVs_le s hsT, hVs_le tm htm_T])) 2
      · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
        linarith [(show (s : ℝ) ≤ (T : ℝ) from hsT), (show (0 : ℝ) ≤ (tm : ℝ) from tm.coe_nonneg)]
    have hV_s_on : IntegrableOn (fun s : ℝ≥0 ↦ ‖V s ω - V tm ω‖ ^ 2 + |(s : ℝ) - (tm : ℝ)|)
        (Set.Ioc tm tm1) nnvolume := by
      have hm2 : Measurable (fun s : ℝ≥0 ↦ ‖V s ω - V tm ω‖ ^ 2 + |(s : ℝ) - (tm : ℝ)|) :=
        (((hV_m.comp (measurable_id.prodMk measurable_const)).sub
          measurable_const).norm.pow_const 2).add
          (continuous_abs.measurable.comp
            (NNReal.continuous_coe.measurable.sub measurable_const))
      refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        hm2.aestronglyMeasurable ((2 * Mω') ^ 2 + (T : ℝ))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      have hsT : s ≤ T := hs.2.trans htm1_T
      rw [Real.norm_of_nonneg (by positivity)]
      refine add_le_add (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (by linarith [hVs_le s hsT, hVs_le tm htm_T])) 2) ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
      linarith [(show (s : ℝ) ≤ (T : ℝ) from hsT), (show (0 : ℝ) ≤ (tm : ℝ) from tm.coe_nonneg)]
    have hconst_on : IntegrableOn (fun _ : ℝ≥0 ↦ ‖em‖ ^ 2) (Set.Ioc tm tm1) nnvolume :=
      integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
    have hint_rhs : IntegrableOn (fun s ↦ E_max ω * (3 * Lbs ^ 2 *
        ((‖V s ω - V tm ω‖ ^ 2 + |(s : ℝ) - (tm : ℝ)|) + ‖em‖ ^ 2)))
        (Set.Ioc tm tm1) nnvolume :=
      ((hV_s_on.add hconst_on).const_mul (3 * Lbs ^ 2)).const_mul (E_max ω)
    refine (integral_mono_ae hint_lhs hint_rhs
      ((ae_restrict_mem measurableSet_Ioc).mono hpt_s)).trans_eq ?_
    rw [integral_const_mul, integral_const_mul, integral_add hV_s_on hconst_on,
      setIntegral_const, Measure.real, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub htm_le, gridTime_succ_sub, smul_eq_mul]
    ring
  have hbdg := hB.integral_sSup_abs_indepMultiIto_le_bdg hc hH_bi T
  have hyoung_ae : (fun ω ↦ 18 * Real.sqrt (multiItoQuadVar H T ω)) ≤ᵐ[P]
      fun ω ↦ (1 / 2) * E_max ω + 162 * Q ω := by
    filter_upwards [hqv_ae] with ω hqv
    have hE_nn : 0 ≤ E_max ω :=
      (sq_nonneg _).trans (Finset.le_sup' (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2)
        (Finset.left_mem_Icc.mpr (Nat.zero_le n)))
    have hQ_nn : 0 ≤ Q ω := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ add_nonneg
        (integral_nonneg fun _ ↦ by positivity) (mul_nonneg hΔt (sq_nonneg _)))
    have hsqrt_le : Real.sqrt (multiItoQuadVar H T ω) ≤ Real.sqrt (E_max ω * Q ω) :=
      Real.sqrt_le_sqrt hqv
    rw [Real.sqrt_mul hE_nn] at hsqrt_le
    have hsq : 0 ≤ (Real.sqrt (E_max ω) - 18 * Real.sqrt (Q ω)) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt hE_nn, Real.sq_sqrt hQ_nn]
  have hqv_sqrt_int : Integrable (fun ω ↦ Real.sqrt (multiItoQuadVar H T ω)) P :=
    (((hE_int.const_mul (1 / 2)).add (hQ_int.const_mul 162)).div_const 18).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (hB.integrable_multiItoQuadVar hc hH_bi T).aestronglyMeasurable)
      (hyoung_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; dsimp only [Pi.add_apply]; linarith)
  have hS2_le : 2 * ∫ ω, S_mart ω ∂P ≤ (1 / 2) * ∫ ω, E_max ω ∂P + 162 * ∫ ω, Q ω ∂P := by
    have h1 := integral_mono_ae (hqv_sqrt_int.const_mul 18)
      ((hE_int.const_mul (1 / 2)).add (hQ_int.const_mul 162)) hyoung_ae
    dsimp only [Pi.add_apply] at h1
    rw [integral_const_mul, integral_add (hE_int.const_mul (1 / 2)) (hQ_int.const_mul 162),
      integral_const_mul, integral_const_mul] at h1
    linarith
  have halg : 2 * (∫ ω, Dsum ω ∂P) + 324 * (∫ ω, Q ω ∂P) ≤
      thetaSchemeSupSqFactor T Lbs C θ₀ * Δt := by
    have h1 : 2 * ∫ ω, Dsum ω ∂P ≤
        2 * (gronwallRate T Lbs θ₀ * (T : ℝ) * thetaSchemePointwiseSqFactor T Lbs C θ₀ +
          (T : ℝ) * stepForcingFactor T Lbs C θ₀) * Δt := by linarith
    have h2 : 324 * ∫ ω, Q ω ∂P ≤
        972 * Lbs ^ 2 * (1 + C + thetaSchemePointwiseSqFactor T Lbs C θ₀) * (T : ℝ) * Δt := by
      linarith
    rw [thetaSchemeSupSqFactor_def]; linarith
  linarith

/-- Uniform $L^2(P)$ supremum squared error bound over `ℓ ∈ Icc 1 n` (`1 ≤ n`). -/
theorem thetaScheme_sup_Icc_sq_error_uniform (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ θ₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ₀) (hθ₀_1 : θ₀ < 1 / 2) {C : ℝ} (hC : 0 ≤ C)
    (hrg : ∀ ℓ < n, Integrable (fun ω ↦ ‖rg T g V n θ ℓ ω‖ ^ 2) P ∧
      ∫ ω, ‖rg T g V n θ ℓ ω‖ ^ 2 ∂P ≤ C * (gridStep T n) ^ 3)
    (hVdiff : ∀ ℓ < n, ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ C * gridStep T n) :
    ∫ ω, (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2) ∂P ≤
      thetaSchemeSupSqFactor T Lbs C θ₀ * gridStep T n := by
  have hθ1 : θ < 1 / 2 := hθ.trans_lt hθ₀_1
  refine (integral_mono (integrable_finsetSup'_Icc_sq_approxErr hc hA hn hh hθ0 hθ1)
    (integrable_finsetSup'_sq_approxErr hc hA hn hh hθ0 hθ1) fun ω ↦
      Finset.sup'_le _ _ fun ℓ hℓ ↦
        Finset.le_sup' (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2)
          (Finset.mem_Icc.mpr ⟨Nat.zero_le ℓ, (Finset.mem_Icc.mp hℓ).2⟩)).trans
    (thetaScheme_sup_sq_error_uniform hc hA hn hh hθ0 hθ hθ₀_1 hC hrg hVdiff)

/-- Uniform $L^2(P)$ supremum error bound over `ℓ ∈ Icc 0 n` in `1 / √n` form. -/
theorem thetaScheme_sup_L2_error_uniform_div (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ θ₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ₀) (hθ₀_1 : θ₀ < 1 / 2) {C : ℝ} (hC : 0 ≤ C)
    (hrg : ∀ ℓ < n, Integrable (fun ω ↦ ‖rg T g V n θ ℓ ω‖ ^ 2) P ∧
      ∫ ω, ‖rg T g V n θ ℓ ω‖ ^ 2 ∂P ≤ C * (gridStep T n) ^ 3)
    (hVdiff : ∀ ℓ < n, ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ C * gridStep T n) :
    Real.sqrt (∫ ω, (Finset.Icc 0 n).sup' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
        (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2) ∂P) ≤
      thetaSchemeSupConst T Lbs C θ₀ / Real.sqrt n := by
  have hY : 0 ≤ thetaYoungFactor θ₀ := zero_le_one.trans (one_le_thetaYoungFactor hθ₀_1)
  have hLbs : 0 ≤ Lbs := hA.hLbs_pos.le
  have hK_nn : 0 ≤ thetaSchemeSupSqFactor T Lbs C θ₀ := by
    rw [thetaSchemeSupSqFactor_def, thetaSchemePointwiseSqFactor_def, gronwallRate_def,
      stepForcingFactor_def]
    positivity
  have hdiv_eq : Real.sqrt (thetaSchemeSupSqFactor T Lbs C θ₀ * gridStep T n) =
      Real.sqrt (thetaSchemeSupSqFactor T Lbs C θ₀ * (T : ℝ)) / Real.sqrt n := by
    rw [gridStep_def, ← mul_div_assoc, Real.sqrt_div (mul_nonneg hK_nn T.coe_nonneg)]
  refine (Real.sqrt_le_sqrt
    (thetaScheme_sup_sq_error_uniform hc hA hn hh hθ0 hθ hθ₀_1 hC hrg hVdiff)).trans
    (hdiv_eq.le.trans (div_le_div_of_nonneg_right (by rw [thetaSchemeSupConst_def]; linarith)
      (Real.sqrt_nonneg _)))

/-- Uniform $L^2(P)$ supremum error bound over `ℓ ∈ Icc 1 n` in `1 / √n` form. -/
theorem thetaScheme_sup_Icc_L2_error_uniform_div
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {n : ℕ} (hn : 1 ≤ n) (hh : gridStep T n < h₀)
    {θ θ₀ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ θ₀) (hθ₀_1 : θ₀ < 1 / 2) {C : ℝ} (hC : 0 ≤ C)
    (hrg : ∀ ℓ < n, Integrable (fun ω ↦ ‖rg T g V n θ ℓ ω‖ ^ 2) P ∧
      ∫ ω, ‖rg T g V n θ ℓ ω‖ ^ 2 ∂P ≤ C * (gridStep T n) ^ 3)
    (hVdiff : ∀ ℓ < n, ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ C * gridStep T n) :
    Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖approxErr B T D b σ g ξ V n θ ℓ ω‖ ^ 2) ∂P) ≤
      thetaSchemeSupConst T Lbs C θ₀ / Real.sqrt n := by
  have hY : 0 ≤ thetaYoungFactor θ₀ := zero_le_one.trans (one_le_thetaYoungFactor hθ₀_1)
  have hLbs : 0 ≤ Lbs := hA.hLbs_pos.le
  have hK_nn : 0 ≤ thetaSchemeSupSqFactor T Lbs C θ₀ := by
    rw [thetaSchemeSupSqFactor_def, thetaSchemePointwiseSqFactor_def, gronwallRate_def,
      stepForcingFactor_def]
    positivity
  have hdiv_eq : Real.sqrt (thetaSchemeSupSqFactor T Lbs C θ₀ * gridStep T n) =
      Real.sqrt (thetaSchemeSupSqFactor T Lbs C θ₀ * (T : ℝ)) / Real.sqrt n := by
    rw [gridStep_def, ← mul_div_assoc, Real.sqrt_div (mul_nonneg hK_nn T.coe_nonneg)]
  refine (Real.sqrt_le_sqrt
    (thetaScheme_sup_Icc_sq_error_uniform hc hA hn hh hθ0 hθ hθ₀_1 hC hrg hVdiff)).trans
    (hdiv_eq.le.trans (div_le_div_of_nonneg_right (by rw [thetaSchemeSupConst_def]; linarith)
      (Real.sqrt_nonneg _)))

/-- **Theorem `main_3`** (lines 1446–1461 of `arXiv:2410.10457`): uniform $L^2$-supremum rate
$O(n^{-1/2})$ for the general $\theta$-scheme under Assumption 2 and \eqref{ass: main_3}. -/
theorem theorem_main_3 (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hA : Assump2 hB T D b σ g ξ V Lbs h₀) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ico 0 (1 / 2))
    (hMain : ∃ C > 0, ∀ n : ℕ, 1 ≤ n → gridStep T n < h₀ → ∀ θ ∈ Set.Icc 0 θ₀,
      (∀ ℓ < n, Integrable (fun ω ↦ ‖rg T g V n θ ℓ ω‖ ^ 2) P ∧
        ∫ ω, ‖rg T g V n θ ℓ ω‖ ^ 2 ∂P ≤ C * (gridStep T n) ^ 3) ∧
      (∀ ℓ < n, ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
        ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ C / n)) :
    ∃ Cθ₀ > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n, gridStep T n < h₀ → ∀ θ ∈ Set.Icc 0 θ₀,
      Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖V (gridTime T n ℓ) ω - thetaScheme B T D b σ g ξ n θ ℓ ω‖ ^ 2) ∂P) ≤
        Cθ₀ / Real.sqrt n := by
  obtain ⟨C, hC_pos, hC⟩ := hMain
  set C' : ℝ := max C (C / (T : ℝ))
  have hC'_pos : 0 < C' := lt_max_of_lt_left hC_pos
  refine ⟨thetaSchemeSupConst T Lbs C' θ₀, thetaSchemeSupConst_pos T Lbs C' θ₀,
    fun n hn hh θ ⟨hθ0, hθ⟩ ↦ ?_⟩
  obtain ⟨hrg, hVdiff⟩ := hC n hn hh θ ⟨hθ0, hθ⟩
  have hrg' : ∀ ℓ < n, Integrable (fun ω ↦ ‖rg T g V n θ ℓ ω‖ ^ 2) P ∧
      ∫ ω, ‖rg T g V n θ ℓ ω‖ ^ 2 ∂P ≤ C' * (gridStep T n) ^ 3 := fun ℓ hℓ ↦
    ⟨(hrg ℓ hℓ).1, (hrg ℓ hℓ).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (gridStep_nonneg T n) 3))⟩
  have hVdiff' : ∀ ℓ < n, ∀ s ∈ Set.Icc (gridTime T n ℓ) (gridTime T n (ℓ + 1)),
      ∫ ω, ‖V s ω - V (gridTime T n ℓ) ω‖ ^ 2 ∂P ≤ C' * gridStep T n := by
    intro ℓ hℓ s hs
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hTpos
    · subst hT0
      have hgt0 (k : ℕ) : gridTime 0 n k = 0 := by
        ext; rw [gridTime_coe, gridStep_def]; simp
      have hs0 : s = 0 := le_antisymm (by simpa [hgt0] using hs.2) zero_le
      rw [hs0, hgt0 ℓ]; simp [mul_nonneg hC'_pos.le (gridStep_nonneg 0 n)]
    · have hT_pos_r : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hTpos
      have hdiv_eq : C / (n : ℝ) = (C / (T : ℝ)) * gridStep T n := by
        rw [gridStep_def]; field_simp [hT_pos_r.ne']
      exact (hVdiff ℓ hℓ s hs).trans (hdiv_eq.le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (gridStep_nonneg T n)))
  exact thetaScheme_sup_Icc_L2_error_uniform_div hc hA hn hh hθ0 hθ hθ₀.2 hC'_pos.le hrg' hVdiff'

end

end

end Papers.arxiv_2410_10457
