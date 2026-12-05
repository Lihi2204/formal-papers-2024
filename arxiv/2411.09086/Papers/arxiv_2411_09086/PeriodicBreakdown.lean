module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.IsentropicResidual
public import Papers.arxiv_2411_09086.PeriodicCycle

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Order.Compact

/-!
# Breakdown of Periodic Wave Patterns in the Modified Front Tracking Scheme

Small-amplitude cubic shock-excess dominance, near-vacuum closure of the six-point state-space
cycle, existence and characterization of the strictly positive critical simple-wave strength
threshold $\zeta_*(z_0)$, exact linear scaling of $\zeta_*(z_0)$ for polytropic $\gamma$-law
gases ($\gamma > 1$), and breakdown of periodic wave patterns under modified front tracking
residual and discretization constraints from Section 9.3 of Manas Bhatnagar and Robin Young,
*Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`), formalized under
standard Lean axioms.

## Main declarations

* `IsentropicPressureLaw.cycleZ5_gt_of_small`, `IsentropicPressureLaw.cycleZ5_lt_near_top`.
* `IsentropicPressureLaw.cycleCriticalStrength`,
  `IsentropicPressureLaw.cycleCriticalStrength_def`,
  `IsentropicPressureLaw.cycleCriticalStrength_spec`,
  `IsentropicPressureLaw.cycleCriticalStrength_pos_and_lt`,
  `IsentropicPressureLaw.cycle_no_closure_of_lt_cycleCriticalStrength`.
* `cycleCriticalStrength_gammaPressureLaw_mul`, `cycleCriticalStrength_gammaPressureLaw_eq_mul`.
* `IsentropicPressureLaw.cycleMinResidual`, `IsentropicPressureLaw.cycleMinResidual_def`,
  `IsentropicPressureLaw.cycleMinResidual_pos`,
  `IsentropicPressureLaw.unsplit_closed_cycle_residual_ge_cycleMinResidual`,
  `IsentropicPressureLaw.closed_cycle_discretization_count_gt`,
  `IsentropicPressureLaw.closed_cycle_simpleWave_partition_count_gt`,
  `IsentropicPressureLaw.closed_cycle_mft_breakdown`.

## Source correspondence

* Critical strength threshold `\eqref{z*}`, small-strength dominance $z_5 > z_0$, and closure
  criterion: `IsentropicPressureLaw.cycleZ5_gt_of_small`,
  `IsentropicPressureLaw.cycleZ5_lt_near_top`, `IsentropicPressureLaw.cycleCriticalStrength`,
  `IsentropicPressureLaw.cycleCriticalStrength_spec`,
  `IsentropicPressureLaw.cycle_no_closure_of_lt_cycleCriticalStrength`.
* Linear scaling of $\zeta_*(z_0)$ for polytropic $\gamma$-law gases:
  `cycleCriticalStrength_gammaPressureLaw_mul`, `cycleCriticalStrength_gammaPressureLaw_eq_mul`.
* Breakdown of periodic wave patterns under mFT discretization and residual control:
  `IsentropicPressureLaw.cycleMinResidual`,
  `IsentropicPressureLaw.cycleMinResidual_pos`,
  `IsentropicPressureLaw.unsplit_closed_cycle_residual_ge_cycleMinResidual`,
  `IsentropicPressureLaw.closed_cycle_discretization_count_gt`,
  `IsentropicPressureLaw.closed_cycle_simpleWave_partition_count_gt`,
  `IsentropicPressureLaw.closed_cycle_mft_breakdown`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace IsentropicPressureLaw

variable (P : IsentropicPressureLaw)

/-! ### Two-Sided Cubic Shock-Excess Bounds on Compact Subintervals -/

private lemma shockVelJump_sq_sub_riemannCoord_sub_sq {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    P.shockVelJump a b ^ 2 - (P.riemannCoord b - P.riemannCoord a) ^ 2 =
      (b - a) *
        ∫ q in a..b,
          (1 / P.impedance q - (P.riemannCoord b - P.riemannCoord a) / (b - a)) ^ 2 := by
  have hb := ha.trans hab
  have hdp := sub_pos.mpr hab
  have hdv := sub_pos.mpr (P.strictAntiOn_specVol ha hb hab)
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hq ↦ ha.trans_le hq.1
  have hc1 := P.continuousOn_one_div_impedance hsub
  have hc2 := P.continuousOn_one_div_sq_impedance hsub
  have hi1 : IntervalIntegrable (fun q ↦ 1 / P.impedance q) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hc1.integrableOn_Icc
  have hi2 : IntervalIntegrable (fun q ↦ 1 / P.impedance q ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hc2.integrableOn_Icc
  let μ := (P.riemannCoord b - P.riemannCoord a) / (b - a)
  have hex : (fun q ↦ (1 / P.impedance q - μ) ^ 2) =
      fun q ↦ 1 / P.impedance q ^ 2 - (2 * μ) * (1 / P.impedance q) + μ ^ 2 := by
    ext q; ring
  have hint : ∫ q in a..b, (1 / P.impedance q - μ) ^ 2 =
      (P.specVol a - P.specVol b) - 2 * μ * (P.riemannCoord b - P.riemannCoord a) +
        (b - a) * μ ^ 2 := by
    rw [hex, integral_add (hi2.sub (hi1.const_mul (2 * μ))) intervalIntegrable_const,
      integral_sub hi2 (hi1.const_mul (2 * μ)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, ← P.specVol_sub_eq_integral ha hb,
      ← P.riemannCoord_sub_eq_integral ha hb]
  have hsq : P.shockVelJump a b ^ 2 = (b - a) * (P.specVol a - P.specVol b) := by
    rw [shockVelJump_def, Real.sq_sqrt (mul_pos hdp hdv).le]
  rw [hint, hsq]
  dsimp only [μ]
  have hne : b - a ≠ 0 := hdp.ne'
  field_simp
  ring

private lemma riemannCoord_sub_bounds_on_Icc {A B : ℝ} (hA : 0 < A) {a b : ℝ}
    (ha_mem : a ∈ Icc A B) (hb_mem : b ∈ Icc A B) (hab : a ≤ b) :
    (b - a) / P.impedance B ≤ P.riemannCoord b - P.riemannCoord a ∧
      P.riemannCoord b - P.riemannCoord a ≤ (b - a) / P.impedance A := by
  have ha : 0 < a := hA.trans_le ha_mem.1
  have hb : 0 < b := hA.trans_le hb_mem.1
  have hB : 0 < B := hA.trans_le (ha_mem.1.trans ha_mem.2)
  have hsub : Icc a b ⊆ Ioi 0 := fun _ hq ↦ ha.trans_le hq.1
  have hc1 := P.continuousOn_one_div_impedance hsub
  have hi1 : IntervalIntegrable (fun q ↦ 1 / P.impedance q) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hc1.integrableOn_Icc
  rw [P.riemannCoord_sub_eq_integral ha hb]
  constructor
  · have hlo : ∫ _ in a..b, (1 / P.impedance B : ℝ) ≤ ∫ q in a..b, 1 / P.impedance q :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const hi1 fun q hq ↦
        one_div_le_one_div_of_le (P.impedance_pos (ha.trans_le hq.1))
          (P.strictMonoOn_impedance.monotoneOn (ha.trans_le hq.1) hB (hq.2.trans hb_mem.2))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlo
    linarith [show (b - a) * (1 / P.impedance B) = (b - a) / P.impedance B by ring]
  · have hhi : ∫ q in a..b, 1 / P.impedance q ≤ ∫ _ in a..b, (1 / P.impedance A : ℝ) :=
      intervalIntegral.integral_mono_on hab hi1 intervalIntegrable_const fun q hq ↦
        one_div_le_one_div_of_le (P.impedance_pos hA)
          (P.strictMonoOn_impedance.monotoneOn hA (ha.trans_le hq.1) (ha_mem.1.trans hq.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hhi
    linarith [show (b - a) * (1 / P.impedance A) = (b - a) / P.impedance A by ring]

private lemma shockExcess_cubic_bounds_on_Icc {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∃ k_lo k_hi : ℝ, 0 < k_lo ∧ 0 < k_hi ∧
      ∀ a b : ℝ, a ∈ Icc A B → b ∈ Icc A B → a < b →
        k_lo * (b - a) ^ 3 ≤ P.shockExcess a b ∧ P.shockExcess a b ≤ k_hi * (b - a) ^ 3 := by
  have hsubAB : Icc A B ⊆ Ioi 0 := fun _ hq ↦ hA.trans_le hq.1
  let phi : ℝ → ℝ := fun q ↦ deriv (deriv P.specVol) q * P.impedance q / 2
  have hd1 : ContDiffOn ℝ 2 (deriv P.specVol) (Ioi 0) :=
    P.contDiffOn_specVol.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hd2 : ContDiffOn ℝ 1 (deriv (deriv P.specVol)) (Ioi 0) :=
    hd1.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hphi_cont : ContinuousOn phi (Icc A B) :=
    ((hd2.continuousOn.mul P.contDiffOn_impedance.continuousOn).div_const 2).mono hsubAB
  obtain ⟨q_min, hqmin_mem, hqmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hAB) hphi_cont
  obtain ⟨q_max, hqmax_mem, hqmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hAB) hphi_cont
  let m₁ := phi q_min
  let M₁ := phi q_max
  have hm₁ : 0 < m₁ := div_pos
    (mul_pos (P.deriv_deriv_specVol_pos q_min (hsubAB hqmin_mem))
      (P.impedance_pos (hsubAB hqmin_mem))) zero_lt_two
  have hM₁ : 0 < M₁ := div_pos
    (mul_pos (P.deriv_deriv_specVol_pos q_max (hsubAB hqmax_mem))
      (P.impedance_pos (hsubAB hqmax_mem))) zero_lt_two
  have hcA : 0 < P.impedance A := P.impedance_pos hA
  have hB : 0 < B := hA.trans_le hAB
  have hcB : 0 < P.impedance B := P.impedance_pos hB
  refine ⟨m₁ ^ 2 * P.impedance A / 216, M₁ ^ 2 * P.impedance B / 2,
    by positivity, by positivity, fun a b ha_mem hb_mem hab ↦ ?_⟩
  have ha : 0 < a := hA.trans_le ha_mem.1
  have hb : 0 < b := hA.trans_le hb_mem.1
  have hdp := sub_pos.mpr hab
  let g : ℝ → ℝ := fun q ↦ 1 / P.impedance q
  have hg_deriv : ∀ q > 0, HasDerivAt g (-phi q) q := fun q hq ↦ by
    have hc := (P.impedance_pos hq).ne'
    have hinv := HasDerivAt.inv (P.hasDerivAt_impedance hq) hc
    refine (hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · dsimp only [g]; rw [one_div]; rfl
    · dsimp only [phi]; field_simp
  have hg_mvt : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      m₁ * (y - x) ≤ g x - g y ∧ g x - g y ≤ M₁ * (y - x) := by
    intro x y hax hxy hyb
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hsubxy : Icc x y ⊆ Ioi 0 := fun _ hq ↦ ha.trans_le (hax.trans hq.1)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (-phi) hlt
        (P.continuousOn_one_div_impedance hsubxy)
        fun q hq ↦ hg_deriv q (ha.trans_le (hax.trans hq.1.le))
      have hcAB : c ∈ Icc A B := ⟨ha_mem.1.trans (hax.trans hc_mem.1.le),
        (hc_mem.2.le.trans hyb).trans hb_mem.2⟩
      have hdiff : g x - g y = phi c * (y - x) := by
        have hne : y - x ≠ 0 := (sub_pos.mpr hlt).ne'
        change -phi c = (g y - g x) / (y - x) at hc_eq
        rw [eq_div_iff hne] at hc_eq
        linarith
      rw [hdiff]
      exact ⟨mul_le_mul_of_nonneg_right (hqmin hcAB) (sub_nonneg.mpr hxy),
        mul_le_mul_of_nonneg_right (hqmax hcAB) (sub_nonneg.mpr hxy)⟩
  let μ := (P.riemannCoord b - P.riemannCoord a) / (b - a)
  have hsub_ab : Icc a b ⊆ Ioi 0 := fun _ hq ↦ ha.trans_le hq.1
  have hc_g : ContinuousOn g (Icc a b) := P.continuousOn_one_div_impedance hsub_ab
  have hi_g : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hc_g.integrableOn_Icc
  have hμ_bounds : g b ≤ μ ∧ μ ≤ g a := by
    have h1 : ∫ _ in a..b, g b ≤ ∫ q in a..b, g q :=
      intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hi_g fun q hq ↦
        one_div_le_one_div_of_le (P.impedance_pos (ha.trans_le hq.1))
          (P.strictMonoOn_impedance.monotoneOn (ha.trans_le hq.1) hb hq.2)
    have h2 : ∫ q in a..b, g q ≤ ∫ _ in a..b, g a :=
      intervalIntegral.integral_mono_on hab.le hi_g intervalIntegrable_const fun q hq ↦
        one_div_le_one_div_of_le (P.impedance_pos ha)
          (P.strictMonoOn_impedance.monotoneOn ha (ha.trans_le hq.1) hq.1)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      ← P.riemannCoord_sub_eq_integral ha hb] at h1 h2
    exact ⟨(le_div_iff₀ hdp).mpr (by linarith), (div_le_iff₀ hdp).mpr (by linarith)⟩
  have hc_int : ContinuousOn (fun q ↦ (g q - μ) ^ 2) (Icc a b) :=
    (hc_g.sub continuousOn_const).pow 2
  have hi_int : IntervalIntegrable (fun q ↦ (g q - μ) ^ 2) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hc_int.integrableOn_Icc
  have hint_hi : ∫ q in a..b, (g q - μ) ^ 2 ≤ M₁ ^ 2 * (b - a) ^ 3 := by
    have hpt : ∫ q in a..b, (g q - μ) ^ 2 ≤ ∫ _ in a..b, M₁ ^ 2 * (b - a) ^ 2 := by
      refine intervalIntegral.integral_mono_on hab.le hi_int intervalIntegrable_const fun q hq ↦ ?_
      have hgq1 : g q ≤ g a := one_div_le_one_div_of_le (P.impedance_pos ha)
        (P.strictMonoOn_impedance.monotoneOn ha (ha.trans_le hq.1) hq.1)
      have hgq2 : g b ≤ g q := one_div_le_one_div_of_le (P.impedance_pos (ha.trans_le hq.1))
        (P.strictMonoOn_impedance.monotoneOn (ha.trans_le hq.1) hb hq.2)
      have hdiff_le : g a - g b ≤ M₁ * (b - a) := (hg_mvt a b le_rfl hab.le le_rfl).2
      have habs : |g q - μ| ≤ M₁ * (b - a) :=
        abs_sub_le_iff.mpr ⟨by linarith [hμ_bounds.1], by linarith [hμ_bounds.2]⟩
      calc (g q - μ) ^ 2 = |g q - μ| ^ 2 := (sq_abs _).symm
        _ ≤ (M₁ * (b - a)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = M₁ ^ 2 * (b - a) ^ 2 := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at hpt
    linarith [show (b - a) * (M₁ ^ 2 * (b - a) ^ 2) = M₁ ^ 2 * (b - a) ^ 3 by ring]
  have hint_lo : m₁ ^ 2 / 108 * (b - a) ^ 3 ≤ ∫ q in a..b, (g q - μ) ^ 2 := by
    let mid := (a + b) / 2
    by_cases hμm : g mid ≤ μ
    · let c₁ := a + 2 / 3 * (b - a)
      have hac₁ : a ≤ c₁ := by dsimp only [c₁]; linarith
      have hc₁b : c₁ ≤ b := by dsimp only [c₁]; linarith
      have hmidc₁ : mid ≤ c₁ := by dsimp only [mid, c₁]; linarith
      have hmid_a : a ≤ mid := by dsimp only [mid]; linarith
      have hc₁_mem : c₁ ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact ⟨hac₁, hc₁b⟩
      have hi_ac₁ : IntervalIntegrable (fun q ↦ (g q - μ) ^ 2) volume a c₁ :=
        hi_int.mono_set (uIcc_subset_uIcc_left hc₁_mem)
      have hi_c₁b : IntervalIntegrable (fun q ↦ (g q - μ) ^ 2) volume c₁ b :=
        hi_int.mono_set (uIcc_subset_uIcc_right hc₁_mem)
      have hnonneg : 0 ≤ ∫ q in a..c₁, (g q - μ) ^ 2 :=
        intervalIntegral.integral_nonneg hac₁ fun _ _ ↦ sq_nonneg _
      have hsub_int : ∫ _ in c₁..b, (m₁ / 6 * (b - a)) ^ 2 ≤ ∫ q in c₁..b, (g q - μ) ^ 2 := by
        refine intervalIntegral.integral_mono_on hc₁b intervalIntegrable_const hi_c₁b fun q hq ↦ ?_
        have hgap : m₁ * (c₁ - mid) ≤ g mid - g c₁ :=
          (hg_mvt mid c₁ hmid_a hmidc₁ hc₁b).1
        have hgap_eq : m₁ * (c₁ - mid) = m₁ / 6 * (b - a) := by dsimp only [c₁, mid]; ring
        have hq0 : 0 < q := ha.trans_le (hac₁.trans hq.1)
        have hc₁0 : 0 < c₁ := ha.trans_le hac₁
        have hgqc₁ : g q ≤ g c₁ := one_div_le_one_div_of_le (P.impedance_pos hc₁0)
          (P.strictMonoOn_impedance.monotoneOn hc₁0 hq0 hq.1)
        have hsq_le : m₁ / 6 * (b - a) ≤ μ - g q := by linarith
        calc (m₁ / 6 * (b - a)) ^ 2 ≤ (μ - g q) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hsq_le 2
          _ = (g q - μ) ^ 2 := by ring
      rw [intervalIntegral.integral_const, smul_eq_mul] at hsub_int
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_ac₁ hi_c₁b]
      have hlen : b - c₁ = (b - a) / 3 := by dsimp only [c₁]; ring
      rw [hlen] at hsub_int
      linarith [show (b - a) / 3 * (m₁ / 6 * (b - a)) ^ 2 = m₁ ^ 2 / 108 * (b - a) ^ 3 by ring]
    · push Not at hμm
      let c₀ := a + 1 / 3 * (b - a)
      have hac₀ : a ≤ c₀ := by dsimp only [c₀]; linarith
      have hc₀b : c₀ ≤ b := by dsimp only [c₀]; linarith
      have hc₀mid : c₀ ≤ mid := by dsimp only [mid, c₀]; linarith
      have hmid_b : mid ≤ b := by dsimp only [mid]; linarith
      have hc₀_mem : c₀ ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact ⟨hac₀, hc₀b⟩
      have hi_ac₀ : IntervalIntegrable (fun q ↦ (g q - μ) ^ 2) volume a c₀ :=
        hi_int.mono_set (uIcc_subset_uIcc_left hc₀_mem)
      have hi_c₀b : IntervalIntegrable (fun q ↦ (g q - μ) ^ 2) volume c₀ b :=
        hi_int.mono_set (uIcc_subset_uIcc_right hc₀_mem)
      have hnonneg : 0 ≤ ∫ q in c₀..b, (g q - μ) ^ 2 :=
        intervalIntegral.integral_nonneg hc₀b fun _ _ ↦ sq_nonneg _
      have hsub_int : ∫ _ in a..c₀, (m₁ / 6 * (b - a)) ^ 2 ≤ ∫ q in a..c₀, (g q - μ) ^ 2 := by
        refine intervalIntegral.integral_mono_on hac₀ intervalIntegrable_const hi_ac₀ fun q hq ↦ ?_
        have hgap : m₁ * (mid - c₀) ≤ g c₀ - g mid :=
          (hg_mvt c₀ mid hac₀ hc₀mid hmid_b).1
        have hgap_eq : m₁ * (mid - c₀) = m₁ / 6 * (b - a) := by dsimp only [c₀, mid]; ring
        have hq0 : 0 < q := ha.trans_le hq.1
        have hc₀0 : 0 < c₀ := ha.trans_le hac₀
        have hgc₀q : g c₀ ≤ g q := one_div_le_one_div_of_le (P.impedance_pos hq0)
          (P.strictMonoOn_impedance.monotoneOn hq0 hc₀0 hq.2)
        have hsq_le : m₁ / 6 * (b - a) ≤ g q - μ := by linarith
        exact pow_le_pow_left₀ (by positivity) hsq_le 2
      rw [intervalIntegral.integral_const, smul_eq_mul] at hsub_int
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_ac₀ hi_c₀b]
      have hlen : c₀ - a = (b - a) / 3 := by dsimp only [c₀]; ring
      rw [hlen] at hsub_int
      linarith [show (b - a) / 3 * (m₁ / 6 * (b - a)) ^ 2 = m₁ ^ 2 / 108 * (b - a) ^ 3 by ring]
  let D := P.shockVelJump a b + (P.riemannCoord b - P.riemannCoord a)
  have hdz_bds := P.riemannCoord_sub_bounds_on_Icc hA ha_mem hb_mem hab.le
  have hphi_lt : P.shockVelJump a b ≤ (b - a) / P.impedance A := by
    have hsp := (P.specVol_sub_bounds ha hab).2
    have hca : P.impedance A ≤ P.impedance a :=
      P.strictMonoOn_impedance.monotoneOn hA ha ha_mem.1
    have hsq1 : (b - a) / P.impedance a ^ 2 ≤ (b - a) / P.impedance A ^ 2 :=
      div_le_div_of_nonneg_left hdp.le (sq_pos_of_pos hcA) (pow_le_pow_left₀ hcA.le hca 2)
    have hprod : (b - a) * (P.specVol a - P.specVol b) ≤ ((b - a) / P.impedance A) ^ 2 := by
      calc (b - a) * (P.specVol a - P.specVol b)
          ≤ (b - a) * ((b - a) / P.impedance A ^ 2) :=
            mul_le_mul_of_nonneg_left (hsp.le.trans hsq1) hdp.le
        _ = ((b - a) / P.impedance A) ^ 2 := by ring
    rw [shockVelJump_def]
    exact (Real.sqrt_le_left (div_nonneg hdp.le hcA.le)).mpr hprod
  have hex_pos : 0 < P.shockExcess a b := P.shockExcess_pos ha hab
  have hD_lo : 2 * (b - a) / P.impedance B ≤ D := by
    rw [shockExcess_def] at hex_pos
    have hmul2 : 2 * (b - a) / P.impedance B = 2 * ((b - a) / P.impedance B) := by ring
    dsimp only [D]
    linarith [hdz_bds.1, hmul2]
  have hD_hi : D ≤ 2 * (b - a) / P.impedance A := by
    have hmul2 : 2 * (b - a) / P.impedance A = 2 * ((b - a) / P.impedance A) := by ring
    dsimp only [D]
    linarith [hdz_bds.2, hphi_lt, hmul2]
  have hprod_eq : P.shockExcess a b * D =
      (b - a) * ∫ q in a..b, (1 / P.impedance q - μ) ^ 2 := by
    dsimp only [D]
    rw [shockExcess_def, ← P.shockVelJump_sq_sub_riemannCoord_sub_sq ha hab]
    ring
  constructor
  · have hmul_lo : m₁ ^ 2 / 108 * (b - a) ^ 4 ≤
        P.shockExcess a b * (2 * (b - a) / P.impedance A) :=
      calc m₁ ^ 2 / 108 * (b - a) ^ 4
          = (b - a) * (m₁ ^ 2 / 108 * (b - a) ^ 3) := by ring
        _ ≤ (b - a) * ∫ q in a..b, (g q - μ) ^ 2 := mul_le_mul_of_nonneg_left hint_lo hdp.le
        _ = P.shockExcess a b * D := hprod_eq.symm
        _ ≤ P.shockExcess a b * (2 * (b - a) / P.impedance A) :=
            mul_le_mul_of_nonneg_left hD_hi hex_pos.le
    rw [← div_le_iff₀ (by positivity : 0 < 2 * (b - a) / P.impedance A)] at hmul_lo
    refine le_trans ?_ hmul_lo
    have hdp_ne : b - a ≠ 0 := hdp.ne'
    have hcA_ne : P.impedance A ≠ 0 := hcA.ne'
    field_simp
    norm_num
  · have hmul_hi : P.shockExcess a b * (2 * (b - a) / P.impedance B) ≤ M₁ ^ 2 * (b - a) ^ 4 :=
      calc P.shockExcess a b * (2 * (b - a) / P.impedance B)
          ≤ P.shockExcess a b * D := mul_le_mul_of_nonneg_left hD_lo hex_pos.le
        _ = (b - a) * ∫ q in a..b, (g q - μ) ^ 2 := hprod_eq
        _ ≤ (b - a) * (M₁ ^ 2 * (b - a) ^ 3) := mul_le_mul_of_nonneg_left hint_hi hdp.le
        _ = M₁ ^ 2 * (b - a) ^ 4 := by ring
    rw [← le_div_iff₀ (by positivity : 0 < 2 * (b - a) / P.impedance B)] at hmul_hi
    refine hmul_hi.trans ?_
    have hdp_ne : b - a ≠ 0 := hdp.ne'
    have hcB_ne : P.impedance B ≠ 0 := hcB.ne'
    field_simp
    norm_num

/-! ### Small-Strength Dominance and Near-Vacuum Closure -/

/-- For small wave strengths $\zeta \in (0, \delta)$, the six-point cycle return coordinate
satisfies $z_5(z_0, \zeta) > z_0$. -/
theorem cycleZ5_gt_of_small (hP : P.IsCycleAdmissible) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    ∃ δ ∈ Ioo 0 z₀, ∀ ζ ∈ Ioo 0 δ, z₀ < P.cycleZ5 z₀ ζ := by
  let p₀ := P.invRiemannCoord z₀
  have hp₀ : 0 < p₀ := P.invRiemannCoord_pos hP hz₀
  have hzp₀ : P.riemannCoord p₀ = z₀ := P.riemannCoord_invRiemannCoord hP hz₀
  let A := p₀ / 2
  let B := 2 * p₀
  have hA : 0 < A := half_pos hp₀
  have hAB : A < B := by dsimp only [A, B]; linarith
  obtain ⟨_, k_hi, _, hk_hi, hcubic⟩ := P.shockExcess_cubic_bounds_on_Icc hA hAB.le
  let c_max := P.impedance B
  have hc_max : 0 < c_max := P.impedance_pos (hA.trans hAB)
  let K := k_hi * c_max ^ 3
  have hK : 0 < K := mul_pos hk_hi (pow_pos hc_max 3)
  have hp34 : 0 < 3 * p₀ / 4 := by dsimp only [p₀]; linarith
  have hz34_pos : 0 < P.riemannCoord (3 * p₀ / 4) := P.riemannCoord_pos hP hp34
  have hz34_lt : P.riemannCoord (3 * p₀ / 4) < z₀ := by
    rw [← hzp₀]; exact P.strictMonoOn_riemannCoord hp34 hp₀ (by linarith)
  have hex02_pos : 0 < P.shockExcess p₀ B := P.shockExcess_pos hp₀ (by dsimp [B]; linarith)
  let δ := min (z₀ - P.riemannCoord (3 * p₀ / 4))
    (min (P.shockExcess p₀ B / 2) (min 1 (1 / (K + 1))))
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hz34_lt)
    (lt_min (half_pos hex02_pos) (lt_min zero_lt_one (one_div_pos.mpr (by linarith))))
  have hδ_lt : δ < z₀ := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, fun ζ ⟨hζ_pos, hζ_lt⟩ ↦ ?_⟩
  have hζz : ζ < z₀ := hζ_lt.trans hδ_lt
  let w₀ := pairVec p₀ 0
  have hw₀ : 0 < w₀ 0 := hp₀
  have hzw₀ : P.riemannCoord (w₀ 0) = z₀ := hzp₀
  have hsub := P.cycleZ5_sub_eq hP hw₀ hζ_pos (hzw₀.symm ▸ hζz)
  let p₁ := P.cyclePoint1 w₀ ζ 0
  let p₄ := P.cyclePoint4 w₀ ζ 0
  let p₂ := P.cyclePoint2 w₀ ζ 0
  have hp1 : 0 < p₁ := P.cyclePoint1_pos hP (hzw₀.symm ▸ hζz)
  have hp4 : 0 < p₄ := P.cyclePoint4_pos hP hζ_pos (hzw₀.symm ▸ hζz)
  have hp2 : 0 < p₂ := P.cyclePoint2_pos hP hζ_pos (hzw₀.symm ▸ hζz)
  have hz1_eq : P.riemannCoord p₁ = z₀ - ζ := by
    dsimp only [p₁]; rw [cyclePoint1_def, simpleWaveCurve_zero, hzw₀]
    exact P.riemannCoord_invRiemannCoord hP (sub_pos.mpr hζz)
  have hζ1 : ζ < z₀ - P.riemannCoord (3 * p₀ / 4) := hζ_lt.trans_le (min_le_left _ _)
  have hp34_lt : 3 * p₀ / 4 < p₁ :=
    (P.strictMonoOn_riemannCoord.lt_iff_lt hp34 hp1).mp (by linarith)
  have hp14 : p₁ < p₄ := by
    dsimp only [p₁, p₄]; rw [cyclePoint4_def, shockWaveCurve_zero, neg_neg]
    exact P.shockBehindPressure_gt hP hp1 hζ_pos
  have hp40 : p₄ < p₀ :=
    (P.strictMonoOn_riemannCoord.lt_iff_lt hp4 hp₀).mp (by linarith [hsub.2.2.1])
  have hp42 : p₄ < p₂ := by
    dsimp only [p₂]; rw [P.cyclePoint2_zero hP hζ_pos (hzw₀.symm ▸ hζz)]
    exact P.shockExcessBehindPressure_gt hP hp4 (by linarith)
  have h2ζ_ex : P.shockExcess p₄ p₂ = 2 * ζ := by
    dsimp only [p₂]; rw [P.cyclePoint2_zero hP hζ_pos (hzw₀.symm ▸ hζz)]
    exact P.shockExcess_shockExcessBehindPressure hP hp4 (by linarith)
  have hex_anti : P.shockExcess p₀ B < P.shockExcess p₄ B := by
    have h := P.strictAntiOn_shockVelJump_add_riemannCoord_left (p_b := B)
      ⟨hp4, hp40.le.trans (by dsimp [B]; linarith)⟩
      ⟨hp₀, by dsimp [B]; linarith⟩ hp40
    rw [shockExcess_def, shockExcess_def]; linarith
  have hzeta2 : 2 * ζ < P.shockExcess p₀ B := by
    have := hζ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hp4B : p₄ ≤ B := hp40.le.trans (by dsimp [B]; linarith)
  have hp2B : p₂ < B := ((P.strictMonoOn_shockExcess_right hp4).lt_iff_lt
    hp42.le hp4B).mp (by linarith)
  have hp1_mem : p₁ ∈ Icc A B :=
    ⟨by dsimp [A]; linarith, (hp14.trans hp40).le.trans (by dsimp [B]; linarith)⟩
  have hp4_mem : p₄ ∈ Icc A B := ⟨by dsimp [A]; linarith, hp4B⟩
  have hp2_mem : p₂ ∈ Icc A B := ⟨by dsimp [A]; linarith, hp2B.le⟩
  have hz14_lt : P.riemannCoord p₄ - P.riemannCoord p₁ < ζ := by
    have h4m : P.shockStrengthMag p₁ p₄ = ζ := by
      dsimp only [p₄]; rw [cyclePoint4_def, shockWaveCurve_zero, neg_neg]
      exact P.shockStrengthMag_shockBehindPressure hP hp1 hζ_pos
    have hex14 := P.shockExcess_pos hp1 hp14
    rw [shockStrengthMag_def] at h4m
    rw [shockExcess_def] at hex14
    linarith
  have hp41_bd : p₄ - p₁ ≤ c_max * ζ := by
    have hlo := (P.riemannCoord_sub_bounds_on_Icc hA hp1_mem hp4_mem hp14.le).1
    rw [div_le_iff₀ hc_max, mul_comm] at hlo
    exact hlo.trans (mul_le_mul_of_nonneg_left hz14_lt.le hc_max.le)
  have hex14_hi : P.shockExcess p₁ p₄ / 2 ≤ K / 2 * ζ ^ 3 := by
    have hc1 := (hcubic p₁ p₄ hp1_mem hp4_mem hp14).2
    have hpow : (p₄ - p₁) ^ 3 ≤ (c_max * ζ) ^ 3 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp14.le) hp41_bd 3
    have hmul : k_hi * (p₄ - p₁) ^ 3 ≤ K * ζ ^ 3 := by
      calc k_hi * (p₄ - p₁) ^ 3 ≤ k_hi * (c_max * ζ) ^ 3 := mul_le_mul_of_nonneg_left hpow hk_hi.le
        _ = K * ζ ^ 3 := by dsimp only [K]; ring
    linarith
  have hz24_pos : 0 < P.riemannCoord p₂ - P.riemannCoord p₄ :=
    sub_pos.mpr (P.strictMonoOn_riemannCoord hp4 hp2 hp42)
  have hp24_bd : p₂ - p₄ ≤ c_max * (P.riemannCoord p₂ - P.riemannCoord p₄) := by
    have hlo := (P.riemannCoord_sub_bounds_on_Icc hA hp4_mem hp2_mem hp42.le).1
    rwa [div_le_iff₀ hc_max, mul_comm] at hlo
  have h2ζ_le : 2 * ζ ≤ K * (P.riemannCoord p₂ - P.riemannCoord p₄) ^ 3 := by
    have hc2 := (hcubic p₄ p₂ hp4_mem hp2_mem hp42).2
    have hpow : (p₂ - p₄) ^ 3 ≤ (c_max * (P.riemannCoord p₂ - P.riemannCoord p₄)) ^ 3 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp42.le) hp24_bd 3
    calc 2 * ζ = P.shockExcess p₄ p₂ := h2ζ_ex.symm
      _ ≤ k_hi * (p₂ - p₄) ^ 3 := hc2
      _ ≤ k_hi * (c_max * (P.riemannCoord p₂ - P.riemannCoord p₄)) ^ 3 :=
          mul_le_mul_of_nonneg_left hpow hk_hi.le
      _ = K * (P.riemannCoord p₂ - P.riemannCoord p₄) ^ 3 := by dsimp only [K]; ring
  have hζ_le1 : ζ ≤ 1 :=
    hζ_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hKζ_le1 : K * ζ ≤ 1 := by
    have hbd : ζ ≤ 1 / (K + 1) :=
      hζ_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have := (le_div_iff₀ (by linarith : 0 < K + 1)).mp hbd
    nlinarith [hζ_pos]
  have hcube_lt : K * (P.shockExcess p₁ p₄ / 2) ^ 3 <
      K * (P.riemannCoord p₂ - P.riemannCoord p₄) ^ 3 := by
    have hpow1 : (P.shockExcess p₁ p₄ / 2) ^ 3 ≤ (K / 2 * ζ ^ 3) ^ 3 :=
      pow_le_pow_left₀ (by linarith [P.shockExcess_pos hp1 hp14]) hex14_hi 3
    have hpow_ζ : (K * ζ) ^ 4 * ζ ^ 4 ≤ 1 := by
      have h1 : (K * ζ) ^ 4 ≤ 1 := by
        simpa using pow_le_pow_left₀ (mul_nonneg hK.le hζ_pos.le) hKζ_le1 4
      have h2 : ζ ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hζ_pos.le hζ_le1 4
      nlinarith [pow_nonneg (mul_nonneg hK.le hζ_pos.le) 4, pow_nonneg hζ_pos.le 4]
    calc K * (P.shockExcess p₁ p₄ / 2) ^ 3
        ≤ K * (K / 2 * ζ ^ 3) ^ 3 := mul_le_mul_of_nonneg_left hpow1 hK.le
      _ = ((K * ζ) ^ 4 * ζ ^ 4) * (ζ / 8) := by ring
      _ ≤ 1 * (ζ / 8) := mul_le_mul_of_nonneg_right hpow_ζ (by linarith)
      _ < 2 * ζ := by linarith
      _ ≤ K * (P.riemannCoord p₂ - P.riemannCoord p₄) ^ 3 := h2ζ_le
  have hdom : P.shockExcess p₁ p₄ / 2 < P.riemannCoord p₂ - P.riemannCoord p₄ := by
    have hlt3 : (P.shockExcess p₁ p₄ / 2) ^ 3 < (P.riemannCoord p₂ - P.riemannCoord p₄) ^ 3 :=
      (mul_lt_mul_iff_right₀ hK).mp hcube_lt
    by_contra! hle
    have := pow_le_pow_left₀ hz24_pos.le hle 3
    linarith
  have hz5_gt : z₀ < P.riemannCoord (P.cyclePoint5 w₀ ζ 0) := by
    linarith [hsub.1, hsub.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1]
  simpa [cycleZ5_def, w₀] using hz5_gt

/-- Near the upper boundary $\zeta \to z_0^-$, the six-point cycle closes strictly:
$z_5(z_0, \zeta) < z_0$ for all $\zeta \in (\eta, z_0)$. -/
theorem cycleZ5_lt_near_top (hP : P.IsCycleAdmissible) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    ∃ η ∈ Ioo 0 z₀, ∀ ζ ∈ Ioo η z₀, P.cycleZ5 z₀ ζ < z₀ := by
  let p₀ := P.invRiemannCoord z₀
  have hp₀ : 0 < p₀ := P.invRiemannCoord_pos hP hz₀
  have hzp₀ : P.riemannCoord p₀ = z₀ := P.riemannCoord_invRiemannCoord hP hz₀
  have hcont_str : ContinuousWithinAt (P.shockStrengthMag p₀) (Ici p₀) p₀ := by
    have hphi : ContinuousOn (P.shockVelJump p₀) (Ici p₀) :=
      ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_const.sub (P.contDiffOn_specVol.continuousOn.mono
          fun _ hp ↦ hp₀.trans_le hp))).sqrt
    have hz_c : ContinuousOn P.riemannCoord (Ici p₀) :=
      P.continuousOn_riemannCoord.mono fun _ hp ↦ hp₀.trans_le hp
    exact ((continuousOn_const.mul (hphi.add (hz_c.sub continuousOn_const))) p₀
      (le_rfl : p₀ ∈ Ici p₀)).congr
      (fun p _ ↦ (P.shockStrengthMag_def p₀ p).symm) (P.shockStrengthMag_def p₀ p₀).symm
  obtain ⟨δ_p, hδp_pos, hδp⟩ := Metric.continuousWithinAt_iff.mp hcont_str (z₀ / 2) (half_pos hz₀)
  let p_hi := p₀ + δ_p / 2
  have hp₀_hi : p₀ < p_hi := by dsimp only [p_hi]; linarith
  have hz_hi : z₀ < P.riemannCoord p_hi := by
    rw [← hzp₀]; exact P.strictMonoOn_riemannCoord hp₀ (hp₀.trans hp₀_hi) hp₀_hi
  let εz := P.riemannCoord p_hi - z₀
  have hεz : 0 < εz := sub_pos.mpr hz_hi
  let p₂_t := P.invRiemannCoord εz
  have hp₂_t : 0 < p₂_t := P.invRiemannCoord_pos hP hεz
  have hzp₂_t : P.riemannCoord p₂_t = εz := P.riemannCoord_invRiemannCoord hP hεz
  obtain ⟨p₄_t, hp₄_t_mem, hp₄_t_ex⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (Ioo_mem_nhdsGT hp₂_t)
    (tendsto_atTop.mp (P.tendsto_shockExcess_left_nhdsGT_zero hP hp₂_t) (2 * z₀ + 1)))
  have hp₄_t_pos : 0 < p₄_t := hp₄_t_mem.1
  have hp₄_t_lt : p₄_t < p₂_t := hp₄_t_mem.2
  have hp₄_t_gt : 2 * z₀ < P.shockExcess p₄_t p₂_t := by
    have : 2 * z₀ + 1 ≤ P.shockExcess p₄_t p₂_t := hp₄_t_ex
    linarith
  obtain ⟨p₁_t, hp₁_t_mem, hp₁_t_phi⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (Ioo_mem_nhdsGT hp₄_t_pos)
    (tendsto_atTop.mp (P.tendsto_shockVelJump_left_nhdsGT_zero hP hp₄_t_pos) (2 * z₀ + 1)))
  have hp₁_t_pos : 0 < p₁_t := hp₁_t_mem.1
  have hp₁_t_lt : p₁_t < p₄_t := hp₁_t_mem.2
  have hp₁_t_gt : 2 * z₀ < P.shockVelJump p₁_t p₄_t := by
    have : 2 * z₀ + 1 ≤ P.shockVelJump p₁_t p₄_t := hp₁_t_phi
    linarith
  have hzp₁_t : 0 < P.riemannCoord p₁_t := P.riemannCoord_pos hP hp₁_t_pos
  let η := max (z₀ / 2) (z₀ - P.riemannCoord p₁_t)
  have hη_pos : 0 < η := lt_of_lt_of_le (half_pos hz₀) (le_max_left _ _)
  have hη_lt : η < z₀ := max_lt (half_lt_self hz₀) (by linarith)
  refine ⟨η, ⟨hη_pos, hη_lt⟩, fun ζ ⟨hζη, hζz⟩ ↦ ?_⟩
  have hζ_pos : 0 < ζ := hη_pos.trans hζη
  have hζ_half : z₀ / 2 < ζ := (le_max_left _ _).trans_lt hζη
  have hζ_z1 : z₀ - ζ < P.riemannCoord p₁_t := by
    have := (le_max_right (z₀ / 2) (z₀ - P.riemannCoord p₁_t)).trans_lt hζη
    linarith
  let w₀ := pairVec p₀ 0
  have hzw₀ : P.riemannCoord (w₀ 0) = z₀ := hzp₀
  let p₁ := P.cyclePoint1 w₀ ζ 0
  let p₄ := P.cyclePoint4 w₀ ζ 0
  let p₂ := P.cyclePoint2 w₀ ζ 0
  let p₃ := P.cyclePoint3 w₀ ζ 0
  let p₅ := P.cyclePoint5 w₀ ζ 0
  have hp1 : 0 < p₁ := P.cyclePoint1_pos hP (hzw₀.symm ▸ hζz)
  have hp4 : 0 < p₄ := P.cyclePoint4_pos hP hζ_pos (hzw₀.symm ▸ hζz)
  have hp2 : 0 < p₂ := P.cyclePoint2_pos hP hζ_pos (hzw₀.symm ▸ hζz)
  have hp3 : 0 < p₃ := P.cyclePoint3_pos hP hζ_pos (hzw₀.symm ▸ hζz)
  have hp5 : 0 < p₅ := P.cyclePoint5_pos hP hζ_pos (hzw₀.symm ▸ hζz)
  have hp1_lt : p₁ < p₁_t := by
    dsimp only [p₁]; rw [cyclePoint1_def, simpleWaveCurve_zero, hzw₀]
    have h := P.strictMonoOn_invRiemannCoord hP (sub_pos.mpr hζz) hzp₁_t hζ_z1
    rwa [P.invRiemannCoord_riemannCoord hP hp₁_t_pos] at h
  have hp1_4t : p₁ < p₄_t := hp1_lt.trans hp₁_t_lt
  have hphi_lt : P.shockVelJump p₁ p₄ < 2 * z₀ := by
    have hp14 : p₁ < p₄ := by
      dsimp only [p₁, p₄]; rw [cyclePoint4_def, shockWaveCurve_zero, neg_neg]
      exact P.shockBehindPressure_gt hP hp1 hζ_pos
    have h4m : P.shockStrengthMag p₁ p₄ = ζ := by
      dsimp only [p₄]; rw [cyclePoint4_def, shockWaveCurve_zero, neg_neg]
      exact P.shockStrengthMag_shockBehindPressure hP hp1 hζ_pos
    have hz14 : P.riemannCoord p₁ < P.riemannCoord p₄ := P.strictMonoOn_riemannCoord hp1 hp4 hp14
    rw [shockStrengthMag_def] at h4m
    linarith
  have hp4_lt : p₄ < p₄_t := by
    by_contra! hle
    have hdp_le : p₄_t - p₁ ≤ p₄ - p₁ := by linarith
    have hdv_le : P.specVol p₁ - P.specVol p₄_t ≤ P.specVol p₁ - P.specVol p₄ :=
      sub_le_sub_left (P.strictAntiOn_specVol.antitoneOn hp₄_t_pos hp4 hle) _
    have hdv_pos : 0 ≤ P.specVol p₁ - P.specVol p₄_t :=
      sub_nonneg.mpr (P.strictAntiOn_specVol hp1 hp₄_t_pos hp1_4t).le
    have hphi_mono : P.shockVelJump p₁ p₄_t ≤ P.shockVelJump p₁ p₄ := by
      rw [shockVelJump_def, shockVelJump_def]
      exact Real.sqrt_le_sqrt
        (mul_le_mul hdp_le hdv_le hdv_pos (sub_nonneg.mpr (hp1_4t.le.trans hle)))
    have hdp_left : p₄_t - p₁_t ≤ p₄_t - p₁ := by linarith
    have hdv_left : P.specVol p₁_t - P.specVol p₄_t ≤ P.specVol p₁ - P.specVol p₄_t :=
      sub_le_sub_right (P.strictAntiOn_specVol hp1 hp₁_t_pos hp1_lt).le _
    have hdv_left_pos : 0 ≤ P.specVol p₁_t - P.specVol p₄_t :=
      sub_nonneg.mpr (P.strictAntiOn_specVol hp₁_t_pos hp₄_t_pos hp₁_t_lt).le
    have hphi_left : P.shockVelJump p₁_t p₄_t ≤ P.shockVelJump p₁ p₄_t := by
      rw [shockVelJump_def, shockVelJump_def]
      exact Real.sqrt_le_sqrt
        (mul_le_mul hdp_left hdv_left hdv_left_pos (sub_nonneg.mpr hp1_4t.le))
    linarith
  have hex_lt : 2 * z₀ < P.shockExcess p₄ p₂_t := by
    have h := P.strictAntiOn_shockVelJump_add_riemannCoord_left (p_b := p₂_t)
      ⟨hp4, (hp4_lt.trans hp₄_t_lt).le⟩ ⟨hp₄_t_pos, hp₄_t_lt.le⟩ hp4_lt
    rw [shockExcess_def] at hp₄_t_gt ⊢
    linarith
  have hp42 : p₄ < p₂ := by
    dsimp only [p₂]; rw [P.cyclePoint2_zero hP hζ_pos (hzw₀.symm ▸ hζz)]
    exact P.shockExcessBehindPressure_gt hP hp4 (by linarith)
  have h2ζ_ex : P.shockExcess p₄ p₂ = 2 * ζ := by
    dsimp only [p₂]; rw [P.cyclePoint2_zero hP hζ_pos (hzw₀.symm ▸ hζz)]
    exact P.shockExcess_shockExcessBehindPressure hP hp4 (by linarith)
  have hp2_lt : p₂ < p₂_t :=
    ((P.strictMonoOn_shockExcess_right hp4).lt_iff_lt hp42.le (hp4_lt.trans hp₄_t_lt).le).mp
      (by linarith)
  have hz2_lt : P.riemannCoord p₂ < εz := by
    rw [← hzp₂_t]; exact P.strictMonoOn_riemannCoord hp2 hp₂_t hp2_lt
  have hz3_eq : P.riemannCoord p₃ = P.riemannCoord p₂ + ζ := by
    dsimp only [p₃]; rw [cyclePoint3_def, simpleWaveCurveTranspose_zero]
    exact P.riemannCoord_invRiemannCoord hP (add_pos (P.riemannCoord_pos hP hp2) hζ_pos)
  have hp3_lt : p₃ < p_hi :=
    (P.strictMonoOn_riemannCoord.lt_iff_lt hp3 (hp₀.trans hp₀_hi)).mp
      (by dsimp only [εz] at hz2_lt; linarith)
  have hp53 : p₅ < p₃ := by
    dsimp only [p₅]; rw [cyclePoint5_def, shockWaveCurveTranspose_zero, neg_neg]
    exact P.shockAheadPressure_lt hP hp3 hζ_pos
  have hp5_lt : p₅ < p₀ := by
    rcases le_or_gt p₃ p₀ with hle | hgt
    · exact hp53.trans_le hle
    · have hdist : dist p₃ p₀ < δ_p := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        dsimp only [p_hi] at hp3_lt
        linarith
      have hstr03 : P.shockStrengthMag p₀ p₃ < z₀ / 2 := by
        have h := hδp hgt.le hdist
        rw [P.shockStrengthMag_self, Real.dist_eq, sub_zero,
          abs_of_pos (P.shockStrengthMag_pos hp₀ hgt)] at h
        exact h
      have h5m : P.shockStrengthMag p₅ p₃ = ζ := by
        dsimp only [p₅]; rw [cyclePoint5_def, shockWaveCurveTranspose_zero, neg_neg]
        exact P.shockStrengthMag_shockAheadPressure hP hp3 hζ_pos
      exact (P.strictAntiOn_shockStrengthMag_left.lt_iff_gt ⟨hp₀, hgt.le⟩ ⟨hp5, hp53.le⟩).mp
        (by linarith)
  have hz5_lt : P.riemannCoord p₅ < z₀ := by
    rw [← hzp₀]; exact P.strictMonoOn_riemannCoord hp5 hp₀ hp5_lt
  simpa [cycleZ5_def, w₀] using hz5_lt

/-! ### Critical Strength Threshold and Non-Closure Below $\zeta_*$ -/

/-- Critical simple-wave strength $\zeta_*(z_0) := \inf \{\zeta \in (0, z_0) \mid z_5(z_0, \zeta)
\le z_0\}$ for cycle closure under `IsCycleAdmissible` (totalized to $0$ outside the domain). -/
noncomputable def cycleCriticalStrength (z₀ : ℝ) : ℝ := by
  classical
  exact if P.IsCycleAdmissible ∧ 0 < z₀ then sInf {ζ ∈ Ioo 0 z₀ | P.cycleZ5 z₀ ζ ≤ z₀} else 0

/-- Definitional formula for `cycleCriticalStrength` on the admissible positive domain. -/
theorem cycleCriticalStrength_def (hP : P.IsCycleAdmissible) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    P.cycleCriticalStrength z₀ = sInf {ζ ∈ Ioo 0 z₀ | P.cycleZ5 z₀ ζ ≤ z₀} := by
  classical
  rw [cycleCriticalStrength]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hP, hz₀⟩)

/-- Complete characterization of the critical strength $\zeta_*(z_0)$: $0 < \zeta_*(z_0) < z_0$,
exact fixed-point return $z_5(z_0, \zeta_*(z_0)) = z_0$, and strict dominance
$z_5(z_0, \zeta) > z_0$ for all $\zeta \in (0, \zeta_*(z_0))$. -/
theorem cycleCriticalStrength_spec (hP : P.IsCycleAdmissible) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    0 < P.cycleCriticalStrength z₀ ∧ P.cycleCriticalStrength z₀ < z₀ ∧
      P.cycleZ5 z₀ (P.cycleCriticalStrength z₀) = z₀ ∧
      ∀ ζ ∈ Ioo 0 (P.cycleCriticalStrength z₀), z₀ < P.cycleZ5 z₀ ζ := by
  let S : Set ℝ := {ζ ∈ Ioo 0 z₀ | P.cycleZ5 z₀ ζ ≤ z₀}
  have hS_eq : P.cycleCriticalStrength z₀ = sInf S := P.cycleCriticalStrength_def hP hz₀
  obtain ⟨δ, hδ_mem, hδ_gt⟩ := P.cycleZ5_gt_of_small hP hz₀
  obtain ⟨η, hη_mem, hη_lt⟩ := P.cycleZ5_lt_near_top hP hz₀
  have hδ_lb : δ ∈ lowerBounds S := fun ζ ⟨hζ_mem, hζ_le⟩ ↦ by
    by_contra! hlt
    exact (hδ_gt ζ ⟨hζ_mem.1, hlt⟩).not_ge hζ_le
  have hS_bdd : BddBelow S := ⟨δ, hδ_lb⟩
  let ζ_top := (η + z₀) / 2
  have hζtop_mem : ζ_top ∈ S := by
    have h1 : η < ζ_top := by dsimp only [ζ_top]; linarith [hη_mem.2]
    have h2 : ζ_top < z₀ := by dsimp only [ζ_top]; linarith [hη_mem.2]
    exact ⟨⟨hη_mem.1.trans h1, h2⟩, (hη_lt ζ_top ⟨h1, h2⟩).le⟩
  have hS_ne : S.Nonempty := ⟨ζ_top, hζtop_mem⟩
  have hpos : 0 < P.cycleCriticalStrength z₀ :=
    hδ_mem.1.trans_le (hS_eq ▸ le_csInf hS_ne hδ_lb)
  have hlt_top : P.cycleCriticalStrength z₀ < z₀ :=
    (hS_eq ▸ csInf_le hS_bdd hζtop_mem).trans_lt (by dsimp only [ζ_top]; linarith [hη_mem.2])
  have hbelow : ∀ ζ ∈ Ioo 0 (P.cycleCriticalStrength z₀), z₀ < P.cycleZ5 z₀ ζ := by
    intro ζ ⟨hζ0, hζ_lt⟩
    have hnot : ζ ∉ S := notMem_of_lt_csInf (hS_eq ▸ hζ_lt) hS_bdd
    by_contra! hle
    exact hnot ⟨⟨hζ0, hζ_lt.trans hlt_top⟩, hle⟩
  have hcont : ContinuousAt (P.cycleZ5 z₀) (P.cycleCriticalStrength z₀) :=
    (P.continuousOn_cycleZ5 hP hz₀).continuousAt (isOpen_Ioo.mem_nhds ⟨hpos, hlt_top⟩)
  have hge_z₀ : z₀ ≤ P.cycleZ5 z₀ (P.cycleCriticalStrength z₀) := by
    let u : ℕ → ℝ := fun n ↦ P.cycleCriticalStrength z₀ - P.cycleCriticalStrength z₀ / (n + 2 : ℝ)
    have hu_mem : ∀ n : ℕ, u n ∈ Ioo 0 (P.cycleCriticalStrength z₀) := fun n ↦ by
      have hn : (2 : ℝ) ≤ n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < P.cycleCriticalStrength z₀ / (n + 2 : ℝ) := div_pos hpos (by linarith)
      have hdiv_lt : P.cycleCriticalStrength z₀ / (n + 2 : ℝ) < P.cycleCriticalStrength z₀ :=
        div_lt_self hpos (by linarith)
      exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
    have hdiv_tend :
        Tendsto (fun n : ℕ ↦ P.cycleCriticalStrength z₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_tend : Tendsto u atTop (𝓝 (P.cycleCriticalStrength z₀)) := by
      simpa using tendsto_const_nhds.sub hdiv_tend
    exact ge_of_tendsto (hcont.tendsto.comp hu_tend)
      (Filter.Eventually.of_forall fun n ↦ (hbelow (u n) (hu_mem n)).le)
  have hle_z₀ : P.cycleZ5 z₀ (P.cycleCriticalStrength z₀) ≤ z₀ := by
    have hex : ∀ n : ℕ, ∃ s ∈ S, s < P.cycleCriticalStrength z₀ + 1 / ((n : ℝ) + 1) := by
      intro n
      by_contra! h
      have hle : sInf S + 1 / ((n : ℝ) + 1) ≤ sInf S := le_csInf hS_ne fun s hs ↦ hS_eq ▸ h s hs
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    choose s hs_mem hs_lt using hex
    have hs_ge : ∀ n : ℕ, P.cycleCriticalStrength z₀ ≤ s n := fun n ↦
      hS_eq ▸ csInf_le hS_bdd (hs_mem n)
    have hdiv_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hs_tend : Tendsto s atTop (𝓝 (P.cycleCriticalStrength z₀)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hdiv_tend) hs_ge fun n ↦ (hs_lt n).le
    exact le_of_tendsto (hcont.tendsto.comp hs_tend)
      (Filter.Eventually.of_forall fun n ↦ (hs_mem n).2)
  exact ⟨hpos, hlt_top, le_antisymm hle_z₀ hge_z₀, hbelow⟩

/-- Positivity and strict upper bound $0 < \zeta_*(z_0) < z_0$ under `IsCycleAdmissible`. -/
theorem cycleCriticalStrength_pos_and_lt (hP : P.IsCycleAdmissible) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    0 < P.cycleCriticalStrength z₀ ∧ P.cycleCriticalStrength z₀ < z₀ :=
  let h := P.cycleCriticalStrength_spec hP hz₀
  ⟨h.1, h.2.1⟩

/-- No periodic six-point cycle with simple-wave strength $\zeta \in (0, \zeta_*(z_0))$ can close
behind a persistent backward shock from any ahead state $w_L$. -/
theorem cycle_no_closure_of_lt_cycleCriticalStrength (hP : P.IsCycleAdmissible)
    {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ} (hw : 0 < w₀ 0) (hζ : 0 < ζ)
    (hζ_lt : ζ < P.cycleCriticalStrength (P.riemannCoord (w₀ 0))) :
    ¬ ∃ w_L : EuclideanSpace ℝ (Fin 2), 0 < w_L 0 ∧ ∃ α : ℝ, 0 < α ∧
      P.IsShockWave 0 w_L (P.cyclePoint5 w₀ ζ) ∧
      P.waveStrength 0 w_L (P.cyclePoint5 w₀ ζ) = -α * ζ ∧
      P.IsShockWave 0 w_L w₀ ∧
      P.waveStrength 0 w_L w₀ = -(1 + α) * ζ := by
  have hz₀ : 0 < P.riemannCoord (w₀ 0) := P.riemannCoord_pos hP hw
  have hcr := P.cycleCriticalStrength_spec hP hz₀
  have hζz : ζ < P.riemannCoord (w₀ 0) := hζ_lt.trans hcr.2.1
  have hz5_gt : P.riemannCoord (w₀ 0) < P.riemannCoord (P.cyclePoint5 w₀ ζ 0) := by
    rw [P.riemannCoord_cyclePoint5_eq_cycleZ5 hP hw]
    exact hcr.2.2.2 ζ ⟨hζ, hζ_lt⟩
  rw [← P.cycle_closure_iff hP hw hζ hζz]
  exact hz5_gt.not_gt

end IsentropicPressureLaw

/-! ### Linear Scaling of Critical Strength for Polytropic $\gamma$-Laws -/

private lemma cycleZ5_gammaPressureLaw_mul {γ : ℝ} (hγ : 1 < γ) {r z₀ ζ : ℝ}
    (hr : 0 < r) (hz₀ : 0 < z₀) (hζ : 0 < ζ) (hζz : ζ < z₀) :
    let P := gammaPressureLaw γ (zero_lt_one.trans hγ)
    P.cycleZ5 (r * z₀) (r * ζ) = r * P.cycleZ5 z₀ ζ := by
  intro P
  have hγ₀ : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : γ ≠ 1 := hγ.ne'
  have hP : P.IsCycleAdmissible := isCycleAdmissible_gammaPressureLaw hγ
  let α := (γ - 1) / (2 * γ)
  have hα : 0 < α := div_pos (sub_pos.mpr hγ) (by positivity)
  let s := r ^ (1 / α)
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hsα : s ^ α = r := by
    dsimp only [s]
    rw [← Real.rpow_mul hr.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hs_exp : s * s ^ (-1 / γ) = r ^ 2 := by
    have hpow : s * s ^ (-1 / γ) = s ^ (2 * α) := by
      calc s * s ^ (-1 / γ) = s ^ (1 : ℝ) * s ^ (-1 / γ) := by rw [Real.rpow_one]
        _ = s ^ (1 + -1 / γ) := (Real.rpow_add hs 1 (-1 / γ)).symm
        _ = s ^ (2 * α) := by congr 1; dsimp only [α]; field_simp; ring
    rw [hpow, show (2 : ℝ) * α = α * ((2 : ℕ) : ℝ) by ring,
      Real.rpow_mul hs.le, hsα, Real.rpow_natCast]
  have hz_scale : ∀ p > 0, P.riemannCoord (s * p) = r * P.riemannCoord p := fun p hp ↦ by
    dsimp only [P]
    rw [riemannCoord_gammaPressureLaw_of_ne_one hγ₀ hγ1,
      riemannCoord_gammaPressureLaw_of_ne_one hγ₀ hγ1,
      Real.mul_rpow hs.le hp.le, hsα]
    ring
  have hinv_scale : ∀ z > 0, P.invRiemannCoord (r * z) = s * P.invRiemannCoord z := fun z hz ↦ by
    have hpz := P.invRiemannCoord_pos hP hz
    have h1 := P.invRiemannCoord_riemannCoord hP (mul_pos hs hpz)
    rwa [hz_scale _ hpz, P.riemannCoord_invRiemannCoord hP hz] at h1
  have hphi_scale : ∀ p_a p_b : ℝ, 0 < p_a → p_a < p_b →
      P.shockVelJump (s * p_a) (s * p_b) = r * P.shockVelJump p_a p_b :=
    fun p_a p_b hpa hab ↦ by
      have hpb := hpa.trans hab
      have hvp (p : ℝ) (hp : 0 < p) : P.specVol (s * p) = s ^ (-1 / γ) * P.specVol p := by
        dsimp only [P]
        rw [specVol_gammaPressureLaw, specVol_gammaPressureLaw, Real.mul_rpow hs.le hp.le]
      rw [IsentropicPressureLaw.shockVelJump_def, IsentropicPressureLaw.shockVelJump_def,
        hvp p_a hpa, hvp p_b hpb]
      have hmul_eq :
          (s * p_b - s * p_a) * (s ^ (-1 / γ) * P.specVol p_a - s ^ (-1 / γ) * P.specVol p_b) =
            r ^ 2 * ((p_b - p_a) * (P.specVol p_a - P.specVol p_b)) := by
        calc (s * p_b - s * p_a) *
                (s ^ (-1 / γ) * P.specVol p_a - s ^ (-1 / γ) * P.specVol p_b)
            = (s * s ^ (-1 / γ)) * ((p_b - p_a) * (P.specVol p_a - P.specVol p_b)) := by ring
          _ = r ^ 2 * ((p_b - p_a) * (P.specVol p_a - P.specVol p_b)) := by rw [hs_exp]
      rw [hmul_eq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hstr_scale : ∀ p_a p_b : ℝ, 0 < p_a → p_a < p_b →
      P.shockStrengthMag (s * p_a) (s * p_b) = r * P.shockStrengthMag p_a p_b :=
    fun p_a p_b hpa hab ↦ by
      rw [IsentropicPressureLaw.shockStrengthMag_def, IsentropicPressureLaw.shockStrengthMag_def,
        hphi_scale p_a p_b hpa hab, hz_scale p_a hpa, hz_scale p_b (hpa.trans hab)]
      ring
  have hex_scale : ∀ p_a p_b : ℝ, 0 < p_a → p_a < p_b →
      P.shockExcess (s * p_a) (s * p_b) = r * P.shockExcess p_a p_b :=
    fun p_a p_b hpa hab ↦ by
      rw [IsentropicPressureLaw.shockExcess_def, IsentropicPressureLaw.shockExcess_def,
        hphi_scale p_a p_b hpa hab, hz_scale p_a hpa, hz_scale p_b (hpa.trans hab)]
      ring
  let w₀ := pairVec (P.invRiemannCoord z₀) 0
  let w₀' := pairVec (P.invRiemannCoord (r * z₀)) 0
  have hzw₀ : P.riemannCoord (w₀ 0) = z₀ := P.riemannCoord_invRiemannCoord hP hz₀
  have hzw₀' : P.riemannCoord (w₀' 0) = r * z₀ :=
    P.riemannCoord_invRiemannCoord hP (mul_pos hr hz₀)
  have hrζ : 0 < r * ζ := mul_pos hr hζ
  have hrζz : r * ζ < r * z₀ := mul_lt_mul_of_pos_left hζz hr
  have hp1_pos : 0 < P.cyclePoint1 w₀ ζ 0 := P.cyclePoint1_pos hP (hzw₀.symm ▸ hζz)
  have hp4_pos : 0 < P.cyclePoint4 w₀ ζ 0 := P.cyclePoint4_pos hP hζ (hzw₀.symm ▸ hζz)
  have hp2_pos : 0 < P.cyclePoint2 w₀ ζ 0 := P.cyclePoint2_pos hP hζ (hzw₀.symm ▸ hζz)
  have hp3_pos : 0 < P.cyclePoint3 w₀ ζ 0 := P.cyclePoint3_pos hP hζ (hzw₀.symm ▸ hζz)
  have hp5_pos : 0 < P.cyclePoint5 w₀ ζ 0 := P.cyclePoint5_pos hP hζ (hzw₀.symm ▸ hζz)
  have hp1_eq : P.cyclePoint1 w₀' (r * ζ) 0 = s * P.cyclePoint1 w₀ ζ 0 := by
    rw [P.cyclePoint1_def, P.cyclePoint1_def, P.simpleWaveCurve_zero, P.simpleWaveCurve_zero]
    dsimp only [w₀, w₀']
    rw [pairVec_zero, pairVec_zero, P.riemannCoord_invRiemannCoord hP (mul_pos hr hz₀),
      P.riemannCoord_invRiemannCoord hP hz₀, ← mul_sub]
    exact hinv_scale (z₀ - ζ) (sub_pos.mpr hζz)
  have hp4_eq : P.cyclePoint4 w₀' (r * ζ) 0 = s * P.cyclePoint4 w₀ ζ 0 := by
    rw [P.cyclePoint4_def, P.cyclePoint4_def, P.shockWaveCurve_zero, P.shockWaveCurve_zero,
      neg_neg, neg_neg, hp1_eq]
    have hgt : P.cyclePoint1 w₀ ζ 0 < P.shockBehindPressure (P.cyclePoint1 w₀ ζ 0) ζ :=
      P.shockBehindPressure_gt hP hp1_pos hζ
    refine P.shockBehindPressure_eq_of_eq hP (mul_pos hs hp1_pos) hrζ
      (mul_lt_mul_of_pos_left hgt hs) ?_
    rw [hstr_scale _ _ hp1_pos hgt, P.shockStrengthMag_shockBehindPressure hP hp1_pos hζ]
  have hp2_eq : P.cyclePoint2 w₀' (r * ζ) 0 = s * P.cyclePoint2 w₀ ζ 0 := by
    rw [P.cyclePoint2_zero hP hrζ (hzw₀'.symm ▸ hrζz), P.cyclePoint2_zero hP hζ (hzw₀.symm ▸ hζz),
      hp4_eq]
    have hgt : P.cyclePoint4 w₀ ζ 0 < P.shockExcessBehindPressure (P.cyclePoint4 w₀ ζ 0) (2 * ζ) :=
      P.shockExcessBehindPressure_gt hP hp4_pos (by linarith)
    refine P.shockExcessBehindPressure_eq_of_eq hP (mul_pos hs hp4_pos) (by linarith)
      (mul_lt_mul_of_pos_left hgt hs) ?_
    rw [hex_scale _ _ hp4_pos hgt,
      P.shockExcess_shockExcessBehindPressure hP hp4_pos (by linarith)]; ring
  have hp3_eq : P.cyclePoint3 w₀' (r * ζ) 0 = s * P.cyclePoint3 w₀ ζ 0 := by
    rw [P.cyclePoint3_def, P.cyclePoint3_def, P.simpleWaveCurveTranspose_zero,
      P.simpleWaveCurveTranspose_zero, hp2_eq, hz_scale _ hp2_pos, ← mul_add]
    exact hinv_scale _ (add_pos (P.riemannCoord_pos hP hp2_pos) hζ)
  have hp5_eq : P.cyclePoint5 w₀' (r * ζ) 0 = s * P.cyclePoint5 w₀ ζ 0 := by
    rw [P.cyclePoint5_def, P.cyclePoint5_def, P.shockWaveCurveTranspose_zero,
      P.shockWaveCurveTranspose_zero, neg_neg, neg_neg, hp3_eq]
    have hmem : P.shockAheadPressure (P.cyclePoint3 w₀ ζ 0) ζ ∈ Ioo 0 (P.cyclePoint3 w₀ ζ 0) :=
      P.shockAheadPressure_mem hP hp3_pos hζ
    refine P.shockAheadPressure_eq_of_eq hP (mul_pos hs hp3_pos) hrζ
      ⟨mul_pos hs hmem.1, mul_lt_mul_of_pos_left hmem.2 hs⟩ ?_
    rw [hstr_scale _ _ hmem.1 hmem.2, P.shockStrengthMag_shockAheadPressure hP hp3_pos hζ]
  rw [P.cycleZ5_def, P.cycleZ5_def]
  change P.riemannCoord (P.cyclePoint5 w₀' (r * ζ) 0) = r * P.riemannCoord (P.cyclePoint5 w₀ ζ 0)
  rw [hp5_eq, hz_scale _ hp5_pos]

/-- Exact linear scaling $\zeta_*(r z_0) = r\,\zeta_*(z_0)$ of the critical strength threshold for
every polytropic $\gamma$-law gas with $\gamma > 1$. -/
theorem cycleCriticalStrength_gammaPressureLaw_mul {γ : ℝ} (hγ : 1 < γ) {r z₀ : ℝ}
    (hr : 0 < r) (hz₀ : 0 < z₀) :
    (gammaPressureLaw γ (zero_lt_one.trans hγ)).cycleCriticalStrength (r * z₀) =
      r * (gammaPressureLaw γ (zero_lt_one.trans hγ)).cycleCriticalStrength z₀ := by
  let P := gammaPressureLaw γ (zero_lt_one.trans hγ)
  have hP : P.IsCycleAdmissible := isCycleAdmissible_gammaPressureLaw hγ
  have hcr := P.cycleCriticalStrength_spec hP hz₀
  have hcr_r := P.cycleCriticalStrength_spec hP (mul_pos hr hz₀)
  let ζ₀ := P.cycleCriticalStrength z₀
  let ζr := P.cycleCriticalStrength (r * z₀)
  have h_le : ζr ≤ r * ζ₀ := by
    have hmem : r * ζ₀ ∈ {ζ ∈ Ioo 0 (r * z₀) | P.cycleZ5 (r * z₀) ζ ≤ r * z₀} := by
      refine ⟨⟨mul_pos hr hcr.1, mul_lt_mul_of_pos_left hcr.2.1 hr⟩, ?_⟩
      rw [cycleZ5_gammaPressureLaw_mul hγ hr hz₀ hcr.1 hcr.2.1, hcr.2.2.1]
    dsimp only [ζr]
    rw [P.cycleCriticalStrength_def hP (mul_pos hr hz₀)]
    refine csInf_le ⟨0, fun ζ hζ ↦ hζ.1.1.le⟩ hmem
  have h_ge : r * ζ₀ ≤ ζr := by
    by_contra! hlt
    let ζ_test := ζr / r
    have htest_pos : 0 < ζ_test := div_pos hcr_r.1 hr
    have htest_lt : ζ_test < ζ₀ := (div_lt_iff₀ hr).mpr (by simpa [mul_comm] using hlt)
    have hz5_gt := hcr.2.2.2 ζ_test ⟨htest_pos, htest_lt⟩
    have hscale := cycleZ5_gammaPressureLaw_mul hγ hr hz₀ htest_pos (htest_lt.trans hcr.2.1)
    rw [mul_div_cancel₀ _ hr.ne'] at hscale
    have hmul_gt : r * z₀ < P.cycleZ5 (r * z₀) ζr := by
      rw [hscale]; exact mul_lt_mul_of_pos_left hz5_gt hr
    linarith [hcr_r.2.2.1]
  exact le_antisymm h_le h_ge

/-- Proportionality $\zeta_*(z_0) = z_0\,\zeta_*(1)$ of the critical strength threshold for every
polytropic $\gamma$-law gas with $\gamma > 1$. -/
theorem cycleCriticalStrength_gammaPressureLaw_eq_mul {γ : ℝ} (hγ : 1 < γ) {z₀ : ℝ}
    (hz₀ : 0 < z₀) :
    (gammaPressureLaw γ (zero_lt_one.trans hγ)).cycleCriticalStrength z₀ =
      z₀ * (gammaPressureLaw γ (zero_lt_one.trans hγ)).cycleCriticalStrength 1 := by
  simpa only [mul_one] using cycleCriticalStrength_gammaPressureLaw_mul hγ hz₀ zero_lt_one

/-! ### Breakdown of Periodic Wave Patterns under mFT Discretization -/

namespace IsentropicPressureLaw

variable (P : IsentropicPressureLaw)

/-- Minimum preconditioned scalar residual magnitude
$|r_*(z^{-1}(z_0 - \zeta_*(z_0)), z^{-1}(z_0))|$ across an unsplit backward rarefaction of
critical cycle strength $\zeta_*(z_0)$. -/
noncomputable def cycleMinResidual (z₀ : ℝ) : ℝ :=
  |P.scalarResidual (P.invRiemannCoord (z₀ - P.cycleCriticalStrength z₀)) (P.invRiemannCoord z₀)|

/-- Definitional formula for `cycleMinResidual`. -/
theorem cycleMinResidual_def (z₀ : ℝ) :
    P.cycleMinResidual z₀ =
      |P.scalarResidual (P.invRiemannCoord (z₀ - P.cycleCriticalStrength z₀))
        (P.invRiemannCoord z₀)| := by
  rfl

/-- Strict positivity of the critical-strength unsplit simple-wave residual `cycleMinResidual`. -/
theorem cycleMinResidual_pos (hP : P.IsCycleAdmissible) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    0 < P.cycleMinResidual z₀ := by
  have hcr := P.cycleCriticalStrength_spec hP hz₀
  have hz_sub : 0 < z₀ - P.cycleCriticalStrength z₀ := sub_pos.mpr hcr.2.1
  let p_star := P.invRiemannCoord (z₀ - P.cycleCriticalStrength z₀)
  let p₀ := P.invRiemannCoord z₀
  have hp_star : 0 < p_star := P.invRiemannCoord_pos hP hz_sub
  have hp₀ : 0 < p₀ := P.invRiemannCoord_pos hP hz₀
  have hplt : p_star < p₀ := P.strictMonoOn_invRiemannCoord hP hz_sub hz₀ (by linarith [hcr.1])
  have hβ := (P.residualBeta_pos_and_lt_one hp_star hp₀ hplt.ne).2
  have hneg : P.scalarResidual p_star p₀ < 0 := by
    rw [scalarResidual_def]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
      (mul_neg_of_pos_of_neg (sub_pos.mpr hplt) (sub_neg.mpr hβ))
  rw [cycleMinResidual_def]
  exact abs_pos.mpr hneg.ne

/-- Any closed six-point cycle ($z_5 < z_0$) incurs a preconditioned Rankine–Hugoniot jump residual
across the unsplit rarefaction $(w_0, w_1)$ bounded strictly below by `cycleMinResidual z₀` for
every candidate jump speed `a`. -/
theorem unsplit_closed_cycle_residual_ge_cycleMinResidual (hP : P.IsCycleAdmissible)
    {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ : ℝ} (hw : 0 < w₀ 0) (hζ : 0 < ζ)
    (hζz : ζ < P.riemannCoord (w₀ 0))
    (hclose : P.riemannCoord (P.cyclePoint5 w₀ ζ 0) < P.riemannCoord (w₀ 0)) (a : ℝ) :
    P.cycleMinResidual (P.riemannCoord (w₀ 0)) ≤
      ‖P.precondJumpResidual w₀ (P.cyclePoint1 w₀ ζ) a‖ := by
  let z₀ := P.riemannCoord (w₀ 0)
  have hz₀ : 0 < z₀ := P.riemannCoord_pos hP hw
  have hcr := P.cycleCriticalStrength_spec hP hz₀
  have hz5_lt : P.cycleZ5 z₀ ζ < z₀ := by
    rwa [← P.riemannCoord_cyclePoint5_eq_cycleZ5 hP hw]
  have hζ_gt : P.cycleCriticalStrength z₀ < ζ := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, hcr.2.2.1] at hz5_lt; exact hz5_lt.false
    · linarith [hcr.2.2.2 ζ ⟨hζ, hlt⟩]
  let w₁ := P.cyclePoint1 w₀ ζ
  let p₁ := w₁ 0
  let p_star := P.invRiemannCoord (z₀ - P.cycleCriticalStrength z₀)
  let p₀ := P.invRiemannCoord z₀
  have hp₀_eq : p₀ = w₀ 0 := P.invRiemannCoord_riemannCoord hP hw
  have hp1 : 0 < p₁ := P.cyclePoint1_pos hP hζz
  have hp_star : 0 < p_star := P.invRiemannCoord_pos hP (sub_pos.mpr hcr.2.1)
  have hp₀ : 0 < p₀ := hp₀_eq ▸ hw
  have hp1_eq : p₁ = P.invRiemannCoord (z₀ - ζ) := by
    dsimp only [p₁, w₁]; rw [cyclePoint1_def, simpleWaveCurve_zero]
  have hp1_lt_pstar : p₁ < p_star := by
    rw [hp1_eq]
    exact P.strictMonoOn_invRiemannCoord hP (sub_pos.mpr hζz) (sub_pos.mpr hcr.2.1) (by linarith)
  have hpstar_lt_p0 : p_star < p₀ :=
    P.strictMonoOn_invRiemannCoord hP (sub_pos.mpr hcr.2.1) hz₀ (by linarith [hcr.1])
  have hsplit := P.abs_scalarResidual_add_lt hp1 hp_star hp₀ (Or.inl ⟨hp1_lt_pstar, hpstar_lt_p0⟩)
  have hmin_lt : P.cycleMinResidual z₀ < |P.scalarResidual p₁ p₀| := by
    rw [cycleMinResidual_def]
    linarith [hsplit.1, hsplit.2, abs_nonneg (P.scalarResidual p₁ p_star)]
  have hswap : |P.scalarResidual p₀ p₁| = |P.scalarResidual p₁ p₀| := by
    have hneg : P.scalarResidual p₀ p₁ = -P.scalarResidual p₁ p₀ := by
      rw [scalarResidual_def, scalarResidual_def, P.residualBeta_comm hp₀ hp1]; ring
    rw [hneg, abs_neg]
  have hsw : P.IsSimpleWave 0 w₀ w₁ := by
    dsimp only [w₁]; rw [P.cyclePoint1_def]
    exact ((P.isSimpleWave_simpleWaveCurve hP 0 hw hζz).1 rfl).1
  have hne : w₀ 0 ≠ w₁ 0 := (hp₀_eq ▸ hp1_lt_pstar.trans hpstar_lt_p0).ne'
  have hopt := (P.leastSquaresSpeed_minimizes_precondJumpResidual hsw hne a).2.1
  have hstar := (P.leastSquaresSpeed_minimizes_precondJumpResidual hsw hne a).1
  rw [aheadPressure_zero, behindPressure_zero, P.norm_precondResidualVec] at hstar
  have hle_res : |P.scalarResidual (w₀ 0) (w₁ 0)| ≤ ‖P.precondJumpResidual w₀ w₁ a‖ :=
    hstar ▸ hopt
  rw [← hp₀_eq, hswap] at hle_res
  exact hmin_lt.le.trans hle_res

/-- Splitting a closed-cycle simple wave of strength $\zeta$ into $M$ positive sub-waves of
individual strengths $0 < \zeta_i \le \varepsilon_r$ forces the front count to exceed
$\zeta_*(z_0) / \varepsilon_r$. -/
theorem closed_cycle_discretization_count_gt (hP : P.IsCycleAdmissible)
    {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ εr : ℝ} {M : ℕ} {sub : Fin M → ℝ}
    (hw : 0 < w₀ 0) (hζ : 0 < ζ) (hζz : ζ < P.riemannCoord (w₀ 0))
    (hclose : P.riemannCoord (P.cyclePoint5 w₀ ζ 0) < P.riemannCoord (w₀ 0))
    (hε : 0 < εr) (hsub : ∀ i, 0 < sub i ∧ sub i ≤ εr) (hsum : ∑ i, sub i = ζ) :
    P.cycleCriticalStrength (P.riemannCoord (w₀ 0)) / εr < (M : ℝ) := by
  let z₀ := P.riemannCoord (w₀ 0)
  have hz₀ : 0 < z₀ := P.riemannCoord_pos hP hw
  have hcr := P.cycleCriticalStrength_spec hP hz₀
  have hex_cls := (P.cycle_closure_iff hP hw hζ hζz).mp hclose
  have hζ_gt : P.cycleCriticalStrength z₀ < ζ := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hz5_lt : P.cycleZ5 z₀ ζ < z₀ := by
        rwa [← P.riemannCoord_cyclePoint5_eq_cycleZ5 hP hw]
      rw [heq, hcr.2.2.1] at hz5_lt
      exact hz5_lt.false
    · exact P.cycle_no_closure_of_lt_cycleCriticalStrength hP hw hζ hlt hex_cls
  have hsum_le : ζ ≤ (M : ℝ) * εr := by
    calc ζ = ∑ i : Fin M, sub i := hsum.symm
      _ ≤ ∑ _ : Fin M, εr := Finset.sum_le_sum fun i _ ↦ (hsub i).2
      _ = (M : ℝ) * εr := by simp
  exact (div_lt_iff₀ hε).mpr (hζ_gt.trans_le hsum_le)

private lemma sum_fin_sub_eq_first_sub_last :
    ∀ (M : ℕ) (f : Fin (M + 1) → ℝ),
      ∑ i : Fin M, (f i.castSucc - f i.succ) = f 0 - f (Fin.last M)
  | 0, f => by simp
  | M + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_sub_eq_first_sub_last M (fun j ↦ f j.castSucc)
    have hstep : ∀ i : Fin M, f i.castSucc.succ = f i.succ.castSucc := fun _ ↦ rfl
    have hlast : (Fin.last M).succ = Fin.last (M + 1) := Fin.ext rfl
    simp only [Fin.castSucc_zero] at ih
    simp_rw [hstep]
    rw [ih, hlast]
    ring

/-- Discretizing the closed-cycle simple wave `(w₀, cyclePoint1 w₀ ζ)` into a chain of `M`
backward simple sub-waves of strengths in `(0, εr]` forces `M > cycleCriticalStrength z₀ / εr`. -/
theorem closed_cycle_simpleWave_partition_count_gt (hP : P.IsCycleAdmissible)
    {w₀ : EuclideanSpace ℝ (Fin 2)} {ζ εr : ℝ} {M : ℕ}
    (hw : 0 < w₀ 0) (hζ : 0 < ζ) (hζz : ζ < P.riemannCoord (w₀ 0))
    (hclose : P.riemannCoord (P.cyclePoint5 w₀ ζ 0) < P.riemannCoord (w₀ 0))
    (hε : 0 < εr) (w : Fin (M + 1) → EuclideanSpace ℝ (Fin 2))
    (hw0 : w 0 = w₀) (hwM : w (Fin.last M) = P.cyclePoint1 w₀ ζ)
    (hstep : ∀ i : Fin M, P.IsSimpleWave 0 (w i.castSucc) (w i.succ) ∧
      0 < P.waveStrength 0 (w i.castSucc) (w i.succ) ∧
      P.waveStrength 0 (w i.castSucc) (w i.succ) ≤ εr) :
    P.cycleCriticalStrength (P.riemannCoord (w₀ 0)) / εr < (M : ℝ) := by
  let sub : Fin M → ℝ := fun i ↦ P.waveStrength 0 (w i.castSucc) (w i.succ)
  have hsub : ∀ i, 0 < sub i ∧ sub i ≤ εr := fun i ↦ ⟨(hstep i).2.1, (hstep i).2.2⟩
  have hsum : ∑ i : Fin M, sub i = ζ := by
    have htele : ∀ i : Fin M, sub i =
        P.riemannCoord (w i.castSucc 0) - P.riemannCoord (w i.succ 0) := fun i ↦ by
      dsimp only [sub]
      rw [P.waveStrength_of_isSimpleWave (hstep i).1, aheadPressure_zero, behindPressure_zero]
    simp_rw [htele]
    rw [sum_fin_sub_eq_first_sub_last M (fun j ↦ P.riemannCoord (w j 0)), hw0, hwM,
      P.cyclePoint1_def, P.simpleWaveCurve_zero,
      P.riemannCoord_invRiemannCoord hP (sub_pos.mpr hζz)]
    ring
  exact P.closed_cycle_discretization_count_gt hP hw hζ hζz hclose hε hsub hsum

/-- Breakdown of periodic wave patterns in modified front tracking: for every admissible pressure
law and ahead state `w₀` ($w_0 > 0$), (1) $0 < \zeta_*(z_0) < z_0$ and `cycleMinResidual z₀ > 0`;
(2) no cycle with simple-wave strength $\zeta \in (0, \zeta_*(z_0))$ closes behind a persistent
backward shock; and (3) every closed cycle ($\zeta \in (0, z_0)$, $z_5 < z_0$) incurs unsplit jump
residual at least `cycleMinResidual z₀` at every speed and requires strictly more than
$\zeta_*(z_0) / \varepsilon_r$ sub-waves when resolved to step threshold $\varepsilon_r > 0$. -/
theorem closed_cycle_mft_breakdown (hP : P.IsCycleAdmissible) {w₀ : EuclideanSpace ℝ (Fin 2)}
    (hw : 0 < w₀ 0) :
    let z₀ := P.riemannCoord (w₀ 0)
    0 < P.cycleCriticalStrength z₀ ∧ P.cycleCriticalStrength z₀ < z₀ ∧
      0 < P.cycleMinResidual z₀ ∧
      (∀ ζ, 0 < ζ → ζ < P.cycleCriticalStrength z₀ →
        ¬ ∃ w_L : EuclideanSpace ℝ (Fin 2), 0 < w_L 0 ∧ ∃ α : ℝ, 0 < α ∧
          P.IsShockWave 0 w_L (P.cyclePoint5 w₀ ζ) ∧
          P.waveStrength 0 w_L (P.cyclePoint5 w₀ ζ) = -α * ζ ∧
          P.IsShockWave 0 w_L w₀ ∧
          P.waveStrength 0 w_L w₀ = -(1 + α) * ζ) ∧
      (∀ ζ, 0 < ζ → ζ < z₀ →
        P.riemannCoord (P.cyclePoint5 w₀ ζ 0) < z₀ →
        (∀ a : ℝ, P.cycleMinResidual z₀ ≤ ‖P.precondJumpResidual w₀ (P.cyclePoint1 w₀ ζ) a‖) ∧
        ∀ (M : ℕ) (sub : Fin M → ℝ) (εr : ℝ), 0 < εr →
          (∀ i, 0 < sub i ∧ sub i ≤ εr) → ∑ i, sub i = ζ →
          P.cycleCriticalStrength z₀ / εr < (M : ℝ)) := by
  intro z₀
  have hz₀ : 0 < z₀ := P.riemannCoord_pos hP hw
  have hcr := P.cycleCriticalStrength_pos_and_lt hP hz₀
  refine ⟨hcr.1, hcr.2, P.cycleMinResidual_pos hP hz₀,
    fun ζ hζ hζ_lt ↦ P.cycle_no_closure_of_lt_cycleCriticalStrength hP hw hζ hζ_lt,
    fun ζ hζ hζz hclose ↦ ⟨fun a ↦
      P.unsplit_closed_cycle_residual_ge_cycleMinResidual hP hw hζ hζz hclose a,
      fun _ _ _ hε hsub hsum ↦
        P.closed_cycle_discretization_count_gt hP hw hζ hζz hclose hε hsub hsum⟩⟩

end IsentropicPressureLaw

end Papers.arxiv_2411_09086
