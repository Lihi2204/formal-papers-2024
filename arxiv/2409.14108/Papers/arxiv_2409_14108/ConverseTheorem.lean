module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragicevic, Masakazu Onitsuka,
   "$(L^p, L^q)$ Hyers-Ulam stability", arXiv:2409.14108, https://arxiv.org/abs/2409.14108.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14108.ConverseOperators

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Converse Theorem: $(L^p, L^q)$ Hyers–Ulam Stability Implies Exponential Dichotomy

This module completes the proof of the converse theorem (Theorem 2) and Remark 5 of
`arXiv:2409.14108` under standard Lean axioms, establishing that $(L^p, L^q)$ Hyers–Ulam
stability for $p, q \in [1, \infty)$ together with bounded growth and closed complementedness of
the stable subspace implies that $x' = A(t) x$ admits an exponential dichotomy on $[0, \infty)$:

- `Papers.arxiv_2409_14108.exp_decay_stable_range`: forward Datko–Pazy exponential decay
  $\|T(t, s) P(s)\| \le D_1 e^{-\lambda_1 (t - s)}$ for $t \ge s \ge 0$.
- `Papers.arxiv_2409_14108.exp_decay_unstable_ker`: backward Datko–Pazy exponential decay
  $\|T(t, s) (I - P(s))\| \le D_2 e^{-\lambda_2 (s - t)}$ for $0 \le t \le s$.
- `Papers.arxiv_2409_14108.hasLinearExpDichotomyWith_dichotomyProj`: explicit exponential
  dichotomy with propagated projections $P(s) = T(s, 0) P_0 T(0, s)$.
- `Papers.arxiv_2409_14108.converse_expDichotomy`: Theorem 2.
- `Papers.arxiv_2409_14108.converse_allows_p_lt_q`: Remark 5 instantiation for
  $1 \le p < q < \infty$.

## Source correspondence

Corresponds to Theorem 2 and Remark 5 of `arXiv:2409.14108` (Section 3).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_14108

/-! ### 1. Pointwise-to-`L^p` interval bounds and geometric-to-exponential helpers -/

section Helpers

private lemma mul_rpow_le_of_eLpNorm_restrict_Icc_le {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {p : ℝ≥0∞} (hp1 : 1 ≤ p) {a b : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a b)))
    {c K B : ℝ} (hab : a < b) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hbound : ∀ τ ∈ Icc a b, c ≤ K * ‖f τ‖)
    (hlp : eLpNorm f p (volume.restrict (Icc a b)) ≤ ENNReal.ofReal B) :
    c * (b - a) ^ (1 / p.toReal) ≤ K * B := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  by_cases hc : c ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hba_pos.le _)).trans
      (mul_nonneg hK hB)
  push Not at hc
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hvol : μ univ = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
  have hconst : eLpNorm (fun _ : ℝ ↦ c) 1 μ = ENNReal.ofReal c * ENNReal.ofReal (b - a) := by
    rw [eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_const]
    simp only [Real.eNorm_eq_ofReal hc.le, lintegral_const, hvol]
  have hae : ∀ᵐ τ ∂μ, ‖c‖ ≤ ‖K * ‖f τ‖‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (mul_nonneg hK (norm_nonneg _))]
    exact hbound τ hτ
  have hle1 : ENNReal.ofReal c * ENNReal.ofReal (b - a) ≤ eLpNorm (fun τ ↦ K * ‖f τ‖) 1 μ := by
    rw [← hconst]
    exact eLpNorm_mono_ae aestronglyMeasurable_const hae
  have hle2 : eLpNorm (fun τ ↦ K * ‖f τ‖) 1 μ = ENNReal.ofReal K * eLpNorm f 1 μ := by
    have hsmul : (fun τ ↦ K * ‖f τ‖) = K • (fun τ ↦ ‖f τ‖) := rfl
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal hK, eLpNorm_norm f]
    exact hf
  have hcomp : eLpNorm f 1 μ ≤ eLpNorm f p μ * ENNReal.ofReal (b - a) ^ (1 - 1 / p.toReal) := by
    have h1 : eLpNorm f 1 μ ≤ eLpNorm f p μ * μ univ ^ (1 - 1 / p.toReal) := by
      simpa only [ENNReal.toReal_one, div_one] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp1 hf
    rwa [hvol] at h1
  have hle3 : ENNReal.ofReal c * ENNReal.ofReal (b - a) ≤
      (ENNReal.ofReal K * ENNReal.ofReal B) * ENNReal.ofReal (b - a) ^ (1 - 1 / p.toReal) := by
    calc ENNReal.ofReal c * ENNReal.ofReal (b - a)
        ≤ ENNReal.ofReal K * eLpNorm f 1 μ := hle2 ▸ hle1
      _ ≤ ENNReal.ofReal K * (eLpNorm f p μ * ENNReal.ofReal (b - a) ^ (1 - 1 / p.toReal)) := by
          gcongr
      _ ≤ ENNReal.ofReal K *
            (ENNReal.ofReal B * ENNReal.ofReal (b - a) ^ (1 - 1 / p.toReal)) := by
          gcongr
      _ = (ENNReal.ofReal K * ENNReal.ofReal B) * ENNReal.ofReal (b - a) ^ (1 - 1 / p.toReal) := by
          ring
  have hba_pos_enn : 0 < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr hba_pos
  have hba0 : ENNReal.ofReal (b - a) ≠ 0 := hba_pos_enn.ne'
  have hbatop : ENNReal.ofReal (b - a) ≠ ∞ := ENNReal.ofReal_ne_top
  have hsplit : ENNReal.ofReal (b - a) =
      ENNReal.ofReal (b - a) ^ (1 / p.toReal) * ENNReal.ofReal (b - a) ^ (1 - 1 / p.toReal) := by
    rw [← ENNReal.rpow_add _ _ hba0 hbatop, add_sub_cancel, ENNReal.rpow_one]
  conv_lhs at hle3 => rw [hsplit, ← mul_assoc]
  have hr0 : ENNReal.ofReal (b - a) ^ (1 - 1 / p.toReal) ≠ 0 :=
    (ENNReal.rpow_pos hba_pos_enn hbatop).ne'
  have hrtop : ENNReal.ofReal (b - a) ^ (1 - 1 / p.toReal) ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ hbatop
    have hp1' : 1 ≤ p.toReal ∨ p = ∞ := by
      rcases eq_or_ne p ∞ with rfl | hptop
      · exact Or.inr rfl
      · exact Or.inl (by simpa using ENNReal.toReal_mono hptop hp1)
    rcases hp1' with hp1' | rfl
    · have hdiv : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp1' (zero_le_one.trans hp1')
      linarith
    · simp
  have hle4 : ENNReal.ofReal c * ENNReal.ofReal (b - a) ^ (1 / p.toReal) ≤
      ENNReal.ofReal K * ENNReal.ofReal B :=
    (ENNReal.mul_le_mul_iff_left hr0 hrtop).mp hle3
  have hrpow : ENNReal.ofReal (b - a) ^ (1 / p.toReal) =
      ENNReal.ofReal ((b - a) ^ (1 / p.toReal)) :=
    ENNReal.ofReal_rpow_of_pos hba_pos
  rw [hrpow, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hK] at hle4
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hB)).mp hle4

private lemma le_of_eLpNorm_restrict_Icc_unit_le {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {p : ℝ≥0∞} (hp1 : 1 ≤ p) {a : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc a (a + 1))))
    {c K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hbound : ∀ τ ∈ Icc a (a + 1), c ≤ K * ‖f τ‖)
    (hlp : eLpNorm f p (volume.restrict (Icc a (a + 1))) ≤ ENNReal.ofReal B) :
    c ≤ K * B := by
  have h := mul_rpow_le_of_eLpNorm_restrict_Icc_le hp1 hf (by linarith : a < a + 1) hK hB hbound hlp
  have hsub : (a + 1) - a = 1 := by ring
  rwa [hsub, Real.one_rpow, mul_one] at h

private lemma half_pow_floor_le_two_mul_exp (T Δ : ℝ) :
    (1 / 2 : ℝ) ^ Nat.floor (Δ / T) ≤ 2 * Real.exp (-(Real.log 2 / T) * Δ) := by
  set n : ℕ := Nat.floor (Δ / T)
  have hn_gt : Δ / T - 1 < n := by
    have hlt : Δ / T < (n : ℝ) + 1 := Nat.lt_floor_add_one (Δ / T)
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow_eq : (1 / 2 : ℝ) ^ n = Real.exp (-(n : ℝ) * Real.log 2) := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      one_div, inv_pow]
  have hexp_arg : -(n : ℝ) * Real.log 2 ≤ Real.log 2 - (Real.log 2 / T) * Δ := by
    have hmul : (Δ / T - 1) * Real.log 2 ≤ (n : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hn_gt.le hlog2.le
    calc -(n : ℝ) * Real.log 2
        = -((n : ℝ) * Real.log 2) := by ring
      _ ≤ -((Δ / T - 1) * Real.log 2) := neg_le_neg hmul
      _ = Real.log 2 - (Real.log 2 / T) * Δ := by ring
  calc (1 / 2 : ℝ) ^ n
      = Real.exp (-(n : ℝ) * Real.log 2) := hpow_eq
    _ ≤ Real.exp (Real.log 2 - (Real.log 2 / T) * Δ) := Real.exp_le_exp.mpr hexp_arg
    _ = Real.exp (Real.log 2) / Real.exp ((Real.log 2 / T) * Δ) := Real.exp_sub _ _
    _ = 2 * Real.exp (-(Real.log 2 / T) * Δ) := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), neg_mul, Real.exp_neg, div_eq_mul_inv]

section ProjAlg

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma sub_dichotomyProj_comp_self_apply {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {P₀ : X →L[ℝ] X} (hP₀_idem : P₀.comp P₀ = P₀)
    (s : ℝ) (v : X) :
    (ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s)
      ((ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s) v) =
      (ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s) v := by
  simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub,
    dichotomyProj_comp_self_apply hA hP₀_idem s v]
  abel

private lemma evolFamily_sub_dichotomyProj_apply {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) (P₀ : X →L[ℝ] X) (t s : ℝ) (v : X) :
    evolFamily A t s ((ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s) v) =
      (ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ t) (evolFamily A t s v) := by
  simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub,
    evolFamily_dichotomyProj_apply hA P₀ t s v]

end ProjAlg

end Helpers

/-! ### 2. Forward Datko–Pazy exponential decay on `range P(s)` -/

section ForwardDecay

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Forward Datko–Pazy exponential decay along the stable bundle `range P(s)`. -/
theorem exp_decay_stable_range [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hq1 : 1 ≤ q) {L C a : ℝ} (hHUS : IsHUSConstant A (fun _ _ ↦ 0) p q L)
    (hbg : HasBoundedGrowthWith A C a) {P₀ : X →L[ℝ] X}
    (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p) :
    ∃ D₁ lam₁ : ℝ, 0 < D₁ ∧ 0 < lam₁ ∧
      ∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
        ‖(evolFamily A t s).comp (dichotomyProj A P₀ s)‖ ≤ D₁ * Real.exp (-lam₁ * (t - s)) := by
  obtain ⟨M_s, hM_s_pos, hM_s⟩ :=
    exists_stable_range_eLpNorm_le hA hp1 hq1 hHUS hbg hP₀_idem hP₀_range
  obtain ⟨M_P, hM_P_pos, hMP⟩ :=
    exists_dichotomyProj_opNorm_le hA hp1 hq1 hHUS hbg hP₀_idem hP₀_range
  let K₁ : ℝ := C * Real.exp a * max 1 M_s
  have hK₁_pos : 0 < K₁ := by
    have hC := hbg.1
    have hexp := Real.exp_pos a
    have hmax : (0 : ℝ) < max 1 M_s := lt_of_lt_of_le zero_lt_one (le_max_left 1 M_s)
    positivity
  have hK₁ : ∀ s ≥ 0, ∀ t ≥ s, ∀ w ∈ LinearMap.range (dichotomyProj A P₀ s : X →ₗ[ℝ] X),
      ‖evolFamily A t s w‖ ≤ K₁ * ‖w‖ := by
    intro s hs t hst w hw
    by_cases ht1 : t ≤ s + 1
    · have h1 : ‖evolFamily A t s w‖ ≤ C * Real.exp a * ‖w‖ :=
        ((evolFamily A t s).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hbg.opNorm_le_unit hs ⟨hst, ht1⟩) (norm_nonneg w))
      have h2 : C * Real.exp a ≤ K₁ := by
        calc C * Real.exp a
            = C * Real.exp a * 1 := (mul_one _).symm
          _ ≤ C * Real.exp a * max 1 M_s :=
              mul_le_mul_of_nonneg_left (le_max_left 1 M_s)
                (mul_nonneg hbg.1.le (Real.exp_pos a).le)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg w))
    · push Not at ht1
      have hbound : ∀ τ ∈ Icc (t - 1) ((t - 1) + 1),
          ‖evolFamily A t s w‖ ≤ (C * Real.exp a) * ‖evolFamily A τ s w‖ := by
        intro τ hτ
        have hτ_le : τ ≤ t := by linarith [hτ.2]
        have hτ_nonneg : 0 ≤ τ := hs.trans (by linarith [hτ.1, ht1])
        have heq : evolFamily A t s w = evolFamily A t τ (evolFamily A τ s w) :=
          (evolFamily_comp_apply hA t τ s w).symm
        calc ‖evolFamily A t s w‖
            = ‖evolFamily A t τ (evolFamily A τ s w)‖ := by rw [heq]
          _ ≤ ‖evolFamily A t τ‖ * ‖evolFamily A τ s w‖ := (evolFamily A t τ).le_opNorm _
          _ ≤ (C * Real.exp a) * ‖evolFamily A τ s w‖ :=
              mul_le_mul_of_nonneg_right
                (hbg.opNorm_le_unit hτ_nonneg ⟨hτ_le, by linarith [hτ.1]⟩) (norm_nonneg _)
      have hsub : Icc (t - 1) ((t - 1) + 1) ⊆ Ici s :=
        fun _ hτ ↦ (by linarith [ht1] : s ≤ t - 1).trans hτ.1
      have hlp : eLpNorm (fun τ ↦ evolFamily A τ s w) p
          (volume.restrict (Icc (t - 1) ((t - 1) + 1))) ≤ ENNReal.ofReal (M_s * ‖w‖) :=
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (hM_s s hs w hw).2
      have hstep := le_of_eLpNorm_restrict_Icc_unit_le hp1
        (evolFamily_continuous_fst hA s w).aestronglyMeasurable
        (mul_nonneg hbg.1.le (Real.exp_pos a).le)
        (mul_nonneg hM_s_pos.le (norm_nonneg w)) hbound hlp
      have h2 : C * Real.exp a * M_s ≤ K₁ :=
        mul_le_mul_of_nonneg_left (le_max_right 1 M_s)
          (mul_nonneg hbg.1.le (Real.exp_pos a).le)
      calc ‖evolFamily A t s w‖
          ≤ (C * Real.exp a) * (M_s * ‖w‖) := hstep
        _ = (C * Real.exp a * M_s) * ‖w‖ := by ring
        _ ≤ K₁ * ‖w‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg w)
  have hpR1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hpR_pos : 0 < p.toReal := zero_lt_one.trans_le hpR1
  let T₁ : ℝ := max 1 ((2 * K₁ * M_s) ^ p.toReal)
  have hT₁_ge_one : 1 ≤ T₁ := le_max_left _ _
  have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le hT₁_ge_one
  have hstep₁ : ∀ s ≥ 0, ∀ t ≥ s + T₁,
      ∀ w ∈ LinearMap.range (dichotomyProj A P₀ s : X →ₗ[ℝ] X),
      ‖evolFamily A t s w‖ ≤ (1 / 2) * ‖w‖ := by
    intro s hs t hst w hw
    have hst_lt : s < t := by linarith
    have hbound : ∀ τ ∈ Icc s t, ‖evolFamily A t s w‖ ≤ K₁ * ‖evolFamily A τ s w‖ := by
      intro τ hτ
      have hτ_rng : evolFamily A τ s w ∈ LinearMap.range (dichotomyProj A P₀ τ : X →ₗ[ℝ] X) := by
        rcases hw with ⟨u, rfl⟩
        exact ⟨evolFamily A τ s u, (evolFamily_dichotomyProj_apply hA P₀ τ s u).symm⟩
      have heq : evolFamily A t s w = evolFamily A t τ (evolFamily A τ s w) :=
        (evolFamily_comp_apply hA t τ s w).symm
      rw [heq]
      exact hK₁ τ (hs.trans hτ.1) t hτ.2 _ hτ_rng
    have hsub : Icc s t ⊆ Ici s := fun _ hτ ↦ hτ.1
    have hlp : eLpNorm (fun τ ↦ evolFamily A τ s w) p (volume.restrict (Icc s t)) ≤
        ENNReal.ofReal (M_s * ‖w‖) :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (hM_s s hs w hw).2
    have hmul := mul_rpow_le_of_eLpNorm_restrict_Icc_le hp1
      (evolFamily_continuous_fst hA s w).aestronglyMeasurable hst_lt hK₁_pos.le
      (mul_nonneg hM_s_pos.le (norm_nonneg w)) hbound hlp
    have hbase_nn : 0 ≤ 2 * K₁ * M_s := by positivity
    have hts_ge : (2 * K₁ * M_s) ^ p.toReal ≤ t - s :=
      (le_max_right 1 _).trans (by linarith)
    have hrpow_ge : 2 * K₁ * M_s ≤ (t - s) ^ (1 / p.toReal) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hts_ge
        (one_div_nonneg.mpr hpR_pos.le)
      rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel hpR_pos.ne', Real.rpow_one] at h1
      exact h1
    have h2KM_pos : 0 < 2 * K₁ * M_s := by positivity
    have hle_prod : ‖evolFamily A t s w‖ * (2 * K₁ * M_s) ≤ K₁ * (M_s * ‖w‖) :=
      (mul_le_mul_of_nonneg_left hrpow_ge (norm_nonneg _)).trans hmul
    nlinarith
  have hiter : ∀ n : ℕ, ∀ s ≥ 0, ∀ t ≥ s + (n : ℝ) * T₁,
      ∀ w ∈ LinearMap.range (dichotomyProj A P₀ s : X →ₗ[ℝ] X),
      ‖evolFamily A t s w‖ ≤ (1 / 2 : ℝ) ^ n * K₁ * ‖w‖ := by
    intro n
    induction n with
    | zero =>
      intro s hs t hst w hw
      simp only [Nat.cast_zero, zero_mul, add_zero] at hst
      simpa only [pow_zero, one_mul] using hK₁ s hs t hst w hw
    | succ n ih =>
      intro s hs t hst w hw
      have hst' : s + T₁ + (n : ℝ) * T₁ ≤ t := by
        push_cast at hst
        linarith
      have hs1_nonneg : 0 ≤ s + T₁ := add_nonneg hs hT₁_pos.le
      have hw1_rng : evolFamily A (s + T₁) s w ∈
          LinearMap.range (dichotomyProj A P₀ (s + T₁) : X →ₗ[ℝ] X) := by
        rcases hw with ⟨u, rfl⟩
        exact ⟨evolFamily A (s + T₁) s u, (evolFamily_dichotomyProj_apply hA P₀ (s + T₁) s u).symm⟩
      have heq : evolFamily A t s w = evolFamily A t (s + T₁) (evolFamily A (s + T₁) s w) :=
        (evolFamily_comp_apply hA t (s + T₁) s w).symm
      rw [heq]
      have h1 := ih (s + T₁) hs1_nonneg t hst' (evolFamily A (s + T₁) s w) hw1_rng
      have h2 := hstep₁ s hs (s + T₁) le_rfl w hw
      calc ‖evolFamily A t (s + T₁) (evolFamily A (s + T₁) s w)‖
          ≤ (1 / 2 : ℝ) ^ n * K₁ * ‖evolFamily A (s + T₁) s w‖ := h1
        _ ≤ (1 / 2 : ℝ) ^ n * K₁ * ((1 / 2) * ‖w‖) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 / 2 : ℝ) ^ (n + 1) * K₁ * ‖w‖ := by
            rw [pow_succ]
            ring
  let D₁ : ℝ := 2 * K₁ * M_P
  let lam₁ : ℝ := Real.log 2 / T₁
  have hD₁_pos : 0 < D₁ := by positivity
  have hlam₁_pos : 0 < lam₁ := div_pos (Real.log_pos one_lt_two) hT₁_pos
  refine ⟨D₁, lam₁, hD₁_pos, hlam₁_pos, fun t _ s hs hst ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hD₁_pos.le (Real.exp_nonneg _)) fun v ↦ ?_
  let n : ℕ := Nat.floor ((t - s) / T₁)
  have hn_le : s + (n : ℝ) * T₁ ≤ t := by
    have hfl : (n : ℝ) ≤ (t - s) / T₁ := Nat.floor_le (div_nonneg (sub_nonneg.mpr hst) hT₁_pos.le)
    have hmul : (n : ℝ) * T₁ ≤ t - s := (le_div_iff₀ hT₁_pos).mp hfl
    linarith
  have hw_rng : dichotomyProj A P₀ s v ∈
      LinearMap.range (dichotomyProj A P₀ s : X →ₗ[ℝ] X) := ⟨v, rfl⟩
  have h1 := hiter n s hs t hn_le (dichotomyProj A P₀ s v) hw_rng
  have h2 := half_pow_floor_le_two_mul_exp T₁ (t - s)
  have h3 := hMP s hs v
  rw [ContinuousLinearMap.comp_apply]
  calc ‖evolFamily A t s (dichotomyProj A P₀ s v)‖
      ≤ (1 / 2 : ℝ) ^ n * K₁ * ‖dichotomyProj A P₀ s v‖ := h1
    _ ≤ (2 * Real.exp (-lam₁ * (t - s))) * K₁ * (M_P * ‖v‖) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h2 hK₁_pos.le) h3 (norm_nonneg _) ?_
        positivity
    _ = D₁ * Real.exp (-lam₁ * (t - s)) * ‖v‖ := by
        dsimp [D₁]
        ring

end ForwardDecay

/-! ### 3. Backward Datko–Pazy exponential decay on `ker P(s)` -/

section BackwardDecay

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Backward Datko–Pazy exponential decay along the unstable bundle `ker P(s)`. -/
theorem exp_decay_unstable_ker [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hq1 : 1 ≤ q) {L C a : ℝ} (hHUS : IsHUSConstant A (fun _ _ ↦ 0) p q L)
    (hbg : HasBoundedGrowthWith A C a) {P₀ : X →L[ℝ] X}
    (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p) :
    ∃ D₂ lam₂ : ℝ, 0 < D₂ ∧ 0 < lam₂ ∧
      ∀ t ≥ 0, ∀ s ≥ 0, t ≤ s →
        ‖(evolFamily A t s).comp (ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s)‖ ≤
          D₂ * Real.exp (-lam₂ * (s - t)) := by
  obtain ⟨M_u', hM_u'_pos, hM_u'⟩ :=
    exists_evolFamily_sub_dichotomyProj_eLpNorm_le hA hp1 hq1 hHUS hbg hP₀_idem hP₀_range
  obtain ⟨M₂, hM₂_pos, hM₂⟩ :=
    exists_evolFamily_opNorm_bound_Icc hA 2
  obtain ⟨M_P, hM_P_pos, hMP⟩ :=
    exists_dichotomyProj_opNorm_le hA hp1 hq1 hHUS hbg hP₀_idem hP₀_range
  let Q : ℝ → X →L[ℝ] X := fun s ↦ ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s
  let K₂ : ℝ := max (M₂ * max (1 + M_P) M_u') (C * Real.exp a * M_u')
  have hK₂_pos : 0 < K₂ := by
    have hC := hbg.1
    have hexp := Real.exp_pos a
    have h1 : 0 < C * Real.exp a * M_u' := by positivity
    exact h1.trans_le (le_max_right _ _)
  have hK₂ : ∀ t ≥ 0, ∀ s ≥ 0, t ≤ s → ∀ v : X,
      ‖evolFamily A t s (Q s v)‖ ≤ K₂ * ‖v‖ := by
    intro t ht s hs hts v
    by_cases ht1 : t ≤ 1
    · by_cases hs2 : s ≤ 2
      · have hQ_norm : ‖Q s v‖ ≤ (1 + M_P) * ‖v‖ := by
          dsimp [Q]
          simp only [sub_apply, ContinuousLinearMap.id_apply]
          calc ‖v - dichotomyProj A P₀ s v‖
              ≤ ‖v‖ + ‖dichotomyProj A P₀ s v‖ := norm_sub_le _ _
            _ ≤ ‖v‖ + M_P * ‖v‖ := add_le_add_right (hMP s hs v) _
            _ = (1 + M_P) * ‖v‖ := by ring
        have ht_mem : t ∈ Icc (0 : ℝ) 2 := ⟨ht, ht1.trans one_le_two⟩
        have hs_mem : s ∈ Icc (0 : ℝ) 2 := ⟨hs, hs2⟩
        have h1 : ‖evolFamily A t s (Q s v)‖ ≤ M₂ * ((1 + M_P) * ‖v‖) :=
          ((evolFamily A t s).le_opNorm _).trans
            (mul_le_mul (hM₂ t ht_mem s hs_mem) hQ_norm (norm_nonneg _) hM₂_pos.le)
        have h2 : M₂ * (1 + M_P) ≤ K₂ :=
          (mul_le_mul_of_nonneg_left (le_max_left (1 + M_P) M_u') hM₂_pos.le).trans
            (le_max_left _ _)
        calc ‖evolFamily A t s (Q s v)‖
            ≤ M₂ * ((1 + M_P) * ‖v‖) := h1
          _ = (M₂ * (1 + M_P)) * ‖v‖ := by ring
          _ ≤ K₂ * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
      · push Not at hs2
        have hbound : ∀ r ∈ Icc (1 : ℝ) (1 + 1),
            ‖evolFamily A t s (Q s v)‖ ≤ M₂ * ‖evolFamily A r s (Q s v)‖ := by
          intro r hr
          have hr_mem : r ∈ Icc (0 : ℝ) 2 := ⟨zero_le_one.trans hr.1, by linarith [hr.2]⟩
          have ht_mem : t ∈ Icc (0 : ℝ) 2 := ⟨ht, ht1.trans one_le_two⟩
          have heq : evolFamily A t s (Q s v) = evolFamily A t r (evolFamily A r s (Q s v)) :=
            (evolFamily_comp_apply hA t r s (Q s v)).symm
          calc ‖evolFamily A t s (Q s v)‖
              = ‖evolFamily A t r (evolFamily A r s (Q s v))‖ := by rw [heq]
            _ ≤ ‖evolFamily A t r‖ * ‖evolFamily A r s (Q s v)‖ := (evolFamily A t r).le_opNorm _
            _ ≤ M₂ * ‖evolFamily A r s (Q s v)‖ :=
                mul_le_mul_of_nonneg_right (hM₂ t ht_mem r hr_mem) (norm_nonneg _)
        have hsub : Icc (1 : ℝ) (1 + 1) ⊆ Icc 0 s :=
          fun _ hr ↦ ⟨zero_le_one.trans hr.1, by linarith [hr.2, hs2]⟩
        have hlp : eLpNorm (fun r ↦ evolFamily A r s (Q s v)) p
            (volume.restrict (Icc (1 : ℝ) (1 + 1))) ≤ ENNReal.ofReal (M_u' * ‖v‖) :=
          (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (hM_u' s hs v).2
        have hstep := le_of_eLpNorm_restrict_Icc_unit_le hp1
          (evolFamily_continuous_fst hA s (Q s v)).aestronglyMeasurable
          hM₂_pos.le (mul_nonneg hM_u'_pos.le (norm_nonneg v)) hbound hlp
        have h2 : M₂ * M_u' ≤ K₂ :=
          (mul_le_mul_of_nonneg_left (le_max_right (1 + M_P) M_u') hM₂_pos.le).trans
            (le_max_left _ _)
        calc ‖evolFamily A t s (Q s v)‖
            ≤ M₂ * (M_u' * ‖v‖) := hstep
          _ = (M₂ * M_u') * ‖v‖ := by ring
          _ ≤ K₂ * ‖v‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
    · push Not at ht1
      have hbound : ∀ r ∈ Icc (t - 1) ((t - 1) + 1),
          ‖evolFamily A t s (Q s v)‖ ≤ (C * Real.exp a) * ‖evolFamily A r s (Q s v)‖ := by
        intro r hr
        have hr_nonneg : 0 ≤ r := by linarith [ht1, hr.1]
        have hr_le_t : r ≤ t := by linarith [hr.2]
        have ht_le_r1 : t ≤ r + 1 := by linarith [hr.1]
        have heq : evolFamily A t s (Q s v) = evolFamily A t r (evolFamily A r s (Q s v)) :=
          (evolFamily_comp_apply hA t r s (Q s v)).symm
        calc ‖evolFamily A t s (Q s v)‖
            = ‖evolFamily A t r (evolFamily A r s (Q s v))‖ := by rw [heq]
          _ ≤ ‖evolFamily A t r‖ * ‖evolFamily A r s (Q s v)‖ := (evolFamily A t r).le_opNorm _
          _ ≤ (C * Real.exp a) * ‖evolFamily A r s (Q s v)‖ :=
              mul_le_mul_of_nonneg_right
                (hbg.opNorm_le_unit hr_nonneg ⟨hr_le_t, ht_le_r1⟩) (norm_nonneg _)
      have hsub : Icc (t - 1) ((t - 1) + 1) ⊆ Icc 0 s :=
        fun _ hr ↦ ⟨by linarith [ht1, hr.1], (by linarith [hr.2] : _ ≤ t).trans hts⟩
      have hlp : eLpNorm (fun r ↦ evolFamily A r s (Q s v)) p
          (volume.restrict (Icc (t - 1) ((t - 1) + 1))) ≤ ENNReal.ofReal (M_u' * ‖v‖) :=
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (hM_u' s hs v).2
      have hstep := le_of_eLpNorm_restrict_Icc_unit_le hp1
        (evolFamily_continuous_fst hA s (Q s v)).aestronglyMeasurable
        (mul_nonneg hbg.1.le (Real.exp_pos a).le)
        (mul_nonneg hM_u'_pos.le (norm_nonneg v)) hbound hlp
      calc ‖evolFamily A t s (Q s v)‖
          ≤ (C * Real.exp a) * (M_u' * ‖v‖) := hstep
        _ = (C * Real.exp a * M_u') * ‖v‖ := by ring
        _ ≤ K₂ * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)
  have hpR1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
  have hpR_pos : 0 < p.toReal := zero_lt_one.trans_le hpR1
  let T₂ : ℝ := max 1 ((2 * K₂ * M_u') ^ p.toReal)
  have hT₂_ge_one : 1 ≤ T₂ := le_max_left _ _
  have hT₂_pos : 0 < T₂ := zero_lt_one.trans_le hT₂_ge_one
  have hstep₂ : ∀ t ≥ 0, ∀ s ≥ t + T₂, ∀ v : X,
      ‖evolFamily A t s (Q s v)‖ ≤ (1 / 2) * ‖v‖ := by
    intro t ht s hts v
    have hts_lt : t < s := by linarith
    have hbound : ∀ r ∈ Icc t s,
        ‖evolFamily A t s (Q s v)‖ ≤ K₂ * ‖evolFamily A r s (Q s v)‖ := by
      intro r hr
      have heq : evolFamily A t s (Q s v) =
          evolFamily A t r (Q r (evolFamily A r s (Q s v))) := by
        have hQ_eq : Q r (evolFamily A r s (Q s v)) = evolFamily A r s (Q s v) := by
          rw [evolFamily_sub_dichotomyProj_apply hA P₀ r s v]
          exact sub_dichotomyProj_comp_self_apply hA hP₀_idem r (evolFamily A r s v)
        rw [hQ_eq, evolFamily_comp_apply hA t r s (Q s v)]
      rw [heq]
      exact hK₂ t ht r (ht.trans hr.1) hr.1 (evolFamily A r s (Q s v))
    have hsub : Icc t s ⊆ Icc 0 s := fun _ hr ↦ ⟨ht.trans hr.1, hr.2⟩
    have hlp : eLpNorm (fun r ↦ evolFamily A r s (Q s v)) p (volume.restrict (Icc t s)) ≤
        ENNReal.ofReal (M_u' * ‖v‖) :=
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans
        (hM_u' s (ht.trans hts_lt.le) v).2
    have hmul := mul_rpow_le_of_eLpNorm_restrict_Icc_le hp1
      (evolFamily_continuous_fst hA s (Q s v)).aestronglyMeasurable hts_lt hK₂_pos.le
      (mul_nonneg hM_u'_pos.le (norm_nonneg v)) hbound hlp
    have hbase_nn : 0 ≤ 2 * K₂ * M_u' := by positivity
    have hst_ge : (2 * K₂ * M_u') ^ p.toReal ≤ s - t :=
      (le_max_right 1 _).trans (by linarith)
    have hrpow_ge : 2 * K₂ * M_u' ≤ (s - t) ^ (1 / p.toReal) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hst_ge
        (one_div_nonneg.mpr hpR_pos.le)
      rw [← Real.rpow_mul hbase_nn, mul_one_div_cancel hpR_pos.ne', Real.rpow_one] at h1
      exact h1
    have h2KM_pos : 0 < 2 * K₂ * M_u' := by positivity
    have hle_prod : ‖evolFamily A t s (Q s v)‖ * (2 * K₂ * M_u') ≤ K₂ * (M_u' * ‖v‖) :=
      (mul_le_mul_of_nonneg_left hrpow_ge (norm_nonneg _)).trans hmul
    nlinarith
  have hiter : ∀ n : ℕ, ∀ t ≥ 0, ∀ s ≥ t + (n : ℝ) * T₂, ∀ v : X,
      ‖evolFamily A t s (Q s v)‖ ≤ (1 / 2 : ℝ) ^ n * K₂ * ‖v‖ := by
    intro n
    induction n with
    | zero =>
      intro t ht s hts v
      simp only [Nat.cast_zero, zero_mul, add_zero] at hts
      simpa only [pow_zero, one_mul] using hK₂ t ht s (ht.trans hts) hts v
    | succ n ih =>
      intro t ht s hts v
      let s' : ℝ := s - T₂
      have hs'_ge : t + (n : ℝ) * T₂ ≤ s' := by
        push_cast at hts
        dsimp [s']
        linarith
      have hs'_nonneg : 0 ≤ s' := ht.trans ((le_add_of_nonneg_right (by positivity)).trans hs'_ge)
      have hs_ge_s' : s' + T₂ ≤ s := by
        dsimp [s']
        linarith
      have heq : evolFamily A t s (Q s v) =
          evolFamily A t s' (Q s' (evolFamily A s' s (Q s v))) := by
        have hQ_eq : Q s' (evolFamily A s' s (Q s v)) = evolFamily A s' s (Q s v) := by
          rw [evolFamily_sub_dichotomyProj_apply hA P₀ s' s v]
          exact sub_dichotomyProj_comp_self_apply hA hP₀_idem s' (evolFamily A s' s v)
        rw [hQ_eq, evolFamily_comp_apply hA t s' s (Q s v)]
      rw [heq]
      have h1 := ih t ht s' hs'_ge (evolFamily A s' s (Q s v))
      have h2 := hstep₂ s' hs'_nonneg s hs_ge_s' v
      calc ‖evolFamily A t s' (Q s' (evolFamily A s' s (Q s v)))‖
          ≤ (1 / 2 : ℝ) ^ n * K₂ * ‖evolFamily A s' s (Q s v)‖ := h1
        _ ≤ (1 / 2 : ℝ) ^ n * K₂ * ((1 / 2) * ‖v‖) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 / 2 : ℝ) ^ (n + 1) * K₂ * ‖v‖ := by
            rw [pow_succ]
            ring
  let D₂ : ℝ := 2 * K₂
  let lam₂ : ℝ := Real.log 2 / T₂
  have hD₂_pos : 0 < D₂ := by positivity
  have hlam₂_pos : 0 < lam₂ := div_pos (Real.log_pos one_lt_two) hT₂_pos
  refine ⟨D₂, lam₂, hD₂_pos, hlam₂_pos, fun t ht s _ hts ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hD₂_pos.le (Real.exp_nonneg _)) fun v ↦ ?_
  let n : ℕ := Nat.floor ((s - t) / T₂)
  have hn_le : t + (n : ℝ) * T₂ ≤ s := by
    have hfl : (n : ℝ) ≤ (s - t) / T₂ := Nat.floor_le (div_nonneg (sub_nonneg.mpr hts) hT₂_pos.le)
    have hmul : (n : ℝ) * T₂ ≤ s - t := (le_div_iff₀ hT₂_pos).mp hfl
    linarith
  have h1 := hiter n t ht s hn_le v
  have h2 := half_pow_floor_le_two_mul_exp T₂ (s - t)
  rw [ContinuousLinearMap.comp_apply]
  calc ‖evolFamily A t s (Q s v)‖
      ≤ (1 / 2 : ℝ) ^ n * K₂ * ‖v‖ := h1
    _ ≤ (2 * Real.exp (-lam₂ * (s - t))) * K₂ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hK₂_pos.le) (norm_nonneg v)
    _ = D₂ * Real.exp (-lam₂ * (s - t)) * ‖v‖ := by
        dsimp [D₂]
        ring

end BackwardDecay

/-! ### 4. Converse theorem (`HasLinearExpDichotomy`) and `p < q` remark -/

section ConverseTheorem

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Under $(L^p, L^q)$ Hyers–Ulam stability (`1 ≤ p < ∞`, `1 ≤ q`), bounded growth, and a
continuous projection `P₀` onto `stableSubspace A p`, `x' = A(t) x` admits an exponential
dichotomy with the propagated projections `P(s) = T(s, 0) P₀ T(0, s)`. -/
theorem hasLinearExpDichotomyWith_dichotomyProj [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hq1 : 1 ≤ q) {L C a : ℝ} (hHUS : IsHUSConstant A (fun _ _ ↦ 0) p q L)
    (hbg : HasBoundedGrowthWith A C a) {P₀ : X →L[ℝ] X}
    (hP₀_idem : P₀.comp P₀ = P₀)
    (hP₀_range : LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p) :
    ∃ D lam : ℝ, HasLinearExpDichotomyWith A (dichotomyProj A P₀) D lam := by
  obtain ⟨D₁, lam₁, hD₁, hlam₁, hfwd⟩ :=
    exp_decay_stable_range hA hp1 hp_top hq1 hHUS hbg hP₀_idem hP₀_range
  obtain ⟨D₂, lam₂, hD₂, hlam₂, hbwd⟩ :=
    exp_decay_unstable_ker hA hp1 hp_top hq1 hHUS hbg hP₀_idem hP₀_range
  let D : ℝ := max D₁ D₂
  let lam : ℝ := min lam₁ lam₂
  have hD : 0 < D := lt_of_lt_of_le hD₁ (le_max_left D₁ D₂)
  have hlam : 0 < lam := lt_min hlam₁ hlam₂
  refine ⟨D, lam, ?_⟩
  rw [hasLinearExpDichotomyWith_iff]
  refine ⟨hD, hlam, fun t _ ↦ dichotomyProj_comp_self hA hP₀_idem t,
    fun t _ s _ ↦ evolFamily_comp_dichotomyProj hA P₀ t s, fun t ht s hs hst ↦ ?_,
    fun t ht s hs hts ↦ ?_⟩
  · have hexp : Real.exp (-lam₁ * (t - s)) ≤ Real.exp (-lam * (t - s)) := by
      refine Real.exp_le_exp.mpr ?_
      have hlam_le : lam ≤ lam₁ := min_le_left lam₁ lam₂
      nlinarith [sub_nonneg.mpr hst]
    calc ‖(evolFamily A t s).comp (dichotomyProj A P₀ s)‖
        ≤ D₁ * Real.exp (-lam₁ * (t - s)) := hfwd t ht s hs hst
      _ ≤ D * Real.exp (-lam * (t - s)) :=
          mul_le_mul (le_max_left D₁ D₂) hexp (Real.exp_nonneg _) hD.le
  · have hexp : Real.exp (-lam₂ * (s - t)) ≤ Real.exp (-lam * (s - t)) := by
      refine Real.exp_le_exp.mpr ?_
      have hlam_le : lam ≤ lam₂ := min_le_right lam₁ lam₂
      nlinarith [sub_nonneg.mpr hts]
    calc ‖(evolFamily A t s).comp (ContinuousLinearMap.id ℝ X - dichotomyProj A P₀ s)‖
        ≤ D₂ * Real.exp (-lam₂ * (s - t)) := hbwd t ht s hs hts
      _ ≤ D * Real.exp (-lam * (s - t)) :=
          mul_le_mul (le_max_right D₁ D₂) hexp (Real.exp_nonneg _) hD.le

/-- Converse theorem: if `x' = A(t) x` has $(L^p, L^q)$ Hyers–Ulam stability for
`1 ≤ p < ∞` and `1 ≤ q ≤ ∞`, has bounded growth, and its `L^p([0, ∞))` stable subspace is
complemented by a continuous projection `P₀`, then `x' = A(t) x` admits an exponential dichotomy
on `[0, ∞)`. -/
theorem converse_expDichotomy [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    (hq1 : 1 ≤ q)
    (hHUS : HasLpqHyersUlamStability A (fun _ _ ↦ 0) p q)
    (hbg : HasBoundedGrowth A)
    (hproj : ∃ P₀ : X →L[ℝ] X, P₀.comp P₀ = P₀ ∧
      LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p) :
    HasLinearExpDichotomy A := by
  rw [hasLpqHyersUlamStability_iff] at hHUS
  rw [hasBoundedGrowth_iff] at hbg
  obtain ⟨L, hL⟩ := hHUS
  obtain ⟨C, a, hCa⟩ := hbg
  obtain ⟨P₀, hP₀_idem, hP₀_range⟩ := hproj
  obtain ⟨D, lam, hdich⟩ :=
    hasLinearExpDichotomyWith_dichotomyProj hA hp1 hp_top hq1 hL hCa hP₀_idem hP₀_range
  rw [hasLinearExpDichotomy_iff]
  exact ⟨dichotomyProj A P₀, D, lam, hdich⟩

/-- The converse theorem does not require `p ≥ q`: it holds whenever `1 ≤ p < q ≤ ∞`. -/
theorem converse_allows_p_lt_q [CompleteSpace X] {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hpq : p < q)
    (hHUS : HasLpqHyersUlamStability A (fun _ _ ↦ 0) p q)
    (hbg : HasBoundedGrowth A)
    (hproj : ∃ P₀ : X →L[ℝ] X, P₀.comp P₀ = P₀ ∧
      LinearMap.range (P₀ : X →ₗ[ℝ] X) = stableSubspace A p) :
    HasLinearExpDichotomy A :=
  converse_expDichotomy hA hp1 hpq.ne_top (hp1.trans hpq.le) hHUS hbg hproj

end ConverseTheorem

end Papers.arxiv_2409_14108
