/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuanghua Liu, Bryan Kian Hsiang Low,
   "Decentralized Sum-of-Nonconvex Optimization", arXiv:2402.02356v1,
   https://arxiv.org/abs/2402.02356v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02356.KatyushaXOuter

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Outer-Loop Single-Epoch Recurrences for PMGT-KatyushaX (`arXiv:2402.02356v1`)

Proves the coupled primal/mirror-descent single-epoch inequalities and the repaired outer-loop
recurrences (`katyushaX_out_recursive_form`, `katyushaX_outer_recur`, and
`katyushaX_lyapunov_step_le`) under `epochMeasure m b n p`.

## Main declarations

* `linearCouple_dist_sq_le`, `xMeanDist_sq_le`, `xMeanDisp_sq_le`: bounds on
  `‖x̄^{k+1} - x*‖²` and `‖x̄^{k+1} - x̄^k‖²`.
* `katyushaX_inner_step_integrable`, `katyushaX_raw_step_le`: one-step `epochMeasure`
  integrability (including `‖u - q̄^{k+1}‖²`) and coupled primal/mirror-descent Lyapunov step.
* `katyushaX_out_recursive_form`, `katyushaX_outer_recur`, `katyushaX_lyapunov_step_le`:
  single-step outer recurrences (`appendix.tex:885-1010`), absorbing all consensus errors into
  `(1 / 4) * innerJ P b η * kxZOut`.

## Source correspondence

* `appendix.tex:885-955`: `katyushaX_out_recursive_form`.
* `appendix.tex:958-1010`: `katyushaX_outer_recur`,
  `katyushaX_lyapunov_step_le`.

## Formalization Notes

* `appendix.tex:890`: source writes `(1 - τ_k)` inside the `48 ρ² ... / σ` multiplier on
  `F(ȳ^k) - F(x*)` whereas `appendix.tex:943` has `(1 - τ_k)²`; both agree up to `1 - τ_k ≤ 1`.
* `appendix.tex:994-1000`: source drops a factor of `10` in the intermediate `J * b` consensus
  bound; under `40 * ρ² ≤ 1` and `128 * ρ² * η² * P.ℓ₂² ≤ 1`, `katyushaX_outer_recur` absorbs all
  four consensus errors directly into `(1 / 4) * innerJ P b η * kxZOut η st` (which also satisfies
  `≤ 10 * innerJ P b η * b * kxZOut η st`).
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section KatyushaXStepRecurrences

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

private lemma measurableSingletonClass_epochSample (m b n : ℕ) :
    MeasurableSingletonClass (EpochSample m b n) :=
  ⟨fun ⟨t, ξ⟩ ↦ by
    change MeasurableSet[⨅ a, MeasurableSpace.map (Sigma.mk a) inferInstance] _
    rw [MeasurableSpace.measurableSet_iInf]
    intro s
    change MeasurableSet (Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (EpochSample m b n)))
    by_cases h : s = t
    · subst h
      rw [show Sigma.mk s ⁻¹' ({⟨s, ξ⟩} : Set (EpochSample m b n)) = {ξ} by ext; simp]
      exact measurableSet_singleton ξ
    · rw [show Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (EpochSample m b n)) = ∅ by ext; simp [h]]
      exact MeasurableSet.empty⟩

private lemma aesm_of_countable {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) (φ : α → ℝ) : AEStronglyMeasurable φ μ :=
  Measurable.aestronglyMeasurable fun _ _ ↦ (Set.to_countable _).measurableSet

private lemma norm_add_two_sq {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith only [this, sq_nonneg (‖a‖ - ‖b‖)]

private lemma dist_sq_le_compObj_sub (P : ProblemSpec H m n) {xStar : H}
    (hxStar : IsMinOn (compObj P) univ xStar) (y : H) :
    ‖y - xStar‖ ^ 2 ≤ (2 / totalStrong P) * (compObj P y - compObj P xStar) := by
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have hs := (compObj_strongConvex P).half_mul_norm_sub_sq_le_of_isMin hxStar y
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 / totalStrong P)
  rwa [← mul_assoc, div_mul_div_comm, mul_comm 2 (totalStrong P),
    div_self (by positivity), one_mul] at hm

/-- Linear-coupling distance bound `‖τ q + (1 - τ) y - x*‖²` in terms of `‖q - x*‖²` and
`F(y) - F(x*)`. -/
theorem linearCouple_dist_sq_le (P : ProblemSpec H m n) (τ : ℝ) (q y : H) {xStar : H}
    (hxStar : IsMinOn (compObj P) univ xStar) :
    ‖τ • q + (1 - τ) • y - xStar‖ ^ 2 ≤
      2 * τ ^ 2 * ‖q - xStar‖ ^ 2 +
        4 * (1 - τ) ^ 2 / totalStrong P * (compObj P y - compObj P xStar) := by
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have hsub : τ • q + (1 - τ) • y - xStar = τ • (q - xStar) + (1 - τ) • (y - xStar) := by
    rw [smul_sub, smul_sub]
    have h1 : xStar = τ • xStar + (1 - τ) • xStar := by
      rw [← add_smul, add_sub_cancel, one_smul]
    conv_lhs => rhs; rw [h1]
    abel
  have h2 := norm_add_two_sq (τ • (q - xStar)) ((1 - τ) • (y - xStar))
  rw [← hsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs] at h2
  have hy := mul_le_mul_of_nonneg_left (dist_sq_le_compObj_sub P hxStar y)
    (by positivity : 0 ≤ 2 * (1 - τ) ^ 2)
  linarith only [h2, hy, show 2 * (1 - τ) ^ 2 * ((2 / totalStrong P) *
      (compObj P y - compObj P xStar)) =
    4 * (1 - τ) ^ 2 / totalStrong P * (compObj P y - compObj P xStar) by ring]

/-- Squared distance of `x̄^{k+1}` to `x*` (`appendix.tex:876-878`). -/
theorem xMeanDist_sq_le (P : ProblemSpec H m n) (τ : ℝ) (M : ℕ) (st : KatyushaXState H m)
    {xStar : H} (hxStar : IsMinOn (compObj P) univ xStar) :
    ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M st) - xStar‖ ^ 2 ≤
      2 * τ ^ 2 * ‖TauCeti.finiteMean ℝ st.qCurr - xStar‖ ^ 2 +
        4 * (1 - τ) ^ 2 / totalStrong P *
          (compObj P (TauCeti.finiteMean ℝ st.yCurr) - compObj P xStar) := by
  rw [finiteMean_katyushaXXNext]
  exact linearCouple_dist_sq_le P τ (TauCeti.finiteMean ℝ st.qCurr)
    (TauCeti.finiteMean ℝ st.yCurr) hxStar

/-- Squared outer mean displacement `‖x̄^{k+1} - x̄^k‖²` bound using `KatyushaXMeanInvariant`. -/
theorem xMeanDisp_sq_le (P : ProblemSpec H m n) (τ : ℝ) (M : ℕ) (st : KatyushaXState H m)
    (hxMean : TauCeti.finiteMean ℝ st.xCurr =
      τ • TauCeti.finiteMean ℝ st.qPrev + (1 - τ) • TauCeti.finiteMean ℝ st.yPrev)
    {xStar : H} (hxStar : IsMinOn (compObj P) univ xStar) :
    let xBarNext := TauCeti.finiteMean ℝ (katyushaXXNext P τ M st)
    let xBar := TauCeti.finiteMean ℝ st.xCurr
    ‖xBarNext - xBar‖ ^ 2 ≤
      4 * τ ^ 2 * ‖TauCeti.finiteMean ℝ st.qCurr - xStar‖ ^ 2 +
        8 * (1 - τ) ^ 2 / totalStrong P *
          (compObj P (TauCeti.finiteMean ℝ st.yCurr) - compObj P xStar) +
        4 * τ ^ 2 * ‖TauCeti.finiteMean ℝ st.qPrev - xStar‖ ^ 2 +
        8 * (1 - τ) ^ 2 / totalStrong P *
          (compObj P (TauCeti.finiteMean ℝ st.yPrev) - compObj P xStar) := by
  intro xBarNext xBar
  have h1 := xMeanDist_sq_le P τ M st hxStar
  have h2 : ‖xBar - xStar‖ ^ 2 ≤
      2 * τ ^ 2 * ‖TauCeti.finiteMean ℝ st.qPrev - xStar‖ ^ 2 +
        4 * (1 - τ) ^ 2 / totalStrong P *
          (compObj P (TauCeti.finiteMean ℝ st.yPrev) - compObj P xStar) := by
    dsimp only [xBar]
    rw [hxMean]
    exact linearCouple_dist_sq_le P τ (TauCeti.finiteMean ℝ st.qPrev)
      (TauCeti.finiteMean ℝ st.yPrev) hxStar
  have hsplit : ‖xBarNext - xBar‖ ^ 2 ≤ 2 * ‖xBarNext - xStar‖ ^ 2 + 2 * ‖xBar - xStar‖ ^ 2 := by
    rw [show xBarNext - xBar = (xBarNext - xStar) + (xStar - xBar) by abel]
    simpa only [norm_sub_rev xStar xBar] using norm_add_two_sq (xBarNext - xStar) (xStar - xBar)
  have halg : 2 * (2 * τ ^ 2 * ‖TauCeti.finiteMean ℝ st.qCurr - xStar‖ ^ 2 +
        4 * (1 - τ) ^ 2 / totalStrong P *
          (compObj P (TauCeti.finiteMean ℝ st.yCurr) - compObj P xStar)) +
      2 * (2 * τ ^ 2 * ‖TauCeti.finiteMean ℝ st.qPrev - xStar‖ ^ 2 +
        4 * (1 - τ) ^ 2 / totalStrong P *
          (compObj P (TauCeti.finiteMean ℝ st.yPrev) - compObj P xStar)) =
      4 * τ ^ 2 * ‖TauCeti.finiteMean ℝ st.qCurr - xStar‖ ^ 2 +
        8 * (1 - τ) ^ 2 / totalStrong P *
          (compObj P (TauCeti.finiteMean ℝ st.yCurr) - compObj P xStar) +
        4 * τ ^ 2 * ‖TauCeti.finiteMean ℝ st.qPrev - xStar‖ ^ 2 +
        8 * (1 - τ) ^ 2 / totalStrong P *
          (compObj P (TauCeti.finiteMean ℝ st.yPrev) - compObj P xStar) := by ring
  dsimp only [xBarNext, xBar] at hsplit h2 ⊢
  linarith only [hsplit, h1, h2, halg]

/-- Single-epoch `epochMeasure` integrability for all quantities in the outer step, including
`‖u - q̄^{k+1}(e)‖²`. -/
theorem katyushaX_inner_step_integrable [CompleteSpace H] (P : ProblemSpec H m n) {η α : ℝ}
    (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (hα : 0 < α) (τ : ℝ) (M : ℕ) {b t₀ : ℕ}
    (hb : 0 < b) (ht₀ : 1 ≤ t₀) {p : unitInterval} (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (st : KatyushaXState H m)
    (hs : TauCeti.finiteMean ℝ st.sHat = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.xCurr i))
    (u : H) :
    let stNext := katyushaXStep P η hη.le τ α M b t₀ st
    let xBarNext := TauCeti.finiteMean ℝ (katyushaXXNext P τ M st)
    Integrable (fun e ↦ compObj P (TauCeti.finiteMean ℝ (stNext e).yCurr) - compObj P u)
        (epochMeasure m b n p) ∧
      Integrable (fun e ↦ ‖u - TauCeti.finiteMean ℝ (stNext e).yCurr‖ ^ 2)
        (epochMeasure m b n p) ∧
      Integrable (fun e ↦ ‖TauCeti.finiteMean ℝ (stNext e).yCurr - xBarNext‖ ^ 2)
        (epochMeasure m b n p) ∧
      Integrable (fun e ↦ ⟪xBarNext - u, xBarNext - TauCeti.finiteMean ℝ (stNext e).yCurr⟫)
        (epochMeasure m b n p) ∧
      Integrable (fun e ↦ ‖u - TauCeti.finiteMean ℝ (stNext e).qCurr‖ ^ 2)
        (epochMeasure m b n p) := by
  intro stNext xBarNext
  have := isProbabilityMeasure_epochMeasure m b P.hn p
  have := measurableSingletonClass_epochSample m b n
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hp_pos : 0 < (p : ℝ) := by rw [hp_eq]; positivity
  have hp : p ≠ 0 := fun h ↦ hp_pos.ne' (by simp [h])
  have hp_bound' : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ) := by
    rw [hp_eq]
    have hm := mul_le_mul_of_nonneg_right hp_bound (inv_nonneg.mpr ht₀_pos.le)
    refine (hm.trans_eq' ?_).trans_eq (by ring)
    field_simp [ht₀_pos.ne']
  set xNext := katyushaXXNext P τ M st
  set sNext := katyushaXSHatNext P τ M st
  have hint := lemma_inner_integrable P hη hηL M hb xNext sNext sNext rfl
    (finiteMean_katyushaXSHatNext P τ M st hs) hp hp_bound' hρ hJρ u
  have hy_eq : (fun e : EpochSample m b n ↦ TauCeti.finiteMean ℝ (stNext e).yCurr) =
      innerWMean P η hη.le M b xNext sNext sNext := funext fun e ↦ by
    rw [katyushaXStep_yCurr, innerWMean_def]
  rw [← hy_eq] at hint
  refine ⟨hint.1, hint.2.1, hint.2.2.1, hint.2.2.2.2, ?_⟩
  set Dq : ℝ := α⁻¹ + totalStrong P / 4
  have hDq_pos : 0 < Dq := by dsimp [Dq]; positivity
  set c₂ : ℝ := ((t₀ : ℝ) * η)⁻¹ + totalStrong P / 4
  set c₃ : ℝ := ((t₀ : ℝ) * η)⁻¹
  set qBar := TauCeti.finiteMean ℝ st.qCurr
  set c₀ : H := u - Dq⁻¹ • (α⁻¹ • qBar + c₂ • u - c₃ • xBarNext)
  set C_q : ℝ := Dq⁻¹ * c₂
  have hpt : ∀ e : EpochSample m b n,
      ‖u - TauCeti.finiteMean ℝ (stNext e).qCurr‖ ^ 2 ≤
        2 * ‖c₀‖ ^ 2 + 2 * C_q ^ 2 * ‖u - TauCeti.finiteMean ℝ (stNext e).yCurr‖ ^ 2 :=
    fun e ↦ by
      have hq_mean : TauCeti.finiteMean ℝ (stNext e).qCurr =
          Dq⁻¹ • (α⁻¹ • qBar + c₂ • TauCeti.finiteMean ℝ (stNext e).yCurr - c₃ • xBarNext) := by
        dsimp only [stNext]
        rw [katyushaXStep_qCurr, ← katyushaXStep_yCurr P η hη.le τ α M b t₀ st e]
        exact finiteMean_katyushaXQNext P η α M t₀ st.qCurr xNext _
      have hsplit : u - TauCeti.finiteMean ℝ (stNext e).qCurr =
          c₀ + (-C_q) • (TauCeti.finiteMean ℝ (stNext e).yCurr - u) := by
        rw [hq_mean]
        dsimp only [c₀, C_q]
        simp only [neg_smul, smul_add, smul_sub, smul_smul]
        abel
      have h2 := norm_add_two_sq c₀ ((-C_q) • (TauCeti.finiteMean ℝ (stNext e).yCurr - u))
      rw [← hsplit, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq,
        norm_sub_rev (TauCeti.finiteMean ℝ (stNext e).yCurr) u] at h2
      linarith only [h2]
  have hdom : Integrable (fun e ↦ 2 * ‖c₀‖ ^ 2 +
      2 * C_q ^ 2 * ‖u - TauCeti.finiteMean ℝ (stNext e).yCurr‖ ^ 2) (epochMeasure m b n p) :=
    (integrable_const _).add (hint.2.1.const_mul _)
  refine hdom.mono' (aesm_of_countable _ _) (ae_of_all _ fun e ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hpt e

/-- Coupled primal / mirror-descent one-step bound under `epochMeasure` before expanding `kxZOut`
or fixing `α`. -/
theorem katyushaX_raw_step_le [CompleteSpace H] (P : ProblemSpec H m n) {η α : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (hα : 0 < α) {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1)
    (M : ℕ) {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀) {p : unitInterval}
    (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (st : KatyushaXState H m)
    (hs : TauCeti.finiteMean ℝ st.sHat = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.xCurr i))
    {xStar : H} :
    let stNext := katyushaXStep P η hη.le τ α M b t₀ st
    let xNext := katyushaXXNext P τ M st
    let sNext := katyushaXSHatNext P τ M st
    let xBarNext := TauCeti.finiteMean ℝ xNext
    let yBar := TauCeti.finiteMean ℝ st.yCurr
    let qBar := TauCeti.finiteMean ℝ st.qCurr
    let yBarNext := fun e ↦ TauCeti.finiteMean ℝ (stNext e).yCurr
    let qBarNext := fun e ↦ TauCeti.finiteMean ℝ (stNext e).qCurr
    let xConsNext := ‖xNext - WithLp.toLp 2 (fun _ : Fin m ↦ xBarNext)‖ ^ 2
    let sConsNext := ‖sNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sNext)‖ ^ 2
    (α / τ) * ∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p +
        ((1 + totalStrong P * α / 4) / 2) *
          ∫ e, ‖xStar - qBarNext e‖ ^ 2 ∂epochMeasure m b n p ≤
      (α * (1 - τ) / τ) * (compObj P yBar - compObj P xStar) + (1 / 2 : ℝ) * ‖xStar - qBar‖ ^ 2 +
        (α ^ 2 / 2 - α * η * (t₀ : ℝ) / (4 * τ)) *
          ∫ e, ‖((t₀ : ℝ) * η)⁻¹ • (xBarNext - yBarNext e)‖ ^ 2 ∂epochMeasure m b n p +
        (α / τ) * (2 * innerJ P b η * xConsNext + innerJ P b η * η ^ 2 * sConsNext) := by
  intro stNext xNext sNext xBarNext yBar qBar yBarNext qBarNext xConsNext sConsNext
  have := isProbabilityMeasure_epochMeasure m b P.hn p
  have := measurableSingletonClass_epochSample m b n
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have h1τ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ_le
  have hατ_pos : 0 < α / τ := div_pos hα hτ_pos
  have hint_star := katyushaX_inner_step_integrable P hη hηL hα τ M hb ht₀ hp_eq hp_bound
    hρ hJρ st hs xStar
  have hint_y := katyushaX_inner_step_integrable P hη hηL hα τ M hb ht₀ hp_eq hp_bound
    hρ hJρ st hs yBar
  have hmean_mu : TauCeti.finiteMean ℝ sNext = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (xNext i) :=
    finiteMean_katyushaXSHatNext P τ M st hs
  have hlem_star := lemma_inner P hη hηL M hb ht₀ hp_eq hp_bound hρ hJρ xNext sNext sNext
    rfl hmean_mu xStar
  have hlem_y := lemma_inner P hη hηL M hb ht₀ hp_eq hp_bound hρ hJρ xNext sNext sNext
    rfl hmean_mu yBar
  have hy_eq : innerWMean P η hη.le M b xNext sNext sNext = yBarNext := funext fun e ↦ by
    dsimp only [yBarNext, stNext, xNext, sNext]
    rw [innerWMean_def, katyushaXStep_yCurr]
  rw [hy_eq] at hlem_star hlem_y
  dsimp only at hlem_star hlem_y hint_star hint_y
  have hdiff_F : ∫ e, (compObj P (yBarNext e) - compObj P yBar) ∂epochMeasure m b n p =
      (∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p) -
        (compObj P yBar - compObj P xStar) := by
    have heq : (fun e ↦ compObj P (yBarNext e) - compObj P yBar) =
        fun e ↦ (compObj P (yBarNext e) - compObj P xStar) - (compObj P yBar - compObj P xStar) :=
      funext fun e ↦ by ring
    rw [heq, integral_sub hint_star.1 (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hx_mean : xBarNext = τ • qBar + (1 - τ) • yBar := finiteMean_katyushaXXNext P τ M st
  have hinner_comb : τ * (∫ e, ⟪xBarNext - xStar, xBarNext - yBarNext e⟫ ∂epochMeasure m b n p) +
        (1 - τ) * (∫ e, ⟪xBarNext - yBar, xBarNext - yBarNext e⟫ ∂epochMeasure m b n p) =
      τ * ∫ e, ⟪qBar - xStar, xBarNext - yBarNext e⟫ ∂epochMeasure m b n p := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_star.2.2.2.1.const_mul _) (hint_y.2.2.2.1.const_mul _),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun e ↦ ?_)
    have hvec : τ • (xBarNext - xStar) + (1 - τ) • (xBarNext - yBar) = τ • (qBar - xStar) := by
      rw [hx_mean]
      module
    calc τ * ⟪xBarNext - xStar, xBarNext - yBarNext e⟫ +
          (1 - τ) * ⟪xBarNext - yBar, xBarNext - yBarNext e⟫
        = ⟪τ • (xBarNext - xStar) + (1 - τ) • (xBarNext - yBar), xBarNext - yBarNext e⟫ := by
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      _ = ⟪τ • (qBar - xStar), xBarNext - yBarNext e⟫ := by rw [hvec]
      _ = τ * ⟪qBar - xStar, xBarNext - yBarNext e⟫ := real_inner_smul_left _ _ _
  have hdrop_y : 0 ≤ (1 - τ) * ((totalStrong P / 8) *
      ∫ e, ‖yBar - yBarNext e‖ ^ 2 ∂epochMeasure m b n p) :=
    mul_nonneg h1τ (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hcomb1 := add_le_add (mul_le_mul_of_nonneg_left hlem_star hτ_pos.le)
    (mul_le_mul_of_nonneg_left hlem_y h1τ)
  rw [hdiff_F] at hcomb1
  have hcomb2 : ∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p -
        (1 - τ) * (compObj P yBar - compObj P xStar) ≤
      -((4 * η * (t₀ : ℝ))⁻¹) * ∫ e, ‖yBarNext e - xBarNext‖ ^ 2 ∂epochMeasure m b n p +
        τ * (∫ e, ⟪qBar - xStar, ((t₀ : ℝ) * η)⁻¹ • (xBarNext - yBarNext e)⟫
            ∂epochMeasure m b n p -
          (totalStrong P / 8) * ∫ e, ‖xStar - yBarNext e‖ ^ 2 ∂epochMeasure m b n p) +
        2 * innerJ P b η * xConsNext + innerJ P b η * η ^ 2 * sConsNext := by
    have hsm : ∫ e, ⟪qBar - xStar, ((t₀ : ℝ) * η)⁻¹ • (xBarNext - yBarNext e)⟫
          ∂epochMeasure m b n p =
        ((t₀ : ℝ) * η)⁻¹ * ∫ e, ⟪qBar - xStar, xBarNext - yBarNext e⟫ ∂epochMeasure m b n p := by
      simp_rw [real_inner_smul_right]
      exact integral_const_mul _ _
    rw [hsm]
    have hlhs : τ * (∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p) +
          (1 - τ) * ((∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p) -
            (compObj P yBar - compObj P xStar)) =
        ∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p -
          (1 - τ) * (compObj P yBar - compObj P xStar) := by ring
    have hrhs1 : τ * (((t₀ : ℝ) * η)⁻¹ *
            ∫ e, ⟪xBarNext - xStar, xBarNext - yBarNext e⟫ ∂epochMeasure m b n p) +
          (1 - τ) * (((t₀ : ℝ) * η)⁻¹ *
            ∫ e, ⟪xBarNext - yBar, xBarNext - yBarNext e⟫ ∂epochMeasure m b n p) =
        τ * (((t₀ : ℝ) * η)⁻¹ *
          ∫ e, ⟪qBar - xStar, xBarNext - yBarNext e⟫ ∂epochMeasure m b n p) := by
      calc τ * (((t₀ : ℝ) * η)⁻¹ *
              ∫ e, ⟪xBarNext - xStar, xBarNext - yBarNext e⟫ ∂epochMeasure m b n p) +
            (1 - τ) * (((t₀ : ℝ) * η)⁻¹ *
              ∫ e, ⟪xBarNext - yBar, xBarNext - yBarNext e⟫ ∂epochMeasure m b n p)
          = ((t₀ : ℝ) * η)⁻¹ *
              (τ * ∫ e, ⟪xBarNext - xStar, xBarNext - yBarNext e⟫ ∂epochMeasure m b n p +
                (1 - τ) * ∫ e, ⟪xBarNext - yBar, xBarNext - yBarNext e⟫
                  ∂epochMeasure m b n p) := by ring
        _ = ((t₀ : ℝ) * η)⁻¹ * (τ * ∫ e, ⟪qBar - xStar, xBarNext - yBarNext e⟫
              ∂epochMeasure m b n p) := by rw [hinner_comb]
        _ = τ * (((t₀ : ℝ) * η)⁻¹ * ∫ e, ⟪qBar - xStar, xBarNext - yBarNext e⟫
              ∂epochMeasure m b n p) := by ring
    linarith only [hcomb1, hdrop_y, hlhs, hrhs1,
      show τ * (-((4 * η * (t₀ : ℝ))⁻¹) * ∫ e, ‖yBarNext e - xBarNext‖ ^ 2 ∂epochMeasure m b n p +
          ((t₀ : ℝ) * η)⁻¹ * ∫ e, ⟪xBarNext - xStar, xBarNext - yBarNext e⟫
            ∂epochMeasure m b n p -
          (totalStrong P / 8) * ∫ e, ‖xStar - yBarNext e‖ ^ 2 ∂epochMeasure m b n p +
          2 * innerJ P b η * xConsNext + innerJ P b η * η ^ 2 * sConsNext) +
        (1 - τ) * (-((4 * η * (t₀ : ℝ))⁻¹) *
            ∫ e, ‖yBarNext e - xBarNext‖ ^ 2 ∂epochMeasure m b n p +
          ((t₀ : ℝ) * η)⁻¹ * ∫ e, ⟪xBarNext - yBar, xBarNext - yBarNext e⟫ ∂epochMeasure m b n p -
          (totalStrong P / 8) * ∫ e, ‖yBar - yBarNext e‖ ^ 2 ∂epochMeasure m b n p +
          2 * innerJ P b η * xConsNext + innerJ P b η * η ^ 2 * sConsNext) =
        -((4 * η * (t₀ : ℝ))⁻¹) * ∫ e, ‖yBarNext e - xBarNext‖ ^ 2 ∂epochMeasure m b n p +
          (τ * (((t₀ : ℝ) * η)⁻¹ * ∫ e, ⟪xBarNext - xStar, xBarNext - yBarNext e⟫
              ∂epochMeasure m b n p) +
            (1 - τ) * (((t₀ : ℝ) * η)⁻¹ * ∫ e, ⟪xBarNext - yBar, xBarNext - yBarNext e⟫
              ∂epochMeasure m b n p)) -
          τ * ((totalStrong P / 8) * ∫ e, ‖xStar - yBarNext e‖ ^ 2 ∂epochMeasure m b n p) -
          (1 - τ) * ((totalStrong P / 8) * ∫ e, ‖yBar - yBarNext e‖ ^ 2 ∂epochMeasure m b n p) +
          (2 * innerJ P b η * xConsNext + innerJ P b η * η ^ 2 * sConsNext) by ring]
  set GBar : EpochSample m b n → H := fun e ↦ ((t₀ : ℝ) * η)⁻¹ • (xBarNext - yBarNext e)
  have hvec_q : qBar - xStar = (xBarNext - xStar) + ((1 - τ) / τ) • (xBarNext - yBar) := by
    have hsm : τ • (xBarNext - xStar) + (1 - τ) • (xBarNext - yBar) = τ • (qBar - xStar) := by
      rw [hx_mean]
      module
    have hinv := congrArg (τ⁻¹ • ·) hsm
    rw [smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul, smul_add, smul_smul, smul_smul,
      inv_mul_cancel₀ hτ_pos.ne', one_smul] at hinv
    rw [div_eq_mul_inv, mul_comm (1 - τ) τ⁻¹]
    exact hinv.symm
  have hGBar_norm : ∀ e : EpochSample m b n,
      ‖GBar e‖ ^ 2 = ((t₀ : ℝ) * η)⁻¹ ^ 2 * ‖yBarNext e - xBarNext‖ ^ 2 := fun e ↦ by
    dsimp only [GBar]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, norm_sub_rev]
  have hGBar_int : Integrable (fun e ↦ ‖GBar e‖ ^ 2) (epochMeasure m b n p) :=
    (hint_star.2.2.1.const_mul (((t₀ : ℝ) * η)⁻¹ ^ 2)).congr
      (ae_of_all _ fun e ↦ (hGBar_norm e).symm)
  have hqbar_lhs_int : Integrable (fun e ↦
      α * ⟪qBar - xStar, GBar e⟫ - (α * totalStrong P / 8) * ‖xStar - yBarNext e‖ ^ 2)
      (epochMeasure m b n p) := by
    have h1 := ((hint_star.2.2.2.1.const_mul (α * ((t₀ : ℝ) * η)⁻¹)).add
      (hint_y.2.2.2.1.const_mul (α * ((t₀ : ℝ) * η)⁻¹ * ((1 - τ) / τ)))).sub
      (hint_star.2.1.const_mul (α * totalStrong P / 8))
    refine h1.congr (ae_of_all _ fun e ↦ ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply, GBar]
    rw [real_inner_smul_right, hvec_q, inner_add_left, real_inner_smul_left]
    ring
  have hqbar_rhs_int : Integrable (fun e ↦ (α ^ 2 / 2) * ‖GBar e‖ ^ 2 +
      (1 / 2 : ℝ) * ‖xStar - qBar‖ ^ 2 -
      ((1 + α * totalStrong P / 4) / 2) * ‖xStar - qBarNext e‖ ^ 2)
      (epochMeasure m b n p) :=
    ((hGBar_int.const_mul (α ^ 2 / 2)).add (integrable_const _)).sub
      (hint_star.2.2.2.2.const_mul _)
  have hqbar_int := integral_mono hqbar_lhs_int hqbar_rhs_int
    (fun e ↦ by
      have hpt := katyushaX_qBar_inner_le P (η := η) hα (M := M) ht₀ st.qCurr xNext
        (stNext e).yCurr xStar
      dsimp only at hpt
      dsimp only [GBar, yBarNext, qBarNext, xBarNext, qBar, stNext, xNext]
      rw [katyushaXStep_qCurr, ← katyushaXStep_yCurr P η hη.le τ α M b t₀ st e]
      exact hpt)
  have hlhs_eq : ∫ e, (α * ⟪qBar - xStar, GBar e⟫ -
        (α * totalStrong P / 8) * ‖xStar - yBarNext e‖ ^ 2) ∂epochMeasure m b n p =
      α * (∫ e, ⟪qBar - xStar, GBar e⟫ ∂epochMeasure m b n p -
        (totalStrong P / 8) * ∫ e, ‖xStar - yBarNext e‖ ^ 2 ∂epochMeasure m b n p) := by
    have hi1 : Integrable (fun e ↦ α * ⟪qBar - xStar, GBar e⟫) (epochMeasure m b n p) :=
      ((hint_star.2.2.2.1.const_mul (α * ((t₀ : ℝ) * η)⁻¹)).add
        (hint_y.2.2.2.1.const_mul (α * ((t₀ : ℝ) * η)⁻¹ * ((1 - τ) / τ)))).congr
        (ae_of_all _ fun e ↦ by
          dsimp only [Pi.add_apply, GBar]
          rw [real_inner_smul_right, hvec_q, inner_add_left, real_inner_smul_left]
          ring)
    rw [integral_sub hi1 (hint_star.2.1.const_mul _), integral_const_mul, integral_const_mul]
    ring
  have hrhs_eq : ∫ e, ((α ^ 2 / 2) * ‖GBar e‖ ^ 2 + (1 / 2 : ℝ) * ‖xStar - qBar‖ ^ 2 -
        ((1 + α * totalStrong P / 4) / 2) * ‖xStar - qBarNext e‖ ^ 2)
        ∂epochMeasure m b n p =
      (α ^ 2 / 2) * ∫ e, ‖GBar e‖ ^ 2 ∂epochMeasure m b n p +
        (1 / 2 : ℝ) * ‖xStar - qBar‖ ^ 2 -
        ((1 + totalStrong P * α / 4) / 2) *
          ∫ e, ‖xStar - qBarNext e‖ ^ 2 ∂epochMeasure m b n p := by
    have hadd_int : Integrable (fun e ↦ (α ^ 2 / 2) * ‖GBar e‖ ^ 2 +
        (1 / 2 : ℝ) * ‖xStar - qBar‖ ^ 2) (epochMeasure m b n p) :=
      (hGBar_int.const_mul _).add (integrable_const _)
    have hq_int : Integrable (fun e ↦
        ((1 + α * totalStrong P / 4) / 2) * ‖xStar - qBarNext e‖ ^ 2) (epochMeasure m b n p) :=
      hint_star.2.2.2.2.const_mul _
    rw [integral_sub hadd_int hq_int,
      integral_add (hGBar_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, integral_const_mul, probReal_univ, smul_eq_mul, one_mul,
      mul_comm α (totalStrong P)]
  rw [hlhs_eq, hrhs_eq] at hqbar_int
  have hdisp_G : ∫ e, ‖yBarNext e - xBarNext‖ ^ 2 ∂epochMeasure m b n p =
      ((t₀ : ℝ) * η) ^ 2 * ∫ e, ‖GBar e‖ ^ 2 ∂epochMeasure m b n p := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun e ↦ ?_)
    dsimp only
    rw [hGBar_norm e, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]
  have hcomb3 := mul_le_mul_of_nonneg_left hcomb2 hατ_pos.le
  have hc_a : (α / τ) * τ = α := by field_simp [hτ_pos.ne']
  have hc_b : (α / τ) * (4 * η * (t₀ : ℝ))⁻¹ * ((t₀ : ℝ) * η) ^ 2 =
      α * η * (t₀ : ℝ) / (4 * τ) := by
    field_simp [hτ_pos.ne', hη.ne', ht₀_pos.ne']
  rw [hdisp_G] at hcomb3
  linarith only [hcomb3, hqbar_int,
    show (α / τ) * (∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p -
        (1 - τ) * (compObj P yBar - compObj P xStar)) =
      (α / τ) * ∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p -
        (α * (1 - τ) / τ) * (compObj P yBar - compObj P xStar) by ring,
    show (α / τ) * (-((4 * η * (t₀ : ℝ))⁻¹) * (((t₀ : ℝ) * η) ^ 2 *
          ∫ e, ‖GBar e‖ ^ 2 ∂epochMeasure m b n p) +
        τ * (∫ e, ⟪qBar - xStar, GBar e⟫ ∂epochMeasure m b n p -
          (totalStrong P / 8) * ∫ e, ‖xStar - yBarNext e‖ ^ 2 ∂epochMeasure m b n p) +
        2 * innerJ P b η * xConsNext + innerJ P b η * η ^ 2 * sConsNext) =
      -((α / τ) * (4 * η * (t₀ : ℝ))⁻¹ * ((t₀ : ℝ) * η) ^ 2) *
          ∫ e, ‖GBar e‖ ^ 2 ∂epochMeasure m b n p +
        ((α / τ) * τ) * (∫ e, ⟪qBar - xStar, GBar e⟫ ∂epochMeasure m b n p -
          (totalStrong P / 8) * ∫ e, ‖xStar - yBarNext e‖ ^ 2 ∂epochMeasure m b n p) +
        (α / τ) * (2 * innerJ P b η * xConsNext + innerJ P b η * η ^ 2 * sConsNext) by ring,
    congrArg (· * ∫ e, ‖GBar e‖ ^ 2 ∂epochMeasure m b n p) hc_b,
    congrArg (· * (∫ e, ⟪qBar - xStar, GBar e⟫ ∂epochMeasure m b n p -
      (totalStrong P / 8) * ∫ e, ‖xStar - yBarNext e‖ ^ 2 ∂epochMeasure m b n p)) hc_a]

private lemma outer_cons_absorb (P : ProblemSpec H m n) {η τ : ℝ} (hη : 0 < η)
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 2) (M b : ℕ)
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (st : KatyushaXState H m) :
    let ρ := fastMixRate P.hW_gm M
    let J := innerJ P b η
    let xNext := katyushaXXNext P τ M st
    let sNext := katyushaXSHatNext P τ M st
    let xBarNext := TauCeti.finiteMean ℝ xNext
    let xBar := TauCeti.finiteMean ℝ st.xCurr
    let xConsNext := ‖xNext - WithLp.toLp 2 (fun _ : Fin m ↦ xBarNext)‖ ^ 2
    let sConsNext := ‖sNext - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sNext)‖ ^ 2
    2 * J * xConsNext + J * η ^ 2 * sConsNext ≤
      (1 / 4 : ℝ) * J * kxZOut η st +
        6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * J * η ^ 2 * ‖xBarNext - xBar‖ ^ 2 := by
  intro ρ J xNext sNext xBarNext xBar xConsNext sConsNext
  have hJ_pos : 0 < J := innerJ_pos P b hη
  have hρ40 : 40 * ρ ^ 2 ≤ 1 := by
    have : 0 ≤ 128 * η ^ 2 * P.ℓ₂ ^ 2 := by positivity
    nlinarith only [hρ, this, sq_nonneg ρ]
  have h128 : 128 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 ≤ 1 := by
    have : 0 ≤ 40 * ρ ^ 2 := by positivity
    nlinarith only [hρ, this, sq_nonneg ρ]
  have hq_c : 2 * ρ ^ 2 * τ ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J) ≤
      (1 / 4 : ℝ) * J := by
    have h1 : 2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J ≤ 3 * J := by
      have := mul_le_mul_of_nonneg_right h128 hJ_pos.le; linarith only [this, hJ_pos]
    have hτ2 : τ ^ 2 ≤ 1 / 4 := by nlinarith only [hτ_pos, hτ_le]
    have h2 : 2 * ρ ^ 2 * τ ^ 2 ≤ 1 / 80 := by nlinarith only [hρ40, hτ2, sq_nonneg ρ]
    calc 2 * ρ ^ 2 * τ ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)
        ≤ (1 / 80 : ℝ) * (3 * J) := mul_le_mul h2 h1 (by positivity) (by positivity)
      _ ≤ (1 / 4 : ℝ) * J := by linarith only [hJ_pos]
  have hy_c : 2 * ρ ^ 2 * (1 - τ) ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J) ≤
      (1 / 4 : ℝ) * J := by
    have h1 : 2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J ≤ 3 * J := by
      have := mul_le_mul_of_nonneg_right h128 hJ_pos.le; linarith only [this, hJ_pos]
    have h1τ2 : (1 - τ) ^ 2 ≤ 1 := by nlinarith only [hτ_pos, hτ_le]
    have h2 : 2 * ρ ^ 2 * (1 - τ) ^ 2 ≤ 1 / 20 := by nlinarith only [hρ40, h1τ2, sq_nonneg ρ]
    calc 2 * ρ ^ 2 * (1 - τ) ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)
        ≤ (1 / 20 : ℝ) * (3 * J) := mul_le_mul h2 h1 (by positivity) (by positivity)
      _ ≤ (1 / 4 : ℝ) * J := by linarith only [hJ_pos]
  have hx_c : 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * J * η ^ 2 ≤ (1 / 4 : ℝ) * J := by
    have := mul_le_mul_of_nonneg_right h128 hJ_pos.le
    calc 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * J * η ^ 2
        = (6 / 128 : ℝ) * (128 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 * J) := by ring
      _ ≤ (6 / 128 : ℝ) * (1 * J) := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ (1 / 4 : ℝ) * J := by linarith only [hJ_pos]
  have hs_c : 2 * ρ ^ 2 * J ≤ (1 / 4 : ℝ) * J := by
    have := mul_le_mul_of_nonneg_right hρ40 hJ_pos.le; linarith only [this, hJ_pos]
  have hxC := katyushaXXNext_consensus_sq_le P τ M st
  have hsC := katyushaXSHatNext_consensus_sq_le P τ M st
  dsimp only at hxC hsC
  have hsC_mul := mul_le_mul_of_nonneg_left hsC (mul_nonneg hJ_pos.le (sq_nonneg η))
  have hxC_mul := mul_le_mul_of_nonneg_left hxC (by positivity :
    0 ≤ 2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)
  have ha := mul_le_mul_of_nonneg_right hq_c (kxQCons_nonneg st)
  have hb' := mul_le_mul_of_nonneg_right hy_c (kxYCons_nonneg st)
  have hc' := mul_le_mul_of_nonneg_right hx_c (kxXCons_nonneg st)
  have hd' := mul_le_mul_of_nonneg_right hs_c (mul_nonneg (sq_nonneg η) (kxSCons_nonneg st))
  rw [kxZOut_def]
  linarith only [hsC_mul, hxC_mul, ha, hb', hc', hd',
    show J * η ^ 2 * (2 * ρ ^ 2 * kxSCons st + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * xConsNext +
        6 * ρ ^ 2 * P.ℓ₂ ^ 2 * kxXCons st + 6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * ‖xBarNext - xBar‖ ^ 2) =
      (2 * ρ ^ 2 * J) * (η ^ 2 * kxSCons st) + (6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J) * xConsNext +
        (6 * ρ ^ 2 * P.ℓ₂ ^ 2 * J * η ^ 2) * kxXCons st +
        (6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * J * η ^ 2) * ‖xBarNext - xBar‖ ^ 2 by ring,
    show (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J) *
        (2 * ρ ^ 2 * τ ^ 2 * kxQCons st + 2 * ρ ^ 2 * (1 - τ) ^ 2 * kxYCons st) =
      (2 * ρ ^ 2 * τ ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)) * kxQCons st +
        (2 * ρ ^ 2 * (1 - τ) ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)) *
          kxYCons st by ring,
    show (1 / 4 : ℝ) * J * (kxXCons st + kxYCons st + kxQCons st + η ^ 2 * kxSCons st) =
      (1 / 4 : ℝ) * J * kxXCons st + (1 / 4 : ℝ) * J * kxYCons st +
        (1 / 4 : ℝ) * J * kxQCons st + (1 / 4 : ℝ) * J * (η ^ 2 * kxSCons st) by ring]

/-- **Outer-Loop Recursive Inequality (`appendix.tex:885-955`, `out_recursive_form`)**, repaired
with `P.ℓ₂ ^ 2` off consensus and `2 * innerJ` from `lemma_inner`. -/
theorem katyushaX_out_recursive_form [CompleteSpace H] (P : ProblemSpec H m n) {η α : ℝ}
    (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (hα : 0 < α) {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_le : τ ≤ 1) (M : ℕ) {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀) {p : unitInterval}
    (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (st : KatyushaXState H m)
    (hs : TauCeti.finiteMean ℝ st.sHat = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.xCurr i))
    (hxMean : TauCeti.finiteMean ℝ st.xCurr =
      τ • TauCeti.finiteMean ℝ st.qPrev + (1 - τ) • TauCeti.finiteMean ℝ st.yPrev)
    {xStar : H} (hxStar : IsMinOn (compObj P) univ xStar) :
    let ρ := fastMixRate P.hW_gm M
    let J := innerJ P b η
    let σ := totalStrong P
    let stNext := katyushaXStep P η hη.le τ α M b t₀ st
    let xBarNext := TauCeti.finiteMean ℝ (katyushaXXNext P τ M st)
    let yBar := TauCeti.finiteMean ℝ st.yCurr
    let yBarPrev := TauCeti.finiteMean ℝ st.yPrev
    let qBar := TauCeti.finiteMean ℝ st.qCurr
    let qBarPrev := TauCeti.finiteMean ℝ st.qPrev
    let yBarNext := fun e ↦ TauCeti.finiteMean ℝ (stNext e).yCurr
    let qBarNext := fun e ↦ TauCeti.finiteMean ℝ (stNext e).qCurr
    (α / τ) * ∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p ≤
      (α * (1 - τ) / τ) * (1 + 48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) / σ) *
          (compObj P yBar - compObj P xStar) +
        (α / τ) * (48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) ^ 2 / σ) *
          (compObj P yBarPrev - compObj P xStar) +
        (α ^ 2 / 2 - α * η * (t₀ : ℝ) / (4 * τ)) *
          ∫ e, ‖((t₀ : ℝ) * η)⁻¹ • (xBarNext - yBarNext e)‖ ^ 2 ∂epochMeasure m b n p +
        (1 / 2 + 24 * α * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ * J * η ^ 2) * ‖xStar - qBar‖ ^ 2 -
        ((1 + σ * α / 4) / 2) * ∫ e, ‖xStar - qBarNext e‖ ^ 2 ∂epochMeasure m b n p +
        (α / τ) * (24 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ ^ 2 * J * η ^ 2) * ‖qBarPrev - xStar‖ ^ 2 +
        (α / τ) * (2 * ρ ^ 2 * τ ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)) *
          kxQCons st +
        (α / τ) * (2 * ρ ^ 2 * (1 - τ) ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)) *
          kxYCons st +
        (α / τ) * (6 * ρ ^ 2 * P.ℓ₂ ^ 2 * J * η ^ 2) * kxXCons st +
        (α / τ) * (2 * ρ ^ 2 * J * η ^ 2) * kxSCons st := by
  intro ρ J σ stNext xBarNext yBar yBarPrev qBar qBarPrev yBarNext qBarNext
  have hraw := katyushaX_raw_step_le P hη hηL hα hτ_pos hτ_le M hb ht₀ hp_eq hp_bound hρ hJρ
    st hs (xStar := xStar)
  have hxC := katyushaXXNext_consensus_sq_le P τ M st
  have hsC := katyushaXSHatNext_consensus_sq_le P τ M st
  have hxD := xMeanDisp_sq_le P τ M st hxMean hxStar
  dsimp only at hraw hxC hsC hxD
  have hJ_pos : 0 < J := innerJ_pos P b hη
  have hατ_nn : 0 ≤ α / τ := (div_pos hα hτ_pos).le
  have hsC_mul := mul_le_mul_of_nonneg_left hsC (mul_nonneg hJ_pos.le (sq_nonneg η))
  have hxC_coeff_nn : 0 ≤ 2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J := by positivity
  have hxC_mul := mul_le_mul_of_nonneg_left hxC hxC_coeff_nn
  have hxD_mul := mul_le_mul_of_nonneg_left hxD
    (by have hℓ₁ := P.hℓ₁_nonneg; have hℓ₂ := P.hℓ₂_pos.le; positivity :
      0 ≤ 6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * J * η ^ 2)
  have hsub : 2 * J * ‖katyushaXXNext P τ M st -
          WithLp.toLp 2 (fun _ : Fin m ↦ xBarNext)‖ ^ 2 +
        J * η ^ 2 * ‖katyushaXSHatNext P τ M st -
          WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (katyushaXSHatNext P τ M st))‖ ^ 2 ≤
      (2 * ρ ^ 2 * τ ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)) * kxQCons st +
        (2 * ρ ^ 2 * (1 - τ) ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)) * kxYCons st +
        (6 * ρ ^ 2 * P.ℓ₂ ^ 2 * J * η ^ 2) * kxXCons st +
        (2 * ρ ^ 2 * J * η ^ 2) * kxSCons st +
        24 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ ^ 2 * J * η ^ 2 * ‖xStar - qBar‖ ^ 2 +
        48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) ^ 2 / σ *
          (compObj P yBar - compObj P xStar) +
        24 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ ^ 2 * J * η ^ 2 * ‖qBarPrev - xStar‖ ^ 2 +
        48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) ^ 2 / σ *
          (compObj P yBarPrev - compObj P xStar) := by
    rw [norm_sub_rev qBar xStar] at hxD_mul
    have ha1 : J * η ^ 2 * (2 * ρ ^ 2 * kxSCons st +
        6 * ρ ^ 2 * P.ℓ₂ ^ 2 * ‖katyushaXXNext P τ M st -
          WithLp.toLp 2 (fun _ : Fin m ↦ xBarNext)‖ ^ 2 +
        6 * ρ ^ 2 * P.ℓ₂ ^ 2 * kxXCons st +
        6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * ‖xBarNext - TauCeti.finiteMean ℝ st.xCurr‖ ^ 2) =
      (2 * ρ ^ 2 * J * η ^ 2) * kxSCons st +
        (6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J) * ‖katyushaXXNext P τ M st -
          WithLp.toLp 2 (fun _ : Fin m ↦ xBarNext)‖ ^ 2 +
        (6 * ρ ^ 2 * P.ℓ₂ ^ 2 * J * η ^ 2) * kxXCons st +
        (6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * J * η ^ 2) *
          ‖xBarNext - TauCeti.finiteMean ℝ st.xCurr‖ ^ 2 := by ring
    have ha2 : (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J) *
        (2 * ρ ^ 2 * τ ^ 2 * kxQCons st + 2 * ρ ^ 2 * (1 - τ) ^ 2 * kxYCons st) =
      (2 * ρ ^ 2 * τ ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)) * kxQCons st +
        (2 * ρ ^ 2 * (1 - τ) ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)) *
          kxYCons st := by ring
    have ha3 : 6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * J * η ^ 2 *
        (4 * τ ^ 2 * ‖xStar - qBar‖ ^ 2 +
          8 * (1 - τ) ^ 2 / σ * (compObj P yBar - compObj P xStar) +
          4 * τ ^ 2 * ‖qBarPrev - xStar‖ ^ 2 +
          8 * (1 - τ) ^ 2 / σ * (compObj P yBarPrev - compObj P xStar)) =
      24 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ ^ 2 * J * η ^ 2 * ‖xStar - qBar‖ ^ 2 +
        48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) ^ 2 / σ *
          (compObj P yBar - compObj P xStar) +
        24 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ ^ 2 * J * η ^ 2 * ‖qBarPrev - xStar‖ ^ 2 +
        48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) ^ 2 / σ *
          (compObj P yBarPrev - compObj P xStar) := by ring
    dsimp only [ρ, J, σ, xBarNext, yBar, yBarPrev, qBar, qBarPrev] at hsC_mul hxC_mul hxD_mul
    dsimp only [ρ, J, σ, xBarNext, yBar, yBarPrev, qBar, qBarPrev] at ha1 ha2 ha3 ⊢
    linarith only [hsC_mul, hxC_mul, hxD_mul, ha1, ha2, ha3]
  have hsub_mul := mul_le_mul_of_nonneg_left hsub hατ_nn
  have h_tau_coeff : (α / τ) * (24 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ ^ 2 * J * η ^ 2) =
      24 * α * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ * J * η ^ 2 := by
    field_simp [hτ_pos.ne']
  have h_f_coeff : (α / τ) * (48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) ^ 2 / σ) =
      (α * (1 - τ) / τ) * (48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) / σ) := by ring
  have halg1 : (α / τ) * ((2 * ρ ^ 2 * τ ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)) *
        kxQCons st +
      (2 * ρ ^ 2 * (1 - τ) ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)) * kxYCons st +
      (6 * ρ ^ 2 * P.ℓ₂ ^ 2 * J * η ^ 2) * kxXCons st +
      (2 * ρ ^ 2 * J * η ^ 2) * kxSCons st +
      24 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ ^ 2 * J * η ^ 2 * ‖xStar - qBar‖ ^ 2 +
      48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) ^ 2 / σ *
        (compObj P yBar - compObj P xStar) +
      24 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ ^ 2 * J * η ^ 2 * ‖qBarPrev - xStar‖ ^ 2 +
      48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) ^ 2 / σ *
        (compObj P yBarPrev - compObj P xStar)) =
    (α / τ) * (2 * ρ ^ 2 * τ ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)) * kxQCons st +
      (α / τ) * (2 * ρ ^ 2 * (1 - τ) ^ 2 * (2 * J + 6 * ρ ^ 2 * P.ℓ₂ ^ 2 * η ^ 2 * J)) *
        kxYCons st +
      (α / τ) * (6 * ρ ^ 2 * P.ℓ₂ ^ 2 * J * η ^ 2) * kxXCons st +
      (α / τ) * (2 * ρ ^ 2 * J * η ^ 2) * kxSCons st +
      (24 * α * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ * J * η ^ 2) * ‖xStar - qBar‖ ^ 2 +
      ((α * (1 - τ) / τ) * (48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) / σ)) *
        (compObj P yBar - compObj P xStar) +
      (α / τ) * (24 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ ^ 2 * J * η ^ 2) * ‖qBarPrev - xStar‖ ^ 2 +
      (α / τ) * (48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) ^ 2 / σ) *
        (compObj P yBarPrev - compObj P xStar) := by
    rw [← h_tau_coeff, ← h_f_coeff]; ring
  have halg2 : (α * (1 - τ) / τ) * (1 + 48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) / σ) *
      (compObj P yBar - compObj P xStar) =
    (α * (1 - τ) / τ) * (compObj P yBar - compObj P xStar) +
      ((α * (1 - τ) / τ) * (48 * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * J * η ^ 2 * (1 - τ) / σ)) *
        (compObj P yBar - compObj P xStar) := by ring
  have halg3 : (1 / 2 + 24 * α * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ * J * η ^ 2) * ‖xStar - qBar‖ ^ 2 =
      (1 / 2 : ℝ) * ‖xStar - qBar‖ ^ 2 +
        (24 * α * ρ ^ 2 * P.ℓ₁ * P.ℓ₂ * m * τ * J * η ^ 2) * ‖xStar - qBar‖ ^ 2 := by ring
  dsimp only [ρ, J, σ, stNext, xBarNext, yBar, yBarPrev, qBar, qBarPrev] at hsub_mul halg1 halg2 ⊢
  dsimp only [ρ, J, σ, stNext, xBarNext, yBar, yBarPrev, qBar, qBarPrev] at halg3 ⊢
  dsimp only [yBarNext, qBarNext] at hsub_mul halg1 halg2 halg3 ⊢
  linarith only [hraw, hsub_mul, halg1, halg2, halg3]

/-- **Repaired Outer-Loop Recurrence (`appendix.tex:958-1010`, `outer_recur`)**:
with `α = t₀ η / (2 τ) = 2 τ / σ`, the `‖Ḡ^{k+1}‖²` term cancels identically, and all four
outer consensus errors are bounded by `(1 / 4) * J * kxZOut η st ≤ 10 * J * b * kxZOut η st`. -/
theorem katyushaX_outer_recur [CompleteSpace H] (P : ProblemSpec H m n) {η τ α : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 2) (M : ℕ) {b t₀ : ℕ}
    (hb : 0 < b) (ht₀ : 1 ≤ t₀) (hα1 : α = (t₀ : ℝ) * η / (2 * τ))
    (hα2 : α = 2 * τ / totalStrong P) {p : unitInterval} (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (st : KatyushaXState H m)
    (hs : TauCeti.finiteMean ℝ st.sHat = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.xCurr i))
    (hxMean : TauCeti.finiteMean ℝ st.xCurr =
      τ • TauCeti.finiteMean ℝ st.qPrev + (1 - τ) • TauCeti.finiteMean ℝ st.yPrev)
    {xStar : H} (hxStar : IsMinOn (compObj P) univ xStar) :
    let ρ := fastMixRate P.hW_gm M
    let J := innerJ P b η
    let σ := totalStrong P
    let stNext := katyushaXStep P η hη.le τ α M b t₀ st
    let yBar := TauCeti.finiteMean ℝ st.yCurr
    let yBarPrev := TauCeti.finiteMean ℝ st.yPrev
    let qBar := TauCeti.finiteMean ℝ st.qCurr
    let qBarPrev := TauCeti.finiteMean ℝ st.qPrev
    let yBarNext := fun e ↦ TauCeti.finiteMean ℝ (stNext e).yCurr
    let qBarNext := fun e ↦ TauCeti.finiteMean ℝ (stNext e).qCurr
    (α / τ) * ∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p ≤
      (α * (1 - τ) / τ) * (1 + 3 * ρ ^ 2 * m * J * b * (1 - τ) / (4 * σ * t₀)) *
          (compObj P yBar - compObj P xStar) +
        (α / τ) * (3 * ρ ^ 2 * m * J * b * (1 - τ) ^ 2 / (4 * σ * t₀)) *
          (compObj P yBarPrev - compObj P xStar) +
        (1 / 2 + 3 * α * ρ ^ 2 * m * b * τ * J / (8 * t₀)) * ‖xStar - qBar‖ ^ 2 -
        ((1 + σ * α / 4) / 2) * ∫ e, ‖xStar - qBarNext e‖ ^ 2 ∂epochMeasure m b n p +
        (3 * α * ρ ^ 2 * m * J * b * τ / (8 * t₀)) * ‖qBarPrev - xStar‖ ^ 2 +
        (α / τ) * ((1 / 4 : ℝ) * J * kxZOut η st) := by
  intro ρ J σ stNext yBar yBarPrev qBar qBarPrev yBarNext qBarNext
  have hσ_pos : 0 < σ := totalStrong_pos P
  have hα_pos : 0 < α := by rw [hα2]; positivity
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hJ_pos : 0 < J := innerJ_pos P b hη
  have hraw := katyushaX_raw_step_le P hη hηL hα_pos hτ_pos (hτ_le.trans (by norm_num)) M hb ht₀
    hp_eq hp_bound hρ hJρ st hs (xStar := xStar)
  have hcons := outer_cons_absorb P hη hτ_pos hτ_le M b hρ st
  have hxD := xMeanDisp_sq_le P τ M st hxMean hxStar
  dsimp only at hraw hcons hxD
  have hG_cancel : α ^ 2 / 2 - α * η * (t₀ : ℝ) / (4 * τ) = 0 := by
    rw [hα1]; field_simp [hτ_pos.ne']; ring
  have hℓ_le : P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) / (64 * t₀) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hp_bound]
  have h6_le : 6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * J * η ^ 2 ≤
      3 * ρ ^ 2 * m * J * b / (32 * t₀) := by
    have hm := mul_le_mul_of_nonneg_left hℓ_le (by positivity : 0 ≤ 6 * ρ ^ 2 * (m : ℝ) * J)
    refine (hm.trans_eq' (by ring)).trans_eq ?_
    field_simp [ht₀_pos.ne']; ring
  have hxD_nn : 0 ≤ ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M st) -
      TauCeti.finiteMean ℝ st.xCurr‖ ^ 2 := sq_nonneg _
  have hcomb : 2 * J * ‖katyushaXXNext P τ M st -
          WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (katyushaXXNext P τ M st))‖ ^ 2 +
        J * η ^ 2 * ‖katyushaXSHatNext P τ M st -
          WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ (katyushaXSHatNext P τ M st))‖ ^ 2 ≤
      (1 / 4 : ℝ) * J * kxZOut η st + (3 * ρ ^ 2 * m * J * b / (32 * t₀)) *
        (4 * τ ^ 2 * ‖xStar - qBar‖ ^ 2 + 8 * (1 - τ) ^ 2 / σ * (compObj P yBar - compObj P xStar) +
          4 * τ ^ 2 * ‖qBarPrev - xStar‖ ^ 2 +
          8 * (1 - τ) ^ 2 / σ * (compObj P yBarPrev - compObj P xStar)) := by
    have h1 := mul_le_mul_of_nonneg_right h6_le hxD_nn
    have h2 := mul_le_mul_of_nonneg_left hxD
      (by positivity : 0 ≤ 3 * ρ ^ 2 * (m : ℝ) * J * b / (32 * t₀))
    rw [norm_sub_rev qBar xStar] at h2
    dsimp only [ρ, J, σ, yBar, yBarPrev, qBar, qBarPrev] at hcons h1 h2 ⊢
    linarith only [hcons, h1, h2]
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_pos hα_pos hτ_pos).le
  rw [hG_cancel, zero_mul, add_zero] at hraw
  have halg1 : (α / τ) * ((1 / 4 : ℝ) * J * kxZOut η st +
      (3 * ρ ^ 2 * m * J * b / (32 * t₀)) *
        (4 * τ ^ 2 * ‖xStar - qBar‖ ^ 2 +
          8 * (1 - τ) ^ 2 / σ * (compObj P yBar - compObj P xStar) +
          4 * τ ^ 2 * ‖qBarPrev - xStar‖ ^ 2 +
          8 * (1 - τ) ^ 2 / σ * (compObj P yBarPrev - compObj P xStar))) =
    (α * (1 - τ) / τ) * (3 * ρ ^ 2 * m * J * b * (1 - τ) / (4 * σ * t₀)) *
        (compObj P yBar - compObj P xStar) +
      (α / τ) * (3 * ρ ^ 2 * m * J * b * (1 - τ) ^ 2 / (4 * σ * t₀)) *
        (compObj P yBarPrev - compObj P xStar) +
      (3 * α * ρ ^ 2 * m * b * τ * J / (8 * t₀)) * ‖xStar - qBar‖ ^ 2 +
      (3 * α * ρ ^ 2 * m * J * b * τ / (8 * t₀)) * ‖qBarPrev - xStar‖ ^ 2 +
      (α / τ) * ((1 / 4 : ℝ) * J * kxZOut η st) := by
    field_simp [hτ_pos.ne', hσ_pos.ne', ht₀_pos.ne']; ring
  have halg2 : (α * (1 - τ) / τ) * (1 + 3 * ρ ^ 2 * m * J * b * (1 - τ) / (4 * σ * t₀)) *
      (compObj P yBar - compObj P xStar) =
    (α * (1 - τ) / τ) * (compObj P yBar - compObj P xStar) +
      (α * (1 - τ) / τ) * (3 * ρ ^ 2 * m * J * b * (1 - τ) / (4 * σ * t₀)) *
        (compObj P yBar - compObj P xStar) := by ring
  have halg3 : (1 / 2 + 3 * α * ρ ^ 2 * m * b * τ * J / (8 * t₀)) * ‖xStar - qBar‖ ^ 2 =
      (1 / 2 : ℝ) * ‖xStar - qBar‖ ^ 2 +
        (3 * α * ρ ^ 2 * m * b * τ * J / (8 * t₀)) * ‖xStar - qBar‖ ^ 2 := by ring
  dsimp only [ρ, J, σ, stNext, yBar, yBarPrev, qBar, qBarPrev] at hmul halg1 halg2 halg3 ⊢
  dsimp only [yBarNext, qBarNext] at hmul halg1 halg2 halg3 ⊢
  linarith only [hraw, hmul, halg1, halg2, halg3]

/-- Clean one-step Lyapunov potential inequality used inside the simultaneous linear-rate
induction. -/
theorem katyushaX_lyapunov_step_le [CompleteSpace H] (P : ProblemSpec H m n) {η τ α : ℝ}
    (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 2) (M : ℕ)
    {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀) (hα1 : α = (t₀ : ℝ) * η / (2 * τ))
    (hα2 : α = 2 * τ / totalStrong P) {p : unitInterval} (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (st : KatyushaXState H m)
    (hs : TauCeti.finiteMean ℝ st.sHat = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.xCurr i))
    {xStar : H} (hxStar : IsMinOn (compObj P) univ xStar) :
    let ρ := fastMixRate P.hW_gm M
    let J := innerJ P b η
    let σ := totalStrong P
    let stNext := katyushaXStep P η hη.le τ α M b t₀ st
    let xBarNext := TauCeti.finiteMean ℝ (katyushaXXNext P τ M st)
    let xBar := TauCeti.finiteMean ℝ st.xCurr
    let yBar := TauCeti.finiteMean ℝ st.yCurr
    let qBar := TauCeti.finiteMean ℝ st.qCurr
    let yBarNext := fun e ↦ TauCeti.finiteMean ℝ (stNext e).yCurr
    let qBarNext := fun e ↦ TauCeti.finiteMean ℝ (stNext e).qCurr
    (2 / σ) * ∫ e, (compObj P (yBarNext e) - compObj P xStar) ∂epochMeasure m b n p +
        ((1 + τ / 2) / 2) * ∫ e, ‖xStar - qBarNext e‖ ^ 2 ∂epochMeasure m b n p ≤
      (1 + τ / 2)⁻¹ * ((2 / σ) * (compObj P yBar - compObj P xStar) +
          ((1 + τ / 2) / 2) * ‖xStar - qBar‖ ^ 2) +
        (1 / (2 * σ)) * J * kxZOut η st +
        (12 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * J * η ^ 2 / σ) * ‖xBarNext - xBar‖ ^ 2 := by
  intro ρ J σ stNext xBarNext xBar yBar qBar yBarNext qBarNext
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have hα_pos : 0 < α := by rw [hα2]; positivity
  have hraw := katyushaX_raw_step_le P hη hηL hα_pos hτ_pos (hτ_le.trans (by norm_num)) M hb ht₀
    hp_eq hp_bound hρ hJρ st hs (xStar := xStar)
  have hcons := outer_cons_absorb P hη hτ_pos hτ_le M b hρ st
  dsimp only at hraw hcons
  have hG_cancel : α ^ 2 / 2 - α * η * (t₀ : ℝ) / (4 * τ) = 0 := by
    rw [hα1]; field_simp [hτ_pos.ne']; ring
  have hατ_eq : α / τ = 2 / σ := by
    dsimp only [σ]; rw [hα2]; field_simp [hτ_pos.ne', hσ_pos.ne']
  have hσα_eq : (1 + totalStrong P * α / 4) / 2 = (1 + τ / 2) / 2 := by
    rw [hα2]; field_simp [hσ_pos.ne']; ring
  have h1τ_le : 1 - τ ≤ (1 + τ / 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]
    nlinarith only [hτ_pos, sq_nonneg τ]
  have hF_nn : 0 ≤ compObj P yBar - compObj P xStar := sub_nonneg.mpr (hxStar (mem_univ _))
  have h1τ_mul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1τ_le (by positivity : 0 ≤ 2 / σ)) hF_nn
  have hcons_mul := mul_le_mul_of_nonneg_left hcons (by positivity : 0 ≤ 2 / σ)
  have hα1τ : α * (1 - τ) / τ = (2 / σ) * (1 - τ) := by
    rw [show α * (1 - τ) / τ = (α / τ) * (1 - τ) by ring, hατ_eq]
  rw [hG_cancel, zero_mul, add_zero, hατ_eq, hσα_eq, hα1τ] at hraw
  have halg1 : (1 + τ / 2)⁻¹ * ((2 / σ) * (compObj P yBar - compObj P xStar) +
      ((1 + τ / 2) / 2) * ‖xStar - qBar‖ ^ 2) =
    (2 / σ) * (1 + τ / 2)⁻¹ * (compObj P yBar - compObj P xStar) +
      (1 / 2 : ℝ) * ‖xStar - qBar‖ ^ 2 := by
    have hr_pos : 0 < 1 + τ / 2 := by positivity
    rw [mul_add, mul_left_comm (1 + τ / 2)⁻¹ (2 / σ), ← mul_assoc (1 + τ / 2)⁻¹ ((1 + τ / 2) / 2),
      show (1 + τ / 2)⁻¹ * ((1 + τ / 2) / 2) = 1 / 2 by field_simp [hr_pos.ne'], ← mul_assoc]
  have halg2 : (2 / σ) * ((1 / 4 : ℝ) * J * kxZOut η st +
      6 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * J * η ^ 2 * ‖xBarNext - xBar‖ ^ 2) =
    (1 / (2 * σ)) * J * kxZOut η st +
      (12 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * J * η ^ 2 / σ) * ‖xBarNext - xBar‖ ^ 2 := by ring
  dsimp only [yBarNext, qBarNext] at hraw h1τ_mul hcons_mul halg1 halg2 ⊢
  dsimp only [ρ, J, σ, stNext, xBarNext, xBar, yBar, qBar] at hraw h1τ_mul hcons_mul halg1 halg2 ⊢
  linarith only [hraw, h1τ_mul, hcons_mul, halg1, halg2]

private lemma finiteMean_const_lp (hm : 0 < m) (z : H) :
    TauCeti.finiteMean ℝ (WithLp.toLp 2 (fun _ : Fin m ↦ z)) = z := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [TauCeti.finiteMean_eq_inv_smul_sum]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hm_pos.ne']

/-- Mean invariant for `sHat` along `katyushaXTrace`:
`s̄Hat^k = m⁻¹ • ∑ i, localGrad P i ((tr k ξ).xCurr i)`. -/
theorem katyushaXTrace_sHat_mean (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (τ α : ℝ) (M b t₀ : ℕ) (x0 : H) (K : ℕ) (ξ : Fin K → EpochSample m b n) :
    let st := katyushaXTrace P η hη τ α M b t₀ x0 K ξ
    TauCeti.finiteMean ℝ st.sHat = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (st.xCurr i) := by
  induction K with
  | zero =>
    dsimp only
    rw [katyushaXTrace_zero, katyushaXInitState_sHat, katyushaXInitState_xCurr,
      finiteMean_const_lp P.hm, globalGrad_def]
    simp_rw [← localGrad_def]
  | succ K ih =>
    have heq : ξ = Fin.snoc (α := fun _ ↦ EpochSample m b n)
        (fun j : Fin K ↦ ξ j.castSucc) (ξ (Fin.last K)) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j; simp [Fin.snoc_castSucc]
    dsimp only
    rw [heq, katyushaXTrace_snoc, katyushaXStep_sHat, katyushaXStep_xCurr]
    exact finiteMean_katyushaXSHatNext P τ M _ (ih (fun j ↦ ξ j.castSucc))

/-- Mean invariant for `xCurr` along `katyushaXTrace`:
`x̄^k = τ • q̄^{k-1} + (1 - τ) • ȳ^{k-1}`. -/
theorem katyushaXTrace_xCurr_mean (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (τ α : ℝ) (M b t₀ : ℕ) (x0 : H) (K : ℕ) (ξ : Fin K → EpochSample m b n) :
    let st := katyushaXTrace P η hη τ α M b t₀ x0 K ξ
    TauCeti.finiteMean ℝ st.xCurr =
      τ • TauCeti.finiteMean ℝ st.qPrev + (1 - τ) • TauCeti.finiteMean ℝ st.yPrev := by
  induction K with
  | zero =>
    dsimp only
    rw [katyushaXTrace_zero, katyushaXInitState_xCurr, katyushaXInitState_qPrev,
      katyushaXInitState_yPrev, finiteMean_const_lp P.hm, ← add_smul, add_sub_cancel, one_smul]
  | succ K _ =>
    have heq : ξ = Fin.snoc (α := fun _ ↦ EpochSample m b n)
        (fun j : Fin K ↦ ξ j.castSucc) (ξ (Fin.last K)) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j; simp [Fin.snoc_castSucc]
    dsimp only
    rw [heq, katyushaXTrace_snoc, katyushaXStep_xCurr, katyushaXStep_qPrev, katyushaXStep_yPrev]
    exact finiteMean_katyushaXXNext P τ M _

end KatyushaXStepRecurrences

end Papers.arxiv_2402_02356

end
