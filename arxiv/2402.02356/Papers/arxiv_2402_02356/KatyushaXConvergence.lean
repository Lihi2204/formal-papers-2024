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

public import Papers.arxiv_2402_02356.KatyushaXRecurrence

/-!
# Multi-Epoch Integrability and Linear Convergence Induction for PMGT-KatyushaX

Proves multi-epoch trajectory integrability (`katyushaXTrace_integrable`) and the simultaneous
Lyapunov / consensus-error linear-rate induction (`katyushaXTrace_lyapunov_zOut_le`) for
`arXiv:2402.02356v1` (`appendix.tex:855-1144`).

## Main declarations

* `katyushaXTraceIntegrable`, `katyushaXTrace_integrable`: multi-epoch product-measure
  integrability of `F(ȳ^k) - F(x*)`, `‖x* - q̄^k‖²`, `‖x̄^k - x*‖²`, and `kxZOut η` for all `k`.
* `katyushaXTrace_lyapunov_zOut_le`: simultaneous linear-rate bound on the Lyapunov potential `Ψ_k`
  and consensus error `Z_k`, yielding linear decay of `𝔼[F(ȳ^k) - F(x*)]`, `𝔼[‖x̄^k - x*‖²]`,
  and `𝔼[‖q̄^k - x*‖²]` for all `k ≤ K`.

## Source correspondence

* `appendix.tex:855-1144`: `katyushaXTrace_integrable`,
  `katyushaXTrace_lyapunov_zOut_le`.

## Formalization Notes

* `appendix.tex:994-1000`: source drops a factor of `10` in `outer_recur`;
  `katyushaX_lyapunov_step_le` absorbs consensus into `(1 / (2 * σ)) * J * kxZOut`, avoiding the
  dropped constant.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section KatyushaXLinearConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

private lemma measurableSingletonClass_trace (K m b n : ℕ) :
    MeasurableSingletonClass (Fin K → EpochSample m b n) := by
  have h1 : MeasurableSingletonClass (EpochSample m b n) :=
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
  infer_instance

private lemma aesm_of_countable {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) (φ : α → ℝ) : AEStronglyMeasurable φ μ :=
  Measurable.aestronglyMeasurable fun _ _ ↦ (Set.to_countable _).measurableSet

private lemma integrable_add_fn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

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

private lemma finiteMean_const_lp (hm : 0 < m) (z : H) :
    TauCeti.finiteMean ℝ (WithLp.toLp 2 (fun _ : Fin m ↦ z)) = z := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [TauCeti.finiteMean_eq_inv_smul_sum]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hm_pos.ne']

/-- Bundled `katyushaXMeasure k m b n p` integrability predicate for the four trajectory quantities
at epoch `k`. -/
def katyushaXTraceIntegrable (P : ProblemSpec H m n) (η τ α : ℝ) (hη : 0 ≤ η) (M b t₀ : ℕ)
    (p : unitInterval) (x0 xStar : H) (k : ℕ) : Prop :=
  Integrable (fun ξ ↦ compObj P (TauCeti.finiteMean ℝ
        (katyushaXTrace P η hη τ α M b t₀ x0 k ξ).yCurr) - compObj P xStar)
      (katyushaXMeasure k m b n p) ∧
    Integrable (fun ξ ↦ ‖xStar - TauCeti.finiteMean ℝ
        (katyushaXTrace P η hη τ α M b t₀ x0 k ξ).qCurr‖ ^ 2)
      (katyushaXMeasure k m b n p) ∧
    Integrable (fun ξ ↦ ‖TauCeti.finiteMean ℝ
        (katyushaXTrace P η hη τ α M b t₀ x0 k ξ).xCurr - xStar‖ ^ 2)
      (katyushaXMeasure k m b n p) ∧
    Integrable (fun ξ ↦ kxZOut η (katyushaXTrace P η hη τ α M b t₀ x0 k ξ))
      (katyushaXMeasure k m b n p)

/-- Multi-epoch `katyushaXMeasure k m b n p` integrability holds for every `k : ℕ`. -/
theorem katyushaXTrace_integrable [CompleteSpace H] (P : ProblemSpec H m n) {η τ α : ℝ}
    (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 2) (M : ℕ)
    {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀) (hα1 : α = (t₀ : ℝ) * η / (2 * τ))
    (hα2 : α = 2 * τ / totalStrong P) {p : unitInterval} (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (hρ_tau : 64 * fastMixRate P.hW_gm M ^ 2 * (1 + (b : ℝ) + τ⁻¹ ^ 4) ≤ 1)
    (x0 xStar : H) (hxStar : IsMinOn (compObj P) univ xStar) (k : ℕ) :
    katyushaXTraceIntegrable P η τ α hη.le M b t₀ p x0 xStar k := by
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have hα_pos : 0 < α := by rw [hα2]; positivity
  induction k with
  | zero =>
    have := isProbabilityMeasure_katyushaXMeasure 0 m b P.hn p
    have heq : ∀ ξ : Fin 0 → EpochSample m b n,
        katyushaXTrace P η hη.le τ α M b t₀ x0 0 ξ = katyushaXInitState P x0 :=
      fun ξ ↦ katyushaXTrace_zero P η hη.le τ α M b t₀ x0 ξ
    dsimp only [katyushaXTraceIntegrable]
    simp_rw [heq]
    refine ⟨integrable_const _, integrable_const _, integrable_const _, integrable_const _⟩
  | succ k ih =>
    have := isProbabilityMeasure_epochMeasure m b P.hn p
    have := isProbabilityMeasure_katyushaXMeasure k m b P.hn p
    have := measurableSingletonClass_trace k m b n
    obtain ⟨ihΔ, ihQ, ihX, ihZ⟩ := ih
    set tr := katyushaXTrace P η hη.le τ α M b t₀ x0
    have hs_inv : ∀ ξ₀ : Fin k → EpochSample m b n,
        TauCeti.finiteMean ℝ (tr k ξ₀).sHat =
          (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i ((tr k ξ₀).xCurr i) :=
      fun ξ₀ ↦ katyushaXTrace_sHat_mean P η hη.le τ α M b t₀ x0 k ξ₀
    have hX_succ_fib : ∀ ξ₀ : Fin k → EpochSample m b n,
        ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar‖ ^ 2 ≤
          2 * τ ^ 2 * ‖xStar - TauCeti.finiteMean ℝ (tr k ξ₀).qCurr‖ ^ 2 +
            4 * (1 - τ) ^ 2 / totalStrong P *
              (compObj P (TauCeti.finiteMean ℝ (tr k ξ₀).yCurr) - compObj P xStar) :=
      fun ξ₀ ↦ by
        rw [norm_sub_rev xStar]
        exact xMeanDist_sq_le P τ M (tr k ξ₀) hxStar
    have hX_succ_base : Integrable (fun ξ₀ ↦
        ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar‖ ^ 2)
        (katyushaXMeasure k m b n p) := by
      refine ((ihQ.const_mul (2 * τ ^ 2)).add
        (ihΔ.const_mul (4 * (1 - τ) ^ 2 / totalStrong P))).mono'
        (aesm_of_countable _ _) (ae_of_all _ fun ξ₀ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hX_succ_fib ξ₀
    have hX_succ : Integrable (fun ξ ↦ ‖TauCeti.finiteMean ℝ (tr (k + 1) ξ).xCurr - xStar‖ ^ 2)
        (katyushaXMeasure (k + 1) m b n p) := by
      refine integrable_katyushaXMeasure_snoc P.hn p (fun ξ₀ ↦ ?_) ?_
      · simp only [tr, katyushaXTrace_snoc, katyushaXStep_xCurr]
        exact integrable_const _
      · refine hX_succ_base.congr (ae_of_all _ fun ξ₀ ↦ ?_)
        dsimp only
        simp_rw [tr, katyushaXTrace_snoc, katyushaXStep_xCurr, Real.norm_of_nonneg (sq_nonneg _),
          integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hdisp_base : Integrable (fun ξ₀ ↦
        ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
          TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2) (katyushaXMeasure k m b n p) := by
      refine ((hX_succ_base.const_mul 2).add (ihX.const_mul 2)).mono'
        (aesm_of_countable _ _) (ae_of_all _ fun ξ₀ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h2 := norm_add_two_sq (TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar)
        (xStar - TauCeti.finiteMean ℝ (tr k ξ₀).xCurr)
      dsimp only [Pi.add_apply]
      simpa only [sub_add_sub_cancel, norm_sub_rev xStar] using h2
    have hlyap_fib : ∀ ξ₀ : Fin k → EpochSample m b n,
        (2 / totalStrong P) * ∫ e, (compObj P (TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) ∂epochMeasure m b n p +
            ((1 + τ / 2) / 2) * ∫ e, ‖xStar - TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2 ∂epochMeasure m b n p ≤
          (1 + τ / 2)⁻¹ * ((2 / totalStrong P) * (compObj P (TauCeti.finiteMean ℝ
                (tr k ξ₀).yCurr) - compObj P xStar) +
              ((1 + τ / 2) / 2) * ‖xStar - TauCeti.finiteMean ℝ (tr k ξ₀).qCurr‖ ^ 2) +
            (1 / (2 * totalStrong P)) * innerJ P b η * kxZOut η (tr k ξ₀) +
            (12 * fastMixRate P.hW_gm M ^ 2 * m * P.ℓ₁ * P.ℓ₂ * innerJ P b η * η ^ 2 /
                totalStrong P) *
              ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
                TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2 :=
      fun ξ₀ ↦ by
        simpa only [tr, katyushaXTrace_snoc] using katyushaX_lyapunov_step_le P hη hηL hτ_pos hτ_le
          M hb ht₀ hα1 hα2 hp_eq hp_bound hρ hJρ (tr k ξ₀) (hs_inv ξ₀) hxStar
    have hrhs_int : Integrable (fun ξ₀ ↦
        (1 + τ / 2)⁻¹ * ((2 / totalStrong P) * (compObj P (TauCeti.finiteMean ℝ
              (tr k ξ₀).yCurr) - compObj P xStar) +
            ((1 + τ / 2) / 2) * ‖xStar - TauCeti.finiteMean ℝ (tr k ξ₀).qCurr‖ ^ 2) +
          (1 / (2 * totalStrong P)) * innerJ P b η * kxZOut η (tr k ξ₀) +
          (12 * fastMixRate P.hW_gm M ^ 2 * m * P.ℓ₁ * P.ℓ₂ * innerJ P b η * η ^ 2 /
              totalStrong P) *
            ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
              TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2) (katyushaXMeasure k m b n p) :=
      ((((ihΔ.const_mul _).add (ihQ.const_mul _)).const_mul _).add
        (ihZ.const_mul _)).add (hdisp_base.const_mul _)
    have hΔ_succ : Integrable (fun ξ ↦ compObj P (TauCeti.finiteMean ℝ (tr (k + 1) ξ).yCurr) -
        compObj P xStar) (katyushaXMeasure (k + 1) m b n p) := by
      refine integrable_katyushaXMeasure_snoc P.hn p (fun ξ₀ ↦ ?_) ?_
      · simpa only [tr, katyushaXTrace_snoc] using
          (katyushaX_inner_step_integrable P hη hηL hα_pos τ M hb ht₀ hp_eq hp_bound hρ hJρ
            (tr k ξ₀) (hs_inv ξ₀) xStar).1
      · refine (hrhs_int.const_mul (totalStrong P / 2)).mono' (aesm_of_countable _ _)
          (ae_of_all _ fun ξ₀ ↦ ?_)
        have hnn : 0 ≤ ∫ e, ‖compObj P (TauCeti.finiteMean ℝ
            (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar‖ ∂epochMeasure m b n p :=
          integral_nonneg fun _ ↦ norm_nonneg _
        have heq_n : ∫ e, ‖compObj P (TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar‖ ∂epochMeasure m b n p =
            ∫ e, (compObj P (TauCeti.finiteMean ℝ (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) -
              compObj P xStar) ∂epochMeasure m b n p :=
          integral_congr_ae (ae_of_all _ fun _ ↦
            Real.norm_of_nonneg (sub_nonneg.mpr (hxStar (mem_univ _))))
        have hq_nn : 0 ≤ ((1 + τ / 2) / 2) * ∫ e, ‖xStar - TauCeti.finiteMean ℝ
            (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2 ∂epochMeasure m b n p :=
          mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
        rw [Real.norm_of_nonneg hnn, heq_n]
        have hle : (2 / totalStrong P) * ∫ e, (compObj P (TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) ∂epochMeasure m b n p ≤
            (1 + τ / 2)⁻¹ * ((2 / totalStrong P) * (compObj P (TauCeti.finiteMean ℝ
                  (tr k ξ₀).yCurr) - compObj P xStar) +
                ((1 + τ / 2) / 2) * ‖xStar - TauCeti.finiteMean ℝ (tr k ξ₀).qCurr‖ ^ 2) +
              (1 / (2 * totalStrong P)) * innerJ P b η * kxZOut η (tr k ξ₀) +
              (12 * fastMixRate P.hW_gm M ^ 2 * m * P.ℓ₁ * P.ℓ₂ * innerJ P b η * η ^ 2 /
                  totalStrong P) *
                ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
                  TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2 := by
          linarith only [hlyap_fib ξ₀, hq_nn]
        have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ totalStrong P / 2)
        rw [← mul_assoc, show (totalStrong P / 2) * (2 / totalStrong P) = 1 by
          field_simp [hσ_pos.ne'], one_mul] at hm
        exact hm
    have hQ_succ : Integrable (fun ξ ↦ ‖xStar - TauCeti.finiteMean ℝ (tr (k + 1) ξ).qCurr‖ ^ 2)
        (katyushaXMeasure (k + 1) m b n p) := by
      refine integrable_katyushaXMeasure_snoc P.hn p (fun ξ₀ ↦ ?_) ?_
      · simpa only [tr, katyushaXTrace_snoc] using
          (katyushaX_inner_step_integrable P hη hηL hα_pos τ M hb ht₀ hp_eq hp_bound hρ hJρ
            (tr k ξ₀) (hs_inv ξ₀) xStar).2.2.2.2
      · refine (hrhs_int.const_mul 2).mono' (aesm_of_countable _ _) (ae_of_all _ fun ξ₀ ↦ ?_)
        have hnn : 0 ≤ ∫ e, ‖‖xStar - TauCeti.finiteMean ℝ
            (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2‖ ∂epochMeasure m b n p :=
          integral_nonneg fun _ ↦ norm_nonneg _
        have heq_n : ∫ e, ‖‖xStar - TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2‖ ∂epochMeasure m b n p =
            ∫ e, ‖xStar - TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2 ∂epochMeasure m b n p :=
          integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
        have hΔ_nn : 0 ≤ (2 / totalStrong P) * ∫ e, (compObj P (TauCeti.finiteMean ℝ
            (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) ∂epochMeasure m b n p :=
          mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sub_nonneg.mpr (hxStar (mem_univ _)))
        have h12 : (1 / 2 : ℝ) * ∫ e, ‖xStar - TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2 ∂epochMeasure m b n p ≤
            ((1 + τ / 2) / 2) * ∫ e, ‖xStar - TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).qCurr‖ ^ 2 ∂epochMeasure m b n p :=
          mul_le_mul_of_nonneg_right (by linarith only [hτ_pos])
            (integral_nonneg fun _ ↦ sq_nonneg _)
        rw [Real.norm_of_nonneg hnn, heq_n]
        linarith only [hlyap_fib ξ₀, hΔ_nn, h12]
    have hΔ_succ_base := (integral_katyushaXMeasure_succ P.hn p hΔ_succ).1
    have hz_fib : ∀ ξ₀ : Fin k → EpochSample m b n,
        Integrable (fun e ↦ kxZOut η (tr (k + 1) (Fin.snoc ξ₀ e))) (epochMeasure m b n p) ∧
          ∫ e, kxZOut η (tr (k + 1) (Fin.snoc ξ₀ e)) ∂epochMeasure m b n p ≤
            (1 / 3 : ℝ) * kxZOut η (tr k ξ₀) +
              (1 / 3 : ℝ) * fastMixRate P.hW_gm M ^ 2 * m * b *
                ((∫ e, ‖TauCeti.finiteMean ℝ (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr -
                    TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀))‖ ^ 2
                  ∂epochMeasure m b n p) +
                  ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
                    TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2) := fun ξ₀ ↦ by
      simpa only [tr, katyushaXTrace_snoc] using katyushaXZOut_step_le P hη hηL hτ_pos hτ_le M
        hb ht₀ hα1 hα2 hp_eq hp_bound hρ hJρ hρ_tau (tr k ξ₀) (hs_inv ξ₀)
    have hZ_succ : Integrable (fun ξ ↦ kxZOut η (tr (k + 1) ξ))
        (katyushaXMeasure (k + 1) m b n p) := by
      refine integrable_katyushaXMeasure_snoc P.hn p (fun ξ₀ ↦ (hz_fib ξ₀).1) ?_
      have hyx_dom : Integrable (fun ξ₀ ↦ (1 / 3 : ℝ) * kxZOut η (tr k ξ₀) +
          (1 / 3 : ℝ) * fastMixRate P.hW_gm M ^ 2 * m * b *
            ((4 / totalStrong P) * (∫ e, (compObj P (TauCeti.finiteMean ℝ
                (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) ∂epochMeasure m b n p) +
              2 * ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar‖ ^ 2 +
              ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
                TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2)) (katyushaXMeasure k m b n p) :=
        (ihZ.const_mul _).add
          ((((hΔ_succ_base.const_mul _).add (hX_succ_base.const_mul _)).add hdisp_base).const_mul _)
      refine hyx_dom.mono' (aesm_of_countable _ _) (ae_of_all _ fun ξ₀ ↦ ?_)
      have hnn : 0 ≤ ∫ e, ‖kxZOut η (tr (k + 1) (Fin.snoc ξ₀ e))‖ ∂epochMeasure m b n p :=
        integral_nonneg fun _ ↦ norm_nonneg _
      have heq_n : ∫ e, ‖kxZOut η (tr (k + 1) (Fin.snoc ξ₀ e))‖ ∂epochMeasure m b n p =
          ∫ e, kxZOut η (tr (k + 1) (Fin.snoc ξ₀ e)) ∂epochMeasure m b n p :=
        integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (kxZOut_nonneg _ _))
      have hy_disp_int : Integrable (fun e ↦ ‖TauCeti.finiteMean ℝ
          (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr -
            TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀))‖ ^ 2)
          (epochMeasure m b n p) := by
        simpa only [tr, katyushaXTrace_snoc] using
          (katyushaX_inner_step_integrable P hη hηL hα_pos τ M hb ht₀ hp_eq hp_bound hρ hJρ
            (tr k ξ₀) (hs_inv ξ₀) xStar).2.2.1
      have hy_F_int : Integrable (fun e ↦ compObj P (TauCeti.finiteMean ℝ
          (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) (epochMeasure m b n p) := by
        simpa only [tr, katyushaXTrace_snoc] using
          (katyushaX_inner_step_integrable P hη hηL hα_pos τ M hb ht₀ hp_eq hp_bound hρ hJρ
            (tr k ξ₀) (hs_inv ξ₀) xStar).1
      have hy_pt : ∀ e, ‖TauCeti.finiteMean ℝ (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr -
            TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀))‖ ^ 2 ≤
          (4 / totalStrong P) * (compObj P (TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) +
            2 * ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar‖ ^ 2 := fun e ↦ by
        have h2 := norm_add_two_sq
          (TauCeti.finiteMean ℝ (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr - xStar)
          (xStar - TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)))
        have hd := dist_sq_le_compObj_sub P hxStar
          (TauCeti.finiteMean ℝ (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr)
        rw [sub_add_sub_cancel, norm_sub_rev xStar] at h2
        linarith only [h2, hd,
          show 2 * (2 / totalStrong P * (compObj P (TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar)) =
            (4 / totalStrong P) * (compObj P (TauCeti.finiteMean ℝ
              (tr (k + 1) (Fin.snoc ξ₀ e)).yCurr) - compObj P xStar) by ring]
      have hy_int := integral_mono hy_disp_int
        (integrable_add_fn (hy_F_int.const_mul (4 / totalStrong P)) (integrable_const _)) hy_pt
      rw [integral_add (hy_F_int.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul] at hy_int
      have hmb_nn : 0 ≤ (1 / 3 : ℝ) * fastMixRate P.hW_gm M ^ 2 * m * b := by positivity
      have hm := mul_le_mul_of_nonneg_left
        (add_le_add hy_int (le_refl
          (‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
            TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2))) hmb_nn
      rw [Real.norm_of_nonneg hnn, heq_n]
      dsimp only [Pi.add_apply]
      exact (hz_fib ξ₀).2.trans (add_le_add (le_refl _) hm)
    exact ⟨hΔ_succ, hQ_succ, hX_succ, hZ_succ⟩

/-- **Simultaneous Linear-Rate Lyapunov & Consensus Induction (`appendix.tex:855-1144`)**:
under the outer hyperparameter bounds and `96 * K * ρ² * m * b * innerJ / σ ≤ 1`, for all `k ≤ K`:
* `(2 / σ) 𝔼[F(ȳ^k) - F(x*)] + ((1 + τ / 2) / 2) 𝔼[‖x* - q̄^k‖²] ≤ (4 / σ) (1 + τ / 2)^{-k} Δ₀`,
* `𝔼[‖x̄^k - x*‖²] ≤ (15 / σ) (1 + τ / 2)^{-k} Δ₀`,
* `𝔼[kxZOut η (trace k)] ≤ (72 * ρ² * m * b / σ) (1 + τ / 2)^{-k} Δ₀`. -/
theorem katyushaXTrace_lyapunov_zOut_le [CompleteSpace H] (P : ProblemSpec H m n) {η τ α : ℝ}
    (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 2) (M : ℕ)
    {b t₀ K : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀) (hα1 : α = (t₀ : ℝ) * η / (2 * τ))
    (hα2 : α = 2 * τ / totalStrong P) {p : unitInterval} (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (hρ_tau : 64 * fastMixRate P.hW_gm M ^ 2 * (1 + (b : ℝ) + τ⁻¹ ^ 4) ≤ 1)
    (hKρ : 96 * (K : ℝ) * fastMixRate P.hW_gm M ^ 2 * m * b * innerJ P b η / totalStrong P ≤ 1)
    (x0 xStar : H) (hxStar : IsMinOn (compObj P) univ xStar) :
    let ρ := fastMixRate P.hW_gm M
    let J := innerJ P b η
    let σ := totalStrong P
    let rInv : ℝ := (1 + τ / 2)⁻¹
    let Δ₀ : ℝ := compObj P x0 - compObj P xStar
    let tr := katyushaXTrace P η hη.le τ α M b t₀ x0
    ∀ k ≤ K,
      (2 / σ) * ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - compObj P xStar)
            ∂katyushaXMeasure k m b n p +
          ((1 + τ / 2) / 2) * ∫ ξ, ‖xStar - TauCeti.finiteMean ℝ (tr k ξ).qCurr‖ ^ 2
            ∂katyushaXMeasure k m b n p ≤
        (13 / 4 + 64 * (k : ℝ) * ρ ^ 2 * m * b * J / σ) * rInv ^ k * (Δ₀ / σ) ∧
      ∫ ξ, ‖TauCeti.finiteMean ℝ (tr k ξ).xCurr - xStar‖ ^ 2 ∂katyushaXMeasure k m b n p ≤
        (15 / σ) * rInv ^ k * Δ₀ ∧
      ∫ ξ, kxZOut η (tr k ξ) ∂katyushaXMeasure k m b n p ≤
        (72 * ρ ^ 2 * m * b / σ) * rInv ^ k * Δ₀ := by
  intro ρ J σ rInv Δ₀ tr
  have hσ_pos : 0 < σ := totalStrong_pos P
  have hJ_pos : 0 < J := innerJ_pos P b hη
  have hα_pos : 0 < α := by rw [hα2]; positivity
  have hΔ₀_nn : 0 ≤ Δ₀ := sub_nonneg.mpr (hxStar (mem_univ _))
  have hr_pos : 0 < 1 + τ / 2 := by positivity
  have hrInv_pos : 0 < rInv := inv_pos.mpr hr_pos
  have hr_le : 1 + τ / 2 ≤ 5 / 4 := by linarith only [hτ_le]
  have hpow_step : ∀ j : ℕ, rInv ^ j ≤ (5 / 4 : ℝ) * rInv ^ (j + 1) := fun j ↦ by
    rw [pow_succ']
    have heq : rInv ^ j = (1 + τ / 2) * (rInv * rInv ^ j) := by
      rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    conv_lhs => rw [heq]
    exact mul_le_mul_of_nonneg_right hr_le (mul_nonneg hrInv_pos.le (pow_nonneg hrInv_pos.le j))
  have hb_bnd : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) := by
    have h1 : 1 ≤ (t₀ : ℝ) := by exact_mod_cast ht₀
    have hnn : 0 ≤ P.ℓ₁ * P.ℓ₂ * η ^ 2 :=
      mul_nonneg (mul_nonneg P.hℓ₁_nonneg P.hℓ₂_pos.le) (sq_nonneg η)
    nlinarith only [hp_bound, h1, hnn]
  have hint_all := fun j ↦ katyushaXTrace_integrable P hη hηL hτ_pos hτ_le M hb ht₀ hα1 hα2
    hp_eq hp_bound hρ hJρ hρ_tau x0 xStar hxStar j
  intro k hkK
  induction k with
  | zero =>
    have hq0 : TauCeti.finiteMean ℝ (tr 0 Fin.elim0).qCurr = x0 := by
      dsimp only [tr]
      rw [katyushaXTrace_zero, katyushaXInitState_qCurr, finiteMean_const_lp P.hm]
    have hy0 : TauCeti.finiteMean ℝ (tr 0 Fin.elim0).yCurr = x0 := by
      dsimp only [tr]
      rw [katyushaXTrace_zero, katyushaXInitState_yCurr, finiteMean_const_lp P.hm]
    have hx0 : TauCeti.finiteMean ℝ (tr 0 Fin.elim0).xCurr = x0 := by
      dsimp only [tr]
      rw [katyushaXTrace_zero, katyushaXInitState_xCurr, finiteMean_const_lp P.hm]
    have hz0 : kxZOut η (tr 0 Fin.elim0) = 0 := by
      dsimp only [tr]
      rw [katyushaXTrace_zero]
      exact kxZOut_init P η x0
    rw [integral_katyushaXMeasure_zero m b P.hn p, integral_katyushaXMeasure_zero m b P.hn p,
      integral_katyushaXMeasure_zero m b P.hn p, integral_katyushaXMeasure_zero m b P.hn p,
      hq0, hy0, hx0, hz0]
    have hdist0 : ‖xStar - x0‖ ^ 2 ≤ (2 / σ) * Δ₀ := by
      rw [norm_sub_rev]; exact dist_sq_le_compObj_sub P hxStar x0
    refine ⟨?_, ?_, ?_⟩
    · simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero, pow_zero, mul_one]
      have h1 : ((1 + τ / 2) / 2) * ‖xStar - x0‖ ^ 2 ≤ (5 / 8 : ℝ) * ((2 / σ) * Δ₀) := by
        have ha : (1 + τ / 2) / 2 ≤ 5 / 8 := by linarith only [hr_le]
        exact mul_le_mul ha hdist0 (sq_nonneg _) (by norm_num)
      have ha1 : (2 / σ) * Δ₀ + (5 / 8 : ℝ) * ((2 / σ) * Δ₀) = (13 / 4 : ℝ) * (Δ₀ / σ) := by
        ring
      dsimp only [σ, Δ₀] at h1 ha1 ⊢
      linarith only [h1, hΔ₀_nn, ha1]
    · simp only [pow_zero, mul_one]
      rw [norm_sub_rev x0 xStar]
      have h13 : 0 ≤ (13 / σ) * Δ₀ := by positivity
      have ha2 : (15 / σ) * Δ₀ = (2 / σ) * Δ₀ + (13 / σ) * Δ₀ := by ring
      dsimp only [σ, Δ₀] at hdist0 h13 ha2 ⊢
      linarith only [hdist0, h13, ha2]
    · simp only [pow_zero, mul_one]; positivity
  | succ k ih =>
    obtain ⟨ihΨ, ihX, ihZ⟩ := ih (Nat.le_of_succ_le hkK)
    have hK_le : 64 * (k : ℝ) * ρ ^ 2 * m * b * J / σ ≤ 2 / 3 := by
      have hk_le_K : (k : ℝ) ≤ K := by exact_mod_cast Nat.le_of_succ_le hkK
      have h1 : 96 * (k : ℝ) * ρ ^ 2 * m * b * J / σ ≤ 1 := by
        have ha := mul_le_mul_of_nonneg_right hk_le_K (by positivity :
          0 ≤ 96 * ρ ^ 2 * m * b * J / σ)
        linarith only [ha, hKρ, show 96 * (k : ℝ) * ρ ^ 2 * m * b * J / σ =
          (k : ℝ) * (96 * ρ ^ 2 * m * b * J / σ) by ring,
          show 96 * (K : ℝ) * ρ ^ 2 * m * b * J / σ =
            (K : ℝ) * (96 * ρ ^ 2 * m * b * J / σ) by ring]
      have h23 : 64 * (k : ℝ) * ρ ^ 2 * m * b * J / σ =
          (2 / 3 : ℝ) * (96 * (k : ℝ) * ρ ^ 2 * m * b * J / σ) := by ring
      linarith only [h1, h23]
    have hΨ_le4 : (2 / σ) * ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) -
            compObj P xStar) ∂katyushaXMeasure k m b n p +
          ((1 + τ / 2) / 2) * ∫ ξ, ‖xStar - TauCeti.finiteMean ℝ (tr k ξ).qCurr‖ ^ 2
            ∂katyushaXMeasure k m b n p ≤
        (4 / σ) * rInv ^ k * Δ₀ := by
      have h4 : 13 / 4 + 64 * (k : ℝ) * ρ ^ 2 * m * b * J / σ ≤ 4 := by linarith only [hK_le]
      have hfac := mul_le_mul_of_nonneg_right h4
        (mul_nonneg (pow_nonneg hrInv_pos.le k) (div_nonneg hΔ₀_nn hσ_pos.le))
      linarith only [ihΨ, hfac, show 4 * (rInv ^ k * (Δ₀ / σ)) = (4 / σ) * rInv ^ k * Δ₀ by ring]
    have hΔk_nn : 0 ≤ ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - compObj P xStar)
        ∂katyushaXMeasure k m b n p := integral_nonneg fun _ ↦ sub_nonneg.mpr (hxStar (mem_univ _))
    have hQk_nn : 0 ≤ ∫ ξ, ‖xStar - TauCeti.finiteMean ℝ (tr k ξ).qCurr‖ ^ 2
        ∂katyushaXMeasure k m b n p := integral_nonneg fun _ ↦ sq_nonneg _
    have hΔk_le : ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - compObj P xStar)
          ∂katyushaXMeasure k m b n p ≤ 2 * rInv ^ k * Δ₀ := by
      have hq_nn : 0 ≤ ((1 + τ / 2) / 2) * ∫ ξ, ‖xStar - TauCeti.finiteMean ℝ (tr k ξ).qCurr‖ ^ 2
          ∂katyushaXMeasure k m b n p := mul_nonneg (by positivity) hQk_nn
      have hle : (2 / σ) * ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - compObj P xStar)
            ∂katyushaXMeasure k m b n p ≤ (4 / σ) * rInv ^ k * Δ₀ := by
        linarith only [hΨ_le4, hq_nn]
      have h2 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ σ / 2)
      rwa [← mul_assoc, div_mul_div_comm, mul_comm σ 2, div_self (by positivity), one_mul,
        show (σ / 2) * ((4 / σ) * rInv ^ k * Δ₀) = 2 * rInv ^ k * Δ₀ by
          field_simp [hσ_pos.ne']; ring] at h2
    have hQk_le : ∫ ξ, ‖xStar - TauCeti.finiteMean ℝ (tr k ξ).qCurr‖ ^ 2
          ∂katyushaXMeasure k m b n p ≤ (8 / σ) * rInv ^ k * Δ₀ := by
      have hd_nn : 0 ≤ (2 / σ) * ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) -
          compObj P xStar) ∂katyushaXMeasure k m b n p := mul_nonneg (by positivity) hΔk_nn
      have h12 : (1 / 2 : ℝ) * ∫ ξ, ‖xStar - TauCeti.finiteMean ℝ (tr k ξ).qCurr‖ ^ 2
            ∂katyushaXMeasure k m b n p ≤
          ((1 + τ / 2) / 2) * ∫ ξ, ‖xStar - TauCeti.finiteMean ℝ (tr k ξ).qCurr‖ ^ 2
            ∂katyushaXMeasure k m b n p :=
        mul_le_mul_of_nonneg_right (by linarith only [hτ_pos]) hQk_nn
      linarith only [hΨ_le4, hd_nn, h12,
        show (8 / σ) * rInv ^ k * Δ₀ = 2 * ((4 / σ) * rInv ^ k * Δ₀) by ring]
    have h_int_k := hint_all k
    have h_int_succ := hint_all (k + 1)
    have hsucc_Δ := integral_katyushaXMeasure_succ P.hn p h_int_succ.1
    have hsucc_Q := integral_katyushaXMeasure_succ P.hn p h_int_succ.2.1
    have hsucc_X := integral_katyushaXMeasure_succ P.hn p h_int_succ.2.2.1
    have hsucc_Z := integral_katyushaXMeasure_succ P.hn p h_int_succ.2.2.2
    have hX_succ_eq : ∫ ξ, ‖TauCeti.finiteMean ℝ (tr (k + 1) ξ).xCurr - xStar‖ ^ 2
          ∂katyushaXMeasure (k + 1) m b n p =
        ∫ ξ₀, ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar‖ ^ 2
          ∂katyushaXMeasure k m b n p := by
      have := isProbabilityMeasure_epochMeasure m b P.hn p
      rw [hsucc_X.2]
      refine integral_congr_ae (ae_of_all _ fun ξ₀ ↦ ?_)
      simp only [tr, katyushaXTrace_snoc, katyushaXStep_xCurr, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have hX_succ_int : Integrable (fun ξ₀ ↦
        ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar‖ ^ 2)
        (katyushaXMeasure k m b n p) := by
      have := isProbabilityMeasure_epochMeasure m b P.hn p
      refine hsucc_X.1.congr (ae_of_all _ fun ξ₀ ↦ ?_)
      simp only [tr, katyushaXTrace_snoc, katyushaXStep_xCurr, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have hX_succ_le : ∫ ξ, ‖TauCeti.finiteMean ℝ (tr (k + 1) ξ).xCurr - xStar‖ ^ 2
          ∂katyushaXMeasure (k + 1) m b n p ≤ (15 / σ) * rInv ^ (k + 1) * Δ₀ := by
      rw [hX_succ_eq]
      have hm := integral_mono hX_succ_int
        (integrable_add_fn (h_int_k.2.1.const_mul (2 * τ ^ 2))
          (h_int_k.1.const_mul (4 * (1 - τ) ^ 2 / σ)))
        (fun ξ₀ ↦ by
          dsimp only [σ, tr]
          rw [norm_sub_rev xStar]
          exact xMeanDist_sq_le P τ M _ hxStar)
      rw [integral_add (h_int_k.2.1.const_mul _) (h_int_k.1.const_mul _), integral_const_mul,
        integral_const_mul] at hm
      have hτ2 : 2 * τ ^ 2 ≤ 1 / 2 := by nlinarith only [hτ_pos, hτ_le]
      have h1τ2 : 4 * (1 - τ) ^ 2 / σ ≤ 4 / σ := by
        have h1 : (1 - τ) ^ 2 ≤ 1 := by nlinarith only [hτ_pos, hτ_le]
        exact div_le_div_of_nonneg_right (by linarith only [h1]) hσ_pos.le
      have ha := mul_le_mul_of_nonneg_right hτ2 hQk_nn
      have hb' := mul_le_mul_of_nonneg_right h1τ2 hΔk_nn
      have ha' := mul_le_mul_of_nonneg_left hQk_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hb'' := mul_le_mul_of_nonneg_left hΔk_le (by positivity : 0 ≤ 4 / σ)
      have h12 : (1 / 2 : ℝ) * ((8 / σ) * rInv ^ k * Δ₀) + (4 / σ) * (2 * rInv ^ k * Δ₀) =
          (12 / σ) * rInv ^ k * Δ₀ := by ring
      have hp' := mul_le_mul_of_nonneg_left (hpow_step k) (by positivity : 0 ≤ 12 / σ * Δ₀)
      dsimp only [tr] at ha hb' ha' hb'' hm ⊢
      linarith only [hm, ha, hb', ha', hb'', h12, hp',
        show (12 / σ) * rInv ^ k * Δ₀ = (12 / σ * Δ₀) * rInv ^ k by ring,
        show (12 / σ * Δ₀) * ((5 / 4 : ℝ) * rInv ^ (k + 1)) =
          (15 / σ) * rInv ^ (k + 1) * Δ₀ by ring]
    have hdisp_int : Integrable (fun ξ₀ ↦
        ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
          TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2) (katyushaXMeasure k m b n p) := by
      have := measurableSingletonClass_trace k m b n
      refine (integrable_add_fn (hX_succ_int.const_mul 2) (h_int_k.2.2.1.const_mul 2)).mono'
        (aesm_of_countable _ _) (ae_of_all _ fun ξ₀ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h2 := norm_add_two_sq
        (TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar)
        (xStar - TauCeti.finiteMean ℝ (tr k ξ₀).xCurr)
      simpa only [sub_add_sub_cancel, norm_sub_rev xStar] using h2
    have hdisp_le : ∫ ξ₀, ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
          TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2 ∂katyushaXMeasure k m b n p ≤
        (68 / σ) * rInv ^ (k + 1) * Δ₀ := by
      have hm := integral_mono hdisp_int
        (integrable_add_fn (hX_succ_int.const_mul 2) (h_int_k.2.2.1.const_mul 2))
        (fun ξ₀ ↦ by
          have h2 := norm_add_two_sq
            (TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar)
            (xStar - TauCeti.finiteMean ℝ (tr k ξ₀).xCurr)
          simpa only [sub_add_sub_cancel, norm_sub_rev xStar] using h2)
      rw [integral_add (hX_succ_int.const_mul _) (h_int_k.2.2.1.const_mul _),
        integral_const_mul, integral_const_mul, ← hX_succ_eq] at hm
      have hp' := mul_le_mul_of_nonneg_left (hpow_step k) (by positivity : 0 ≤ 15 / σ * Δ₀)
      have hXk_step : ∫ ξ, ‖TauCeti.finiteMean ℝ (tr k ξ).xCurr - xStar‖ ^ 2
            ∂katyushaXMeasure k m b n p ≤ (75 / 4 / σ) * rInv ^ (k + 1) * Δ₀ := by
        linarith only [ihX, hp', show (15 / σ * Δ₀) * rInv ^ k = (15 / σ) * rInv ^ k * Δ₀ by ring,
          show (15 / σ * Δ₀) * ((5 / 4 : ℝ) * rInv ^ (k + 1)) =
            (75 / 4 / σ) * rInv ^ (k + 1) * Δ₀ by ring]
      have hnn : 0 ≤ rInv ^ (k + 1) * Δ₀ := mul_nonneg (pow_nonneg hrInv_pos.le _) hΔ₀_nn
      have h135 : (67.5 : ℝ) / σ * (rInv ^ (k + 1) * Δ₀) ≤ (68 / σ) * (rInv ^ (k + 1) * Δ₀) := by
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hσ_pos.le) hnn
      dsimp only [tr] at hm hX_succ_le hXk_step ⊢
      linarith only [hm, hX_succ_le, hXk_step, h135,
        show 2 * ((15 / σ) * rInv ^ (k + 1) * Δ₀) + 2 * ((75 / 4 / σ) * rInv ^ (k + 1) * Δ₀) =
          (67.5 : ℝ) / σ * (rInv ^ (k + 1) * Δ₀) by ring,
        show (68 / σ) * rInv ^ (k + 1) * Δ₀ = (68 / σ) * (rInv ^ (k + 1) * Δ₀) by ring]
    have hlyap_step := integral_mono
      (integrable_add_fn (hsucc_Δ.1.const_mul (2 / σ)) (hsucc_Q.1.const_mul ((1 + τ / 2) / 2)))
      (integrable_add_fn
        (integrable_add_fn
          ((integrable_add_fn (h_int_k.1.const_mul (2 / σ))
            (h_int_k.2.1.const_mul ((1 + τ / 2) / 2))).const_mul rInv)
          (h_int_k.2.2.2.const_mul (1 / (2 * σ) * J)))
        (hdisp_int.const_mul (12 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * J * η ^ 2 / σ)))
      (fun ξ₀ ↦ by
        dsimp only [ρ, J, σ, rInv]
        simpa only [tr, katyushaXTrace_snoc] using katyushaX_lyapunov_step_le P hη hηL hτ_pos hτ_le
          M hb ht₀ hα1 hα2 hp_eq hp_bound hρ hJρ (tr k ξ₀)
          (katyushaXTrace_sHat_mean P η hη.le τ α M b t₀ x0 k ξ₀) hxStar)
    rw [integral_add (hsucc_Δ.1.const_mul _) (hsucc_Q.1.const_mul _), integral_const_mul,
      integral_const_mul, ← hsucc_Δ.2, ← hsucc_Q.2,
      integral_add (integrable_add_fn ((integrable_add_fn (h_int_k.1.const_mul _)
        (h_int_k.2.1.const_mul _)).const_mul _) (h_int_k.2.2.2.const_mul _))
        (hdisp_int.const_mul _),
      integral_add ((integrable_add_fn (h_int_k.1.const_mul _)
        (h_int_k.2.1.const_mul _)).const_mul _) (h_int_k.2.2.2.const_mul _),
      integral_const_mul, integral_add (h_int_k.1.const_mul _) (h_int_k.2.1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hlyap_step
    have hr_ihΨ := mul_le_mul_of_nonneg_left ihΨ hrInv_pos.le
    have hZ_step_45 : (1 / (2 * σ)) * J * ∫ ξ, kxZOut η (tr k ξ) ∂katyushaXMeasure k m b n p ≤
        (45 * ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ) := by
      have hp' := mul_le_mul_of_nonneg_left (hpow_step k)
        (by positivity : 0 ≤ (72 * ρ ^ 2 * m * b / σ) * Δ₀)
      have hz1 : ∫ ξ, kxZOut η (tr k ξ) ∂katyushaXMeasure k m b n p ≤
          (90 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ := by
        linarith only [ihZ, hp',
          show (72 * ρ ^ 2 * m * b / σ) * rInv ^ k * Δ₀ =
            (72 * ρ ^ 2 * m * b / σ) * Δ₀ * rInv ^ k by ring,
          show (72 * ρ ^ 2 * m * b / σ) * Δ₀ * ((5 / 4 : ℝ) * rInv ^ (k + 1)) =
            (90 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ by ring]
      have hm := mul_le_mul_of_nonneg_left hz1 (by positivity : 0 ≤ (1 / (2 * σ)) * J)
      exact hm.trans_eq (by ring)
    have hdisp_step_13 : (12 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * J * η ^ 2 / σ) *
          ∫ ξ₀, ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
            TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2 ∂katyushaXMeasure k m b n p ≤
        (13 * ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ) := by
      have h12 : 12 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * J * η ^ 2 / σ ≤
          (3 / 16 : ℝ) * (ρ ^ 2 * m * b * J / σ) := by
        have hm := mul_le_mul_of_nonneg_left hb_bnd (by positivity : 0 ≤ (3 / 16 : ℝ) *
          ρ ^ 2 * m * J / σ)
        linarith only [hm,
          show (3 / 16 : ℝ) * ρ ^ 2 * m * J / σ * (64 * P.ℓ₁ * P.ℓ₂ * η ^ 2) =
            12 * ρ ^ 2 * m * P.ℓ₁ * P.ℓ₂ * J * η ^ 2 / σ by ring,
          show (3 / 16 : ℝ) * ρ ^ 2 * m * J / σ * (b : ℝ) =
            (3 / 16 : ℝ) * (ρ ^ 2 * m * b * J / σ) by ring]
      have h_nn : 0 ≤ (68 / σ) * rInv ^ (k + 1) * Δ₀ := by positivity
      have hm1 := mul_le_mul h12 hdisp_le (integral_nonneg fun _ ↦ sq_nonneg _)
        (by positivity : 0 ≤ (3 / 16 : ℝ) * (ρ ^ 2 * m * b * J / σ))
      have h51 : (51 / 4 : ℝ) * ((ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ)) ≤
          13 * ((ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith only [hm1, h51,
        show (3 / 16 : ℝ) * (ρ ^ 2 * m * b * J / σ) * ((68 / σ) * rInv ^ (k + 1) * Δ₀) =
          (51 / 4 : ℝ) * ((ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ)) by ring,
        show (13 * ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ) =
          13 * ((ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ)) by ring]
    have h58_64 : 58 * ((ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ)) ≤
        64 * ((ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ)) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have hΨ_succ : (2 / σ) * ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr (k + 1) ξ).yCurr) -
            compObj P xStar) ∂katyushaXMeasure (k + 1) m b n p +
          ((1 + τ / 2) / 2) * ∫ ξ, ‖xStar - TauCeti.finiteMean ℝ (tr (k + 1) ξ).qCurr‖ ^ 2
            ∂katyushaXMeasure (k + 1) m b n p ≤
        (13 / 4 + 64 * ((k + 1 : ℕ) : ℝ) * ρ ^ 2 * m * b * J / σ) *
          rInv ^ (k + 1) * (Δ₀ / σ) := by
      push_cast
      dsimp only [tr] at hlyap_step hr_ihΨ hZ_step_45 hdisp_step_13 ⊢
      linarith only [hlyap_step, hr_ihΨ, hZ_step_45, hdisp_step_13, h58_64,
        show rInv * ((13 / 4 + 64 * (k : ℝ) * ρ ^ 2 * m * b * J / σ) * rInv ^ k * (Δ₀ / σ)) =
          (13 / 4 + 64 * (k : ℝ) * ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ) by
            rw [pow_succ']; ring,
        show (45 * ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ) =
          45 * ((ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ)) by ring,
        show (13 * ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ) =
          13 * ((ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ)) by ring,
        show (13 / 4 + 64 * ((k : ℝ) + 1) * ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ) =
          (13 / 4 + 64 * (k : ℝ) * ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ) +
            64 * ((ρ ^ 2 * m * b * J / σ) * rInv ^ (k + 1) * (Δ₀ / σ)) by ring]
    have hK1_le : 64 * ((k + 1 : ℕ) : ℝ) * ρ ^ 2 * m * b * J / σ ≤ 2 / 3 := by
      have hk1_le_K : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hkK
      have h1 : 96 * ((k + 1 : ℕ) : ℝ) * ρ ^ 2 * m * b * J / σ ≤ 1 := by
        have ha := mul_le_mul_of_nonneg_right hk1_le_K (by positivity :
          0 ≤ 96 * ρ ^ 2 * m * b * J / σ)
        linarith only [ha, hKρ, show 96 * ((k + 1 : ℕ) : ℝ) * ρ ^ 2 * m * b * J / σ =
          ((k + 1 : ℕ) : ℝ) * (96 * ρ ^ 2 * m * b * J / σ) by ring,
          show 96 * (K : ℝ) * ρ ^ 2 * m * b * J / σ =
            (K : ℝ) * (96 * ρ ^ 2 * m * b * J / σ) by ring]
      have h23 : 64 * ((k + 1 : ℕ) : ℝ) * ρ ^ 2 * m * b * J / σ =
          (2 / 3 : ℝ) * (96 * ((k + 1 : ℕ) : ℝ) * ρ ^ 2 * m * b * J / σ) := by ring
      linarith only [h1, h23]
    have hΨ1_le4 : (2 / σ) * ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr (k + 1) ξ).yCurr) -
            compObj P xStar) ∂katyushaXMeasure (k + 1) m b n p +
          ((1 + τ / 2) / 2) * ∫ ξ, ‖xStar - TauCeti.finiteMean ℝ (tr (k + 1) ξ).qCurr‖ ^ 2
            ∂katyushaXMeasure (k + 1) m b n p ≤ (4 / σ) * rInv ^ (k + 1) * Δ₀ := by
      have h4 : 13 / 4 + 64 * ((k + 1 : ℕ) : ℝ) * ρ ^ 2 * m * b * J / σ ≤ 4 := by
        linarith only [hK1_le]
      have hfac := mul_le_mul_of_nonneg_right h4
        (mul_nonneg (pow_nonneg hrInv_pos.le (k + 1)) (div_nonneg hΔ₀_nn hσ_pos.le))
      linarith only [hΨ_succ, hfac, show 4 * (rInv ^ (k + 1) * (Δ₀ / σ)) =
        (4 / σ) * rInv ^ (k + 1) * Δ₀ by ring]
    have hΔ1_le : ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr (k + 1) ξ).yCurr) - compObj P xStar)
          ∂katyushaXMeasure (k + 1) m b n p ≤ 2 * rInv ^ (k + 1) * Δ₀ := by
      have hq_nn : 0 ≤ ((1 + τ / 2) / 2) * ∫ ξ, ‖xStar - TauCeti.finiteMean ℝ
          (tr (k + 1) ξ).qCurr‖ ^ 2 ∂katyushaXMeasure (k + 1) m b n p :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hle : (2 / σ) * ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr (k + 1) ξ).yCurr) -
            compObj P xStar) ∂katyushaXMeasure (k + 1) m b n p ≤ (4 / σ) * rInv ^ (k + 1) * Δ₀ := by
        linarith only [hΨ1_le4, hq_nn]
      have h2 := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ σ / 2)
      rwa [← mul_assoc, div_mul_div_comm, mul_comm σ 2, div_self (by positivity), one_mul,
        show (σ / 2) * ((4 / σ) * rInv ^ (k + 1) * Δ₀) = 2 * rInv ^ (k + 1) * Δ₀ by
          field_simp [hσ_pos.ne']; ring] at h2
    have hZ_step := integral_mono hsucc_Z.1
      (integrable_add_fn (h_int_k.2.2.2.const_mul (1 / 3 : ℝ))
        ((integrable_add_fn (integrable_add_fn (hsucc_Δ.1.const_mul (4 / σ))
          (hX_succ_int.const_mul 2)) hdisp_int).const_mul ((1 / 3 : ℝ) * ρ ^ 2 * m * b)))
      (fun ξ₀ ↦ by
        have hpt := katyushaXZOut_step_le P hη hηL hτ_pos hτ_le M hb ht₀ hα1 hα2 hp_eq
          hp_bound hρ hJρ hρ_tau (tr k ξ₀)
          (katyushaXTrace_sHat_mean P η hη.le τ α M b t₀ x0 k ξ₀)
        dsimp only at hpt
        have hy_disp_int : Integrable (fun e ↦ ‖TauCeti.finiteMean ℝ
            (katyushaXStep P η hη.le τ α M b t₀ (tr k ξ₀) e).yCurr -
              TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀))‖ ^ 2)
            (epochMeasure m b n p) :=
          (katyushaX_inner_step_integrable P hη hηL hα_pos τ M hb ht₀ hp_eq hp_bound hρ hJρ
            (tr k ξ₀) (katyushaXTrace_sHat_mean P η hη.le τ α M b t₀ x0 k ξ₀) xStar).2.2.1
        have hy_F_int : Integrable (fun e ↦ compObj P (TauCeti.finiteMean ℝ
            (katyushaXStep P η hη.le τ α M b t₀ (tr k ξ₀) e).yCurr) - compObj P xStar)
            (epochMeasure m b n p) :=
          (katyushaX_inner_step_integrable P hη hηL hα_pos τ M hb ht₀ hp_eq hp_bound hρ hJρ
            (tr k ξ₀) (katyushaXTrace_sHat_mean P η hη.le τ α M b t₀ x0 k ξ₀) xStar).1
        have hy_b : ∫ e, ‖TauCeti.finiteMean ℝ
              (katyushaXStep P η hη.le τ α M b t₀ (tr k ξ₀) e).yCurr -
                TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀))‖ ^ 2
              ∂epochMeasure m b n p ≤
            (4 / σ) * (∫ e, (compObj P (TauCeti.finiteMean ℝ
                (katyushaXStep P η hη.le τ α M b t₀ (tr k ξ₀) e).yCurr) - compObj P xStar)
                ∂epochMeasure m b n p) +
              2 * ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar‖ ^ 2 := by
          have := isProbabilityMeasure_epochMeasure m b P.hn p
          have hm := integral_mono hy_disp_int
            (integrable_add_fn (hy_F_int.const_mul (4 / σ))
              (integrable_const
                (2 * ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) - xStar‖ ^ 2)))
            (fun e ↦ by
              have h2 := norm_add_two_sq
                (TauCeti.finiteMean ℝ
                  (katyushaXStep P η hη.le τ α M b t₀ (tr k ξ₀) e).yCurr - xStar)
                (xStar - TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)))
              have hd := dist_sq_le_compObj_sub P hxStar
                (TauCeti.finiteMean ℝ (katyushaXStep P η hη.le τ α M b t₀ (tr k ξ₀) e).yCurr)
              rw [sub_add_sub_cancel, norm_sub_rev xStar] at h2
              dsimp only [σ]
              linarith only [h2, hd,
                show 2 * (2 / totalStrong P * (compObj P (TauCeti.finiteMean ℝ
                    (katyushaXStep P η hη.le τ α M b t₀ (tr k ξ₀) e).yCurr) - compObj P xStar)) =
                  (4 / totalStrong P) * (compObj P (TauCeti.finiteMean ℝ
                    (katyushaXStep P η hη.le τ α M b t₀ (tr k ξ₀) e).yCurr) -
                      compObj P xStar) by ring])
          rwa [integral_add (hy_F_int.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
        have hm := mul_le_mul_of_nonneg_left
          (add_le_add hy_b (le_refl
            (‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
              TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2)))
          (by positivity : 0 ≤ (1 / 3 : ℝ) * ρ ^ 2 * m * b)
        dsimp only [ρ, σ]
        simpa only [tr, katyushaXTrace_snoc] using
          hpt.2.trans (add_le_add (le_refl ((1 / 3 : ℝ) * kxZOut η (tr k ξ₀))) hm))
    rw [← hsucc_Z.2, integral_add (h_int_k.2.2.2.const_mul _)
        ((integrable_add_fn (integrable_add_fn (hsucc_Δ.1.const_mul _)
          (hX_succ_int.const_mul _)) hdisp_int).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_add (integrable_add_fn (hsucc_Δ.1.const_mul _) (hX_succ_int.const_mul _)) hdisp_int,
      integral_add (hsucc_Δ.1.const_mul _) (hX_succ_int.const_mul _),
      integral_const_mul, integral_const_mul, ← hsucc_Δ.2, ← hX_succ_eq] at hZ_step
    have hZ_part1 : (1 / 3 : ℝ) * ∫ ξ, kxZOut η (tr k ξ) ∂katyushaXMeasure k m b n p ≤
        (30 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ := by
      have hp' := mul_le_mul_of_nonneg_left (hpow_step k)
        (by positivity : 0 ≤ (72 * ρ ^ 2 * m * b / σ) * Δ₀)
      have hz1 : ∫ ξ, kxZOut η (tr k ξ) ∂katyushaXMeasure k m b n p ≤
          (90 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ := by
        linarith only [ihZ, hp',
          show (72 * ρ ^ 2 * m * b / σ) * rInv ^ k * Δ₀ =
            (72 * ρ ^ 2 * m * b / σ) * Δ₀ * rInv ^ k by ring,
          show (72 * ρ ^ 2 * m * b / σ) * Δ₀ * ((5 / 4 : ℝ) * rInv ^ (k + 1)) =
            (90 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ by ring]
      linarith only [mul_le_mul_of_nonneg_left hz1 (by norm_num : (0 : ℝ) ≤ 1 / 3),
        show (1 / 3 : ℝ) * ((90 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀) =
          (30 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ by ring]
    have hZ_part2 : (1 / 3 : ℝ) * ρ ^ 2 * m * b * ((4 / σ) * ∫ ξ, (compObj P
              (TauCeti.finiteMean ℝ (tr (k + 1) ξ).yCurr) - compObj P xStar)
            ∂katyushaXMeasure (k + 1) m b n p +
          2 * ∫ ξ, ‖TauCeti.finiteMean ℝ (tr (k + 1) ξ).xCurr - xStar‖ ^ 2
            ∂katyushaXMeasure (k + 1) m b n p +
          ∫ ξ₀, ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
            TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2 ∂katyushaXMeasure k m b n p) ≤
        (36 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ := by
      have ha := mul_le_mul_of_nonneg_left hΔ1_le (by positivity : 0 ≤ 4 / σ)
      have hb' := mul_le_mul_of_nonneg_left hX_succ_le (by norm_num : (0 : ℝ) ≤ 2)
      have hsum : (4 / σ) * ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr (k + 1) ξ).yCurr) -
              compObj P xStar) ∂katyushaXMeasure (k + 1) m b n p +
            2 * ∫ ξ, ‖TauCeti.finiteMean ℝ (tr (k + 1) ξ).xCurr - xStar‖ ^ 2
              ∂katyushaXMeasure (k + 1) m b n p +
            ∫ ξ₀, ‖TauCeti.finiteMean ℝ (katyushaXXNext P τ M (tr k ξ₀)) -
              TauCeti.finiteMean ℝ (tr k ξ₀).xCurr‖ ^ 2 ∂katyushaXMeasure k m b n p ≤
          (108 / σ) * rInv ^ (k + 1) * Δ₀ := by
        have hnn : 0 ≤ rInv ^ (k + 1) * Δ₀ := mul_nonneg (pow_nonneg hrInv_pos.le _) hΔ₀_nn
        have h106 : (106 : ℝ) / σ * (rInv ^ (k + 1) * Δ₀) ≤
            (108 : ℝ) / σ * (rInv ^ (k + 1) * Δ₀) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hσ_pos.le) hnn
        linarith only [ha, hb', hdisp_le, h106,
          show (4 / σ) * (2 * rInv ^ (k + 1) * Δ₀) +
              2 * ((15 / σ) * rInv ^ (k + 1) * Δ₀) + (68 / σ) * rInv ^ (k + 1) * Δ₀ =
            (106 : ℝ) / σ * (rInv ^ (k + 1) * Δ₀) by ring,
          show (108 / σ) * rInv ^ (k + 1) * Δ₀ = (108 : ℝ) / σ * (rInv ^ (k + 1) * Δ₀) by ring]
      have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1 / 3 : ℝ) * ρ ^ 2 * m * b)
      exact hm.trans_eq (by ring)
    have hZ_succ : ∫ ξ, kxZOut η (tr (k + 1) ξ) ∂katyushaXMeasure (k + 1) m b n p ≤
        (72 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ := by
      have h66 : (30 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ +
            (36 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ ≤
          (72 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ := by
        have hnn : 0 ≤ (ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ := by positivity
        linarith only [hnn,
          show (30 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ =
            30 * ((ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀) by ring,
          show (36 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ =
            36 * ((ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀) by ring,
          show (72 * ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ =
            72 * ((ρ ^ 2 * m * b * rInv ^ (k + 1) * Δ₀) / σ) by ring,
          show (ρ ^ 2 * m * b / σ) * rInv ^ (k + 1) * Δ₀ =
            (ρ ^ 2 * m * b * rInv ^ (k + 1) * Δ₀) / σ by ring]
      dsimp only [tr] at hZ_step hZ_part1 hZ_part2 ⊢
      linarith only [hZ_step, hZ_part1, hZ_part2, h66]
    exact ⟨hΨ_succ, hX_succ_le, hZ_succ⟩

end KatyushaXLinearConvergence

end Papers.arxiv_2402_02356

end
