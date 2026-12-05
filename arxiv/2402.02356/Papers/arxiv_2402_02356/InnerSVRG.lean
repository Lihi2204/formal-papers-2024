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

public import Papers.arxiv_2402_02356.Defs
public import Papers.arxiv_2402_02356.FastMix
public import Papers.arxiv_2402_02356.InnerSVRGConsensus
public import Papers.arxiv_2402_02356.InnerSVRGIntegrability
public import Papers.arxiv_2402_02356.InnerSVRGMeasures
public import Papers.arxiv_2402_02356.InnerSVRGTrace
public import Papers.arxiv_2402_02356.InnerSVRGVariance

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Inner SVRG Epoch Convergence and Exit-Consensus Bounds (`arXiv:2402.02356v1`)

Establishes `epochMeasure` integrability (`lemma_inner_integrable`), the main inner-loop
suboptimality lemma `lemma_inner`, and the epoch exit-consensus guarantee
`lemma_inner_exit_consensus`.

## Main declarations

* `integrable_epochMeasure_compObj_sub`, `integrable_epochMeasure_dist_sq`,
  `integrable_epochMeasure_disp_sq`, `integrable_epochMeasure_exit_consensus_sq`,
  `integrable_epochMeasure_inner_disp`, `lemma_inner_integrable`: `Integrable` guarantees under
  `epochMeasure m b n p` required by the outer-loop analyses.
* `lemma_inner` (`appendix.tex:458-519`): main inner-loop suboptimality bound under
  `epochMeasure m b n p`.
* `lemma_inner_exit_consensus` (`appendix.tex:690-693, 1244-1250`): expected exit consensus
  bound under `epochMeasure m b n p`.

## Source correspondence

* `appendix.tex:458-519`: `lemma_inner`.
* `appendix.tex:690-693, 1244-1250`: `lemma_inner_exit_consensus`.

## Formalization Notes

* Inherits the `σ_f = 0` repair (`totalStrong P` in `innerJ`) and off-consensus `P.ℓ₂²` repair
  from `InnerSVRGVariance.lean`, yielding `2 * innerJ` in place of `innerJ + 1 / (4 η m)` on
  `‖w0 - 1 w̄^0‖²` while preserving the `O(innerJ)` scaling absorbed by `16 b m η innerJ ρ² ≤ 1`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section InnerConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

private lemma integral_mean_innerW_succ_cast (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (M b : ℕ) (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (t : ℕ) (φ : H → ℝ) :
    ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        φ (TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) (t + 1)))
        ∂unifTapeMeasure (t + 1) m b n =
      ∫ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
        φ (TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) (t + 1)))
        ∂unifTapeMeasure (t + 2) m b n := by
  have hcongr : ∀ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
      innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) (t + 1) =
        innerW P η hη M b w0 sInit muVec (padTape P.hn fun j ↦ ξ j.castSucc) (t + 1) :=
    fun ξ ↦ (innerState_congr P η hη M b w0 sInit muVec (t + 1) fun a ha ↦ by
      rw [padTape_of_lt P.hn ξ (Nat.lt_succ_of_lt ha),
        padTape_of_lt P.hn (fun j ↦ ξ j.castSucc) ha]
      rfl).1
  have h := integral_unifTapeMeasure_castSucc (t + 1) m b P.hn
    (fun ξ₀ ↦ φ (TauCeti.finiteMean ℝ
      (innerW P η hη M b w0 sInit muVec (padTape P.hn ξ₀) (t + 1))))
  dsimp only at h
  have h2 : ∀ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
      φ (TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec
        (padTape P.hn fun s ↦ ξ s.castSucc) (t + 1))) =
      φ (TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) (t + 1))) :=
    fun ξ ↦ by rw [hcongr ξ]
  simp_rw [h2] at h
  exact h.symm

private lemma integrable_geom_iff {p : unitInterval} (hp : p ≠ 0) {D : ℕ → ℝ} :
    Integrable D (geometricMeasure p) ↔
      Summable fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * (p : ℝ) * ‖D n‖ := by
  have hmu : geometricMeasure p =
      Measure.sum fun n : ℕ ↦ geometricMeasure p {n} • Measure.dirac n :=
    (Measure.sum_smul_dirac (geometricMeasure p)).symm
  rw [hmu, integrable_sum_dirac_iff (fun n ↦ measure_ne_top _ _)]
  refine summable_congr fun n ↦ ?_
  have hnn : 0 ≤ (1 - (p : ℝ)) ^ n * (p : ℝ) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) p.2.1
  rw [geometricMeasure_singleton hp n, ENNReal.toReal_ofReal hnn]

private lemma integrable_succ_geom {p : unitInterval} (hp : p ≠ 0) {D : ℕ → ℝ}
    (hD : Integrable D (geometricMeasure p)) :
    Integrable (fun n : ℕ ↦ D (n + 1)) (geometricMeasure p) := by
  have hsum_D : Summable fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * (p : ℝ) * ‖D n‖ :=
    (integrable_geom_iff hp).mp hD
  refine (integrable_geom_iff hp).mpr ?_
  have hshift : Summable fun n : ℕ ↦ (1 - (p : ℝ)) ^ (n + 1) * (p : ℝ) * ‖D (n + 1)‖ :=
    (summable_nat_add_iff 1).mpr hsum_D
  by_cases hp1 : (p : ℝ) = 1
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [hp1, hn0]
  · have hpos : 0 < 1 - (p : ℝ) := sub_pos.mpr (lt_of_le_of_ne p.2.2 hp1)
    have hmul := hshift.mul_left (1 - (p : ℝ))⁻¹
    refine hmul.congr fun n ↦ ?_
    rw [pow_succ']
    field_simp [hpos.ne']

/-- Integrability of `compObj P (innerWMean ... ω) - compObj P u` under `epochMeasure m b n p`. -/
theorem integrable_epochMeasure_compObj_sub [CompleteSpace H] (P : ProblemSpec H m n)
    {η : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    {p : unitInterval} (hp : p ≠ 0)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (u : H) :
    Integrable (fun ω : EpochSample m b n ↦
      compObj P (innerWMean P η hη.le M b w0 sInit muVec ω) - compObj P u)
      (epochMeasure m b n p) := by
  have := isProbabilityMeasure_epochMeasure m b P.hn p
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_minimizer P
  have hZ_int := integrable_geometric_innerConsensusErr P hη hηL M hb w0 sInit muVec
    hmean_s hmean_mu hp hp_bound hρ hJρ
  have hU_int := integrable_geometric_innerWMean_dist_sq P hη hηL M hb w0 sInit muVec
    hmean_s hmean_mu hp hp_bound hρ hJρ xStar
  set ρ := fastMixRate P.hW_gm M
  set wBar0 := TauCeti.finiteMean ℝ w0
  set r : ℝ := (1 + 7 * (p : ℝ) / 8) / (1 - (p : ℝ) / 8)
  set C : ℝ := (12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b) +
      48 * innerJ P b η * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) *
      ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ wBar0)‖ ^ 2 +
    (15 / 32 : ℝ) * ((p : ℝ) / η) * ‖wBar0 - xStar‖ ^ 2
  set Φ := fun k : ℕ ↦ ((1 - (p : ℝ) / 8) / (2 * η)) *
    (∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
      ‖xStar - TauCeti.finiteMean ℝ
        (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k)‖ ^ 2
      ∂unifTapeMeasure (k + 1) m b n) +
    2 * innerJ P b η * innerConsensusErr P η hη.le M b w0 sInit muVec k
  have hΦ_int : Integrable Φ (geometricMeasure p) :=
    (hU_int.const_mul _).add (hZ_int.const_mul _)
  have hr_nn : 0 ≤ r := by
    have : 0 < 1 - (p : ℝ) / 8 := by linarith [p.2.2]
    have : 0 ≤ 1 + 7 * (p : ℝ) / 8 := by linarith [p.2.1]
    positivity
  have hG_int : Integrable (fun t : ℕ ↦
      ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖compObj P (innerWMean P η hη.le M b w0 sInit muVec ⟨t, ξ⟩) - compObj P xStar‖
        ∂unifTapeMeasure (t + 1) m b n) (geometricMeasure p) := by
    refine ((hΦ_int.const_mul r).add (integrable_const C)).mono'
      MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ ?_)
    have hstep := inner_step_potential_le P hη hηL M hb w0 sInit muVec hmean_s hmean_mu
      hp hp_bound hρ hJρ xStar hxStar t
    dsimp only at hstep
    have hnn_int : 0 ≤ ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖compObj P (innerWMean P η hη.le M b w0 sInit muVec ⟨t, ξ⟩) - compObj P xStar‖
        ∂unifTapeMeasure (t + 1) m b n := integral_nonneg fun _ ↦ norm_nonneg _
    have heq_norm : (∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖compObj P (innerWMean P η hη.le M b w0 sInit muVec ⟨t, ξ⟩) - compObj P xStar‖
        ∂unifTapeMeasure (t + 1) m b n) =
        ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
          (compObj P (TauCeti.finiteMean ℝ
            (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1))) - compObj P xStar)
          ∂unifTapeMeasure (t + 1) m b n := by
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [innerWMean_def, innerWExit_def]
      exact Real.norm_of_nonneg (sub_nonneg.mpr (hxStar (mem_univ _)))
    rw [Real.norm_of_nonneg hnn_int, heq_norm]
    have hΦ1_nn : 0 ≤ Φ (t + 1) := by
      have h1p8_nn : 0 ≤ (1 - (p : ℝ) / 8) / (2 * η) := by
        have : 0 ≤ 1 - (p : ℝ) / 8 := by linarith [p.2.2]
        positivity
      have hJ_pos : 0 < innerJ P b η := innerJ_pos P b hη
      have hU1_nn : 0 ≤ ∫ ξ : Fin (t + 1 + 1) → Fin m → Fin b → Fin n,
          ‖xStar - TauCeti.finiteMean ℝ
            (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1))‖ ^ 2
          ∂unifTapeMeasure (t + 1 + 1) m b n := integral_nonneg fun _ ↦ sq_nonneg _
      have hZ1_nn : 0 ≤ innerConsensusErr P η hη.le M b w0 sInit muVec (t + 1) :=
        innerConsensusErr_nonneg ..
      dsimp only [Φ]
      positivity
    dsimp only [Pi.add_apply]
    dsimp only [Φ, r, C, ρ, wBar0] at hΦ1_nn ⊢
    linarith [hstep.2.2.2]
  have hx_epoch : Integrable (fun ω : EpochSample m b n ↦
      compObj P (innerWMean P η hη.le M b w0 sInit muVec ω) - compObj P xStar)
      (epochMeasure m b n p) :=
    (integrable_epochMeasure_iff_geometric P.hn p _).mpr hG_int
  have hid : (fun ω : EpochSample m b n ↦
        compObj P (innerWMean P η hη.le M b w0 sInit muVec ω) - compObj P u) =
      fun ω ↦ (compObj P (innerWMean P η hη.le M b w0 sInit muVec ω) - compObj P xStar) +
        (compObj P xStar - compObj P u) := by
    ext ω; ring
  rw [hid]
  exact hx_epoch.add (integrable_const _)

/-- Integrability of `‖u - innerWMean ... ω‖²` under `epochMeasure m b n p` for any `u : H`. -/
theorem integrable_epochMeasure_dist_sq [CompleteSpace H] (P : ProblemSpec H m n)
    {η : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    {p : unitInterval} (hp : p ≠ 0)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (u : H) :
    Integrable (fun ω : EpochSample m b n ↦
      ‖u - innerWMean P η hη.le M b w0 sInit muVec ω‖ ^ 2) (epochMeasure m b n p) := by
  have hint := integrable_succ_geom hp (integrable_geometric_innerWMean_dist_sq P hη hηL M hb
    w0 sInit muVec hmean_s hmean_mu hp hp_bound hρ hJρ u)
  refine (integrable_epochMeasure_iff_geometric P.hn p (fun ω : EpochSample m b n ↦
    ‖u - innerWMean P η hη.le M b w0 sInit muVec ω‖ ^ 2)).mpr ?_
  refine hint.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [← integral_mean_innerW_succ_cast P η hη.le M b w0 sInit muVec t (fun y ↦ ‖u - y‖ ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [innerWMean_def, innerWExit_def]
  exact (Real.norm_of_nonneg (sq_nonneg _)).symm

/-- Integrability of `‖innerWMean ... ω - w̄^0‖²` under `epochMeasure m b n p`. -/
theorem integrable_epochMeasure_disp_sq [CompleteSpace H] (P : ProblemSpec H m n)
    {η : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    {p : unitInterval} (hp : p ≠ 0)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1) :
    Integrable (fun ω : EpochSample m b n ↦
      ‖innerWMean P η hη.le M b w0 sInit muVec ω - TauCeti.finiteMean ℝ w0‖ ^ 2)
      (epochMeasure m b n p) := by
  have hint := integrable_epochMeasure_dist_sq P hη hηL M hb w0 sInit muVec
    hmean_s hmean_mu hp hp_bound hρ hJρ (TauCeti.finiteMean ℝ w0)
  refine hint.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [norm_sub_rev]

/-- Integrability of exit consensus error `‖w^{T+1} - 1 w̄^{T+1}‖²` under `epochMeasure m b n p`. -/
theorem integrable_epochMeasure_exit_consensus_sq [CompleteSpace H] (P : ProblemSpec H m n)
    {η : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    {p : unitInterval} (hp : p ≠ 0)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1) :
    Integrable (fun ω : EpochSample m b n ↦
      ‖innerWExit P η hη.le M b w0 sInit muVec ω -
        WithLp.toLp 2 (fun _ : Fin m ↦ innerWMean P η hη.le M b w0 sInit muVec ω)‖ ^ 2)
      (epochMeasure m b n p) := by
  have hZ_int := integrable_geometric_innerConsensusErr P hη hηL M hb w0 sInit muVec
    hmean_s hmean_mu hp hp_bound hρ hJρ
  set ρ := fastMixRate P.hW_gm M
  refine (integrable_epochMeasure_iff_geometric P.hn p _).mpr ?_
  refine (hZ_int.const_mul (8 * ρ ^ 2)).mono'
    MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ ?_)
  have := isProbabilityMeasure_unifTapeMeasure (t + 1) m b P.hn
  have hnn : 0 ≤ ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
      ‖‖innerWExit P η hη.le M b w0 sInit muVec ⟨t, ξ⟩ -
        WithLp.toLp 2 (fun _ : Fin m ↦
          innerWMean P η hη.le M b w0 sInit muVec ⟨t, ξ⟩)‖ ^ 2‖
      ∂unifTapeMeasure (t + 1) m b n := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnn]
  have heq : (∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
      ‖‖innerWExit P η hη.le M b w0 sInit muVec ⟨t, ξ⟩ -
        WithLp.toLp 2 (fun _ : Fin m ↦
          innerWMean P η hη.le M b w0 sInit muVec ⟨t, ξ⟩)‖ ^ 2‖
      ∂unifTapeMeasure (t + 1) m b n) =
      ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) -
          WithLp.toLp 2 (fun _ : Fin m ↦
            TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec
              (padTape P.hn ξ) (t + 1)))‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [innerWMean_def, innerWExit_def]
    exact Real.norm_of_nonneg (sq_nonneg _)
  rw [heq]
  have hm := integral_mono (μ := unifTapeMeasure (t + 1) m b n)
    Integrable.of_finite Integrable.of_finite
    (fun ξ : Fin (t + 1) → Fin m → Fin b → Fin n ↦
      innerW_consensus_sq_le P hη M b w0 sInit muVec (padTape P.hn ξ) t)
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul] at hm
  rw [innerConsensusErr_def, integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul]
  linarith

/-- Integrability of `⟪w̄^0 - u, w̄^0 - innerWMean ... ω⟫` under `epochMeasure m b n p`. -/
theorem integrable_epochMeasure_inner_disp [CompleteSpace H] (P : ProblemSpec H m n)
    {η : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    {p : unitInterval} (hp : p ≠ 0)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (u : H) :
    Integrable (fun ω : EpochSample m b n ↦
      ⟪TauCeti.finiteMean ℝ w0 - u,
        TauCeti.finiteMean ℝ w0 - innerWMean P η hη.le M b w0 sInit muVec ω⟫)
      (epochMeasure m b n p) := by
  have := isProbabilityMeasure_epochMeasure m b P.hn p
  have hdisp_int := integrable_succ_geom hp (integrable_geometric_innerWMean_disp_sq P hη hηL M hb
    w0 sInit muVec hmean_s hmean_mu hp hp_bound hρ hJρ)
  refine (integrable_epochMeasure_iff_geometric P.hn p _).mpr ?_
  refine ((integrable_const (2⁻¹ * ‖TauCeti.finiteMean ℝ w0 - u‖ ^ 2)).add
      (hdisp_int.const_mul (1 / 2 : ℝ))).mono'
    MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ ?_)
  have := isProbabilityMeasure_unifTapeMeasure (t + 1) m b P.hn
  have hnn : 0 ≤ ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
      ‖⟪TauCeti.finiteMean ℝ w0 - u,
        TauCeti.finiteMean ℝ w0 - innerWMean P η hη.le M b w0 sInit muVec ⟨t, ξ⟩⟫‖
      ∂unifTapeMeasure (t + 1) m b n := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnn]
  have hpt : ∀ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
      ‖⟪TauCeti.finiteMean ℝ w0 - u,
          TauCeti.finiteMean ℝ w0 - innerWMean P η hη.le M b w0 sInit muVec ⟨t, ξ⟩⟫‖ ≤
        2⁻¹ * ‖TauCeti.finiteMean ℝ w0 - u‖ ^ 2 +
        (1 / 2 : ℝ) * ‖TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1)) -
          TauCeti.finiteMean ℝ w0‖ ^ 2 := fun ξ ↦ by
    have hcs := abs_real_inner_le_norm (TauCeti.finiteMean ℝ w0 - u)
      (TauCeti.finiteMean ℝ w0 - innerWMean P η hη.le M b w0 sInit muVec ⟨t, ξ⟩)
    have hid : innerWMean P η hη.le M b w0 sInit muVec ⟨t, ξ⟩ =
        TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1)) := by
      rw [innerWMean_def, innerWExit_def]
    rw [hid, norm_sub_rev (TauCeti.finiteMean ℝ w0)
      (TauCeti.finiteMean ℝ
        (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1)))] at hcs
    rw [Real.norm_eq_abs, hid]
    set a := ‖TauCeti.finiteMean ℝ w0 - u‖
    set b' := ‖TauCeti.finiteMean ℝ
      (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1)) - TauCeti.finiteMean ℝ w0‖
    have hsq : 0 ≤ (a - b') ^ 2 := sq_nonneg _
    have hexp : (a - b') ^ 2 = a ^ 2 - 2 * (a * b') + b' ^ 2 := by ring
    linarith [hcs, hsq, hexp]
  have hm := integral_mono (μ := unifTapeMeasure (t + 1) m b n)
    Integrable.of_finite Integrable.of_finite hpt
  rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
    probReal_univ, one_smul, integral_const_mul,
    integral_mean_innerW_succ_cast P η hη.le M b w0 sInit muVec t
      (fun y ↦ ‖y - TauCeti.finiteMean ℝ w0‖ ^ 2)] at hm
  dsimp only [Pi.add_apply]
  exact hm

/-- Bundled `epochMeasure` integrability theorem for all quantities appearing in outer-loop
analyses (`compObj`, distance squared, displacement squared, exit consensus, and inner product). -/
theorem lemma_inner_integrable [CompleteSpace H] (P : ProblemSpec H m n)
    {η : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    {p : unitInterval} (hp : p ≠ 0)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (u : H) :
    Integrable (fun ω : EpochSample m b n ↦
        compObj P (innerWMean P η hη.le M b w0 sInit muVec ω) - compObj P u)
        (epochMeasure m b n p) ∧
      Integrable (fun ω : EpochSample m b n ↦
        ‖u - innerWMean P η hη.le M b w0 sInit muVec ω‖ ^ 2) (epochMeasure m b n p) ∧
      Integrable (fun ω : EpochSample m b n ↦
        ‖innerWMean P η hη.le M b w0 sInit muVec ω - TauCeti.finiteMean ℝ w0‖ ^ 2)
        (epochMeasure m b n p) ∧
      Integrable (fun ω : EpochSample m b n ↦
        ‖innerWExit P η hη.le M b w0 sInit muVec ω -
          WithLp.toLp 2 (fun _ : Fin m ↦ innerWMean P η hη.le M b w0 sInit muVec ω)‖ ^ 2)
        (epochMeasure m b n p) ∧
      Integrable (fun ω : EpochSample m b n ↦
        ⟪TauCeti.finiteMean ℝ w0 - u,
          TauCeti.finiteMean ℝ w0 - innerWMean P η hη.le M b w0 sInit muVec ω⟫)
        (epochMeasure m b n p) :=
  ⟨integrable_epochMeasure_compObj_sub P hη hηL M hb w0 sInit muVec hmean_s hmean_mu
      hp hp_bound hρ hJρ u,
    integrable_epochMeasure_dist_sq P hη hηL M hb w0 sInit muVec hmean_s hmean_mu
      hp hp_bound hρ hJρ u,
    integrable_epochMeasure_disp_sq P hη hηL M hb w0 sInit muVec hmean_s hmean_mu
      hp hp_bound hρ hJρ,
    integrable_epochMeasure_exit_consensus_sq P hη hηL M hb w0 sInit muVec hmean_s hmean_mu
      hp hp_bound hρ hJρ,
    integrable_epochMeasure_inner_disp P hη hηL M hb w0 sInit muVec hmean_s hmean_mu
      hp hp_bound hρ hJρ u⟩

/-- **Main Inner-Loop Suboptimality Lemma (`appendix.tex:458-519`, `lemma_inner`)**:
expected composite suboptimality after a `Geom(p)`-length inner epoch (`p = t₀⁻¹`) under
`epochMeasure m b n p`. -/
theorem lemma_inner [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀)
    {p : unitInterval} (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    (u : H) :
    let wBar0 := TauCeti.finiteMean ℝ w0
    let wExitBar := innerWMean P η hη.le M b w0 sInit muVec
    ∫ ω : EpochSample m b n, (compObj P (wExitBar ω) - compObj P u) ∂epochMeasure m b n p ≤
      -((4 * η * (t₀ : ℝ))⁻¹) *
          ∫ ω, ‖wExitBar ω - wBar0‖ ^ 2 ∂epochMeasure m b n p +
        ((t₀ : ℝ) * η)⁻¹ *
          ∫ ω, ⟪wBar0 - u, wBar0 - wExitBar ω⟫ ∂epochMeasure m b n p -
        (totalStrong P / 8) *
          ∫ ω, ‖u - wExitBar ω‖ ^ 2 ∂epochMeasure m b n p +
        2 * innerJ P b η *
          ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ wBar0)‖ ^ 2 +
        innerJ P b η * η ^ 2 *
          ‖sInit - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sInit)‖ ^ 2 := by
  intro wBar0 wExitBar
  have := isProbabilityMeasure_epochMeasure m b P.hn p
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hp_pos : 0 < (p : ℝ) := by rw [hp_eq]; positivity
  have hp : p ≠ 0 := fun h ↦ hp_pos.ne' (by simp [h])
  have hp_bound' : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ) := by
    rw [hp_eq]
    have hm := mul_le_mul_of_nonneg_right hp_bound (inv_nonneg.mpr ht₀_pos.le)
    refine (hm.trans_eq' ?_).trans_eq (by ring)
    field_simp [ht₀_pos.ne']
  have hZ_int := integrable_geometric_innerConsensusErr P hη hηL M hb w0 sInit muVec
    hmean_s hmean_mu hp hp_bound' hρ hJρ
  have hU_int := integrable_geometric_innerWMean_dist_sq P hη hηL M hb w0 sInit muVec
    hmean_s hmean_mu hp hp_bound' hρ hJρ u
  have hD_int := integrable_geometric_innerWMean_disp_sq P hη hηL M hb w0 sInit muVec
    hmean_s hmean_mu hp hp_bound' hρ hJρ
  have hU1_int := integrable_succ_geom hp hU_int
  have hD1_int := integrable_succ_geom hp hD_int
  have hcomp_epoch_int := integrable_epochMeasure_compObj_sub P hη hηL M hb w0 sInit muVec
    hmean_s hmean_mu hp hp_bound' hρ hJρ u
  have hdist_epoch_int := integrable_epochMeasure_dist_sq P hη hηL M hb w0 sInit muVec
    hmean_s hmean_mu hp hp_bound' hρ hJρ u
  have hdisp_epoch_int := integrable_epochMeasure_disp_sq P hη hηL M hb w0 sInit muVec
    hmean_s hmean_mu hp hp_bound' hρ hJρ
  have hinner_epoch_int := integrable_epochMeasure_inner_disp P hη hηL M hb w0 sInit muVec
    hmean_s hmean_mu hp hp_bound' hρ hJρ u
  set ρ := fastMixRate P.hW_gm M
  set G : ℕ → ℝ := fun t ↦ ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
    (compObj P (TauCeti.finiteMean ℝ
      (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1))) - compObj P u)
    ∂unifTapeMeasure (t + 1) m b n
  set U : ℕ → ℝ := fun k ↦ ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
    ‖u - TauCeti.finiteMean ℝ
      (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k)‖ ^ 2
    ∂unifTapeMeasure (k + 1) m b n
  set D : ℕ → ℝ := fun k ↦ ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
    ‖TauCeti.finiteMean ℝ
      (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k) - wBar0‖ ^ 2
    ∂unifTapeMeasure (k + 1) m b n
  set Z := innerConsensusErr P η hη.le M b w0 sInit muVec
  have hG_int : Integrable G (geometricMeasure p) := by
    have hnorm := (integrable_epochMeasure_iff_geometric P.hn p _).mp hcomp_epoch_int
    refine hnorm.mono' MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ ?_)
    have hG_eq : G t = ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        (compObj P (innerWMean P η hη.le M b w0 sInit muVec ⟨t, ξ⟩) - compObj P u)
        ∂unifTapeMeasure (t + 1) m b n := by
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [innerWMean_def, innerWExit_def]
    rw [hG_eq]
    exact norm_integral_le_integral_norm _
  have hstep : ∀ t : ℕ, G t ≤ (12 * η * P.ℓ₁ * P.ℓ₂ / b) * D t + U t / (2 * η) -
      (1 / (2 * η) + totalStrong P / 8) * U (t + 1) + innerJ P b η * Z t +
      (12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) *
        ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ wBar0)‖ ^ 2 := fun t ↦ by
    have hd := inner_step_descent_le P hη hηL M hb w0 sInit muVec hmean_s hmean_mu u t
    dsimp only at hd
    have hcast := integral_mean_innerW_succ_cast P η hη.le M b w0 sInit muVec t
      (fun y ↦ ‖u - y‖ ^ 2)
    rwa [hcast] at hd
  have hrhs_int : Integrable (fun t : ℕ ↦
      (12 * η * P.ℓ₁ * P.ℓ₂ / b) * D t + U t / (2 * η) -
        (1 / (2 * η) + totalStrong P / 8) * U (t + 1) + innerJ P b η * Z t +
        (12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) *
          ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ wBar0)‖ ^ 2) (geometricMeasure p) :=
    ((((hD_int.const_mul _).add (hU_int.div_const _)).sub (hU1_int.const_mul _)).add
      (hZ_int.const_mul _)).add (integrable_const _)
  have hint := integral_mono hG_int hrhs_int hstep
  have hint_rhs :
      ∫ t : ℕ, ((12 * η * P.ℓ₁ * P.ℓ₂ / b) * D t + U t / (2 * η) -
          (1 / (2 * η) + totalStrong P / 8) * U (t + 1) + innerJ P b η * Z t +
          (12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) *
            ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ wBar0)‖ ^ 2) ∂geometricMeasure p =
        (12 * η * P.ℓ₁ * P.ℓ₂ / b) * ∫ t, D t ∂geometricMeasure p +
          (∫ t, U t ∂geometricMeasure p) / (2 * η) -
          (1 / (2 * η) + totalStrong P / 8) * ∫ t, U (t + 1) ∂geometricMeasure p +
          innerJ P b η * ∫ t, Z t ∂geometricMeasure p +
          (12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) *
            ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ wBar0)‖ ^ 2 := by
    have h1 : Integrable (fun t : ℕ ↦ (12 * η * P.ℓ₁ * P.ℓ₂ / b) * D t + U t / (2 * η) -
        (1 / (2 * η) + totalStrong P / 8) * U (t + 1) + innerJ P b η * Z t)
        (geometricMeasure p) :=
      (((hD_int.const_mul _).add (hU_int.div_const _)).sub (hU1_int.const_mul _)).add
        (hZ_int.const_mul _)
    have h2 : Integrable (fun t : ℕ ↦ (12 * η * P.ℓ₁ * P.ℓ₂ / b) * D t + U t / (2 * η) -
        (1 / (2 * η) + totalStrong P / 8) * U (t + 1)) (geometricMeasure p) :=
      ((hD_int.const_mul _).add (hU_int.div_const _)).sub (hU1_int.const_mul _)
    have h3 : Integrable (fun t : ℕ ↦ (12 * η * P.ℓ₁ * P.ℓ₂ / b) * D t + U t / (2 * η))
        (geometricMeasure p) :=
      (hD_int.const_mul _).add (hU_int.div_const _)
    rw [integral_add h1 (integrable_const _), integral_add h2 (hZ_int.const_mul _),
      integral_sub h3 (hU1_int.const_mul _),
      integral_add (hD_int.const_mul _) (hU_int.div_const _),
      integral_const_mul, integral_div, integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul]
  rw [hint_rhs] at hint
  have hgeom_D := geometricMeasure_integral_eq hp hD_int
  have hD0 : D 0 = 0 := by simp [D, innerW_zero, wBar0]
  change _ = (1 - (p : ℝ)) * _ + (p : ℝ) * D 0 at hgeom_D
  rw [hD0, mul_zero, add_zero] at hgeom_D
  have hgeom_U := geometricMeasure_integral_eq hp hU_int
  have hU0 : U 0 = ‖u - wBar0‖ ^ 2 := by
    have := isProbabilityMeasure_unifTapeMeasure (0 + 1) m b P.hn
    dsimp only [U, wBar0]
    simp_rw [innerW_zero]
    rw [integral_const, probReal_univ, one_smul]
  change _ = (1 - (p : ℝ)) * _ + (p : ℝ) * U 0 at hgeom_U
  rw [hU0] at hgeom_U
  have hL_eq : ∫ ω : EpochSample m b n,
      (compObj P (wExitBar ω) - compObj P u) ∂epochMeasure m b n p =
      ∫ t, G t ∂geometricMeasure p := by
    rw [integral_epochMeasure_eq_geometric P.hn p hcomp_epoch_int]
    refine integral_congr_ae (ae_of_all _ fun t ↦ integral_congr_ae (ae_of_all _ fun ξ ↦ ?_))
    dsimp only [wExitBar]
    rw [innerWMean_def, innerWExit_def]
  have hU1_eq : ∫ ω : EpochSample m b n, ‖u - wExitBar ω‖ ^ 2 ∂epochMeasure m b n p =
      ∫ t, U (t + 1) ∂geometricMeasure p := by
    rw [integral_epochMeasure_eq_geometric P.hn p hdist_epoch_int]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only [U]
    rw [← integral_mean_innerW_succ_cast P η hη.le M b w0 sInit muVec t (fun y ↦ ‖u - y‖ ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [wExitBar]
    rw [innerWMean_def, innerWExit_def]
  have hD1_eq : ∫ ω : EpochSample m b n, ‖wExitBar ω - wBar0‖ ^ 2 ∂epochMeasure m b n p =
      ∫ t, D (t + 1) ∂geometricMeasure p := by
    rw [integral_epochMeasure_eq_geometric P.hn p hdisp_epoch_int]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only [D]
    rw [← integral_mean_innerW_succ_cast P η hη.le M b w0 sInit muVec t
      (fun y ↦ ‖y - wBar0‖ ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only [wExitBar]
    rw [innerWMean_def, innerWExit_def]
  have hZ_lem := mul_le_mul_of_nonneg_left
    (inner_lemma_1 P hη M hb w0 sInit muVec hp hρ hZ_int hD_int)
    (innerJ_pos P b hη).le
  have hinner_id : 2 * ∫ ω, ⟪wBar0 - u, wBar0 - wExitBar ω⟫ ∂epochMeasure m b n p -
        ∫ ω, ‖wExitBar ω - wBar0‖ ^ 2 ∂epochMeasure m b n p =
      ‖u - wBar0‖ ^ 2 - ∫ ω, ‖u - wExitBar ω‖ ^ 2 ∂epochMeasure m b n p := by
    have hpt : ∀ ω : EpochSample m b n,
        2 * ⟪wBar0 - u, wBar0 - wExitBar ω⟫ - ‖wExitBar ω - wBar0‖ ^ 2 =
          ‖u - wBar0‖ ^ 2 - ‖u - wExitBar ω‖ ^ 2 := fun ω ↦ by
      have hid : u - wExitBar ω = (u - wBar0) + (wBar0 - wExitBar ω) := by abel
      rw [hid, norm_add_sq_real]
      have hneg : ⟪u - wBar0, wBar0 - wExitBar ω⟫ = -⟪wBar0 - u, wBar0 - wExitBar ω⟫ := by
        rw [show u - wBar0 = -(wBar0 - u) by abel, inner_neg_left]
      rw [hneg, norm_sub_rev (wExitBar ω) wBar0]
      ring
    have h1 := integral_congr_ae (ae_of_all (epochMeasure m b n p) hpt)
    rw [integral_sub (hinner_epoch_int.const_mul 2) hdisp_epoch_int,
      integral_const_mul,
      integral_sub (integrable_const _) hdist_epoch_int,
      integral_const, probReal_univ, one_smul] at h1
    exact h1
  have hU_diff_rew : (∫ t, U t ∂geometricMeasure p) / (2 * η) -
        (1 / (2 * η) + totalStrong P / 8) * ∫ t, U (t + 1) ∂geometricMeasure p =
      ((t₀ : ℝ) * η)⁻¹ * ∫ ω, ⟪wBar0 - u, wBar0 - wExitBar ω⟫ ∂epochMeasure m b n p -
        (2 * η * (t₀ : ℝ))⁻¹ * ∫ ω, ‖wExitBar ω - wBar0‖ ^ 2 ∂epochMeasure m b n p -
        (totalStrong P / 8) * ∫ ω, ‖u - wExitBar ω‖ ^ 2 ∂epochMeasure m b n p := by
    have heq1 : (∫ t, U t ∂geometricMeasure p) / (2 * η) -
          (1 / (2 * η)) * ∫ t, U (t + 1) ∂geometricMeasure p =
        ((p : ℝ) / (2 * η)) * (‖u - wBar0‖ ^ 2 -
          ∫ ω, ‖u - wExitBar ω‖ ^ 2 ∂epochMeasure m b n p) := by
      rw [hU1_eq, hgeom_U]
      field_simp [hη.ne']
      ring
    have heq2 : ((p : ℝ) / (2 * η)) * (‖u - wBar0‖ ^ 2 -
          ∫ ω, ‖u - wExitBar ω‖ ^ 2 ∂epochMeasure m b n p) =
        ((t₀ : ℝ) * η)⁻¹ * ∫ ω, ⟪wBar0 - u, wBar0 - wExitBar ω⟫ ∂epochMeasure m b n p -
          (2 * η * (t₀ : ℝ))⁻¹ * ∫ ω, ‖wExitBar ω - wBar0‖ ^ 2 ∂epochMeasure m b n p := by
      rw [← hinner_id, hp_eq]
      field_simp [hη.ne', ht₀_pos.ne']
    rw [hU1_eq]
    linarith [heq1, heq2]
  have h1p_pos : 0 < 1 + (p : ℝ) := by linarith [p.2.1]
  have hc1 : 2 * (p : ℝ) / (1 + (p : ℝ)) ≤ 1 := by rw [div_le_one h1p_pos]; linarith [p.2.2]
  have hc2 : 2 * (1 - (p : ℝ)) / (1 + (p : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ h1p_pos]; linarith [p.2.1]
  have hc3 : 2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) / (1 + (p : ℝ)) ≤ 4 := by
    rw [div_le_iff₀ h1p_pos]
    have hp_sq : (p : ℝ) ^ 2 ≤ (p : ℝ) := by
      rw [sq]; exact mul_le_of_le_one_left p.2.1 p.2.2
    have hexp : 2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) = 4 - 6 * (p : ℝ) + 2 * (p : ℝ) ^ 2 := by ring
    linarith [hexp, hp_sq, p.2.1]
  have hD1_nn : 0 ≤ ∫ t, D (t + 1) ∂geometricMeasure p :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hcD_var : (12 * η * P.ℓ₁ * P.ℓ₂ / b) * (1 - (p : ℝ)) ≤ 3 / (16 * η * t₀) := by
    have h1 : 12 * η * P.ℓ₁ * P.ℓ₂ / b ≤ 3 / (16 * η * t₀) := by
      have hid : 12 * η * P.ℓ₁ * P.ℓ₂ / b =
          (3 / (16 * η * t₀ * b)) * (64 * P.ℓ₁ * P.ℓ₂ * t₀ * η ^ 2) := by
        field_simp [hη.ne', ht₀_pos.ne', hb_pos.ne']
        ring
      have hid2 : (3 / (16 * η * t₀ * b)) * (b : ℝ) = 3 / (16 * η * t₀) := by
        field_simp [hη.ne', ht₀_pos.ne', hb_pos.ne']
      rw [hid, ← hid2]
      exact mul_le_mul_of_nonneg_left hp_bound (by positivity)
    have hnn : 0 ≤ 12 * η * P.ℓ₁ * P.ℓ₂ / b := by
      have hℓ₁ : 0 ≤ P.ℓ₁ := P.hℓ₁_nonneg
      have hℓ₂ : 0 ≤ P.ℓ₂ := P.hℓ₂_pos.le
      positivity
    exact (mul_le_of_le_one_right hnn (sub_le_self _ p.2.1)).trans h1
  have hcD_cons : innerJ P b η * ((2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) / (1 + (p : ℝ))) *
      (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m)) ≤ 3 / (64 * η * t₀) := by
    have hJ_pos := innerJ_pos P b hη
    have hℓ₁ : 0 ≤ P.ℓ₁ := P.hℓ₁_nonneg
    have hℓ₂ : 0 ≤ P.ℓ₂ := P.hℓ₂_pos.le
    have h1 : innerJ P b η * ((2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) / (1 + (p : ℝ))) *
        (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m)) ≤
        48 * innerJ P b η * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m := by
      have hm := mul_le_mul_of_nonneg_right hc3
        (by positivity : 0 ≤ 12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m)
      have hm2 := mul_le_mul_of_nonneg_left hm hJ_pos.le
      linarith
    have h2 : 48 * innerJ P b η * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m ≤ 3 / (64 * η * t₀) := by
      have hid : 48 * innerJ P b η * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m =
          (16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * ρ ^ 2) *
            ((3 / (64 * η * t₀ * b)) * (64 * P.ℓ₁ * P.ℓ₂ * t₀ * η ^ 2)) := by
        field_simp [hη.ne', ht₀_pos.ne', hb_pos.ne', hm_pos.ne']
        ring
      have h3 : (3 / (64 * η * t₀ * b)) * (64 * P.ℓ₁ * P.ℓ₂ * t₀ * η ^ 2) ≤ 3 / (64 * η * t₀) := by
        have hm := mul_le_mul_of_nonneg_left hp_bound (by positivity : 0 ≤ 3 / (64 * η * t₀ * b))
        refine hm.trans_eq ?_
        field_simp [hη.ne', ht₀_pos.ne', hb_pos.ne']
      rw [hid]
      exact (mul_le_mul_of_nonneg_right hJρ (by positivity)).trans (by simpa [one_mul] using h3)
    exact h1.trans h2
  have hD_total :
      (12 * η * P.ℓ₁ * P.ℓ₂ / b) * ((1 - (p : ℝ)) * ∫ t, D (t + 1) ∂geometricMeasure p) +
        innerJ P b η * ((2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) / (1 + (p : ℝ))) *
          (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m) * ∫ t, D (t + 1) ∂geometricMeasure p) -
        (2 * η * (t₀ : ℝ))⁻¹ * ∫ ω, ‖wExitBar ω - wBar0‖ ^ 2 ∂epochMeasure m b n p ≤
      -((4 * η * (t₀ : ℝ))⁻¹) * ∫ ω, ‖wExitBar ω - wBar0‖ ^ 2 ∂epochMeasure m b n p := by
    rw [hD1_eq]
    have hcomb_c : (12 * η * P.ℓ₁ * P.ℓ₂ / b) * (1 - (p : ℝ)) +
        innerJ P b η * ((2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) / (1 + (p : ℝ))) *
          (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m)) -
        (2 * η * (t₀ : ℝ))⁻¹ ≤ -((4 * η * (t₀ : ℝ))⁻¹) := by
      have hid : 3 / (16 * η * t₀) + 3 / (64 * η * t₀) - (2 * η * (t₀ : ℝ))⁻¹ ≤
          -((4 * η * (t₀ : ℝ))⁻¹) := by
        have heq1 : 3 / (16 * η * t₀) + 3 / (64 * η * t₀) - (2 * η * (t₀ : ℝ))⁻¹ =
            -(17 : ℝ) / (64 * η * t₀) := by
          field_simp [hη.ne', ht₀_pos.ne']
          ring
        have heq2 : -((4 * η * (t₀ : ℝ))⁻¹) = -(16 : ℝ) / (64 * η * t₀) := by
          field_simp [hη.ne', ht₀_pos.ne']
          ring
        rw [heq1, heq2, div_le_div_iff_of_pos_right (by positivity)]
        norm_num
      linarith
    have hm := mul_le_mul_of_nonneg_right hcomb_c hD1_nn
    linarith
  set W0 := ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ wBar0)‖ ^ 2
  set S0 := ‖sInit - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sInit)‖ ^ 2
  have hW0_nn : 0 ≤ W0 := sq_nonneg _
  have hS0_nn : 0 ≤ S0 := sq_nonneg _
  have hJ_pos := innerJ_pos P b hη
  have hZ0 := innerConsensusErr_zero_le P η hη.le M b w0 sInit muVec
  have hZ0_nn : 0 ≤ Z 0 := innerConsensusErr_nonneg ..
  have hρ_le1 : ρ ^ 2 ≤ 1 := by
    have h128_nn : 0 ≤ 128 * η ^ 2 * P.ℓ₂ ^ 2 := by positivity
    have h40 : 40 * ρ ^ 2 ≤ ρ ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left
        (by linarith : (40 : ℝ) ≤ 40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) (sq_nonneg ρ)
      linarith
    linarith [h40, hρ]
  have h128 : 128 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 ≤ 1 := by
    have h40_nn : 0 ≤ 40 * ρ ^ 2 := by positivity
    have hmul : 128 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 ≤ ρ ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) := by
      linarith [show ρ ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) =
        40 * ρ ^ 2 + 128 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 by ring]
    exact hmul.trans hρ
  have hW0_var : 12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b) ≤ (1 / 4 : ℝ) * innerJ P b η := by
    have hσ_pos : 0 < totalStrong P := totalStrong_pos P
    rw [innerJ_def]
    have h1 : 0 ≤ (4 * η * P.ℓ₂ ^ 2) / m := by positivity
    have h2 : 0 ≤ (2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m := by positivity
    have h3 : 0 ≤ (1 + η) / (2 * m * η) := by positivity
    have h4 : 0 ≤ (4 * η + 1 / 2) / (m * η ^ 2) := by positivity
    linarith [show (1 / 4 : ℝ) * ((48 * η * P.ℓ₂ ^ 2) / ((m : ℝ) * b)) =
      12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b) by ring]
  have hW0_z0 : innerJ P b η * ((2 * (p : ℝ) / (1 + (p : ℝ))) * Z 0) ≤
      innerJ P b η * W0 + innerJ P b η * η ^ 2 * S0 := by
    have h1 : (2 * (p : ℝ) / (1 + (p : ℝ))) * Z 0 ≤ W0 + ρ ^ 2 * η ^ 2 * S0 :=
      (mul_le_mul_of_nonneg_right hc1 hZ0_nn).trans (by simpa [one_mul] using hZ0)
    have h2 : ρ ^ 2 * η ^ 2 * S0 ≤ η ^ 2 * S0 := by
      have hm := mul_le_mul_of_nonneg_right hρ_le1 (mul_nonneg (sq_nonneg η) hS0_nn)
      linarith
    have h12 : (2 * (p : ℝ) / (1 + (p : ℝ))) * Z 0 ≤ W0 + η ^ 2 * S0 := by linarith [h1, h2]
    have hm := mul_le_mul_of_nonneg_left h12 hJ_pos.le
    linarith
  have hW0_c0 : innerJ P b η * ((2 * (1 - (p : ℝ)) / (1 + (p : ℝ))) *
      (24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) * W0) ≤ (3 / 8 : ℝ) * innerJ P b η * W0 := by
    have h1 : (2 * (1 - (p : ℝ)) / (1 + (p : ℝ))) * (24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) ≤
        48 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hc2 (by positivity : 0 ≤ 24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2)
      linarith
    have h2 : 48 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2 ≤ (3 / 8 : ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_right (h1.trans h2) hW0_nn
    have hm2 := mul_le_mul_of_nonneg_left hm hJ_pos.le
    linarith
  have hW0_all : 12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b) * W0 +
      innerJ P b η * ((2 * (p : ℝ) / (1 + (p : ℝ))) * Z 0 +
        (2 * (1 - (p : ℝ)) / (1 + (p : ℝ))) * (24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) * W0) ≤
      2 * innerJ P b η * W0 + innerJ P b η * η ^ 2 * S0 := by
    have hm1 := mul_le_mul_of_nonneg_right hW0_var hW0_nn
    have h13 : (1 / 4 : ℝ) * innerJ P b η * W0 + innerJ P b η * W0 +
        (3 / 8 : ℝ) * innerJ P b η * W0 ≤ 2 * innerJ P b η * W0 := by
      have hJW : 0 ≤ innerJ P b η * W0 := mul_nonneg hJ_pos.le hW0_nn
      linarith
    linarith [hm1, hW0_z0, hW0_c0, h13]
  have hZ_split : innerJ P b η *
        ((2 * (p : ℝ) / (1 + (p : ℝ))) * Z 0 +
          (2 * (1 - (p : ℝ)) / (1 + (p : ℝ))) * (24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) * W0 +
          (2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) / (1 + (p : ℝ))) *
            (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m) * ∫ t, D (t + 1) ∂geometricMeasure p) =
      innerJ P b η * ((2 * (p : ℝ) / (1 + (p : ℝ))) * Z 0 +
          (2 * (1 - (p : ℝ)) / (1 + (p : ℝ))) * (24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) * W0) +
        innerJ P b η * ((2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) / (1 + (p : ℝ))) *
          (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m) * ∫ t, D (t + 1) ∂geometricMeasure p) := by ring
  rw [hL_eq]
  rw [hgeom_D] at hint
  change ∫ t, G t ∂geometricMeasure p ≤
      (12 * η * P.ℓ₁ * P.ℓ₂ / b) * ((1 - (p : ℝ)) * ∫ t, D (t + 1) ∂geometricMeasure p) +
        (∫ t, U t ∂geometricMeasure p) / (2 * η) -
        (1 / (2 * η) + totalStrong P / 8) * ∫ t, U (t + 1) ∂geometricMeasure p +
        innerJ P b η * ∫ t, Z t ∂geometricMeasure p +
        (12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) * W0 at hint
  change innerJ P b η * ∫ t, Z t ∂geometricMeasure p ≤
      innerJ P b η * ((2 * (p : ℝ) / (1 + (p : ℝ))) * Z 0 +
        (2 * (1 - (p : ℝ)) / (1 + (p : ℝ))) * (24 * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) * W0 +
        (2 * (1 - (p : ℝ)) * (2 - (p : ℝ)) / (1 + (p : ℝ))) *
          (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m) * ∫ t, D (t + 1) ∂geometricMeasure p) at hZ_lem
  change _ ≤ -((4 * η * (t₀ : ℝ))⁻¹) * ∫ ω, ‖wExitBar ω - wBar0‖ ^ 2 ∂epochMeasure m b n p +
      ((t₀ : ℝ) * η)⁻¹ * ∫ ω, ⟪wBar0 - u, wBar0 - wExitBar ω⟫ ∂epochMeasure m b n p -
      (totalStrong P / 8) * ∫ ω, ‖u - wExitBar ω‖ ^ 2 ∂epochMeasure m b n p +
      2 * innerJ P b η * W0 + innerJ P b η * η ^ 2 * S0
  linarith [hint, hU_diff_rew, hZ_lem, hZ_split, hD_total, hW0_all]

/-- Lifting `inner_exit_consensus_le` to `epochMeasure m b n p` given geometric integrability
hypotheses `hZ_int` and `hD_int`. -/
theorem lemma_inner_exit_consensus_of_integrable [CompleteSpace H] (P : ProblemSpec H m n)
    {η : ℝ} (hη : 0 < η) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) {p : unitInterval} (hp : p ≠ 0)
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hZ_int : Integrable (innerConsensusErr P η hη.le M b w0 sInit muVec) (geometricMeasure p))
    (hD_int : Integrable (fun t : ℕ ↦
      ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t) -
          TauCeti.finiteMean ℝ w0‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n) (geometricMeasure p)) :
    let ρ := fastMixRate P.hW_gm M
    ∫ ω : EpochSample m b n,
        ‖innerWExit P η hη.le M b w0 sInit muVec ω -
          WithLp.toLp 2 (fun _ : Fin m ↦ innerWMean P η hη.le M b w0 sInit muVec ω)‖ ^ 2
        ∂epochMeasure m b n p ≤
      11 * ρ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 +
        8 * ρ ^ 4 * η ^ 2 *
          ‖sInit - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sInit)‖ ^ 2 +
        384 * ρ ^ 4 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m *
          ∫ ω : EpochSample m b n,
            ‖innerWMean P η hη.le M b w0 sInit muVec ω - TauCeti.finiteMean ℝ w0‖ ^ 2
            ∂epochMeasure m b n p := by
  intro ρ
  set D : ℕ → ℝ := fun k ↦ ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
    ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k) -
      TauCeti.finiteMean ℝ w0‖ ^ 2 ∂unifTapeMeasure (k + 1) m b n
  have hD1_int : Integrable (fun t ↦ D (t + 1)) (geometricMeasure p) :=
    integrable_succ_geom hp hD_int
  have hdisp_int : Integrable (fun ω : EpochSample m b n ↦
      ‖innerWMean P η hη.le M b w0 sInit muVec ω - TauCeti.finiteMean ℝ w0‖ ^ 2)
      (epochMeasure m b n p) := by
    refine (integrable_epochMeasure_iff_geometric P.hn p _).mpr ?_
    refine hD1_int.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only [D]
    rw [← integral_mean_innerW_succ_cast P η hη.le M b w0 sInit muVec t
      (fun y ↦ ‖y - TauCeti.finiteMean ℝ w0‖ ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [innerWMean_def, innerWExit_def]
    exact (Real.norm_of_nonneg (sq_nonneg _)).symm
  have hexit_int : Integrable (fun ω : EpochSample m b n ↦
      ‖innerWExit P η hη.le M b w0 sInit muVec ω -
        WithLp.toLp 2 (fun _ : Fin m ↦ innerWMean P η hη.le M b w0 sInit muVec ω)‖ ^ 2)
      (epochMeasure m b n p) := by
    refine (integrable_epochMeasure_iff_geometric P.hn p _).mpr ?_
    refine (hZ_int.const_mul (8 * ρ ^ 2)).mono'
      MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ ?_)
    have := isProbabilityMeasure_unifTapeMeasure (t + 1) m b P.hn
    have hnn : 0 ≤ ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖‖innerWExit P η hη.le M b w0 sInit muVec ⟨t, ξ⟩ -
          WithLp.toLp 2 (fun _ : Fin m ↦
            innerWMean P η hη.le M b w0 sInit muVec ⟨t, ξ⟩)‖ ^ 2‖
        ∂unifTapeMeasure (t + 1) m b n := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have heq : (∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖‖innerWExit P η hη.le M b w0 sInit muVec ⟨t, ξ⟩ -
          WithLp.toLp 2 (fun _ : Fin m ↦
            innerWMean P η hη.le M b w0 sInit muVec ⟨t, ξ⟩)‖ ^ 2‖
        ∂unifTapeMeasure (t + 1) m b n) =
        ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
          ‖innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) -
            WithLp.toLp 2 (fun _ : Fin m ↦
              TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec
                (padTape P.hn ξ) (t + 1)))‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n := by
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only
      rw [innerWMean_def, innerWExit_def]
      exact Real.norm_of_nonneg (sq_nonneg _)
    rw [heq]
    have hm := integral_mono (μ := unifTapeMeasure (t + 1) m b n)
      Integrable.of_finite Integrable.of_finite
      (fun ξ : Fin (t + 1) → Fin m → Fin b → Fin n ↦
        innerW_consensus_sq_le P hη M b w0 sInit muVec (padTape P.hn ξ) t)
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul] at hm
    rw [innerConsensusErr_def, integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul]
    linarith
  have hl1 : ∫ ω : EpochSample m b n,
        ‖innerWExit P η hη.le M b w0 sInit muVec ω -
          WithLp.toLp 2 (fun _ : Fin m ↦ innerWMean P η hη.le M b w0 sInit muVec ω)‖ ^ 2
        ∂epochMeasure m b n p =
      ∫ t : ℕ, ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1) -
          WithLp.toLp 2 (fun _ : Fin m ↦
            TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec
              (padTape P.hn ξ) (t + 1)))‖ ^ 2
        ∂unifTapeMeasure (t + 1) m b n ∂geometricMeasure p := by
    rw [integral_epochMeasure_eq_geometric P.hn p hexit_int]
    refine integral_congr_ae (ae_of_all _ fun t ↦ integral_congr_ae (ae_of_all _ fun ξ ↦ ?_))
    dsimp only
    rw [innerWMean_def, innerWExit_def]
  have hl2 : ∫ ω : EpochSample m b n,
        ‖innerWMean P η hη.le M b w0 sInit muVec ω - TauCeti.finiteMean ℝ w0‖ ^ 2
        ∂epochMeasure m b n p =
      ∫ t : ℕ, D (t + 1) ∂geometricMeasure p := by
    rw [integral_epochMeasure_eq_geometric P.hn p hdisp_int]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only [D]
    rw [← integral_mean_innerW_succ_cast P η hη.le M b w0 sInit muVec t
      (fun y ↦ ‖y - TauCeti.finiteMean ℝ w0‖ ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [innerWMean_def, innerWExit_def]
  dsimp only [D] at hl2
  have hcons := inner_exit_consensus_le P hη M hb w0 sInit muVec hp hρ hZ_int hD_int
  dsimp only at hcons
  rw [hl1, hl2]
  exact hcons

/-- **Exit-Iterate Consensus Bound (`appendix.tex:690-693, 1244-1250`)** under `epochMeasure`
using the inner-epoch parameter conditions. -/
theorem lemma_inner_exit_consensus [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    {p : unitInterval} (hp : p ≠ 0)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1) :
    let ρ := fastMixRate P.hW_gm M
    ∫ ω : EpochSample m b n,
        ‖innerWExit P η hη.le M b w0 sInit muVec ω -
          WithLp.toLp 2 (fun _ : Fin m ↦ innerWMean P η hη.le M b w0 sInit muVec ω)‖ ^ 2
        ∂epochMeasure m b n p ≤
      11 * ρ ^ 2 * ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ w0)‖ ^ 2 +
        8 * ρ ^ 4 * η ^ 2 *
          ‖sInit - WithLp.toLp 2 (fun _ : Fin m ↦ TauCeti.finiteMean ℝ sInit)‖ ^ 2 +
        384 * ρ ^ 4 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m *
          ∫ ω : EpochSample m b n,
            ‖innerWMean P η hη.le M b w0 sInit muVec ω - TauCeti.finiteMean ℝ w0‖ ^ 2
            ∂epochMeasure m b n p :=
  lemma_inner_exit_consensus_of_integrable P hη M hb w0 sInit muVec hp hρ
    (integrable_geometric_innerConsensusErr P hη hηL M hb w0 sInit muVec
      hmean_s hmean_mu hp hp_bound hρ hJρ)
    (integrable_geometric_innerWMean_disp_sq P hη hηL M hb w0 sInit muVec
      hmean_s hmean_mu hp hp_bound hρ hJρ)

end InnerConvergence

end Papers.arxiv_2402_02356

end
