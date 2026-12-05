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

public import Papers.arxiv_2402_02356.CentralizedSVRG
public import Papers.arxiv_2402_02356.PMGTSVRGOuter

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt

/-!
# PMGT-SVRG Convergence and Complexity Bounds (`arXiv:2402.02356v1`)

Formalizes the outer-loop linear convergence theorem (`theorem_strong`,
`appendix.tex:1311-1389`) and the concrete SFO and communication complexity theorem for PMGT-SVRG
(`theorem_strong_SVRG`, `main.tex:432-445`).

## Main declarations

* `theorem_strong_at`, `theorem_strong` (`appendix.tex:1311`): linear convergence of
  `𝔼[compObj P (ȳ^{k+1}) - compObj P x*]` under `outerEpochMeasure` with contraction base
  `r = min 2 (1 + t₀ η σ / 4)`.
* `theorem_strong_SVRG` (`main.tex:432`): concrete hyperparameter choices
  `b = Nat.sqrt n`, `t₀ = (n + b - 1) / b`, `η = (16 (L + √(ℓ₁ ℓ₂)))⁻¹`, `k`, and `FastMix`
  inner count `M` achieving `ε`-accuracy in expected SFO calls `O((n + κ √n) logTerm)` and
  communication `O(log(14 R_ub) ((√n + κ) / √gap) logTerm)`.

## Source correspondence

* `appendix.tex:1311-1389`: `theorem_strong_at`, `theorem_strong`.
* `main.tex:432-445`: `theorem_strong_SVRG`.

## Formalization Notes

* `appendix.tex:1201, 1224, 1237`: inherits the causal outer gradient tracking update
  `ν_i^{k+1} = sHat_i^k + ∇f_i(y_i^k) - ∇f_i(y_i^{k-1})` from `PMGTSVRGOuter.lean`.
* `appendix.tex:1376-1377, 1384-1385`: bounding `∑_{i < k} 2^{-(k-1-i)} r^{-i}` by
  `k r^{-(k-1)}` and absorbing `r^2` requires capping the contraction base at
  `r = min 2 (1 + t₀ η σ / 4)` (when `σ_ψ ≫ L` makes `t₀ η σ > 4`, `1 + t₀ η σ / 4 > 2` breaks
  these inequalities).
* `main.tex:437, 441`: the asymptotic complexity statement suppresses the `2 + (t₀ η σ)⁻¹`
  prefactor inside the logarithm when `κ ≫ √n`, explicitly retained in `logTerm`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section PMGTSVRGConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

private lemma measurableSingletonClass_epochSample' (m b n : ℕ) :
    MeasurableSingletonClass (EpochSample m b n) :=
  ⟨fun ⟨t, ξ⟩ ↦ by
    change MeasurableSet[⨅ a, MeasurableSpace.map (Sigma.mk a) inferInstance] _
    rw [MeasurableSpace.measurableSet_iInf]; intro s
    change MeasurableSet (Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (EpochSample m b n)))
    by_cases h : s = t
    · subst h; rw [show Sigma.mk s ⁻¹' ({⟨s, ξ⟩} : Set (EpochSample m b n)) = {ξ} by ext; simp]
      exact measurableSet_singleton ξ
    · rw [show Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (EpochSample m b n)) = ∅ by ext; simp [h]]
      exact MeasurableSet.empty⟩

private lemma aesm_outer (j m b n : ℕ) (p : unitInterval)
    (φ : (Fin j → EpochSample m b n) → ℝ) :
    AEStronglyMeasurable φ (outerEpochMeasure j m b n p) :=
  have := measurableSingletonClass_epochSample' m b n
  Measurable.aestronglyMeasurable fun _ _ ↦ (Set.to_countable _).measurableSet

private lemma finiteMean_const_lp (hm : 0 < m) (z : H) :
    TauCeti.finiteMean ℝ (WithLp.toLp 2 (fun _ : Fin m ↦ z)) = z := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [TauCeti.finiteMean_eq_inv_smul_sum]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hm_pos.ne']

private lemma step_tail_bounds {r ρ J C_y Δ₀ α : ℝ} {m b e : ℕ}
    (hr_pos : 0 < r) (hr_le2 : r ≤ 2) (hJ_nn : 0 ≤ J)
    (hCy_nn : 0 ≤ C_y) (hΔ₀_nn : 0 ≤ Δ₀) (hα_eq : α = ρ ^ 2 * m * J * b)
    {Phi_e Psi_e : ℝ}
    (hPhi : Phi_e ≤ (3 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ) * ρ ^ 2 * m * b * C_y * Δ₀ / r ^ e)
    (hPsi : Psi_e ≤ C_y * Δ₀ / r ^ e) :
    Phi_e ≤ (3 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ) * ρ ^ 2 * m * b * C_y * Δ₀ *
        (2 / r ^ (e + 1)) ∧
      Psi_e ≤ C_y * Δ₀ * (2 / r ^ (e + 1)) ∧
      3 * J * Phi_e + (1 / 8 : ℝ) * α * Psi_e ≤
        ((19 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ) * α * C_y) * Δ₀ / r ^ (e + 1) := by
  have he_ge1 : (1 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos e
  have hr_div_le : (r ^ e)⁻¹ ≤ 2 / r ^ (e + 1) := by
    rw [show (r ^ e)⁻¹ = r / r ^ (e + 1) by rw [pow_succ]; field_simp [hr_pos.ne']]
    exact div_le_div_of_nonneg_right hr_le2 (pow_nonneg hr_pos.le _)
  have hP : Phi_e ≤ (3 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ) * ρ ^ 2 * m * b * C_y * Δ₀ *
      (2 / r ^ (e + 1)) := by
    rw [div_eq_mul_inv] at hPhi
    exact hPhi.trans (mul_le_mul_of_nonneg_left hr_div_le (by positivity))
  have hS : Psi_e ≤ C_y * Δ₀ * (2 / r ^ (e + 1)) := by
    rw [div_eq_mul_inv] at hPsi
    exact hPsi.trans (mul_le_mul_of_nonneg_left hr_div_le (by positivity))
  have hα_nn : 0 ≤ α := by rw [hα_eq]; positivity
  have ht1 : 3 * J * Phi_e ≤
      ((9 / 2 : ℝ) * ((e + 1 : ℕ) : ℝ) * α * C_y) * Δ₀ / r ^ (e + 1) :=
    (mul_le_mul_of_nonneg_left hP (by positivity)).trans_eq (by rw [hα_eq]; ring)
  have ht2 : (1 / 8 : ℝ) * α * Psi_e ≤
      ((1 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ) * α * C_y) * Δ₀ / r ^ (e + 1) := by
    have hm := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ (1 / 8 : ℝ) * α)
    have h1 : (1 / 8 : ℝ) * α * (C_y * Δ₀ * (2 / r ^ (e + 1))) =
        ((1 / 4 : ℝ) * 1 * α * C_y) * Δ₀ / r ^ (e + 1) := by ring
    have h2 : ((1 / 4 : ℝ) * 1 * α * C_y) * Δ₀ / r ^ (e + 1) ≤
        ((1 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ) * α * C_y) * Δ₀ / r ^ (e + 1) := by gcongr
    exact hm.trans (h1.symm ▸ h2)
  exact ⟨hP, hS, (add_le_add ht1 ht2).trans_eq (by ring)⟩

/-- **PMGT-SVRG Outer Convergence Theorem (`appendix.tex:1311`, `theorem_strong`)** at a given
minimizer `xStar` of `compObj P`. -/
theorem theorem_strong_at [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (x0 : H) (k : ℕ)
    (hk_rho : 10 * (k : ℝ) * ((k : ℝ) + 1) * fastMixRate P.hW_gm M ^ 2 * (m : ℝ) *
      innerJ P b η * (b : ℝ) * (8 * (t₀ : ℝ) * η + 4 / totalStrong P) ≤ 1)
    {xStar : H} (hxStar : IsMinOn (compObj P) univ xStar) :
    let p : unitInterval := ⟨(t₀ : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg t₀),
      inv_le_one_of_one_le₀ (by exact_mod_cast ht₀)⟩
    let st := svrgOuterTrace P η hη.le M b x0
    let c : ℝ := (t₀ : ℝ) * η * totalStrong P
    let r : ℝ := min (2 : ℝ) (1 + c / 4)
    Integrable (fun ξ ↦ compObj P (TauCeti.finiteMean ℝ (st (k + 1) ξ).yCurr) - compObj P xStar)
        (outerEpochMeasure (k + 1) m b n p) ∧
      ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (st (k + 1) ξ).yCurr) - compObj P xStar)
          ∂outerEpochMeasure (k + 1) m b n p ≤
        ((2 + c⁻¹) / r ^ (k + 1)) * (compObj P x0 - compObj P xStar) := by
  intro p st c r
  set ρ := fastMixRate P.hW_gm M; set σ := totalStrong P
  set A : ℝ := (4 * (t₀ : ℝ) * η)⁻¹ + σ / 8; set C_y : ℝ := 8 * (t₀ : ℝ) * η + 4 / σ
  set α : ℝ := ρ ^ 2 * (m : ℝ) * innerJ P b η * (b : ℝ)
  set Δ₀ : ℝ := compObj P x0 - compObj P xStar
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hσ_pos : 0 < σ := totalStrong_pos P
  have hJ_pos : 0 < innerJ P b η := innerJ_pos P b hη
  have hc_pos : 0 < c := by positivity
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_le2 : r ≤ 2 := min_le_left _ _
  have hA_pos : 0 < A := by positivity
  have hCy_pos : 0 < C_y := by positivity
  have hΔ₀_nn : 0 ≤ Δ₀ := sub_nonneg.mpr (hxStar (mem_univ x0))
  have hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹ := rfl
  have hACy : A * C_y = 5 / 2 + c + c⁻¹ := by
    dsimp only [A, C_y, c, σ]; field_simp [ht₀_pos.ne', hη.ne', (totalStrong_pos P).ne']; ring
  let F_pt : (j : ℕ) → (Fin j → EpochSample m b n) → ℝ := fun j ξ ↦
    compObj P (TauCeti.finiteMean ℝ (st j ξ).yCurr) - compObj P xStar
  let D_pt : (j : ℕ) → (Fin j → EpochSample m b n) → ℝ := fun j ξ ↦
    ‖TauCeti.finiteMean ℝ (st j ξ).yCurr - xStar‖ ^ 2
  let Phi_pt : (j : ℕ) → (Fin j → EpochSample m b n) → ℝ := fun j ξ ↦ svrgPhi η (st j ξ)
  let Psi_pt : (j : ℕ) → (Fin j → EpochSample m b n) → ℝ := fun j ξ ↦ svrgDisp (st j ξ)
  let F_gap : ℕ → ℝ := fun j ↦ ∫ ξ, F_pt j ξ ∂outerEpochMeasure j m b n p
  let D_star : ℕ → ℝ := fun j ↦ ∫ ξ, D_pt j ξ ∂outerEpochMeasure j m b n p
  let Phi_exp : ℕ → ℝ := fun j ↦ ∫ ξ, Phi_pt j ξ ∂outerEpochMeasure j m b n p
  let Psi_exp : ℕ → ℝ := fun j ↦ ∫ ξ, Psi_pt j ξ ∂outerEpochMeasure j m b n p
  let M_coeff : ℕ → ℝ := fun j ↦ 3 / 4 + (2 * c)⁻¹ + 5 * (j : ℝ) * ((j : ℝ) - 1) * α * C_y
  have h_ind : ∀ j : ℕ, j ≤ k + 1 →
      Integrable (F_pt j) (outerEpochMeasure j m b n p) ∧
        Integrable (D_pt j) (outerEpochMeasure j m b n p) ∧
        Integrable (Phi_pt j) (outerEpochMeasure j m b n p) ∧
        Integrable (Psi_pt j) (outerEpochMeasure j m b n p) ∧
        ((1 / 2 : ℝ) * F_gap j + A * D_star j ≤ M_coeff j * Δ₀ / r ^ j) ∧
        (1 ≤ j → F_gap j + A * D_star j ≤ M_coeff j * Δ₀ / r ^ j) ∧
        (Phi_exp j ≤ (3 / 4 : ℝ) * (j : ℝ) * ρ ^ 2 * m * b * C_y * Δ₀ / r ^ (j - 1)) ∧
        (Psi_exp j ≤ if j = 0 then 0 else C_y * Δ₀ / r ^ (j - 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have := isProbabilityMeasure_outerEpochMeasure 0 m b P.hn p
      have hF0 : F_gap 0 = Δ₀ := by
        simp [F_gap, F_pt, st, svrgOuterTrace_zero, svrgInitState_yCurr,
          finiteMean_const_lp P.hm, integral_const, probReal_univ, Δ₀]
      have hD0_val : D_star 0 = ‖x0 - xStar‖ ^ 2 := by
        simp [D_star, D_pt, st, svrgOuterTrace_zero, svrgInitState_yCurr,
          finiteMean_const_lp P.hm, integral_const, probReal_univ]
      have hPhi0 : Phi_exp 0 = 0 := by
        simp [Phi_exp, Phi_pt, st, svrgOuterTrace_zero, svrgPhi_init P]
      have hPsi0 : Psi_exp 0 = 0 := by
        simp [Psi_exp, Psi_pt, st, svrgOuterTrace_zero, svrgDisp_init P]
      have hD0_le : ‖x0 - xStar‖ ^ 2 ≤ (2 / σ) * Δ₀ := by
        have hm := mul_le_mul_of_nonneg_left
          ((compObj_strongConvex P).half_mul_norm_sub_sq_le_of_isMin hxStar x0)
          (by positivity : 0 ≤ 2 / σ)
        have hid : (2 / σ) * (totalStrong P / 2 * ‖x0 - xStar‖ ^ 2) = ‖x0 - xStar‖ ^ 2 := by
          dsimp only [σ]; field_simp [(totalStrong_pos P).ne']
        exact hid.symm.trans_le hm
      have hV0 : (1 / 2 : ℝ) * F_gap 0 + A * D_star 0 ≤ M_coeff 0 * Δ₀ / r ^ 0 := by
        have hmul := mul_le_mul_of_nonneg_left hD0_le hA_pos.le
        have hA2 : A * (2 / σ) = 1 / 4 + (2 * c)⁻¹ := by
          dsimp only [A, c, σ]; field_simp [ht₀_pos.ne', hη.ne', (totalStrong_pos P).ne']; ring
        rw [← mul_assoc, hA2] at hmul; rw [hF0, hD0_val, pow_zero, div_one]
        dsimp only [M_coeff]; push_cast; linarith only [hmul]
      refine ⟨by simpa only [F_pt, st, svrgOuterTrace_zero] using integrable_const _,
        by simpa only [D_pt, st, svrgOuterTrace_zero] using integrable_const _,
        by simpa only [Phi_pt, st, svrgOuterTrace_zero] using integrable_const _,
        by simpa only [Psi_pt, st, svrgOuterTrace_zero] using integrable_const _,
        hV0, fun h1 ↦ absurd h1 (by omega), by rw [hPhi0]; simp, by rw [hPsi0]; simp⟩
    | succ d ih =>
      intro hd_succ
      have hd_le : d ≤ k := Nat.le_of_succ_le_succ hd_succ
      obtain ⟨ihF, ihD, ihPhi, ihPsi, ihV, ihFA, ihPhi_bnd, ihPsi_bnd⟩ :=
        ih (Nat.le_trans (Nat.le_succ d) hd_succ)
      have := isProbabilityMeasure_outerEpochMeasure d m b P.hn p
      have := isProbabilityMeasure_outerEpochMeasure (d + 1) m b P.hn p
      have := isProbabilityMeasure_epochMeasure m b P.hn p
      have hF_nn : ∀ ξ, 0 ≤ F_pt (d + 1) ξ := fun _ ↦ sub_nonneg.mpr (hxStar (mem_univ _))
      have hD_nn : ∀ ξ, 0 ≤ D_pt (d + 1) ξ := fun _ ↦ sq_nonneg _
      have hPhi_nn : ∀ ξ, 0 ≤ Phi_pt (d + 1) ξ := fun _ ↦ svrgPhi_nonneg η _
      have hPsi_nn : ∀ ξ, 0 ≤ Psi_pt (d + 1) ξ := fun _ ↦ svrgDisp_nonneg _
      have hpot_x : ∀ ξ₀ : Fin d → EpochSample m b n,
          Integrable (fun e ↦ F_pt (d + 1) (Fin.snoc ξ₀ e)) (epochMeasure m b n p) ∧
            Integrable (fun e ↦ D_pt (d + 1) (Fin.snoc ξ₀ e)) (epochMeasure m b n p) ∧
            (∫ e, F_pt (d + 1) (Fin.snoc ξ₀ e) ∂epochMeasure m b n p) +
                A * ∫ e, D_pt (d + 1) (Fin.snoc ξ₀ e) ∂epochMeasure m b n p ≤
              r⁻¹ * ((1 / 2 : ℝ) * F_pt d ξ₀ + A * D_pt d ξ₀) +
                3 * innerJ P b η * Phi_pt d ξ₀ + (1 / 8 : ℝ) * α * Psi_pt d ξ₀ := fun ξ₀ ↦
        let hinv := svrgOuterTrace_invariant P η hη.le M b x0 d ξ₀
        have h1 := svrgOuterStep_disp_le P hη hηL M hb ht₀ hp_eq hp_bound hρ hJρ
          (st d ξ₀) hinv xStar
        have h2 := svrgOuterStep_potential_le P hη hηL M hb ht₀ hp_eq hp_bound hρ hJρ
          (st d ξ₀) hinv hxStar
        ⟨by simpa only [F_pt, st, svrgOuterTrace_snoc] using h1.1,
          by simpa only [D_pt, st, svrgOuterTrace_snoc] using h2.1,
          by simpa only [F_pt, D_pt, Phi_pt, Psi_pt, st, svrgOuterTrace_snoc, c, r, A, ρ, σ, α,
            mul_assoc] using h2.2⟩
      have hdisp_x : ∀ ξ₀ : Fin d → EpochSample m b n,
          Integrable (fun e ↦ Psi_pt (d + 1) (Fin.snoc ξ₀ e)) (epochMeasure m b n p) ∧
            A * ∫ e, Psi_pt (d + 1) (Fin.snoc ξ₀ e) ∂epochMeasure m b n p ≤
              F_pt d ξ₀ - ∫ e, F_pt (d + 1) (Fin.snoc ξ₀ e) ∂epochMeasure m b n p +
                3 * innerJ P b η * Phi_pt d ξ₀ + (1 / 8 : ℝ) * α * Psi_pt d ξ₀ := fun ξ₀ ↦
        have h1 := svrgOuterStep_disp_le P hη hηL M hb ht₀ hp_eq hp_bound hρ hJρ
          (st d ξ₀) (svrgOuterTrace_invariant P η hη.le M b x0 d ξ₀) xStar
        ⟨by simpa only [Psi_pt, st, svrgOuterTrace_snoc] using h1.2.1,
          by
            have h1d := h1.2.2
            rw [show 4 * η * (t₀ : ℝ) = 4 * (t₀ : ℝ) * η by ring] at h1d
            simpa only [F_pt, Psi_pt, Phi_pt, st, svrgOuterTrace_snoc, A, ρ, σ, α,
              mul_assoc] using h1d⟩
      have hphi_x : ∀ ξ₀ : Fin d → EpochSample m b n,
          Integrable (fun e ↦ Phi_pt (d + 1) (Fin.snoc ξ₀ e)) (epochMeasure m b n p) ∧
            ∫ e, Phi_pt (d + 1) (Fin.snoc ξ₀ e) ∂epochMeasure m b n p ≤
              (1 / 2 : ℝ) * Phi_pt d ξ₀ + (ρ ^ 2 * m * b / 4) *
                ((∫ e, Psi_pt (d + 1) (Fin.snoc ξ₀ e) ∂epochMeasure m b n p) + Psi_pt d ξ₀) :=
        fun ξ₀ ↦
          have h1 := svrgOuterStep_phi_le P hη hηL M hb ht₀ hp_eq hp_bound hρ hJρ
            (st d ξ₀) (svrgOuterTrace_invariant P η hη.le M b x0 d ξ₀)
          ⟨by simpa only [Phi_pt, st, svrgOuterTrace_snoc] using h1.1,
            by simpa only [Phi_pt, Psi_pt, st, svrgOuterTrace_snoc, ρ] using h1.2.2⟩
      have hrhs_int : Integrable (fun ξ₀ ↦
          r⁻¹ * ((1 / 2 : ℝ) * F_pt d ξ₀ + A * D_pt d ξ₀) +
            3 * innerJ P b η * Phi_pt d ξ₀ + (1 / 8 : ℝ) * α * Psi_pt d ξ₀)
          (outerEpochMeasure d m b n p) :=
        ((((ihF.const_mul (1 / 2 : ℝ)).add (ihD.const_mul A)).const_mul r⁻¹).add
          (ihPhi.const_mul _)).add (ihPsi.const_mul _)
      have hint_F : Integrable (F_pt (d + 1)) (outerEpochMeasure (d + 1) m b n p) :=
        integrable_outerEpochMeasure_snoc P.hn p hF_nn (fun ξ₀ ↦ (hpot_x ξ₀).1)
          (hrhs_int.mono' (aesm_outer d m b n p _) (ae_of_all _ fun ξ₀ ↦ by
            have hI_D : 0 ≤ A * ∫ e, D_pt (d + 1) (Fin.snoc ξ₀ e) ∂epochMeasure m b n p :=
              mul_nonneg hA_pos.le (integral_nonneg fun e ↦ hD_nn _)
            rw [Real.norm_of_nonneg (integral_nonneg fun e ↦ hF_nn _)]
            linarith only [(hpot_x ξ₀).2.2, hI_D]))
      have hint_D : Integrable (D_pt (d + 1)) (outerEpochMeasure (d + 1) m b n p) :=
        integrable_outerEpochMeasure_snoc P.hn p hD_nn (fun ξ₀ ↦ (hpot_x ξ₀).2.1)
          ((hrhs_int.const_mul A⁻¹).mono' (aesm_outer d m b n p _) (ae_of_all _ fun ξ₀ ↦ by
            have hI_F : 0 ≤ ∫ e, F_pt (d + 1) (Fin.snoc ξ₀ e) ∂epochMeasure m b n p :=
              integral_nonneg fun e ↦ hF_nn _
            rw [Real.norm_of_nonneg (integral_nonneg fun e ↦ hD_nn _)]
            exact (le_inv_mul_iff₀ hA_pos).mpr (by linarith only [(hpot_x ξ₀).2.2, hI_F])))
      have hint_Psi : Integrable (Psi_pt (d + 1)) (outerEpochMeasure (d + 1) m b n p) :=
        integrable_outerEpochMeasure_snoc P.hn p hPsi_nn (fun ξ₀ ↦ (hdisp_x ξ₀).1)
          ((((ihF.add (ihPhi.const_mul (3 * innerJ P b η))).add
              (ihPsi.const_mul ((1 / 8 : ℝ) * α))).const_mul A⁻¹).mono'
            (aesm_outer d m b n p _) (ae_of_all _ fun ξ₀ ↦ by
              have hI_F : 0 ≤ ∫ e, F_pt (d + 1) (Fin.snoc ξ₀ e) ∂epochMeasure m b n p :=
                integral_nonneg fun e ↦ hF_nn _
              rw [Real.norm_of_nonneg (integral_nonneg fun e ↦ hPsi_nn _)]
              simp only [Pi.add_apply]
              exact (le_inv_mul_iff₀ hA_pos).mpr (by linarith only [(hdisp_x ξ₀).2, hI_F])))
      have hsucc_F := integral_outerEpochMeasure_succ P.hn p hint_F
      have hsucc_D := integral_outerEpochMeasure_succ P.hn p hint_D
      have hsucc_Psi := integral_outerEpochMeasure_succ P.hn p hint_Psi
      have hint_Phi : Integrable (Phi_pt (d + 1)) (outerEpochMeasure (d + 1) m b n p) :=
        integrable_outerEpochMeasure_snoc P.hn p hPhi_nn (fun ξ₀ ↦ (hphi_x ξ₀).1)
          (((ihPhi.const_mul _).add ((hsucc_Psi.1.add ihPsi).const_mul _)).mono'
            (aesm_outer d m b n p _) (ae_of_all _ fun ξ₀ ↦ by
              rw [Real.norm_of_nonneg (integral_nonneg fun e ↦ hPhi_nn _)]
              simp only [Pi.add_apply]
              exact (hphi_x ξ₀).2))
      have hsucc_Phi := integral_outerEpochMeasure_succ P.hn p hint_Phi
      have hpot_int : F_gap (d + 1) + A * D_star (d + 1) ≤
          r⁻¹ * ((1 / 2 : ℝ) * F_gap d + A * D_star d) +
            3 * innerJ P b η * Phi_exp d + (1 / 8 : ℝ) * α * Psi_exp d := by
        have hm := integral_mono (hsucc_F.1.add (hsucc_D.1.const_mul A)) hrhs_int
          fun ξ₀ ↦ (hpot_x ξ₀).2.2
        simp only [Pi.add_apply] at hm
        have hI1 : Integrable (fun ξ₀ ↦ (1 / 2 : ℝ) * F_pt d ξ₀ + A * D_pt d ξ₀)
            (outerEpochMeasure d m b n p) := (ihF.const_mul _).add (ihD.const_mul _)
        have hI2 : Integrable (fun ξ₀ ↦ r⁻¹ * ((1 / 2 : ℝ) * F_pt d ξ₀ + A * D_pt d ξ₀) +
            3 * innerJ P b η * Phi_pt d ξ₀) (outerEpochMeasure d m b n p) :=
          (hI1.const_mul _).add (ihPhi.const_mul _)
        rw [integral_add hsucc_F.1 (hsucc_D.1.const_mul A), integral_const_mul, ← hsucc_F.2,
          ← hsucc_D.2, integral_add hI2 (ihPsi.const_mul _),
          integral_add (hI1.const_mul _) (ihPhi.const_mul _), integral_const_mul,
          integral_const_mul, integral_const_mul, integral_add (ihF.const_mul _) (ihD.const_mul _),
          integral_const_mul, integral_const_mul] at hm
        exact hm
      have hdisp_int : A * Psi_exp (d + 1) ≤
          F_gap d - F_gap (d + 1) + 3 * innerJ P b η * Phi_exp d +
            (1 / 8 : ℝ) * α * Psi_exp d := by
        have hm := integral_mono (hsucc_Psi.1.const_mul A)
          (((ihF.sub hsucc_F.1).add (ihPhi.const_mul _)).add (ihPsi.const_mul _))
          fun ξ₀ ↦ (hdisp_x ξ₀).2
        simp only [Pi.add_apply, Pi.sub_apply] at hm
        have hI1 : Integrable (fun ξ₀ ↦ F_pt d ξ₀ -
            ∫ e, F_pt (d + 1) (Fin.snoc ξ₀ e) ∂epochMeasure m b n p)
            (outerEpochMeasure d m b n p) := ihF.sub hsucc_F.1
        have hI2 : Integrable (fun ξ₀ ↦ F_pt d ξ₀ -
            ∫ e, F_pt (d + 1) (Fin.snoc ξ₀ e) ∂epochMeasure m b n p +
            3 * innerJ P b η * Phi_pt d ξ₀) (outerEpochMeasure d m b n p) :=
          hI1.add (ihPhi.const_mul _)
        rw [integral_const_mul, ← hsucc_Psi.2, integral_add hI2 (ihPsi.const_mul _),
          integral_add hI1 (ihPhi.const_mul _), integral_sub ihF hsucc_F.1, ← hsucc_F.2,
          integral_const_mul, integral_const_mul] at hm
        exact hm
      have hphi_int : Phi_exp (d + 1) ≤
          (1 / 2 : ℝ) * Phi_exp d + (ρ ^ 2 * m * b / 4) * (Psi_exp (d + 1) + Psi_exp d) := by
        have hm := integral_mono hsucc_Phi.1 ((ihPhi.const_mul _).add
          ((hsucc_Psi.1.add ihPsi).const_mul _)) fun ξ₀ ↦ (hphi_x ξ₀).2
        simp only [Pi.add_apply] at hm
        have hI1 : Integrable
            (fun ξ₀ ↦ (∫ e, Psi_pt (d + 1) (Fin.snoc ξ₀ e) ∂epochMeasure m b n p) +
              Psi_pt d ξ₀) (outerEpochMeasure d m b n p) := hsucc_Psi.1.add ihPsi
        rw [← hsucc_Phi.2, integral_add (ihPhi.const_mul _) (hI1.const_mul _),
          integral_const_mul, integral_const_mul, integral_add hsucc_Psi.1 ihPsi,
          ← hsucc_Psi.2] at hm
        exact hm
      have htail_bnd : 3 * innerJ P b η * Phi_exp d + (1 / 8 : ℝ) * α * Psi_exp d ≤
          ((19 / 4 : ℝ) * (d : ℝ) * α * C_y) * Δ₀ / r ^ d := by
        cases d with
        | zero =>
          have hPe0 : Phi_exp 0 = 0 := le_antisymm (by simpa using ihPhi_bnd)
            (integral_nonneg fun _ ↦ svrgPhi_nonneg η _)
          have hSe0 : Psi_exp 0 = 0 := le_antisymm (by simpa using ihPsi_bnd)
            (integral_nonneg fun _ ↦ svrgDisp_nonneg _)
          simp [hPe0, hSe0]
        | succ e =>
          exact (step_tail_bounds hr_pos hr_le2 hJ_pos.le hCy_pos.le hΔ₀_nn
            (show α = ρ ^ 2 * m * innerJ P b η * b from rfl)
            (by simpa [Nat.add_sub_cancel] using ihPhi_bnd)
            (by simpa [Nat.add_sub_cancel] using ihPsi_bnd)).2.2
      have hFA_succ : F_gap (d + 1) + A * D_star (d + 1) ≤
          M_coeff (d + 1) * Δ₀ / r ^ (d + 1) := by
        have hV_term : r⁻¹ * ((1 / 2 : ℝ) * F_gap d + A * D_star d) ≤
            M_coeff d * Δ₀ / r ^ (d + 1) :=
          (mul_le_mul_of_nonneg_left ihV (inv_nonneg.mpr hr_pos.le)).trans_eq
            (by rw [pow_succ']; ring)
        have htail_r : ((19 / 4 : ℝ) * (d : ℝ) * α * C_y) * Δ₀ / r ^ d ≤
            (10 * (d : ℝ) * α * C_y) * Δ₀ / r ^ (d + 1) := by
          rw [show ((19 / 4 : ℝ) * (d : ℝ) * α * C_y) * Δ₀ / r ^ d =
              ((19 / 4 : ℝ) * r * (d : ℝ) * α * C_y) * Δ₀ / r ^ (d + 1) by
            rw [pow_succ']; field_simp [hr_pos.ne']]
          have hcoeff : (19 / 4 : ℝ) * r ≤ 10 := by linarith only [hr_le2]
          gcongr
        have h5 : 5 * (d : ℝ) * ((d : ℝ) - 1) + 10 * (d : ℝ) =
            5 * ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) - 1) := by push_cast; ring
        have hcomb : M_coeff d * Δ₀ / r ^ (d + 1) + (10 * (d : ℝ) * α * C_y) * Δ₀ / r ^ (d + 1) =
            M_coeff (d + 1) * Δ₀ / r ^ (d + 1) := by
          dsimp only [M_coeff]; rw [← add_div, ← add_mul, ← h5]; ring
        linarith only [hpot_int, hV_term, htail_bnd, htail_r, hcomb]
      have hF1_nn : 0 ≤ F_gap (d + 1) := integral_nonneg fun ξ ↦ hF_nn _
      have hV_succ : (1 / 2 : ℝ) * F_gap (d + 1) + A * D_star (d + 1) ≤
          M_coeff (d + 1) * Δ₀ / r ^ (d + 1) := by linarith only [hFA_succ, hF1_nn]
      have hPsi_succ : Psi_exp (d + 1) ≤ C_y * Δ₀ / r ^ d := by
        have hsum_A : A * Psi_exp (d + 1) ≤ (5 / 4 + (2 * c)⁻¹) * Δ₀ / r ^ d := by
          cases d with
          | zero =>
            have hF0 : F_gap 0 = Δ₀ := by
              simp [F_gap, F_pt, st, svrgOuterTrace_zero, svrgInitState_yCurr,
                finiteMean_const_lp P.hm, integral_const, probReal_univ, Δ₀]
            have hPe0 : Phi_exp 0 = 0 := le_antisymm (by simpa using ihPhi_bnd)
              (integral_nonneg fun _ ↦ svrgPhi_nonneg η _)
            have hSe0 : Psi_exp 0 = 0 := le_antisymm (by simpa using ihPsi_bnd)
              (integral_nonneg fun _ ↦ svrgDisp_nonneg _)
            rw [hF0, hPe0, hSe0, mul_zero, add_zero, mul_zero, add_zero] at hdisp_int
            rw [pow_zero, div_one]
            have hle_rhs : Δ₀ ≤ (5 / 4 + (2 * c)⁻¹) * Δ₀ := by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right
                (by linarith only [show (0 : ℝ) ≤ (2 * c)⁻¹ by positivity] :
                  (1 : ℝ) ≤ 5 / 4 + (2 * c)⁻¹) hΔ₀_nn
            linarith only [hdisp_int, hF1_nn, hle_rhs]
          | succ e =>
            have hD_nn : 0 ≤ A * D_star (e + 1) :=
              mul_nonneg hA_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)
            have hF_d_bnd : F_gap (e + 1) ≤ M_coeff (e + 1) * Δ₀ / r ^ (e + 1) := by
              linarith only [ihFA (Nat.succ_pos e), hD_nn]
            have hk_d : 5 * ((e + 1 : ℕ) : ℝ) ^ 2 * α * C_y ≤ 1 / 2 := by
              have hd_sq : ((e + 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) * ((k : ℝ) + 1) := by
                have hk_ge : ((e + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd_le
                nlinarith only [hk_ge, show (0 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) from Nat.cast_nonneg _]
              have h1 : 5 * ((e + 1 : ℕ) : ℝ) ^ 2 * α * C_y ≤
                  5 * (k : ℝ) * ((k : ℝ) + 1) * α * C_y := by
                have h2 := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hd_sq (by norm_num : (0 : ℝ) ≤ 5))
                  (by positivity : 0 ≤ α * C_y)
                linarith only [h2,
                  show 5 * ((e + 1 : ℕ) : ℝ) ^ 2 * (α * C_y) =
                    5 * ((e + 1 : ℕ) : ℝ) ^ 2 * α * C_y by ring,
                  show 5 * ((k : ℝ) * ((k : ℝ) + 1)) * (α * C_y) =
                    5 * (k : ℝ) * ((k : ℝ) + 1) * α * C_y by ring]
              dsimp only [α, C_y, σ] at h1 hk_rho ⊢; linarith only [h1, hk_rho]
            have hle : 5 * ((e + 1 : ℕ) : ℝ) * (((e + 1 : ℕ) : ℝ) - 1) +
                (19 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ) ≤ 5 * ((e + 1 : ℕ) : ℝ) ^ 2 := by
              nlinarith only [show (0 : ℝ) ≤ ((e + 1 : ℕ) : ℝ) from Nat.cast_nonneg _]
            have hmul_le := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ α * C_y)
            have h0' : 3 / 4 + (2 * c)⁻¹ +
                5 * ((e + 1 : ℕ) : ℝ) * (((e + 1 : ℕ) : ℝ) - 1) * α * C_y +
                (19 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ) * α * C_y ≤ 5 / 4 + (2 * c)⁻¹ := by
              linarith only [hk_d, hmul_le,
                show 5 * ((e + 1 : ℕ) : ℝ) * (((e + 1 : ℕ) : ℝ) - 1) * α * C_y +
                    (19 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ) * α * C_y =
                  (5 * ((e + 1 : ℕ) : ℝ) * (((e + 1 : ℕ) : ℝ) - 1) +
                    (19 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ)) * (α * C_y) by ring,
                show 5 * ((e + 1 : ℕ) : ℝ) ^ 2 * (α * C_y) =
                  5 * ((e + 1 : ℕ) : ℝ) ^ 2 * α * C_y by ring]
            have h3 : (M_coeff (e + 1) + (19 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ) * α * C_y) *
                  Δ₀ / r ^ (e + 1) ≤ (5 / 4 + (2 * c)⁻¹) * Δ₀ / r ^ (e + 1) := by
              dsimp only [M_coeff]; gcongr
            linarith only [hdisp_int, hF_d_bnd, htail_bnd, h3,
              show M_coeff (e + 1) * Δ₀ / r ^ (e + 1) +
                  ((19 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ) * α * C_y) * Δ₀ / r ^ (e + 1) =
                (M_coeff (e + 1) + (19 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ) * α * C_y) *
                  Δ₀ / r ^ (e + 1) by ring, hF1_nn]
        have hle_ACy : 5 / 4 + (2 * c)⁻¹ ≤ A * C_y := by
          rw [hACy]
          linarith only [hc_pos, (inv_le_inv₀ (by positivity : 0 < 2 * c) hc_pos).mpr
            (by linarith only [hc_pos])]
        exact le_of_mul_le_mul_left (hsum_A.trans ((by gcongr : (5 / 4 + (2 * c)⁻¹) * Δ₀ / r ^ d ≤
          (A * C_y) * Δ₀ / r ^ d).trans_eq (by ring))) hA_pos
      have hPhi_succ : Phi_exp (d + 1) ≤
          (3 / 4 : ℝ) * ((d + 1 : ℕ) : ℝ) * ρ ^ 2 * m * b * C_y * Δ₀ / r ^ d := by
        cases d with
        | zero =>
          have hPe0 : Phi_exp 0 = 0 := le_antisymm (by simpa using ihPhi_bnd)
            (integral_nonneg fun _ ↦ svrgPhi_nonneg η _)
          have hSe0 : Psi_exp 0 = 0 := le_antisymm (by simpa using ihPsi_bnd)
            (integral_nonneg fun _ ↦ svrgDisp_nonneg _)
          rw [hPe0, hSe0, mul_zero, zero_add, add_zero] at hphi_int
          rw [pow_zero, div_one]
          have h1 := mul_le_mul_of_nonneg_left (by simpa using hPsi_succ)
            (by positivity : 0 ≤ ρ ^ 2 * m * b / 4)
          have hnn : 0 ≤ ρ ^ 2 * m * b * C_y * Δ₀ := by positivity
          push_cast; linarith only [hphi_int, h1, hnn]
        | succ e =>
          obtain ⟨hP_e, hS_e, _⟩ := step_tail_bounds hr_pos hr_le2 hJ_pos.le hCy_pos.le
            hΔ₀_nn (show α = ρ ^ 2 * m * innerJ P b η * b from rfl)
            (by simpa [Nat.add_sub_cancel] using ihPhi_bnd)
            (by simpa [Nat.add_sub_cancel] using ihPsi_bnd)
          have ht1 : (1 / 2 : ℝ) * Phi_exp (e + 1) ≤
              ((3 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ)) * ρ ^ 2 * m * b * C_y * Δ₀ / r ^ (e + 1) :=
            (mul_le_mul_of_nonneg_left hP_e (by norm_num)).trans_eq (by ring)
          have hsum_s : Psi_exp (e + 1 + 1) + Psi_exp (e + 1) ≤
              3 * C_y * Δ₀ / r ^ (e + 1) := by
            linarith only [hPsi_succ, hS_e, show C_y * Δ₀ / r ^ (e + 1) +
              C_y * Δ₀ * (2 / r ^ (e + 1)) = 3 * C_y * Δ₀ / r ^ (e + 1) by ring]
          have ht2 : (ρ ^ 2 * (m : ℝ) * (b : ℝ) / 4) *
              (Psi_exp (e + 1 + 1) + Psi_exp (e + 1)) ≤
              (3 / 4 : ℝ) * ρ ^ 2 * (m : ℝ) * (b : ℝ) * C_y * Δ₀ / r ^ (e + 1) :=
            (mul_le_mul_of_nonneg_left hsum_s (by positivity : 0 ≤ ρ ^ 2 * m * b / 4)).trans_eq
              (by ring)
          have hcomb : ((3 / 4 : ℝ) * ((e + 1 : ℕ) : ℝ)) * ρ ^ 2 * m * b * C_y * Δ₀ / r ^ (e + 1) +
              (3 / 4 : ℝ) * ρ ^ 2 * m * b * C_y * Δ₀ / r ^ (e + 1) =
              (3 / 4 : ℝ) * ((e + 1 + 1 : ℕ) : ℝ) * ρ ^ 2 * m * b * C_y * Δ₀ / r ^ (e + 1) := by
            push_cast; ring
          exact hphi_int.trans ((add_le_add ht1 ht2).trans_eq hcomb)
      refine ⟨hint_F, hint_D, hint_Phi, hint_Psi, hV_succ, fun _ ↦ hFA_succ, ?_, ?_⟩
      · simpa only [Nat.add_sub_cancel] using hPhi_succ
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hPsi_succ
  obtain ⟨hFk1, _, _, _, _, hFA_k1, _, _⟩ := h_ind (k + 1) (le_refl _)
  have hD_nn : 0 ≤ A * D_star (k + 1) :=
    mul_nonneg hA_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hM_le : M_coeff (k + 1) ≤ 2 + c⁻¹ := by
    have hid : 5 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) * α * C_y =
        (1 / 2 : ℝ) * (10 * (k : ℝ) * ((k : ℝ) + 1) * ρ ^ 2 * (m : ℝ) *
          innerJ P b η * (b : ℝ) * C_y) := by dsimp only [α]; push_cast; ring
    have hc2 : (2 * c)⁻¹ ≤ c⁻¹ :=
      (inv_le_inv₀ (by positivity : 0 < 2 * c) hc_pos).mpr (by linarith only [hc_pos])
    have hk_half : (1 / 2 : ℝ) * (10 * (k : ℝ) * ((k : ℝ) + 1) * ρ ^ 2 * (m : ℝ) *
        innerJ P b η * (b : ℝ) * C_y) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hk_rho (by norm_num)).trans_eq (mul_one _)
    dsimp only [M_coeff]; rw [hid]
    change 3 / 4 + (2 * c)⁻¹ + (1 / 2 : ℝ) * (10 * (k : ℝ) * ((k : ℝ) + 1) * ρ ^ 2 * (m : ℝ) *
      innerJ P b η * (b : ℝ) * C_y) ≤ 2 + c⁻¹
    linarith only [hk_half, hc2]
  have hle_final : F_gap (k + 1) ≤ ((2 + c⁻¹) / r ^ (k + 1)) * Δ₀ := by
    have h1 : F_gap (k + 1) ≤ M_coeff (k + 1) * Δ₀ / r ^ (k + 1) :=
      (le_add_of_nonneg_right hD_nn).trans (hFA_k1 (Nat.succ_pos k))
    exact h1.trans ((by gcongr : M_coeff (k + 1) * Δ₀ / r ^ (k + 1) ≤
      (2 + c⁻¹) * Δ₀ / r ^ (k + 1)).trans_eq (by ring))
  exact ⟨hFk1, hle_final⟩

/-- **PMGT-SVRG Outer Convergence Theorem (`appendix.tex:1311`, `theorem_strong`)**:
under the inner-loop parameter conditions and mixing bound on `fastMixRate P.hW_gm M`,
`𝔼[compObj P (ȳ^{k+1}) - compObj P x*]` satisfies the geometric bound with prefactor
`2 + (t₀ η σ)⁻¹` and base `min 2 (1 + t₀ η σ / 4)`. -/
theorem theorem_strong [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (x0 : H) (k : ℕ)
    (hk_rho : 10 * (k : ℝ) * ((k : ℝ) + 1) * fastMixRate P.hW_gm M ^ 2 * (m : ℝ) *
      innerJ P b η * (b : ℝ) * (8 * (t₀ : ℝ) * η + 4 / totalStrong P) ≤ 1) :
    let p : unitInterval := ⟨(t₀ : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg t₀),
      inv_le_one_of_one_le₀ (by exact_mod_cast ht₀)⟩
    let st := svrgOuterTrace P η hη.le M b x0
    let c : ℝ := (t₀ : ℝ) * η * totalStrong P
    let r : ℝ := min (2 : ℝ) (1 + c / 4)
    ∃ xStar : H, IsMinOn (compObj P) univ xStar ∧
      Integrable (fun ξ ↦ compObj P (TauCeti.finiteMean ℝ (st (k + 1) ξ).yCurr) - compObj P xStar)
          (outerEpochMeasure (k + 1) m b n p) ∧
        ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (st (k + 1) ξ).yCurr) - compObj P xStar)
            ∂outerEpochMeasure (k + 1) m b n p ≤
          ((2 + c⁻¹) / r ^ (k + 1)) * (compObj P x0 - compObj P xStar) := by
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_minimizer P
  obtain ⟨hInt, hBd⟩ := theorem_strong_at P hη hηL M hb ht₀ hp_bound hρ hJρ x0 k hk_rho hxStar
  exact ⟨xStar, hxStar, hInt, hBd⟩

private lemma inv_log_min_two_le {c : ℝ} (hc : 0 < c) :
    (Real.log (min (2 : ℝ) (1 + c / 4)))⁻¹ ≤ 2 + 8 / c := by
  set r : ℝ := min (2 : ℝ) (1 + c / 4)
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hlog_ge : min (1 / 2 : ℝ) (c / 8) ≤ Real.log r := by
    have hlog := Real.one_sub_inv_le_log_of_pos hr_pos
    dsimp only [r] at hlog ⊢
    by_cases hle : 1 + c / 4 ≤ 2
    · rw [min_eq_right hle] at hlog ⊢
      have hid : 1 - (1 + c / 4)⁻¹ = c / (4 + c) := by
        have hne : 1 + c / 4 ≠ 0 := by positivity
        field_simp [hne]; ring
      have h1 : c / 8 ≤ c / (4 + c) := div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
      exact (min_le_right _ _).trans (h1.trans (hid ▸ hlog))
    · push Not at hle; rw [min_eq_left hle.le] at hlog ⊢
      exact (min_le_left _ _).trans (by linarith)
  have hmin_pos : 0 < min (1 / 2 : ℝ) (c / 8) := lt_min (by norm_num) (by positivity)
  have hinv := (inv_le_inv₀ (hmin_pos.trans_le hlog_ge) hmin_pos).mpr hlog_ge
  rcases le_total (1 / 2 : ℝ) (c / 8) with h | h
  · rw [min_eq_left h] at hinv; linarith [hinv, show (0 : ℝ) ≤ 8 / c by positivity]
  · rw [min_eq_right h] at hinv; linarith [hinv, show (c / 8)⁻¹ = 8 / c by field_simp [hc.ne']]

private lemma nat_sqrt_b_t0_bounds {n : ℕ} (hn : 0 < n) :
    let b := Nat.sqrt n; let t₀ := (n + b - 1) / b
    1 ≤ b ∧ 1 ≤ t₀ ∧ t₀ * b ≤ 2 * n ∧ t₀ ≤ 3 * b ∧
      (b : ℝ) ≤ Real.sqrt n ∧ Real.sqrt n ≤ (t₀ : ℝ) ∧ (t₀ : ℝ) ≤ 3 * Real.sqrt n := by
  intro b t₀
  have hb1 : 1 ≤ b := Nat.sqrt_pos.mpr hn
  have hlt : n < (b + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hle_sq : b ^ 2 ≤ n := by simpa only [sq] using Nat.sqrt_le n
  have hb_le_n : b ≤ n := le_trans (by nlinarith) hle_sq
  have ht0_ge1 : 1 ≤ t₀ := Nat.div_pos (by omega) hb1
  have hdiv_mod : b * t₀ + (n + b - 1) % b = n + b - 1 := Nat.div_add_mod (n + b - 1) b
  have hmod_lt : (n + b - 1) % b < b := Nat.mod_lt _ hb1
  have hn_le_tb : n ≤ t₀ * b := by rw [Nat.mul_comm] at hdiv_mod; omega
  have htb_le_2n : t₀ * b ≤ 2 * n := by
    have h1 : t₀ * b ≤ n + b - 1 := by rw [Nat.mul_comm]; exact Nat.mul_div_le (n + b - 1) b
    omega
  have ht0_le_3b : t₀ ≤ 3 * b := by
    have hn_le : n ≤ b * b + 2 * b := by
      have hsq1 : (b + 1) ^ 2 = b * b + 2 * b + 1 := by ring
      omega
    have h3b : 3 * b ≤ 2 * (b * b) + 1 := by
      zify; nlinarith [show (1 : ℤ) ≤ b from by exact_mod_cast hb1]
    have hmul : n + b - 1 ≤ b * (3 * b) := by
      have hprod : b * (3 * b) = 3 * (b * b) := by ring
      omega
    exact Nat.div_le_of_le_mul hmul
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hb_le_sqrt : (b : ℝ) ≤ Real.sqrt n :=
    (Real.le_sqrt (Nat.cast_nonneg b) (Nat.cast_nonneg n)).mpr (by exact_mod_cast hle_sq)
  have hsqrt_le_t0 : Real.sqrt n ≤ (t₀ : ℝ) := by
    have h1 : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have h2 : (n : ℝ) ≤ (t₀ : ℝ) * (b : ℝ) := by exact_mod_cast hn_le_tb
    have h3 : (t₀ : ℝ) * (b : ℝ) ≤ (t₀ : ℝ) * Real.sqrt n :=
      mul_le_mul_of_nonneg_left hb_le_sqrt (Nat.cast_nonneg t₀)
    nlinarith [h1, h2, h3, hsqrt_pos]
  have ht0_real : (t₀ : ℝ) ≤ 3 * (b : ℝ) := by exact_mod_cast ht0_le_3b
  exact ⟨hb1, ht0_ge1, htb_le_2n, ht0_le_3b, hb_le_sqrt, hsqrt_le_t0, by linarith⟩

private lemma m_mul_innerJ_le {b : ℕ} (P : ProblemSpec H m n) (hb : 1 ≤ b) :
    let η : ℝ := (16 * (P.L + Real.sqrt (P.ℓ₁ * P.ℓ₂)))⁻¹
    let J_ub : ℝ := 4 * P.ℓ₂ ^ 2 / P.L + 2 * P.ℓ₂ ^ 2 / totalStrong P + 1 / 2 +
      72 * (P.L + P.ℓ₂) + 128 * (P.L + P.ℓ₂) ^ 2
    (m : ℝ) * innerJ P b η ≤ J_ub := by
  intro η J_ub
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
  have hb_ge1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P; have hL_pos : 0 < P.L := P.hL_pos
  have hℓ₁_nn : 0 ≤ P.ℓ₁ := P.hℓ₁_nonneg; have hℓ₂_pos : 0 < P.ℓ₂ := P.hℓ₂_pos
  have hS_le : Real.sqrt (P.ℓ₁ * P.ℓ₂) ≤ P.ℓ₂ := by
    rw [Real.sqrt_le_left hℓ₂_pos.le]; nlinarith [P.hℓ₁_le_ℓ₂]
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ (16 * P.L)⁻¹ := inv_anti₀ (by positivity)
    (by linarith [Real.sqrt_nonneg (P.ℓ₁ * P.ℓ₂)])
  have hη_inv : η⁻¹ ≤ 16 * (P.L + P.ℓ₂) := by dsimp only [η]; rw [inv_inv]; linarith [hS_le]
  have hm_eq : (m : ℝ) * innerJ P b η =
      48 * η * P.ℓ₂ ^ 2 / b + 4 * η * P.ℓ₂ ^ 2 + (2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 +
        (1 / 2 + (9 / 2 : ℝ) * η⁻¹ + (1 / 2 : ℝ) * η⁻¹ ^ 2) := by
    rw [innerJ_def]; field_simp [hm_pos.ne', hη_pos.ne']; ring
  have hdiv_b : 48 * η * P.ℓ₂ ^ 2 / b ≤ 48 * η * P.ℓ₂ ^ 2 := div_le_self (by positivity) hb_ge1
  have h1 : 54 * η * P.ℓ₂ ^ 2 ≤ 4 * P.ℓ₂ ^ 2 / P.L := by
    have ha : 54 * η * P.ℓ₂ ^ 2 ≤ 54 * (16 * P.L)⁻¹ * P.ℓ₂ ^ 2 := by gcongr
    have hb' : 54 * (16 * P.L)⁻¹ * P.ℓ₂ ^ 2 = (54 / 16 : ℝ) * (P.ℓ₂ ^ 2 / P.L) := by
      field_simp [hL_pos.ne']
    have hnn : 0 ≤ P.ℓ₂ ^ 2 / P.L := by positivity
    have h4 : 4 * P.ℓ₂ ^ 2 / P.L = 4 * (P.ℓ₂ ^ 2 / P.L) := by ring
    linarith only [ha, hb', hnn, h4]
  have hinv_sq : η⁻¹ ^ 2 ≤ (16 * (P.L + P.ℓ₂)) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hη_inv 2
  have hterm : 48 * η * P.ℓ₂ ^ 2 / b + 4 * η * P.ℓ₂ ^ 2 + (2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 =
      54 * η * P.ℓ₂ ^ 2 - (48 * η * P.ℓ₂ ^ 2 - 48 * η * P.ℓ₂ ^ 2 / b) +
        2 * P.ℓ₂ ^ 2 / totalStrong P := by ring
  rw [hm_eq]; dsimp only [J_ub]
  linarith only [hterm, hdiv_b, h1, hη_inv, hinv_sq,
    show (1 / 2 : ℝ) * (16 * (P.L + P.ℓ₂)) ^ 2 = 128 * (P.L + P.ℓ₂) ^ 2 by ring]

private lemma fastMixRate_sq_mul_le (P : ProblemSpec H m n) {R : ℝ} (hR : 40 ≤ R) :
    let gap := Matrix.hermitianSpectralGap P.hW_gm.isHermitian
    let β := (1 - 1 / Real.sqrt 2) * Real.sqrt gap
    let M := Nat.ceil (Real.log (14 * R) / (2 * β))
    fastMixRate P.hW_gm M ^ 2 * R ≤ 1 ∧ (M : ℝ) ≤ 4 * Real.log (14 * R) / Real.sqrt gap := by
  intro gap β M
  have := P.hW_gm
  have hgap_pos : 0 < gap := Matrix.hermitianSpectralGap_pos P.hW_gm.isHermitian
  have hgap_le1 : gap ≤ 1 := Matrix.hermitianSpectralGap_le_one P.hW_gm.isHermitian
  have h14_ge : (1 / 4 : ℝ) ≤ 1 - 1 / Real.sqrt 2 := by
    have hsq : (1.4 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1.4) hsq]
  have hβ_ge : Real.sqrt gap / 4 ≤ β := by
    have := mul_le_mul_of_nonneg_right h14_ge (Real.sqrt_nonneg gap); linarith
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_ge
  have hlog14R_ge : 1 / 2 ≤ Real.log (14 * R) := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h0 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h0; exact h0
    exact h2.trans (Real.log_le_log (by norm_num) (by linarith only [hR]))
  have hM_ge : Real.log (14 * R) / (2 * β) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_lt : (M : ℝ) < Real.log (14 * R) / (2 * β) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) (by positivity))
  have hρ_sq_R : fastMixRate P.hW_gm M ^ 2 * R ≤ 1 := by
    have hgap_nn : 0 ≤ 1 - β := by
      have h1 : 1 - 1 / Real.sqrt 2 ≤ 1 := by
        have : 0 ≤ 1 / Real.sqrt 2 := by positivity
        linarith
      have h2 : Real.sqrt gap ≤ 1 := (Real.sqrt_le_sqrt hgap_le1).trans_eq Real.sqrt_one
      nlinarith [Real.sqrt_nonneg gap]
    have hexp_1b : (1 - β) ^ (2 * M) ≤ Real.exp (-(2 * (M : ℝ) * β)) := by
      have h2 := pow_le_pow_left₀ hgap_nn
        (by linarith only [Real.add_one_le_exp (-β)] : 1 - β ≤ Real.exp (-β)) (2 * M)
      rw [← Real.exp_nat_mul] at h2; exact h2.trans_eq (by push_cast; ring_nf)
    have hρ_sq_le : fastMixRate P.hW_gm M ^ 2 ≤ 14 * Real.exp (-(2 * (M : ℝ) * β)) := by
      rw [fastMixRate_def, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm M 2]
      exact mul_le_mul_of_nonneg_left hexp_1b (by norm_num)
    have hlog_M : Real.log (14 * R) ≤ 2 * (M : ℝ) * β := by
      have hmul := mul_le_mul_of_nonneg_right hM_ge (by positivity : 0 ≤ 2 * β)
      rw [div_mul_cancel₀ _ (by positivity)] at hmul
      linarith only [hmul]
    have hexp_M : 14 * R ≤ Real.exp (2 * (M : ℝ) * β) := by
      rw [← Real.exp_log (by linarith : 0 < 14 * R)]; exact Real.exp_le_exp.mpr hlog_M
    have hmul_exp : 14 * R * Real.exp (-(2 * (M : ℝ) * β)) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]; exact hexp_M
    exact ((mul_le_mul_of_nonneg_right hρ_sq_le (by linarith)).trans_eq (by ring)).trans hmul_exp
  have hM_le : (M : ℝ) ≤ 4 * Real.log (14 * R) / Real.sqrt gap := by
    have h2β : Real.sqrt gap / 2 ≤ 2 * β := by linarith [hβ_ge]
    have hsqrt_gap_pos : 0 < Real.sqrt gap := Real.sqrt_pos.mpr hgap_pos
    have hsqrt_gap_le1 : Real.sqrt gap ≤ 1 := (Real.sqrt_le_sqrt hgap_le1).trans_eq Real.sqrt_one
    have h1 : Real.log (14 * R) / (2 * β) ≤ 2 * Real.log (14 * R) / Real.sqrt gap :=
      (div_le_div_of_nonneg_left (by linarith) (by positivity) h2β).trans_eq (by ring)
    have h2 : (1 : ℝ) ≤ 2 * Real.log (14 * R) / Real.sqrt gap :=
      (le_div_iff₀ hsqrt_gap_pos).mpr (by nlinarith)
    linarith only [hM_lt, h1, h2,
      show 2 * Real.log (14 * R) / Real.sqrt gap + 2 * Real.log (14 * R) / Real.sqrt gap =
        4 * Real.log (14 * R) / Real.sqrt gap by ring]
  exact ⟨hρ_sq_R, hM_le⟩

private lemma svrg_eta_hp_bound (P : ProblemSpec H m n) {b t₀ : ℕ} (ht₀_le : t₀ ≤ 3 * b) :
    let η : ℝ := (16 * (P.L + Real.sqrt (P.ℓ₁ * P.ℓ₂)))⁻¹
    0 < η ∧ η ≤ (16 * P.L)⁻¹ ∧ η ≤ 1 / (4 * P.L) ∧
      64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ) := by
  intro η
  have hL_pos := P.hL_pos; have hℓ₁_nn := P.hℓ₁_nonneg; have hℓ₂_pos := P.hℓ₂_pos
  have hη_pos : 0 < η := by positivity
  have hη_leL : η ≤ (16 * P.L)⁻¹ := inv_anti₀ (by positivity)
    (by linarith [Real.sqrt_nonneg (P.ℓ₁ * P.ℓ₂)])
  have hηL : η ≤ 1 / (4 * P.L) := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by linarith [Real.sqrt_nonneg (P.ℓ₁ * P.ℓ₂)])
  set S : ℝ := Real.sqrt (P.ℓ₁ * P.ℓ₂)
  have hSη : S * η ≤ 1 / 16 := by
    have h1 : S * η ≤ (P.L + S) * η :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL_pos.le) hη_pos.le
    have h2 : (P.L + S) * η = 1 / 16 := by
      dsimp only [η, S]
      field_simp [show P.L + Real.sqrt (P.ℓ₁ * P.ℓ₂) ≠ 0 by positivity]
    exact h1.trans_eq h2
  have hS2 : P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ 1 / 256 := by
    rw [show P.ℓ₁ * P.ℓ₂ * η ^ 2 = (S * η) ^ 2 by rw [mul_pow, Real.sq_sqrt (by positivity)]]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (P.ℓ₁ * P.ℓ₂)) hη_pos.le, hSη]
  have ht0_le_4b : (t₀ : ℝ) ≤ 4 * (b : ℝ) := by
    have : (t₀ : ℝ) ≤ 3 * (b : ℝ) := by exact_mod_cast ht₀_le
    linarith [show (0 : ℝ) ≤ b from Nat.cast_nonneg b]
  exact ⟨hη_pos, hη_leL, hηL, by nlinarith [show (0 : ℝ) ≤ t₀ from Nat.cast_nonneg t₀]⟩

private lemma svrg_R_le_ub (P : ProblemSpec H m n) {b t₀ k : ℕ} {logTerm : ℝ}
    (hb1 : 1 ≤ b) (hb_sqrt : (b : ℝ) ≤ Real.sqrt n) (ht0_sqrt : (t₀ : ℝ) ≤ 3 * Real.sqrt n)
    (hk1 : (k : ℝ) + 1 ≤ (6 + 128 * ((P.L + Real.sqrt (P.ℓ₁ * P.ℓ₂)) / totalStrong P) /
      Real.sqrt n) * logTerm) (hlog_nn : 0 ≤ logTerm) :
    let η : ℝ := (16 * (P.L + Real.sqrt (P.ℓ₁ * P.ℓ₂)))⁻¹
    let σ := totalStrong P
    let T₁ := 40 + 128 * η ^ 2 * P.ℓ₂ ^ 2
    let T₂ := 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η
    let T₃ := 10 * (k : ℝ) * ((k : ℝ) + 1) * (m : ℝ) * innerJ P b η * (b : ℝ) *
      (8 * (t₀ : ℝ) * η + 4 / σ)
    let J_ub := 4 * P.ℓ₂ ^ 2 / P.L + 2 * P.ℓ₂ ^ 2 / σ + 1 / 2 +
      72 * (P.L + P.ℓ₂) + 128 * (P.L + P.ℓ₂) ^ 2
    let R_ub := 40 + (P.ℓ₂ / P.L) ^ 2 + (Real.sqrt n / P.L) * J_ub +
      10 * ((6 + 128 * (P.L + P.ℓ₂) / σ) * logTerm) ^ 2 * J_ub * Real.sqrt n *
        (2 * Real.sqrt n / P.L + 4 / σ)
    40 ≤ T₁ + T₂ + T₃ ∧ T₁ + T₂ + T₃ ≤ R_ub := by
  intro η σ T₁ T₂ T₃ J_ub R_ub
  have hσ_pos : 0 < σ := totalStrong_pos P
  have hL_pos := P.hL_pos; have hℓ₁_nn := P.hℓ₁_nonneg; have hℓ₂_pos := P.hℓ₂_pos
  have hsqrt_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast P.hn)
  have hη_pos : 0 < η := by positivity
  have hη_leL : η ≤ (16 * P.L)⁻¹ := inv_anti₀ (by positivity)
    (by linarith [Real.sqrt_nonneg (P.ℓ₁ * P.ℓ₂)])
  have hJ_nn : 0 ≤ (m : ℝ) * innerJ P b η :=
    mul_nonneg (Nat.cast_nonneg m) (innerJ_pos P b hη_pos).le
  have hT₁_ge : 40 ≤ T₁ := by
    have : 0 ≤ 128 * η ^ 2 * P.ℓ₂ ^ 2 := by positivity
    linarith only [this]
  have hT₂_nn : 0 ≤ T₂ := by
    rw [show T₂ = (16 * (b : ℝ) * η) * ((m : ℝ) * innerJ P b η) by dsimp only [T₂]; ring]
    exact mul_nonneg (by positivity) hJ_nn
  have hT₃_nn : 0 ≤ T₃ := by
    rw [show T₃ = (10 * (k : ℝ) * ((k : ℝ) + 1)) * ((m : ℝ) * innerJ P b η) * (b : ℝ) *
      (8 * (t₀ : ℝ) * η + 4 / σ) by dsimp only [T₃]; ring]; positivity
  have ht1 : T₁ ≤ 40 + (P.ℓ₂ / P.L) ^ 2 := by
    have hsq : 128 * η ^ 2 * P.ℓ₂ ^ 2 ≤ 128 * ((16 * P.L)⁻¹) ^ 2 * P.ℓ₂ ^ 2 := by
      have := pow_le_pow_left₀ hη_pos.le hη_leL 2; gcongr
    have h2 : 128 * ((16 * P.L)⁻¹) ^ 2 * P.ℓ₂ ^ 2 = (1 / 2 : ℝ) * (P.ℓ₂ / P.L) ^ 2 := by
      field_simp [hL_pos.ne']; ring
    dsimp only [T₁]; linarith [show 0 ≤ (P.ℓ₂ / P.L) ^ 2 by positivity]
  have hJm : (m : ℝ) * innerJ P b η ≤ J_ub := m_mul_innerJ_le P hb1
  have ht2 : T₂ ≤ (Real.sqrt n / P.L) * J_ub := by
    have h16η : 16 * η ≤ P.L⁻¹ :=
      (mul_le_mul_of_nonneg_left hη_leL (by norm_num)).trans_eq (by field_simp [hL_pos.ne'])
    have hmul : (b : ℝ) * (16 * η) ≤ Real.sqrt n / P.L := by
      rw [div_eq_mul_inv]; exact mul_le_mul hb_sqrt h16η (by positivity) (by positivity)
    rw [show T₂ = ((b : ℝ) * (16 * η)) * ((m : ℝ) * innerJ P b η) by dsimp only [T₂]; ring]
    exact mul_le_mul hmul hJm hJ_nn (by positivity)
  have ht3 : T₃ ≤ 10 * ((6 + 128 * (P.L + P.ℓ₂) / σ) * logTerm) ^ 2 * J_ub * Real.sqrt n *
      (2 * Real.sqrt n / P.L + 4 / σ) := by
    have hS : Real.sqrt (P.ℓ₁ * P.ℓ₂) ≤ P.ℓ₂ := by
      rw [Real.sqrt_le_left hℓ₂_pos.le]; nlinarith [P.hℓ₁_le_ℓ₂]
    have hκ_le : ((P.L + Real.sqrt (P.ℓ₁ * P.ℓ₂)) / σ) / Real.sqrt n ≤ (P.L + P.ℓ₂) / σ :=
      (div_le_self (by positivity) hsqrt_ge1).trans
        (div_le_div_of_nonneg_right (by linarith) hσ_pos.le)
    have hκ_mul : 128 * ((P.L + Real.sqrt (P.ℓ₁ * P.ℓ₂)) / σ) / Real.sqrt n ≤
        128 * (P.L + P.ℓ₂) / σ := by
      rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hκ_le (by norm_num)).trans_eq (by ring)
    have hk_ub : (k : ℝ) + 1 ≤ (6 + 128 * (P.L + P.ℓ₂) / σ) * logTerm :=
      hk1.trans (mul_le_mul_of_nonneg_right (add_le_add_right hκ_mul 6) hlog_nn)
    have hk_sq : (k : ℝ) * ((k : ℝ) + 1) ≤ ((6 + 128 * (P.L + P.ℓ₂) / σ) * logTerm) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    have ht0_η : 8 * (t₀ : ℝ) * η + 4 / σ ≤ 2 * Real.sqrt n / P.L + 4 / σ := by
      have h1 : 8 * (t₀ : ℝ) * η ≤ 8 * (3 * Real.sqrt n) * (16 * P.L)⁻¹ := by gcongr
      have h2 : 8 * (3 * Real.sqrt n) * (16 * P.L)⁻¹ = (3 / 2 : ℝ) * (Real.sqrt n / P.L) := by
        field_simp [hL_pos.ne']; ring
      have h3 : 0 ≤ Real.sqrt n / P.L := by positivity
      have h4 : (3 / 2 : ℝ) * (Real.sqrt n / P.L) ≤ 2 * Real.sqrt n / P.L := by
        rw [show 2 * Real.sqrt n / P.L = 2 * (Real.sqrt n / P.L) by ring]; linarith only [h3]
      linarith only [h1, h2, h4]
    rw [show T₃ = (10 * ((k : ℝ) * ((k : ℝ) + 1))) * ((m : ℝ) * innerJ P b η) * (b : ℝ) *
      (8 * (t₀ : ℝ) * η + 4 / σ) by dsimp only [T₃]; ring]
    gcongr
  exact ⟨by linarith only [hT₁_ge, hT₂_nn, hT₃_nn],
    by dsimp only [R_ub]; linarith only [ht1, ht2, ht3]⟩

/-- **PMGT-SVRG Complexity Theorem (`main.tex:432-445`, `theorem_strong-SVRG`)**:
with `b = Nat.sqrt n`, `t₀ = (n + b - 1) / b`, `η = (16 * (P.L + √(P.ℓ₁ * P.ℓ₂)))⁻¹`, and
explicit `k, M`, `svrgOuterTrace` achieves `𝔼[F(ȳ^{k+1}) - F(x*)] ≤ ε` using at most
`O((n + κ √n) logTerm)` SFO calls per agent and `O(log(14 R_ub) ((√n + κ) / √gap) logTerm)`
expected communication rounds. -/
theorem theorem_strong_SVRG [CompleteSpace H] (P : ProblemSpec H m n) (x0 : H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ xStar : H, IsMinOn (compObj P) univ xStar ∧
      let κ := (P.L + Real.sqrt (P.ℓ₁ * P.ℓ₂)) / totalStrong P
      let Δ₀ := compObj P x0 - compObj P xStar
      let logTerm := Real.log (max 2 ((2 + 16 * κ / Real.sqrt n) * Δ₀ / ε))
      let J_ub := 4 * P.ℓ₂ ^ 2 / P.L + 2 * P.ℓ₂ ^ 2 / totalStrong P + 1 / 2 +
        72 * (P.L + P.ℓ₂) + 128 * (P.L + P.ℓ₂) ^ 2
      let R_ub := 40 + (P.ℓ₂ / P.L) ^ 2 + (Real.sqrt n / P.L) * J_ub +
        10 * ((6 + 128 * (P.L + P.ℓ₂) / totalStrong P) * logTerm) ^ 2 *
          J_ub * Real.sqrt n * (2 * Real.sqrt n / P.L + 4 / totalStrong P)
      ∃ (b t₀ k M : ℕ) (η : ℝ≥0) (p : unitInterval),
        0 < b ∧ 1 ≤ t₀ ∧ 0 < η ∧ (p : ℝ) = (t₀ : ℝ)⁻¹ ∧
        Integrable (fun ξ ↦
          compObj P (TauCeti.finiteMean ℝ
            (svrgOuterTrace P (η : ℝ) η.coe_nonneg M b x0 (k + 1) ξ).yCurr) - compObj P xStar)
          (outerEpochMeasure (k + 1) m b n p) ∧
        ∫ ξ, (compObj P (TauCeti.finiteMean ℝ
            (svrgOuterTrace P (η : ℝ) η.coe_nonneg M b x0 (k + 1) ξ).yCurr) - compObj P xStar)
            ∂outerEpochMeasure (k + 1) m b n p ≤ ε ∧
        ((k + 1 : ℕ) : ℝ) * ((n : ℝ) + (t₀ : ℝ) * (b : ℝ)) ≤
          384 * ((n : ℝ) + κ * Real.sqrt n) * logTerm ∧
        4 * ((k + 1 : ℕ) : ℝ) * (t₀ : ℝ) * (M : ℝ) ≤
          6144 * Real.log (14 * R_ub) *
            ((Real.sqrt n + κ) / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
            logTerm := by
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_minimizer P
  refine ⟨xStar, hxStar, ?_⟩
  intro κ Δ₀ logTerm J_ub R_ub
  have := P.hW_gm
  set σ : ℝ := totalStrong P; set gap : ℝ := Matrix.hermitianSpectralGap P.hW_gm.isHermitian
  have hσ_pos : 0 < σ := totalStrong_pos P; have hL_pos : 0 < P.L := P.hL_pos
  have hℓ₁_nn : 0 ≤ P.ℓ₁ := P.hℓ₁_nonneg; have hℓ₂_pos : 0 < P.ℓ₂ := P.hℓ₂_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.hn
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hgap_pos : 0 < gap := Matrix.hermitianSpectralGap_pos P.hW_gm.isHermitian
  have hΔ₀_nn : 0 ≤ Δ₀ := sub_nonneg.mpr (hxStar (mem_univ x0))
  have hκ_pos : 0 < κ := by positivity
  let b : ℕ := Nat.sqrt n; let t₀ : ℕ := (n + b - 1) / b
  obtain ⟨hb1, ht0_ge1, htb_le_2n, ht0_le_3b, hb_le_sqrt, hsqrt_le_t0, ht0_le_3sqrt⟩ :=
    nat_sqrt_b_t0_bounds P.hn
  let ηval : ℝ := (16 * (P.L + Real.sqrt (P.ℓ₁ * P.ℓ₂)))⁻¹
  obtain ⟨hη_pos, _, hηL, hp_bound⟩ := svrg_eta_hp_bound P ht0_le_3b
  let η : ℝ≥0 := ⟨ηval, hη_pos.le⟩
  have hη_val : (η : ℝ) = ηval := rfl
  have hη_coe_pos : 0 < (η : ℝ) := hη_pos
  set c : ℝ := (t₀ : ℝ) * (η : ℝ) * σ; set r : ℝ := min (2 : ℝ) (1 + c / 4)
  have hc_pos : 0 < c := by positivity
  have hc_ge : Real.sqrt n / (16 * κ) ≤ c := by
    have hc_eq : c = (t₀ : ℝ) / (16 * κ) := by
      dsimp only [c, κ, σ]; rw [hη_val]; dsimp only [ηval]
      field_simp [hσ_pos.ne', show P.L + Real.sqrt (P.ℓ₁ * P.ℓ₂) ≠ 0 by positivity]
    rw [hc_eq]; exact div_le_div_of_nonneg_right hsqrt_le_t0 (by positivity)
  have hc_inv_le : c⁻¹ ≤ 16 * κ / Real.sqrt n := by
    simpa [one_div, inv_div] using (inv_le_inv₀ hc_pos (by positivity)).mpr hc_ge
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hlogr_pos : 0 < Real.log r :=
    Real.log_pos (lt_min (by norm_num) (by linarith only [hc_pos]))
  set logArg := max (2 : ℝ) ((2 + c⁻¹) * Δ₀ / ε); set log_c := Real.log logArg
  have hlog_c_ge : 1 / 2 ≤ log_c := by
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h0 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h0; exact h0
    exact h2.trans (Real.log_le_log (by norm_num) (le_max_left _ _))
  have hlog_c_le : log_c ≤ logTerm :=
    Real.log_le_log (by positivity) (max_le_max_left 2 (by gcongr))
  have hlogTerm_ge : 1 / 2 ≤ logTerm := hlog_c_ge.trans hlog_c_le
  let k : ℕ := Nat.ceil (log_c / Real.log r)
  have hk_ge : log_c / Real.log r ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < log_c / Real.log r + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith only [hlog_c_ge]) hlogr_pos.le)
  have hk1_le : (k : ℝ) + 1 ≤ (6 + 128 * κ / Real.sqrt n) * logTerm := by
    have hinv_r := inv_log_min_two_le hc_pos
    have hc8 : 8 / c ≤ 128 * κ / Real.sqrt n := by
      linarith only [hc_inv_le, show 8 * c⁻¹ = 8 / c by ring,
        show 8 * (16 * κ / Real.sqrt n) = 128 * κ / Real.sqrt n by ring]
    have h1 : log_c / Real.log r ≤ logTerm * (2 + 128 * κ / Real.sqrt n) := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hinv_r (by linarith only [hlog_c_ge])).trans
        (mul_le_mul hlog_c_le (by linarith only [hc8]) (by positivity)
          (by linarith only [hlogTerm_ge]))
    linarith only [hk_lt, h1, show (6 + 128 * κ / Real.sqrt n) * logTerm =
      logTerm * (2 + 128 * κ / Real.sqrt n) + 4 * logTerm by ring, hlogTerm_ge]
  set T₁ : ℝ := 40 + 128 * ηval ^ 2 * P.ℓ₂ ^ 2
  set T₂ : ℝ := 16 * (b : ℝ) * (m : ℝ) * ηval * innerJ P b ηval
  set T₃ : ℝ := 10 * (k : ℝ) * ((k : ℝ) + 1) * (m : ℝ) * innerJ P b ηval * (b : ℝ) *
    (8 * (t₀ : ℝ) * ηval + 4 / σ)
  set R : ℝ := T₁ + T₂ + T₃
  obtain ⟨hR_ge40, hR_le_ub⟩ :=
    svrg_R_le_ub P hb1 hb_le_sqrt ht0_le_3sqrt hk1_le (by linarith only [hlogTerm_ge])
  let β : ℝ := (1 - 1 / Real.sqrt 2) * Real.sqrt gap
  let M : ℕ := Nat.ceil (Real.log (14 * R) / (2 * β))
  obtain ⟨hρ_sq_R, hM_le_R⟩ := fastMixRate_sq_mul_le P hR_ge40
  have hT₁_nn : 0 ≤ T₁ := by positivity
  have hJ_nn : 0 ≤ (m : ℝ) * innerJ P b ηval :=
    mul_nonneg (Nat.cast_nonneg m) (innerJ_pos P b hη_pos).le
  have hT₂_nn : 0 ≤ T₂ := by
    rw [show T₂ = (16 * (b : ℝ) * ηval) * ((m : ℝ) * innerJ P b ηval) by dsimp only [T₂]; ring]
    exact mul_nonneg (by positivity) hJ_nn
  have hT₃_nn : 0 ≤ T₃ := by
    rw [show T₃ = (10 * (k : ℝ) * ((k : ℝ) + 1)) * ((m : ℝ) * innerJ P b ηval) * (b : ℝ) *
      (8 * (t₀ : ℝ) * ηval + 4 / σ) by dsimp only [T₃]; ring]; positivity
  have hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * (η : ℝ) ^ 2 * P.ℓ₂ ^ 2) ≤ 1 := by
    rw [hη_val]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hT₂_nn, hT₃_nn] : T₁ ≤ R)
      (sq_nonneg _)).trans hρ_sq_R
  have hJρ : 16 * (b : ℝ) * (m : ℝ) * (η : ℝ) * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1 := by
    rw [hη_val]
    exact (le_of_eq (by dsimp only [T₂]; ring)).trans
      ((mul_le_mul_of_nonneg_left (by linarith only [hT₁_nn, hT₃_nn] : T₂ ≤ R)
        (sq_nonneg _)).trans hρ_sq_R)
  have hk_rho : 10 * (k : ℝ) * ((k : ℝ) + 1) * fastMixRate P.hW_gm M ^ 2 * (m : ℝ) *
      innerJ P b η * (b : ℝ) * (8 * (t₀ : ℝ) * (η : ℝ) + 4 / σ) ≤ 1 := by
    rw [hη_val]
    exact (le_of_eq (by dsimp only [T₃]; ring)).trans
      ((mul_le_mul_of_nonneg_left (by linarith only [hT₁_nn, hT₂_nn] : T₃ ≤ R)
        (sq_nonneg _)).trans hρ_sq_R)
  let p : unitInterval := ⟨(t₀ : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg t₀),
    inv_le_one_of_one_le₀ (by exact_mod_cast ht0_ge1)⟩
  obtain ⟨hInt, hBd⟩ := theorem_strong_at P hη_coe_pos hηL M hb1 ht0_ge1 hp_bound hρ hJρ x0 k
    hk_rho hxStar
  have hBd_eps : ((2 + c⁻¹) / r ^ (k + 1)) * Δ₀ ≤ ε := by
    have hlog_pow : log_c ≤ Real.log (r ^ (k + 1)) := by
      rw [Real.log_pow]; push_cast
      have hmul := mul_le_mul_of_nonneg_right
        (by linarith only [hk_ge] : log_c / Real.log r ≤ (k : ℝ) + 1) hlogr_pos.le
      rwa [div_mul_cancel₀ _ hlogr_pos.ne'] at hmul
    have h1 := (le_max_right _ _).trans
      ((Real.log_le_log_iff (by positivity) (pow_pos hr_pos _)).mp hlog_pow)
    rw [div_le_iff₀ hε] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hr_pos _)]
    exact h1.trans_eq (mul_comm _ _)
  have hk1_cast : ((k + 1 : ℕ) : ℝ) ≤ (6 + 128 * κ / Real.sqrt n) * logTerm := by
    push_cast; exact hk1_le
  have hSFO : ((k + 1 : ℕ) : ℝ) * ((n : ℝ) + (t₀ : ℝ) * (b : ℝ)) ≤
      384 * ((n : ℝ) + κ * Real.sqrt n) * logTerm := by
    have htb_real : (n : ℝ) + (t₀ : ℝ) * (b : ℝ) ≤ 3 * (n : ℝ) := by
      have htb_r : (t₀ : ℝ) * (b : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast htb_le_2n
      linarith only [htb_r]
    have h1 := mul_le_mul hk1_cast htb_real (by positivity) (by positivity)
    have hid : ((6 + 128 * κ / Real.sqrt n) * logTerm) * (3 * (n : ℝ)) =
        (18 * (n : ℝ) + 384 * κ * Real.sqrt n) * logTerm := by
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hdiv : (n : ℝ) / Real.sqrt n = Real.sqrt n := by
        field_simp [hsqrt_n_pos.ne']; rw [sq, hsq]
      calc ((6 + 128 * κ / Real.sqrt n) * logTerm) * (3 * (n : ℝ))
          = (18 * (n : ℝ) + 384 * κ * ((n : ℝ) / Real.sqrt n)) * logTerm := by ring
        _ = (18 * (n : ℝ) + 384 * κ * Real.sqrt n) * logTerm := by rw [hdiv]
    have h18_384 : (18 * (n : ℝ) + 384 * κ * Real.sqrt n) * logTerm ≤
        384 * ((n : ℝ) + κ * Real.sqrt n) * logTerm :=
      mul_le_mul_of_nonneg_right (by linarith only [hn_pos]) (by linarith only [hlogTerm_ge])
    exact h1.trans (hid ▸ h18_384)
  have hM_le : (M : ℝ) ≤ 4 * Real.log (14 * R_ub) / Real.sqrt gap := by
    have hlog_R : Real.log (14 * R) ≤ Real.log (14 * R_ub) :=
      Real.log_le_log (by linarith only [hR_ge40])
        (mul_le_mul_of_nonneg_left hR_le_ub (by norm_num))
    exact hM_le_R.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_R (by norm_num)) (Real.sqrt_nonneg _))
  have hComm : 4 * ((k + 1 : ℕ) : ℝ) * (t₀ : ℝ) * (M : ℝ) ≤
      6144 * Real.log (14 * R_ub) * ((Real.sqrt n + κ) / Real.sqrt gap) * logTerm := by
    have h1 := mul_le_mul hk1_cast ht0_le_3sqrt (Nat.cast_nonneg t₀) (by positivity)
    have hid : ((6 + 128 * κ / Real.sqrt n) * logTerm) * (3 * Real.sqrt n) =
        (18 * Real.sqrt n + 384 * κ) * logTerm := by
      field_simp [hsqrt_n_pos.ne']; ring
    have h18_384 : (18 * Real.sqrt n + 384 * κ) * logTerm ≤ 384 * (Real.sqrt n + κ) * logTerm :=
      mul_le_mul_of_nonneg_right (by linarith only [hsqrt_n_pos]) (by linarith only [hlogTerm_ge])
    have hkt : ((k + 1 : ℕ) : ℝ) * (t₀ : ℝ) ≤ 384 * (Real.sqrt n + κ) * logTerm :=
      h1.trans (hid ▸ h18_384)
    have hktM := mul_le_mul hkt hM_le (Nat.cast_nonneg M) (by positivity)
    linarith only [hktM, show 4 * ((384 * (Real.sqrt n + κ) * logTerm) *
      (4 * Real.log (14 * R_ub) / Real.sqrt gap)) =
      6144 * Real.log (14 * R_ub) * ((Real.sqrt n + κ) / Real.sqrt gap) * logTerm by ring]
  exact ⟨b, t₀, k, M, η, p, hb1, ht0_ge1, hη_pos, rfl, hInt, hBd.trans hBd_eps, hSFO, hComm⟩

end PMGTSVRGConvergence

end Papers.arxiv_2402_02356

end
