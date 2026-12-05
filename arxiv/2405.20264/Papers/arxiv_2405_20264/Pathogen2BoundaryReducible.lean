module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clotilde Djuikem, Julien Arino,
   "Transmission of multiple pathogens across species", arXiv:2405.20264 (v1),
   https://arxiv.org/abs/2405.20264, DOI: https://doi.org/10.1007/s11538-025-01469-3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20264.Pathogen2Boundary

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducible Pathogen-2 Boundary Stability at `R_0^2 ≤ 1` (`arXiv:2405.20264v1`)

This module completes the boundary analysis of `th:exist-mixed-EP` at `R_0^2 ≤ 1` when
cross-species pathogen-2 transmission is reducible:
1. **Case B (`β₀₁₁ = 0`)**: decoupled species-0 exponential/critical Lyapunov stability &
   convergence (`p2CaseB_species0`), and cascading species-1 stability & convergence
   (`p2CaseB_species1`, `p2CaseB_stable_and_tendsto`).
2. **Case C (`β₁₀₁ = 0`)**: species-swap involution (`swapSpecies2P2V`,
   `p2CaseC_stable_and_tendsto`).
3. **Unified `R_0^2 ≤ 1` stability & convergence**: `pathogen2_lyapunovStable_omegaSet_of_le_one`,
   `pathogen2_tendsto_zero_omegaSet_of_le_one`, and full `omegaSet`-relative stability & global
   attractivity for the restricted pathogen-2 subsystem (`subsystem_2p1v_omegaSet_gas_of_le_one`).

All declarations live in `namespace Papers.arxiv_2405_20264` under standard Lean axioms only.
-/

noncomputable section

namespace Papers.arxiv_2405_20264

open Topology Filter
open scoped Matrix

public section

/-! ### 1. Case B (`β₀₁₁ = 0`): Species 0 Decoupled Boundary Analysis -/

section CaseBSpecies0

private lemma p2CaseB_species0_subcrit {p : ModelParams (Fin 2) (Fin 2)}
    (h01 : p.β 0 1 1 = 0) (hB00 : BvMatrix p 1 0 0 < 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ T ≥ (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) T x →
      x 0 ∈ omegaSet p →
      x 0 (CompIdx.L 0 1) < δ ∧ x 0 (CompIdx.I 0 1) < δ →
      ∀ t ∈ Set.Icc 0 T, x t (CompIdx.L 0 1) < ε ∧ x t (CompIdx.I 0 1) < ε) ∧
    (∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsGlobalForwardODESol (slirVecField p) Set.univ (x 0) x →
      x 0 ∈ omegaSet p →
      Filter.Tendsto (fun t ↦ x t (CompIdx.L 0 1)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t ↦ x t (CompIdx.I 0 1)) Filter.atTop (𝓝 0)) := by
  let B00 : ℝ := BvMatrix p 1 0 0
  have hB00_nn : 0 ≤ B00 := BvMatrix_nonneg p 1 0 0
  let θ : ℝ := min (p.d 0) (min ((1 - B00) * p.ε 0 1 / (2 * (B00 + 1)))
    ((1 - B00) * (p.γ 0 1 + p.d 0) / 2))
  have h1B : 0 < 1 - B00 := sub_pos.mpr hB00
  have hθ_pos : 0 < θ := by
    have hε01 := p.hε 0 1
    have hγ01 := p.hγ 0 1
    have hd0 := p.hd 0
    exact lt_min hd0 (lt_min (by positivity) (by positivity))
  have hθ_d : θ ≤ p.d 0 := min_le_left _ _
  have hθ_B : θ ≤ (1 - B00) * p.ε 0 1 / (2 * (B00 + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hθ_g : θ ≤ (1 - B00) * (p.γ 0 1 + p.d 0) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  let V : (CompIdx (Fin 2) (Fin 2) → ℝ) → ℝ := fun y ↦
    (p.ε 0 1 + θ) * y (CompIdx.L 0 1) + (p.ε 0 1 + p.d 0) * y (CompIdx.I 0 1)
  let Vd : (CompIdx (Fin 2) (Fin 2) → ℝ) → ℝ := fun y ↦
    (p.ε 0 1 + θ) * slirVecField p y (CompIdx.L 0 1) +
      (p.ε 0 1 + p.d 0) * slirVecField p y (CompIdx.I 0 1)
  have hderiv_bd : ∀ y ∈ omegaSet p, Vd y ≤ -θ * V y := fun y hy ↦ by
    have hynn := ((mem_omegaSet_iff p y).mp hy).1
    have hSy := omegaSet_S_le hy 0
    have he0 : p.ε 0 1 ≠ 0 := (p.hε 0 1).ne'
    have he0d : p.ε 0 1 + p.d 0 ≠ 0 := (add_pos (p.hε 0 1) (p.hd 0)).ne'
    have hg0d : p.γ 0 1 + p.d 0 ≠ 0 := (add_pos (p.hγ 0 1) (p.hd 0)).ne'
    have hβS : p.β 0 0 1 * S0 p 0 =
        B00 * ((p.ε 0 1 + p.d 0) * (p.γ 0 1 + p.d 0) / p.ε 0 1) := by
      dsimp [B00]; rw [BvMatrix_apply]; field_simp [he0, he0d, hg0d]
    have hL_eq : slirVecField p y (CompIdx.L 0 1) =
        p.β 0 0 1 * y (CompIdx.I 0 1) * y (CompIdx.S 0) -
          (p.ε 0 1 + p.d 0) * y (CompIdx.L 0 1) := by
      rw [slirVecField_2p2v_L, h01, zero_mul, add_zero]
    have hS_le : (p.ε 0 1 + θ) * (p.β 0 0 1 * y (CompIdx.I 0 1) * y (CompIdx.S 0)) ≤
        (p.ε 0 1 + θ) * (p.β 0 0 1 * S0 p 0 * y (CompIdx.I 0 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hSy (mul_nonneg (p.hβ 0 0 1) (hynn (CompIdx.I 0 1)))
      have h2 := mul_le_mul_of_nonneg_left h1 (add_pos (p.hε 0 1) hθ_pos).le
      nlinarith
    have hB_mul : B00 * θ / p.ε 0 1 ≤ (1 - B00) / 2 := by
      rw [div_le_div_iff₀ (p.hε 0 1) (by norm_num)]
      have hmul : θ * (2 * (B00 + 1)) ≤ (1 - B00) * p.ε 0 1 :=
        (le_div_iff₀ (by positivity : 0 < 2 * (B00 + 1))).mp hθ_B
      nlinarith
    have hcoeff_I : (p.ε 0 1 + θ) * (p.β 0 0 1 * S0 p 0) -
        (p.ε 0 1 + p.d 0) * (p.γ 0 1 + p.d 0) ≤ -θ * (p.ε 0 1 + p.d 0) := by
      have hfactor : (p.ε 0 1 + θ) * (p.β 0 0 1 * S0 p 0) -
          (p.ε 0 1 + p.d 0) * (p.γ 0 1 + p.d 0) =
          (p.ε 0 1 + p.d 0) * ((p.γ 0 1 + p.d 0) * (B00 - 1 + B00 * θ / p.ε 0 1)) := by
        rw [hβS]; field_simp [he0]; ring
      rw [hfactor]
      have hbr : B00 - 1 + B00 * θ / p.ε 0 1 ≤ -(1 - B00) / 2 := by linarith
      have h2 : (p.γ 0 1 + p.d 0) * (B00 - 1 + B00 * θ / p.ε 0 1) ≤ -θ := by
        nlinarith [add_pos (p.hγ 0 1) (p.hd 0)]
      nlinarith [add_pos (p.hε 0 1) (p.hd 0)]
    have hI_bd : ((p.ε 0 1 + θ) * (p.β 0 0 1 * S0 p 0) -
        (p.ε 0 1 + p.d 0) * (p.γ 0 1 + p.d 0)) * y (CompIdx.I 0 1) ≤
        -θ * (p.ε 0 1 + p.d 0) * y (CompIdx.I 0 1) :=
      mul_le_mul_of_nonneg_right hcoeff_I (hynn _)
    have hL_bd : -θ * (p.ε 0 1 + p.d 0) * y (CompIdx.L 0 1) ≤
        -θ * (p.ε 0 1 + θ) * y (CompIdx.L 0 1) := by
      nlinarith [mul_nonneg hθ_pos.le (hynn (CompIdx.L 0 1))]
    dsimp [Vd, V]
    rw [hL_eq, slirVecField_2p2v_I]
    linarith
  have hlow : ∀ {y : CompIdx (Fin 2) (Fin 2) → ℝ}, (∀ c, 0 ≤ y c) →
      p.ε 0 1 * y (CompIdx.L 0 1) ≤ V y ∧ p.ε 0 1 * y (CompIdx.I 0 1) ≤ V y := fun hy ↦ by
    dsimp [V]
    refine ⟨?_, ?_⟩
    · nlinarith [hy (CompIdx.L 0 1), hy (CompIdx.I 0 1), p.hd 0, p.hε 0 1]
    · nlinarith [hy (CompIdx.L 0 1), hy (CompIdx.I 0 1), p.hd 0, p.hε 0 1]
  have hup : ∀ {y : CompIdx (Fin 2) (Fin 2) → ℝ}, (∀ c, 0 ≤ y c) →
      V y ≤ (2 * p.ε 0 1 + p.d 0 + θ) * max (y (CompIdx.L 0 1)) (y (CompIdx.I 0 1)) :=
    fun {y} hy ↦ by
      set M := max (y (CompIdx.L 0 1)) (y (CompIdx.I 0 1))
      have hL : y (CompIdx.L 0 1) ≤ M := le_max_left _ _
      have hI : y (CompIdx.I 0 1) ≤ M := le_max_right _ _
      dsimp [V]
      nlinarith [add_pos (p.hε 0 1) hθ_pos, add_pos (p.hε 0 1) (p.hd 0)]
  let C : ℝ := 2 * p.ε 0 1 + p.d 0 + θ
  have hC : 0 < C := by have := p.hε 0 1; have := p.hd 0; positivity
  constructor
  · intro ε hε
    refine ⟨ε * p.ε 0 1 / (C + 1), by have hε01 := p.hε 0 1; positivity,
      fun T _ x hx hx₀ hδ t ht ↦ ?_⟩
    have hx_om := mem_omegaSet_of_isLocalForwardODESol p hx₀ hx
    have hx₀_nn := ((mem_omegaSet_iff p _).mp hx₀).1
    have ht_nn := ((mem_omegaSet_iff p _).mp (hx_om t ht)).1
    have hV_cont : ContinuousOn (fun s ↦ V (x s)) (Set.Icc 0 T) :=
      (continuousOn_const.mul ((continuous_apply _).comp_continuousOn hx.continuousOn)).add
        (continuousOn_const.mul ((continuous_apply _).comp_continuousOn hx.continuousOn))
    have hV_deriv : ∀ s ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun τ ↦ V (x τ)) (Vd (x s)) (Set.Ici s) s := fun s hs ↦
      ((slir_coord_deriv_local hx hs (CompIdx.L 0 1)).const_mul _).add
        ((slir_coord_deriv_local hx hs (CompIdx.I 0 1)).const_mul _)
    have hVt := antitone_Icc_of_hasDerivWithinAt_nonpos hV_cont hV_deriv
      (fun s hs ↦ by
        have hm := hx_om s (Set.Ico_subset_Icc_self hs)
        have hsnn := ((mem_omegaSet_iff p _).mp hm).1
        have hVnn : 0 ≤ V (x s) := by
          dsimp [V]
          exact add_nonneg (mul_nonneg (add_pos (p.hε 0 1) hθ_pos).le (hsnn _))
            (mul_nonneg (add_pos (p.hε 0 1) (p.hd 0)).le (hsnn _))
        exact (hderiv_bd _ hm).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ_pos.le)
          hVnn)) ht
    have hV0_lt : V (x 0) < p.ε 0 1 * ε := by
      have hM : max (x 0 (CompIdx.L 0 1)) (x 0 (CompIdx.I 0 1)) < ε * p.ε 0 1 / (C + 1) :=
        max_lt hδ.1 hδ.2
      have h1 := (hup hx₀_nn).trans_lt (mul_lt_mul_of_pos_left hM hC)
      have h2 : C * (ε * p.ε 0 1 / (C + 1)) ≤ p.ε 0 1 * ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith [mul_pos hε (p.hε 0 1)]
      exact h1.trans_le h2
    have hlo := hlow ht_nn
    exact ⟨(mul_lt_mul_iff_right₀ (p.hε 0 1)).mp (hlo.1.trans_lt (hVt.trans_lt hV0_lt)),
      (mul_lt_mul_iff_right₀ (p.hε 0 1)).mp (hlo.2.trans_lt (hVt.trans_lt hV0_lt))⟩
  · intro x hx hx₀
    have hx_om : ∀ t ≥ (0 : ℝ), x t ∈ omegaSet p :=
      fun t ht ↦ isPositivelyInvariant_omegaSet p x hx hx₀ t ht
    have hx_nn : ∀ t ≥ (0 : ℝ), ∀ c, 0 ≤ x t c :=
      fun t ht ↦ ((mem_omegaSet_iff p _).mp (hx_om t ht)).1
    have hV_cont : ContinuousOn (fun s ↦ V (x s)) (Set.Ici 0) :=
      (continuousOn_const.mul ((continuous_apply _).comp_continuousOn hx.continuousOn)).add
        (continuousOn_const.mul ((continuous_apply _).comp_continuousOn hx.continuousOn))
    have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ V (x τ)) (Vd (x s)) (Set.Ici s) s := fun s hs ↦
      ((slir_coord_deriv_global hx hs (CompIdx.L 0 1)).const_mul _).add
        ((slir_coord_deriv_global hx hs (CompIdx.I 0 1)).const_mul _)
    have hV_exp : ∀ t ≥ (0 : ℝ), V (x t) ≤ V (x 0) * Real.exp (-θ * t) := fun t ht ↦ by
      simpa only [sub_zero] using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont
        hV_deriv (fun s hs ↦ hderiv_bd _ (hx_om s hs)) ht
    have hV_lim : Filter.Tendsto (fun t ↦ V (x t)) Filter.atTop (𝓝 0) := by
      have hpow : Filter.Tendsto (fun t ↦ (-θ) * t) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hθ_pos) Filter.tendsto_id
      have htop : Filter.Tendsto (fun t ↦ V (x 0) * Real.exp (-θ * t)) Filter.atTop (𝓝 0) := by
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hpow).const_mul (V (x 0))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by
          have htnn := hx_nn t ht
          dsimp [V]
          nlinarith [p.hε 0 1, p.hd 0, htnn (CompIdx.L 0 1), htnn (CompIdx.I 0 1)]⟩)
        (Filter.eventually_atTop.mpr ⟨0, hV_exp⟩)
    have htop : Filter.Tendsto (fun t ↦ (p.ε 0 1)⁻¹ * V (x t)) Filter.atTop (𝓝 0) := by
      simpa [mul_zero] using hV_lim.const_mul (p.ε 0 1)⁻¹
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hx_nn t ht _⟩)
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦
          (le_inv_mul_iff₀ (p.hε 0 1)).mpr (hlow (hx_nn t ht)).1⟩),
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hx_nn t ht _⟩)
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦
          (le_inv_mul_iff₀ (p.hε 0 1)).mpr (hlow (hx_nn t ht)).2⟩)⟩

private lemma p2CaseB_species0_crit {p : ModelParams (Fin 2) (Fin 2)}
    (h01 : p.β 0 1 1 = 0) (hB00 : BvMatrix p 1 0 0 = 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ T ≥ (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) T x →
      x 0 ∈ omegaSet p →
      x 0 (CompIdx.L 0 1) < δ ∧ x 0 (CompIdx.I 0 1) < δ →
      ∀ t ∈ Set.Icc 0 T, x t (CompIdx.L 0 1) < ε ∧ x t (CompIdx.I 0 1) < ε) ∧
    (∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsGlobalForwardODESol (slirVecField p) Set.univ (x 0) x →
      x 0 ∈ omegaSet p →
      Filter.Tendsto (fun t ↦ x t (CompIdx.L 0 1)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t ↦ x t (CompIdx.I 0 1)) Filter.atTop (𝓝 0)) := by
  have he0 : p.ε 0 1 ≠ 0 := (p.hε 0 1).ne'
  have hβ00 : 0 < p.β 0 0 1 := by
    by_contra hle; push Not at hle
    have hzero : p.β 0 0 1 = 0 := le_antisymm hle (p.hβ 0 0 1)
    rw [BvMatrix_apply, hzero, zero_mul, zero_mul, zero_div] at hB00
    norm_num at hB00
  let k0 : ℝ := (p.ε 0 1 + p.d 0) / p.ε 0 1
  have hk0_ge : 1 ≤ k0 := (one_le_div (p.hε 0 1)).mpr (by linarith [p.hd 0])
  let W : (CompIdx (Fin 2) (Fin 2) → ℝ) → ℝ := fun y ↦
    y (CompIdx.L 0 1) + k0 * y (CompIdx.I 0 1)
  let Wd : (CompIdx (Fin 2) (Fin 2) → ℝ) → ℝ := fun y ↦
    slirVecField p y (CompIdx.L 0 1) + k0 * slirVecField p y (CompIdx.I 0 1)
  have hWd_bd : ∀ y ∈ omegaSet p, Wd y ≤ -p.β 0 0 1 * y (CompIdx.I 0 1) ^ 2 := fun y hy ↦ by
    have hynn := ((mem_omegaSet_iff p y).mp hy).1
    have hSLI := omegaSet_S_add_LI_le hy 0
    have he0d : p.ε 0 1 + p.d 0 ≠ 0 := (add_pos (p.hε 0 1) (p.hd 0)).ne'
    have hg0d : p.γ 0 1 + p.d 0 ≠ 0 := (add_pos (p.hγ 0 1) (p.hd 0)).ne'
    have hβS : p.β 0 0 1 * S0 p 0 = (p.ε 0 1 + p.d 0) * (p.γ 0 1 + p.d 0) / p.ε 0 1 := by
      have h1 := hB00; rw [BvMatrix_apply] at h1
      field_simp [he0, he0d, hg0d] at h1 ⊢; linarith
    have hWd_eq : Wd y = p.β 0 0 1 * y (CompIdx.I 0 1) * y (CompIdx.S 0) -
        ((p.ε 0 1 + p.d 0) * (p.γ 0 1 + p.d 0) / p.ε 0 1) * y (CompIdx.I 0 1) := by
      dsimp [Wd, k0]
      rw [slirVecField_2p2v_L, h01, zero_mul, add_zero, slirVecField_2p2v_I]
      field_simp [he0]; ring
    rw [hWd_eq, ← hβS]
    have hS_I : y (CompIdx.S 0) ≤ S0 p 0 - y (CompIdx.I 0 1) := by
      linarith [hynn (CompIdx.L 0 1)]
    have h1 : p.β 0 0 1 * y (CompIdx.I 0 1) * y (CompIdx.S 0) ≤
        p.β 0 0 1 * y (CompIdx.I 0 1) * (S0 p 0 - y (CompIdx.I 0 1)) :=
      mul_le_mul_of_nonneg_left hS_I (mul_nonneg hβ00.le (hynn _))
    linarith
  have hlow : ∀ {y : CompIdx (Fin 2) (Fin 2) → ℝ}, (∀ c, 0 ≤ y c) →
      y (CompIdx.L 0 1) ≤ W y ∧ y (CompIdx.I 0 1) ≤ W y := fun hy ↦ by
    dsimp [W]
    refine ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (hy _)), ?_⟩
    nlinarith [hy (CompIdx.L 0 1), hy (CompIdx.I 0 1)]
  have hup : ∀ {y : CompIdx (Fin 2) (Fin 2) → ℝ}, (∀ c, 0 ≤ y c) →
      W y ≤ (1 + k0) * max (y (CompIdx.L 0 1)) (y (CompIdx.I 0 1)) := fun {y} hy ↦ by
    dsimp [W]
    nlinarith [le_max_left (y (CompIdx.L 0 1)) (y (CompIdx.I 0 1)),
      le_max_right (y (CompIdx.L 0 1)) (y (CompIdx.I 0 1)), hk0_ge]
  constructor
  · intro ε hε
    refine ⟨ε / (1 + k0 + 1), by positivity, fun T _ x hx hx₀ hδ t ht ↦ ?_⟩
    have hx_om := mem_omegaSet_of_isLocalForwardODESol p hx₀ hx
    have hx₀_nn := ((mem_omegaSet_iff p _).mp hx₀).1
    have ht_nn := ((mem_omegaSet_iff p _).mp (hx_om t ht)).1
    have hW_cont : ContinuousOn (fun s ↦ W (x s)) (Set.Icc 0 T) :=
      ((continuous_apply _).comp_continuousOn hx.continuousOn).add
        (continuousOn_const.mul ((continuous_apply _).comp_continuousOn hx.continuousOn))
    have hW_deriv : ∀ s ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun τ ↦ W (x τ)) (Wd (x s)) (Set.Ici s) s := fun s hs ↦
      (slir_coord_deriv_local hx hs (CompIdx.L 0 1)).add
        ((slir_coord_deriv_local hx hs (CompIdx.I 0 1)).const_mul _)
    have hWt := antitone_Icc_of_hasDerivWithinAt_nonpos hW_cont hW_deriv
      (fun s hs ↦ (hWd_bd _ (hx_om s (Set.Ico_subset_Icc_self hs))).trans
        (by nlinarith [sq_nonneg (x s (CompIdx.I 0 1)), hβ00])) ht
    have hW0_lt : W (x 0) < ε := by
      have hM : max (x 0 (CompIdx.L 0 1)) (x 0 (CompIdx.I 0 1)) < ε / (1 + k0 + 1) :=
        max_lt hδ.1 hδ.2
      have h1 := (hup hx₀_nn).trans_lt (mul_lt_mul_of_pos_left hM (by positivity))
      have h2 : (1 + k0) * (ε / (1 + k0 + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      exact h1.trans_le h2
    have hlo := hlow ht_nn
    exact ⟨hlo.1.trans_lt (hWt.trans_lt hW0_lt), hlo.2.trans_lt (hWt.trans_lt hW0_lt)⟩
  · intro x hx hx₀
    have hx_om : ∀ t ≥ (0 : ℝ), x t ∈ omegaSet p :=
      fun t ht ↦ isPositivelyInvariant_omegaSet p x hx hx₀ t ht
    have hx_nn : ∀ t ≥ (0 : ℝ), ∀ c, 0 ≤ x t c :=
      fun t ht ↦ ((mem_omegaSet_iff p _).mp (hx_om t ht)).1
    have hW_cont : ContinuousOn (fun s ↦ W (x s)) (Set.Ici 0) :=
      ((continuous_apply _).comp_continuousOn hx.continuousOn).add
        (continuousOn_const.mul ((continuous_apply _).comp_continuousOn hx.continuousOn))
    have hW_deriv : ∀ s ≥ (0 : ℝ),
        HasDerivWithinAt (fun τ ↦ W (x τ)) (Wd (x s)) (Set.Ici s) s := fun s hs ↦
      (slir_coord_deriv_global hx hs (CompIdx.L 0 1)).add
        ((slir_coord_deriv_global hx hs (CompIdx.I 0 1)).const_mul _)
    have hW_nonpos : ∀ s ≥ (0 : ℝ), Wd (x s) ≤ 0 := fun s hs ↦
      (hWd_bd _ (hx_om s hs)).trans (by nlinarith [sq_nonneg (x s (CompIdx.I 0 1)), hβ00])
    have hW_anti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → W (x b) ≤ W (x a) := fun a b ha hab ↦
      antitone_Icc_of_hasDerivWithinAt_nonpos (hW_cont.mono fun _ ht ↦ ha.trans ht.1)
        (fun s hs ↦ hW_deriv s (ha.trans hs.1)) (fun s hs ↦ hW_nonpos s (ha.trans hs.1))
        ⟨hab, le_rfl⟩
    have hW_nn : ∀ t ≥ (0 : ℝ), 0 ≤ W (x t) := fun t ht ↦ by
      have := hx_nn t ht
      dsimp [W]
      exact add_nonneg (this _) (mul_nonneg (by positivity) (this _))
    have hW_lim : Filter.Tendsto (fun t ↦ W (x t)) Filter.atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      by_contra hnot; push Not at hnot
      obtain ⟨η, hη, hinf⟩ := hnot
      have hW_ge : ∀ s ≥ (0 : ℝ), η ≤ W (x s) := fun s hs ↦ by
        obtain ⟨t, ht, hdist⟩ := hinf s
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hW_nn t (hs.trans ht))] at hdist
        exact hdist.trans (hW_anti hs ht)
      let c_min : ℝ := η / (2 * (1 + k0))
      have hc_min : 0 < c_min := by positivity
      let η₁ : ℝ := min (c_min * Real.exp (-(p.γ 0 1 + p.d 0)))
        ((c_min * Real.exp (-(p.ε 0 1 + p.d 0)) * p.ε 0 1 / (p.γ 0 1 + p.d 0)) *
          (1 - Real.exp (-(p.γ 0 1 + p.d 0) * (1 / 2))))
      have hη₁ : 0 < η₁ := by
        have := p.hε 0 1; have := p.hγ 0 1; have := p.hd 0
        exact lt_min (by positivity) (mul_pos (by positivity) (sub_pos.mpr
          (Real.exp_lt_one_iff.mpr (by nlinarith [add_pos (p.hγ 0 1) (p.hd 0)]))))
      let Δ : ℝ := p.β 0 0 1 * η₁ ^ 2
      have hΔ : 0 < Δ := by positivity
      have hstep : ∀ t₀ ≥ (0 : ℝ), W (x (t₀ + 1)) ≤ W (x t₀) - Δ / 2 := fun t₀ ht₀ ↦ by
        have hM_ge : c_min ≤ max (x t₀ (CompIdx.L 0 1)) (x t₀ (CompIdx.I 0 1)) := by
          have h1 := hup (hx_nn t₀ ht₀)
          have h2 := hW_ge t₀ ht₀
          by_contra hlt; push Not at hlt
          have h3 : W (x t₀) < (1 + k0) * c_min := h1.trans_lt (mul_lt_mul_of_pos_left hlt
            (by positivity))
          have h4 : (1 + k0) * c_min = η / 2 := by
            dsimp [c_min]; field_simp [(by positivity : 0 < 1 + k0).ne']
          linarith
        have hdrop := sub_le_of_hasDerivWithinAt_le_neg_const (a := t₀ + 1 / 2) (b := t₀ + 1)
          (Δ := Δ) (by linarith)
          (hW_cont.mono fun _ hs ↦ le_trans (add_nonneg ht₀ (by norm_num)) hs.1)
          (fun s hs ↦ hW_deriv s (le_trans (add_nonneg ht₀ (by norm_num)) hs.1))
          (fun s hs ↦ by
            have hs0 : 0 ≤ s := le_trans (add_nonneg ht₀ (by norm_num)) hs.1
            have hI := p2_I_lower_of_L_or_I_ge hx hx_nn ht₀ hc_min.le 0
              (le_max_iff.mp hM_ge) s (Set.Ico_subset_Icc_self hs)
            have hI_ge : η₁ ≤ x s (CompIdx.I 0 1) := hI
            have hsq : η₁ ^ 2 ≤ x s (CompIdx.I 0 1) ^ 2 := by nlinarith
            exact (hWd_bd _ (hx_om s hs0)).trans (by dsimp [Δ]; nlinarith [hβ00]))
        have hanti : W (x (t₀ + 1 / 2)) ≤ W (x t₀) := hW_anti ht₀ (by linarith)
        have heq : t₀ + 1 - (t₀ + 1 / 2) = 1 / 2 := by ring
        linarith [hdrop, heq]
      have hiter : ∀ k : ℕ, W (x (k : ℝ)) ≤ W (x 0) - (k : ℝ) * (Δ / 2) := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
            have hs := hstep k (Nat.cast_nonneg k)
            push_cast; linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (W (x 0) / (Δ / 2))
      have hneg := hiter k
      have hk_mul : W (x 0) < (k : ℝ) * (Δ / 2) := (div_lt_iff₀ (by positivity)).mp hk
      linarith [hW_nn k (Nat.cast_nonneg k)]
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW_lim
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hx_nn t ht _⟩)
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hlow (hx_nn t ht)).1⟩),
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW_lim
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ hx_nn t ht _⟩)
        (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hlow (hx_nn t ht)).2⟩)⟩

private lemma p2CaseB_species0 {p : ModelParams (Fin 2) (Fin 2)}
    (h01 : p.β 0 1 1 = 0) (hB00 : BvMatrix p 1 0 0 ≤ 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ T ≥ (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) T x →
      x 0 ∈ omegaSet p →
      x 0 (CompIdx.L 0 1) < δ ∧ x 0 (CompIdx.I 0 1) < δ →
      ∀ t ∈ Set.Icc 0 T, x t (CompIdx.L 0 1) < ε ∧ x t (CompIdx.I 0 1) < ε) ∧
    (∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsGlobalForwardODESol (slirVecField p) Set.univ (x 0) x →
      x 0 ∈ omegaSet p →
      Filter.Tendsto (fun t ↦ x t (CompIdx.L 0 1)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t ↦ x t (CompIdx.I 0 1)) Filter.atTop (𝓝 0)) := by
  rcases hB00.lt_or_eq with hlt | heq
  · exact p2CaseB_species0_subcrit h01 hlt
  · exact p2CaseB_species0_crit h01 heq

end CaseBSpecies0

/-! ### 2. Case B (`β₀₁₁ = 0`): Species 1 Cascading Boundary Analysis -/

section CaseBSpecies1

private def p2CaseB_U1 (p : ModelParams (Fin 2) (Fin 2)) (θ : ℝ)
    (y : CompIdx (Fin 2) (Fin 2) → ℝ) : ℝ :=
  (p.ε 1 1 + θ) * y (CompIdx.L 1 1) + (p.ε 1 1 + p.d 1) * y (CompIdx.I 1 1)

private def p2CaseB_U1_deriv (p : ModelParams (Fin 2) (Fin 2)) (θ : ℝ)
    (y : CompIdx (Fin 2) (Fin 2) → ℝ) : ℝ :=
  (p.ε 1 1 + θ) * slirVecField p y (CompIdx.L 1 1) +
    (p.ε 1 1 + p.d 1) * slirVecField p y (CompIdx.I 1 1)

private lemma p2CaseB_species1_lyap_bound (p : ModelParams (Fin 2) (Fin 2))
    (hB11 : BvMatrix p 1 1 1 ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ θ ∈ Set.Ioc 0 (p.d 1), ∃ c_err ≥ (0 : ℝ), c_err ≤ η ∧
      ∀ y ∈ omegaSet p,
        p2CaseB_U1_deriv p θ y ≤
          -θ * p2CaseB_U1 p θ y +
            ((p.ε 1 1 + p.d 1) * p.β 1 0 1 * S0 p 1) * y (CompIdx.I 0 1) + θ * c_err := by
  have he1 : p.ε 1 1 ≠ 0 := (p.hε 1 1).ne'
  have he1d : p.ε 1 1 + p.d 1 ≠ 0 := (add_pos (p.hε 1 1) (p.hd 1)).ne'
  have hg1d : p.γ 1 1 + p.d 1 ≠ 0 := (add_pos (p.hγ 1 1) (p.hd 1)).ne'
  have hβS : p.β 1 1 1 * S0 p 1 =
      BvMatrix p 1 1 1 * ((p.ε 1 1 + p.d 1) * (p.γ 1 1 + p.d 1) / p.ε 1 1) := by
    rw [BvMatrix_apply]; field_simp [he1, he1d, hg1d]
  rcases hB11.lt_or_eq with hlt | heq
  · let B11 := BvMatrix p 1 1 1
    let θ : ℝ := min (p.d 1) (min ((1 - B11) * p.ε 1 1 / (2 * (B11 + 1)))
      ((1 - B11) * (p.γ 1 1 + p.d 1) / 2))
    have hB11_nn : 0 ≤ B11 := BvMatrix_nonneg p 1 1 1
    have h1B : 0 < 1 - B11 := sub_pos.mpr hlt
    have hθ_pos : 0 < θ := by
      have hε11 := p.hε 1 1
      have hγ11 := p.hγ 1 1
      have hd1 := p.hd 1
      exact lt_min hd1 (lt_min (by positivity) (by positivity))
    have hθ_d : θ ≤ p.d 1 := min_le_left _ _
    have hθ_B : θ ≤ (1 - B11) * p.ε 1 1 / (2 * (B11 + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hθ_g : θ ≤ (1 - B11) * (p.γ 1 1 + p.d 1) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨θ, ⟨hθ_pos, hθ_d⟩, 0, le_rfl, hη.le, fun y hy ↦ ?_⟩
    have hynn := ((mem_omegaSet_iff p y).mp hy).1
    have hSy := omegaSet_S_le hy 1
    have hcross : (p.ε 1 1 + θ) * (p.β 1 0 1 * y (CompIdx.I 0 1) * y (CompIdx.S 1)) ≤
        (p.ε 1 1 + p.d 1) * p.β 1 0 1 * S0 p 1 * y (CompIdx.I 0 1) := by
      have h1 : p.β 1 0 1 * y (CompIdx.I 0 1) * y (CompIdx.S 1) ≤
          p.β 1 0 1 * y (CompIdx.I 0 1) * S0 p 1 :=
        mul_le_mul_of_nonneg_left hSy (mul_nonneg (p.hβ 1 0 1) (hynn _))
      have h2 : (p.ε 1 1 + θ) * (p.β 1 0 1 * y (CompIdx.I 0 1) * y (CompIdx.S 1)) ≤
          (p.ε 1 1 + p.d 1) * (p.β 1 0 1 * y (CompIdx.I 0 1) * S0 p 1) :=
        mul_le_mul (by linarith) h1 (mul_nonneg (mul_nonneg (p.hβ 1 0 1) (hynn _)) (hynn _))
          (add_pos (p.hε 1 1) (p.hd 1)).le
      linarith
    have hself_S : (p.ε 1 1 + θ) * (p.β 1 1 1 * y (CompIdx.I 1 1) * y (CompIdx.S 1)) ≤
        (p.ε 1 1 + θ) * (p.β 1 1 1 * S0 p 1 * y (CompIdx.I 1 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hSy (mul_nonneg (p.hβ 1 1 1) (hynn (CompIdx.I 1 1)))
      have h2 := mul_le_mul_of_nonneg_left h1 (add_pos (p.hε 1 1) hθ_pos).le
      nlinarith
    have hB_mul : B11 * θ / p.ε 1 1 ≤ (1 - B11) / 2 := by
      rw [div_le_div_iff₀ (p.hε 1 1) (by norm_num)]
      have hmul : θ * (2 * (B11 + 1)) ≤ (1 - B11) * p.ε 1 1 :=
        (le_div_iff₀ (by positivity : 0 < 2 * (B11 + 1))).mp hθ_B
      nlinarith
    have hcoeff_I : (p.ε 1 1 + θ) * (p.β 1 1 1 * S0 p 1) -
        (p.ε 1 1 + p.d 1) * (p.γ 1 1 + p.d 1) ≤ -θ * (p.ε 1 1 + p.d 1) := by
      have hfactor : (p.ε 1 1 + θ) * (p.β 1 1 1 * S0 p 1) -
          (p.ε 1 1 + p.d 1) * (p.γ 1 1 + p.d 1) =
          (p.ε 1 1 + p.d 1) * ((p.γ 1 1 + p.d 1) * (B11 - 1 + B11 * θ / p.ε 1 1)) := by
        dsimp [B11]; rw [hβS]; field_simp [he1]; ring
      rw [hfactor]
      have hbr : B11 - 1 + B11 * θ / p.ε 1 1 ≤ -(1 - B11) / 2 := by linarith
      have h2 : (p.γ 1 1 + p.d 1) * (B11 - 1 + B11 * θ / p.ε 1 1) ≤ -θ := by
        nlinarith [add_pos (p.hγ 1 1) (p.hd 1)]
      nlinarith [add_pos (p.hε 1 1) (p.hd 1)]
    have hI_bd : ((p.ε 1 1 + θ) * (p.β 1 1 1 * S0 p 1) -
        (p.ε 1 1 + p.d 1) * (p.γ 1 1 + p.d 1)) * y (CompIdx.I 1 1) ≤
        -θ * (p.ε 1 1 + p.d 1) * y (CompIdx.I 1 1) :=
      mul_le_mul_of_nonneg_right hcoeff_I (hynn _)
    have hL_bd : -θ * (p.ε 1 1 + p.d 1) * y (CompIdx.L 1 1) ≤
        -θ * (p.ε 1 1 + θ) * y (CompIdx.L 1 1) := by
      nlinarith [mul_nonneg hθ_pos.le (hynn (CompIdx.L 1 1))]
    dsimp [p2CaseB_U1_deriv, p2CaseB_U1]
    rw [slirVecField_2p2v_L, slirVecField_2p2v_I]
    nlinarith [hcross, hself_S, hI_bd, hL_bd]
  · have hβ11 : 0 < p.β 1 1 1 := by
      by_contra hle; push Not at hle
      have hzero : p.β 1 1 1 = 0 := le_antisymm hle (p.hβ 1 1 1)
      rw [BvMatrix_apply, hzero, zero_mul, zero_mul, zero_div] at heq
      norm_num at heq
    let a : ℝ := p.ε 1 1 * p.β 1 1 1
    have ha : 0 < a := mul_pos (p.hε 1 1) hβ11
    let b : ℝ := p.β 1 1 1 * S0 p 1 + p.ε 1 1 + p.d 1
    have hb : 0 < b := by have := S0_pos p 1; have := p.hε 1 1; have := p.hd 1; positivity
    let K₂ : ℝ := b ^ 2 / (4 * a)
    have hK₂ : 0 ≤ K₂ := by positivity
    let θ : ℝ := min (p.d 1) (η / (K₂ + 1))
    have hθ_pos : 0 < θ := lt_min (p.hd 1) (by positivity)
    have hθ_d : θ ≤ p.d 1 := min_le_left _ _
    have hθ_η : K₂ * θ ≤ η := by
      have h1 : θ ≤ η / (K₂ + 1) := min_le_right _ _
      have h2 : K₂ * θ ≤ K₂ * (η / (K₂ + 1)) := mul_le_mul_of_nonneg_left h1 hK₂
      have h3 : K₂ * (η / (K₂ + 1)) ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
      exact h2.trans h3
    refine ⟨θ, ⟨hθ_pos, hθ_d⟩, K₂ * θ, mul_nonneg hK₂ hθ_pos.le, hθ_η, fun y hy ↦ ?_⟩
    have hynn := ((mem_omegaSet_iff p y).mp hy).1
    have hSLI := omegaSet_S_add_LI_le hy 1
    have hS_le : y (CompIdx.S 1) ≤ S0 p 1 := omegaSet_S_le hy 1
    have hS_I : y (CompIdx.S 1) ≤ S0 p 1 - y (CompIdx.I 1 1) := by
      linarith [hynn (CompIdx.L 1 1)]
    have hcross : (p.ε 1 1 + θ) * (p.β 1 0 1 * y (CompIdx.I 0 1) * y (CompIdx.S 1)) ≤
        (p.ε 1 1 + p.d 1) * p.β 1 0 1 * S0 p 1 * y (CompIdx.I 0 1) := by
      have h1 : p.β 1 0 1 * y (CompIdx.I 0 1) * y (CompIdx.S 1) ≤
          p.β 1 0 1 * y (CompIdx.I 0 1) * S0 p 1 :=
        mul_le_mul_of_nonneg_left hS_le (mul_nonneg (p.hβ 1 0 1) (hynn _))
      have h2 : (p.ε 1 1 + θ) * (p.β 1 0 1 * y (CompIdx.I 0 1) * y (CompIdx.S 1)) ≤
          (p.ε 1 1 + p.d 1) * (p.β 1 0 1 * y (CompIdx.I 0 1) * S0 p 1) :=
        mul_le_mul (by linarith) h1 (mul_nonneg (mul_nonneg (p.hβ 1 0 1) (hynn _)) (hynn _))
          (add_pos (p.hε 1 1) (p.hd 1)).le
      linarith
    have hself_S : (p.ε 1 1 + θ) * (p.β 1 1 1 * y (CompIdx.I 1 1) * y (CompIdx.S 1)) ≤
        (p.ε 1 1 + θ) * p.β 1 1 1 * S0 p 1 * y (CompIdx.I 1 1) -
          a * y (CompIdx.I 1 1) ^ 2 := by
      have h1 : p.β 1 1 1 * y (CompIdx.I 1 1) * y (CompIdx.S 1) ≤
          p.β 1 1 1 * y (CompIdx.I 1 1) * (S0 p 1 - y (CompIdx.I 1 1)) :=
        mul_le_mul_of_nonneg_left hS_I (mul_nonneg hβ11.le (hynn _))
      have h2 := mul_le_mul_of_nonneg_left h1 (add_pos (p.hε 1 1) hθ_pos).le
      have hsq_nn : 0 ≤ θ * p.β 1 1 1 * y (CompIdx.I 1 1) ^ 2 := by positivity
      dsimp [a]
      linarith
    have hβS_eq : p.ε 1 1 * (p.β 1 1 1 * S0 p 1) = (p.ε 1 1 + p.d 1) * (p.γ 1 1 + p.d 1) := by
      rw [heq, one_mul] at hβS
      field_simp [he1] at hβS ⊢
      linarith
    have hquad : -(a * y (CompIdx.I 1 1) ^ 2) + b * θ * y (CompIdx.I 1 1) ≤ θ * (K₂ * θ) := by
      have h4a : 4 * a * (θ * (K₂ * θ)) = (b * θ) ^ 2 := by
        dsimp [K₂]; field_simp [ha.ne']
      nlinarith [sq_nonneg (2 * a * y (CompIdx.I 1 1) - b * θ)]
    have hL_bd : -θ * (p.ε 1 1 + p.d 1) * y (CompIdx.L 1 1) ≤
        -θ * (p.ε 1 1 + θ) * y (CompIdx.L 1 1) := by
      nlinarith [mul_nonneg hθ_pos.le (hynn (CompIdx.L 1 1))]
    dsimp [p2CaseB_U1_deriv, p2CaseB_U1]
    rw [slirVecField_2p2v_L, slirVecField_2p2v_I]
    have hsum : (p.ε 1 1 + θ) * ((p.β 1 0 1 * y (CompIdx.I 0 1) +
          p.β 1 1 1 * y (CompIdx.I 1 1)) * y (CompIdx.S 1) -
          (p.ε 1 1 + p.d 1) * y (CompIdx.L 1 1)) +
        (p.ε 1 1 + p.d 1) * (p.ε 1 1 * y (CompIdx.L 1 1) -
          (p.γ 1 1 + p.d 1) * y (CompIdx.I 1 1)) =
        (p.ε 1 1 + θ) * (p.β 1 0 1 * y (CompIdx.I 0 1) * y (CompIdx.S 1)) +
        (p.ε 1 1 + θ) * (p.β 1 1 1 * y (CompIdx.I 1 1) * y (CompIdx.S 1)) -
        θ * (p.ε 1 1 + p.d 1) * y (CompIdx.L 1 1) -
        (p.ε 1 1 + p.d 1) * (p.γ 1 1 + p.d 1) * y (CompIdx.I 1 1) := by ring
    have hdiff : (p.ε 1 1 + θ) * p.β 1 1 1 * S0 p 1 * y (CompIdx.I 1 1) -
        (p.ε 1 1 + p.d 1) * (p.γ 1 1 + p.d 1) * y (CompIdx.I 1 1) =
        θ * (p.β 1 1 1 * S0 p 1) * y (CompIdx.I 1 1) := by
      nlinarith [hβS_eq]
    have hb_eq : b * θ * y (CompIdx.I 1 1) =
        θ * (p.β 1 1 1 * S0 p 1) * y (CompIdx.I 1 1) +
          θ * (p.ε 1 1 + p.d 1) * y (CompIdx.I 1 1) := by
      dsimp [b]; ring
    linarith [hsum, hcross, hself_S, hdiff, hb_eq, hquad, hL_bd]

private lemma p2CaseB_species1 {p : ModelParams (Fin 2) (Fin 2)}
    (hR0 : R0v p 1 ≤ 1) (h01 : p.β 0 1 1 = 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ T ≥ (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) T x →
      x 0 ∈ omegaSet p →
      (∀ q : Fin 2, x 0 (CompIdx.L q 1) < δ ∧ x 0 (CompIdx.I q 1) < δ) →
      ∀ t ∈ Set.Icc 0 T, x t (CompIdx.L 1 1) < ε ∧ x t (CompIdx.I 1 1) < ε) ∧
    (∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsGlobalForwardODESol (slirVecField p) Set.univ (x 0) x →
      x 0 ∈ omegaSet p →
      Filter.Tendsto (fun t ↦ x t (CompIdx.L 1 1)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t ↦ x t (CompIdx.I 1 1)) Filter.atTop (𝓝 0)) := by
  obtain ⟨hB00, hB11, _⟩ := R0v_one_le_one_bounds p hR0
  have hsp0 := p2CaseB_species0 h01 hB00
  let C₀ : ℝ := (p.ε 1 1 + p.d 1) * p.β 1 0 1 * S0 p 1
  have hC₀ : 0 ≤ C₀ := by
    have := p.hε 1 1; have := p.hd 1; have := p.hβ 1 0 1; have := S0_pos p 1
    positivity
  have hU1_low : ∀ {θ : ℝ}, 0 < θ → ∀ {y : CompIdx (Fin 2) (Fin 2) → ℝ}, (∀ c, 0 ≤ y c) →
      p.ε 1 1 * y (CompIdx.L 1 1) ≤ p2CaseB_U1 p θ y ∧
      p.ε 1 1 * y (CompIdx.I 1 1) ≤ p2CaseB_U1 p θ y := fun {θ} hθ {y} hy ↦ by
    dsimp [p2CaseB_U1]
    exact ⟨by nlinarith [hy (CompIdx.L 1 1), hy (CompIdx.I 1 1), p.hd 1, p.hε 1 1],
      by nlinarith [hy (CompIdx.L 1 1), hy (CompIdx.I 1 1), p.hd 1, p.hε 1 1]⟩
  have hU1_up : ∀ {θ : ℝ}, θ ≤ p.d 1 → ∀ {y : CompIdx (Fin 2) (Fin 2) → ℝ}, (∀ c, 0 ≤ y c) →
      p2CaseB_U1 p θ y ≤ (p.ε 1 1 + p.d 1) * (y (CompIdx.L 1 1) + y (CompIdx.I 1 1)) :=
    fun {θ} hθ {y} hy ↦ by
      dsimp [p2CaseB_U1]
      nlinarith [hy (CompIdx.L 1 1), hy (CompIdx.I 1 1)]
  constructor
  · intro ε hε
    let η : ℝ := p.ε 1 1 * ε / 4
    have hη : 0 < η := mul_pos (mul_pos (p.hε 1 1) hε) (by norm_num)
    obtain ⟨θ, hθ, c_err, _, hc_le, hU1_bd⟩ := p2CaseB_species1_lyap_bound p hB11 hη
    let δ₀ : ℝ := θ * η / (C₀ + 1)
    have hδ₀ : 0 < δ₀ := div_pos (mul_pos hθ.1 hη) (by linarith)
    obtain ⟨δ₁, hδ₁, hsp0_loc⟩ := hsp0.1 δ₀ hδ₀
    let δ₂ : ℝ := η / (2 * (p.ε 1 1 + p.d 1) + 1)
    have hδ₂ : 0 < δ₂ := div_pos hη (by have := p.hε 1 1; have := p.hd 1; positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun T hT x hx hx₀ hδ t ht ↦ ?_⟩
    have hx_om := mem_omegaSet_of_isLocalForwardODESol p hx₀ hx
    have hx₀_nn := ((mem_omegaSet_iff p _).mp hx₀).1
    have ht_nn := ((mem_omegaSet_iff p _).mp (hx_om t ht)).1
    have hI0_bd : ∀ s ∈ Set.Icc 0 T, x s (CompIdx.I 0 1) < δ₀ := fun s hs ↦
      (hsp0_loc T hT x hx hx₀
        ⟨(hδ 0).1.trans_le (min_le_left _ _), (hδ 0).2.trans_le (min_le_left _ _)⟩ s hs).2
    have hU1_cont : ContinuousOn (fun s ↦ p2CaseB_U1 p θ (x s)) (Set.Icc 0 T) :=
      (continuousOn_const.mul ((continuous_apply _).comp_continuousOn hx.continuousOn)).add
        (continuousOn_const.mul ((continuous_apply _).comp_continuousOn hx.continuousOn))
    have hU1_deriv : ∀ s ∈ Set.Ico 0 T,
        HasDerivWithinAt (fun τ ↦ p2CaseB_U1 p θ (x τ))
          (p2CaseB_U1_deriv p θ (x s)) (Set.Ici s) s := fun s hs ↦
      ((slir_coord_deriv_local hx hs (CompIdx.L 1 1)).const_mul _).add
        ((slir_coord_deriv_local hx hs (CompIdx.I 1 1)).const_mul _)
    have hU1_ineq : ∀ s ∈ Set.Ico 0 T,
        p2CaseB_U1_deriv p θ (x s) ≤ -θ * p2CaseB_U1 p θ (x s) + θ * (2 * η) := fun s hs ↦ by
      have hm := hx_om s (Set.Ico_subset_Icc_self hs)
      have hdrv := hU1_bd (x s) hm
      have hIs := (hI0_bd s (Set.Ico_subset_Icc_self hs)).le
      have hC_mul : C₀ * x s (CompIdx.I 0 1) ≤ θ * η := by
        calc C₀ * x s (CompIdx.I 0 1) ≤ C₀ * δ₀ := mul_le_mul_of_nonneg_left hIs hC₀
          _ ≤ (C₀ + 1) * (θ * η / (C₀ + 1)) := by
              nlinarith [mul_pos hθ.1 hη]
          _ = θ * η := mul_div_cancel₀ _ (by linarith)
      have hce : θ * c_err ≤ θ * η := mul_le_mul_of_nonneg_left hc_le hθ.1.le
      linarith
    have hU1_t := le_affine_exp_Icc_of_hasDerivWithinAt_le hθ.1 hU1_cont hU1_deriv hU1_ineq ht
    have hU1_0 : p2CaseB_U1 p θ (x 0) < η := by
      have hup0 := hU1_up hθ.2 hx₀_nn
      have hL0 : x 0 (CompIdx.L 1 1) < δ₂ := (hδ 1).1.trans_le (min_le_right _ _)
      have hI0 : x 0 (CompIdx.I 1 1) < δ₂ := (hδ 1).2.trans_le (min_le_right _ _)
      have hsum : x 0 (CompIdx.L 1 1) + x 0 (CompIdx.I 1 1) < 2 * δ₂ := by linarith
      have h1 : (p.ε 1 1 + p.d 1) * (x 0 (CompIdx.L 1 1) + x 0 (CompIdx.I 1 1)) <
          (p.ε 1 1 + p.d 1) * (2 * δ₂) :=
        mul_lt_mul_of_pos_left hsum (add_pos (p.hε 1 1) (p.hd 1))
      have h2 : (p.ε 1 1 + p.d 1) * (2 * δ₂) ≤ η := by
        dsimp [δ₂]
        rw [← mul_assoc, mul_div_assoc',
          div_le_iff₀ (by have hε11 := p.hε 1 1; have hd1 := p.hd 1; positivity)]
        nlinarith
      exact hup0.trans_lt (h1.trans_le h2)
    have hexp_pos : 0 < Real.exp (-θ * (t - 0)) := Real.exp_pos _
    have hexp_le : Real.exp (-θ * (t - 0)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hθ.1])
    have htail : θ * (2 * η) / θ = 2 * η := mul_div_cancel_left₀ _ hθ.1.ne'
    have hU1_lt : p2CaseB_U1 p θ (x t) < p.ε 1 1 * ε := by
      have hU0_nn : 0 ≤ p2CaseB_U1 p θ (x 0) := by
        dsimp [p2CaseB_U1]
        nlinarith [p.hε 1 1, p.hd 1, hθ.1, hx₀_nn (CompIdx.L 1 1), hx₀_nn (CompIdx.I 1 1)]
      have h1 : p2CaseB_U1 p θ (x 0) * Real.exp (-θ * (t - 0)) < η := by nlinarith
      have h2 : (θ * (2 * η) / θ) * (1 - Real.exp (-θ * (t - 0))) ≤ 2 * η := by
        rw [htail]; nlinarith
      have hη4 : 3 * η < p.ε 1 1 * ε := by
        dsimp [η]; linarith [mul_pos (p.hε 1 1) hε]
      linarith [hU1_t]
    have hlo := hU1_low hθ.1 ht_nn
    exact ⟨(mul_lt_mul_iff_right₀ (p.hε 1 1)).mp (hlo.1.trans_lt hU1_lt),
      (mul_lt_mul_iff_right₀ (p.hε 1 1)).mp (hlo.2.trans_lt hU1_lt)⟩
  · intro x hx hx₀
    have hx_om : ∀ t ≥ (0 : ℝ), x t ∈ omegaSet p :=
      fun t ht ↦ isPositivelyInvariant_omegaSet p x hx hx₀ t ht
    have hx_nn : ∀ t ≥ (0 : ℝ), ∀ c, 0 ≤ x t c :=
      fun t ht ↦ ((mem_omegaSet_iff p _).mp (hx_om t ht)).1
    have hI0_lim := (hsp0.2 x hx hx₀).2
    have hTend : ∀ ε > 0, ∃ T ≥ (0 : ℝ), ∀ t ≥ T,
        x t (CompIdx.L 1 1) < ε ∧ x t (CompIdx.I 1 1) < ε := by
      intro ε hε
      let η : ℝ := p.ε 1 1 * ε / 4
      have hη : 0 < η := mul_pos (mul_pos (p.hε 1 1) hε) (by norm_num)
      obtain ⟨θ, hθ, c_err, _, hc_le, hU1_bd⟩ := p2CaseB_species1_lyap_bound p hB11 hη
      obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hI0_lim (θ * η / (C₀ + 1))
        (div_pos (mul_pos hθ.1 hη) (by linarith))
      let T_start : ℝ := max T₀ 0
      have hTs_nn : 0 ≤ T_start := le_max_right _ _
      have hsub : Set.Ici T_start ⊆ Set.Ici 0 := Set.Ici_subset_Ici.mpr hTs_nn
      have hU1_cont : ContinuousOn (fun s ↦ p2CaseB_U1 p θ (x s)) (Set.Ici T_start) :=
        ((continuousOn_const.mul
            ((continuous_apply _).comp_continuousOn hx.continuousOn)).add
          (continuousOn_const.mul
            ((continuous_apply _).comp_continuousOn hx.continuousOn))).mono hsub
      have hU1_deriv : ∀ s ∈ Set.Ici T_start,
          HasDerivWithinAt (fun τ ↦ p2CaseB_U1 p θ (x τ))
            (p2CaseB_U1_deriv p θ (x s)) (Set.Ici s) s := fun s hs ↦
        ((slir_coord_deriv_global hx (hsub hs) (CompIdx.L 1 1)).const_mul _).add
          ((slir_coord_deriv_global hx (hsub hs) (CompIdx.I 1 1)).const_mul _)
      have hU1_ineq : ∀ s ∈ Set.Ici T_start,
          p2CaseB_U1_deriv p θ (x s) ≤ -θ * p2CaseB_U1 p θ (x s) + θ * (2 * η) := fun s hs ↦ by
        have hs0 : 0 ≤ s := hsub hs
        have hdrv := hU1_bd (x s) (hx_om s hs0)
        have hdist := hT₀ s ((le_max_left _ _).trans hs)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nn s hs0 _)] at hdist
        have hC_mul : C₀ * x s (CompIdx.I 0 1) ≤ θ * η := by
          have hq_nn : 0 ≤ θ * η / (C₀ + 1) := div_nonneg (mul_pos hθ.1 hη).le (by linarith)
          calc C₀ * x s (CompIdx.I 0 1) ≤ C₀ * (θ * η / (C₀ + 1)) :=
                mul_le_mul_of_nonneg_left hdist.le hC₀
            _ ≤ (C₀ + 1) * (θ * η / (C₀ + 1)) := by nlinarith
            _ = θ * η := mul_div_cancel₀ _ (by linarith)
        have hce : θ * c_err ≤ θ * η := mul_le_mul_of_nonneg_left hc_le hθ.1.le
        linarith
      have hU1_tail : ∀ t ≥ T_start,
          p2CaseB_U1 p θ (x t) ≤ p2CaseB_U1 p θ (x T_start) * Real.exp (-θ * (t - T_start)) +
            2 * η := fun t ht ↦ by
        have hbd := ODE.le_affine_exp_of_hasDerivWithinAt_le hθ.1 hU1_cont hU1_deriv hU1_ineq ht
        have hexp_pos : 0 < Real.exp (-θ * (t - T_start)) := Real.exp_pos _
        have hdiv : θ * (2 * η) / θ = 2 * η := mul_div_cancel_left₀ _ hθ.1.ne'
        rw [hdiv] at hbd
        nlinarith
      have hlim_exp : Filter.Tendsto
          (fun t ↦ p2CaseB_U1 p θ (x T_start) * Real.exp (-θ * (t - T_start)))
          Filter.atTop (𝓝 0) := by
        have hpow : Filter.Tendsto (fun t ↦ (-θ) * (t - T_start)) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_iff_pos.mpr hθ.1)
            (Filter.tendsto_atTop_add_const_right _ (-T_start) Filter.tendsto_id)
        simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hpow).const_mul _
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hlim_exp η hη
      refine ⟨max T_start T₁, le_max_of_le_left hTs_nn, fun t ht ↦ ?_⟩
      have ht_Ts : T_start ≤ t := (le_max_left _ _).trans ht
      have ht_T1 : T₁ ≤ t := (le_max_right _ _).trans ht
      have hTs_nn' := hx_nn T_start hTs_nn
      have hU_Ts_nn : 0 ≤ p2CaseB_U1 p θ (x T_start) := by
        dsimp [p2CaseB_U1]
        nlinarith [p.hε 1 1, p.hd 1, hθ.1, hTs_nn' (CompIdx.L 1 1), hTs_nn' (CompIdx.I 1 1)]
      have hexp_nn : 0 ≤ p2CaseB_U1 p θ (x T_start) * Real.exp (-θ * (t - T_start)) :=
        mul_nonneg hU_Ts_nn (Real.exp_pos _).le
      have hhd := hT₁ t ht_T1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hexp_nn] at hhd
      have hU_lt : p2CaseB_U1 p θ (x t) < p.ε 1 1 * ε := by
        have hη4 : 3 * η < p.ε 1 1 * ε := by
          dsimp [η]; linarith [mul_pos (p.hε 1 1) hε]
        linarith [hU1_tail t ht_Ts]
      have hlo := hU1_low hθ.1 (hx_nn t (hTs_nn.trans ht_Ts))
      exact ⟨(mul_lt_mul_iff_right₀ (p.hε 1 1)).mp (hlo.1.trans_lt hU_lt),
        (mul_lt_mul_iff_right₀ (p.hε 1 1)).mp (hlo.2.trans_lt hU_lt)⟩
    refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    · obtain ⟨T, hT, hbd⟩ := hTend ε hε
      exact ⟨T, fun t ht ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nn t (hT.trans ht) _)]
        exact (hbd t ht).1⟩
    · obtain ⟨T, hT, hbd⟩ := hTend ε hε
      exact ⟨T, fun t ht ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_nn t (hT.trans ht) _)]
        exact (hbd t ht).2⟩

private lemma p2CaseB_stable_and_tendsto {p : ModelParams (Fin 2) (Fin 2)}
    (hR0 : R0v p 1 ≤ 1) (h01 : p.β 0 1 1 = 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ T ≥ (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) T x →
      x 0 ∈ omegaSet p →
      (∀ q : Fin 2, x 0 (CompIdx.L q 1) < δ ∧ x 0 (CompIdx.I q 1) < δ) →
      ∀ t ∈ Set.Icc 0 T, ∀ q : Fin 2, x t (CompIdx.L q 1) < ε ∧ x t (CompIdx.I q 1) < ε) ∧
    (∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsGlobalForwardODESol (slirVecField p) Set.univ (x 0) x →
      x 0 ∈ omegaSet p →
      ∀ q : Fin 2,
        Filter.Tendsto (fun t ↦ x t (CompIdx.L q 1)) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun t ↦ x t (CompIdx.I q 1)) Filter.atTop (𝓝 0)) := by
  have hB00 := (R0v_one_le_one_bounds p hR0).1
  have h0 := p2CaseB_species0 h01 hB00
  have h1 := p2CaseB_species1 hR0 h01
  refine ⟨fun ε hε ↦ ?_, fun x hx hx₀ ↦ Fin.forall_fin_two.mpr ⟨h0.2 x hx hx₀, h1.2 x hx hx₀⟩⟩
  obtain ⟨δ₀, hδ₀, hs₀⟩ := h0.1 ε hε
  obtain ⟨δ₁, hδ₁, hs₁⟩ := h1.1 ε hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun T hT x hx hx₀ hδ t ht ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · exact hs₀ T hT x hx hx₀
      ⟨(hδ 0).1.trans_le (min_le_left _ _), (hδ 0).2.trans_le (min_le_left _ _)⟩ t ht
  · exact hs₁ T hT x hx hx₀
      (fun q ↦ ⟨(hδ q).1.trans_le (min_le_right _ _), (hδ q).2.trans_le (min_le_right _ _)⟩) t ht

end CaseBSpecies1

/-! ### 3. Case C (`β₁₀₁ = 0`): Species-Swap Symmetry Reduction -/

section CaseCSymmetry

private def swapFin2 (q : Fin 2) : Fin 2 := 1 - q

private lemma swapFin2_zero : swapFin2 0 = 1 := rfl
private lemma swapFin2_one : swapFin2 1 = 0 := rfl
private lemma swapFin2_swapFin2 (q : Fin 2) : swapFin2 (swapFin2 q) = q := by
  fin_cases q <;> rfl

private def swapSpecies2P2V (p : ModelParams (Fin 2) (Fin 2)) : ModelParams (Fin 2) (Fin 2) where
  b q := p.b (swapFin2 q)
  d q := p.d (swapFin2 q)
  ε q v := p.ε (swapFin2 q) v
  γ q v := p.γ (swapFin2 q) v
  β q r v := p.β (swapFin2 q) (swapFin2 r) v
  hb q := p.hb (swapFin2 q)
  hd q := p.hd (swapFin2 q)
  hε q v := p.hε (swapFin2 q) v
  hγ q v := p.hγ (swapFin2 q) v
  hβ q r v := p.hβ (swapFin2 q) (swapFin2 r) v

private def swapComp2P2V : CompIdx (Fin 2) (Fin 2) → CompIdx (Fin 2) (Fin 2)
  | CompIdx.S q => CompIdx.S (swapFin2 q)
  | CompIdx.L q v => CompIdx.L (swapFin2 q) v
  | CompIdx.I q v => CompIdx.I (swapFin2 q) v
  | CompIdx.R q => CompIdx.R (swapFin2 q)

private lemma swapComp2P2V_invol (c : CompIdx (Fin 2) (Fin 2)) :
    swapComp2P2V (swapComp2P2V c) = c := by
  cases c <;> simp [swapComp2P2V, swapFin2_swapFin2]

private def swapState2P2V (y : CompIdx (Fin 2) (Fin 2) → ℝ) :
    CompIdx (Fin 2) (Fin 2) → ℝ :=
  fun c ↦ y (swapComp2P2V c)

private def swapCLM2P2V :
    (CompIdx (Fin 2) (Fin 2) → ℝ) →L[ℝ] (CompIdx (Fin 2) (Fin 2) → ℝ) :=
  ContinuousLinearMap.pi fun c ↦ ContinuousLinearMap.proj (R := ℝ) (swapComp2P2V c)

private lemma R0v_swapSpecies2P2V (p : ModelParams (Fin 2) (Fin 2)) (v : Fin 2) :
    R0v (swapSpecies2P2V p) v = R0v p v := by
  rw [R0v_twoSpeciesTwoPathogens_eq, R0v_twoSpeciesTwoPathogens_eq,
    twoByTwoPerronFormula_apply, twoByTwoPerronFormula_apply]
  have hB : ∀ q r : Fin 2, BvMatrix (swapSpecies2P2V p) v q r =
      BvMatrix p v (swapFin2 q) (swapFin2 r) := fun q r ↦ by
    simp [BvMatrix_apply, S0_apply, swapSpecies2P2V]
  rw [hB 0 0, hB 1 1, hB 0 1, hB 1 0, swapFin2_zero, swapFin2_one]
  ring_nf

private lemma swapState2P2V_mem_omegaSet {p : ModelParams (Fin 2) (Fin 2)}
    {y : CompIdx (Fin 2) (Fin 2) → ℝ} (hy : y ∈ omegaSet p) :
    swapState2P2V y ∈ omegaSet (swapSpecies2P2V p) := by
  rw [mem_omegaSet_iff] at hy ⊢
  refine ⟨fun c ↦ hy.1 _, fun q ↦ ?_⟩
  have hpop := hy.2 (swapFin2 q)
  simp only [totalPop_apply, swapState2P2V, swapComp2P2V, S0_apply, swapSpecies2P2V] at hpop ⊢
  exact hpop

private lemma slirVecField_swapState2P2V (p : ModelParams (Fin 2) (Fin 2))
    (y : CompIdx (Fin 2) (Fin 2) → ℝ) :
    slirVecField (swapSpecies2P2V p) (swapState2P2V y) = swapState2P2V (slirVecField p y) := by
  ext c
  cases c with
  | S q =>
      simp only [slirVecField_2p2v_S, swapState2P2V, swapComp2P2V, swapSpecies2P2V]
      fin_cases q <;> simp only [swapFin2_zero, swapFin2_one] <;> ring
  | L q v =>
      simp only [slirVecField_2p2v_L, swapState2P2V, swapComp2P2V, swapSpecies2P2V]
      fin_cases q <;> simp only [swapFin2_zero, swapFin2_one] <;> ring
  | I q v =>
      simp only [slirVecField_2p2v_I, swapState2P2V, swapComp2P2V, swapSpecies2P2V]
  | R q =>
      simp only [slirVecField_2p2v_R, swapState2P2V, swapComp2P2V, swapSpecies2P2V]

private lemma p2CaseC_stable_and_tendsto {p : ModelParams (Fin 2) (Fin 2)}
    (hR0 : R0v p 1 ≤ 1) (h10 : p.β 1 0 1 = 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ T ≥ (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) T x →
      x 0 ∈ omegaSet p →
      (∀ q : Fin 2, x 0 (CompIdx.L q 1) < δ ∧ x 0 (CompIdx.I q 1) < δ) →
      ∀ t ∈ Set.Icc 0 T, ∀ q : Fin 2, x t (CompIdx.L q 1) < ε ∧ x t (CompIdx.I q 1) < ε) ∧
    (∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsGlobalForwardODESol (slirVecField p) Set.univ (x 0) x →
      x 0 ∈ omegaSet p →
      ∀ q : Fin 2,
        Filter.Tendsto (fun t ↦ x t (CompIdx.L q 1)) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun t ↦ x t (CompIdx.I q 1)) Filter.atTop (𝓝 0)) := by
  let p' := swapSpecies2P2V p
  have hR0' : R0v p' 1 ≤ 1 := by rwa [R0v_swapSpecies2P2V]
  have h01' : p'.β 0 1 1 = 0 := by
    simpa [p', swapSpecies2P2V, swapFin2_zero, swapFin2_one] using h10
  have hb := p2CaseB_stable_and_tendsto hR0' h01'
  constructor
  · intro ε hε
    obtain ⟨δ, hδ, hloc⟩ := hb.1 ε hε
    refine ⟨δ, hδ, fun T hT x hx hx₀ hinit t ht q ↦ ?_⟩
    let x' : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ := fun τ ↦ swapState2P2V (x τ)
    have hx' : ODE.IsLocalForwardODESol (slirVecField p') Set.univ (x' 0) T x' := by
      refine ⟨hT, rfl, fun _ _ ↦ trivial, fun s hs ↦ ?_⟩
      have hd := swapCLM2P2V.hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
      convert hd using 1
      · funext τ; rfl
      · simp only [x', p', slirVecField_swapState2P2V]; rfl
    have hx'0 : x' 0 ∈ omegaSet p' := swapState2P2V_mem_omegaSet hx₀
    have hinit' : ∀ q' : Fin 2, x' 0 (CompIdx.L q' 1) < δ ∧ x' 0 (CompIdx.I q' 1) < δ :=
      fun q' ↦ hinit (swapFin2 q')
    have hres := hloc T hT x' hx' hx'0 hinit' t ht (swapFin2 q)
    simpa [x', swapState2P2V, swapComp2P2V, swapFin2_swapFin2] using hres
  · intro x hx hx₀ q
    let x' : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ := fun τ ↦ swapState2P2V (x τ)
    have hx' : ODE.IsGlobalForwardODESol (slirVecField p') Set.univ (x' 0) x' := by
      refine ⟨rfl, fun _ _ ↦ trivial, fun s hs ↦ ?_⟩
      have hd := swapCLM2P2V.hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
      convert hd using 1
      · funext τ; rfl
      · simp only [x', p', slirVecField_swapState2P2V]; rfl
    have hres := hb.2 x' hx' (swapState2P2V_mem_omegaSet hx₀) (swapFin2 q)
    simpa [x', swapState2P2V, swapComp2P2V, swapFin2_swapFin2] using hres

end CaseCSymmetry

/-! ### 4. Unified Pathogen-2 Boundary Theorems at `R_0^2 ≤ 1` -/

section UnifiedPathogen2Boundary

private lemma p2_all_cases_stable_and_tendsto (p : ModelParams (Fin 2) (Fin 2))
    (hR0 : R0v p 1 ≤ 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ T ≥ (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) T x →
      x 0 ∈ omegaSet p →
      (∀ q : Fin 2, x 0 (CompIdx.L q 1) < δ ∧ x 0 (CompIdx.I q 1) < δ) →
      ∀ t ∈ Set.Icc 0 T, ∀ q : Fin 2, x t (CompIdx.L q 1) < ε ∧ x t (CompIdx.I q 1) < ε) ∧
    (∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsGlobalForwardODESol (slirVecField p) Set.univ (x 0) x →
      x 0 ∈ omegaSet p →
      ∀ q : Fin 2,
        Filter.Tendsto (fun t ↦ x t (CompIdx.L q 1)) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun t ↦ x t (CompIdx.I q 1)) Filter.atTop (𝓝 0)) := by
  rcases (p.hβ 0 1 1).lt_or_eq with h01 | h01
  · rcases (p.hβ 1 0 1).lt_or_eq with h10 | h10
    · exact p2CaseA_stable_and_tendsto hR0 h01 h10
    · exact p2CaseC_stable_and_tendsto hR0 h10.symm
  · exact p2CaseB_stable_and_tendsto hR0 h01.symm

/-- For ALL `R0v p 1 ≤ 1` (including `R0v p 1 = 1` and reducible coupling matrices), pathogen-2
infected compartments `(L_{q1}, I_{q1})` are Lyapunov stable around `0` inside `omegaSet p`. -/
theorem pathogen2_lyapunovStable_omegaSet_of_le_one (p : ModelParams (Fin 2) (Fin 2))
    (hR0 : R0v p 1 ≤ 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ T ≥ (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsLocalForwardODESol (slirVecField p) Set.univ (x 0) T x →
      x 0 ∈ omegaSet p →
      (∀ q : Fin 2, x 0 (CompIdx.L q 1) < δ ∧ x 0 (CompIdx.I q 1) < δ) →
      ∀ t ∈ Set.Icc 0 T, ∀ q : Fin 2, x t (CompIdx.L q 1) < ε ∧ x t (CompIdx.I q 1) < ε :=
  (p2_all_cases_stable_and_tendsto p hR0).1

/-- For ALL `R0v p 1 ≤ 1` (including `R0v p 1 = 1` and reducible coupling matrices), pathogen-2
infected compartments `(L_{q1}, I_{q1})` converge to `0` along every global forward solution
starting in `omegaSet p`. -/
theorem pathogen2_tendsto_zero_omegaSet_of_le_one (p : ModelParams (Fin 2) (Fin 2))
    (hR0 : R0v p 1 ≤ 1) :
    ∀ x : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ,
      ODE.IsGlobalForwardODESol (slirVecField p) Set.univ (x 0) x →
      x 0 ∈ omegaSet p →
      ∀ q : Fin 2,
        Filter.Tendsto (fun t ↦ x t (CompIdx.L q 1)) Filter.atTop (𝓝 0) ∧
        Filter.Tendsto (fun t ↦ x t (CompIdx.I q 1)) Filter.atTop (𝓝 0) :=
  (p2_all_cases_stable_and_tendsto p hR0).2

end UnifiedPathogen2Boundary

/-! ### 5. Restricted Pathogen-2 Subsystem (`2P1V`) Stability & Attractivity at `R_0^2 ≤ 1` -/

section Subsystem2P1VBoundary

private def lift2P2V (y : CompIdx (Fin 2) (Fin 1) → ℝ) :
    CompIdx (Fin 2) (Fin 2) → ℝ
  | CompIdx.S q => y (CompIdx.S q)
  | CompIdx.L q v => if v = 1 then y (CompIdx.L q 0) else 0
  | CompIdx.I q v => if v = 1 then y (CompIdx.I q 0) else 0
  | CompIdx.R q => y (CompIdx.R q)

private def lift2P2VCLM :
    (CompIdx (Fin 2) (Fin 1) → ℝ) →L[ℝ] (CompIdx (Fin 2) (Fin 2) → ℝ) :=
  ContinuousLinearMap.pi fun
    | CompIdx.S q => ContinuousLinearMap.proj (R := ℝ) (CompIdx.S q)
    | CompIdx.L q v =>
        if v = 1 then ContinuousLinearMap.proj (R := ℝ) (CompIdx.L q 0) else 0
    | CompIdx.I q v =>
        if v = 1 then ContinuousLinearMap.proj (R := ℝ) (CompIdx.I q 0) else 0
    | CompIdx.R q => ContinuousLinearMap.proj (R := ℝ) (CompIdx.R q)

private lemma lift2P2VCLM_apply (y : CompIdx (Fin 2) (Fin 1) → ℝ) :
    lift2P2VCLM y = lift2P2V y := by
  ext c
  cases c with
  | S q => rfl
  | L q v => by_cases hv : v = 1 <;> simp [lift2P2VCLM, lift2P2V, hv]
  | I q v => by_cases hv : v = 1 <;> simp [lift2P2VCLM, lift2P2V, hv]
  | R q => rfl

private lemma lift2P2V_mem_omegaSet {p : ModelParams (Fin 2) (Fin 2)}
    {y : CompIdx (Fin 2) (Fin 1) → ℝ} (hy : y ∈ omegaSet (restrictPathogen p 1)) :
    lift2P2V y ∈ omegaSet p := by
  rw [mem_omegaSet_iff] at hy ⊢
  refine ⟨fun c ↦ ?_, fun q ↦ ?_⟩
  · cases c with
    | S q => exact hy.1 _
    | L q v => dsimp [lift2P2V]; split_ifs; exacts [hy.1 _, le_rfl]
    | I q v => dsimp [lift2P2V]; split_ifs; exacts [hy.1 _, le_rfl]
    | R q => exact hy.1 _
  · have hpop := hy.2 q
    rw [totalPop_apply, Fin.sum_univ_one, Fin.sum_univ_one, S0_restrictPathogen] at hpop
    rw [totalPop_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simpa [lift2P2V] using hpop

private lemma slirVecField_lift2P2V (p : ModelParams (Fin 2) (Fin 2))
    (y : CompIdx (Fin 2) (Fin 1) → ℝ) :
    slirVecField p (lift2P2V y) = lift2P2V (slirVecField (restrictPathogen p 1) y) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hfin2 : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
  ext c
  cases c with
  | S q =>
      simp only [slirVecField_S, lift2P2V, Fin.sum_univ_two, Fin.sum_univ_one,
        restrictPathogen_b, restrictPathogen_β, restrictPathogen_d, h01, ↓reduceIte,
        mul_zero, zero_add]
  | L q v =>
      rcases hfin2 v with rfl | rfl
      · simp only [lift2P2V, slirVecField_L, h01, ↓reduceIte,
          mul_zero, zero_mul, Finset.sum_const_zero, sub_zero]
      · simp only [lift2P2V, slirVecField_L, Fin.sum_univ_two, ↓reduceIte,
          restrictPathogen_β, restrictPathogen_ε, restrictPathogen_d]
  | I q v =>
      rcases hfin2 v with rfl | rfl
      · simp only [lift2P2V, slirVecField_I, h01, ↓reduceIte, mul_zero, sub_zero]
      · simp only [lift2P2V, slirVecField_I, ↓reduceIte, restrictPathogen_ε,
          restrictPathogen_γ, restrictPathogen_d]
  | R q =>
      simp only [slirVecField_R, Fin.sum_univ_two, Fin.sum_univ_one, lift2P2V, h01, ↓reduceIte,
        mul_zero, zero_add, restrictPathogen_γ, restrictPathogen_d]

/-- Full `omegaSet`-relative Lyapunov stability and global attractivity of the DFE for the
restricted pathogen-2 subsystem whenever `R0v p 1 ≤ 1` (covering both `R0v p 1 < 1` and
`R0v p 1 = 1`). -/
theorem subsystem_2p1v_omegaSet_gas_of_le_one (p : ModelParams (Fin 2) (Fin 2))
    (hR0 : R0v p 1 ≤ 1) :
    (∀ ε > 0, ∃ δ > 0, ∀ T ≥ (0 : ℝ), ∀ x : ℝ → CompIdx (Fin 2) (Fin 1) → ℝ,
      ODE.IsLocalForwardODESol (slirVecField (restrictPathogen p 1)) Set.univ (x 0) T x →
      x 0 ∈ omegaSet (restrictPathogen p 1) →
      ‖x 0 - dfeState (restrictPathogen p 1)‖ < δ →
      ∀ t ∈ Set.Icc 0 T, ‖x t - dfeState (restrictPathogen p 1)‖ < ε) ∧
    (∀ x : ℝ → CompIdx (Fin 2) (Fin 1) → ℝ,
      ODE.IsGlobalForwardODESol (slirVecField (restrictPathogen p 1)) Set.univ (x 0) x →
      x 0 ∈ omegaSet (restrictPathogen p 1) →
      Filter.Tendsto x Filter.atTop (𝓝 (dfeState (restrictPathogen p 1)))) := by
  let p₂ := restrictPathogen p 1
  constructor
  · intro ε hε
    let η : ℝ := ε / 2
    have hη : 0 < η := half_pos hε
    let ε_inf : ℝ := min η (min
      (min ((p.d 0 * η / 2) / (p.γ 0 1 + 1)) ((p.d 1 * η / 2) / (p.γ 1 1 + 1)))
      (min ((p.d 0 * η / 2) / ((p.β 0 0 1 + p.β 0 1 1) * S0 p 0 + 1))
           ((p.d 1 * η / 2) / ((p.β 1 0 1 + p.β 1 1 1) * S0 p 1 + 1))))
    have hε_inf : 0 < ε_inf := by
      have := p.hd 0; have := p.hd 1; have := p.hγ 0 1; have := p.hγ 1 1
      have := p.hβ 0 0 1; have := p.hβ 0 1 1; have := p.hβ 1 0 1; have := p.hβ 1 1 1
      have := S0_pos p 0; have := S0_pos p 1
      exact lt_min hη (lt_min (lt_min (by positivity) (by positivity))
        (lt_min (by positivity) (by positivity)))
    obtain ⟨δ_inf, hδ_inf, hstab_inf⟩ := pathogen2_lyapunovStable_omegaSet_of_le_one p hR0
      ε_inf hε_inf
    refine ⟨min δ_inf (η / 2), lt_min hδ_inf (half_pos hη), fun T hT x hx hx₀ hnorm t ht ↦ ?_⟩
    let xl : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ := fun τ ↦ lift2P2V (x τ)
    have hxl : ODE.IsLocalForwardODESol (slirVecField p) Set.univ (xl 0) T xl := by
      refine ⟨hT, rfl, fun _ _ ↦ trivial, fun s hs ↦ ?_⟩
      have hd := lift2P2VCLM.hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
      convert hd using 1
      · funext τ; exact (lift2P2VCLM_apply (x τ)).symm
      · rw [lift2P2VCLM_apply, slirVecField_lift2P2V]
    have hcoord0 : ∀ c : CompIdx (Fin 2) (Fin 1),
        |x 0 c - dfeState p₂ c| < min δ_inf (η / 2) := fun c ↦ by
      have hle : |x 0 c - dfeState p₂ c| ≤ ‖x 0 - dfeState p₂‖ := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x 0 - dfeState p₂) c
      exact hle.trans_lt hnorm
    have hinit : ∀ q : Fin 2, xl 0 (CompIdx.L q 1) < δ_inf ∧ xl 0 (CompIdx.I q 1) < δ_inf :=
      fun q ↦ by
        have hL0 := hcoord0 (CompIdx.L q 0)
        have hI0 := hcoord0 (CompIdx.I q 0)
        rw [dfeState_L, sub_zero, abs_of_nonneg (((mem_omegaSet_iff p₂ _).mp hx₀).1 _)] at hL0
        rw [dfeState_I, sub_zero, abs_of_nonneg (((mem_omegaSet_iff p₂ _).mp hx₀).1 _)] at hI0
        exact ⟨hL0.trans_le (min_le_left _ _), hI0.trans_le (min_le_left _ _)⟩
    have hinf_bd : ∀ s ∈ Set.Icc 0 T, ∀ q : Fin 2,
        x s (CompIdx.L q 0) < ε_inf ∧ x s (CompIdx.I q 0) < ε_inf := fun s hs q ↦
      hstab_inf T hT xl hxl (lift2P2V_mem_omegaSet hx₀) hinit s hs q
    have hx_om := mem_omegaSet_of_isLocalForwardODESol p₂ hx₀ hx
    have hcoord_le : ∀ c : CompIdx (Fin 2) (Fin 1), |x t c - dfeState p₂ c| ≤ η := fun c ↦ by
      cases c with
      | L q v =>
          obtain rfl : v = 0 := Subsingleton.elim _ _
          have hnn := ((mem_omegaSet_iff p₂ _).mp (hx_om t ht)).1 (CompIdx.L q 0)
          rw [dfeState_L, sub_zero, abs_of_nonneg hnn]
          exact (hinf_bd t ht q).1.le.trans (min_le_left _ _)
      | I q v =>
          obtain rfl : v = 0 := Subsingleton.elim _ _
          have hnn := ((mem_omegaSet_iff p₂ _).mp (hx_om t ht)).1 (CompIdx.I q 0)
          rw [dfeState_I, sub_zero, abs_of_nonneg hnn]
          exact (hinf_bd t ht q).2.le.trans (min_le_left _ _)
      | R q =>
          have hR_nn := ((mem_omegaSet_iff p₂ _).mp (hx_om t ht)).1 (CompIdx.R q)
          rw [dfeState_R, sub_zero, abs_of_nonneg hR_nn]
          have hR_cont : ContinuousOn (fun s ↦ x s (CompIdx.R q)) (Set.Icc 0 T) :=
            (continuous_apply _).comp_continuousOn hx.continuousOn
          have hR_deriv : ∀ s ∈ Set.Ico 0 T,
              HasDerivWithinAt (fun τ ↦ x τ (CompIdx.R q))
                (slirVecField p₂ (x s) (CompIdx.R q)) (Set.Ici s) s := fun s hs ↦
            slir_coord_deriv_local hx hs (CompIdx.R q)
          have hR_ineq : ∀ s ∈ Set.Ico 0 T,
              slirVecField p₂ (x s) (CompIdx.R q) ≤
                -p.d q * x s (CompIdx.R q) + p.d q * (η / 2) := fun s hs ↦ by
            have hIs := (hinf_bd s (Set.Ico_subset_Icc_self hs) q).2.le
            have hεI : ε_inf ≤ (p.d q * η / 2) / (p.γ q 1 + 1) := by
              fin_cases q
              · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
              · exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
            have hmul : p.γ q 1 * x s (CompIdx.I q 0) ≤ p.d q * (η / 2) := by
              have h1 : x s (CompIdx.I q 0) ≤ (p.d q * η / 2) / (p.γ q 1 + 1) := hIs.trans hεI
              have h2 : p.γ q 1 * x s (CompIdx.I q 0) ≤
                  (p.γ q 1 + 1) * ((p.d q * η / 2) / (p.γ q 1 + 1)) := by
                have := p.hγ q 1
                have := ((mem_omegaSet_iff p₂ _).mp
                  (hx_om s (Set.Ico_subset_Icc_self hs))).1 (CompIdx.I q 0)
                nlinarith
              rw [mul_div_cancel₀ _ (by linarith [p.hγ q 1])] at h2
              linarith
            rw [slirVecField_R, Fin.sum_univ_one]
            simp only [p₂, restrictPathogen_γ, restrictPathogen_d]
            linarith
          have hbd := le_affine_exp_Icc_of_hasDerivWithinAt_le (p.hd q) hR_cont hR_deriv hR_ineq ht
          have hR0_le : x 0 (CompIdx.R q) ≤ η / 2 := by
            have h := hcoord0 (CompIdx.R q)
            rw [dfeState_R, sub_zero, abs_of_nonneg (((mem_omegaSet_iff p₂ _).mp hx₀).1 _)] at h
            exact (h.trans_le (min_le_right _ _)).le
          have hexp_pos : 0 ≤ Real.exp (-p.d q * (t - 0)) := (Real.exp_pos _).le
          have hexp_le : Real.exp (-p.d q * (t - 0)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [ht.1, p.hd q])
          have hdiv : p.d q * (η / 2) / p.d q = η / 2 := mul_div_cancel_left₀ _ (p.hd q).ne'
          rw [hdiv] at hbd
          nlinarith
      | S q =>
          have hS_le : x t (CompIdx.S q) ≤ S0 p q := by
            have hpop := ((mem_omegaSet_iff p₂ _).mp (hx_om t ht)).2 q
            rw [totalPop_apply, S0_restrictPathogen, Fin.sum_univ_one, Fin.sum_univ_one] at hpop
            have htnn := ((mem_omegaSet_iff p₂ _).mp (hx_om t ht)).1
            linarith [htnn (CompIdx.L q 0), htnn (CompIdx.I q 0), htnn (CompIdx.R q)]
          rw [dfeState_S, S0_restrictPathogen, abs_of_nonpos (sub_nonpos.mpr hS_le), neg_sub]
          let w : ℝ → ℝ := fun s ↦ S0 p q - x s (CompIdx.S q)
          have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
            continuousOn_const.sub ((continuous_apply _).comp_continuousOn hx.continuousOn)
          have hw_deriv : ∀ s ∈ Set.Ico 0 T,
              HasDerivWithinAt w (-slirVecField p₂ (x s) (CompIdx.S q)) (Set.Ici s) s :=
            fun s hs ↦ (slir_coord_deriv_local hx hs (CompIdx.S q)).const_sub _
          have hw_ineq : ∀ s ∈ Set.Ico 0 T,
              -slirVecField p₂ (x s) (CompIdx.S q) ≤ -p.d q * w s + p.d q * (η / 2) :=
            fun s hs ↦ by
              have hsm := Set.Ico_subset_Icc_self hs
              have hsnn := ((mem_omegaSet_iff p₂ _).mp (hx_om s hsm)).1
              have hS_s : x s (CompIdx.S q) ≤ S0 p q := by
                have hpop := ((mem_omegaSet_iff p₂ _).mp (hx_om s hsm)).2 q
                rw [totalPop_apply, S0_restrictPathogen, Fin.sum_univ_one, Fin.sum_univ_one] at hpop
                linarith [hsnn (CompIdx.L q 0), hsnn (CompIdx.I q 0), hsnn (CompIdx.R q)]
              have hεI : ε_inf ≤ (p.d q * η / 2) / ((p.β q 0 1 + p.β q 1 1) * S0 p q + 1) := by
                fin_cases q
                · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
                · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
              have hI0 := (hinf_bd s hsm 0).2.le.trans hεI
              have hI1 := (hinf_bd s hsm 1).2.le.trans hεI
              have hden_pos : 0 < (p.β q 0 1 + p.β q 1 1) * S0 p q + 1 := by
                have := p.hβ q 0 1; have := p.hβ q 1 1; have := S0_pos p q; positivity
              have hsum_I : (p.β q 0 1 * x s (CompIdx.I 0 0) +
                  p.β q 1 1 * x s (CompIdx.I 1 0)) * x s (CompIdx.S q) ≤ p.d q * (η / 2) := by
                have h1 : (p.β q 0 1 * x s (CompIdx.I 0 0) + p.β q 1 1 * x s (CompIdx.I 1 0)) *
                    x s (CompIdx.S q) ≤ (p.β q 0 1 + p.β q 1 1) * S0 p q *
                    ((p.d q * η / 2) / ((p.β q 0 1 + p.β q 1 1) * S0 p q + 1)) := by
                  have hβ01 : p.β q 0 1 * x s (CompIdx.I 0 0) ≤
                      p.β q 0 1 * ((p.d q * η / 2) / ((p.β q 0 1 + p.β q 1 1) * S0 p q + 1)) :=
                    mul_le_mul_of_nonneg_left hI0 (p.hβ q 0 1)
                  have hβ11 : p.β q 1 1 * x s (CompIdx.I 1 0) ≤
                      p.β q 1 1 * ((p.d q * η / 2) / ((p.β q 0 1 + p.β q 1 1) * S0 p q + 1)) :=
                    mul_le_mul_of_nonneg_left hI1 (p.hβ q 1 1)
                  have hlam_nn : 0 ≤ p.β q 0 1 * x s (CompIdx.I 0 0) +
                      p.β q 1 1 * x s (CompIdx.I 1 0) :=
                    add_nonneg (mul_nonneg (p.hβ q 0 1) (hsnn _))
                      (mul_nonneg (p.hβ q 1 1) (hsnn _))
                  calc (p.β q 0 1 * x s (CompIdx.I 0 0) + p.β q 1 1 * x s (CompIdx.I 1 0)) *
                        x s (CompIdx.S q)
                      ≤ (p.β q 0 1 + p.β q 1 1) *
                          ((p.d q * η / 2) / ((p.β q 0 1 + p.β q 1 1) * S0 p q + 1)) * S0 p q :=
                        mul_le_mul (by linarith) hS_s (hsnn _) (by
                          have := p.hβ q 0 1; have := p.hβ q 1 1; have := p.hd q; positivity)
                    _ = (p.β q 0 1 + p.β q 1 1) * S0 p q *
                          ((p.d q * η / 2) / ((p.β q 0 1 + p.β q 1 1) * S0 p q + 1)) := by ring
                have h2 : (p.β q 0 1 + p.β q 1 1) * S0 p q *
                    ((p.d q * η / 2) / ((p.β q 0 1 + p.β q 1 1) * S0 p q + 1)) ≤
                    ((p.β q 0 1 + p.β q 1 1) * S0 p q + 1) *
                    ((p.d q * η / 2) / ((p.β q 0 1 + p.β q 1 1) * S0 p q + 1)) := by
                  nlinarith [div_nonneg (by have := p.hd q; positivity : 0 ≤ p.d q * η / 2)
                    hden_pos.le]
                rw [mul_div_cancel₀ _ hden_pos.ne'] at h2
                linarith
              have hS0 : p.b q = p.d q * S0 p q := by rw [S0_apply]; field_simp [(p.hd q).ne']
              rw [slirVecField_S, Fin.sum_univ_two]
              simp only [p₂, Fin.sum_univ_one, restrictPathogen_b, restrictPathogen_β,
                restrictPathogen_d]
              dsimp [w]
              linarith
          have hbd := le_affine_exp_Icc_of_hasDerivWithinAt_le (p.hd q) hw_cont hw_deriv hw_ineq ht
          have hw0 : w 0 ≤ η / 2 := by
            have h := hcoord0 (CompIdx.S q)
            rw [dfeState_S, S0_restrictPathogen] at h
            have hneg : -(x 0 (CompIdx.S q) - S0 p q) ≤ min δ_inf (η / 2) :=
              (neg_le_abs _).trans h.le
            dsimp [w]
            linarith [min_le_right δ_inf (η / 2)]
          have hexp_pos : 0 ≤ Real.exp (-p.d q * (t - 0)) := (Real.exp_pos _).le
          have hexp_le : Real.exp (-p.d q * (t - 0)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [ht.1, p.hd q])
          have hdiv : p.d q * (η / 2) / p.d q = η / 2 := mul_div_cancel_left₀ _ (p.hd q).ne'
          rw [hdiv] at hbd
          nlinarith
    exact ((pi_norm_le_iff_of_nonneg hη.le).mpr hcoord_le).trans_lt (by dsimp only [η]; linarith)
  · intro x hx hx₀
    let xl : ℝ → CompIdx (Fin 2) (Fin 2) → ℝ := fun τ ↦ lift2P2V (x τ)
    have hxl : ODE.IsGlobalForwardODESol (slirVecField p) Set.univ (xl 0) xl := by
      refine ⟨rfl, fun _ _ ↦ trivial, fun s hs ↦ ?_⟩
      have hd := lift2P2VCLM.hasFDerivAt.comp_hasDerivWithinAt s (hx.hasDerivWithinAt hs)
      convert hd using 1
      · funext τ; exact (lift2P2VCLM_apply (x τ)).symm
      · rw [lift2P2VCLM_apply, slirVecField_lift2P2V]
    have hinf := pathogen2_tendsto_zero_omegaSet_of_le_one p hR0 xl hxl (lift2P2V_mem_omegaSet hx₀)
    have hL_lim : ∀ q : Fin 2, Filter.Tendsto (fun t ↦ x t (CompIdx.L q 0)) Filter.atTop (𝓝 0) :=
      fun q ↦ (hinf q).1
    have hI_lim : ∀ q : Fin 2, Filter.Tendsto (fun t ↦ x t (CompIdx.I q 0)) Filter.atTop (𝓝 0) :=
      fun q ↦ (hinf q).2
    have hx_om : ∀ t ≥ (0 : ℝ), x t ∈ omegaSet p₂ :=
      fun t ht ↦ isPositivelyInvariant_omegaSet p₂ x hx hx₀ t ht
    have hx_nn : ∀ t ≥ (0 : ℝ), ∀ c, 0 ≤ x t c :=
      fun t ht ↦ ((mem_omegaSet_iff p₂ _).mp (hx_om t ht)).1
    have hcoord_cont : ∀ j, ContinuousOn (fun t ↦ x t j) (Set.Ici 0) :=
      fun j ↦ (continuous_apply j).comp_continuousOn hx.continuousOn
    rw [tendsto_pi_nhds]
    intro comp
    cases comp with
    | L q v =>
        obtain rfl : v = 0 := Subsingleton.elim _ _
        simpa [dfeState_L] using hL_lim q
    | I q v =>
        obtain rfl : v = 0 := Subsingleton.elim _ _
        simpa [dfeState_I] using hI_lim q
    | R q =>
        have hg : Filter.Tendsto (fun t ↦ p.γ q 1 * x t (CompIdx.I q 0)) Filter.atTop (𝓝 0) := by
          simpa only [mul_zero] using (hI_lim q).const_mul (p.γ q 1)
        simpa only [dfeState_R] using tendsto_zero_of_hasDerivWithinAt_affine_tendsto_zero (p.hd q)
          (hcoord_cont (CompIdx.R q))
          (fun t ht ↦ slir_coord_deriv_global hx ht (CompIdx.R q))
          (fun t _ ↦ by
            simp only [slirVecField_R, Fin.sum_univ_one, restrictPathogen_γ,
              restrictPathogen_d]
            ring) hg
    | S q =>
        let y : ℝ → ℝ := fun t ↦ x t (CompIdx.S q) - S0 p q
        let g : ℝ → ℝ := fun t ↦
          -((p.β q 0 1 * x t (CompIdx.I 0 0) + p.β q 1 1 * x t (CompIdx.I 1 0)) *
            x t (CompIdx.S q))
        have hlam_lim : Filter.Tendsto
            (fun t ↦ p.β q 0 1 * x t (CompIdx.I 0 0) + p.β q 1 1 * x t (CompIdx.I 1 0))
            Filter.atTop (𝓝 0) := by
          simpa only [add_zero, mul_zero] using
            ((hI_lim 0).const_mul (p.β q 0 1)).add ((hI_lim 1).const_mul (p.β q 1 1))
        have hx_S_le : ∀ t ≥ (0 : ℝ), x t (CompIdx.S q) ≤ S0 p q := fun t ht ↦ by
          have hpop := ((mem_omegaSet_iff p₂ _).mp (hx_om t ht)).2 q
          rw [totalPop_apply, S0_restrictPathogen, Fin.sum_univ_one, Fin.sum_univ_one] at hpop
          linarith [hx_nn t ht (CompIdx.L q 0), hx_nn t ht (CompIdx.I q 0),
            hx_nn t ht (CompIdx.R q)]
        have hg_lim : Filter.Tendsto g Filter.atTop (𝓝 0) := by
          have htop : Filter.Tendsto
              (fun t ↦ S0 p q * (p.β q 0 1 * x t (CompIdx.I 0 0) +
                p.β q 1 1 * x t (CompIdx.I 1 0))) Filter.atTop (𝓝 0) := by
            simpa [mul_zero] using hlam_lim.const_mul (S0 p q)
          have hbot : Filter.Tendsto
              (fun t ↦ -(S0 p q * (p.β q 0 1 * x t (CompIdx.I 0 0) +
                p.β q 1 1 * x t (CompIdx.I 1 0)))) Filter.atTop (𝓝 0) := by
            simpa [neg_zero] using htop.neg
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot htop
            (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by
              have hsum_nn : 0 ≤ p.β q 0 1 * x t (CompIdx.I 0 0) +
                  p.β q 1 1 * x t (CompIdx.I 1 0) :=
                add_nonneg (mul_nonneg (p.hβ q 0 1) (hx_nn t ht _))
                  (mul_nonneg (p.hβ q 1 1) (hx_nn t ht _))
              dsimp [g]; nlinarith [hx_S_le t ht]⟩)
            (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ by
              have hsum_nn : 0 ≤ p.β q 0 1 * x t (CompIdx.I 0 0) +
                  p.β q 1 1 * x t (CompIdx.I 1 0) :=
                add_nonneg (mul_nonneg (p.hβ q 0 1) (hx_nn t ht _))
                  (mul_nonneg (p.hβ q 1 1) (hx_nn t ht _))
              have hS_nn := hx_nn t ht (CompIdx.S q)
              dsimp [g]; nlinarith [S0_pos p q]⟩)
        have hy_lim : Filter.Tendsto y Filter.atTop (𝓝 0) :=
          tendsto_zero_of_hasDerivWithinAt_affine_tendsto_zero (p.hd q)
            ((hcoord_cont (CompIdx.S q)).sub continuousOn_const)
            (fun t ht ↦ (slir_coord_deriv_global hx ht (CompIdx.S q)).sub_const _)
            (fun t _ ↦ by
              have hS0 : p.b q = p.d q * S0 p q := by rw [S0_apply]; field_simp [(p.hd q).ne']
              dsimp [y, g]
              simp only [slirVecField_S, Fin.sum_univ_two, Fin.sum_univ_one,
                restrictPathogen_b, restrictPathogen_β, restrictPathogen_d]
              rw [hS0]; ring)
            hg_lim
        simpa only [dfeState_S, S0_restrictPathogen, zero_add] using
          (hy_lim.add_const (S0 p q)).congr (fun t ↦ by dsimp [y]; ring)

end Subsystem2P1VBoundary

end

end Papers.arxiv_2405_20264
