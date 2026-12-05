

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Haruyama, Hiroyuki Takamura, "Blow-up
   of classical solutions of quasilinear wave equations in one space dimension",
   arXiv:2404.06274v2, https://arxiv.org/abs/2404.06274v2, DOI:
   https://doi.org/10.1016/j.nonrwa.2024.104212. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06274.RammahaFunctional

import PaperLib.MeasureTheory.Integral.HolderEquality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2404_06274.IterationLemma

/-!
# Blow-Up of Classical Solutions to the Space-Derivative Quasilinear Wave Equation

This module completes Section 3 and establishes Theorem `\label{thm:main}` of Yuki Haruyama and
Hiroyuki Takamura, *Blow-up of classical solutions of quasilinear wave equations in one space
dimension* (`main.tex`, `arXiv:2404.06274`).

Using the Rammaha weighted functional `rammahaFunctional` from `RammahaFunctional.lean`, we prove
the double integration by parts formula `rammahaFunctional_ibp`, apply two-dimensional Hölder's
inequality to derive the second-order ODE inequality `rammahaFunctional_odi` (`\label{ineq:H}`),
establish the quadratic lower bounds under both positivity regimes (`f ≠ 0` and `g ≠ 0`) after
spatial translation, and invoke `not_exists_blowup_functional_of_le` to prove the lifespan upper
bound `T ≤ C ε^{-(p - 1)}` for `0 < ε ≤ ε₀`.

## Main declarations

* `Papers.arxiv_2404_06274.section3D`, `Papers.arxiv_2404_06274.section3D_def`,
  `Papers.arxiv_2404_06274.section3D_pos`, `Papers.arxiv_2404_06274.rammahaFunctional_ibp`,
  `Papers.arxiv_2404_06274.rammahaFunctional_odi`
* `Papers.arxiv_2404_06274.not_exists_spaceDerivWaveSolOn_of_blowup`,
  `Papers.arxiv_2404_06274.not_exists_spaceDerivWaveSolOnIcc_of_blowup`

## Source correspondence

* `main.tex` (`arXiv:2404.06274`):
  - `\label{ineq:H}`: `section3D`, `rammahaFunctional_ibp`, `rammahaFunctional_odi`
  - `\label{C_f}`, `\label{est:H}` & `\label{positive2}` base steps: proved inside
    `not_exists_spaceDerivWaveSolOn_of_blowup` via `IsSpaceDerivWaveSolOn.shift`
  - `\label{thm:main}`: `not_exists_spaceDerivWaveSolOn_of_blowup`,
    `not_exists_spaceDerivWaveSolOnIcc_of_blowup`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_06274

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval intervalIntegral

/-! ### 3. Integration by Parts, 2D Hölder Estimate, and ODE Inequality -/

section HolderAndODI

/-- Constant `D = 2 ^ (-p) * ((p - 1) / (3p - 2)) ^ (1 - p) * σ₁ ^ (-(3p - 2))` from
`\label{ineq:H}`. -/
def section3D (p σ₁ : ℝ) : ℝ :=
  2 ^ (-p) * ((p - 1) / (3 * p - 2)) ^ (1 - p) * σ₁ ^ (-(3 * p - 2))

/-- Definitional unfolding of `section3D`. -/
theorem section3D_def (p σ₁ : ℝ) :
    section3D p σ₁ = 2 ^ (-p) * ((p - 1) / (3 * p - 2)) ^ (1 - p) * σ₁ ^ (-(3 * p - 2)) := rfl

/-- Positivity of `section3D p σ₁` for `1 < p` and `0 < σ₁`. -/
theorem section3D_pos {p σ₁ : ℝ} (hp : 1 < p) (hσ₁ : 0 < σ₁) : 0 < section3D p σ₁ := by
  rw [section3D_def]
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h3p2 : 0 < 3 * p - 2 := by linarith
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_pos_of_pos (div_pos hp1 h3p2) _)) (Real.rpow_pos_of_pos hσ₁ _)

/-- Double spatial integration by parts representation of `rammahaFunctional v σ σ₀ t` for
`t ∈ [0, T)`. -/
theorem rammahaFunctional_ibp {p A T σ σ₀ : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hσ₀σ : σ₀ < σ)
    (hv : IsSpaceDerivWaveSolOn p A T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    rammahaFunctional v σ σ₀ t =
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, (t - s) *
        ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) ^ 2 * deriv (fun z ↦ v z s) y := by
  have hA_nn : 0 ≤ A := hA
  have hu_cd := contDiffOn_spaceAntideriv hp hA_nn hσ hv hf₀ hg₀
  rw [rammahaFunctional_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  have hsT : s ∈ Set.Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hba : -s - σ ≤ -s - σ₀ := by linarith [hσ₀σ]
  have hu_cont : ContinuousOn (fun y ↦ spaceAntideriv v y s) (Set.Icc (-s - σ) (-s - σ₀)) :=
    (hu_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun y _ ↦ ⟨hsT, mem_univ y⟩)
  have hv_cont : ContinuousOn (fun y ↦ v y s) (Set.Icc (-s - σ) (-s - σ₀)) :=
    hv.1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun y _ ↦ ⟨mem_univ y, hsT⟩
  have hvx_cont : ContinuousOn (fun y ↦ deriv (fun z ↦ v z s) y)
      (Set.Icc (-s - σ) (-s - σ₀)) :=
    hv.continuousOn_deriv_space.comp (continuousOn_const.prodMk continuousOn_id)
      fun y _ ↦ ⟨hsT, mem_univ y⟩
  let Φ₁ : ℝ → ℝ := fun y ↦ -(-s - σ₀ - y) * spaceAntideriv v y s
  have hΦ₁_cont : ContinuousOn Φ₁ (Set.Icc (-s - σ) (-s - σ₀)) :=
    (continuousOn_const.sub continuousOn_id).neg.mul hu_cont
  have hΦ₁_deriv : ∀ y ∈ Set.Ioo (-s - σ) (-s - σ₀),
      HasDerivAt Φ₁ (spaceAntideriv v y s - (-s - σ₀ - y) * v y s) y := fun y _ ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ -(-s - σ₀ - z)) 1 y := by
      have h1 : HasDerivAt (fun z : ℝ ↦ z - (-s - σ₀)) 1 y := by
        simpa using (hasDerivAt_id y).sub_const (-s - σ₀)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)
    have hu_d := hasDerivAt_spaceAntideriv_space hp hA_nn hσ hv hf₀ hg₀ hsT y
    refine (hlin.mul hu_d).congr_deriv ?_
    ring
  have hint₁ : IntervalIntegrable (fun y ↦ spaceAntideriv v y s - (-s - σ₀ - y) * v y s)
      volume (-s - σ) (-s - σ₀) :=
    (hu_cont.sub ((continuousOn_const.sub continuousOn_id).mul hv_cont)).intervalIntegrable_of_Icc
      hba
  have hftc₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hba hΦ₁_cont hΦ₁_deriv hint₁
  have hΦ₁_diff : Φ₁ (-s - σ₀) - Φ₁ (-s - σ) = 0 := by
    have hu_left : spaceAntideriv v (-s - σ) s = 0 :=
      spaceAntideriv_eq_zero_of_le hp hA_nn hσ hv hf₀ hg₀ hsT le_rfl
    simp [Φ₁, hu_left]
  have hibp₁ : ∫ y in (-s - σ)..(-s - σ₀), spaceAntideriv v y s =
      ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * v y s := by
    have hint_a : IntervalIntegrable (fun y ↦ spaceAntideriv v y s) volume (-s - σ) (-s - σ₀) :=
      hu_cont.intervalIntegrable_of_Icc hba
    have hint_b : IntervalIntegrable (fun y ↦ (-s - σ₀ - y) * v y s)
        volume (-s - σ) (-s - σ₀) :=
      ((continuousOn_const.sub continuousOn_id).mul hv_cont).intervalIntegrable_of_Icc hba
    rw [hΦ₁_diff, intervalIntegral.integral_sub hint_a hint_b] at hftc₁
    linarith
  let Φ₂ : ℝ → ℝ := fun y ↦ -((1 / 2 : ℝ) * (-s - σ₀ - y) ^ 2) * v y s
  have hΦ₂_cont : ContinuousOn Φ₂ (Set.Icc (-s - σ) (-s - σ₀)) :=
    ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).neg).mul hv_cont
  have hΦ₂_deriv : ∀ y ∈ Set.Ioo (-s - σ) (-s - σ₀),
      HasDerivAt Φ₂ ((-s - σ₀ - y) * v y s -
        (1 / 2 : ℝ) * (-s - σ₀ - y) ^ 2 * deriv (fun z ↦ v z s) y) y := fun y _ ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ -((1 / 2 : ℝ) * (-s - σ₀ - z) ^ 2)) (-s - σ₀ - y) y := by
      have hd1 : HasDerivAt (fun z : ℝ ↦ -s - σ₀ - z) (-1) y :=
        (hasDerivAt_id y).const_sub (-s - σ₀)
      have hd2 := ((hd1.pow 2).const_mul (1 / 2 : ℝ)).neg
      exact hd2.congr_deriv (by ring)
    have hv_d := hv.hasDerivAt_space hsT y
    refine (hlin.mul hv_d).congr_deriv ?_
    ring
  have hint₂ : IntervalIntegrable (fun y ↦ (-s - σ₀ - y) * v y s -
      (1 / 2 : ℝ) * (-s - σ₀ - y) ^ 2 * deriv (fun z ↦ v z s) y) volume (-s - σ) (-s - σ₀) :=
    (((continuousOn_const.sub continuousOn_id).mul hv_cont).sub
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).mul
        hvx_cont)).intervalIntegrable_of_Icc hba
  have hftc₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hba hΦ₂_cont hΦ₂_deriv hint₂
  have hΦ₂_diff : Φ₂ (-s - σ₀) - Φ₂ (-s - σ) = 0 := by
    have hv_left : v (-s - σ) s = 0 := by
      refine hv.eq_zero_of_abs_ge hp hA_nn hf₀ hg₀ hsT ?_
      rw [abs_of_nonpos (by linarith [hσ, hs.1])]
      linarith
    simp [Φ₂, hv_left]
  have hibp₂ : ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * v y s =
      (1 / 2 : ℝ) * ∫ y in (-s - σ)..(-s - σ₀),
        (-s - σ₀ - y) ^ 2 * deriv (fun z ↦ v z s) y := by
    have hint_a : IntervalIntegrable (fun y ↦ (-s - σ₀ - y) * v y s)
        volume (-s - σ) (-s - σ₀) :=
      ((continuousOn_const.sub continuousOn_id).mul hv_cont).intervalIntegrable_of_Icc hba
    have hint_b : IntervalIntegrable
        (fun y ↦ (1 / 2 : ℝ) * (-s - σ₀ - y) ^ 2 * deriv (fun z ↦ v z s) y)
        volume (-s - σ) (-s - σ₀) :=
      ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).mul
        hvx_cont).intervalIntegrable_of_Icc hba
    rw [hΦ₂_diff, intervalIntegral.integral_sub hint_a hint_b] at hftc₂
    have hpull : ∫ y in (-s - σ)..(-s - σ₀),
        (1 / 2 : ℝ) * (-s - σ₀ - y) ^ 2 * deriv (fun z ↦ v z s) y =
        (1 / 2 : ℝ) * ∫ y in (-s - σ)..(-s - σ₀),
          (-s - σ₀ - y) ^ 2 * deriv (fun z ↦ v z s) y := by
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    linarith
  rw [hibp₁, hibp₂]
  ring

private lemma rammaha_holder_weight_integral {p σ σ₀ t : ℝ}
    (hp : 1 < p) (hσ₀σ : σ₀ < σ) (ht_ge : (σ - σ₀) / 2 ≤ t) :
    ∫ u in (Set.Ioc 0 t ×ˢ Set.Ioc 0 (σ - σ₀)), (t - u.1) * u.2 ^ ((2 * p - 1) / (p - 1)) =
      (p - 1) / (3 * p - 2) * 2 ^ ((2 * p - 1) / (p - 1)) *
        ((σ - σ₀) / 2) ^ ((3 * p - 2) / (p - 1)) * t ^ 2 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let L : ℝ := σ - σ₀; have hL_pos : 0 < L := sub_pos.mpr hσ₀σ
  let σ₁ : ℝ := L / 2; have hσ₁_pos : 0 < σ₁ := div_pos hL_pos two_pos
  have ht_pos : 0 < t := lt_of_lt_of_le hσ₁_pos ht_ge
  rw [Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (fun s ↦ t - s) (fun z ↦ z ^ ((2 * p - 1) / (p - 1)))
      (Set.Ioc 0 t) (Set.Ioc 0 L),
    ← intervalIntegral.integral_of_le ht_pos.le, ← intervalIntegral.integral_of_le hL_pos.le]
  have h1 : ∫ s in (0 : ℝ)..t, t - s = t ^ 2 / 2 := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun r : ℝ ↦ r) t (a := 0) (b := t)
    rw [sub_self, sub_zero, integral_id] at hsub; linarith [hsub]
  have h2 : ∫ z in (0 : ℝ)..L, z ^ ((2 * p - 1) / (p - 1)) =
      (p - 1) / (3 * p - 2) * L ^ ((3 * p - 2) / (p - 1)) := by
    have hexp : -1 < (2 * p - 1) / (p - 1) := by rw [lt_div_iff₀ hp1]; linarith
    rw [integral_rpow (Or.inl hexp), Real.zero_rpow (by linarith), sub_zero]
    have hsum : (2 * p - 1) / (p - 1) + 1 = (3 * p - 2) / (p - 1) := by
      field_simp [hp1.ne']; ring
    rw [hsum, div_eq_mul_inv, inv_div, mul_comm]
  have hL2 : L ^ ((3 * p - 2) / (p - 1)) / 2 =
      2 ^ ((2 * p - 1) / (p - 1)) * σ₁ ^ ((3 * p - 2) / (p - 1)) := by
    have hL_eq : L = 2 * σ₁ := by dsimp [σ₁]; ring
    rw [hL_eq, Real.mul_rpow zero_le_two hσ₁_pos.le]
    have h2exp : (2 : ℝ) ^ ((3 * p - 2) / (p - 1)) / 2 = 2 ^ ((2 * p - 1) / (p - 1)) := by
      have hsub : (2 : ℝ) ^ ((3 * p - 2) / (p - 1)) / (2 : ℝ) ^ (1 : ℝ) =
          2 ^ ((2 * p - 1) / (p - 1)) := by
        rw [← Real.rpow_sub zero_lt_two]; congr 1; field_simp [hp1.ne']; ring
      simpa [Real.rpow_one] using hsub
    calc 2 ^ ((3 * p - 2) / (p - 1)) * σ₁ ^ ((3 * p - 2) / (p - 1)) / 2
        = (2 ^ ((3 * p - 2) / (p - 1)) / 2) * σ₁ ^ ((3 * p - 2) / (p - 1)) := by ring
      _ = 2 ^ ((2 * p - 1) / (p - 1)) * σ₁ ^ ((3 * p - 2) / (p - 1)) := by rw [h2exp]
  rw [h1, h2]
  linear_combination (p - 1) / (3 * p - 2) * t ^ 2 * hL2

private lemma rammaha_odi_const_eq {p σ₁ t H : ℝ} (hp : 1 < p) (hσ₁_pos : 0 < σ₁) (ht_pos : 0 < t) :
    let Ival : ℝ := (p - 1) / (3 * p - 2) * 2 ^ ((2 * p - 1) / (p - 1)) *
      σ₁ ^ ((3 * p - 2) / (p - 1)) * t ^ 2
    (1 / (2 * t)) * (2 ^ p * H ^ p * Ival ^ (1 - p)) =
      section3D p σ₁ * t ^ (1 - 2 * p) * H ^ p := by
  intro Ival
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h3p2 : 0 < 3 * p - 2 := by linarith
  have hI_pow : Ival ^ (1 - p) = ((p - 1) / (3 * p - 2)) ^ (1 - p) *
      2 ^ (-(2 * p - 1)) * σ₁ ^ (-(3 * p - 2)) * t ^ (2 * (1 - p)) := by
    dsimp [Ival]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hσ₁_pos.le,
      ← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]
    have e2 : (2 * p - 1) / (p - 1) * (1 - p) = -(2 * p - 1) := by
      field_simp [hp1.ne']; ring
    have eσ : (3 * p - 2) / (p - 1) * (1 - p) = -(3 * p - 2) := by
      field_simp [hp1.ne']; ring
    rw [e2, eσ]; norm_num
  have h2c : (1 / 2 : ℝ) * 2 ^ p * 2 ^ (-(2 * p - 1)) = 2 ^ (-p) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
    congr 1; ring
  have htc : t⁻¹ * t ^ (2 * (1 - p)) = t ^ (1 - 2 * p) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; ring
  rw [hI_pow, section3D_def]
  calc (1 / (2 * t)) * (2 ^ p * H ^ p *
        (((p - 1) / (3 * p - 2)) ^ (1 - p) * 2 ^ (-(2 * p - 1)) * σ₁ ^ (-(3 * p - 2)) *
          t ^ (2 * (1 - p))))
      = ((1 / 2 : ℝ) * 2 ^ p * 2 ^ (-(2 * p - 1))) * ((p - 1) / (3 * p - 2)) ^ (1 - p) *
          σ₁ ^ (-(3 * p - 2)) * (t⁻¹ * t ^ (2 * (1 - p))) * H ^ p := by
        field_simp [ht_pos.ne']
    _ = 2 ^ (-p) * ((p - 1) / (3 * p - 2)) ^ (1 - p) * σ₁ ^ (-(3 * p - 2)) *
          t ^ (1 - 2 * p) * H ^ p := by rw [h2c, htc]

private lemma rammaha_holder_fg_fp_evals
    {p T σ σ₀ t : ℝ} {v : ℝ → ℝ → ℝ} {f₀ g₀ : ℝ → ℝ}
    (hp : 1 < p) (hσ : 0 ≤ σ) (hσ₀σ : σ₀ < σ) (ht_ge : (σ - σ₀) / 2 ≤ t) (ht_T : t < T)
    (hv : IsSpaceDerivWaveSolOn p p T v f₀ g₀)
    (hf₀ : ∀ y : ℝ, σ < |y| → f₀ y = 0) (hg₀ : ∀ y : ℝ, σ < |y| → g₀ y = 0)
    (hvx_cont : ContinuousOn (fun u : ℝ × ℝ ↦ deriv (fun r ↦ v r u.1) (-u.1 - σ₀ - u.2))
      (Set.Icc 0 t ×ˢ Set.Icc 0 (σ - σ₀))) :
    let L : ℝ := σ - σ₀
    let vx : ℝ → ℝ → ℝ := fun s z ↦ deriv (fun r ↦ v r s) (-s - σ₀ - z)
    let F : ℝ × ℝ → ℝ := fun u ↦ ((t - u.1) * u.2) ^ (1 / p) * vx u.1 u.2
    let G : ℝ × ℝ → ℝ := fun u ↦ (t - u.1) ^ (1 - 1 / p) * u.2 ^ ((2 * p - 1) / p)
    let μ : Measure (ℝ × ℝ) := volume.restrict (Set.Ioc 0 t ×ˢ Set.Ioc 0 L)
    (∫ u, F u * G u ∂μ = 2 * rammahaFunctional v σ σ₀ t) ∧
      (∫ u, |F u| ^ p ∂μ = ∫ s in (0 : ℝ)..t, (t - s) *
        ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * |deriv (fun r ↦ v r s) y| ^ p) := by
  intro L vx F G μ
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hL_pos : 0 < L := sub_pos.mpr hσ₀σ
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos hL_pos two_pos) ht_ge
  have ht : t ∈ Set.Ico 0 T := ⟨ht_pos.le, ht_T⟩
  let S : Set (ℝ × ℝ) := Set.Ioc 0 t ×ˢ Set.Ioc 0 L
  have hS_sub : S ⊆ Set.Icc 0 t ×ˢ Set.Icc 0 L :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hFG_ae : ∀ᵐ u ∂μ, F u * G u = (t - u.1) * u.2 ^ 2 * vx u.1 u.2 := by
    rw [ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Eventually.of_forall fun ⟨s, z⟩ ⟨hs, hz⟩ ↦ ?_
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hz_pos : 0 < z := hz.1
    dsimp [F, G]
    rw [Real.mul_rpow hts hz_pos.le]
    have hts_pow : (t - s) ^ (1 / p) * (t - s) ^ (1 - 1 / p) = t - s := by
      rcases eq_or_lt_of_le hts with h0 | hpos
      · rw [← h0, Real.zero_rpow (by positivity), zero_mul]
      · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
    have hz_pow : z ^ (1 / p) * z ^ ((2 * p - 1) / p) = z ^ 2 := by
      rw [← Real.rpow_add hz_pos, show 1 / p + (2 * p - 1) / p = (2 : ℝ) by
        field_simp [hp_pos.ne']; ring, Real.rpow_two]
    calc ((t - s) ^ (1 / p) * z ^ (1 / p)) * vx s z *
          ((t - s) ^ (1 - 1 / p) * z ^ ((2 * p - 1) / p))
        = ((t - s) ^ (1 / p) * (t - s) ^ (1 - 1 / p)) *
            (z ^ (1 / p) * z ^ ((2 * p - 1) / p)) * vx s z := by ring
      _ = (t - s) * z ^ 2 * vx s z := by rw [hts_pow, hz_pow]
  have hFp_ae : ∀ᵐ u ∂μ, |F u| ^ p = (t - u.1) * u.2 * |vx u.1 u.2| ^ p := by
    rw [ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Eventually.of_forall fun ⟨s, z⟩ ⟨hs, hz⟩ ↦ ?_
    have hts_z : 0 ≤ (t - s) * z := mul_nonneg (sub_nonneg.mpr hs.2) hz.1.le
    dsimp [F]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hts_z _),
      Real.mul_rpow (Real.rpow_nonneg hts_z _) (abs_nonneg _),
      ← Real.rpow_mul hts_z, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  refine ⟨?_, ?_⟩
  · have hint_prod : IntegrableOn (fun u : ℝ × ℝ ↦ (t - u.1) * u.2 ^ 2 * vx u.1 u.2) S
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (((continuousOn_const.sub continuousOn_fst).mul (continuousOn_snd.pow 2)).mul
        hvx_cont).integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set hS_sub
    rw [integral_congr_ae hFG_ae]
    change ∫ u in S, (t - u.1) * u.2 ^ 2 * vx u.1 u.2 = 2 * rammahaFunctional v σ σ₀ t
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod]
    simp_rw [← intervalIntegral.integral_of_le ht_pos.le,
      ← intervalIntegral.integral_of_le hL_pos.le, mul_assoc, intervalIntegral.integral_const_mul]
    have hcomp : ∀ s ∈ Set.Icc 0 t,
        ∫ z in (0 : ℝ)..L, z ^ 2 * vx s z =
          ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) ^ 2 * deriv (fun r ↦ v r s) y := by
      intro s _
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun z : ℝ ↦ z ^ 2 * deriv (fun r ↦ v r s) (-s - σ₀ - z)) (-s - σ₀)
        (a := -s - σ) (b := -s - σ₀)
      simp only [sub_self, show -s - σ₀ - (-s - σ) = L by dsimp [L]; ring, sub_sub_cancel] at hsub
      simpa [vx] using hsub.symm
    have houter : ∫ s in (0 : ℝ)..t, (t - s) * ∫ z in (0 : ℝ)..L, z ^ 2 * vx s z =
        ∫ s in (0 : ℝ)..t, (t - s) *
          ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) ^ 2 * deriv (fun r ↦ v r s) y :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht_pos.le] at hs; rw [hcomp s hs]
    rw [rammahaFunctional_ibp hp hp_pos.le hσ hσ₀σ hv hf₀ hg₀ ht, houter]; ring
  · have hint_prod : IntegrableOn
        (fun u : ℝ × ℝ ↦ (t - u.1) * u.2 * |vx u.1 u.2| ^ p) S (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (((continuousOn_const.sub continuousOn_fst).mul continuousOn_snd).mul
        (hvx_cont.abs.rpow_const fun _ _ ↦ Or.inr hp_pos.le)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) |>.mono_set hS_sub
    rw [integral_congr_ae hFp_ae]
    change ∫ u in S, (t - u.1) * u.2 * |vx u.1 u.2| ^ p = _
    rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_prod]
    simp_rw [← intervalIntegral.integral_of_le ht_pos.le,
      ← intervalIntegral.integral_of_le hL_pos.le, mul_assoc, intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun z : ℝ ↦ z * |deriv (fun r ↦ v r s) (-s - σ₀ - z)| ^ p) (-s - σ₀)
      (a := -s - σ) (b := -s - σ₀)
    simp only [sub_self, show -s - σ₀ - (-s - σ) = L by dsimp [L]; ring, sub_sub_cancel] at hsub
    simpa [vx] using hsub.symm

/-- Second-order ordinary differential inequality `\label{ineq:H}` for `rammahaFunctional` on
`[σ₁, T)`. -/
theorem rammahaFunctional_odi
    {p T σ σ₀ ε : ℝ} {v : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hp : 1 < p) (hT : 0 < T) (hσ : 0 ≤ σ) (hσ₀σ : σ₀ < σ) (hε : 0 ≤ ε)
    (hv : IsSpaceDerivWaveSolOn p p T v (fun x ↦ ε * f x) (fun x ↦ ε * g x))
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf : ∀ y : ℝ, σ < |y| → f y = 0) (hg : ∀ y : ℝ, σ < |y| → g y = 0)
    (hf_nn : ∀ y : ℝ, 0 ≤ f y) (hg_nn : ∀ y : ℝ, 0 ≤ g y)
    {t : ℝ} (ht_ge : (σ - σ₀) / 2 ≤ t) (ht_T : t < T) :
    section3D p ((σ - σ₀) / 2) * t ^ (1 - 2 * p) * rammahaFunctional v σ σ₀ t ^ p ≤
      rammahaFunctionalDeriv2 v σ σ₀ t := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h3p2 : 0 < 3 * p - 2 := by linarith
  let L : ℝ := σ - σ₀; have hL_pos : 0 < L := sub_pos.mpr hσ₀σ
  let σ₁ : ℝ := L / 2; have hσ₁_pos : 0 < σ₁ := div_pos hL_pos two_pos
  have ht_pos : 0 < t := lt_of_lt_of_le hσ₁_pos ht_ge
  have ht : t ∈ Set.Ico 0 T := ⟨ht_pos.le, ht_T⟩
  have hf₀ : ∀ y : ℝ, σ < |y| → ε * f y = 0 := fun y hy ↦ by rw [hf y hy, mul_zero]
  have hg₀ : ∀ y : ℝ, σ < |y| → ε * g y = 0 := fun y hy ↦ by rw [hg y hy, mul_zero]
  let q_exp : ℝ := p / (p - 1); have hq_pos : 0 < q_exp := div_pos hp_pos hp1
  have hpq : p.HolderConjugate q_exp := by
    rw [Real.holderConjugate_iff]; refine ⟨hp, ?_⟩
    dsimp [q_exp]; field_simp [hp1.ne', hp_pos.ne']; ring
  let S : Set (ℝ × ℝ) := Set.Ioc 0 t ×ˢ Set.Ioc 0 L
  let K : Set (ℝ × ℝ) := Set.Icc 0 t ×ˢ Set.Icc 0 L
  let μ : Measure (ℝ × ℝ) := volume.restrict S
  let vx : ℝ → ℝ → ℝ := fun s z ↦ deriv (fun r ↦ v r s) (-s - σ₀ - z)
  have hvx_cont : ContinuousOn (Function.uncurry vx) K := by
    have hmap : Continuous (fun u : ℝ × ℝ ↦ (u.1, -u.1 - σ₀ - u.2)) :=
      continuous_fst.prodMk ((continuous_fst.neg.sub continuous_const).sub continuous_snd)
    exact hv.continuousOn_deriv_space.comp hmap.continuousOn
      fun u hu ↦ ⟨⟨hu.1.1, hu.1.2.trans_lt ht_T⟩, mem_univ _⟩
  let F : ℝ × ℝ → ℝ := fun u ↦ ((t - u.1) * u.2) ^ (1 / p) * vx u.1 u.2
  let G : ℝ × ℝ → ℝ := fun u ↦ (t - u.1) ^ (1 - 1 / p) * u.2 ^ ((2 * p - 1) / p)
  have hF_cont : ContinuousOn F K :=
    (((continuousOn_const.sub continuousOn_fst).mul continuousOn_snd).rpow_const
      fun _ _ ↦ Or.inr (div_nonneg zero_le_one hp_pos.le)).mul hvx_cont
  have hG_cont : ContinuousOn G K :=
    ((continuousOn_const.sub continuousOn_fst).rpow_const fun _ _ ↦ Or.inr (by
      rw [sub_nonneg]; exact div_le_one_of_le₀ hp.le hp_pos.le)).mul
      (continuousOn_snd.rpow_const fun _ _ ↦ Or.inr (div_nonneg (by linarith) hp_pos.le))
  have hS_sub : S ⊆ K := Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hF_meas : AEStronglyMeasurable F μ :=
    (hF_cont.mono hS_sub).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have hG_meas : AEStronglyMeasurable G μ :=
    (hG_cont.mono hS_sub).aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have hFp_int : Integrable (fun u ↦ |F u| ^ p) μ :=
    ((hF_cont.abs.rpow_const fun _ _ ↦ Or.inr hp_pos.le).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hS_sub
  have hGq_int : Integrable (fun u ↦ |G u| ^ q_exp) μ :=
    ((hG_cont.abs.rpow_const fun _ _ ↦ Or.inr hq_pos.le).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set hS_sub
  have hhold := MeasureTheory.abs_integral_mul_le_rpow_mul_rpow hpq hF_meas hG_meas hFp_int hGq_int
  obtain ⟨hFG_eq, hFp_eq⟩ := rammaha_holder_fg_fp_evals hp hσ hσ₀σ ht_ge ht_T hv hf₀ hg₀ hvx_cont
  have hGq_ae : ∀ᵐ u ∂μ, |G u| ^ q_exp = (t - u.1) * u.2 ^ ((2 * p - 1) / (p - 1)) := by
    rw [ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)]
    refine Eventually.of_forall fun ⟨s, z⟩ ⟨hs, hz⟩ ↦ ?_
    have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
    dsimp [G]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hts _),
      abs_of_nonneg (Real.rpow_nonneg hz.1.le _),
      Real.mul_rpow (Real.rpow_nonneg hts _) (Real.rpow_nonneg hz.1.le _),
      ← Real.rpow_mul hts, ← Real.rpow_mul hz.1.le]
    have e1 : (1 - 1 / p) * q_exp = 1 := by dsimp [q_exp]; field_simp [hp_pos.ne', hp1.ne']
    have e2 : ((2 * p - 1) / p) * q_exp = (2 * p - 1) / (p - 1) := by
      dsimp [q_exp]; field_simp [hp_pos.ne', hp1.ne']
    rw [e1, e2, Real.rpow_one]
  let Ival : ℝ := (p - 1) / (3 * p - 2) * 2 ^ ((2 * p - 1) / (p - 1)) *
    σ₁ ^ ((3 * p - 2) / (p - 1)) * t ^ 2
  have hIval_pos : 0 < Ival := by positivity
  have hGq_eq : ∫ u, |G u| ^ q_exp ∂μ = Ival := by
    rw [integral_congr_ae hGq_ae]
    exact rammaha_holder_weight_integral hp hσ₀σ ht_ge
  have hH_nn : 0 ≤ rammahaFunctional v σ σ₀ t :=
    rammahaFunctional_nonneg hp hT hσ hσ₀σ.le hε hv hf hg hf_nn hg_nn ht
  rw [hFG_eq, hFp_eq, hGq_eq, abs_of_nonneg (mul_nonneg zero_le_two hH_nn)] at hhold
  let Jval : ℝ := ∫ s in (0 : ℝ)..t, (t - s) *
    ∫ y in (-s - σ)..(-s - σ₀), (-s - σ₀ - y) * |deriv (fun r ↦ v r s) y| ^ p
  have hJval_nn : 0 ≤ Jval := intervalIntegral.integral_nonneg ht_pos.le fun s hs ↦
    mul_nonneg (by linarith [hs.2]) (intervalIntegral.integral_nonneg (by linarith [hσ₀σ])
      fun y hy ↦ mul_nonneg (by linarith [hy.2]) (Real.rpow_nonneg (abs_nonneg _) _))
  have hpow : (2 * rammahaFunctional v σ σ₀ t) ^ p ≤ Jval * Ival ^ (p - 1) := by
    have hr := Real.rpow_le_rpow (mul_nonneg zero_le_two hH_nn) hhold hp_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg hJval_nn _) (Real.rpow_nonneg hIval_pos.le _),
      ← Real.rpow_mul hJval_nn, ← Real.rpow_mul hIval_pos.le,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hr
    have hqp : 1 / q_exp * p = p - 1 := by dsimp [q_exp]; field_simp [hp_pos.ne', hp1.ne']
    rwa [hqp] at hr
  rw [Real.mul_rpow zero_le_two hH_nn] at hpow
  have hJ_ge : 2 ^ p * rammahaFunctional v σ σ₀ t ^ p * Ival ^ (1 - p) ≤ Jval := by
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hIval_pos.le (1 - p))
    have hI_cancel : Ival ^ (p - 1) * Ival ^ (1 - p) = 1 := by
      rw [← Real.rpow_add hIval_pos, show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero]
    calc 2 ^ p * rammahaFunctional v σ σ₀ t ^ p * Ival ^ (1 - p)
        ≤ (Jval * Ival ^ (p - 1)) * Ival ^ (1 - p) := hmul
      _ = Jval * (Ival ^ (p - 1) * Ival ^ (1 - p)) := by ring
      _ = Jval := by rw [hI_cancel, mul_one]
  have hH'' := rammahaFunctionalDeriv2_lower_bound hp hT hσ hσ₀σ hε hv hf_cont hg_cont
    hf hg hf_nn hg_nn ht_ge ht_T
  have hstep := mul_le_mul_of_nonneg_left hJ_ge (by positivity : 0 ≤ 1 / (2 * t))
  rw [rammaha_odi_const_eq hp hσ₁_pos ht_pos] at hstep
  exact hstep.trans hH''

end HolderAndODI

/-! ### 4. Main Space-Derivative Blow-Up Theorem -/

section MainTheorem

private lemma integral_vanish_left_nonneg_of_continuous {φ : ℝ → ℝ} {a y : ℝ}
    (hcont : Continuous φ) (hnn : ∀ z : ℝ, 0 ≤ φ z)
    (hvanish : ∀ z : ℝ, z < a → φ z = 0) :
    0 ≤ ∫ z in a..y, φ z := by
  rcases le_or_gt y a with hy | hy
  · have hzero_at : φ a = 0 := by
      have hev : φ =ᶠ[𝓝[<] a] 0 := eventually_nhdsWithin_of_forall hvanish
      exact tendsto_nhds_unique ((hcont.continuousAt (x := a)).tendsto.mono_left
        nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hev.symm)
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hy]
    refine neg_nonneg.mpr (MeasureTheory.setIntegral_nonpos measurableSet_Ioc fun z hz ↦ ?_)
    rcases eq_or_lt_of_le hz.2 with rfl | hlt
    · exact le_of_eq hzero_at
    · exact le_of_eq (hvanish z hlt)
  · exact intervalIntegral.integral_nonneg hy.le fun z _ ↦ hnn z

private lemma shifted_integral_pos {σ : ℝ} (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hcont : Continuous φ) (hsupp : tsupport φ ⊆ Metric.closedBall 0 σ)
    (hnn : ∀ x : ℝ, 0 ≤ φ x) (hne : φ ≠ 0) :
    0 < ∫ y in (-5 * σ)..(-3 * σ), φ (y + 4 * σ) := by
  have hex : ∃ x₀ : ℝ, φ x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨x₀, hx₀⟩ := hex
  have hcb : |x₀| ≤ σ := by
    have hmem := hsupp (subset_tsupport φ hx₀)
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
  have hmem : x₀ - 4 * σ ∈ Set.Icc (-5 * σ) (-3 * σ) := by
    rw [abs_le] at hcb
    exact ⟨by linarith [hcb.1], by linarith [hcb.2]⟩
  exact intervalIntegral.integral_pos (by linarith)
    (hcont.comp (continuous_id.add continuous_const)).continuousOn
    (fun y _ ↦ hnn _) ⟨x₀ - 4 * σ, hmem, by simpa [sub_add_cancel] using (hnn x₀).lt_of_ne' hx₀⟩

private lemma integral_ge_of_hasDerivWithinAt {F F' : ℝ → ℝ} {a b T c : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b < T)
    (hF_cont : ContinuousOn F (Set.Ico 0 T)) (hF'_cont : ContinuousOn F' (Set.Ico 0 T))
    (hderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt F (F' t) (Set.Ico 0 T) t)
    (hFa : 0 ≤ F a) (hF'_ge : ∀ s ∈ Set.Icc a b, c ≤ F' s) :
    c * (b - a) ≤ F b := by
  have hsub : Set.Icc a b ⊆ Set.Ico 0 T := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans_lt hbT⟩
  have hftc : ∫ s in a..b, F' s = F b - F a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hF_cont.mono hsub)
      (fun x hx ↦ ?_) ((hF'_cont.mono hsub).intervalIntegrable_of_Icc hab)
    have hx_in : x ∈ Set.Ioo 0 T := ⟨ha.trans_lt hx.1, hx.2.trans hbT⟩
    exact (hderiv x (Set.Ioo_subset_Ico_self hx_in)).hasDerivAt (Ico_mem_nhds hx_in.1 hx_in.2)
  have hconst : ∫ _ in a..b, c = c * (b - a) := by simp [mul_comm]
  have hmono : ∫ _ in a..b, c ≤ ∫ s in a..b, F' s :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const
      ((hF'_cont.mono hsub).intervalIntegrable_of_Icc hab) hF'_ge
  linarith

private lemma rammahaDuhamelTerm_nonneg {w : ℝ → ℝ → ℝ} {σ σ₀ t : ℝ}
    (ht : 0 ≤ t) (hσ₀σ : σ₀ ≤ σ) (hw : ∀ s y : ℝ, 0 ≤ w s y) :
    0 ≤ rammahaDuhamelTerm w σ σ₀ t := by
  rw [rammahaDuhamelTerm_def]
  refine intervalIntegral.integral_nonneg (by linarith [hσ₀σ]) fun _ _ ↦ ?_
  refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
  exact intervalIntegral.integral_nonneg (by linarith [hs.2]) fun _ _ ↦ hw _ _

private lemma rammaha_g_double_integral_lower {g₁ : ℝ → ℝ} {σ' σ₀ s : ℝ}
    (hσ₀σ : σ₀ < σ') (hs_lo : (σ' - σ₀) / 4 ≤ s)
    (hg₁_cont : Continuous g₁) (hg₁_nn : ∀ y : ℝ, 0 ≤ g₁ y)
    (hg₁_left : ∀ z : ℝ, z < -σ' → g₁ z = 0) :
    (((σ' - σ₀) / 2) ^ 2 / 2) * ∫ z in (-σ')..(-(σ' + σ₀) / 2), g₁ z ≤
      ∫ x in (-s - σ')..(-s - σ₀), ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z := by
  let σ₁ : ℝ := (σ' - σ₀) / 2
  let mid : ℝ := -(σ' + σ₀) / 2
  have hs0 : 0 ≤ s := le_trans (by linarith [hσ₀σ]) hs_lo
  have hG_prim_cont : Continuous fun y : ℝ ↦ ∫ z in (-σ')..y, g₁ z :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg₁_cont.intervalIntegrable a b) (-σ')
  have hint_g := continuous_intervalIntegral_shift s hG_prim_cont
  have hinner_ge : ∀ x ∈ Set.Icc (-s - σ') (-s - σ₀),
      0 ≤ ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z := fun x _ ↦
    intervalIntegral.integral_nonneg (by linarith [hs0]) fun y _ ↦
      integral_vanish_left_nonneg_of_continuous hg₁_cont hg₁_nn hg₁_left
  have hsplit_x : ∫ x in (-s - σ')..(-s - σ₀),
      ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z =
      (∫ x in (-s - σ')..(-s + mid), ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z) +
        ∫ x in (-s + mid)..(-s - σ₀), ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_g.intervalIntegrable (-s - σ') (-s + mid))
      (hint_g.intervalIntegrable (-s + mid) (-s - σ₀))).symm
  have hleft_x : 0 ≤ ∫ x in (-s - σ')..(-s + mid),
      ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z :=
    intervalIntegral.integral_nonneg (by dsimp [mid]; linarith [hσ₀σ]) fun x hx ↦
      hinner_ge x ⟨hx.1, hx.2.trans (by dsimp [mid]; linarith [hσ₀σ])⟩
  have hright_x : (σ₁ ^ 2 / 2) * ∫ z in (-σ')..mid, g₁ z ≤
      ∫ x in (-s + mid)..(-s - σ₀), ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z := by
    have hsub_x : ∀ x ∈ Set.Icc (-s + mid) (-s - σ₀),
        (x + s - mid) * ∫ z in (-σ')..mid, g₁ z ≤
          ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z := by
      intro x hx
      have hx_lo : x - s ≤ mid := by dsimp [mid] at ⊢; linarith [hx.2, hs_lo]
      have hx_hi : mid ≤ x + s := by linarith [hx.1]
      have h1 : ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z =
          (∫ y in (x - s)..mid, ∫ z in (-σ')..y, g₁ z) +
            ∫ y in mid..(x + s), ∫ z in (-σ')..y, g₁ z :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hG_prim_cont.intervalIntegrable (x - s) mid)
          (hG_prim_cont.intervalIntegrable mid (x + s))).symm
      have h_lo_nn : 0 ≤ ∫ y in (x - s)..mid, ∫ z in (-σ')..y, g₁ z :=
        intervalIntegral.integral_nonneg hx_lo fun y _ ↦
          integral_vanish_left_nonneg_of_continuous hg₁_cont hg₁_nn hg₁_left
      have h_hi_ge : (x + s - mid) * ∫ z in (-σ')..mid, g₁ z ≤
          ∫ y in mid..(x + s), ∫ z in (-σ')..y, g₁ z := by
        have hconst_y : ∫ _ in mid..(x + s), ∫ z in (-σ')..mid, g₁ z =
            (x + s - mid) * ∫ z in (-σ')..mid, g₁ z := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hconst_y]
        refine intervalIntegral.integral_mono_on hx_hi intervalIntegrable_const
          (hG_prim_cont.intervalIntegrable mid (x + s)) fun y hy ↦ ?_
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg₁_cont.intervalIntegrable (-σ') mid) (hg₁_cont.intervalIntegrable mid y)]
        linarith [intervalIntegral.integral_nonneg (μ := volume) hy.1 fun z _ ↦ hg₁_nn z]
      linarith
    have hlin_int : ∫ x in (-s + mid)..(-s - σ₀), (x + s - mid) * ∫ z in (-σ')..mid, g₁ z =
        (σ₁ ^ 2 / 2) * ∫ z in (-σ')..mid, g₁ z := by
      rw [intervalIntegral.integral_mul_const]
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun w : ℝ ↦ w) (s - mid) (a := -s + mid) (b := -s - σ₀)
      simp only [show -s + mid + (s - mid) = 0 by ring,
        show -s - σ₀ + (s - mid) = σ₁ by dsimp [σ₁, mid]; ring,
        integral_id, zero_pow two_ne_zero, sub_zero] at hcomp
      have hlin_eq : ∫ x in (-s + mid)..(-s - σ₀), (x + s - mid) = σ₁ ^ 2 / 2 := by
        rw [show (fun x ↦ x + s - mid) = fun x ↦ x + (s - mid) from funext fun x ↦ by ring]
        exact hcomp
      rw [hlin_eq]
    rw [← hlin_int]
    have hlin_cont : ContinuousOn (fun x ↦ (x + s - mid) * ∫ z in (-σ')..mid, g₁ z)
        (Set.Icc (-s + mid) (-s - σ₀)) :=
      (((Continuous.continuousOn (by fun_prop) : ContinuousOn (fun x : ℝ ↦ x + s - mid) _) ).mul
        continuousOn_const)
    refine intervalIntegral.integral_mono_on (by dsimp [mid]; linarith [hσ₀σ])
      (hlin_cont.intervalIntegrable_of_Icc (by dsimp [mid]; linarith [hσ₀σ]))
      (hint_g.continuousOn.intervalIntegrable_of_Icc (by dsimp [mid]; linarith [hσ₀σ]))
      hsub_x
  dsimp [σ₁, mid] at hright_x; linarith

private lemma rammahaFunctional_base_of_g {p T σ' σ₀ ε t : ℝ} {v₁ : ℝ → ℝ → ℝ}
    {f₁ g₁ : ℝ → ℝ} (hp : 1 < p) (hT_pos : 0 < T) (hσ' : 0 ≤ σ') (hσ₀σ : σ₀ < σ')
    (hε_pos : 0 < ε)
    (hv₁ : IsSpaceDerivWaveSolOn p p T v₁ (fun x ↦ ε * f₁ x) (fun x ↦ ε * g₁ x))
    (hf₁_cont : Continuous f₁) (hg₁_cont : Continuous g₁)
    (hf₁_vanish : ∀ y : ℝ, σ' < |y| → f₁ y = 0)
    (hg₁_vanish : ∀ y : ℝ, σ' < |y| → g₁ y = 0)
    (hf₁_nn : ∀ y : ℝ, 0 ≤ f₁ y) (hg₁_nn : ∀ y : ℝ, 0 ≤ g₁ y)
    (ht : t ∈ Set.Ico ((σ' - σ₀) / 2) T) :
    (((σ' - σ₀) / 2) ^ 2 / 4 * ∫ z in (-σ')..(-(σ' + σ₀) / 2), g₁ z) / 4 * ε / 2 * t ^ 2 ≤
      rammahaFunctional v₁ σ' σ₀ t := by
  let σ₁ : ℝ := (σ' - σ₀) / 2
  let mid : ℝ := -(σ' + σ₀) / 2
  let Cg : ℝ := (σ₁ ^ 2 / 4) * ∫ z in (-σ')..mid, g₁ z
  let H := rammahaFunctional v₁ σ' σ₀
  let H' := rammahaFunctionalDeriv v₁ σ' σ₀
  let H'' := rammahaFunctionalDeriv2 v₁ σ' σ₀
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hσ₁_pos : 0 < σ₁ := div_pos (sub_pos.mpr hσ₀σ) two_pos
  have hf₀ : ∀ y : ℝ, σ' < |y| → ε * f₁ y = 0 := fun y hy ↦ by rw [hf₁_vanish y hy, mul_zero]
  have hg₀ : ∀ y : ℝ, σ' < |y| → ε * g₁ y = 0 := fun y hy ↦ by rw [hg₁_vanish y hy, mul_zero]
  have hf₁_left : ∀ z : ℝ, z < -σ' → f₁ z = 0 := fun z hz ↦
    hf₁_vanish z (by rw [abs_of_neg (by linarith)]; linarith)
  have hg₁_left : ∀ z : ℝ, z < -σ' → g₁ z = 0 := fun z hz ↦
    hg₁_vanish z (by rw [abs_of_neg (by linarith)]; linarith)
  have hu0_nn : ∀ y : ℝ, 0 ≤ ∫ z in (-σ')..y, ε * f₁ z := fun y ↦
    integral_vanish_left_nonneg_of_continuous (continuous_const.mul hf₁_cont)
      (fun z ↦ mul_nonneg hε_pos.le (hf₁_nn z)) (fun z hz ↦ by rw [hf₁_left z hz, mul_zero])
  obtain ⟨hH_cont, hH'_cont, hH''_cont, hH_deriv, hH'_deriv⟩ :=
    rammahaFunctional_calculus hp hp_pos.le hσ' hσ₀σ.le hv₁ hf₀ hg₀
  have hH_nn : ∀ s ∈ Set.Ico 0 T, 0 ≤ H s := fun _ hs ↦
    rammahaFunctional_nonneg hp hT_pos hσ' hσ₀σ.le hε_pos.le hv₁ hf₁_vanish hg₁_vanish
      hf₁_nn hg₁_nn hs
  have hH''_nn : ∀ s ∈ Set.Ico 0 T, 0 ≤ H'' s := fun _ hs ↦
    rammahaFunctionalDeriv2_nonneg hp hT_pos hσ' hσ₀σ.le hε_pos.le hv₁ hf₁_vanish hg₁_vanish
      hf₁_nn hg₁_nn hs
  have ht_ge : σ₁ ≤ t := ht.1
  have hhalf_lt : σ₁ / 2 < t := by linarith [ht_ge, hσ₁_pos]
  have hhalf_T : σ₁ / 2 < T := hhalf_lt.trans ht.2
  have hH'_half_nn : 0 ≤ H' (σ₁ / 2) := by
    have hle := integral_ge_of_hasDerivWithinAt le_rfl (div_nonneg hσ₁_pos.le two_pos.le)
      hhalf_T hH'_cont hH''_cont hH'_deriv (by simp)
      fun s hs ↦ hH''_nn s ⟨hs.1, hs.2.trans_lt hhalf_T⟩
    linarith
  have hH_half_nn : 0 ≤ H (σ₁ / 2) := hH_nn (σ₁ / 2) ⟨by positivity, hhalf_T⟩
  have hG_prim_cont : Continuous fun y : ℝ ↦ ∫ z in (-σ')..y, g₁ z :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg₁_cont.intervalIntegrable a b) (-σ')
  have hH''_ge : ∀ s ∈ Set.Icc (σ₁ / 2) t, Cg * ε ≤ H'' s := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans (by positivity) hs.1
    have hsT : s ∈ Set.Ico 0 T := ⟨hs0, hs.2.trans_lt ht.2⟩
    have hdec := rammahaFunctionalDeriv2_eq_dAlembert_add_rammahaDuhamel hp hT_pos hσ'
      hσ₀σ.le hv₁ hf₁_cont hg₁_cont hf₁_vanish hg₁_vanish hsT
    have hduh_nn : 0 ≤ rammahaDuhamelTerm (fun τ y ↦ |deriv (fun z ↦ v₁ z τ) y| ^ p)
        σ' σ₀ s :=
      rammahaDuhamelTerm_nonneg hs0 hσ₀σ.le fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hint_g := continuous_intervalIntegral_shift s hG_prim_cont
    have hd_ge : (ε / 2) * ∫ x in (-s - σ')..(-s - σ₀),
        ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z ≤
        ∫ x in (-s - σ')..(-s - σ₀),
          TauCeti.PDE.dAlembert (fun y ↦ ∫ z in (-σ')..y, ε * f₁ z)
            (fun y ↦ ∫ z in (-σ')..y, ε * g₁ z) s x := by
      have hpull : (ε / 2) * ∫ x in (-s - σ')..(-s - σ₀),
          ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z =
          ∫ x in (-s - σ')..(-s - σ₀),
            (1 / 2 : ℝ) * ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, ε * g₁ z := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hinner : ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, ε * g₁ z =
            ε * ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun y _ ↦ intervalIntegral.integral_const_mul ε g₁
        rw [hinner]; ring
      have hlhs_cont : Continuous fun x ↦
          (1 / 2 : ℝ) * ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, ε * g₁ z := by
        have h_eq : (fun x ↦ (1 / 2 : ℝ) *
              ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, ε * g₁ z) =
            fun x ↦ (1 / 2 : ℝ) * (ε * ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z) := by
          ext x; congr 1
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun y _ ↦ intervalIntegral.integral_const_mul ε g₁
        rw [h_eq]; exact continuous_const.mul (continuous_const.mul hint_g)
      rw [hpull]
      have hdA_int : IntervalIntegrable (fun x ↦
          TauCeti.PDE.dAlembert (fun y ↦ ∫ z in (-σ')..y, ε * f₁ z)
            (fun y ↦ ∫ z in (-σ')..y, ε * g₁ z) s x) volume (-s - σ') (-s - σ₀) :=
        (continuous_dAlembert_antideriv hf₁_cont hg₁_cont).intervalIntegrable _ _
      refine intervalIntegral.integral_mono_on (by linarith [hσ₀σ])
        (hlhs_cont.continuousOn.intervalIntegrable_of_Icc (by linarith [hσ₀σ])) hdA_int fun x _ ↦ ?_
      simp only [TauCeti.PDE.dAlembert_def, smul_eq_mul]
      linarith [hu0_nn (x + s), hu0_nn (x - s)]
    have hs_lo : (σ' - σ₀) / 4 ≤ s := by have hs1 : σ₁ / 2 ≤ s := hs.1; dsimp [σ₁] at hs1; linarith
    have hdbl := rammaha_g_double_integral_lower (g₁ := g₁) (s := s) hσ₀σ hs_lo
      hg₁_cont hg₁_nn hg₁_left
    have hcalc : Cg * ε ≤ (ε / 2) * ∫ x in (-s - σ')..(-s - σ₀),
        ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, g₁ z := by
      dsimp [Cg, σ₁, mid]; nlinarith [hε_pos.le, hdbl]
    linarith [hdec, hduh_nn, hd_ge, hcalc]
  have hH'_ge : ∀ τ ∈ Set.Icc (σ₁ / 2) t, Cg * ε * (τ - σ₁ / 2) ≤ H' τ := fun τ hτ ↦
    integral_ge_of_hasDerivWithinAt (by positivity) hτ.1 (hτ.2.trans_lt ht.2)
      hH'_cont hH''_cont hH'_deriv hH'_half_nn fun s hs ↦ hH''_ge s ⟨hs.1, hs.2.trans hτ.2⟩
  have hconst_τ : ∫ τ in (σ₁ / 2)..t, Cg * ε * (τ - σ₁ / 2) = (Cg * ε / 2) * (t - σ₁ / 2) ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun w : ℝ ↦ w) (σ₁ / 2) (a := σ₁ / 2) (b := t)
    simp only [sub_self, integral_id] at hcomp; rw [hcomp]; ring
  have hH_ge_half : (Cg * ε / 2) * (t - σ₁ / 2) ^ 2 ≤ H t := by
    have hsub_half : Set.Icc (σ₁ / 2) t ⊆ Set.Ico 0 T := fun s hs ↦
      ⟨(by positivity : 0 ≤ σ₁ / 2).trans hs.1, hs.2.trans_lt ht.2⟩
    have hftc : ∫ τ in (σ₁ / 2)..t, H' τ = H t - H (σ₁ / 2) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hhalf_lt.le (hH_cont.mono hsub_half)
        (fun τ hτ ↦ (hH_deriv τ ⟨(by positivity : 0 ≤ σ₁ / 2).trans hτ.1.le,
          hτ.2.trans ht.2⟩).hasDerivAt (Ico_mem_nhds
          ((by positivity : 0 ≤ σ₁ / 2).trans_lt hτ.1) (hτ.2.trans ht.2)))
        ((hH'_cont.mono hsub_half).intervalIntegrable_of_Icc hhalf_lt.le)
    have hle : ∫ τ in (σ₁ / 2)..t, Cg * ε * (τ - σ₁ / 2) ≤ ∫ τ in (σ₁ / 2)..t, H' τ :=
      intervalIntegral.integral_mono_on hhalf_lt.le
        ((continuous_const.mul (continuous_id.sub continuous_const) :
          Continuous fun w : ℝ ↦ Cg * ε * (w - σ₁ / 2)).intervalIntegrable (σ₁ / 2) t)
        ((hH'_cont.mono hsub_half).intervalIntegrable_of_Icc hhalf_lt.le) hH'_ge
    linarith [hconst_τ, hftc, hH_half_nn]
  have ht_pos : 0 < t := hσ₁_pos.trans_le ht_ge
  have hsq_ge : t ^ 2 / 4 ≤ (t - σ₁ / 2) ^ 2 := by
    have h1 : t / 2 ≤ t - σ₁ / 2 := by linarith [ht_ge]
    have h2 : (t / 2) ^ 2 ≤ (t - σ₁ / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  have hCg_nn : 0 ≤ Cg := by
    dsimp [Cg]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
      (by dsimp [mid]; linarith [hσ₀σ]) fun _ _ ↦ hg₁_nn _)
  dsimp [Cg, σ₁, mid, H] at hH_ge_half hCg_nn ⊢
  calc (((σ' - σ₀) / 2) ^ 2 / 4 * ∫ z in (-σ')..(-(σ' + σ₀) / 2), g₁ z) / 4 * ε / 2 * t ^ 2
      = (((σ' - σ₀) / 2) ^ 2 / 4 * ∫ z in (-σ')..(-(σ' + σ₀) / 2), g₁ z) * ε / 2 * (t ^ 2 / 4) := by
          ring
    _ ≤ (((σ' - σ₀) / 2) ^ 2 / 4 * ∫ z in (-σ')..(-(σ' + σ₀) / 2), g₁ z) * ε / 2 *
          (t - (σ' - σ₀) / 2 / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_ge (by positivity)
    _ ≤ rammahaFunctional v₁ σ' σ₀ t := hH_ge_half

private lemma rammahaFunctional_base_of_f {p T σ' σ₀ ε t : ℝ} {v₁ : ℝ → ℝ → ℝ}
    {f₁ g₁ : ℝ → ℝ} (hp : 1 < p) (hT_pos : 0 < T) (hσ' : 0 ≤ σ') (hσ₀σ : σ₀ < σ')
    (hε_pos : 0 < ε)
    (hv₁ : IsSpaceDerivWaveSolOn p p T v₁ (fun x ↦ ε * f₁ x) (fun x ↦ ε * g₁ x))
    (hf₁_cont : Continuous f₁) (hg₁_cont : Continuous g₁)
    (hf₁_vanish : ∀ y : ℝ, σ' < |y| → f₁ y = 0)
    (hg₁_vanish : ∀ y : ℝ, σ' < |y| → g₁ y = 0)
    (hf₁_nn : ∀ y : ℝ, 0 ≤ f₁ y) (hg₁_nn : ∀ y : ℝ, 0 ≤ g₁ y)
    (ht : t ∈ Set.Ico ((σ' - σ₀) / 2) T) :
    ((σ' - σ₀) / 4 * ∫ z in (-σ')..(-(σ' + σ₀) / 2), f₁ z) * ε / 2 * t ^ 2 ≤
      rammahaFunctional v₁ σ' σ₀ t := by
  let σ₁ : ℝ := (σ' - σ₀) / 2
  let mid : ℝ := -(σ' + σ₀) / 2
  let Cf : ℝ := ((σ' - σ₀) / 4) * ∫ z in (-σ')..mid, f₁ z
  let H := rammahaFunctional v₁ σ' σ₀
  let H' := rammahaFunctionalDeriv v₁ σ' σ₀
  let H'' := rammahaFunctionalDeriv2 v₁ σ' σ₀
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have ht_pos : 0 < t := (div_pos (sub_pos.mpr hσ₀σ) two_pos).trans_le ht.1
  have hf₀ : ∀ y : ℝ, σ' < |y| → ε * f₁ y = 0 := fun y hy ↦ by rw [hf₁_vanish y hy, mul_zero]
  have hg₀ : ∀ y : ℝ, σ' < |y| → ε * g₁ y = 0 := fun y hy ↦ by rw [hg₁_vanish y hy, mul_zero]
  have hf₁_left : ∀ z : ℝ, z < -σ' → f₁ z = 0 := fun z hz ↦
    hf₁_vanish z (by rw [abs_of_neg (by linarith)]; linarith)
  have hg₁_left : ∀ z : ℝ, z < -σ' → g₁ z = 0 := fun z hz ↦
    hg₁_vanish z (by rw [abs_of_neg (by linarith)]; linarith)
  have hu0_nn : ∀ y : ℝ, 0 ≤ ∫ z in (-σ')..y, ε * f₁ z := fun y ↦
    integral_vanish_left_nonneg_of_continuous (continuous_const.mul hf₁_cont)
      (fun z ↦ mul_nonneg hε_pos.le (hf₁_nn z)) (fun z hz ↦ by rw [hf₁_left z hz, mul_zero])
  have hu1_nn : ∀ y : ℝ, 0 ≤ ∫ z in (-σ')..y, ε * g₁ z := fun y ↦
    integral_vanish_left_nonneg_of_continuous (continuous_const.mul hg₁_cont)
      (fun z ↦ mul_nonneg hε_pos.le (hg₁_nn z)) (fun z hz ↦ by rw [hg₁_left z hz, mul_zero])
  have hu0_cont : Continuous fun y : ℝ ↦ ∫ z in (-σ')..y, ε * f₁ z :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_const.mul hf₁_cont).intervalIntegrable a b) (-σ')
  obtain ⟨hH_cont, hH'_cont, hH''_cont, hH_deriv, hH'_deriv⟩ :=
    rammahaFunctional_calculus hp hp_pos.le hσ' hσ₀σ.le hv₁ hf₀ hg₀
  have hH''_ge : ∀ s ∈ Set.Icc (0 : ℝ) t, Cf * ε ≤ H'' s := by
    intro s hs
    have hsT : s ∈ Set.Ico 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hdec := rammahaFunctionalDeriv2_eq_dAlembert_add_rammahaDuhamel hp hT_pos hσ'
      hσ₀σ.le hv₁ hf₁_cont hg₁_cont hf₁_vanish hg₁_vanish hsT
    have hduh_nn : 0 ≤ rammahaDuhamelTerm (fun τ y ↦ |deriv (fun z ↦ v₁ z τ) y| ^ p)
        σ' σ₀ s :=
      rammahaDuhamelTerm_nonneg hs.1 hσ₀σ.le fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hd_ge : (1 / 2 : ℝ) * ∫ x in (-s - σ')..(-s - σ₀), ∫ z in (-σ')..(x + s), ε * f₁ z ≤
        ∫ x in (-s - σ')..(-s - σ₀),
          TauCeti.PDE.dAlembert (fun y ↦ ∫ z in (-σ')..y, ε * f₁ z)
            (fun y ↦ ∫ z in (-σ')..y, ε * g₁ z) s x := by
      rw [← intervalIntegral.integral_const_mul]
      have h_lhs_cont : ContinuousOn (fun x ↦ (1 / 2 : ℝ) * ∫ z in (-σ')..(x + s), ε * f₁ z)
          (Set.Icc (-s - σ') (-s - σ₀)) :=
        (continuous_const.mul (hu0_cont.comp (continuous_id.add continuous_const))).continuousOn
      have hdA_int : IntervalIntegrable (fun x ↦
          TauCeti.PDE.dAlembert (fun y ↦ ∫ z in (-σ')..y, ε * f₁ z)
            (fun y ↦ ∫ z in (-σ')..y, ε * g₁ z) s x) volume (-s - σ') (-s - σ₀) :=
        (continuous_dAlembert_antideriv hf₁_cont hg₁_cont).intervalIntegrable _ _
      refine intervalIntegral.integral_mono_on (by linarith [hσ₀σ])
        (h_lhs_cont.intervalIntegrable_of_Icc (by linarith [hσ₀σ])) hdA_int fun x _ ↦ ?_
      simp only [TauCeti.PDE.dAlembert_def, smul_eq_mul]
      have hg_int_nn : 0 ≤ ∫ y in (x - s)..(x + s), ∫ z in (-σ')..y, ε * g₁ z :=
        intervalIntegral.integral_nonneg (by linarith [hs.1]) fun y _ ↦ hu1_nn y
      linarith [hu0_nn (x - s), hg_int_nn]
    have hshift : ∫ x in (-s - σ')..(-s - σ₀), ∫ z in (-σ')..(x + s), ε * f₁ z =
        ε * ∫ y in (-σ')..(-σ₀), ∫ z in (-σ')..y, f₁ z := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun y ↦ ∫ z in (-σ')..y, ε * f₁ z) s (a := -s - σ') (b := -s - σ₀)
      simp only [show -s - σ' + s = -σ' by ring, show -s - σ₀ + s = -σ₀ by ring] at hcomp
      rw [hcomp, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ intervalIntegral.integral_const_mul ε f₁
    have hF_prim_cont : Continuous fun y : ℝ ↦ ∫ z in (-σ')..y, f₁ z :=
      intervalIntegral.continuous_primitive (fun a b ↦ hf₁_cont.intervalIntegrable a b) (-σ')
    have hsplit_y : ∫ y in (-σ')..(-σ₀), ∫ z in (-σ')..y, f₁ z =
        (∫ y in (-σ')..mid, ∫ z in (-σ')..y, f₁ z) +
          ∫ y in mid..(-σ₀), ∫ z in (-σ')..y, f₁ z :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hF_prim_cont.intervalIntegrable (-σ') mid)
        (hF_prim_cont.intervalIntegrable mid (-σ₀))).symm
    have hleft_nn : 0 ≤ ∫ y in (-σ')..mid, ∫ z in (-σ')..y, f₁ z :=
      intervalIntegral.integral_nonneg (by dsimp [mid]; linarith [hσ₀σ]) fun y _ ↦
        integral_vanish_left_nonneg_of_continuous hf₁_cont hf₁_nn hf₁_left
    have hright_ge : ((σ' - σ₀) / 2) * ∫ z in (-σ')..mid, f₁ z ≤
        ∫ y in mid..(-σ₀), ∫ z in (-σ')..y, f₁ z := by
      have hconst_int : ∫ _ in mid..(-σ₀), ∫ z in (-σ')..mid, f₁ z =
          ((σ' - σ₀) / 2) * ∫ z in (-σ')..mid, f₁ z := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show -σ₀ - mid = (σ' - σ₀) / 2 by dsimp [mid]; ring]
      rw [← hconst_int]
      refine intervalIntegral.integral_mono_on (by dsimp [mid]; linarith [hσ₀σ])
        intervalIntegrable_const (hF_prim_cont.intervalIntegrable mid (-σ₀)) fun y hy ↦ ?_
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf₁_cont.intervalIntegrable (-σ') mid) (hf₁_cont.intervalIntegrable mid y)]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hy.1 fun z _ ↦ hf₁_nn z]
    have hcalc : Cf * ε ≤ (1 / 2 : ℝ) * (ε * ∫ y in (-σ')..(-σ₀), ∫ z in (-σ')..y, f₁ z) := by
      dsimp [Cf]; nlinarith [hε_pos.le, hsplit_y, hleft_nn, hright_ge]
    linarith [hdec, hduh_nn, hd_ge, hshift, hcalc]
  have hH'_ge : ∀ τ ∈ Set.Icc (0 : ℝ) t, Cf * ε * τ ≤ H' τ := fun τ hτ ↦ by
    have hle := integral_ge_of_hasDerivWithinAt le_rfl hτ.1 (hτ.2.trans_lt ht.2)
      hH'_cont hH''_cont hH'_deriv (by simp) fun s hs ↦ hH''_ge s ⟨hs.1, hs.2.trans hτ.2⟩
    linarith
  have hconst_τ : ∫ τ in (0 : ℝ)..t, Cf * ε * τ = (Cf * ε / 2) * t ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hsub_0t : Set.Icc (0 : ℝ) t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hH_ge_int : ∫ τ in (0 : ℝ)..t, Cf * ε * τ ≤ ∫ τ in (0 : ℝ)..t, H' τ :=
    intervalIntegral.integral_mono_on ht_pos.le
      ((continuous_const.mul continuous_id).intervalIntegrable 0 t)
      ((hH'_cont.mono hsub_0t).intervalIntegrable_of_Icc ht_pos.le) hH'_ge
  have hftc_H : ∫ τ in (0 : ℝ)..t, H' τ = H t := by
    simpa [H] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
      (hH_cont.mono hsub_0t)
      (fun τ hτ ↦ (hH_deriv τ ⟨hτ.1.le, hτ.2.trans ht.2⟩).hasDerivAt
        (Ico_mem_nhds hτ.1 (hτ.2.trans ht.2)))
      ((hH'_cont.mono hsub_0t).intervalIntegrable_of_Icc ht_pos.le)
  dsimp [Cf, mid, H] at hconst_τ hH_ge_int hftc_H; linarith

private lemma not_exists_spaceDerivWaveSolOn_of_p
    {p σ : ℝ} (hp : 1 < p) (hσ : 1 ≤ σ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Metric.closedBall 0 σ)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 σ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hpos : f ≠ 0 ∨ g ≠ 0) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ T : ℝ, C * ε ^ (-(p - 1)) < T →
      ¬ ∃ v : ℝ → ℝ → ℝ, IsSpaceDerivWaveSolOn p p T v (fun x ↦ ε * f x) (fun x ↦ ε * g x) := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hσ_pos : 0 < σ := by linarith
  let f₁ : ℝ → ℝ := fun x ↦ f (x + 4 * σ)
  let g₁ : ℝ → ℝ := fun x ↦ g (x + 4 * σ)
  let σ' : ℝ := 5 * σ
  let σ₀ : ℝ := σ
  let σ₁ : ℝ := (σ' - σ₀) / 2
  have hσ' : 0 ≤ σ' := by dsimp [σ']; linarith
  have hσ₀σ : σ₀ < σ' := by dsimp [σ₀, σ']; linarith
  have hσ₁_pos : 0 < σ₁ := div_pos (sub_pos.mpr hσ₀σ) two_pos
  have hf_vanish : ∀ y : ℝ, σ < |y| → f y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy.not_ge (by
      have := hf_supp h; rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this)
  have hg_vanish : ∀ y : ℝ, σ < |y| → g y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy.not_ge (by
      have := hg_supp h; rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this)
  have hf₁_vanish : ∀ y : ℝ, σ' < |y| → f₁ y = 0 := fun y hy ↦
    hf_vanish (y + 4 * σ) (by
      have htri : |y| ≤ |y + 4 * σ| + 4 * σ := by
        simpa [abs_of_pos hσ_pos] using abs_add_le (y + 4 * σ) (-(4 * σ))
      dsimp [σ'] at hy; linarith)
  have hg₁_vanish : ∀ y : ℝ, σ' < |y| → g₁ y = 0 := fun y hy ↦
    hg_vanish (y + 4 * σ) (by
      have htri : |y| ≤ |y + 4 * σ| + 4 * σ := by
        simpa [abs_of_pos hσ_pos] using abs_add_le (y + 4 * σ) (-(4 * σ))
      dsimp [σ'] at hy; linarith)
  have hf₁_cont : Continuous f₁ := hf.continuous.comp (continuous_id.add continuous_const)
  have hg₁_cont : Continuous g₁ := hg.continuous.comp (continuous_id.add continuous_const)
  have hf₁_nn : ∀ y : ℝ, 0 ≤ f₁ y := fun y ↦ hf_nn _
  have hg₁_nn : ∀ y : ℝ, 0 ≤ g₁ y := fun y ↦ hg_nn _
  let mid : ℝ := -(σ' + σ₀) / 2
  have hmid_eq : mid = -3 * σ := by dsimp [mid, σ', σ₀]; ring
  let Cf : ℝ := ((σ' - σ₀) / 4) * ∫ z in (-σ')..mid, f₁ z
  let Cg : ℝ := (σ₁ ^ 2 / 4) * ∫ z in (-σ')..mid, g₁ z
  let K : ℝ := if f = 0 then Cg / 4 else Cf
  have hK_pos : 0 < K := by
    dsimp [K]
    split_ifs with hf_zero
    · have hg_ne : g ≠ 0 := hpos.resolve_left (not_not.mpr hf_zero)
      have hint := shifted_integral_pos hσ_pos hg.continuous hg_supp hg_nn hg_ne
      have heq : ∫ z in (-σ')..mid, g₁ z = ∫ y in (-5 * σ)..(-3 * σ), g (y + 4 * σ) := by
        rw [show -σ' = -5 * σ by dsimp [σ']; ring, hmid_eq]
      change 0 < (σ₁ ^ 2 / 4 * ∫ z in (-σ')..mid, g₁ z) / 4
      rw [heq]
      exact div_pos (mul_pos (div_pos (sq_pos_of_pos hσ₁_pos) (by norm_num)) hint) (by norm_num)
    · have hint := shifted_integral_pos hσ_pos hf.continuous hf_supp hf_nn hf_zero
      have heq : ∫ z in (-σ')..mid, f₁ z = ∫ y in (-5 * σ)..(-3 * σ), f (y + 4 * σ) := by
        rw [show -σ' = -5 * σ by dsimp [σ']; ring, hmid_eq]
      change 0 < ((σ' - σ₀) / 4) * ∫ z in (-σ')..mid, f₁ z
      rw [heq]
      exact mul_pos (div_pos (sub_pos.mpr hσ₀σ) (by norm_num)) hint
  let D : ℝ := section3D p σ₁
  have hD_pos : 0 < D := section3D_pos hp hσ₁_pos
  let ε₀ : ℝ := (2 ^ (3 * p - 1) / (2 * σ₁)) ^ (1 / (p - 1)) *
    (Real.exp (repairedIterSeries p D) / K)
  let C : ℝ := 2 ^ (3 * p - 1) * (Real.exp (repairedIterSeries p D) / K) ^ (p - 1)
  obtain ⟨hε₀_pos, hC_pos, hblow⟩ := not_exists_blowup_functional_of_le hp hσ₁_pos hD_pos hK_pos
  refine ⟨ε₀, hε₀_pos, C, hC_pos, ?_⟩
  rintro ε ⟨hε_pos, hε_le⟩ T hT ⟨v, hv⟩
  have hT_pos : 0 < T := (mul_pos hC_pos (Real.rpow_pos_of_pos hε_pos _)).trans hT
  let v₁ : ℝ → ℝ → ℝ := fun x t ↦ v (x + 4 * σ) t
  have hv₁ : IsSpaceDerivWaveSolOn p p T v₁ (fun x ↦ ε * f₁ x) (fun x ↦ ε * g₁ x) :=
    hv.shift (4 * σ)
  have hf₀ : ∀ y : ℝ, σ' < |y| → ε * f₁ y = 0 := fun y hy ↦ by rw [hf₁_vanish y hy, mul_zero]
  have hg₀ : ∀ y : ℝ, σ' < |y| → ε * g₁ y = 0 := fun y hy ↦ by rw [hg₁_vanish y hy, mul_zero]
  let H := rammahaFunctional v₁ σ' σ₀
  let H' := rammahaFunctionalDeriv v₁ σ' σ₀
  let H'' := rammahaFunctionalDeriv2 v₁ σ' σ₀
  obtain ⟨hH_cont, hH'_cont, hH''_cont, hH_deriv, hH'_deriv⟩ :=
    rammahaFunctional_calculus hp hp_pos.le hσ' hσ₀σ.le hv₁ hf₀ hg₀
  have hH_nn : ∀ t ∈ Set.Ico 0 T, 0 ≤ H t := fun _ ht ↦
    rammahaFunctional_nonneg hp hT_pos hσ' hσ₀σ.le hε_pos.le hv₁ hf₁_vanish hg₁_vanish
      hf₁_nn hg₁_nn ht
  have hH''_nn : ∀ t ∈ Set.Ico 0 T, 0 ≤ H'' t := fun _ ht ↦
    rammahaFunctionalDeriv2_nonneg hp hT_pos hσ' hσ₀σ.le hε_pos.le hv₁ hf₁_vanish hg₁_vanish
      hf₁_nn hg₁_nn ht
  have hH_odi : ∀ t ∈ Set.Ioo σ₁ T, D * t ^ (1 - 2 * p) * H t ^ p ≤ H'' t := fun t ht ↦
    rammahaFunctional_odi hp hT_pos hσ' hσ₀σ hε_pos.le hv₁ hf₁_cont hg₁_cont
      hf₁_vanish hg₁_vanish hf₁_nn hg₁_nn ht.1.le ht.2
  have hH_base : ∀ t ∈ Set.Ico σ₁ T, (K * ε / 2) * t ^ 2 ≤ H t := by
    intro t ht
    dsimp [K, Cg, Cf, σ₁, mid, H]
    split_ifs
    · exact rammahaFunctional_base_of_g hp hT_pos hσ' hσ₀σ hε_pos hv₁ hf₁_cont hg₁_cont
        hf₁_vanish hg₁_vanish hf₁_nn hg₁_nn ht
    · exact rammahaFunctional_base_of_f hp hT_pos hσ' hσ₀σ hε_pos hv₁ hf₁_cont hg₁_cont
        hf₁_vanish hg₁_vanish hf₁_nn hg₁_nn ht
  exact hblow hε_pos hε_le hT H H' H'' hH_cont hH'_cont hH''_cont hH_deriv hH'_deriv
    (rammahaFunctional_zero_time _ _ _) (rammahaFunctionalDeriv_zero_time _ _ _)
    hH_nn hH''_nn hH_base hH_odi

/-- **Main blow-up theorem for the space-derivative quasilinear wave equation on `[0, T)`**
(`\label{thm:main}`): for any `p > 1`, `A > 0`, `σ ≥ 1`, and nonnegative compactly supported
`(f, g) ∈ C_0^2 × C_0^1` with `f ≠ 0 ∨ g ≠ 0`, there exist `ε₀ > 0` and `C > 0` such that for
all `0 < ε ≤ ε₀` and `T > C ε^{-(p - 1)}`, no classical solution
`IsSpaceDerivWaveSolOn p A T v (ε f) (ε g)` exists. -/
theorem not_exists_spaceDerivWaveSolOn_of_blowup
    {p A σ : ℝ} (hp : 1 < p) (hA : 0 < A) (hσ : 1 ≤ σ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Metric.closedBall 0 σ)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 σ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hpos : f ≠ 0 ∨ g ≠ 0) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ T : ℝ, C * ε ^ (-(p - 1)) < T →
      ¬ ∃ v : ℝ → ℝ → ℝ, IsSpaceDerivWaveSolOn p A T v (fun x ↦ ε * f x) (fun x ↦ ε * g x) := by
  obtain ⟨ε₀', hε₀', C', hC', hblow⟩ :=
    not_exists_spaceDerivWaveSolOn_of_p hp hσ hf hg hf_supp hg_supp hf_nn hg_nn hpos
  let α : ℝ := (A / p) ^ (1 / (p - 1))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos hA (zero_lt_one.trans hp)) _
  refine ⟨ε₀' / α, div_pos hε₀' hα_pos, C' * α ^ (-(p - 1)),
    mul_pos hC' (Real.rpow_pos_of_pos hα_pos _), ?_⟩
  rintro ε ⟨hε_pos, hε_le⟩ T hT ⟨v, hv⟩
  have hαε_mem : α * ε ∈ Set.Ioc 0 ε₀' := by
    refine ⟨mul_pos hα_pos hε_pos, ?_⟩
    calc α * ε ≤ α * (ε₀' / α) := mul_le_mul_of_nonneg_left hε_le hα_pos.le
      _ = ε₀' := mul_div_cancel₀ _ hα_pos.ne'
  have hT' : C' * (α * ε) ^ (-(p - 1)) < T := by
    rwa [Real.mul_rpow hα_pos.le hε_pos.le, ← mul_assoc]
  have hv' : IsSpaceDerivWaveSolOn p p T (fun x t ↦ α * v x t)
      (fun x ↦ (α * ε) * f x) (fun x ↦ (α * ε) * g x) := by
    simpa only [mul_assoc] using hv.scale_eps hp hA
  exact hblow (α * ε) hαε_mem T hT' ⟨fun x t ↦ α * v x t, hv'⟩

/-- **Main blow-up theorem for the space-derivative quasilinear wave equation on `[0, T]`**
(`\label{thm:main}`): for any `p > 1`, `A > 0`, `σ ≥ 1`, and nonnegative compactly supported
`(f, g) ∈ C_0^2 × C_0^1` with `f ≠ 0 ∨ g ≠ 0`, there exist `ε₀ > 0` and `C > 0` such that for
all `0 < ε ≤ ε₀` and `T > C ε^{-(p - 1)}`, no classical solution
`IsSpaceDerivWaveSolOnIcc p A T v (ε f) (ε g)` exists. -/
theorem not_exists_spaceDerivWaveSolOnIcc_of_blowup
    {p A σ : ℝ} (hp : 1 < p) (hA : 0 < A) (hσ : 1 ≤ σ)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Metric.closedBall 0 σ)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 σ)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hpos : f ≠ 0 ∨ g ≠ 0) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∀ T : ℝ, C * ε ^ (-(p - 1)) < T →
      ¬ ∃ v : ℝ → ℝ → ℝ, IsSpaceDerivWaveSolOnIcc p A T v (fun x ↦ ε * f x) (fun x ↦ ε * g x) := by
  obtain ⟨ε₀, hε₀, C, hC, hblow⟩ :=
    not_exists_spaceDerivWaveSolOn_of_blowup hp hA hσ hf hg hf_supp hg_supp hf_nn hg_nn hpos
  exact ⟨ε₀, hε₀, C, hC, fun ε hε T hT ⟨v, hv⟩ ↦ hblow ε hε T hT ⟨v, hv.to_Ico⟩⟩

end MainTheorem

end Papers.arxiv_2404_06274
