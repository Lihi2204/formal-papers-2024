module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.EllipticBootstrap
public import Papers.arxiv_2412_17733.PhibHessian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Semilinear Source Estimates and Uniform-in-`(a, c)` Factored Bootstrapping

This module formalizes under standard Lean axioms the semilinear bootstrapping source `sourceG`
and level-`k` operator `G_lvl` (with zero-derivative-loss norm and Lipschitz bounds), uniform
in-`(a, c)` higher-Sobolev lifting estimates for factored and scaled solutions of `Phib = 0`, and
periodic `Cal_per^k` supremum derivative bounds from the Sobolev embedding.

## Main declarations

* `Papers.arxiv_2412_17733.sourceG`, `G_lvl`, `pairInclusion_sourceG`, `pairInclusion_G_lvl`,
  `linL_eq_sourceG_of_Phib_eq_zero`, `linL_eq_G_lvl_of_Phib_eq_zero`, `norm_sourceG_le`,
  `norm_G_lvl_le`, `norm_sourceG_sub_le`, `norm_G_lvl_sub_le`
* `Papers.arxiv_2412_17733.exists_norm_factored_lift_le`, `exists_norm_scaled_lift_le`,
  `exists_norm_lift_le_of_le`, `norm_evalSobolevPair_deriv_le`

## Source correspondence

* `arXiv:2412.17733v1`, Sections 6.1–6.2 (`thm: quant` bootstrapping and `‖·‖_{Cal_per^r}`
  estimates): uniform higher-regularity lifting and `C^r_per` bounds.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Sobolev Topology TauCeti
open scoped InnerProductSpace NNReal Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

section Helpers

private theorem norm_fst_le {s : ℝ} (p : SobolevPair s) : ‖p.fst‖ ≤ ‖p‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.snd‖]

private theorem norm_snd_le {s : ℝ} (p : SobolevPair s) : ‖p.snd‖ ≤ ‖p‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 <| by
    rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.fst‖]

private theorem norm_pair_le_two_mul {s : ℝ} {p : SobolevPair s} {B : ℝ} (hB : 0 ≤ B)
    (h1 : ‖p.fst‖ ≤ B) (h2 : ‖p.snd‖ ≤ B) : ‖p‖ ≤ 2 * B :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 <| by
    rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2,
      sq_nonneg B]

private theorem shiftInclusionCLM_neg_sub_norm_le {r s : ℝ} (h : r + 1 ≤ s) (ω₁ ω₂ : ℝ) :
    ‖CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ s) (-ω₁) -
      CircleRealSobolev.shiftInclusionCLM (by linarith) (-ω₂)‖ ≤ |ω₁ - ω₂| := by
  have h0 := CircleRealSobolev.norm_shiftInclusionCLM_sub_le h (-ω₁) (-ω₂)
  rwa [show -ω₁ - -ω₂ = -(ω₁ - ω₂) by ring, abs_neg] at h0

end Helpers

/-! ### Semilinear bootstrapping source `sourceG` and `G_lvl` -/

section SemilinearSource

/-- Semilinear source term `sourceG` on `SobolevPair r` (`2 ≤ r`), satisfying
`linL 0 2 ... κ m c ω ψ = ι (sourceG hr V₁ V₂ κ m c u ω a)` whenever `ι u = ψ` and
`Phib V₁ V₂ m c (a • (nub1 κ m c + ψ)) ω = 0`. -/
def sourceG {r : ℝ} (hr : 2 ≤ r) (V₁ V₂ : ℝ → ℝ) (κ m c : ℝ) (u : SobolevPair r)
    (ω a : ℝ) : SobolevPair r :=
  DeltaMinus ω (forceFactored (by linarith : 1 / 2 < r) V₁ V₂ a (DeltaPlus ω (nub1 κ m c + u))) -
    (linL r (r + 2) le_rfl κ m c ω (nub1 κ m c) -
      linL r (r + 2) le_rfl κ m c (criticalFreq κ m c) (nub1 κ m c))

theorem sourceG_def {r : ℝ} (hr : 2 ≤ r) (V₁ V₂ : ℝ → ℝ) (κ m c : ℝ) (u : SobolevPair r)
    (ω a : ℝ) :
    sourceG hr V₁ V₂ κ m c u ω a =
      DeltaMinus ω (forceFactored (by linarith : 1 / 2 < r) V₁ V₂ a
          (DeltaPlus ω (nub1 κ m c + u))) -
        (linL r (r + 2) le_rfl κ m c ω (nub1 κ m c) -
          linL r (r + 2) le_rfl κ m c (criticalFreq κ m c) (nub1 κ m c)) := by rfl

/-- Level-`k` (`r_k = 2k + 2`) semilinear source term `G_lvl` parameterized by frequency shift
`ξ = ω - criticalFreq κ m c`. -/
def G_lvl (V₁ V₂ : ℝ → ℝ) (κ m : ℝ) (k : ℕ) (c : ℝ)
    (u : SobolevPair ((2 * k + 2 : ℕ) : ℝ)) (ξ a : ℝ) :
    SobolevPair ((2 * k + 2 : ℕ) : ℝ) :=
  sourceG (by push_cast; linarith) V₁ V₂ κ m c u (criticalFreq κ m c + ξ) a

theorem G_lvl_def (V₁ V₂ : ℝ → ℝ) (κ m : ℝ) (k : ℕ) (c : ℝ)
    (u : SobolevPair ((2 * k + 2 : ℕ) : ℝ)) (ξ a : ℝ) :
    G_lvl V₁ V₂ κ m k c u ξ a =
      sourceG (by push_cast; linarith) V₁ V₂ κ m c u (criticalFreq κ m c + ξ) a := by rfl

private theorem pairInclusion_linL_nub1 {r r2 s s2 : ℝ} (hr2 : r + 2 ≤ r2) (hs2 : s + 2 ≤ s2)
    (hrs : r ≤ s) (hr2s2 : r2 ≤ s2) (κ m c θ : ℝ) :
    pairInclusion hrs (linL s s2 hs2 κ m c θ (nub1 κ m c)) =
      linL r r2 hr2 κ m c θ (nub1 κ m c) := by
  apply ext_coeffPair; intro k
  simp only [coeffPair_pairInclusion, coeffPair_linL]
  rw [← pairInclusion_nub1 hr2s2 κ m c, coeffPair_pairInclusion]

theorem pairInclusion_sourceG {r s : ℝ} (hr : 2 ≤ r) (hrs : r ≤ s) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (κ m c : ℝ)
    (u : SobolevPair s) (ω a : ℝ) :
    pairInclusion hrs (sourceG (hr.trans hrs) V₁ V₂ κ m c u ω a) =
      sourceG hr V₁ V₂ κ m c (pairInclusion hrs u) ω a := by
  simp only [sourceG_def, map_sub, pairInclusion_DeltaMinus,
    pairInclusion_forceFactored (hr.trans hrs) hr hrs hV₁ hV₂, pairInclusion_DeltaPlus,
    map_add, pairInclusion_nub1 hrs, pairInclusion_linL_nub1 le_rfl le_rfl hrs (by linarith)]

theorem pairInclusion_G_lvl {k l : ℕ} (hkl : k ≤ l) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂) (κ m c : ℝ)
    (u : SobolevPair ((2 * l + 2 : ℕ) : ℝ)) (ξ a : ℝ) :
    pairInclusion (by push_cast; gcongr : ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * l + 2 : ℕ) : ℝ))
      (G_lvl V₁ V₂ κ m l c u ξ a) =
      G_lvl V₁ V₂ κ m k c (pairInclusion (by push_cast; gcongr) u) ξ a :=
  pairInclusion_sourceG (by push_cast; linarith) _ hV₁ hV₂ κ m c u (criticalFreq κ m c + ξ) a

/-- Exact `sourceG` equation satisfied by any higher-Sobolev lift `u` of a factored solution
`a • (nub1 + ψ)` of `Phib = 0`. -/
theorem linL_eq_sourceG_of_Phib_eq_zero {r : ℝ} (hr : 2 ≤ r) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c ω a : ℝ} (ha : a ≠ 0) {ψ : SobolevPair 2} {u : SobolevPair r}
    (hu : pairInclusion hr u = ψ)
    (hPhib : Phib V₁ V₂ m c (a • (nub1 κ m c + ψ)) ω = 0) :
    linL 0 2 (by norm_num) κ m c ω ψ =
      pairInclusion (by linarith : (0 : ℝ) ≤ r) (sourceG hr V₁ V₂ κ m c u ω a) := by
  have hP := Phib_eq_linL_sub V₁ V₂ κ m c (a • (nub1 κ m c + ψ)) ω
  rw [hPhib] at hP
  have hPa := sub_eq_zero.1 hP.symm
  rw [map_smul, map_smul, forceNonlinear_smul_eq_smul_forceFactored le_rfl hV₁ hV₂ hV₁' hV₂'
    hV₁'' hV₂'', map_smul, map_smul] at hPa
  have h1 : linL 0 2 (by norm_num) κ m c ω (nub1 κ m c + ψ) =
      DeltaMinus ω (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
        (forceFactored (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ a
          (DeltaPlus ω (nub1 κ m c + ψ)))) := by
    simpa [smul_smul, inv_mul_cancel₀ ha] using congrArg (a⁻¹ • ·) hPa
  rw [map_add] at h1
  have h2 : linL 0 2 (by norm_num) κ m c ω ψ =
      DeltaMinus ω (pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
        (forceFactored (by norm_num : (1 / 2 : ℝ) < 2) V₁ V₂ a
          (DeltaPlus ω (nub1 κ m c + ψ)))) -
      (linL 0 2 (by norm_num) κ m c ω (nub1 κ m c) -
        linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c)) := by
    rw [linL_nub1, sub_zero]; exact eq_sub_of_add_eq' h1
  rw [h2, ← pairInclusion_pairInclusion (by norm_num : (0 : ℝ) ≤ 2) hr (sourceG hr _ _ _ _ _ _ _ _),
    pairInclusion_sourceG le_rfl hr hV₁ hV₂, hu]
  simp only [sourceG_def, map_sub, pairInclusion_DeltaMinus,
    pairInclusion_linL_nub1 (by norm_num : (0 : ℝ) + 2 ≤ 2) le_rfl (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (2 : ℝ) ≤ 2 + 2)]

theorem linL_eq_G_lvl_of_Phib_eq_zero {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    {κ : ℝ} (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {m c ξ a : ℝ} (ha : a ≠ 0) {k : ℕ} {ψ : SobolevPair 2}
    {u : SobolevPair ((2 * k + 2 : ℕ) : ℝ)}
    (hu : pairInclusion (by push_cast; linarith : (2 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ)) u = ψ)
    (hPhib : Phib V₁ V₂ m c (a • (nub1 κ m c + ψ)) (criticalFreq κ m c + ξ) = 0) :
    linL 0 2 (by norm_num) κ m c (criticalFreq κ m c + ξ) ψ =
      pairInclusion (by push_cast; linarith : (0 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ))
        (G_lvl V₁ V₂ κ m k c u ξ a) :=
  linL_eq_sourceG_of_Phib_eq_zero (by push_cast; linarith) hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' ha hu
    hPhib

/-- Uniform norm estimate `‖sourceG ...‖ ≤ C * (|a| + |ω - ω_c|)` on bounded balls. -/
theorem norm_sourceG_le {r : ℝ} (hr : 2 ≤ r) {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {c_min c_max ω_max A_max R_u : ℝ} (hc_min : 0 < c_min) (_hc_max : c_min ≤ c_max)
    (hω_max : 0 ≤ ω_max) (hA : 0 ≤ A_max) (_hR : 0 ≤ R_u) :
    ∃ C > 0, ∀ {c ω a : ℝ} {u : SobolevPair r},
      speedOfSound κ (1 / m) < |c| →
      c_min ≤ |c| → |c| ≤ c_max → |ω| ≤ ω_max → |a| ≤ A_max → ‖u‖ ≤ R_u →
      ‖sourceG hr V₁ V₂ κ m c u ω a‖ ≤ C * (|a| + |ω - criticalFreq κ m c|) := by
  let B_u : ℝ := 2 * ((2 : ℝ) ^ r + R_u)
  obtain ⟨C_nl, _, hnl⟩ := norm_forceFactored_le hr hV₁ hV₂ (A_max * B_u)
  let ω_c_max : ℝ := √((1 + κ) * (1 + 1 / m)) / c_min
  let C_L : ℝ := c_max ^ 2 * (ω_max + ω_c_max) * max 1 |m| + (1 + |κ|)
  let C : ℝ := max 1 (max (2 * C_nl * B_u ^ 2) (C_L * (2 : ℝ) ^ (r + 2)))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {c ω a u} hcs_c hc_lo hc_hi hω ha hu ↦ ?_⟩
  have hBu : ‖DeltaPlus ω (nub1 (s := r) κ m c + u)‖ ≤ B_u :=
    (norm_DeltaPlus_le ω _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (norm_nub1_le r hκ hm hhet hcs_c) hu)) zero_le_two)
  have ht1 : ‖DeltaMinus ω (forceFactored (by linarith : 1 / 2 < r) V₁ V₂ a
      (DeltaPlus ω (nub1 κ m c + u)))‖ ≤ 2 * C_nl * B_u ^ 2 * |a| := by
    have hff := hnl a _ (mul_le_mul ha hBu (norm_nonneg _) hA)
    exact (norm_DeltaMinus_le ω _).trans ((mul_le_mul_of_nonneg_left (hff.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hBu 2) (by positivity)))
      zero_le_two).trans_eq (by ring))
  have hωc_le : |criticalFreq κ m c| ≤ ω_c_max := by
    rw [abs_of_pos (criticalFreq_pos hκ hm hhet hcs_c)]
    exact (criticalFreq_le hκ hm hhet hcs_c).trans
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hc_min hc_lo)
  have hCL : c ^ 2 * (|ω| + |criticalFreq κ m c|) * max 1 |m| + (1 + |κ|) ≤ C_L := by
    have : c ^ 2 ≤ c_max ^ 2 := by rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg _) hc_hi 2
    dsimp [C_L]; gcongr
  have ht2 : ‖linL r (r + 2) le_rfl κ m c ω (nub1 κ m c) -
      linL r (r + 2) le_rfl κ m c (criticalFreq κ m c) (nub1 κ m c)‖ ≤
      C_L * (2 : ℝ) ^ (r + 2) * |ω - criticalFreq κ m c| :=
    calc _ ≤ ‖linL r (r + 2) le_rfl κ m c ω -
            linL r (r + 2) le_rfl κ m c (criticalFreq κ m c)‖ *
          ‖nub1 (s := r + 2) κ m c‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_L * |ω - criticalFreq κ m c|) * (2 : ℝ) ^ (r + 2) := mul_le_mul
          ((norm_linL_sub_le (le_rfl : r + 2 ≤ r + 2) κ m c ω (criticalFreq κ m c)).trans
            (mul_le_mul_of_nonneg_right hCL (abs_nonneg _)))
          (norm_nub1_le (r + 2) hκ hm hhet hcs_c) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [sourceG_def]
  have hC1 : 2 * C_nl * B_u ^ 2 ≤ C := (le_max_left _ _).trans (le_max_right 1 _)
  have hC2 : C_L * (2 : ℝ) ^ (r + 2) ≤ C := (le_max_right _ _).trans (le_max_right 1 _)
  exact ((norm_sub_le _ _).trans (add_le_add (ht1.trans (mul_le_mul_of_nonneg_right hC1
    (abs_nonneg _))) (ht2.trans (mul_le_mul_of_nonneg_right hC2 (abs_nonneg _))))).trans_eq
    (by ring)

theorem norm_G_lvl_le (k : ℕ) {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {c_min c_max Ξ_max A_max R_u : ℝ} (hc_min : 0 < c_min) (hc_max : c_min ≤ c_max)
    (hΞ : 0 ≤ Ξ_max) (hA : 0 ≤ A_max) (hR : 0 ≤ R_u) :
    ∃ C > 0, ∀ {c ξ a : ℝ} {u : SobolevPair ((2 * k + 2 : ℕ) : ℝ)},
      speedOfSound κ (1 / m) < |c| →
      c_min ≤ |c| → |c| ≤ c_max → |ξ| ≤ Ξ_max → |a| ≤ A_max → ‖u‖ ≤ R_u →
      ‖G_lvl V₁ V₂ κ m k c u ξ a‖ ≤ C * (|a| + |ξ|) := by
  let ω_max : ℝ := √((1 + κ) * (1 + 1 / m)) / c_min + Ξ_max
  obtain ⟨C, hC, hs⟩ := norm_sourceG_le (by push_cast; linarith :
    (2 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ)) hκ hm hhet hV₁ hV₂ hc_min hc_max (ω_max := ω_max)
    (by dsimp [ω_max]; positivity) hA hR
  refine ⟨C, hC, fun {c ξ a u} hcs_c hc1 hc2 hξ ha hu ↦ ?_⟩
  have hω : |criticalFreq κ m c + ξ| ≤ ω_max := (abs_add_le _ _).trans (add_le_add
    ((abs_of_pos (criticalFreq_pos hκ hm hhet hcs_c)).symm ▸
      ((criticalFreq_le hκ hm hhet hcs_c).trans
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hc_min hc1))) hξ)
  simpa only [G_lvl_def, add_sub_cancel_left] using hs hcs_c hc1 hc2 hω ha hu

private theorem norm_DeltaPlus_shift_sub_le {r : ℝ} (q : SobolevPair (r + 2)) (ω₁ ω₂ : ℝ) :
    ‖DeltaPlus ω₁ (pairInclusion (by linarith : r ≤ r + 2) q) -
      DeltaPlus ω₂ (pairInclusion (by linarith : r ≤ r + 2) q)‖ ≤ 2 * |ω₁ - ω₂| * ‖q‖ := by
  have hp := CircleRealSobolev.norm_shiftInclusionCLM_sub_le (by linarith : r + 1 ≤ r + 2) ω₁ ω₂
  have hm := shiftInclusionCLM_neg_sub_norm_le (by linarith : r + 1 ≤ r + 2) ω₁ ω₂
  refine (norm_pair_le_two_mul (B := |ω₁ - ω₂| * ‖q‖) (by positivity) ?_ ?_).trans_eq (by ring)
  · have h1 : (DeltaPlus ω₁ (pairInclusion (by linarith : r ≤ r + 2) q) -
        DeltaPlus ω₂ (pairInclusion (by linarith : r ≤ r + 2) q)).fst =
        (CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ r + 2) ω₁ -
          CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ r + 2) ω₂) q.snd := by
      simp only [WithLp.sub_fst, DeltaPlus_fst, pairInclusion_apply, WithLp.toLp_fst,
        WithLp.toLp_snd, sub_apply, CircleRealSobolev.shiftInclusionCLM_apply]
      abel
    rw [h1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hp (norm_snd_le q) (norm_nonneg _) (abs_nonneg _))
  · have h2 : (DeltaPlus ω₁ (pairInclusion (by linarith : r ≤ r + 2) q) -
        DeltaPlus ω₂ (pairInclusion (by linarith : r ≤ r + 2) q)).snd =
        -((CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ r + 2) (-ω₁) -
          CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ r + 2) (-ω₂)) q.snd) := by
      simp only [WithLp.sub_snd, DeltaPlus_snd, pairInclusion_apply, WithLp.toLp_fst,
        WithLp.toLp_snd, sub_apply, CircleRealSobolev.shiftInclusionCLM_apply]
      abel
    rw [h2, norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hm (norm_snd_le q) (norm_nonneg _) (abs_nonneg _))

private theorem norm_DeltaMinus_shift_sub_le {r : ℝ} (z : SobolevPair (r + 2)) (ω₁ ω₂ : ℝ) :
    ‖DeltaMinus ω₁ (pairInclusion (by linarith : r ≤ r + 2) z) -
      DeltaMinus ω₂ (pairInclusion (by linarith : r ≤ r + 2) z)‖ ≤ 2 * |ω₁ - ω₂| * ‖z‖ := by
  have hp := CircleRealSobolev.norm_shiftInclusionCLM_sub_le (by linarith : r + 1 ≤ r + 2) ω₁ ω₂
  have hm := shiftInclusionCLM_neg_sub_norm_le (by linarith : r + 1 ≤ r + 2) ω₁ ω₂
  have h1 : (DeltaMinus ω₁ (pairInclusion (by linarith : r ≤ r + 2) z) -
      DeltaMinus ω₂ (pairInclusion (by linarith : r ≤ r + 2) z)).fst = 0 := by
    rw [WithLp.sub_fst, DeltaMinus_fst, DeltaMinus_fst, sub_self]
  have h2 : (DeltaMinus ω₁ (pairInclusion (by linarith : r ≤ r + 2) z) -
      DeltaMinus ω₂ (pairInclusion (by linarith : r ≤ r + 2) z)).snd =
      -((CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ r + 2) (-ω₁) -
        CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ r + 2) (-ω₂)) z.fst) +
      (CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ r + 2) ω₁ -
        CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ r + 2) ω₂) z.snd := by
    simp only [WithLp.sub_snd, DeltaMinus_snd, pairInclusion_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, sub_apply, CircleRealSobolev.shiftInclusionCLM_apply]
    abel
  have hsnd : ‖(DeltaMinus ω₁ (pairInclusion (by linarith : r ≤ r + 2) z) -
      DeltaMinus ω₂ (pairInclusion (by linarith : r ≤ r + 2) z)).snd‖ ≤ 2 * |ω₁ - ω₂| * ‖z‖ := by
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    linarith [(ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hm (norm_fst_le z) (norm_nonneg _) (abs_nonneg _)),
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hp (norm_snd_le z) (norm_nonneg _) (abs_nonneg _))]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, h1, norm_zero, zero_pow two_ne_zero, zero_add]
  exact pow_le_pow_left₀ (norm_nonneg _) hsnd 2

/-- Zero-derivative-loss Lipschitz difference estimate on `sourceG` using
`u₂_next : SobolevPair (r + 2)`.
-/
theorem norm_sourceG_sub_le {r : ℝ} (hr : 2 ≤ r) {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {c_min c_max ω_max A_max R_u R_next : ℝ} (_hc_min : 0 < c_min) (_hc_max : c_min ≤ c_max)
    (_hω_max : 0 ≤ ω_max) (hA : 0 ≤ A_max)
    (hRu : 0 ≤ R_u) (_hRn : 0 ≤ R_next) :
    ∃ L > 0, ∀ {c ω₁ ω₂ a₁ a₂ : ℝ} {u₁ : SobolevPair r} {u₂_next : SobolevPair (r + 2)},
      speedOfSound κ (1 / m) < |c| →
      c_min ≤ |c| → |c| ≤ c_max → |ω₁| ≤ ω_max → |ω₂| ≤ ω_max →
      |a₁| ≤ A_max → |a₂| ≤ A_max → ‖u₁‖ ≤ R_u → ‖u₂_next‖ ≤ R_next →
      ‖sourceG hr V₁ V₂ κ m c u₁ ω₁ a₁ -
          sourceG hr V₁ V₂ κ m c (pairInclusion (by linarith : r ≤ r + 2) u₂_next) ω₂ a₂‖ ≤
        L * (‖u₁ - pairInclusion (by linarith : r ≤ r + 2) u₂_next‖ + |ω₁ - ω₂| + |a₁ - a₂|) := by
  let R_p : ℝ := 2 * ((2 : ℝ) ^ (r + 2) + max R_u R_next)
  let R_p2 : ℝ := 2 * ((2 : ℝ) ^ (r + 2) + R_next)
  obtain ⟨L_nl, _, hnl_sub⟩ := norm_forceFactored_sub_le hr hV₁ hV₂ hA (by positivity : 0 ≤ R_p)
  obtain ⟨C_nl, _, hnl2⟩ := norm_forceFactored_le (by linarith : 2 ≤ r + 2) hV₁ hV₂ (A_max * R_p2)
  let C_L : ℝ := c_max ^ 2 * (2 * ω_max) * max 1 |m| + (1 + |κ|)
  let L₁ : ℝ := 4 * L_nl
  let L₂ : ℝ := 4 * L_nl * ((2 : ℝ) ^ (r + 2) + R_next) + 2 * (A_max * C_nl * R_p2 ^ 2) +
    C_L * (2 : ℝ) ^ (r + 2)
  let L : ℝ := max 1 (max L₁ (max L₂ (2 * L_nl)))
  refine ⟨L, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {c ω₁ ω₂ a₁ a₂ u₁ u₂_next} hcs_c hc_lo hc_hi hω₁ hω₂ ha₁ ha₂ hu₁ hu₂ ↦ ?_⟩
  set u₂ := pairInclusion (by linarith : r ≤ r + 2) u₂_next
  set p₁ := DeltaPlus ω₁ (nub1 κ m c + u₁)
  set p₂_next := DeltaPlus ω₂ (nub1 (s := r + 2) κ m c + u₂_next)
  set p₂ := DeltaPlus ω₂ (nub1 κ m c + u₂)
  have hp₂_eq : pairInclusion (by linarith : r ≤ r + 2) p₂_next = p₂ := by
    simp only [p₂_next, p₂, pairInclusion_DeltaPlus, map_add, pairInclusion_nub1, u₂]
  have hp₁ : ‖p₁‖ ≤ R_p := by
    have h2 : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    refine (norm_DeltaPlus_le ω₁ _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add ((norm_nub1_le r hκ hm hhet hcs_c).trans h2)
        (hu₁.trans (le_max_left _ _)))) zero_le_two)
  have hp₂n : ‖p₂_next‖ ≤ R_p2 := (norm_DeltaPlus_le ω₂ _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (norm_nub1_le (r + 2) hκ hm hhet hcs_c) hu₂)) zero_le_two)
  have hp₂ : ‖p₂‖ ≤ R_p := by
    rw [← hp₂_eq]; refine (norm_pairInclusion_le _ _).trans (hp₂n.trans ?_)
    dsimp [R_p, R_p2]; gcongr; exact le_max_right _ _
  have hp_sub : ‖p₁ - p₂‖ ≤ 2 * ‖u₁ - u₂‖ + 2 * ((2 : ℝ) ^ (r + 2) + R_next) * |ω₁ - ω₂| := by
    have hsp : p₁ - p₂ = DeltaPlus ω₁ (u₁ - u₂) +
        (DeltaPlus ω₁ (pairInclusion (by linarith : r ≤ r + 2) (nub1 κ m c + u₂_next)) -
          DeltaPlus ω₂ (pairInclusion (by linarith : r ≤ r + 2) (nub1 κ m c + u₂_next))) := by
      simp only [p₁, p₂, u₂, map_add, map_sub, pairInclusion_nub1]; abel
    have hq : ‖nub1 (s := r + 2) κ m c + u₂_next‖ ≤ (2 : ℝ) ^ (r + 2) + R_next :=
      (norm_add_le _ _).trans (add_le_add (norm_nub1_le (r + 2) hκ hm hhet hcs_c) hu₂)
    rw [hsp]
    refine (norm_add_le _ _).trans (add_le_add (norm_DeltaPlus_le ω₁ _) ?_)
    exact ((norm_DeltaPlus_shift_sub_le (nub1 κ m c + u₂_next) ω₁ ω₂).trans_eq
      (by rw [mul_assoc, mul_comm |ω₁ - ω₂| _, ← mul_assoc])).trans (by gcongr)
  set f₁ := forceFactored (by linarith : 1 / 2 < r) V₁ V₂ a₁ p₁
  set f₂_next := forceFactored (by linarith : 1 / 2 < r + 2) V₁ V₂ a₂ p₂_next
  set f₂ := forceFactored (by linarith : 1 / 2 < r) V₁ V₂ a₂ p₂
  have hf₂_eq : pairInclusion (by linarith : r ≤ r + 2) f₂_next = f₂ := by
    rw [show f₂_next = forceFactored (by linarith : 1 / 2 < r + 2) V₁ V₂ a₂ p₂_next from rfl,
      pairInclusion_forceFactored (by linarith : 2 ≤ r + 2) hr (by linarith) hV₁ hV₂, hp₂_eq]
  have hf₂n : ‖f₂_next‖ ≤ A_max * C_nl * R_p2 ^ 2 := by
    have hff := hnl2 a₂ p₂_next (mul_le_mul ha₂ hp₂n (norm_nonneg _) hA)
    exact hff.trans (by gcongr)
  have hd_sub : ‖DeltaMinus ω₁ f₁ - DeltaMinus ω₂ f₂‖ ≤
      4 * L_nl * ‖u₁ - u₂‖ +
        (4 * L_nl * ((2 : ℝ) ^ (r + 2) + R_next) + 2 * (A_max * C_nl * R_p2 ^ 2)) * |ω₁ - ω₂| +
        2 * L_nl * |a₁ - a₂| := by
    have hdm : DeltaMinus ω₁ f₁ - DeltaMinus ω₂ f₂ = DeltaMinus ω₁ (f₁ - f₂) +
        (DeltaMinus ω₁ (pairInclusion (by linarith : r ≤ r + 2) f₂_next) -
          DeltaMinus ω₂ (pairInclusion (by linarith : r ≤ r + 2) f₂_next)) := by
      rw [hf₂_eq, map_sub]; abel
    have h1 : ‖DeltaMinus ω₁ (f₁ - f₂)‖ ≤ 2 * (L_nl * (‖p₁ - p₂‖ + |a₁ - a₂|)) :=
      (norm_DeltaMinus_le ω₁ _).trans (mul_le_mul_of_nonneg_left (hnl_sub a₁ a₂ p₁ p₂ ha₁ ha₂ hp₁
        hp₂) zero_le_two)
    have h2 : ‖DeltaMinus ω₁ (pairInclusion (by linarith : r ≤ r + 2) f₂_next) -
          DeltaMinus ω₂ (pairInclusion (by linarith : r ≤ r + 2) f₂_next)‖ ≤
        2 * (A_max * C_nl * R_p2 ^ 2) * |ω₁ - ω₂| :=
      ((norm_DeltaMinus_shift_sub_le f₂_next ω₁ ω₂).trans_eq
        (by rw [mul_assoc, mul_comm |ω₁ - ω₂| _, ← mul_assoc])).trans (by gcongr)
    rw [hdm]
    refine (norm_add_le _ _).trans ?_
    have hLnl_nn : 0 ≤ L_nl := by positivity
    have h1' : ‖DeltaMinus ω₁ (f₁ - f₂)‖ ≤ 2 * (L_nl * ((2 * ‖u₁ - u₂‖ +
        2 * ((2 : ℝ) ^ (r + 2) + R_next) * |ω₁ - ω₂|) + |a₁ - a₂|)) :=
      h1.trans (by gcongr)
    linarith
  have hl_sub : ‖linL r (r + 2) le_rfl κ m c ω₁ (nub1 κ m c) -
      linL r (r + 2) le_rfl κ m c ω₂ (nub1 κ m c)‖ ≤ C_L * (2 : ℝ) ^ (r + 2) * |ω₁ - ω₂| := by
    have hc2 : c ^ 2 ≤ c_max ^ 2 := by
      rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg _) hc_hi 2
    have hω12 : |ω₁| + |ω₂| ≤ 2 * ω_max := by linarith
    have hCL : c ^ 2 * (|ω₁| + |ω₂|) * max 1 |m| + (1 + |κ|) ≤ C_L := by dsimp [C_L]; gcongr
    calc _ = ‖(linL r (r + 2) le_rfl κ m c ω₁ - linL r (r + 2) le_rfl κ m c ω₂) (nub1 κ m c)‖ := by
            rw [sub_apply]
      _ ≤ ‖linL r (r + 2) le_rfl κ m c ω₁ - linL r (r + 2) le_rfl κ m c ω₂‖ *
            ‖nub1 (s := r + 2) κ m c‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_L * |ω₁ - ω₂|) * (2 : ℝ) ^ (r + 2) := mul_le_mul
            ((norm_linL_sub_le (le_rfl : r + 2 ≤ r + 2) κ m c ω₁ ω₂).trans
              (mul_le_mul_of_nonneg_right hCL (abs_nonneg _)))
            (norm_nub1_le (r + 2) hκ hm hhet hcs_c) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsg : sourceG hr V₁ V₂ κ m c u₁ ω₁ a₁ - sourceG hr V₁ V₂ κ m c u₂ ω₂ a₂ =
      (DeltaMinus ω₁ f₁ - DeltaMinus ω₂ f₂) -
        (linL r (r + 2) le_rfl κ m c ω₁ (nub1 κ m c) -
          linL r (r + 2) le_rfl κ m c ω₂ (nub1 κ m c)) := by
    simp only [sourceG_def, f₁, f₂, p₁, p₂]; abel
  rw [hsg]
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans (le_max_right 1 _)
  have hL2 : L₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 1 _))
  have hL3 : 2 * L_nl ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 1 _))
  calc ‖_‖ ≤ ‖DeltaMinus ω₁ f₁ - DeltaMinus ω₂ f₂‖ +
        ‖linL r (r + 2) le_rfl κ m c ω₁ (nub1 κ m c) -
          linL r (r + 2) le_rfl κ m c ω₂ (nub1 κ m c)‖ := norm_sub_le _ _
    _ ≤ L₁ * ‖u₁ - u₂‖ + L₂ * |ω₁ - ω₂| + (2 * L_nl) * |a₁ - a₂| := by
        dsimp [L₁, L₂]; linarith
    _ ≤ L * ‖u₁ - u₂‖ + L * |ω₁ - ω₂| + L * |a₁ - a₂| := by gcongr
    _ = L * (‖u₁ - u₂‖ + |ω₁ - ω₂| + |a₁ - a₂|) := by ring

theorem norm_G_lvl_sub_le (k : ℕ) {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    {c_min c_max Ξ_max A_max R_u R_next : ℝ} (hc_min : 0 < c_min) (hc_max : c_min ≤ c_max)
    (hΞ : 0 ≤ Ξ_max) (hA : 0 ≤ A_max)
    (hRu : 0 ≤ R_u) (hRn : 0 ≤ R_next) :
    ∃ L > 0, ∀ {c ξ₁ ξ₂ a₁ a₂ : ℝ} {u₁ : SobolevPair ((2 * k + 2 : ℕ) : ℝ)}
      {u₂_next : SobolevPair ((2 * (k + 1) + 2 : ℕ) : ℝ)},
      speedOfSound κ (1 / m) < |c| →
      c_min ≤ |c| → |c| ≤ c_max → |ξ₁| ≤ Ξ_max → |ξ₂| ≤ Ξ_max →
      |a₁| ≤ A_max → |a₂| ≤ A_max → ‖u₁‖ ≤ R_u → ‖u₂_next‖ ≤ R_next →
      ‖G_lvl V₁ V₂ κ m k c u₁ ξ₁ a₁ -
          G_lvl V₁ V₂ κ m k c
            (pairInclusion (by push_cast; linarith :
              ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * (k + 1) + 2 : ℕ) : ℝ)) u₂_next) ξ₂ a₂‖ ≤
        L * (‖u₁ - pairInclusion (by push_cast; linarith :
            ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * (k + 1) + 2 : ℕ) : ℝ)) u₂_next‖ +
          |ξ₁ - ξ₂| + |a₁ - a₂|) := by
  let ω_max : ℝ := √((1 + κ) * (1 + 1 / m)) / c_min + Ξ_max
  let r : ℝ := ((2 * k + 2 : ℕ) : ℝ)
  have hr : 2 ≤ r := by dsimp [r]; push_cast; linarith
  obtain ⟨L, hL, hsub⟩ := norm_sourceG_sub_le hr hκ hm hhet hV₁ hV₂ hc_min hc_max
    (ω_max := ω_max) (by dsimp [ω_max]; positivity) hA hRu hRn
  refine ⟨L, hL, fun {c ξ₁ ξ₂ a₁ a₂ u₁ u₂_next} hcs_c hc1 hc2 hξ₁ hξ₂ ha₁ ha₂ hu₁ hu₂ ↦ ?_⟩
  have hωbd {ξ : ℝ} (hξ : |ξ| ≤ Ξ_max) : |criticalFreq κ m c + ξ| ≤ ω_max :=
    (abs_add_le _ _).trans (add_le_add ((abs_of_pos (criticalFreq_pos hκ hm hhet hcs_c)).symm ▸
      ((criticalFreq_le hκ hm hhet hcs_c).trans
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hc_min hc1))) hξ)
  let u₂' : SobolevPair (r + 2) :=
    pairInclusion (by dsimp [r]; push_cast; linarith : r + 2 ≤ ((2 * (k + 1) + 2 : ℕ) : ℝ)) u₂_next
  have hu₂' : ‖u₂'‖ ≤ R_next := (norm_pairInclusion_le _ _).trans hu₂
  have hinc : pairInclusion (by linarith : r ≤ r + 2) u₂' =
      pairInclusion (by push_cast; linarith :
        ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * (k + 1) + 2 : ℕ) : ℝ)) u₂_next := by
    dsimp [u₂']; rw [pairInclusion_pairInclusion]
  have hres := hsub (u₂_next := u₂') hcs_c hc1 hc2 (hωbd hξ₁) (hωbd hξ₂) ha₁ ha₂ hu₁ hu₂'
  rw [hinc] at hres
  simpa only [G_lvl_def, add_sub_add_left_eq_sub] using hres


end SemilinearSource

/-! ### Uniform-in-`(a, c)` factored bootstrap and `Cal_per^r` derivative bounds -/

section FactoredUniformBootstrap

private theorem exists_norm_factored_lift_le_aux {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {c_min c_max ω_min ω_max A_max R M_max K_a : ℝ}
    (hc_min : 0 < c_min) (hc_max : c_min ≤ c_max)
    (hω_min : 0 < ω_min) (hω_max : ω_min ≤ ω_max)
    (hcs : speedOfSound κ (1 / m) < c_min) (hA : 0 < A_max) (hR : 0 < R)
    (hM : 0 < M_max) (hKa : 0 < K_a) :
    ∀ n : ℕ, ∃ C_n > 0, ∀ {c ω a M_a : ℝ} {ψ : SobolevPair 2},
      c_min ≤ |c| → |c| ≤ c_max → ω_min ≤ |ω| → |ω| ≤ ω_max →
      a ≠ 0 → 0 ≤ M_a → M_a ≤ M_max → |a| ≤ A_max → |a| ≤ K_a * M_a →
      ‖ψ‖ ≤ R * M_a → |ω - criticalFreq κ m c| ≤ R * M_a →
      Phib V₁ V₂ m c (a • (nub1 κ m c + ψ)) ω = 0 →
      ∃ ψ_n : SobolevPair ((2 * n + 2 : ℕ) : ℝ),
        pairInclusion (by push_cast; linarith : (2 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ)) ψ_n = ψ ∧
          ‖ψ_n‖ ≤ C_n * M_a := by
  intro n
  induction n with
  | zero =>
    refine ⟨R, hR, fun {c ω a M_a ψ} _ _ _ _ _ _ _ _ _ hψ _ _ ↦ ?_⟩
    exact ⟨pairInclusion (by norm_num) ψ, by simp, (norm_pairInclusion_le _ ψ).trans hψ⟩
  | succ n ih =>
    obtain ⟨C_n, hCn, hIH⟩ := ih
    let r_n : ℝ := ((2 * n + 2 : ℕ) : ℝ)
    have hr2 : 2 ≤ r_n := by dsimp [r_n]; push_cast; linarith
    have hr0 : 0 ≤ r_n := by linarith
    obtain ⟨C_s, hCs, hs⟩ := norm_sourceG_le hr2 hκ hm hhet hV₁ hV₂ hc_min hc_max
      (hω_min.le.trans hω_max) hA.le (mul_nonneg hCn.le hM.le)
    obtain ⟨C_ell, hCell, hboot⟩ := linL_bootstrapping_bound hr0 κ hm.ne' hc_min hω_min
    refine ⟨C_ell * (C_s * (K_a + R) + R), by positivity,
      fun {c ω a M_a ψ} hc_lo hc_hi hω_lo hω_hi ha hMa0 hMaM haA haKa hψ hω_c hPhib ↦ ?_⟩
    obtain ⟨ψ_n, hψn_inc, hψn_norm⟩ :=
      hIH hc_lo hc_hi hω_lo hω_hi ha hMa0 hMaM haA haKa hψ hω_c hPhib
    have hL := linL_eq_sourceG_of_Phib_eq_zero hr2 hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂'' ha hψn_inc hPhib
    obtain ⟨ψ_next, hψnext_inc, _, hψnext_norm⟩ := hboot hc_lo hω_lo ψ _ hL
    have hη_norm : ‖sourceG hr2 V₁ V₂ κ m c ψ_n ω a‖ ≤ C_s * (K_a + R) * M_a := by
      have hψn_M : ‖ψ_n‖ ≤ C_n * M_max := hψn_norm.trans (mul_le_mul_of_nonneg_left hMaM hCn.le)
      calc _ ≤ C_s * (|a| + |ω - criticalFreq κ m c|) :=
            hs (hcs.trans_le hc_lo) hc_lo hc_hi hω_hi haA hψn_M
        _ ≤ C_s * (K_a * M_a + R * M_a) := by gcongr
        _ = C_s * (K_a + R) * M_a := by ring
    have hcast : ((2 * (n + 1) + 2 : ℕ) : ℝ) ≤ r_n + 2 := by dsimp [r_n]; push_cast; linarith
    refine ⟨pairInclusion hcast ψ_next, by rwa [pairInclusion_pairInclusion], ?_⟩
    exact (norm_pairInclusion_le hcast ψ_next).trans (hψnext_norm.trans (by
      calc C_ell * (‖sourceG hr2 V₁ V₂ κ m c ψ_n ω a‖ + ‖ψ‖)
          ≤ C_ell * (C_s * (K_a + R) * M_a + R * M_a) := by gcongr
        _ = C_ell * (C_s * (K_a + R) + R) * M_a := by ring))

/-- Uniform-in-`(a, c)` factored higher-Sobolev lifting bound for solutions `a • (ν₁ + ψ)` of
`Phib V₁ V₂ m c · ω = 0` with `‖ψ‖ ≤ R * |a|` and `|ω - ω_c| ≤ R * |a|`. -/
theorem exists_norm_factored_lift_le {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {c_min c_max ω_min ω_max A_max R : ℝ}
    (hc_min : 0 < c_min) (hc_max : c_min ≤ c_max)
    (hω_min : 0 < ω_min) (hω_max : ω_min ≤ ω_max)
    (hcs : speedOfSound κ (1 / m) < c_min) (hA : 0 < A_max) (hR : 0 < R) :
    ∀ n : ℕ, ∃ C_n > 0, ∀ {c ω a : ℝ} {ψ : SobolevPair 2},
      c_min ≤ |c| → |c| ≤ c_max → ω_min ≤ |ω| → |ω| ≤ ω_max →
      a ≠ 0 → |a| ≤ A_max → ‖ψ‖ ≤ R * |a| → |ω - criticalFreq κ m c| ≤ R * |a| →
      Phib V₁ V₂ m c (a • (nub1 κ m c + ψ)) ω = 0 →
      ∃ ψ_n : SobolevPair ((2 * n + 2 : ℕ) : ℝ),
        pairInclusion (by push_cast; linarith : (2 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ)) ψ_n = ψ ∧
          ‖ψ_n‖ ≤ C_n * |a| := fun n ↦ by
  obtain ⟨C_n, hCn, h⟩ := exists_norm_factored_lift_le_aux hκ hm hhet hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂''
    hc_min hc_max hω_min hω_max hcs hA hR hA zero_lt_one n
  exact ⟨C_n, hCn, fun {c ω a ψ} hc1 hc2 hω1 hω2 ha haA hψ hωc hP ↦
    h hc1 hc2 hω1 hω2 ha (abs_nonneg a) haA haA (by simp) hψ hωc hP⟩

/-- Uniform-in-`(a, c)` higher-Sobolev lifting bound for scaled solutions `a • (ν₁ + a • ψs)` of
`Phib V₁ V₂ m c · ω = 0` with `‖ψs‖ ≤ R` and `|ω - ω_c| ≤ R * |a|`. -/
theorem exists_norm_scaled_lift_le {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {c_min c_max ω_min ω_max A_max R : ℝ}
    (hc_min : 0 < c_min) (hc_max : c_min ≤ c_max)
    (hω_min : 0 < ω_min) (hω_max : ω_min ≤ ω_max)
    (hcs : speedOfSound κ (1 / m) < c_min) (hA : 0 < A_max) (hR : 0 < R) :
    ∀ n : ℕ, ∃ C_n > 0, ∀ {c ω a : ℝ} {ψs : SobolevPair 2},
      c_min ≤ |c| → |c| ≤ c_max → ω_min ≤ |ω| → |ω| ≤ ω_max →
      a ≠ 0 → |a| ≤ A_max → ‖ψs‖ ≤ R → |ω - criticalFreq κ m c| ≤ R * |a| →
      Phib V₁ V₂ m c (a • (nub1 κ m c + a • ψs)) ω = 0 →
      ∃ ψs_n : SobolevPair ((2 * n + 2 : ℕ) : ℝ),
        pairInclusion (by push_cast; linarith : (2 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ)) ψs_n = ψs ∧
          ‖ψs_n‖ ≤ C_n := fun n ↦ by
  obtain ⟨C_n, hCn, h⟩ := exists_norm_factored_lift_le hκ hm hhet hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂''
    hc_min hc_max hω_min hω_max hcs hA hR n
  refine ⟨C_n, hCn, fun {c ω a ψs} hc1 hc2 hω1 hω2 ha haA hψs hωc hP ↦ ?_⟩
  have haψ : ‖a • ψs‖ ≤ R * |a| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]; exact mul_le_mul_of_nonneg_right hψs (abs_nonneg a)
  obtain ⟨ψ_n, hψn_inc, hψn_norm⟩ := h hc1 hc2 hω1 hω2 ha haA haψ hωc hP
  refine ⟨a⁻¹ • ψ_n, by rw [map_smul, hψn_inc, smul_smul, inv_mul_cancel₀ ha, one_smul], ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  calc |a|⁻¹ * ‖ψ_n‖ ≤ |a|⁻¹ * (C_n * |a|) := mul_le_mul_of_nonneg_left hψn_norm (by positivity)
    _ = C_n := by field_simp [abs_ne_zero.2 ha]

/-- Uniform-in-`(a, c)` higher-Sobolev lifting bound for solutions `a • (ν₁ + ψ)` with
`‖ψ‖ ≤ R` and `|ω - ω_c| ≤ R`. -/
theorem exists_norm_lift_le_of_le {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiff ℝ (⊤ : ℕ∞) V₁) (hV₂ : ContDiff ℝ (⊤ : ℕ∞) V₂)
    (hV₁' : deriv V₁ 0 = 0) (hV₂' : deriv V₂ 0 = 0)
    (hV₁'' : deriv (deriv V₁) 0 = 1) (hV₂'' : deriv (deriv V₂) 0 = κ)
    {c_min c_max ω_min ω_max A_max R : ℝ}
    (hc_min : 0 < c_min) (hc_max : c_min ≤ c_max)
    (hω_min : 0 < ω_min) (hω_max : ω_min ≤ ω_max)
    (hcs : speedOfSound κ (1 / m) < c_min) (hA : 0 < A_max) (hR : 0 < R) :
    ∀ n : ℕ, ∃ C_n > 0, ∀ {c ω a : ℝ} {ψ : SobolevPair 2},
      c_min ≤ |c| → |c| ≤ c_max → ω_min ≤ |ω| → |ω| ≤ ω_max →
      a ≠ 0 → |a| ≤ A_max → ‖ψ‖ ≤ R → |ω - criticalFreq κ m c| ≤ R →
      Phib V₁ V₂ m c (a • (nub1 κ m c + ψ)) ω = 0 →
      ∃ ψ_n : SobolevPair ((2 * n + 2 : ℕ) : ℝ),
        pairInclusion (by push_cast; linarith : (2 : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ)) ψ_n = ψ ∧
          ‖ψ_n‖ ≤ C_n := fun n ↦ by
  obtain ⟨C_n, hCn, h⟩ := exists_norm_factored_lift_le_aux hκ hm hhet hV₁ hV₂ hV₁' hV₂' hV₁'' hV₂''
    hc_min hc_max hω_min hω_max hcs hA hR zero_lt_one hA n
  exact ⟨C_n, hCn, fun hc1 hc2 hω1 hω2 ha haA hψ hωc hP ↦ by
    simpa only [mul_one] using
      h hc1 hc2 hω1 hω2 ha zero_le_one le_rfl haA (by simpa using haA)
        (by simpa using hψ) (by simpa using hωc) hP⟩

/-- Uniform `Cal_per^k` supremum derivative bound
`‖iteratedDeriv k (evalSobolevPair _ φ) x‖ ≤ C * ‖φ‖` for `1 / 2 + k < s`. -/
theorem norm_evalSobolevPair_deriv_le :
    ∀ (k : ℕ) {s : ℝ} (_hs : 1 / 2 + (k : ℝ) < s),
      ∃ C > 0, ∀ (φ : SobolevPair s) (x : ℝ),
        ‖iteratedDeriv k (evalSobolevPair (by linarith : 1 / 2 < s) φ) x‖ ≤ C * ‖φ‖
  | 0, s, hs => by
      have hs' : 1 / 2 < s := by simpa using hs
      let C : ℝ := max 1 (√(∑' n, CircleSobolev.weight (-(2 * s)) n))
      refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun φ x ↦ ?_⟩
      rw [iteratedDeriv_zero, evalSobolevPair_apply, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have h1 := ((CircleRealSobolev.toRealContinuousMap hs' φ.fst).norm_coe_le_norm
        (x : AddCircle (2 * π))).trans (CircleRealSobolev.norm_toRealContinuousMap_le hs' φ.fst)
      have h2 := ((CircleRealSobolev.toRealContinuousMap hs' φ.snd).norm_coe_le_norm
        (x : AddCircle (2 * π))).trans (CircleRealSobolev.norm_toRealContinuousMap_le hs' φ.snd)
      rw [Real.norm_eq_abs] at h1 h2
      exact max_le
        (h1.trans (mul_le_mul (le_max_right _ _) (norm_fst_le φ) (norm_nonneg _)
          (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le))
        (h2.trans (mul_le_mul (le_max_right _ _) (norm_snd_le φ) (norm_nonneg _)
          (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le))
  | k + 1, s, hs => by
      push_cast at hs
      obtain ⟨C, hC, hIH⟩ := norm_evalSobolevPair_deriv_le k (by linarith : 1 / 2 + k < s - 1)
      refine ⟨C, hC, fun φ x ↦ ?_⟩
      have hdeq : deriv (evalSobolevPair (by linarith : 1 / 2 < s) φ) =
          evalSobolevPair (by linarith : 1 / 2 < s - 1)
            (pairDeriv (by linarith : (s - 1) + 1 ≤ s) φ) := by
        funext y
        have h1 := CircleRealSobolev.hasDerivAt_toRealContinuousMap
          (by linarith : 1 / 2 < s - 1) (by linarith : (s - 1) + 1 ≤ s) φ.fst y
        have h2 := CircleRealSobolev.hasDerivAt_toRealContinuousMap
          (by linarith : 1 / 2 < s - 1) (by linarith : (s - 1) + 1 ≤ s) φ.snd y
        have hfun : evalSobolevPair (by linarith : 1 / 2 < s) φ = fun z : ℝ ↦
            (CircleRealSobolev.toRealContinuousMap (by linarith : 1 / 2 < s) φ.fst
              (z : AddCircle (2 * π)),
             CircleRealSobolev.toRealContinuousMap (by linarith : 1 / 2 < s) φ.snd
              (z : AddCircle (2 * π))) :=
          funext (evalSobolevPair_apply _ φ)
        rw [hfun, (h1.prodMk h2).deriv, evalSobolevPair_apply]
        rfl
      rw [iteratedDeriv_succ', hdeq]
      exact (hIH (pairDeriv (by linarith : (s - 1) + 1 ≤ s) φ) x).trans
        (mul_le_mul_of_nonneg_left (norm_pairDeriv_le _ φ) hC.le)

end FactoredUniformBootstrap

end Papers.arxiv_2412_17733
