module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Ocampo-Espindola, István Z. Kiss,
   Christian Bick, Kyle C. A. Wedgwood, "Strong coupling yields abrupt synchronization
   transitions in coupled oscillators", arXiv:2402.16471, https://arxiv.org/abs/2402.16471, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033328. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16471.TwoHarmonicBranch

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# General Two-Harmonic Branch Perturbation and Hypothesis Counterexamples

Formalizes the small-amplitude extension of Section 2.1 (`GoingStrong_FINAL.tex:287`) to arbitrary
second-harmonic phase shifts $\gamma_2$ with $\cos\gamma_2 \neq 0$, together with explicit
counterexamples demonstrating that the unrestricted wording of `GoingStrong_FINAL.tex:287` requires
hypotheses on $(\gamma_2, r)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `twoHarmonic_connecting_branch_small`: Lipschitz continuous nondegenerate connecting branch and
  identical endpoint criticality for $\cos\gamma_2 \neq 0$ and $0 < |r| \le |\cos\gamma_2| / 16$.
- `erratum_twoHarmonic_vertical_at_pi_div_two`: vertical degenerate branch at $(r, \gamma_2) =
  (1, \pi/2)$ with `critD3Zero = critD3Pi = 0`.
- `erratum_twoHarmonic_opposite_criticality`: opposite endpoint criticalities at $(r, \gamma_2) =
  (1, \pi/2 - 1/10)$ despite $\cos\gamma_2 \neq 0$.
-/

public section

namespace Papers.arxiv_2402_16471

section TwoHarmonicGeneralBranch

private noncomputable def twoHarmonicSmallF (r g2 ψ β : ℝ) : ℝ :=
  Real.sin β - 2 * r * Real.cos ψ * Real.cos (g2 - 2 * β)

private lemma twoHarmonicSmallF_deriv (r g2 ψ β : ℝ) :
    HasDerivAt (twoHarmonicSmallF r g2 ψ)
      (Real.cos β - 4 * r * Real.cos ψ * Real.sin (g2 - 2 * β)) β := by
  have h2 : HasDerivAt (fun b ↦ Real.cos (g2 - 2 * b)) (2 * Real.sin (g2 - 2 * β)) β := by
    have hi : HasDerivAt (fun b : ℝ ↦ g2 - 2 * b) (-2) β :=
      ((hasDerivAt_id' β).const_mul 2).const_sub g2 |>.congr_deriv (by ring)
    exact (hi.cos).congr_deriv (by ring)
  exact ((Real.hasDerivAt_sin β).sub (h2.const_mul (2 * r * Real.cos ψ))).congr_deriv (by ring)

private lemma twoHarmonicSmallF_deriv_ge {r g2 ψ β : ℝ}
    (hr : |r| ≤ 1 / 16) (hβ : β ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) :
    23 / 32 ≤ deriv (twoHarmonicSmallF r g2 ψ) β := by
  rw [(twoHarmonicSmallF_deriv r g2 ψ β).deriv]
  have hcos : 31 / 32 ≤ Real.cos β := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := β)
    have hsq : β ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [hβ.1, hβ.2]
    linarith
  have hsin_abs : |4 * r * Real.cos ψ * Real.sin (g2 - 2 * β)| ≤ 1 / 4 := by
    calc
      |4 * r * Real.cos ψ * Real.sin (g2 - 2 * β)|
          = 4 * |r| * |Real.cos ψ| * |Real.sin (g2 - 2 * β)| := by
            simp only [abs_mul, show |(4 : ℝ)| = 4 by norm_num]
      _ ≤ 4 * (1 / 16) * 1 * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
            (Real.abs_cos_le_one ψ) (abs_nonneg _) (by norm_num))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  linarith [(abs_le.mp hsin_abs).2]

private lemma twoHarmonicSmallF_root {r g2 : ℝ} (hr : |r| ≤ 1 / 16) (ψ : ℝ) :
    ∃ β ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4), twoHarmonicSmallF r g2 ψ β = 0 := by
  have hsin_q : (95 / 384 : ℝ) ≤ Real.sin (1 / 4) := by
    have h := Real.sin_ge_sub_cube (x := (1 / 4 : ℝ)) (by norm_num)
    linarith
  have hbd : ∀ b : ℝ, |2 * r * Real.cos ψ * Real.cos (g2 - 2 * b)| ≤ 1 / 8 := fun b ↦ by
    calc
      |2 * r * Real.cos ψ * Real.cos (g2 - 2 * b)|
          = 2 * |r| * |Real.cos ψ| * |Real.cos (g2 - 2 * b)| := by
            simp only [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      _ ≤ 2 * (1 / 16) * 1 * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
            (Real.abs_cos_le_one ψ) (abs_nonneg _) (by norm_num))
            (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
      _ = 1 / 8 := by norm_num
  have hL : twoHarmonicSmallF r g2 ψ (-1 / 4) < 0 := by
    have hs : Real.sin (-1 / 4 : ℝ) ≤ -(95 / 384) := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, Real.sin_neg]; linarith
    have hb := (abs_le.mp (hbd (-1 / 4))).1
    dsimp only [twoHarmonicSmallF]; linarith
  have hR : 0 < twoHarmonicSmallF r g2 ψ (1 / 4) := by
    have hs : (95 / 384 : ℝ) ≤ Real.sin (1 / 4) := hsin_q
    have hb := (abs_le.mp (hbd (1 / 4))).2
    dsimp only [twoHarmonicSmallF]; linarith
  have hcont : ContinuousOn (twoHarmonicSmallF r g2 ψ) (Set.Icc (-1 / 4) (1 / 4)) := by
    refine Continuous.continuousOn ?_
    unfold twoHarmonicSmallF
    fun_prop
  obtain ⟨β, hβ_mem, hβ_eq⟩ :=
    intermediate_value_Icc (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4) hcont ⟨hL.le, hR.le⟩
  refine ⟨β, ⟨lt_of_le_of_ne hβ_mem.1 ?_, lt_of_le_of_ne hβ_mem.2 ?_⟩, hβ_eq⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private lemma cos_sub_two_beta_same_sign {r g2 ψ β : ℝ}
    (hg2 : Real.cos g2 ≠ 0) (hr : |r| ≤ |Real.cos g2| / 16)
    (hβ : β ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4))
    (hzero : twoHarmonicSmallF r g2 ψ β = 0) :
    0 < Real.cos g2 * Real.cos (g2 - 2 * β) := by
  have hsin_abs : (4 / 5 : ℝ) * |β| ≤ |Real.sin β| := by
    wlog hpos : 0 ≤ β
    · have hneg : -β ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
      have h1 : Real.sin (-β) = -Real.sin β := Real.sin_neg β
      have h0 : 0 ≤ -β := by linarith
      have hs : (4 / 5 : ℝ) * |-β| ≤ |Real.sin (-β)| := by
        have hsin1 := Real.sin_ge_sub_cube h0
        have hle : -β ≤ 1 / 4 := by linarith [hneg.2]
        have hsq : (-β) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
        have hcu : (-β) ^ 3 ≤ (-β) * (1 / 16) := by nlinarith
        have hcubic : (4 / 5 : ℝ) * (-β) ≤ -β - (-β) ^ 3 / 6 := by linarith
        have hsn : 0 ≤ Real.sin (-β) := Real.sin_nonneg_of_nonneg_of_le_pi h0
          (by linarith [Real.pi_gt_three])
        rw [abs_of_nonneg h0, abs_of_nonneg hsn]; linarith
      simpa [h1] using hs
    have hsin1 := Real.sin_ge_sub_cube hpos
    have hle : β ≤ 1 / 4 := hβ.2.le
    have hsq : β ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    have hcu : β ^ 3 ≤ β * (1 / 16) := by nlinarith
    have hcubic : (4 / 5 : ℝ) * β ≤ β - β ^ 3 / 6 := by linarith
    have hsn : 0 ≤ Real.sin β :=
      Real.sin_nonneg_of_nonneg_of_le_pi hpos (by linarith [hβ.2, Real.pi_gt_three])
    rw [abs_of_nonneg hpos, abs_of_nonneg hsn]; linarith
  have hsin_bd : |Real.sin β| ≤ 2 * |r| := by
    have hsin_eq : Real.sin β = 2 * r * Real.cos ψ * Real.cos (g2 - 2 * β) := by
      dsimp only [twoHarmonicSmallF] at hzero; linarith
    rw [hsin_eq]
    calc
      |2 * r * Real.cos ψ * Real.cos (g2 - 2 * β)|
          = 2 * |r| * |Real.cos ψ| * |Real.cos (g2 - 2 * β)| := by
            simp only [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      _ ≤ 2 * |r| * 1 * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one ψ) (by positivity))
            (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = 2 * |r| := by ring
  have h2β_bd : |2 * β| ≤ 5 / 16 * |Real.cos g2| := by
    have hβ_bd : |β| ≤ 5 / 2 * |r| := by linarith
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    linarith
  have hdiff : |Real.cos (g2 - 2 * β) - Real.cos g2| ≤ 5 / 16 * |Real.cos g2| := by
    have hlip := Real.abs_cos_sub_cos_le (g2 - 2 * β) g2
    rw [show g2 - 2 * β - g2 = -(2 * β) by ring, abs_neg] at hlip
    exact hlip.trans h2β_bd
  rcases lt_or_gt_of_ne hg2 with hc_neg | hc_pos
  · have hdiff' : Real.cos (g2 - 2 * β) - Real.cos g2 ≤ -(5 / 16) * Real.cos g2 := by
      rw [abs_of_neg hc_neg] at hdiff
      linarith [(abs_le.mp hdiff).2]
    have hneg_val : Real.cos (g2 - 2 * β) < 0 := by linarith
    exact mul_pos_of_neg_of_neg hc_neg hneg_val
  · have hdiff' : -(5 / 16) * Real.cos g2 ≤ Real.cos (g2 - 2 * β) - Real.cos g2 := by
      rw [abs_of_pos hc_pos] at hdiff
      linarith [(abs_le.mp hdiff).1]
    have hpos_val : 0 < Real.cos (g2 - 2 * β) := by linarith
    exact mul_pos hc_pos hpos_val

/-- Generalization of `twoHarmonic_connecting_branch_gamma_zero` (`GoingStrong_FINAL.tex:287`) to
arbitrary second-harmonic phase shifts $\gamma_2$ with $\cos\gamma_2 \neq 0$ and small amplitude
$0 < |r| \le |\cos\gamma_2| / 16$: there exists a Lipschitz continuous nondegenerate equilibrium
branch $\alpha(\psi) \in (\pi/2 - 1/4, \pi/2 + 1/4)$ connecting $\psi = 0$ to $\psi = \pi$ whose
endpoint pitchfork bifurcations have identical criticality (both supercritical if
$r \cos\gamma_2 > 0$, both subcritical if $r \cos\gamma_2 < 0$). -/
theorem twoHarmonic_connecting_branch_small {r g2 : ℝ} (hg2 : Real.cos g2 ≠ 0)
    (hr0 : r ≠ 0) (hr : |r| ≤ |Real.cos g2| / 16) :
    let a := threeHarmonicAmps r 0
    let γ := threeHarmonicShifts g2 0
    ∃ αCurve : ℝ → ℝ,
      Continuous αCurve ∧
      (∀ ψ : ℝ, αCurve ψ ∈ Set.Ioo (Real.pi / 2 - 1 / 4) (Real.pi / 2 + 1 / 4) ∧
        phaseDiffField 2 a γ (αCurve ψ) ψ = 0) ∧
      (∀ ψ ∈ Set.Ioo 0 Real.pi,
        0 < deriv (fun α' ↦ phaseDiffField 2 a γ α' ψ) (αCurve ψ) ∧
        deriv (phaseDiffField 2 a γ (αCurve ψ)) ψ ≠ 0) ∧
      (0 < r * Real.cos g2 →
        HasSupercriticalInPhase 2 a γ (αCurve 0) ∧
        HasSupercriticalAntiPhase 2 a γ (αCurve Real.pi)) ∧
      (r * Real.cos g2 < 0 →
        HasSubcriticalInPhase 2 a γ (αCurve 0) ∧
        HasSubcriticalAntiPhase 2 a γ (αCurve Real.pi)) := by
  dsimp only
  have hr16 : |r| ≤ 1 / 16 := hr.trans (by linarith [Real.abs_cos_le_one g2])
  let β : ℝ → ℝ := fun ψ ↦ Classical.choose (twoHarmonicSmallF_root (g2 := g2) hr16 ψ)
  have hβ_mem : ∀ ψ : ℝ, β ψ ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) :=
    fun ψ ↦ (Classical.choose_spec (twoHarmonicSmallF_root (g2 := g2) hr16 ψ)).1
  have hβ_eq : ∀ ψ : ℝ, twoHarmonicSmallF r g2 ψ (β ψ) = 0 :=
    fun ψ ↦ (Classical.choose_spec (twoHarmonicSmallF_root (g2 := g2) hr16 ψ)).2
  let αCurve : ℝ → ℝ := fun ψ ↦ Real.pi / 2 - β ψ
  have hlip : ∀ ψ₁ ψ₂ : ℝ, |αCurve ψ₁ - αCurve ψ₂| ≤ 4 * |r| * |ψ₁ - ψ₂| := by
    intro ψ₁ ψ₂
    rcases eq_or_ne (β ψ₁) (β ψ₂) with heq | hne
    · simp only [αCurve, heq, sub_self, abs_zero]
      positivity
    · have hmin_mem : min (β ψ₁) (β ψ₂) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
        exact ⟨le_min (hβ_mem ψ₁).1.le (hβ_mem ψ₂).1.le,
          min_le_of_left_le (hβ_mem ψ₁).2.le⟩
      have hmax_mem : max (β ψ₁) (β ψ₂) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
        exact ⟨le_max_of_le_left (hβ_mem ψ₁).1.le,
          max_le (hβ_mem ψ₁).2.le (hβ_mem ψ₂).2.le⟩
      have hdiff_F : ∀ b ∈ Set.Icc (min (β ψ₁) (β ψ₂)) (max (β ψ₁) (β ψ₂)),
          HasDerivAt (twoHarmonicSmallF r g2 ψ₂)
            (Real.cos b - 4 * r * Real.cos ψ₂ * Real.sin (g2 - 2 * b)) b :=
        fun b _ ↦ twoHarmonicSmallF_deriv r g2 ψ₂ b
      have hmvt : ∃ c ∈ Set.Ioo (min (β ψ₁) (β ψ₂)) (max (β ψ₁) (β ψ₂)),
          (Real.cos c - 4 * r * Real.cos ψ₂ * Real.sin (g2 - 2 * c)) *
              (max (β ψ₁) (β ψ₂) - min (β ψ₁) (β ψ₂)) =
            twoHarmonicSmallF r g2 ψ₂ (max (β ψ₁) (β ψ₂)) -
              twoHarmonicSmallF r g2 ψ₂ (min (β ψ₁) (β ψ₂)) := by
        have hcont : ContinuousOn (twoHarmonicSmallF r g2 ψ₂)
            (Set.Icc (min (β ψ₁) (β ψ₂)) (max (β ψ₁) (β ψ₂))) := by
          refine Continuous.continuousOn ?_
          unfold twoHarmonicSmallF
          fun_prop
        exact exists_hasDerivAt_eq_slope (twoHarmonicSmallF r g2 ψ₂) _ (min_lt_max.mpr hne)
          hcont (fun b hb ↦ twoHarmonicSmallF_deriv r g2 ψ₂ b)
          |>.imp fun c ⟨hc, hslope⟩ ↦ ⟨hc, by
            have hne_mm : max (β ψ₁) (β ψ₂) - min (β ψ₁) (β ψ₂) ≠ 0 :=
              sub_ne_zero.mpr (min_lt_max.mpr hne).ne'
            field_simp [hne_mm] at hslope
            linarith⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := hmvt
      have hc_Icc : c ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) :=
        ⟨hmin_mem.1.trans hc_mem.1.le, hc_mem.2.le.trans hmax_mem.2⟩
      have hc_der : 1 / 2 ≤ Real.cos c - 4 * r * Real.cos ψ₂ * Real.sin (g2 - 2 * c) := by
        have hg := twoHarmonicSmallF_deriv_ge (r := r) (g2 := g2) (ψ := ψ₂) hr16 hc_Icc
        rw [(twoHarmonicSmallF_deriv r g2 ψ₂ c).deriv] at hg
        linarith
      have hgap : |twoHarmonicSmallF r g2 ψ₂ (max (β ψ₁) (β ψ₂)) -
          twoHarmonicSmallF r g2 ψ₂ (min (β ψ₁) (β ψ₂))| ≤ 2 * |r| * |ψ₁ - ψ₂| := by
        have hF1 : twoHarmonicSmallF r g2 ψ₂ (β ψ₂) = 0 := hβ_eq ψ₂
        have hF2 : |twoHarmonicSmallF r g2 ψ₂ (β ψ₁)| ≤ 2 * |r| * |ψ₁ - ψ₂| := by
          have hsub : twoHarmonicSmallF r g2 ψ₂ (β ψ₁) =
              twoHarmonicSmallF r g2 ψ₂ (β ψ₁) - twoHarmonicSmallF r g2 ψ₁ (β ψ₁) := by
            rw [hβ_eq ψ₁, sub_zero]
          rw [hsub]
          have halg : twoHarmonicSmallF r g2 ψ₂ (β ψ₁) - twoHarmonicSmallF r g2 ψ₁ (β ψ₁) =
              -2 * r * (Real.cos ψ₂ - Real.cos ψ₁) * Real.cos (g2 - 2 * β ψ₁) := by
            dsimp only [twoHarmonicSmallF]; ring
          rw [halg, abs_mul, abs_mul, abs_mul]
          have hcos_lip : |Real.cos ψ₂ - Real.cos ψ₁| ≤ |ψ₁ - ψ₂| := by
            simpa [abs_sub_comm] using Real.abs_cos_sub_cos_le ψ₂ ψ₁
          calc
            |(-2 : ℝ)| * |r| * |Real.cos ψ₂ - Real.cos ψ₁| * |Real.cos (g2 - 2 * β ψ₁)|
                = 2 * |r| * |Real.cos ψ₂ - Real.cos ψ₁| * |Real.cos (g2 - 2 * β ψ₁)| := by
                  rw [show |(-2 : ℝ)| = 2 by norm_num]
            _ ≤ 2 * |r| * |ψ₁ - ψ₂| * 1 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hcos_lip (by positivity))
                  (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
            _ = 2 * |r| * |ψ₁ - ψ₂| := by ring
        rcases le_total (β ψ₁) (β ψ₂) with hle | hle
        · rw [max_eq_right hle, min_eq_left hle, hF1, zero_sub, abs_neg]
          exact hF2
        · rw [max_eq_left hle, min_eq_right hle, hF1, sub_zero]
          exact hF2
      have hmm_eq : max (β ψ₁) (β ψ₂) - min (β ψ₁) (β ψ₂) = |β ψ₁ - β ψ₂| := by
        rcases le_total (β ψ₁) (β ψ₂) with hle | hle
        · rw [max_eq_right hle, min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        · rw [max_eq_left hle, min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hmul_abs :
          (1 / 2 : ℝ) * |β ψ₁ - β ψ₂| ≤
            |(Real.cos c - 4 * r * Real.cos ψ₂ * Real.sin (g2 - 2 * c)) *
              (max (β ψ₁) (β ψ₂) - min (β ψ₁) (β ψ₂))| := by
        rw [abs_mul, hmm_eq, abs_abs,
          abs_of_pos (by linarith : 0 < Real.cos c - 4 * r * Real.cos ψ₂ * Real.sin (g2 - 2 * c))]
        exact mul_le_mul_of_nonneg_right hc_der (abs_nonneg _)
      have hα_eq : |αCurve ψ₁ - αCurve ψ₂| = |β ψ₁ - β ψ₂| := by
        simp only [αCurve, show Real.pi / 2 - β ψ₁ - (Real.pi / 2 - β ψ₂) = -(β ψ₁ - β ψ₂) by
          ring, abs_neg]
      rw [hc_eq] at hmul_abs
      rw [hα_eq]
      linarith
  have hcont : Continuous αCurve := by
    rw [Metric.continuous_iff]
    intro ψ₀ ε hε
    have hL_pos : 0 < 4 * |r| := by positivity
    refine ⟨ε / (4 * |r|), div_pos hε hL_pos, fun ψ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc
      |αCurve ψ - αCurve ψ₀| ≤ 4 * |r| * |ψ - ψ₀| := hlip ψ ψ₀
      _ < 4 * |r| * (ε / (4 * |r|)) := mul_lt_mul_of_pos_left hdist hL_pos
      _ = ε := mul_div_cancel₀ _ hL_pos.ne'
  have hzero_pd : ∀ ψ : ℝ,
      phaseDiffField 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) (αCurve ψ) ψ = 0 := by
    intro ψ
    rw [twoHarmonic_phaseDiffField_eq]
    have hF : Real.cos (αCurve ψ) + 2 * r * Real.cos ψ * Real.cos (2 * αCurve ψ + g2) =
        twoHarmonicSmallF r g2 ψ (β ψ) := by
      dsimp only [αCurve, twoHarmonicSmallF]
      rw [Real.cos_pi_div_two_sub, show 2 * (Real.pi / 2 - β ψ) + g2 =
        (g2 - 2 * β ψ) + Real.pi by ring, Real.cos_add_pi]
      ring
    rw [hF, hβ_eq ψ, mul_zero]
  have hderiv_F_pos : ∀ ψ b : ℝ, b ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) →
      0 < Real.cos b - 4 * r * Real.cos ψ * Real.sin (g2 - 2 * b) := fun ψ b hb ↦ by
    have hge := twoHarmonicSmallF_deriv_ge (r := r) (g2 := g2) (ψ := ψ) hr16 hb
    rw [(twoHarmonicSmallF_deriv r g2 ψ b).deriv] at hge
    linarith
  have hcrit0_eq :
      critD1Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) (αCurve 0) = 0 := by
    rw [twoHarmonic_critD1Zero_eq]
    have h0 := hβ_eq 0
    dsimp only [αCurve, twoHarmonicSmallF] at h0 ⊢
    rw [Real.cos_zero, mul_one] at h0
    rw [Real.cos_pi_div_two_sub, show 2 * (Real.pi / 2 - β 0) + g2 =
      (g2 - 2 * β 0) + Real.pi by ring, Real.cos_add_pi]
    linarith
  have hcritPi_eq :
      critD1Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) (αCurve Real.pi) = 0 := by
    rw [twoHarmonic_critD1Pi_eq]
    have hp := hβ_eq Real.pi
    dsimp only [αCurve, twoHarmonicSmallF] at hp ⊢
    rw [Real.cos_pi, mul_neg_one] at hp
    rw [Real.cos_pi_div_two_sub, show 2 * (Real.pi / 2 - β Real.pi) + g2 =
      (g2 - 2 * β Real.pi) + Real.pi by ring, Real.cos_add_pi]
    linarith
  have hderiv_crit0_pos :
      0 < deriv (critD1Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0)) (αCurve 0) := by
    have hd : HasDerivAt (critD1Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0))
        (Real.sin (αCurve 0) + 4 * r * Real.sin (2 * αCurve 0 + g2)) (αCurve 0) := by
      rw [show critD1Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) =
          fun α ↦ -(Real.cos α + 2 * r * Real.cos (2 * α + g2)) from
        funext (twoHarmonic_critD1Zero_eq r g2)]
      have h1 := Real.hasDerivAt_cos (αCurve 0)
      have h2 : HasDerivAt (fun α ↦ Real.cos (2 * α + g2))
          (-2 * Real.sin (2 * αCurve 0 + g2)) (αCurve 0) :=
        ((((hasDerivAt_id' _).const_mul 2).add_const g2).cos).congr_deriv (by ring)
      exact (h1.add (h2.const_mul (2 * r))).neg.congr_deriv (by ring)
    rw [hd.deriv]
    have htrig : Real.sin (αCurve 0) + 4 * r * Real.sin (2 * αCurve 0 + g2) =
        Real.cos (β 0) - 4 * r * Real.cos 0 * Real.sin (g2 - 2 * β 0) := by
      dsimp only [αCurve]
      rw [Real.sin_pi_div_two_sub, Real.cos_zero, mul_one,
        show 2 * (Real.pi / 2 - β 0) + g2 = (g2 - 2 * β 0) + Real.pi by ring, Real.sin_add_pi]
      ring
    rw [htrig]
    exact hderiv_F_pos 0 (β 0) ⟨(hβ_mem 0).1.le, (hβ_mem 0).2.le⟩
  have hderiv_critPi_neg :
      deriv (critD1Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0))
        (αCurve Real.pi) < 0 := by
    have hd : HasDerivAt (critD1Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0))
        (-Real.sin (αCurve Real.pi) + 4 * r * Real.sin (2 * αCurve Real.pi + g2))
        (αCurve Real.pi) := by
      rw [show critD1Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) =
          fun α ↦ Real.cos α - 2 * r * Real.cos (2 * α + g2) from
        funext (twoHarmonic_critD1Pi_eq r g2)]
      have h1 := Real.hasDerivAt_cos (αCurve Real.pi)
      have h2 : HasDerivAt (fun α ↦ Real.cos (2 * α + g2))
          (-2 * Real.sin (2 * αCurve Real.pi + g2)) (αCurve Real.pi) :=
        ((((hasDerivAt_id' _).const_mul 2).add_const g2).cos).congr_deriv (by ring)
      exact (h1.sub (h2.const_mul (2 * r))).congr_deriv (by ring)
    rw [hd.deriv]
    have htrig : -Real.sin (αCurve Real.pi) + 4 * r * Real.sin (2 * αCurve Real.pi + g2) =
        -(Real.cos (β Real.pi) - 4 * r * Real.cos Real.pi * Real.sin (g2 - 2 * β Real.pi)) := by
      dsimp only [αCurve]
      rw [Real.sin_pi_div_two_sub, Real.cos_pi, mul_neg_one,
        show 2 * (Real.pi / 2 - β Real.pi) + g2 = (g2 - 2 * β Real.pi) + Real.pi by ring,
        Real.sin_add_pi]
      ring
    rw [htrig]
    exact neg_neg_of_pos (hderiv_F_pos Real.pi (β Real.pi)
      ⟨(hβ_mem Real.pi).1.le, (hβ_mem Real.pi).2.le⟩)
  have hc30_eq :
      critD3Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) (αCurve 0) =
        -(r * Real.cos (g2 - 2 * β 0)) := by
    rw [twoHarmonic_critD3Zero_eq]
    have h0 := hβ_eq 0
    dsimp only [αCurve, twoHarmonicSmallF] at h0 ⊢
    rw [Real.cos_zero, mul_one] at h0
    rw [Real.cos_pi_div_two_sub, show 2 * (Real.pi / 2 - β 0) + g2 =
      (g2 - 2 * β 0) + Real.pi by ring, Real.cos_add_pi]
    linarith
  have hc3Pi_eq :
      critD3Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) (αCurve Real.pi) =
        -(r * Real.cos (g2 - 2 * β Real.pi)) := by
    rw [twoHarmonic_critD3Pi_eq]
    have hp := hβ_eq Real.pi
    dsimp only [αCurve, twoHarmonicSmallF] at hp ⊢
    rw [Real.cos_pi, mul_neg_one] at hp
    rw [Real.cos_pi_div_two_sub, show 2 * (Real.pi / 2 - β Real.pi) + g2 =
      (g2 - 2 * β Real.pi) + Real.pi by ring, Real.cos_add_pi]
    linarith
  have hsign0 := cos_sub_two_beta_same_sign hg2 hr (hβ_mem 0) (hβ_eq 0)
  have hsignPi := cos_sub_two_beta_same_sign hg2 hr (hβ_mem Real.pi) (hβ_eq Real.pi)
  have hmem_pi : ∀ ψ : ℝ, αCurve ψ ∈ Set.Ioo 0 Real.pi := fun ψ ↦ by
    have hpi := Real.pi_gt_three
    dsimp only [αCurve]
    exact ⟨by linarith [(hβ_mem ψ).2], by linarith [(hβ_mem ψ).1]⟩
  refine ⟨αCurve, hcont, fun ψ ↦ ⟨⟨by dsimp only [αCurve]; linarith [(hβ_mem ψ).2],
      by dsimp only [αCurve]; linarith [(hβ_mem ψ).1]⟩,
      hzero_pd ψ⟩, fun ψ hψ ↦ ⟨?_, ?_⟩, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [(hasDerivAt_twoHarmonic_alpha r g2 (αCurve ψ) ψ).deriv]
    have hsin_psi : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2
    have htrig : Real.sin (αCurve ψ) + 4 * r * Real.cos ψ * Real.sin (2 * αCurve ψ + g2) =
        Real.cos (β ψ) - 4 * r * Real.cos ψ * Real.sin (g2 - 2 * β ψ) := by
      dsimp only [αCurve]
      rw [Real.sin_pi_div_two_sub, show 2 * (Real.pi / 2 - β ψ) + g2 =
        (g2 - 2 * β ψ) + Real.pi by ring, Real.sin_add_pi]
      ring
    rw [htrig]
    exact mul_pos hsin_psi (hderiv_F_pos ψ (β ψ) ⟨(hβ_mem ψ).1.le, (hβ_mem ψ).2.le⟩)
  · have heq :
        phaseDiffField 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) (αCurve ψ) =
          fun y ↦
            -Real.cos (αCurve ψ) * Real.sin y -
              r * Real.cos (2 * αCurve ψ + g2) * Real.sin (2 * y) := by
      ext y
      rw [twoHarmonic_phaseDiffField_eq, Real.sin_two_mul]
      ring
    have hd :
        HasDerivAt
          (phaseDiffField 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0) (αCurve ψ))
          (-Real.cos (αCurve ψ) * Real.cos ψ -
            2 * r * Real.cos (2 * αCurve ψ + g2) * Real.cos (2 * ψ)) ψ := by
      rw [heq]
      have h1 := (Real.hasDerivAt_sin ψ).const_mul (-Real.cos (αCurve ψ))
      have h2 : HasDerivAt (fun y ↦ Real.sin (2 * y)) (2 * Real.cos (2 * ψ)) ψ :=
        (((hasDerivAt_id' ψ).const_mul 2).sin).congr_deriv (by ring)
      exact (h1.sub (h2.const_mul (r * Real.cos (2 * αCurve ψ + g2)))).congr_deriv (by ring)
    rw [hd.deriv]
    have hcos_eq : Real.cos (αCurve ψ) =
        -2 * r * Real.cos ψ * Real.cos (2 * αCurve ψ + g2) := by
      have hp := hβ_eq ψ
      dsimp only [αCurve, twoHarmonicSmallF] at hp ⊢
      rw [Real.cos_pi_div_two_sub, show 2 * (Real.pi / 2 - β ψ) + g2 =
        (g2 - 2 * β ψ) + Real.pi by ring, Real.cos_add_pi]
      linarith
    have hsub :
        -Real.cos (αCurve ψ) * Real.cos ψ -
            2 * r * Real.cos (2 * αCurve ψ + g2) * Real.cos (2 * ψ) =
          -2 * r * Real.cos (g2 - 2 * β ψ) * Real.sin ψ ^ 2 := by
      rw [hcos_eq, show 2 * αCurve ψ + g2 = (g2 - 2 * β ψ) + Real.pi by dsimp [αCurve]; ring,
        Real.cos_add_pi, Real.cos_two_mul ψ]
      have hsin2 : 1 - Real.cos ψ ^ 2 = Real.sin ψ ^ 2 := by linarith [Real.sin_sq_add_cos_sq ψ]
      calc
        -(-2 * r * Real.cos ψ * -Real.cos (g2 - 2 * β ψ)) * Real.cos ψ -
            2 * r * -Real.cos (g2 - 2 * β ψ) * (2 * Real.cos ψ ^ 2 - 1) =
          -2 * r * Real.cos (g2 - 2 * β ψ) * (1 - Real.cos ψ ^ 2) := by ring
        _ = -2 * r * Real.cos (g2 - 2 * β ψ) * Real.sin ψ ^ 2 := by rw [hsin2]
    rw [hsub]
    have hsign_ψ := cos_sub_two_beta_same_sign hg2 hr (hβ_mem ψ) (hβ_eq ψ)
    have hcos_ne : Real.cos (g2 - 2 * β ψ) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hsign_ψ; exact lt_irrefl 0 hsign_ψ
    have hsin_ne : Real.sin ψ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hψ.1 hψ.2).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr0) hcos_ne) (pow_ne_zero 2 hsin_ne)
  · have hc0_neg : critD3Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0)
        (αCurve 0) < 0 := by
      rw [hc30_eq, neg_lt_zero]
      have hprod : 0 < (r * Real.cos g2) * (Real.cos g2 * Real.cos (g2 - 2 * β 0)) :=
        mul_pos hpos hsign0
      have hsq : 0 < Real.cos g2 ^ 2 := sq_pos_of_ne_zero hg2
      have heq : (r * Real.cos g2) * (Real.cos g2 * Real.cos (g2 - 2 * β 0)) =
          (r * Real.cos (g2 - 2 * β 0)) * Real.cos g2 ^ 2 := by ring
      rw [heq] at hprod
      exact (mul_pos_iff_of_pos_right hsq).mp hprod
    have hcPi_neg : critD3Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0)
        (αCurve Real.pi) < 0 := by
      rw [hc3Pi_eq, neg_lt_zero]
      have hprod : 0 < (r * Real.cos g2) * (Real.cos g2 * Real.cos (g2 - 2 * β Real.pi)) :=
        mul_pos hpos hsignPi
      have hsq : 0 < Real.cos g2 ^ 2 := sq_pos_of_ne_zero hg2
      have heq : (r * Real.cos g2) * (Real.cos g2 * Real.cos (g2 - 2 * β Real.pi)) =
          (r * Real.cos (g2 - 2 * β Real.pi)) * Real.cos g2 ^ 2 := by ring
      rw [heq] at hprod
      exact (mul_pos_iff_of_pos_right hsq).mp hprod
    exact ⟨(hasSupercriticalInPhase_iff _ _ _ _).mpr ⟨hmem_pi 0, hcrit0_eq, hderiv_crit0_pos.ne',
        hc0_neg⟩,
      (hasSupercriticalAntiPhase_iff _ _ _ _).mpr ⟨hmem_pi Real.pi, hcritPi_eq,
        hderiv_critPi_neg.ne, hcPi_neg⟩⟩
  · have hc0_pos : 0 < critD3Zero 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0)
        (αCurve 0) := by
      rw [hc30_eq, neg_pos]
      have hprod : (r * Real.cos g2) * (Real.cos g2 * Real.cos (g2 - 2 * β 0)) < 0 :=
        mul_neg_of_neg_of_pos hneg hsign0
      have hsq : 0 < Real.cos g2 ^ 2 := sq_pos_of_ne_zero hg2
      have heq : (r * Real.cos g2) * (Real.cos g2 * Real.cos (g2 - 2 * β 0)) =
          (r * Real.cos (g2 - 2 * β 0)) * Real.cos g2 ^ 2 := by ring
      rw [heq] at hprod
      by_contra hle
      have : 0 ≤ (r * Real.cos (g2 - 2 * β 0)) * Real.cos g2 ^ 2 :=
        mul_nonneg (not_lt.mp hle) hsq.le
      linarith
    have hcPi_pos : 0 < critD3Pi 2 (threeHarmonicAmps r 0) (threeHarmonicShifts g2 0)
        (αCurve Real.pi) := by
      rw [hc3Pi_eq, neg_pos]
      have hprod : (r * Real.cos g2) * (Real.cos g2 * Real.cos (g2 - 2 * β Real.pi)) < 0 :=
        mul_neg_of_neg_of_pos hneg hsignPi
      have hsq : 0 < Real.cos g2 ^ 2 := sq_pos_of_ne_zero hg2
      have heq : (r * Real.cos g2) * (Real.cos g2 * Real.cos (g2 - 2 * β Real.pi)) =
          (r * Real.cos (g2 - 2 * β Real.pi)) * Real.cos g2 ^ 2 := by ring
      rw [heq] at hprod
      by_contra hle
      have : 0 ≤ (r * Real.cos (g2 - 2 * β Real.pi)) * Real.cos g2 ^ 2 :=
        mul_nonneg (not_lt.mp hle) hsq.le
      linarith
    exact ⟨(hasSubcriticalInPhase_iff _ _ _ _).mpr ⟨hmem_pi 0, hcrit0_eq, hderiv_crit0_pos.ne',
        hc0_pos⟩,
      (hasSubcriticalAntiPhase_iff _ _ _ _).mpr ⟨hmem_pi Real.pi, hcritPi_eq,
        hderiv_critPi_neg.ne, hcPi_pos⟩⟩

/-- Necessity counterexample (1/2) for unrestricted `GoingStrong_FINAL.tex:287`: at $(r, \gamma_2)
= (1, \pi/2)$ ($a_2 = 1 \neq 0$), $\alpha = \pi/2$ is a degenerate vertical branch of equilibria
along which `critD3Zero` and `critD3Pi` both vanish, yielding neither supercritical nor
subcritical pitchfork bifurcations. -/
theorem erratum_twoHarmonic_vertical_at_pi_div_two :
    let a := threeHarmonicAmps 1 0
    let γ := threeHarmonicShifts (Real.pi / 2) 0
    a 2 ≠ 0 ∧
      (∀ ψ : ℝ, phaseDiffField 2 a γ (Real.pi / 2) ψ = 0) ∧
      critD1Zero 2 a γ (Real.pi / 2) = 0 ∧
      critD3Zero 2 a γ (Real.pi / 2) = 0 ∧
      critD1Pi 2 a γ (Real.pi / 2) = 0 ∧
      critD3Pi 2 a γ (Real.pi / 2) = 0 ∧
      ¬ HasSupercriticalInPhase 2 a γ (Real.pi / 2) ∧
      ¬ HasSubcriticalInPhase 2 a γ (Real.pi / 2) ∧
      ¬ HasSupercriticalAntiPhase 2 a γ (Real.pi / 2) ∧
      ¬ HasSubcriticalAntiPhase 2 a γ (Real.pi / 2) := by
  dsimp only
  have ha2 : threeHarmonicAmps 1 0 2 = 1 := by simp
  have hcos : Real.cos (2 * (Real.pi / 2) + Real.pi / 2) = 0 := by
    rw [show 2 * (Real.pi / 2) + Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hpf : ∀ ψ : ℝ,
      phaseDiffField 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts (Real.pi / 2) 0)
        (Real.pi / 2) ψ = 0 := fun ψ ↦ by
    rw [twoHarmonic_phaseDiffField_eq, Real.cos_pi_div_two, hcos]
    ring
  have hd1z :
      critD1Zero 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts (Real.pi / 2) 0)
        (Real.pi / 2) = 0 := by
    rw [twoHarmonic_critD1Zero_eq, Real.cos_pi_div_two, hcos]; ring
  have hd3z :
      critD3Zero 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts (Real.pi / 2) 0)
        (Real.pi / 2) = 0 := by
    rw [twoHarmonic_critD3Zero_eq, Real.cos_pi_div_two, hcos]; ring
  have hd1p :
      critD1Pi 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts (Real.pi / 2) 0)
        (Real.pi / 2) = 0 := by
    rw [twoHarmonic_critD1Pi_eq, Real.cos_pi_div_two, hcos]; ring
  have hd3p :
      critD3Pi 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts (Real.pi / 2) 0)
        (Real.pi / 2) = 0 := by
    rw [twoHarmonic_critD3Pi_eq, Real.cos_pi_div_two, hcos]; ring
  refine ⟨by rw [ha2]; norm_num, hpf, hd1z, hd3z, hd1p, hd3p, ?_, ?_, ?_, ?_⟩
  · intro h; rw [hasSupercriticalInPhase_iff] at h; linarith [h.2.2.2, hd3z]
  · intro h; rw [hasSubcriticalInPhase_iff] at h; linarith [h.2.2.2, hd3z]
  · intro h; rw [hasSupercriticalAntiPhase_iff] at h; linarith [h.2.2.2, hd3p]
  · intro h; rw [hasSubcriticalAntiPhase_iff] at h; linarith [h.2.2.2, hd3p]

/-- Necessity counterexample (2/2) for unrestricted `GoingStrong_FINAL.tex:287`: even when
$\cos\gamma_2 \neq 0$, at $r = 1$ and $\gamma_2 = \pi/2 - 1/10$ the two-harmonic model admits a
subcritical in-phase bifurcation at $\alpha_0 \in (\pi/2, \pi/2 + 1/10)$ and a supercritical
anti-phase bifurcation at $\alpha_\pi \in (\pi/2, \pi/2 + 1/10)$ (opposite criticalities). -/
theorem erratum_twoHarmonic_opposite_criticality :
    let a := threeHarmonicAmps 1 0
    let g2 := Real.pi / 2 - 1 / 10
    let γ := threeHarmonicShifts g2 0
    a 2 ≠ 0 ∧ Real.cos g2 ≠ 0 ∧
      ∃ α₀ ∈ Set.Ioo (Real.pi / 2) (Real.pi / 2 + 1 / 10),
        ∃ απ ∈ Set.Ioo (Real.pi / 2) (Real.pi / 2 + 1 / 10),
          HasSubcriticalInPhase 2 a γ α₀ ∧ HasSupercriticalAntiPhase 2 a γ απ := by
  dsimp only
  let g2 : ℝ := Real.pi / 2 - 1 / 10
  have ha2 : threeHarmonicAmps 1 0 2 = 1 := by simp
  have hsin10_pos : 0 < Real.sin (1 / 10) := Real.sin_pos_of_pos_of_lt_pi
    (by norm_num) (by linarith [Real.pi_gt_three])
  have hcos_g2 : Real.cos g2 ≠ 0 := by
    dsimp only [g2]
    rw [Real.cos_pi_div_two_sub]
    exact hsin10_pos.ne'
  have hz_eq : ∀ δ : ℝ,
      critD1Zero 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0) (Real.pi / 2 + δ) =
        Real.sin δ - 2 * Real.sin (2 * δ - 1 / 10) := fun δ ↦ by
    rw [twoHarmonic_critD1Zero_eq]
    have h1 : Real.cos (Real.pi / 2 + δ) = -Real.sin δ := by
      rw [show Real.pi / 2 + δ = Real.pi / 2 - (-δ) by ring, Real.cos_pi_div_two_sub,
        Real.sin_neg]
    have h2 : Real.cos (2 * (Real.pi / 2 + δ) + g2) = Real.sin (2 * δ - 1 / 10) := by
      dsimp only [g2]
      rw [show 2 * (Real.pi / 2 + δ) + (Real.pi / 2 - 1 / 10) =
          Real.pi / 2 - (-(2 * δ - 1 / 10 + Real.pi)) by ring,
        Real.cos_pi_div_two_sub, Real.sin_neg, Real.sin_add_pi, neg_neg]
    rw [h1, h2]; ring
  have hp_eq : ∀ δ : ℝ,
      critD1Pi 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0) (Real.pi / 2 + δ) =
        -Real.sin δ - 2 * Real.sin (2 * δ - 1 / 10) := fun δ ↦ by
    rw [twoHarmonic_critD1Pi_eq]
    have h1 : Real.cos (Real.pi / 2 + δ) = -Real.sin δ := by
      rw [show Real.pi / 2 + δ = Real.pi / 2 - (-δ) by ring, Real.cos_pi_div_two_sub,
        Real.sin_neg]
    have h2 : Real.cos (2 * (Real.pi / 2 + δ) + g2) = Real.sin (2 * δ - 1 / 10) := by
      dsimp only [g2]
      rw [show 2 * (Real.pi / 2 + δ) + (Real.pi / 2 - 1 / 10) =
          Real.pi / 2 - (-(2 * δ - 1 / 10 + Real.pi)) by ring,
        Real.cos_pi_div_two_sub, Real.sin_neg, Real.sin_add_pi, neg_neg]
    rw [h1, h2]; ring
  have hz0 : 0 < critD1Zero 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0)
      (Real.pi / 2 + 0) := by
    rw [hz_eq]
    simp only [mul_zero, zero_sub, Real.sin_zero, Real.sin_neg]
    linarith [hsin10_pos]
  have hz0' : 0 < critD1Zero 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0)
      (Real.pi / 2) := by
    simpa using hz0
  have hz1 : critD1Zero 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0)
      (Real.pi / 2 + 1 / 10) < 0 := by
    rw [hz_eq]
    have harg : (2 * (1 / 10 : ℝ) - 1 / 10) = 1 / 10 := by norm_num
    rw [harg]; linarith
  have hp0 : 0 < critD1Pi 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0)
      (Real.pi / 2 + 0) := by
    rw [hp_eq]
    simp only [mul_zero, zero_sub, Real.sin_zero, Real.sin_neg]
    linarith [hsin10_pos]
  have hp0' : 0 < critD1Pi 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0)
      (Real.pi / 2) := by
    simpa using hp0
  have hp1 : critD1Pi 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0)
      (Real.pi / 2 + 1 / 10) < 0 := by
    rw [hp_eq]
    have harg : (2 * (1 / 10 : ℝ) - 1 / 10) = 1 / 10 := by norm_num
    rw [harg]; linarith
  have hcont_z : ContinuousOn
      (critD1Zero 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0))
      (Set.Icc (Real.pi / 2) (Real.pi / 2 + 1 / 10)) := by
    refine Continuous.continuousOn ?_
    rw [show critD1Zero 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0) =
        fun α ↦ -(Real.cos α + 2 * 1 * Real.cos (2 * α + g2)) from
      funext (twoHarmonic_critD1Zero_eq 1 g2)]
    fun_prop
  have hcont_p : ContinuousOn
      (critD1Pi 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0))
      (Set.Icc (Real.pi / 2) (Real.pi / 2 + 1 / 10)) := by
    refine Continuous.continuousOn ?_
    rw [show critD1Pi 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0) =
        fun α ↦ Real.cos α - 2 * 1 * Real.cos (2 * α + g2) from
      funext (twoHarmonic_critD1Pi_eq 1 g2)]
    fun_prop
  obtain ⟨α₀, hα₀_Icc, hα₀_eq⟩ := intermediate_value_Icc'
    (by linarith : Real.pi / 2 ≤ Real.pi / 2 + 1 / 10) hcont_z
    ⟨hz1.le, hz0'.le⟩
  obtain ⟨απ, hαπ_Icc, hαπ_eq⟩ := intermediate_value_Icc'
    (by linarith : Real.pi / 2 ≤ Real.pi / 2 + 1 / 10) hcont_p
    ⟨hp1.le, hp0'.le⟩
  have hα₀_Ioo : α₀ ∈ Set.Ioo (Real.pi / 2) (Real.pi / 2 + 1 / 10) :=
    ⟨lt_of_le_of_ne hα₀_Icc.1 fun h ↦ by linarith [h ▸ hα₀_eq, hz0'],
      lt_of_le_of_ne hα₀_Icc.2 fun h ↦ by linarith [h ▸ hα₀_eq, hz1]⟩
  have hαπ_Ioo : απ ∈ Set.Ioo (Real.pi / 2) (Real.pi / 2 + 1 / 10) :=
    ⟨lt_of_le_of_ne hαπ_Icc.1 fun h ↦ by linarith [h ▸ hαπ_eq, hp0'],
      lt_of_le_of_ne hαπ_Icc.2 fun h ↦ by linarith [h ▸ hαπ_eq, hp1]⟩
  have hα₀_pi : α₀ ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [hα₀_Ioo.1, Real.pi_pos], by linarith [hα₀_Ioo.2, Real.pi_gt_three]⟩
  have hαπ_pi : απ ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [hαπ_Ioo.1, Real.pi_pos], by linarith [hαπ_Ioo.2, Real.pi_gt_three]⟩
  have hder0 : deriv (critD1Zero 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0)) α₀ < 0 := by
    have hd : HasDerivAt (critD1Zero 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0))
        (Real.sin α₀ + 4 * Real.sin (2 * α₀ + g2)) α₀ := by
      rw [show critD1Zero 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0) =
          fun α ↦ -(Real.cos α + 2 * Real.cos (2 * α + g2)) by
        ext α; rw [twoHarmonic_critD1Zero_eq]; ring]
      have h1 := Real.hasDerivAt_cos α₀
      have h2 : HasDerivAt (fun α ↦ Real.cos (2 * α + g2)) (-2 * Real.sin (2 * α₀ + g2)) α₀ :=
        ((((hasDerivAt_id' _).const_mul 2).add_const g2).cos).congr_deriv (by ring)
      have hsum := (h1.add (h2.const_mul 2)).neg
      exact hsum.congr_deriv (by ring)
    rw [hd.deriv]
    let δ₀ := α₀ - Real.pi / 2
    have hδ₀ : δ₀ ∈ Set.Ioo 0 (1 / 10) := by
      dsimp only [δ₀]
      exact ⟨by linarith [hα₀_Ioo.1], by linarith [hα₀_Ioo.2]⟩
    have h1 : Real.sin α₀ = Real.cos δ₀ := by
      rw [show α₀ = Real.pi / 2 - (-δ₀) by dsimp [δ₀]; ring, Real.sin_pi_div_two_sub,
        Real.cos_neg]
    have h2 : Real.sin (2 * α₀ + g2) = -Real.cos (2 * δ₀ - 1 / 10) := by
      dsimp only [δ₀, g2]
      rw [show 2 * α₀ + (Real.pi / 2 - 1 / 10) =
          Real.pi / 2 - (-(2 * (α₀ - Real.pi / 2) - 1 / 10 + Real.pi)) by ring,
        Real.sin_pi_div_two_sub, Real.cos_neg, Real.cos_add_pi]
    have hcos_le : Real.cos δ₀ ≤ 1 := Real.cos_le_one _
    have hcos_ge : 1 - (1 / 10 : ℝ) ^ 2 / 2 ≤ Real.cos (2 * δ₀ - 1 / 10) := by
      have h1' := Real.one_sub_sq_div_two_le_cos (x := 2 * δ₀ - 1 / 10)
      have hsq : (2 * δ₀ - 1 / 10) ^ 2 ≤ (1 / 10) ^ 2 := by nlinarith [hδ₀.1, hδ₀.2]
      linarith
    rw [h1, h2]; linarith
  have hderPi : deriv (critD1Pi 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0)) απ < 0 := by
    have hd : HasDerivAt (critD1Pi 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0))
        (-Real.sin απ + 4 * Real.sin (2 * απ + g2)) απ := by
      rw [show critD1Pi 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0) =
          fun α ↦ Real.cos α - 2 * Real.cos (2 * α + g2) by
        ext α; rw [twoHarmonic_critD1Pi_eq]; ring]
      have h1 := Real.hasDerivAt_cos απ
      have h2 : HasDerivAt (fun α ↦ Real.cos (2 * α + g2)) (-2 * Real.sin (2 * απ + g2)) απ :=
        ((((hasDerivAt_id' _).const_mul 2).add_const g2).cos).congr_deriv (by ring)
      have hsum := h1.sub (h2.const_mul 2)
      exact hsum.congr_deriv (by ring)
    rw [hd.deriv]
    let δπ := απ - Real.pi / 2
    have hδπ : δπ ∈ Set.Ioo 0 (1 / 10) := by
      dsimp only [δπ]
      exact ⟨by linarith [hαπ_Ioo.1], by linarith [hαπ_Ioo.2]⟩
    have h1 : Real.sin απ = Real.cos δπ := by
      rw [show απ = Real.pi / 2 - (-δπ) by dsimp [δπ]; ring, Real.sin_pi_div_two_sub,
        Real.cos_neg]
    have h2 : Real.sin (2 * απ + g2) = -Real.cos (2 * δπ - 1 / 10) := by
      dsimp only [δπ, g2]
      rw [show 2 * απ + (Real.pi / 2 - 1 / 10) =
          Real.pi / 2 - (-(2 * (απ - Real.pi / 2) - 1 / 10 + Real.pi)) by ring,
        Real.sin_pi_div_two_sub, Real.cos_neg, Real.cos_add_pi]
    have hcos1_pos : 0 < Real.cos δπ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hδπ.1, Real.pi_pos], by linarith [hδπ.2, Real.pi_gt_three]⟩
    have hcos2_pos : 0 < Real.cos (2 * δπ - 1 / 10) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hδπ.1, Real.pi_gt_three], by linarith [hδπ.2, Real.pi_gt_three]⟩
    rw [h1, h2]; linarith
  have hc30_pos :
      0 < critD3Zero 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0) α₀ := by
    rw [twoHarmonic_critD1Zero_eq] at hα₀_eq
    rw [twoHarmonic_critD3Zero_eq]
    have hcos_neg : Real.cos α₀ < 0 := by
      rw [show α₀ = Real.pi / 2 - (-(α₀ - Real.pi / 2)) by ring, Real.cos_pi_div_two_sub,
        Real.sin_neg, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hα₀_Ioo.1])
        (by linarith [hα₀_Ioo.2, Real.pi_gt_three])
    linarith
  have hc3Pi_neg :
      critD3Pi 2 (threeHarmonicAmps 1 0) (threeHarmonicShifts g2 0) απ < 0 := by
    rw [twoHarmonic_critD1Pi_eq] at hαπ_eq
    rw [twoHarmonic_critD3Pi_eq]
    have hcos_neg : Real.cos απ < 0 := by
      rw [show απ = Real.pi / 2 - (-(απ - Real.pi / 2)) by ring, Real.cos_pi_div_two_sub,
        Real.sin_neg, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hαπ_Ioo.1])
        (by linarith [hαπ_Ioo.2, Real.pi_gt_three])
    linarith
  exact ⟨by rw [ha2]; norm_num, hcos_g2, α₀, hα₀_Ioo, απ, hαπ_Ioo,
    (hasSubcriticalInPhase_iff _ _ _ _).mpr ⟨hα₀_pi, hα₀_eq, hder0.ne, hc30_pos⟩,
    (hasSupercriticalAntiPhase_iff _ _ _ _).mpr ⟨hαπ_pi, hαπ_eq, hderPi.ne, hc3Pi_neg⟩⟩

end TwoHarmonicGeneralBranch

end Papers.arxiv_2402_16471
