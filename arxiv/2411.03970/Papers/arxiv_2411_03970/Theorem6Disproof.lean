module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Alberto Reyes Peña, Olimpio Hiroshi
   Miyagaki, Rodrigo da Silva Rodrigues, "Nonexistence results for a degenerate Goursat type
   Problem", arXiv:2411.03970 (v1), https://arxiv.org/abs/2411.03970. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03970.Pohozaev

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2411_03970.DomainStarShaped

/-!
# Theorem 6 Steps 4–5 Boundary Sign Disproof on `Ω₄` (`arXiv:2411.03970v1`)

Formalizes the vertex characteristic balance identity `domain3_BC_balance` and the explicit
smooth counterexample `theorem6_step4_disproof` refuting the `BC''` boundary integral sign claim
in Steps 4–5 of Theorem 6 (`arXiv:2411.03970v1`, `L1095–1102`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03970

open Complex Filter MeasureTheory Metric MixedTypePDE Set TauCeti TauCeti.Contour TauCeti.Green
open PaperLib.Green
open scoped Topology

private lemma hasDerivAt_abs_cube_div_three (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ (3 : ℝ) / 3) (r * |r|) r := by
  have hpow : (fun s : ℝ ↦ |s| ^ (3 : ℝ) / 3) = fun s : ℝ ↦ |s| ^ 3 / 3 := by
    ext s; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow]
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hev : (fun s : ℝ ↦ |s| ^ 3 / 3) =ᶠ[𝓝 r] fun s : ℝ ↦ -(s ^ 3 / 3) := by
      filter_upwards [isOpen_Iio.mem_nhds hr_neg] with s hs
      rw [abs_of_neg hs]; ring
    have hder : HasDerivAt (fun s : ℝ ↦ -(s ^ 3 / 3)) (-(r ^ 2)) r :=
      (((hasDerivAt_pow 3 r).div_const 3).neg).congr_deriv (by push_cast; ring)
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hr_neg]; ring
  · rw [zero_mul, hasDerivAt_iff_tendsto_slope, slope_fun_def]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have heq : (fun s : ℝ ↦ ‖(s - 0)⁻¹ • (|s| ^ 3 / 3 - |0| ^ 3 / 3)‖) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun s : ℝ ↦ |s| ^ 2 / 3 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [abs_zero, zero_pow (by norm_num), zero_div, sub_zero, sub_zero, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_div, abs_of_nonneg (pow_nonneg (abs_nonneg s) 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 3), show |s| ^ 3 = |s| * |s| ^ 2 by ring,
        mul_div_assoc', inv_mul_cancel_left₀ (abs_ne_zero.mpr hs)]
    have ht0 : Tendsto (fun s : ℝ ↦ |s| ^ 2 / 3) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using
        (((continuous_abs.pow 2).div_const 3).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
    exact ht0.congr' heq.symm
  · have hev : (fun s : ℝ ↦ |s| ^ 3 / 3) =ᶠ[𝓝 r] fun s : ℝ ↦ s ^ 3 / 3 := by
      filter_upwards [isOpen_Ioi.mem_nhds hr_pos] with s hs
      rw [abs_of_pos hs]
    have hder : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (r ^ 2) r :=
      ((hasDerivAt_pow 3 r).div_const 3).congr_deriv (by push_cast; ring)
    refine (hder.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hr_pos]; ring

private lemma contDiff_abs_cube_div_three : ContDiff ℝ 1 (fun s : ℝ ↦ |s| ^ (3 : ℝ) / 3) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_abs_cube_div_three r).differentiableAt, ?_⟩
  rw [show deriv (fun s : ℝ ↦ |s| ^ (3 : ℝ) / 3) = fun r : ℝ ↦ r * |r| from
    funext fun r ↦ (hasDerivAt_abs_cube_div_three r).deriv]
  exact continuous_id.mul continuous_abs

private lemma pohozaev_poly_arc_oneSub_eq' {m₁ m₂ : ℕ} {A B τ : ℝ} {γ : ℝ → ℂ}
    {u : ℂ → ℝ} {F : ℝ → ℝ}
    (hγ : ∀ s, γ s = ⟨A * (1 - s) ^ (m₁ + 2), B * (1 - s) ^ (m₂ + 2)⟩)
    (hA : A ≠ 0) (hu : DifferentiableAt ℝ u (γ τ))
    (hbal : -(((m₂ : ℝ) + 2) ^ 2 * B ^ (m₁ + 2)) = ((m₁ : ℝ) + 2) ^ 2 * A ^ (m₂ + 2)) :
    pohozaevIntegrand1 m₁ m₂ u γ τ + pohozaevIntegrand2 m₁ m₂ u F γ τ =
      (-(((m₂ : ℝ) + 2) * B ^ (m₁ + 1)) / (((m₁ : ℝ) + 2) * A)) *
        (2 * (1 - τ) ^ (m₁ + m₂ + m₁ * m₂ + 1) * (deriv (u ∘ γ) τ) ^ 2 -
          ((m₁ : ℝ) + m₂ + m₁ * m₂) * (1 - τ) ^ (m₁ + m₂ + m₁ * m₂) *
            u (γ τ) * deriv (u ∘ γ) τ) := by
  have hr : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) τ := (hasDerivAt_id τ).const_sub 1
  have hre : HasDerivAt (fun s ↦ (γ s).re) (-(((m₁ : ℝ) + 2) * A * (1 - τ) ^ (m₁ + 1))) τ :=
    ((((hasDerivAt_pow (m₁ + 2) (1 - τ)).comp τ hr).const_mul A).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [hγ])).congr_deriv (by push_cast; ring)
  have him : HasDerivAt (fun s ↦ (γ s).im) (-(((m₂ : ℝ) + 2) * B * (1 - τ) ^ (m₂ + 1))) τ :=
    ((((hasDerivAt_pow (m₂ + 2) (1 - τ)).comp τ hr).const_mul B).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [hγ])).congr_deriv (by push_cast; ring)
  have hγd : HasDerivAt γ
      ⟨-(((m₁ : ℝ) + 2) * A * (1 - τ) ^ (m₁ + 1)),
        -(((m₂ : ℝ) + 2) * B * (1 - τ) ^ (m₂ + 1))⟩ τ := by
    have hcomb := Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt τ (hre.prodMk him)
    exact (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      Complex.ext (by simp [hγ]) (by simp [hγ]))).congr_deriv (Complex.ext (by simp) (by simp))
  have hdec : (⟨-(((m₁ : ℝ) + 2) * A * (1 - τ) ^ (m₁ + 1)),
      -(((m₂ : ℝ) + 2) * B * (1 - τ) ^ (m₂ + 1))⟩ : ℂ) =
      (-(((m₁ : ℝ) + 2) * A * (1 - τ) ^ (m₁ + 1))) • (1 : ℂ) +
        (-(((m₂ : ℝ) + 2) * B * (1 - τ) ^ (m₂ + 1))) • Complex.I := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re,
        Complex.I_im] <;> ring
  have hdu : deriv (u ∘ γ) τ =
      (-(((m₁ : ℝ) + 2) * A * (1 - τ) ^ (m₁ + 1))) * fderiv ℝ u (γ τ) 1 +
        (-(((m₂ : ℝ) + 2) * B * (1 - τ) ^ (m₂ + 1))) * fderiv ℝ u (γ τ) Complex.I := by
    rw [(hu.hasFDerivAt.comp_hasDerivAt τ hγd).deriv, hdec, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
  have hflux : ((m₁ : ℝ) + 2) * A *
      fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
        (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) γ τ =
      -((m₂ : ℝ) + 2) * B ^ (m₁ + 1) * (1 - τ) ^ (m₁ + m₂ + m₁ * m₂) * deriv (u ∘ γ) τ := by
    have he1 : (1 - τ) ^ ((m₂ + 2) * m₁) * (1 - τ) ^ (m₂ + 1) =
        (1 - τ) ^ (m₁ + m₂ + m₁ * m₂) * (1 - τ) ^ (m₁ + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have he2 : (1 - τ) ^ ((m₁ + 2) * m₂) * (1 - τ) ^ (m₁ + 1) =
        (1 - τ) ^ (m₁ + m₂ + m₁ * m₂) * (1 - τ) ^ (m₂ + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; ring
    have hre' : (γ τ).re = A * (1 - τ) ^ (m₁ + 2) := by rw [hγ τ]
    have him' : (γ τ).im = B * (1 - τ) ^ (m₂ + 2) := by rw [hγ τ]
    rw [fluxFun_apply, gellerstedtFlux_re, gellerstedtFlux_im, hγd.deriv, hre', him', hdu]
    dsimp only
    calc ((m₁ : ℝ) + 2) * A *
          (-((B * (1 - τ) ^ (m₂ + 2)) ^ m₁) * fderiv ℝ u (γ τ) 1 *
              (-(((m₂ : ℝ) + 2) * B * (1 - τ) ^ (m₂ + 1))) -
            -((A * (1 - τ) ^ (m₁ + 2)) ^ m₂) * fderiv ℝ u (γ τ) Complex.I *
              (-(((m₁ : ℝ) + 2) * A * (1 - τ) ^ (m₁ + 1))))
        = ((m₁ : ℝ) + 2) * A * ((m₂ : ℝ) + 2) * (B ^ m₁ * B) *
              ((1 - τ) ^ ((m₂ + 2) * m₁) * (1 - τ) ^ (m₂ + 1)) * fderiv ℝ u (γ τ) 1 -
            ((m₁ : ℝ) + 2) ^ 2 * (A ^ m₂ * A ^ 2) *
              ((1 - τ) ^ ((m₁ + 2) * m₂) * (1 - τ) ^ (m₁ + 1)) * fderiv ℝ u (γ τ) Complex.I := by
          simp only [mul_pow, ← pow_mul]; ring
      _ = ((m₁ : ℝ) + 2) * A * ((m₂ : ℝ) + 2) * B ^ (m₁ + 1) *
              ((1 - τ) ^ (m₁ + m₂ + m₁ * m₂) * (1 - τ) ^ (m₁ + 1)) * fderiv ℝ u (γ τ) 1 -
            ((m₁ : ℝ) + 2) ^ 2 * A ^ (m₂ + 2) *
              ((1 - τ) ^ (m₁ + m₂ + m₁ * m₂) * (1 - τ) ^ (m₂ + 1)) *
              fderiv ℝ u (γ τ) Complex.I := by
          rw [← pow_succ, ← pow_add A m₂ 2, he1, he2]
      _ = ((m₁ : ℝ) + 2) * A * ((m₂ : ℝ) + 2) * B ^ (m₁ + 1) *
              ((1 - τ) ^ (m₁ + m₂ + m₁ * m₂) * (1 - τ) ^ (m₁ + 1)) * fderiv ℝ u (γ τ) 1 +
            ((m₂ : ℝ) + 2) ^ 2 * (B ^ (m₁ + 1) * B) *
              ((1 - τ) ^ (m₁ + m₂ + m₁ * m₂) * (1 - τ) ^ (m₂ + 1)) *
              fderiv ℝ u (γ τ) Complex.I := by
          rw [← hbal, ← pow_succ B (m₁ + 1)]; ring
      _ = _ := by ring
  have hm1 : ((m₁ : ℝ) + 2) * A ≠ 0 := mul_ne_zero (by positivity) hA
  have hflux_div : fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
      (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) γ τ =
      (-(((m₂ : ℝ) + 2) * B ^ (m₁ + 1)) / (((m₁ : ℝ) + 2) * A)) *
        (1 - τ) ^ (m₁ + m₂ + m₁ * m₂) * deriv (u ∘ γ) τ := by
    field_simp [hm1]; linarith [hflux]
  have hE : fluxFun (fun w : ℂ ↦ -((m₁ + 2 : ℝ) * w.re))
      (fun w : ℂ ↦ -((m₂ + 2 : ℝ) * w.im)) γ τ = 0 := by
    rw [fluxFun_apply, hγd.deriv, hγ τ]; dsimp only
    calc -((m₁ + 2 : ℝ) * (A * (1 - τ) ^ (m₁ + 2))) *
            (-(((m₂ : ℝ) + 2) * B * (1 - τ) ^ (m₂ + 1))) -
          -((m₂ + 2 : ℝ) * (B * (1 - τ) ^ (m₂ + 2))) *
            (-(((m₁ : ℝ) + 2) * A * (1 - τ) ^ (m₁ + 1)))
        = ((m₁ + 2 : ℝ) * (m₂ + 2 : ℝ) * A * B) *
            ((1 - τ) ^ ((m₁ + 2) + (m₂ + 1)) - (1 - τ) ^ ((m₂ + 2) + (m₁ + 1))) := by
          rw [pow_add, pow_add]; ring
      _ = 0 := by
          rw [show (m₁ + 2) + (m₂ + 1) = (m₂ + 2) + (m₁ + 1) by omega, sub_self, mul_zero]
  have hDu : gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u (γ τ) =
      (1 - τ) * deriv (u ∘ γ) τ := by
    rw [hdu, gellerstedtEulerDeriv_apply, hγ τ]; dsimp only
    rw [pow_succ (1 - τ) (m₁ + 1), pow_succ (1 - τ) (m₂ + 1)]; ring
  have hcombo : pohozaevIntegrand1 m₁ m₂ u γ τ + pohozaevIntegrand2 m₁ m₂ u F γ τ =
      (2 * gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u (γ τ) -
          ((m₁ : ℝ) + m₂ + m₁ * m₂) * u (γ τ)) *
        fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
          (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) γ τ := by
    rw [fluxFun_apply] at hE
    rw [pohozaevIntegrand1_apply, pohozaevIntegrand2_apply, fluxFun_apply, fluxFun_apply,
      fluxFun_apply, gellerstedtPohozaevFlux_re, gellerstedtPohozaevFlux_im, pohozaevFlux2_apply]
    simp only [sub_re, sub_im, smul_re, smul_im, neg_mul, smul_eq_mul, mul_neg, neg_neg]
    linear_combination (gellerstedtQuadraticForm m₁ m₂ u (γ τ) - 2 * F (u (γ τ))) * hE
  rw [hcombo, hflux_div, hDu, pow_succ (1 - τ) (m₁ + m₂ + m₁ * m₂)]
  ring

/-- Characteristic vertex balance identity on `BC''` (`Ω₃` and `Ω₄`) when `Odd m₁` and `y₀ < 0`. -/
theorem domain3_BC_balance {m₁ m₂ : ℕ} {y₀ : ℝ} (hm₁ : Odd m₁) (hy₀ : y₀ < 0) :
    -(((m₂ : ℝ) + 2) ^ 2 * vertexC3Y m₁ y₀ ^ (m₁ + 2)) =
      ((m₁ : ℝ) + 2) ^ 2 * vertexC3X m₁ m₂ y₀ ^ (m₂ + 2) := by
  have hy : 0 < -2 * y₀ := by linarith
  have hbase : 0 ≤ (1 / 2 : ℝ) * (((m₂ : ℝ) + 2) / ((m₁ : ℝ) + 2)) *
      (-2 * y₀) ^ (((m₁ : ℝ) + 2) / 2) := by positivity
  have hX : vertexC3X m₁ m₂ y₀ ^ (m₂ + 2) =
      (1 / 4 : ℝ) * (((m₂ : ℝ) + 2) / ((m₁ : ℝ) + 2)) ^ 2 * (-2 * y₀) ^ (m₁ + 2) := by
    rw [vertexC3X_def, ← Real.rpow_natCast _ (m₂ + 2), ← Real.rpow_mul hbase,
      show ((2 : ℝ) / ((m₂ : ℝ) + 2)) * ((m₂ + 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by
        push_cast; field_simp [(by positivity : ((m₂ : ℝ) + 2) ≠ 0)],
      Real.rpow_natCast, mul_pow, mul_pow,
      ← Real.rpow_natCast ((-2 * y₀) ^ _) 2, ← Real.rpow_mul hy.le,
      show (((m₁ : ℝ) + 2) / 2) * ((2 : ℕ) : ℝ) = ((m₁ + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    ring
  have hY : -(vertexC3Y m₁ y₀ ^ (m₁ + 2)) = (1 / 4 : ℝ) * (-2 * y₀) ^ (m₁ + 2) := by
    rw [vertexC3Y_def, mul_pow, ← Real.rpow_natCast _ (m₁ + 2), ← Real.rpow_mul (by norm_num),
      show ((2 : ℝ) / ((m₁ : ℝ) + 2)) * ((m₁ + 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by
        push_cast; field_simp [(by positivity : ((m₁ : ℝ) + 2) ≠ 0)],
      Real.rpow_natCast, show (2 * y₀ : ℝ) = -(-2 * y₀) by ring, (hm₁.add_even even_two).neg_pow]
    norm_num
  rw [← mul_neg, hY, hX]
  field_simp [(by positivity : ((m₁ : ℝ) + 2) ≠ 0)]

private def disproofU (z : ℂ) : ℝ :=
  z.re * ((-z.im) ^ 3 - (2 * Real.sqrt 2 - (3 / 4 : ℝ) * z.re ^ 2) ^ 2)

private lemma disproofU_eq :
    (fun z : ℂ ↦ z.re * ((-z.im) ^ 3 - (2 * Real.sqrt 2 - (3 / 4 : ℝ) * z.re ^ 2) ^ 2)) =
      disproofU :=
  rfl

private lemma disproof_two_rpow : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos,
    Real.rpow_one]

private lemma disproof_A_sq : (3 / 4 : ℝ) * vertexC3X 1 2 (-1) ^ 2 = Real.sqrt 2 := by
  have hbase : 0 ≤ (1 / 2 : ℝ) * (((2 : ℕ) + 2 : ℝ) / ((1 : ℕ) + 2 : ℝ)) *
      (-2 * (-1 : ℝ)) ^ (((1 : ℕ) + 2 : ℝ) / 2) := by positivity
  have hA2 : vertexC3X 1 2 (-1) ^ 2 = (2 / 3 : ℝ) * (2 * Real.sqrt 2) := by
    rw [vertexC3X_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase]
    norm_num
    rw [show (3 : ℝ) / 2 = 3 / 2 from rfl, disproof_two_rpow]
  rw [hA2]; ring

private lemma disproof_B_cube : (-vertexC3Y 1 (-1)) ^ 3 = 2 := by
  have hexp : (2 : ℝ) / ((1 : ℕ) + 2) = 2 / 3 := by norm_num
  rw [vertexC3Y_def, hexp, show -((1 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (2 * (-1))) =
      (1 / 2 : ℝ) ^ ((2 : ℝ) / 3) * 2 by ring,
    mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num),
    show (2 : ℝ) / 3 * (3 : ℕ) = 2 by push_cast; ring]
  norm_num

private lemma disproofU_contDiff : ContDiff ℝ 2 disproofU := by
  have hre : ContDiff ℝ 2 (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff.of_le le_top
  have him : ContDiff ℝ 2 (fun z : ℂ ↦ z.im) := Complex.imCLM.contDiff.of_le le_top
  have hinner : ContDiff ℝ 2 (fun z : ℂ ↦ 2 * Real.sqrt 2 - (3 / 4 : ℝ) * z.re ^ 2) :=
    contDiff_const.sub (contDiff_const.mul (hre.pow 2))
  exact hre.mul ((him.neg.pow 3).sub (hinner.pow 2))

private lemma disproofU_boundary_sig (hy₀ : (-1 : ℝ) < 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, disproofU ((tricomiDomain4 1 2 hy₀).boundaryLoop t) = 0 :=
  fun t ht ↦ by
    simp only [TricomiDomain3.boundaryLoop_def, ht.2, ↓reduceIte, tricomiDomain4_leftArc]
    simp [disproofU]

private lemma disproofU_boundary_AC (hy₀ : (-1 : ℝ) < 0) :
    ∀ t ∈ Icc (1 : ℝ) 2, disproofU ((tricomiDomain4 1 2 hy₀).boundaryLoop t) = 0 :=
  fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht1
    · exact disproofU_boundary_sig hy₀ 1 (right_mem_Icc.mpr zero_le_one)
    · simp only [TricomiDomain3.boundaryLoop_def, ht1.not_ge, ht.2, ↓reduceIte, paramAC3_apply]
      set s := t - 1
      have hs0 : 0 ≤ s := by linarith
      have hs1 : s ≤ 1 := by linarith [ht.2]
      have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs0 hs1
      have hnonneg : 0 ≤ 1 - 1 / 2 * s ^ 4 := by linarith
      have hexp : (2 : ℝ) / ((1 : ℕ) + 2) = 2 / 3 := by norm_num
      have h1 : (-(2 * (-1 : ℝ) * (1 - 1 / 2 * s ^ 4) ^ ((2 : ℝ) / ((1 : ℕ) + 2)))) ^ 3 =
          8 * (1 - 1 / 2 * s ^ 4) ^ 2 := by
        rw [hexp, show -(2 * (-1 : ℝ) * (1 - 1 / 2 * s ^ 4) ^ ((2 : ℝ) / 3)) =
            2 * (1 - 1 / 2 * s ^ 4) ^ ((2 : ℝ) / 3) by ring,
          mul_pow, ← Real.rpow_natCast ((1 - 1 / 2 * s ^ 4) ^ ((2 : ℝ) / 3)) 3,
          ← Real.rpow_mul hnonneg,
          show (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
      have h2 : (2 * Real.sqrt 2 - (3 / 4 : ℝ) * (vertexC3X 1 2 (-1) * s ^ 2) ^ 2) ^ 2 =
          8 * (1 - 1 / 2 * s ^ 4) ^ 2 := by
        calc (2 * Real.sqrt 2 - (3 / 4 : ℝ) * (vertexC3X 1 2 (-1) * s ^ 2) ^ 2) ^ 2
            = (2 * Real.sqrt 2 - ((3 / 4 : ℝ) * vertexC3X 1 2 (-1) ^ 2) * s ^ 4) ^ 2 := by ring
          _ = (Real.sqrt 2 * (2 - s ^ 4)) ^ 2 := by rw [disproof_A_sq]; ring
          _ = (Real.sqrt 2) ^ 2 * (2 - s ^ 4) ^ 2 := by ring
          _ = 2 * (2 - s ^ 4) ^ 2 := by rw [Real.sq_sqrt two_pos.le]
          _ = 8 * (1 - 1 / 2 * s ^ 4) ^ 2 := by ring
      dsimp only [disproofU]
      rw [h1, h2, sub_self, mul_zero]

private lemma disproofU_on_BC (τ : ℝ) :
    disproofU (paramBC3 1 2 (-1) τ) =
      8 * vertexC3X 1 2 (-1) * ((1 - τ) ^ 9 - (1 - τ) ^ 3) := by
  rw [paramBC3_apply]
  have h1 : (-(vertexC3Y 1 (-1) * (1 - τ) ^ (2 + 2))) ^ 3 = 2 * (1 - τ) ^ 12 := by
    rw [show -(vertexC3Y 1 (-1) * (1 - τ) ^ (2 + 2)) =
        (-vertexC3Y 1 (-1)) * (1 - τ) ^ 4 by ring, mul_pow, disproof_B_cube]
    ring
  have h2 : (2 * Real.sqrt 2 - (3 / 4 : ℝ) * (vertexC3X 1 2 (-1) * (1 - τ) ^ (1 + 2)) ^ 2) ^ 2 =
      2 * (2 - (1 - τ) ^ 6) ^ 2 := by
    calc (2 * Real.sqrt 2 - (3 / 4 : ℝ) * (vertexC3X 1 2 (-1) * (1 - τ) ^ (1 + 2)) ^ 2) ^ 2
        = (2 * Real.sqrt 2 -
            ((3 / 4 : ℝ) * vertexC3X 1 2 (-1) ^ 2) * (1 - τ) ^ 6) ^ 2 := by ring
      _ = (Real.sqrt 2 * (2 - (1 - τ) ^ 6)) ^ 2 := by rw [disproof_A_sq]; ring
      _ = (Real.sqrt 2) ^ 2 * (2 - (1 - τ) ^ 6) ^ 2 := by ring
      _ = 2 * (2 - (1 - τ) ^ 6) ^ 2 := by rw [Real.sq_sqrt two_pos.le]
  dsimp only [disproofU]
  rw [h1, h2]
  ring

private lemma disproofU_deriv_on_BC (τ : ℝ) :
    deriv (disproofU ∘ paramBC3 1 2 (-1)) τ =
      8 * vertexC3X 1 2 (-1) * (-9 * (1 - τ) ^ 8 + 3 * (1 - τ) ^ 2) := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 9 - (1 - s) ^ 3)
      (-9 * (1 - τ) ^ 8 + 3 * (1 - τ) ^ 2) τ := by
    have ha : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 9) (-9 * (1 - τ) ^ 8) τ :=
      (((hasDerivAt_pow 9 (1 - τ)).comp τ ((hasDerivAt_id τ).const_sub 1)).congr_deriv (by ring))
    have hb : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3) (-3 * (1 - τ) ^ 2) τ :=
      (((hasDerivAt_pow 3 (1 - τ)).comp τ ((hasDerivAt_id τ).const_sub 1)).congr_deriv (by ring))
    exact (ha.sub hb).congr_deriv (by ring)
  exact ((hd1.const_mul (8 * vertexC3X 1 2 (-1))).congr_of_eventuallyEq
    (Eventually.of_forall disproofU_on_BC)).deriv

private lemma disproof_integrand1_cont :
    Continuous (pohozaevIntegrand1 1 2 disproofU (paramBC3 1 2 (-1))) := by
  have hΓ_cd := contDiff_paramBC3 1 2 (-1)
  have hd := (contDiff_one_iff_deriv.mp hΓ_cd).2
  rw [show pohozaevIntegrand1 1 2 disproofU (paramBC3 1 2 (-1)) = fun τ ↦
      (gellerstedtPohozaevFlux 1 2 disproofU (paramBC3 1 2 (-1) τ)).re *
          (deriv (paramBC3 1 2 (-1)) τ).im -
        (gellerstedtPohozaevFlux 1 2 disproofU (paramBC3 1 2 (-1) τ)).im *
          (deriv (paramBC3 1 2 (-1)) τ).re from
    funext fun τ ↦ by rw [pohozaevIntegrand1_apply, fluxFun_apply]]
  have hfd : ContinuousOn (fderiv ℝ disproofU) univ :=
    (disproofU_contDiff.contDiffOn.fderiv_of_isOpen isOpen_univ
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) :
        ContDiffOn ℝ 1 (fderiv ℝ disproofU) univ).continuousOn
  have hu1 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hfd
  have huI := (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hfd
  have hre : ContinuousOn (fun w : ℂ ↦ w.re) univ := Complex.continuous_re.continuousOn
  have him : ContinuousOn (fun w : ℂ ↦ w.im) univ := Complex.continuous_im.continuousOn
  have hFx : ContinuousOn (fun w ↦ (gellerstedtFlux 1 2 disproofU w).re) univ :=
    (((him.pow 1).neg).mul hu1).congr fun w _ ↦ by rw [gellerstedtFlux_re]; rfl
  have hFy : ContinuousOn (fun w ↦ (gellerstedtFlux 1 2 disproofU w).im) univ :=
    (((hre.pow 2).neg).mul huI).congr fun w _ ↦ by rw [gellerstedtFlux_im]; rfl
  have hQ : ContinuousOn (gellerstedtQuadraticForm 1 2 disproofU) univ :=
    (((him.pow 1).mul (hu1.pow 2)).add ((hre.pow 2).mul (huI.pow 2))).congr
      fun w _ ↦ by rw [gellerstedtQuadraticForm_apply]; rfl
  have hDu : ContinuousOn (gellerstedtEulerDeriv (1 + 2 : ℝ) (2 + 2 : ℝ) disproofU) univ := by
    have heq' : gellerstedtEulerDeriv (1 + 2 : ℝ) (2 + 2 : ℝ) disproofU = fun w ↦
        -(1 + 2 : ℝ) * w.re * fderiv ℝ disproofU w 1 -
          (2 + 2 : ℝ) * w.im * fderiv ℝ disproofU w Complex.I :=
      funext fun w ↦ gellerstedtEulerDeriv_apply (1 + 2 : ℝ) (2 + 2 : ℝ) disproofU w
    rw [heq']
    exact ((continuousOn_const.mul hre).mul hu1).sub ((continuousOn_const.mul him).mul huI)
  have hP1 : ContinuousOn (fun w ↦ (gellerstedtPohozaevFlux 1 2 disproofU w).re) univ := by
    have heq' : (fun w ↦ (gellerstedtPohozaevFlux 1 2 disproofU w).re) = fun w ↦
        2 * gellerstedtEulerDeriv (1 + 2 : ℝ) (2 + 2 : ℝ) disproofU w *
            (gellerstedtFlux 1 2 disproofU w).re -
          gellerstedtQuadraticForm 1 2 disproofU w * ((1 + 2 : ℝ) * w.re) := by
      ext w; rw [gellerstedtPohozaevFlux_re]; norm_num
    rw [heq']
    exact ((continuousOn_const.mul hDu).mul hFx).sub (hQ.mul (continuousOn_const.mul hre))
  have hP2 : ContinuousOn (fun w ↦ (gellerstedtPohozaevFlux 1 2 disproofU w).im) univ := by
    have heq' : (fun w ↦ (gellerstedtPohozaevFlux 1 2 disproofU w).im) = fun w ↦
        2 * gellerstedtEulerDeriv (1 + 2 : ℝ) (2 + 2 : ℝ) disproofU w *
            (gellerstedtFlux 1 2 disproofU w).im -
          gellerstedtQuadraticForm 1 2 disproofU w * ((2 + 2 : ℝ) * w.im) := by
      ext w; rw [gellerstedtPohozaevFlux_im]; norm_num
    rw [heq']
    exact ((continuousOn_const.mul hDu).mul hFy).sub (hQ.mul (continuousOn_const.mul him))
  rw [← continuousOn_univ]
  exact ((hP1.comp hΓ_cd.continuous.continuousOn (mapsTo_univ _ _)).mul
      (Complex.continuous_im.comp hd).continuousOn).sub
    ((hP2.comp hΓ_cd.continuous.continuousOn (mapsTo_univ _ _)).mul
      (Complex.continuous_re.comp hd).continuousOn)

private lemma disproof_integrand2_cont :
    Continuous
      (pohozaevIntegrand2 1 2 disproofU (fun r ↦ |r| ^ (3 : ℝ) / 3) (paramBC3 1 2 (-1))) := by
  let F : ℝ → ℝ := fun r ↦ |r| ^ (3 : ℝ) / 3
  have hΓ_cd := contDiff_paramBC3 1 2 (-1)
  have hd := (contDiff_one_iff_deriv.mp hΓ_cd).2
  have hfd : ContinuousOn (fderiv ℝ disproofU) univ :=
    (disproofU_contDiff.contDiffOn.fderiv_of_isOpen isOpen_univ
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2) :
        ContDiffOn ℝ 1 (fderiv ℝ disproofU) univ).continuousOn
  have hu1 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn hfd
  have huI := (ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn hfd
  have hre : ContinuousOn (fun w : ℂ ↦ w.re) univ := Complex.continuous_re.continuousOn
  have him : ContinuousOn (fun w : ℂ ↦ w.im) univ := Complex.continuous_im.continuousOn
  have hFx : ContinuousOn (fun w ↦ (gellerstedtFlux 1 2 disproofU w).re) univ :=
    (((him.pow 1).neg).mul hu1).congr fun w _ ↦ by rw [gellerstedtFlux_re]; rfl
  have hFy : ContinuousOn (fun w ↦ (gellerstedtFlux 1 2 disproofU w).im) univ :=
    (((hre.pow 2).neg).mul huI).congr fun w _ ↦ by rw [gellerstedtFlux_im]; rfl
  have hu_cont : ContinuousOn disproofU univ := disproofU_contDiff.continuous.continuousOn
  have hFu : ContinuousOn (fun w ↦ F (disproofU w)) univ :=
    contDiff_abs_cube_div_three.continuous.comp_continuousOn hu_cont
  have hQ1 : ContinuousOn (fun w ↦ (pohozaevFlux2 1 2 disproofU F w).re) univ := by
    have heq' : (fun w ↦ (pohozaevFlux2 1 2 disproofU F w).re) = fun w ↦
        -(2 * F (disproofU w)) * -((1 + 2 : ℝ) * w.re) -
          ((1 : ℝ) + 2 + 1 * 2) * disproofU w * (gellerstedtFlux 1 2 disproofU w).re := by
      ext w; simp [pohozaevFlux2_apply]
    rw [heq']
    exact ((continuousOn_const.mul hFu).neg.mul (continuousOn_const.mul hre).neg).sub
      ((continuousOn_const.mul hu_cont).mul hFx)
  have hQ2 : ContinuousOn (fun w ↦ (pohozaevFlux2 1 2 disproofU F w).im) univ := by
    have heq' : (fun w ↦ (pohozaevFlux2 1 2 disproofU F w).im) = fun w ↦
        -(2 * F (disproofU w)) * -((2 + 2 : ℝ) * w.im) -
          ((1 : ℝ) + 2 + 1 * 2) * disproofU w * (gellerstedtFlux 1 2 disproofU w).im := by
      ext w; simp [pohozaevFlux2_apply]
    rw [heq']
    exact ((continuousOn_const.mul hFu).neg.mul (continuousOn_const.mul him).neg).sub
      ((continuousOn_const.mul hu_cont).mul hFy)
  rw [show pohozaevIntegrand2 1 2 disproofU F (paramBC3 1 2 (-1)) = fun τ ↦
      (pohozaevFlux2 1 2 disproofU F (paramBC3 1 2 (-1) τ)).re *
          (deriv (paramBC3 1 2 (-1)) τ).im -
        (pohozaevFlux2 1 2 disproofU F (paramBC3 1 2 (-1) τ)).im *
          (deriv (paramBC3 1 2 (-1)) τ).re from
    funext fun τ ↦ by rw [pohozaevIntegrand2_apply, fluxFun_apply], ← continuousOn_univ]
  exact ((hQ1.comp hΓ_cd.continuous.continuousOn (mapsTo_univ _ _)).mul
      (Complex.continuous_im.comp hd).continuousOn).sub
    ((hQ2.comp hΓ_cd.continuous.continuousOn (mapsTo_univ _ _)).mul
      (Complex.continuous_re.comp hd).continuousOn)

private lemma disproof_integrand_sub1 (hy₀ : (-1 : ℝ) < 0) :
    (∫ t in (2 : ℝ)..3,
        pohozaevIntegrand1 1 2 disproofU (tricomiDomain4 1 2 hy₀).boundaryLoop t) =
      ∫ τ in (0 : ℝ)..1, pohozaevIntegrand1 1 2 disproofU (paramBC3 1 2 (-1)) τ := by
  have heq : EqOn (tricomiDomain4 1 2 hy₀).boundaryLoop (fun t ↦ paramBC3 1 2 (-1) (t - 2))
      (Ioo 2 3) := fun t ht ↦ by
    simp only [TricomiDomain3.boundaryLoop_def, show ¬(t ≤ 1) by linarith [ht.1],
      show ¬(t ≤ 2) by linarith [ht.1], ↓reduceIte]
  have heq_on : EqOn
      (pohozaevIntegrand1 1 2 disproofU (tricomiDomain4 1 2 hy₀).boundaryLoop)
      (fun t ↦ pohozaevIntegrand1 1 2 disproofU (paramBC3 1 2 (-1)) (t - 2))
      (Ioo 2 3) := fun t ht ↦ by
    have hd : deriv (tricomiDomain4 1 2 hy₀).boundaryLoop t =
        deriv (paramBC3 1 2 (-1)) (t - 2) := by
      have hΓd : DifferentiableAt ℝ (paramBC3 1 2 (-1)) (t - 2) :=
        (contDiff_paramBC3 1 2 (-1)).differentiable one_ne_zero (t - 2)
      have h1 : HasDerivAt (tricomiDomain4 1 2 hy₀).boundaryLoop
          (deriv (paramBC3 1 2 (-1)) (t - 2)) t :=
        ((hΓd.hasDerivAt.scomp t ((hasDerivAt_id t).sub_const 2)).congr_deriv
          (one_smul ℝ _)).congr_of_eventuallyEq (eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo 2 3, isOpen_Ioo.mem_nhds ht, fun s hs ↦ heq hs⟩)
      exact h1.deriv
    dsimp only
    rw [pohozaevIntegrand1_apply, pohozaevIntegrand1_apply, fluxFun_apply, fluxFun_apply,
      heq ht, hd]
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo heq_on, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num)]
  simpa only [sub_self, show (3 : ℝ) - 2 = 1 by norm_num] using
    intervalIntegral.integral_comp_sub_right
      (fun τ ↦ pohozaevIntegrand1 1 2 disproofU (paramBC3 1 2 (-1)) τ) 2 (a := 2) (b := 3)

private lemma disproof_integrand_sub2 (hy₀ : (-1 : ℝ) < 0) :
    (∫ t in (2 : ℝ)..3, pohozaevIntegrand2 1 2 disproofU (fun r ↦ |r| ^ (3 : ℝ) / 3)
        (tricomiDomain4 1 2 hy₀).boundaryLoop t) =
      ∫ τ in (0 : ℝ)..1, pohozaevIntegrand2 1 2 disproofU (fun r ↦ |r| ^ (3 : ℝ) / 3)
        (paramBC3 1 2 (-1)) τ := by
  have heq : EqOn (tricomiDomain4 1 2 hy₀).boundaryLoop (fun t ↦ paramBC3 1 2 (-1) (t - 2))
      (Ioo 2 3) := fun t ht ↦ by
    simp only [TricomiDomain3.boundaryLoop_def, show ¬(t ≤ 1) by linarith [ht.1],
      show ¬(t ≤ 2) by linarith [ht.1], ↓reduceIte]
  have heq_on : EqOn
      (pohozaevIntegrand2 1 2 disproofU (fun r ↦ |r| ^ (3 : ℝ) / 3)
        (tricomiDomain4 1 2 hy₀).boundaryLoop)
      (fun t ↦ pohozaevIntegrand2 1 2 disproofU (fun r ↦ |r| ^ (3 : ℝ) / 3)
        (paramBC3 1 2 (-1)) (t - 2)) (Ioo 2 3) := fun t ht ↦ by
    have hd : deriv (tricomiDomain4 1 2 hy₀).boundaryLoop t =
        deriv (paramBC3 1 2 (-1)) (t - 2) := by
      have hΓd : DifferentiableAt ℝ (paramBC3 1 2 (-1)) (t - 2) :=
        (contDiff_paramBC3 1 2 (-1)).differentiable one_ne_zero (t - 2)
      have h1 : HasDerivAt (tricomiDomain4 1 2 hy₀).boundaryLoop
          (deriv (paramBC3 1 2 (-1)) (t - 2)) t :=
        ((hΓd.hasDerivAt.scomp t ((hasDerivAt_id t).sub_const 2)).congr_deriv
          (one_smul ℝ _)).congr_of_eventuallyEq (eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo 2 3, isOpen_Ioo.mem_nhds ht, fun s hs ↦ heq hs⟩)
      exact h1.deriv
    dsimp only
    rw [pohozaevIntegrand2_apply, pohozaevIntegrand2_apply, fluxFun_apply, fluxFun_apply,
      heq ht, hd]
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo heq_on, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num)]
  simpa only [sub_self, show (3 : ℝ) - 2 = 1 by norm_num] using
    intervalIntegral.integral_comp_sub_right
      (fun τ ↦ pohozaevIntegrand2 1 2 disproofU (fun r ↦ |r| ^ (3 : ℝ) / 3)
        (paramBC3 1 2 (-1)) τ) 2 (a := 2) (b := 3)

private lemma disproof_integrand_poly (hy₀ : (-1 : ℝ) < 0) (τ : ℝ) :
    pohozaevIntegrand1 1 2 disproofU (paramBC3 1 2 (-1)) τ +
      pohozaevIntegrand2 1 2 disproofU (fun r ↦ |r| ^ (3 : ℝ) / 3) (paramBC3 1 2 (-1)) τ =
      (-(4 * vertexC3Y 1 (-1) ^ 2 / (3 * vertexC3X 1 2 (-1)))) * (64 * vertexC3X 1 2 (-1) ^ 2) *
        (33 * (1 - τ) ^ 10 - 168 * (1 - τ) ^ 16 + 207 * (1 - τ) ^ 22) := by
  have hud := disproofU_contDiff.differentiable (by norm_num) (paramBC3 1 2 (-1) τ)
  have hA := (vertexC3X_pos (m₁ := 1) (m₂ := 2) hy₀).ne'
  have hp := pohozaev_poly_arc_oneSub_eq' (F := fun r ↦ |r| ^ (3 : ℝ) / 3)
    (paramBC3_apply 1 2 (-1)) hA hud (domain3_BC_balance (by norm_num : Odd 1) hy₀)
  rw [hp, disproofU_on_BC τ, disproofU_deriv_on_BC τ]
  push_cast
  ring

private lemma disproof_poly_integral :
    ∫ τ in (0 : ℝ)..1, (33 * (1 - τ) ^ 10 - 168 * (1 - τ) ^ 16 + 207 * (1 - τ) ^ 22) = 36 / 17 := by
  let G : ℝ → ℝ := fun τ ↦
    (-3 * (1 - τ) ^ 11 + (168 / 17 : ℝ) * (1 - τ) ^ 17) + (-9 * (1 - τ) ^ 23)
  have hGd : ∀ τ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G (33 * (1 - τ) ^ 10 - 168 * (1 - τ) ^ 16 + 207 * (1 - τ) ^ 22) τ :=
    fun τ _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -3 * (1 - s) ^ 11) (33 * (1 - τ) ^ 10) τ :=
        ((((hasDerivAt_pow 11 (1 - τ)).comp τ ((hasDerivAt_id τ).const_sub 1)).const_mul
          (-3 : ℝ))).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ (168 / 17 : ℝ) * (1 - s) ^ 17)
          (-168 * (1 - τ) ^ 16) τ :=
        ((((hasDerivAt_pow 17 (1 - τ)).comp τ ((hasDerivAt_id τ).const_sub 1)).const_mul
          (168 / 17 : ℝ))).congr_deriv (by ring)
      have h3 : HasDerivAt (fun s : ℝ ↦ -9 * (1 - s) ^ 23) (207 * (1 - τ) ^ 22) τ :=
        ((((hasDerivAt_pow 23 (1 - τ)).comp τ ((hasDerivAt_id τ).const_sub 1)).const_mul
          (-9 : ℝ))).congr_deriv (by ring)
      exact (((h1.add h2).add h3).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have h1t : Continuous (fun τ : ℝ ↦ 1 - τ) := continuous_const.sub continuous_id
  have hGc : ContinuousOn G (Icc 0 1) :=
    (((continuous_const.mul (h1t.pow 11)).add (continuous_const.mul (h1t.pow 17))).add
      (continuous_const.mul (h1t.pow 23))).continuousOn
  have hfc : ContinuousOn (fun τ : ℝ ↦
      33 * (1 - τ) ^ 10 - 168 * (1 - τ) ^ 16 + 207 * (1 - τ) ^ 22) (Icc 0 1) :=
    (((continuous_const.mul (h1t.pow 10)).sub (continuous_const.mul (h1t.pow 16))).add
      (continuous_const.mul (h1t.pow 22))).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hGc hGd
    (hfc.intervalIntegrable_of_Icc zero_le_one)]
  dsimp [G]
  norm_num

/-- **Theorem 6 Steps 4–5 boundary sign disproof (`L1095–1102`)**: on `Ω₄`
(`m₁ = 1, m₂ = 2, y₀ = -1`), the explicit smooth function
`u(x, y) = x ((-y)^3 - (2√2 - 3x^2/4)^2)` satisfies every hypothesis of Theorem 6's Steps 3–5
(`u ∈ C²`, `u = 0` on `σ₃ ∪ AC''`, `Ω₄` is `D`-star-shaped,
`α = 2 > 9/5 = criticalPower 1 2`), yet `∫_{BC''} (ω₁ + ω₂) < 0`, refuting the sign claim
`∫_{BC''} (ω₁ + ω₂) ≥ 0` in Steps 4–5 (`arXiv:2411.03970v1`, `L1095–1102`). -/
theorem theorem6_step4_disproof :
    let hy₀ : (-1 : ℝ) < 0 := by norm_num
    let D := tricomiDomain4 1 2 hy₀
    let u : ℂ → ℝ := fun z ↦ z.re * ((-z.im) ^ 3 - (2 * Real.sqrt 2 - (3 / 4 : ℝ) * z.re ^ 2) ^ 2)
    let F : ℝ → ℝ := fun r ↦ |r| ^ (3 : ℝ) / 3
    ContDiff ℝ 2 u ∧
      criticalPower 1 2 < (2 : ℝ) ∧
      IsDStarShaped (1 + 2 : ℝ) (2 + 2 : ℝ) D.domain ∧
      (∀ t ∈ Icc (0 : ℝ) 1, u (D.boundaryLoop t) = 0) ∧
      (∀ t ∈ Icc (1 : ℝ) 2, u (D.boundaryLoop t) = 0) ∧
      ((∫ t in (2 : ℝ)..3, pohozaevIntegrand1 1 2 u D.boundaryLoop t) +
        ∫ t in (2 : ℝ)..3, pohozaevIntegrand2 1 2 u F D.boundaryLoop t =
        -(4 * vertexC3Y 1 (-1) ^ 2 / (3 * vertexC3X 1 2 (-1))) *
          (64 * vertexC3X 1 2 (-1) ^ 2 * (36 / 17))) ∧
      (∫ t in (2 : ℝ)..3, pohozaevIntegrand1 1 2 u D.boundaryLoop t) +
        ∫ t in (2 : ℝ)..3, pohozaevIntegrand2 1 2 u F D.boundaryLoop t < 0 := by
  intro hy₀ D u F
  have hu_eq : u = disproofU := rfl
  have hA_pos : 0 < vertexC3X 1 2 (-1) := vertexC3X_pos hy₀
  have hB_neg : vertexC3Y 1 (-1) < 0 := vertexC3Y_neg hy₀
  have hcrit : criticalPower 1 2 < (2 : ℝ) := by
    rw [criticalPower_eq (by omega)]; norm_num
  have hstar : IsDStarShaped (1 + 2 : ℝ) (2 + 2 : ℝ) D.domain := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using tricomiDomain4_isDStarShaped 1 2 hy₀
  have hval : (∫ t in (2 : ℝ)..3, pohozaevIntegrand1 1 2 u D.boundaryLoop t) +
      ∫ t in (2 : ℝ)..3, pohozaevIntegrand2 1 2 u F D.boundaryLoop t =
      -(4 * vertexC3Y 1 (-1) ^ 2 / (3 * vertexC3X 1 2 (-1))) *
        (64 * vertexC3X 1 2 (-1) ^ 2 * (36 / 17)) := by
    rw [hu_eq, disproof_integrand_sub1 hy₀, disproof_integrand_sub2 hy₀,
      ← intervalIntegral.integral_add (disproof_integrand1_cont.intervalIntegrable 0 1)
        (disproof_integrand2_cont.intervalIntegrable 0 1),
      show (fun τ ↦ pohozaevIntegrand1 1 2 disproofU (paramBC3 1 2 (-1)) τ +
          pohozaevIntegrand2 1 2 disproofU F (paramBC3 1 2 (-1)) τ) =
        fun τ ↦ (-(4 * vertexC3Y 1 (-1) ^ 2 / (3 * vertexC3X 1 2 (-1)))) *
          (64 * vertexC3X 1 2 (-1) ^ 2) *
          (33 * (1 - τ) ^ 10 - 168 * (1 - τ) ^ 16 + 207 * (1 - τ) ^ 22) from
        funext (disproof_integrand_poly hy₀),
      intervalIntegral.integral_const_mul, disproof_poly_integral]
    ring
  have hlt0 : -(4 * vertexC3Y 1 (-1) ^ 2 / (3 * vertexC3X 1 2 (-1))) *
      (64 * vertexC3X 1 2 (-1) ^ 2 * (36 / 17)) < 0 := by
    have h1 : 0 < 4 * vertexC3Y 1 (-1) ^ 2 / (3 * vertexC3X 1 2 (-1)) :=
      div_pos (by positivity [sq_pos_of_ne_zero hB_neg.ne]) (by positivity)
    have h2 : 0 < 64 * vertexC3X 1 2 (-1) ^ 2 * (36 / 17 : ℝ) := by positivity
    nlinarith
  refine ⟨hu_eq ▸ disproofU_contDiff, hcrit, hstar,
    fun t ht ↦ by rw [hu_eq]; exact disproofU_boundary_sig hy₀ t ht,
    fun t ht ↦ by rw [hu_eq]; exact disproofU_boundary_AC hy₀ t ht, hval, ?_⟩
  linarith [hval, hlt0]

end Papers.arxiv_2411_03970
