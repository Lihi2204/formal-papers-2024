module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P.K. Ratnakumar, Joachim Toft, Jasson
   Vindas, "Non-isometric translation and modulation invariant Hilbert spaces",
   arXiv:2407.08435, https://arxiv.org/abs/2407.08435v3, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129530. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08435.PhaseSpaceOperators

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Phase-Space Cocycle Identities and Weak Continuity (`arXiv:2407.08435`, Section 1)

This module formalizes the Hilbert-space time-frequency shift cocycle identities, Schwartz-space
continuity of translation and modulation, and weak continuity and Pettis strong measurability
needed for Lemma 1.3 in P. K. Ratnakumar, J. Toft, and
J. Vindas, *Non-isometric translation and modulation invariant Hilbert spaces*
(`arXiv:2407.08435v3`, Section 1), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `tfShiftHilbert_zero`, `tfShiftHilbert_comp`, `tfShiftHilbert_symm`,
  `norm_tfShiftHilbert_lower`: Weyl-Heisenberg cocycle identities and uniform two-sided norm
  bounds `C₀⁻¹ * ‖f‖ ≤ ‖T x ξ f‖ ≤ C₀ * ‖f‖` on `H`.
* `continuous_translateSchwartz`, `continuous_modulateSchwartz`,
  `continuous_tfShiftSchwartz_dual`: continuity of translation, modulation, and their dual
  composition on `𝓢(ℝᵈ, ℂ)`.
* `weakContinuous_tfShiftHilbert`, `aestronglyMeasurable_tfShiftHilbert`: weak continuity and
  Pettis strong measurability of `(u, v) ↦ T (toLp 2 u) (toLp 2 v) f` on `ℝᵈ × ℝᵈ`.
-/

public noncomputable section

open Complex Filter MeasureTheory SchwartzMap Set TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2407_08435

section CocycleAlgebra

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : H →L[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hinj : Function.Injective ι)
  {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
  {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → H →ₗ[ℂ] H}
  (hcompat : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
  (hbound : ∀ (x ξ : EuclideanSpace ℝ (Fin d)) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖)

include hinj hcompat in
/-- Identity law `T 0 0 f = f` induced by injective compatibility with `tfShiftTempered`. -/
theorem tfShiftHilbert_zero (f : H) : T 0 0 f = f := by
  apply hinj; rw [hcompat, tfShiftTempered_zero, ContinuousLinearMap.id_apply]

include hinj hcompat in
/-- Heisenberg cocycle law on `H`:
`T x₁ ξ₁ (T x₂ ξ₂ f) = exp (-i ⟪x₁, ξ₂⟫) • T (x₁ + x₂) (ξ₁ + ξ₂) f`. -/
theorem tfShiftHilbert_comp (x₁ ξ₁ x₂ ξ₂ : EuclideanSpace ℝ (Fin d)) (f : H) :
    T x₁ ξ₁ (T x₂ ξ₂ f) =
      Complex.exp (-Complex.I * ⟪x₁, ξ₂⟫_ℝ) • T (x₁ + x₂) (ξ₁ + ξ₂) f := by
  apply hinj; rw [hcompat, hcompat, map_smul, hcompat]
  exact DFunLike.congr_fun (tfShiftTempered_comp x₁ ξ₁ x₂ ξ₂) (ι f)

include hinj hcompat in
/-- Inverse cocycle identity `T (-x) (-ξ) (T x ξ f) = exp (i ⟪x, ξ⟫) • f`. -/
theorem tfShiftHilbert_symm (x ξ : EuclideanSpace ℝ (Fin d)) (f : H) :
    T (-x) (-ξ) (T x ξ f) = Complex.exp (Complex.I * ⟪x, ξ⟫_ℝ) • f := by
  rw [tfShiftHilbert_comp hinj hcompat, neg_add_cancel, neg_add_cancel,
    tfShiftHilbert_zero hinj hcompat]; simp

include hinj hC₀ hcompat hbound in
/-- Uniform lower norm bound `C₀⁻¹ * ‖f‖ ≤ ‖T x ξ f‖`. -/
theorem norm_tfShiftHilbert_lower (x ξ : EuclideanSpace ℝ (Fin d)) (f : H) :
    C₀⁻¹ * ‖f‖ ≤ ‖T x ξ f‖ := by
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀
  have h1 : ‖f‖ ≤ C₀ * ‖T x ξ f‖ := by
    have hsymm := congrArg norm (tfShiftHilbert_symm hinj hcompat x ξ f)
    rw [norm_smul, Complex.norm_exp] at hsymm
    simp only [mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
      Real.exp_zero, one_mul] at hsymm
    rw [← hsymm]; exact hbound (-x) (-ξ) (T x ξ f)
  calc C₀⁻¹ * ‖f‖ ≤ C₀⁻¹ * (C₀ * ‖T x ξ f‖) := by gcongr
    _ = ‖T x ξ f‖ := inv_mul_cancel_left₀ hC₀_pos.ne' _

include hinj hcompat in
/-- Norm invariance of `T y η` under right composition with a pure translation `T x 0`. -/
theorem norm_tfShiftHilbert_comp_zero_left (y η x : EuclideanSpace ℝ (Fin d)) (f : H) :
    ‖T y η (T x 0 f)‖ = ‖T (y + x) η f‖ := by
  rw [tfShiftHilbert_comp hinj hcompat]; simp

include hinj hcompat in
/-- Norm invariance of `T y η` under right composition with a pure modulation `T 0 ξ`. -/
theorem norm_tfShiftHilbert_zero_comp_left (y η ξ : EuclideanSpace ℝ (Fin d)) (f : H) :
    ‖T y η (T 0 ξ f)‖ = ‖T y (η + ξ) f‖ := by
  rw [tfShiftHilbert_comp hinj hcompat, norm_smul, Complex.norm_exp]; simp

end CocycleAlgebra

section WeakContinuityAndMeasurability

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private lemma seminorm_translateSchwartz_le (k n : ℕ) (x : E) (ψ : 𝓢(E, ℂ)) :
    SchwartzMap.seminorm ℝ k n (translateSchwartz (-x) ψ) ≤
      2 ^ k * (SchwartzMap.seminorm ℝ k n ψ + ‖x‖ ^ k * SchwartzMap.seminorm ℝ 0 n ψ) := by
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun y ↦ ?_
  have hderiv : iteratedFDeriv ℝ n (translateSchwartz (-x) ψ) y =
      iteratedFDeriv ℝ n (ψ : E → ℂ) (y + x) := by
    rw [show (translateSchwartz (-x) ψ : E → ℂ) = fun z ↦ ψ (z + x) by
      ext z; simp [translateSchwartz_apply, sub_neg_eq_add]]
    exact iteratedFDeriv_comp_add_right (𝕜 := ℝ) n x y (f := (ψ : E → ℂ))
  rw [hderiv]
  have hnorm_y : ‖y‖ ^ k ≤ 2 ^ k * (‖y + x‖ ^ k + ‖x‖ ^ k) := by
    calc ‖y‖ ^ k ≤ (‖y + x‖ + ‖x‖) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_sub_le (y + x) x) k
      _ ≤ 2 ^ (k - 1) * (‖y + x‖ ^ k + ‖x‖ ^ k) := add_pow_le (norm_nonneg _) (norm_nonneg _) k
      _ ≤ 2 ^ k * (‖y + x‖ ^ k + ‖x‖ ^ k) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1))
            (by positivity)
  have hs1 := SchwartzMap.le_seminorm ℝ k n ψ (y + x)
  have hs0 : ‖iteratedFDeriv ℝ n (ψ : E → ℂ) (y + x)‖ ≤ SchwartzMap.seminorm ℝ 0 n ψ := by
    simpa using SchwartzMap.le_seminorm ℝ 0 n ψ (y + x)
  calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (ψ : E → ℂ) (y + x)‖
      ≤ (2 ^ k * (‖y + x‖ ^ k + ‖x‖ ^ k)) * ‖iteratedFDeriv ℝ n (ψ : E → ℂ) (y + x)‖ := by gcongr
    _ = 2 ^ k * (‖y + x‖ ^ k * ‖iteratedFDeriv ℝ n (ψ : E → ℂ) (y + x)‖ +
          ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (ψ : E → ℂ) (y + x)‖) := by ring
    _ ≤ 2 ^ k * (SchwartzMap.seminorm ℝ k n ψ + ‖x‖ ^ k * SchwartzMap.seminorm ℝ 0 n ψ) := by
        gcongr

private lemma tendsto_translateSchwartz_zero (φ : 𝓢(E, ℂ)) :
    Tendsto (fun h : E ↦ translateSchwartz h φ) (𝓝 0) (𝓝 φ) := by
  rw [(schwartz_withSeminorms ℝ E ℂ).tendsto_nhds]; intro ⟨k, n⟩ ε hε
  obtain ⟨C, _, hdecay⟩ := φ.decay (k + 1) n
  let R : ℝ := max 2 (2 ^ (k + 3) * C / ε + 1)
  have hR_ge_two : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hunif : UniformContinuousOn (iteratedFDeriv ℝ n (φ : E → ℂ))
      (Metric.closedBall (0 : E) (R + 1)) :=
    (isCompact_closedBall 0 (R + 1)).uniformContinuousOn_of_continuous
      ((φ.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hunif
    (ε / (2 * (R ^ k + 1))) (by positivity)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀_pos, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hh_lt_one : ‖h‖ < 1 := lt_of_lt_of_le hh (min_le_left _ _)
  have hh_lt_δ₀ : ‖h‖ < δ₀ := lt_of_lt_of_le hh (min_le_right _ _)
  refine (SchwartzMap.seminorm_le_bound ℝ k n (translateSchwartz h φ - φ)
    (by positivity) fun y ↦ ?_).trans_lt (half_lt_self hε)
  have hderiv_sub : iteratedFDeriv ℝ n (translateSchwartz h φ - φ) y =
      iteratedFDeriv ℝ n (φ : E → ℂ) (y - h) - iteratedFDeriv ℝ n (φ : E → ℂ) y := by
    have h1 : iteratedFDeriv ℝ n (translateSchwartz h φ) y =
        iteratedFDeriv ℝ n (φ : E → ℂ) (y - h) := by
      rw [show (translateSchwartz h φ : E → ℂ) = fun z ↦ φ (z + -h) by
        ext z; simp [translateSchwartz_apply, sub_eq_add_neg]]
      exact iteratedFDeriv_comp_add_right (𝕜 := ℝ) n (-h) y (f := (φ : E → ℂ))
    rw [show ((translateSchwartz h φ - φ : 𝓢(E, ℂ)) : E → ℂ) =
        (translateSchwartz h φ : E → ℂ) - (φ : E → ℂ) from rfl,
      iteratedFDeriv_sub_apply ((translateSchwartz h φ).smooth n).contDiffAt
        (φ.smooth n).contDiffAt, h1]
  rw [hderiv_sub]
  by_cases hy : ‖y‖ ≤ R
  · have hd_lt := hδ₀ (y - h)
      (by simp only [Metric.mem_closedBall, dist_zero_right]; linarith [norm_sub_le y h])
      y (by simp only [Metric.mem_closedBall, dist_zero_right]; linarith)
      (by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hh_lt_δ₀)
    rw [dist_eq_norm] at hd_lt
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : E → ℂ) (y - h) - iteratedFDeriv ℝ n (φ : E → ℂ) y‖
        ≤ R ^ k * (ε / (2 * (R ^ k + 1))) := by gcongr
      _ = (R ^ k * (R ^ k + 1)⁻¹) * (ε / 2) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      _ ≤ 1 * (ε / 2) := by gcongr; rw [mul_inv_le_iff₀ (by positivity)]; linarith
      _ = ε / 2 := one_mul _
  · push Not at hy
    have hyh_ge : ‖y‖ / 2 ≤ ‖y - h‖ := by
      linarith [show ‖y‖ ≤ ‖y - h‖ + ‖h‖ by simpa using norm_add_le (y - h) h]
    have hR_bound : 2 ^ (k + 3) * C ≤ ε * R := by
      have hmul := (div_le_iff₀ hε).mp
        (by linarith [le_max_right (2 : ℝ) (2 ^ (k + 3) * C / ε + 1)] : 2 ^ (k + 3) * C / ε ≤ R)
      linarith [show R * ε = ε * R by ring]
    have ht1 : ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : E → ℂ) (y - h)‖ ≤ ε / 4 := by
      have hpow : ‖y‖ ^ (k + 1) ≤ 2 ^ (k + 1) * ‖y - h‖ ^ (k + 1) := by
        calc ‖y‖ ^ (k + 1) = 2 ^ (k + 1) * (‖y‖ / 2) ^ (k + 1) := by rw [← mul_pow]; ring_nf
          _ ≤ 2 ^ (k + 1) * ‖y - h‖ ^ (k + 1) := by gcongr
      have hstep : ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : E → ℂ) (y - h)‖ * R ≤ 2 ^ (k + 1) * C := by
        calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : E → ℂ) (y - h)‖ * R
            ≤ ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : E → ℂ) (y - h)‖ * ‖y‖ := by gcongr
          _ = ‖y‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n (φ : E → ℂ) (y - h)‖ := by ring
          _ ≤ 2 ^ (k + 1) * (‖y - h‖ ^ (k + 1) *
                ‖iteratedFDeriv ℝ n (φ : E → ℂ) (y - h)‖) := by
              nlinarith [norm_nonneg (iteratedFDeriv ℝ n (φ : E → ℂ) (y - h))]
          _ ≤ 2 ^ (k + 1) * C := by gcongr; exact hdecay (y - h)
      have hpow2 : (2 : ℝ) ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have ht2 : ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : E → ℂ) y‖ ≤ ε / 4 := by
      have hstep : ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : E → ℂ) y‖ * R ≤ C := by
        calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : E → ℂ) y‖ * R
            ≤ ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : E → ℂ) y‖ * ‖y‖ := by gcongr
          _ = ‖y‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n (φ : E → ℂ) y‖ := by ring
          _ ≤ C := hdecay y
      have h4pow : (4 : ℝ) ≤ 2 ^ (k + 3) := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hC_nonneg : 0 ≤ C := le_trans (by positivity) (hdecay 0)
      rw [le_div_iff₀ (by positivity)]; nlinarith
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : E → ℂ) (y - h) - iteratedFDeriv ℝ n (φ : E → ℂ) y‖
        ≤ ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : E → ℂ) (y - h)‖ +
            ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (φ : E → ℂ) y‖ := by
          have := norm_sub_le (iteratedFDeriv ℝ n (φ : E → ℂ) (y - h))
            (iteratedFDeriv ℝ n (φ : E → ℂ) y)
          nlinarith [pow_nonneg (norm_nonneg y) k]
      _ ≤ ε / 4 + ε / 4 := add_le_add ht1 ht2
      _ = ε / 2 := by ring

/-- Translation `x ↦ translateSchwartz x φ` is continuous on `𝓢(ℝᵈ, ℂ)`. -/
theorem continuous_translateSchwartz (φ : 𝓢(E, ℂ)) :
    Continuous (fun x : E ↦ translateSchwartz x φ) := by
  rw [continuous_iff_continuousAt]; intro x₀
  have heq : (fun x : E ↦ translateSchwartz x φ) =
      fun x ↦ translateSchwartz x₀ (translateSchwartz (x - x₀) φ) := by
    ext x; have hc := DFunLike.congr_fun (translateSchwartz_comp x₀ (x - x₀)) φ
    change translateSchwartz x φ _ = (translateSchwartz x₀ ∘L translateSchwartz (x - x₀)) φ _
    rw [hc, add_sub_cancel]
  rw [heq]
  have hsub : ContinuousAt (fun x : E ↦ x - x₀) x₀ :=
    (continuous_id.sub continuous_const).continuousAt
  rw [ContinuousAt, sub_self] at hsub
  have hzero : translateSchwartz (0 : E) φ = φ := DFunLike.congr_fun translateSchwartz_zero φ
  rw [ContinuousAt, sub_self, hzero]
  exact ((translateSchwartz x₀).continuous.tendsto φ).comp
    ((tendsto_translateSchwartz_zero φ).comp hsub)

private lemma norm_cexp_I_mul_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * t) - 1‖ ≤ 2 * |t| := by
  by_cases ht : |t| ≤ 1
  · have h1 : ‖Complex.I * (t : ℂ)‖ ≤ 1 := by simpa [Complex.norm_I, Complex.norm_real] using ht
    simpa [Complex.norm_I, Complex.norm_real] using Complex.norm_exp_sub_one_le h1
  · push Not at ht
    calc ‖Complex.exp (Complex.I * t) - 1‖
        ≤ ‖Complex.exp (Complex.I * t)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [Complex.norm_exp]; norm_num
      _ ≤ 2 * |t| := by linarith

private lemma norm_iteratedFDeriv_cexp_comp_le (ℓ : E →L[ℝ] ℂ) (m : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ m (fun z ↦ Complex.exp (ℓ z)) y‖ ≤ ‖Complex.exp (ℓ y)‖ * ‖ℓ‖ ^ m := by
  induction m generalizing y with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.norm_map, pow_zero,
      mul_one]
  | succ m ih =>
    let c₀ := iteratedFDeriv ℝ m (fun z ↦ Complex.exp (ℓ z)) 0
    have hexp_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ Complex.exp (ℓ w)) :=
      (((Complex.contDiff_exp (𝕜 := ℂ) (n := ⊤)).restrict_scalars ℝ).comp
        ℓ.contDiff).of_le le_top
    have heq : iteratedFDeriv ℝ m (fun z ↦ Complex.exp (ℓ z)) = fun z ↦ Complex.exp (ℓ z) • c₀ := by
      ext z
      have h1 : iteratedFDeriv ℝ m (fun w ↦ Complex.exp (ℓ w)) z =
          iteratedFDeriv ℝ m (fun w ↦ Complex.exp (ℓ (w + z))) 0 := by
        simpa using (iteratedFDeriv_comp_add_right (𝕜 := ℝ) m z 0
          (f := fun w ↦ Complex.exp (ℓ w))).symm
      have h2 : (fun w ↦ Complex.exp (ℓ (w + z))) = Complex.exp (ℓ z) • fun w ↦ Complex.exp (ℓ w) :=
        by ext w; simp [map_add, Complex.exp_add, mul_comm]
      have hsm := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := m) (a := Complex.exp (ℓ z))
        (f := fun w ↦ Complex.exp (ℓ w)) (x := 0) (hexp_smooth.of_le (mod_cast le_top)).contDiffAt
      rw [h1, h2, hsm]
    have hderiv1 : HasFDerivAt (fun z ↦ Complex.exp (ℓ z)) (Complex.exp (ℓ y) • ℓ) y := by
      have hexp := HasFDerivAt.comp y ((Complex.hasDerivAt_exp (ℓ y)).restrictScalars ℝ)
        ℓ.hasFDerivAt
      have hlin : ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (ℓ y))) ∘SL ℓ =
          Complex.exp (ℓ y) • ℓ := by ext v; simp [mul_comm]
      rwa [hlin] at hexp
    have hderiv2 : HasFDerivAt (iteratedFDeriv ℝ m (fun z ↦ Complex.exp (ℓ z)))
        ((Complex.exp (ℓ y) • ℓ).smulRight c₀) y := by rw [heq]; exact hderiv1.smul_const c₀
    have hsmul_norm : ‖(Complex.exp (ℓ y) • ℓ).smulRight c₀‖ ≤
        ‖Complex.exp (ℓ y)‖ * ‖ℓ‖ * ‖c₀‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖(Complex.exp (ℓ y) • ℓ) v‖ * ‖c₀‖
          ≤ (‖Complex.exp (ℓ y) • ℓ‖ * ‖v‖) * ‖c₀‖ := by
            gcongr; exact (Complex.exp (ℓ y) • ℓ).le_opNorm v
        _ ≤ ((‖Complex.exp (ℓ y)‖ * ‖ℓ‖) * ‖v‖) * ‖c₀‖ := by gcongr; exact norm_smul_le _ _
        _ = ‖Complex.exp (ℓ y)‖ * ‖ℓ‖ * ‖c₀‖ * ‖v‖ := by ring
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map,
      hderiv2.fderiv]
    calc ‖(Complex.exp (ℓ y) • ℓ).smulRight c₀‖
        ≤ ‖Complex.exp (ℓ y)‖ * ‖ℓ‖ * ‖c₀‖ := hsmul_norm
      _ ≤ ‖Complex.exp (ℓ y)‖ * ‖ℓ‖ * (‖Complex.exp (ℓ 0)‖ * ‖ℓ‖ ^ m) := by gcongr; exact ih 0
      _ = ‖Complex.exp (ℓ y)‖ * ‖ℓ‖ ^ (m + 1) := by simp [pow_succ']; ring

private lemma tendsto_modulateSchwartz_zero (φ : 𝓢(E, ℂ)) :
    Tendsto (fun η : E ↦ modulateSchwartz η φ) (𝓝 0) (𝓝 φ) := by
  rw [(schwartz_withSeminorms ℝ E ℂ).tendsto_nhds]; intro ⟨k, n⟩ ε hε
  let M : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 2 *
    (SchwartzMap.seminorm ℝ k (n - i) φ + SchwartzMap.seminorm ℝ (k + 1) (n - i) φ)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Metric.eventually_nhds_iff]
  refine ⟨min 1 (ε / (2 * (M + 1))), lt_min zero_lt_one (by positivity), fun η hη ↦ ?_⟩
  rw [dist_zero_right] at hη
  have hη_le_one : ‖η‖ ≤ 1 := le_trans hη.le (min_le_left _ _)
  have hη_lt : ‖η‖ < ε / (2 * (M + 1)) := lt_of_lt_of_le hη (min_le_right _ _)
  have hsem_le : SchwartzMap.seminorm ℝ k n (modulateSchwartz η φ - φ) ≤ M * ‖η‖ := by
    refine SchwartzMap.seminorm_le_bound ℝ k n (modulateSchwartz η φ - φ)
      (by positivity) fun y ↦ ?_
    let ℓ : E →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp ((innerSL ℝ).flip η))
    let g : E → ℂ := fun z ↦ Complex.exp (ℓ z) - 1
    have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
      ((((Complex.contDiff_exp (𝕜 := ℂ) (n := ⊤)).restrict_scalars ℝ).comp
        ℓ.contDiff).of_le le_top).sub contDiff_const
    have hfun : ((modulateSchwartz η φ - φ : 𝓢(E, ℂ)) : E → ℂ) = fun z ↦ g z * φ z := by
      ext z; simp only [sub_apply, modulateSchwartz_apply, g, ℓ, smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.flip_apply,
        innerSL_apply_apply, smul_eq_mul]; ring
    rw [hfun]
    have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞))
      hg_smooth (φ.smooth ⊤) y (n := n) (mod_cast le_top)
    have hℓ_norm : ‖ℓ‖ ≤ ‖η‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
      simp only [ℓ, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.flip_apply, innerSL_apply_apply, norm_smul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      rw [mul_comm ‖η‖ ‖z‖]; exact abs_real_inner_le_norm z η
    have hg_deriv : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g y‖ ≤ 2 * (1 + ‖y‖) * ‖η‖ := by
      intro i _; rcases i with _ | i
      · simp only [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_map,
          Function.comp_apply, g, ℓ, smul_apply, ContinuousLinearMap.comp_apply,
          Complex.ofRealCLM_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply, smul_eq_mul]
        calc ‖Complex.exp (Complex.I * ⟪y, η⟫_ℝ) - 1‖
            ≤ 2 * |⟪y, η⟫_ℝ| := norm_cexp_I_mul_sub_one_le _
          _ ≤ 2 * (‖y‖ * ‖η‖) := by gcongr; exact abs_real_inner_le_norm y η
          _ ≤ 2 * (1 + ‖y‖) * ‖η‖ := by nlinarith [norm_nonneg η]
      · have hsub : iteratedFDeriv ℝ (i + 1) g y =
            iteratedFDeriv ℝ (i + 1) (fun z ↦ Complex.exp (ℓ z)) y := by
          have hc : iteratedFDeriv ℝ (i + 1) (fun _ : E ↦ (1 : ℂ)) y = 0 := by
            rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i) (1 : ℂ)]; rfl
          have hsub' := iteratedFDeriv_sub_apply
            ((((Complex.contDiff_exp (𝕜 := ℂ) (n := ⊤)).restrict_scalars ℝ).comp
              ℓ.contDiff).of_le le_top).contDiffAt
            (contDiff_const (c := (1 : ℂ))).contDiffAt (x := y) (i := i + 1)
          change iteratedFDeriv ℝ (i + 1) g y =
            iteratedFDeriv ℝ (i + 1) (fun z ↦ Complex.exp (ℓ z)) y -
              iteratedFDeriv ℝ (i + 1) (fun _ ↦ (1 : ℂ)) y at hsub'
          rw [hsub', hc, sub_zero]
        rw [hsub]
        have hexp1 : ‖Complex.exp (ℓ y)‖ = 1 := by rw [Complex.norm_exp]; simp [ℓ]
        have hcexp := norm_iteratedFDeriv_cexp_comp_le ℓ (i + 1) y
        rw [hexp1, one_mul] at hcexp
        calc ‖iteratedFDeriv ℝ (i + 1) (fun z ↦ Complex.exp (ℓ z)) y‖
            ≤ ‖ℓ‖ ^ (i + 1) := hcexp
          _ ≤ ‖η‖ ^ (i + 1) := by gcongr
          _ ≤ ‖η‖ := pow_le_of_le_one (norm_nonneg _) hη_le_one (Nat.succ_ne_zero i)
          _ ≤ 2 * (1 + ‖y‖) * ‖η‖ := by nlinarith [norm_nonneg y, norm_nonneg η]
    calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n (fun z ↦ g z * φ z) y‖
        ≤ ‖y‖ ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i g y‖ *
            ‖iteratedFDeriv ℝ (n - i) (φ : E → ℂ) y‖ := by gcongr
      _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i g y‖ *
            (‖y‖ ^ k * ‖iteratedFDeriv ℝ (n - i) (φ : E → ℂ) y‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 * (1 + ‖y‖) * ‖η‖) *
            (‖y‖ ^ k * ‖iteratedFDeriv ℝ (n - i) (φ : E → ℂ) y‖) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have := hg_deriv i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)); gcongr
      _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 2 *
            (‖y‖ ^ k * ‖iteratedFDeriv ℝ (n - i) (φ : E → ℂ) y‖ +
              ‖y‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) (φ : E → ℂ) y‖)) * ‖η‖ := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ M * ‖η‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg η)
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have := SchwartzMap.le_seminorm ℝ k (n - i) φ y
          have := SchwartzMap.le_seminorm ℝ (k + 1) (n - i) φ y; gcongr
  calc SchwartzMap.seminorm ℝ k n (modulateSchwartz η φ - φ)
      ≤ M * ‖η‖ := hsem_le
    _ ≤ (M + 1) * (ε / (2 * (M + 1))) := by gcongr; linarith
    _ = ε / 2 := by field_simp [(by positivity : (M + 1) ≠ 0)]
    _ < ε := half_lt_self hε

/-- Modulation `ξ ↦ modulateSchwartz ξ φ` is continuous on `𝓢(ℝᵈ, ℂ)`. -/
theorem continuous_modulateSchwartz (φ : 𝓢(E, ℂ)) :
    Continuous (fun ξ : E ↦ modulateSchwartz ξ φ) := by
  rw [continuous_iff_continuousAt]; intro ξ₀
  have heq : (fun ξ : E ↦ modulateSchwartz ξ φ) =
      fun ξ ↦ modulateSchwartz ξ₀ (modulateSchwartz (ξ - ξ₀) φ) := by
    ext ξ; have hc := DFunLike.congr_fun (modulateSchwartz_comp ξ₀ (ξ - ξ₀)) φ
    change modulateSchwartz ξ φ _ = (modulateSchwartz ξ₀ ∘L modulateSchwartz (ξ - ξ₀)) φ _
    rw [hc, add_sub_cancel]
  rw [heq]
  have hsub : ContinuousAt (fun ξ : E ↦ ξ - ξ₀) ξ₀ :=
    (continuous_id.sub continuous_const).continuousAt
  rw [ContinuousAt, sub_self] at hsub
  have hzero : modulateSchwartz (0 : E) φ = φ := DFunLike.congr_fun modulateSchwartz_zero φ
  rw [ContinuousAt, sub_self, hzero]
  exact ((modulateSchwartz ξ₀).continuous.tendsto φ).comp
    ((tendsto_modulateSchwartz_zero φ).comp hsub)

/-- Joint continuity of `(x, ξ) ↦ translateSchwartz (-x) (modulateSchwartz ξ φ)` on `𝓢(ℝᵈ, ℂ)`. -/
theorem continuous_tfShiftSchwartz_dual (φ : 𝓢(E, ℂ)) :
    Continuous (fun p : E × E ↦ translateSchwartz (-p.1) (modulateSchwartz p.2 φ)) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x₀, ξ₀⟩
  rw [ContinuousAt, (schwartz_withSeminorms ℝ E ℂ).tendsto_nhds]; intro ⟨k, n⟩ ε hε
  have hcont_x : ContinuousAt (fun x : E ↦ translateSchwartz (-x) (modulateSchwartz ξ₀ φ)) x₀ :=
    (continuous_translateSchwartz (modulateSchwartz ξ₀ φ)).continuousAt.comp
      continuous_neg.continuousAt
  rw [ContinuousAt, (schwartz_withSeminorms ℝ E ℂ).tendsto_nhds] at hcont_x
  have h1 := hcont_x (k, n) (ε / 2) (half_pos hε)
  have hcont_ξ : ContinuousAt (fun ξ : E ↦ modulateSchwartz ξ φ) ξ₀ :=
    (continuous_modulateSchwartz φ).continuousAt
  rw [ContinuousAt, (schwartz_withSeminorms ℝ E ℂ).tendsto_nhds] at hcont_ξ
  let C : ℝ := 2 ^ k * (1 + (‖x₀‖ + 1) ^ k)
  have hC_pos : 0 < C := by positivity
  have h2_k := hcont_ξ (k, n) (ε / (4 * C)) (by positivity)
  have h2_0 := hcont_ξ (0, n) (ε / (4 * C)) (by positivity)
  have hx_ball : ∀ᶠ p : E × E in 𝓝 (x₀, ξ₀), ‖p.1 - x₀‖ < 1 :=
    ((continuous_fst.sub continuous_const).norm.continuousAt (x := (x₀, ξ₀))).eventually
      (gt_mem_nhds (by simp))
  filter_upwards [hx_ball, continuous_fst.continuousAt.eventually h1,
    continuous_snd.continuousAt.eventually (h2_k.and h2_0)] with p hpx hx_close ⟨hξ_k, hξ_0⟩
  have hx_norm : ‖p.1‖ ≤ ‖x₀‖ + 1 := by
    linarith [show ‖p.1‖ ≤ ‖p.1 - x₀‖ + ‖x₀‖ by simpa using norm_add_le (p.1 - x₀) x₀]
  have hsplit : translateSchwartz (-p.1) (modulateSchwartz p.2 φ) -
      translateSchwartz (-x₀) (modulateSchwartz ξ₀ φ) =
      translateSchwartz (-p.1) (modulateSchwartz p.2 φ - modulateSchwartz ξ₀ φ) +
        (translateSchwartz (-p.1) (modulateSchwartz ξ₀ φ) -
          translateSchwartz (-x₀) (modulateSchwartz ξ₀ φ)) := by rw [map_sub]; abel
  rw [hsplit]
  have hfirst : SchwartzMap.seminorm ℝ k n
      (translateSchwartz (-p.1) (modulateSchwartz p.2 φ - modulateSchwartz ξ₀ φ)) < ε / 2 := by
    calc SchwartzMap.seminorm ℝ k n
          (translateSchwartz (-p.1) (modulateSchwartz p.2 φ - modulateSchwartz ξ₀ φ))
        ≤ 2 ^ k * (SchwartzMap.seminorm ℝ k n (modulateSchwartz p.2 φ - modulateSchwartz ξ₀ φ) +
            ‖p.1‖ ^ k *
              SchwartzMap.seminorm ℝ 0 n (modulateSchwartz p.2 φ - modulateSchwartz ξ₀ φ)) :=
          seminorm_translateSchwartz_le k n p.1 _
      _ ≤ 2 ^ k * (ε / (4 * C) + (‖x₀‖ + 1) ^ k * (ε / (4 * C))) := by
          gcongr; exacts [hξ_k.le, hξ_0.le]
      _ = ε / 4 := by simp only [C]; field_simp [hC_pos.ne']
      _ < ε / 2 := by linarith
  calc (schwartzSeminormFamily ℝ E ℂ (k, n))
        (translateSchwartz (-p.1) (modulateSchwartz p.2 φ - modulateSchwartz ξ₀ φ) +
          (translateSchwartz (-p.1) (modulateSchwartz ξ₀ φ) -
            translateSchwartz (-x₀) (modulateSchwartz ξ₀ φ)))
      ≤ (schwartzSeminormFamily ℝ E ℂ (k, n))
          (translateSchwartz (-p.1) (modulateSchwartz p.2 φ - modulateSchwartz ξ₀ φ)) +
        (schwartzSeminormFamily ℝ E ℂ (k, n))
          (translateSchwartz (-p.1) (modulateSchwartz ξ₀ φ) -
            translateSchwartz (-x₀) (modulateSchwartz ξ₀ φ)) :=
        (schwartzSeminormFamily ℝ E ℂ (k, n)).add_le' _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfirst hx_close
    _ = ε := add_halves ε

/-- Evaluation functional `g ↦ ι g φ` in `StrongDual ℂ H`. -/
@[expose] def evalTemperedFunctional {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ι : H →L[ℂ] 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) : StrongDual ℂ H :=
  (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp ι

@[simp]
theorem evalTemperedFunctional_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ι : H →L[ℂ] 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) (g : H) : evalTemperedFunctional ι φ g = ι g φ := rfl

/-- Under an injective continuous `ℂ`-linear embedding `ι : H →L[ℂ] 𝓢'(ℝᵈ, ℂ)` of a complex
Hilbert space `H`, the `ℂ`-span of `{g ↦ ι g φ | φ ∈ 𝓢(ℝᵈ, ℂ)}` is dense in `StrongDual ℂ H`. -/
theorem dense_span_evalTemperedFunctional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : H →L[ℂ] 𝓢'(E, ℂ)} (hinj : Function.Injective ι) :
    Dense (Submodule.span ℂ (Set.range (evalTemperedFunctional ι)) : Set (StrongDual ℂ H)) := by
  let S : Submodule ℂ (StrongDual ℂ H) := Submodule.span ℂ (Set.range (evalTemperedFunctional ι))
  let K : Submodule ℂ H :=
    { carrier := {y : H | InnerProductSpace.toDual ℂ H y ∈ S}
      zero_mem' := by simp [S]
      add_mem' := fun ha hb ↦ by simpa using S.add_mem ha hb
      smul_mem' := fun c _ ha ↦ by
        change InnerProductSpace.toDual ℂ H (c • _) ∈ S; rw [map_smulₛₗ]; exact S.smul_mem _ ha }
  have hK_orth : Kᗮ = ⊥ := by
    rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]
    apply hinj; rw [map_zero]; ext φ; rw [zero_apply]
    have hmem : (InnerProductSpace.toDual ℂ H).symm (evalTemperedFunctional ι φ) ∈ K := by
      simp only [K, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, LinearIsometryEquiv.apply_symm_apply]
      exact Submodule.subset_span ⟨φ, rfl⟩
    simpa [InnerProductSpace.toDual_symm_apply] using (Submodule.mem_orthogonal _ z).mp hz _ hmem
  have hK_dense : K.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hK_orth, Submodule.bot_orthogonal_eq_top]
  rw [dense_iff_closure_eq]; ext ℓ; simp only [Set.mem_univ, iff_true]
  let y : H := (InnerProductSpace.toDual ℂ H).symm ℓ
  have hy_mem : y ∈ (K.topologicalClosure : Set H) := by rw [hK_dense]; trivial
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hy_mem
  rw [Metric.mem_closure_iff]; intro ε hε; obtain ⟨w, hwK, hw_dist⟩ := hy_mem ε hε
  refine ⟨InnerProductSpace.toDual ℂ H w, hwK, ?_⟩
  have heq : ℓ = InnerProductSpace.toDual ℂ H y :=
    ((InnerProductSpace.toDual ℂ H).apply_symm_apply ℓ).symm
  rw [heq, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]; exact hw_dist

private abbrev toEuclidean (u : Fin d → ℝ) : E := (EuclideanSpace.equiv (Fin d) ℝ).symm u

private lemma continuous_toEuclidean : Continuous (toEuclidean (d := d)) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

private lemma continuous_eval_tfShift {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (ι : H →L[ℂ] 𝓢'(E, ℂ)) {T : E → E → H →ₗ[ℂ] H}
    (hcompat : ∀ (x ξ : E) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (φ : 𝓢(E, ℂ)) (f : H) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      evalTemperedFunctional ι φ (T (toEuclidean p.1) (toEuclidean p.2) f)) := by
  have h1 :
      Continuous (fun q : E × E ↦ (ι f) (translateSchwartz (-q.1) (modulateSchwartz q.2 φ))) :=
    (ι f).continuous.comp (continuous_tfShiftSchwartz_dual φ)
  have h2 :
      Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (toEuclidean p.1, toEuclidean p.2)) :=
    (continuous_toEuclidean.comp continuous_fst).prodMk
      (continuous_toEuclidean.comp continuous_snd)
  have h3 := h1.comp h2
  have heq : ((fun q : E × E ↦ (ι f) (translateSchwartz (-q.1) (modulateSchwartz q.2 φ))) ∘
      fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ (toEuclidean p.1, toEuclidean p.2)) =
      fun p ↦ evalTemperedFunctional ι φ (T (toEuclidean p.1) (toEuclidean p.2) f) :=
    funext fun p ↦ by simp [evalTemperedFunctional_apply, hcompat, tfShiftTempered_apply]
  exact heq ▸ h3

private lemma continuous_span_evalTemperedFunctional {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {ι : H →L[ℂ] 𝓢'(E, ℂ)} {T : E → E → H →ₗ[ℂ] H}
    (hcompat : ∀ (x ξ : E) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (f : H) {ℓ : StrongDual ℂ H}
    (hℓ : ℓ ∈ Submodule.span ℂ (Set.range (evalTemperedFunctional ι))) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ℓ (T (toEuclidean p.1) (toEuclidean p.2) f)) := by
  induction hℓ using Submodule.span_induction with
  | mem _ h => rcases h with ⟨φ, rfl⟩; exact continuous_eval_tfShift ι hcompat φ f
  | zero => simpa using continuous_const
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul c _ _ ha => exact continuous_const.mul ha

/-- Weak continuity of `(u, v) ↦ T (toLp 2 u) (toLp 2 v) f` on `(Fin d → ℝ) × (Fin d → ℝ)`. -/
theorem weakContinuous_tfShiftHilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : H →L[ℂ] 𝓢'(E, ℂ)} (hinj : Function.Injective ι) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {T : E → E → H →ₗ[ℂ] H}
    (hcompat : ∀ (x ξ : E) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hbound : ∀ (x ξ : E) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖) (g f : H) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      ⟪g, T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f⟫_ℂ) := by
  change Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
    ⟪g, T (toEuclidean p.1) (toEuclidean p.2) f⟫_ℂ)
  rw [continuous_iff_continuousAt]; intro p₀; rw [Metric.continuousAt_iff]; intro ε hε
  let ℓ₀ : StrongDual ℂ H := InnerProductSpace.toDual ℂ H g
  have hM_pos : 0 < C₀ * ‖f‖ + 1 := by positivity
  obtain ⟨ℓ, hℓS, hℓ_dist⟩ := Metric.mem_closure_iff.mp
    ((dense_iff_closure_eq.mp (dense_span_evalTemperedFunctional hinj)).symm ▸ Set.mem_univ ℓ₀)
    (ε / (3 * (C₀ * ‖f‖ + 1))) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (continuous_span_evalTemperedFunctional hcompat f hℓS).continuousAt (ε / 3) (by positivity)
  refine ⟨δ, hδ_pos, fun p hp ↦ ?_⟩
  let w : H := T (toEuclidean p.1) (toEuclidean p.2) f
  let w₀ : H := T (toEuclidean p₀.1) (toEuclidean p₀.2) f
  have hbound_w : ‖w‖ ≤ C₀ * ‖f‖ + 1 := le_trans (hbound _ _ f) (by linarith)
  have hbound_w₀ : ‖w₀‖ ≤ C₀ * ‖f‖ + 1 := le_trans (hbound _ _ f) (by linarith)
  have he1 : ‖ℓ₀ w - ℓ w‖ ≤ ε / 3 := by
    calc ‖(ℓ₀ - ℓ) w‖ ≤ ‖ℓ₀ - ℓ‖ * ‖w‖ := (ℓ₀ - ℓ).le_opNorm w
      _ ≤ (ε / (3 * (C₀ * ‖f‖ + 1))) * (C₀ * ‖f‖ + 1) := by
          gcongr; rw [← dist_eq_norm]; exact hℓ_dist.le
      _ = ε / 3 := by field_simp [hM_pos.ne']
  have he2 : ‖ℓ w - ℓ w₀‖ < ε / 3 := by simpa [dist_eq_norm, w, w₀] using hδ hp
  have he3 : ‖ℓ w₀ - ℓ₀ w₀‖ ≤ ε / 3 := by
    calc ‖(ℓ - ℓ₀) w₀‖ ≤ ‖ℓ - ℓ₀‖ * ‖w₀‖ := (ℓ - ℓ₀).le_opNorm w₀
      _ ≤ (ε / (3 * (C₀ * ‖f‖ + 1))) * (C₀ * ‖f‖ + 1) := by
          gcongr; rw [norm_sub_rev, ← dist_eq_norm]; exact hℓ_dist.le
      _ = ε / 3 := by field_simp [hM_pos.ne']
  have hinner_eq : ∀ u : H, ⟪g, u⟫_ℂ = ℓ₀ u := fun _ ↦ rfl
  rw [dist_eq_norm, hinner_eq w, hinner_eq w₀]
  calc ‖ℓ₀ w - ℓ₀ w₀‖ = ‖(ℓ₀ w - ℓ w) + (ℓ w - ℓ w₀) + (ℓ w₀ - ℓ₀ w₀)‖ := by ring_nf
    _ ≤ ‖ℓ₀ w - ℓ w‖ + ‖ℓ w - ℓ w₀‖ + ‖ℓ w₀ - ℓ₀ w₀‖ := norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma norm_le_iff_forall_dense_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : ℕ → H) (hs : DenseRange s) (w : H) {r : ℝ} (hr : 0 ≤ r) :
    ‖w‖ ≤ r ↔ ∀ m : ℕ, ‖⟪s m, w⟫_ℂ‖ ≤ r * ‖s m‖ := by
  refine ⟨fun hw m ↦ ?_, fun h ↦ ?_⟩
  · calc ‖⟪s m, w⟫_ℂ‖ ≤ ‖s m‖ * ‖w‖ := norm_inner_le_norm _ _
      _ ≤ ‖s m‖ * r := by gcongr
      _ = r * ‖s m‖ := mul_comm _ _
  · have hex : ∀ m : ℕ, ∃ k : ℕ, dist (s k) w < 1 / (m + 1 : ℝ) := fun m ↦ by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hs w) (1 / (m + 1 : ℝ)) (by positivity)
      exact ⟨k, by simpa [dist_comm] using hk⟩
    choose u hu_dist using hex
    have hu : Tendsto (fun m ↦ s (u m)) atTop (𝓝 w) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun m hm ↦ lt_trans (hu_dist m) ?_⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)]
      have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have h2 : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; nlinarith
    have hcont : Continuous (fun x : H ↦ ‖⟪x, w⟫_ℂ‖) :=
      (Continuous.inner (𝕜 := ℂ) continuous_id continuous_const).norm
    have hlim : Tendsto (fun k ↦ ‖⟪s (u k), w⟫_ℂ‖) atTop (𝓝 ‖⟪w, w⟫_ℂ‖) := (hcont.tendsto w).comp hu
    have hrhs : Tendsto (fun k ↦ r * ‖s (u k)‖) atTop (𝓝 (r * ‖w‖)) :=
      ((continuous_const.mul continuous_norm).tendsto w).comp hu
    have hsq : ‖w‖ ^ 2 ≤ r * ‖w‖ := by
      simpa [inner_self_eq_norm_sq_to_K] using
        le_of_tendsto_of_tendsto hlim hrhs (Eventually.of_forall fun k ↦ h (u k))
    by_cases hw0 : ‖w‖ = 0
    · linarith
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0); nlinarith

/-- Pettis strong measurability of `(u, v) ↦ T (toLp 2 u) (toLp 2 v) f`
on `(Fin d → ℝ) × (Fin d → ℝ)`. -/
theorem aestronglyMeasurable_tfShiftHilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {ι : H →L[ℂ] 𝓢'(E, ℂ)} (hinj : Function.Injective ι) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    {T : E → E → H →ₗ[ℂ] H}
    (hcompat : ∀ (x ξ : E) (f : H), ι (T x ξ f) = tfShiftTempered x ξ (ι f))
    (hbound : ∀ (x ξ : E) (f : H), ‖T x ξ f‖ ≤ C₀ * ‖f‖) (f : H) :
    AEStronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f) volume := by
  borelize H; have : Nonempty H := ⟨0⟩
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq H
  let Φ : (Fin d → ℝ) × (Fin d → ℝ) → H := fun p ↦ T (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) f
  have hclosed_ball : ∀ (y : H) {r : ℝ}, 0 ≤ r → IsClosed (Φ ⁻¹' Metric.closedBall y r) := by
    intro y r hr
    have heq : Φ ⁻¹' Metric.closedBall y r = ⋂ m : ℕ, {p | ‖⟪s m, Φ p - y⟫_ℂ‖ ≤ r * ‖s m‖} := by
      ext p; simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, Set.mem_iInter,
        Set.mem_ofPred_eq]
      exact norm_le_iff_forall_dense_inner_le s hs (Φ p - y) hr
    rw [heq]; refine isClosed_iInter fun m ↦ ?_
    have hcont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ ‖⟪s m, Φ p⟫_ℂ - ⟪s m, y⟫_ℂ‖) :=
      ((weakContinuous_tfShiftHilbert hinj hC₀ hcompat hbound (s m) f).sub continuous_const).norm
    have heq_set : {p : (Fin d → ℝ) × (Fin d → ℝ) | ‖⟪s m, Φ p - y⟫_ℂ‖ ≤ r * ‖s m‖} =
        {p | ‖⟪s m, Φ p⟫_ℂ - ⟪s m, y⟫_ℂ‖ ≤ r * ‖s m‖} := by
      ext p; simp only [Set.mem_ofPred_eq, inner_sub_right]
    rw [heq_set]; exact isClosed_le hcont continuous_const
  have hmeas : Measurable Φ := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hcov : U = ⋃ q : {p : ℕ × ℕ // Metric.closedBall (s p.1) (1 / (p.2 + 1 : ℝ)) ⊆ U},
        Metric.closedBall (s q.1.1) (1 / (q.1.2 + 1 : ℝ)) := by
      ext z; simp only [Set.mem_iUnion, Subtype.exists]
      refine ⟨fun hz ↦ ?_, fun ⟨_, hsub, hz⟩ ↦ hsub hz⟩
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU z hz
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
      have hrad_lt : 1 / (k + 1 : ℝ) < δ / 2 := by
        rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
        have : 2 < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk; linarith
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp (hs z) (1 / (k + 1 : ℝ)) (by positivity)
      refine ⟨(n, k), fun w hw ↦ hball ?_, ?_⟩
      · rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hw
        calc dist w z ≤ dist w (s n) + dist (s n) z := dist_triangle _ _ _
          _ ≤ 1 / (k + 1 : ℝ) + 1 / (k + 1 : ℝ) :=
              add_le_add hw (by simpa [dist_comm] using hn.le)
          _ < δ / 2 + δ / 2 := add_lt_add hrad_lt hrad_lt
          _ = δ := add_halves δ
      · rw [Metric.mem_closedBall]; exact hn.le
    rw [hcov, Set.preimage_iUnion]
    exact MeasurableSet.iUnion fun q ↦ (hclosed_ball (s q.1.1) (by positivity)).measurableSet
  exact hmeas.stronglyMeasurable.aestronglyMeasurable

end WeakContinuityAndMeasurability

end Papers.arxiv_2407_08435
