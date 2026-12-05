module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Papoutsellis, Zeljko Kereta, and
   Kostas Papafitsoros, "Why do we regularise in every iteration for imaging inverse problems?",
   arXiv:2411.00688 (staged 2024-11-01), https://arxiv.org/abs/2411.00688. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   algorithms, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00688.DualROF
public import Papers.arxiv_2411_00688.PDHGSkip

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Verified Source Discrepancies and Counterexamples (`arXiv:2411.00688`)

Formal counterexamples and parameter verifications on genuine Hilbert, imaging, and probability
carriers satisfying all standing assumptions for all verified discrepancies in
Evangelos Papoutsellis, Zeljko Kereta, and Kostas Papafitsoros,
*Why do we regularise in every iteration for imaging inverse problems?* (`arXiv:2411.00688`).

## Main declarations

- **Erratum 1 (Algorithm 3 FISTA momentum and circular extrapolation, lines 210–211)**:
  `ImagingInverse.erratum1_literal_vs_repaired_fistaMomentum_zero`,
  `ImagingInverse.erratum1_literal_fistaMomentum_one_violates_weight_eq`,
  `ImagingInverse.erratum1_fista_circular_step_counterexample`.
- **Erratum 2 (ProxSkip expected proximal complexity, line 255)**:
  `ImagingInverse.erratum2_proxSkip_expected_prox_complexity_gap`.
- **Erratum 3 (Dual-ROF projection formula, line 286)**:
  `ImagingInverse.erratum3_literalProjC_escapes_dualBall`,
  `ImagingInverse.erratum3_literalProjC_not_idempotent_on_dualBall`,
  `ImagingInverse.erratum3_literalProjC_global_vs_pixelwise_two_pixel`.
- **Erratum 4 (Algorithm 6 PDHGSkip-2 index shifts, lines 548–549)**:
  `ImagingInverse.erratum4_literal_pdhgSkip2_diverges_from_pdhg`,
  `ImagingInverse.erratum4_literal_pdhgSkip2_h_update_mismatch`.
- **Erratum 5 (ProjGD fixed stepsize endpoint `γ = 2 / ‖D‖ ^ 2`, line 283)**:
  `ImagingInverse.erratum5_projGD_endpoint_two_cycle`.
- **Section 2.2 caption parameter verification (lines 314, 321, 399)**:
  `ImagingInverse.section22_epsilon_caption_vs_optimal_prob`.

## Source correspondence

Read against `arxiv_version.tex` (`arXiv:2411.00688`):

- `\label{alg:FISTA}` (lines 210–211):
  `ImagingInverse.erratum1_literal_vs_repaired_fistaMomentum_zero`,
  `ImagingInverse.erratum1_literal_fistaMomentum_one_violates_weight_eq`,
  `ImagingInverse.erratum1_fista_circular_step_counterexample`.
- Subsection "The ProxSkip algorithm" (line 255):
  `ImagingInverse.erratum2_proxSkip_expected_prox_complexity_gap`.
- `\label{eq:projection_c}` (line 286):
  `ImagingInverse.erratum3_literalProjC_escapes_dualBall`,
  `ImagingInverse.erratum3_literalProjC_not_idempotent_on_dualBall`,
  `ImagingInverse.erratum3_literalProjC_global_vs_pixelwise_two_pixel`.
- `\label{alg:PDHGSkip}` (lines 548–549):
  `ImagingInverse.erratum4_literal_pdhgSkip2_diverges_from_pdhg`,
  `ImagingInverse.erratum4_literal_pdhgSkip2_h_update_mismatch`.
- Section 2.1 (`\label{sec:dualTV}`, line 283):
  `ImagingInverse.erratum5_projGD_endpoint_two_cycle`.
- Section 2.2 (`\label{fig_shapes_images:main}`, lines 314, 321, 399):
  `ImagingInverse.section22_epsilon_caption_vs_optimal_prob`.

## Formalization Notes

Each theorem in this module exhibits an explicit counterexample or exact parameter check on a
genuine carrier satisfying all standing hypotheses of `arXiv:2411.00688`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ImagingInverse

/-! ### 1. Erratum 1: FISTA momentum and circular extrapolation (lines 210–211) -/

section Erratum1

/-- At step `k = 0`, the causal FISTA momentum vanishes (`a₀ = 0`), whereas the unshifted ratio
`literalFistaMomentum 0 = t₀ / t₁` is strictly positive and differs from `repairedFistaMomentum 0`.
-/
theorem erratum1_literal_vs_repaired_fistaMomentum_zero :
    repairedFistaMomentum 0 = 0 ∧ 0 < literalFistaMomentum 0 ∧
      literalFistaMomentum 0 ≠ repairedFistaMomentum 0 := by
  have hrep : repairedFistaMomentum 0 = 0 := repairedFistaMomentum_zero
  have hlit_pos : 0 < literalFistaMomentum 0 := by
    rw [literalFistaMomentum_zero]
    exact div_pos one_pos (TauCeti.nesterovWeight_pos 1)
  exact ⟨hrep, hlit_pos, hrep ▸ hlit_pos.ne'⟩

/-- At step `k = 1`, `repairedFistaMomentum 1` satisfies the Nesterov weight relation
`a₁ * t₂ = t₁ - 1`, whereas `literalFistaMomentum 1 = t₀ / t₂` violates this relation and
strictly exceeds `repairedFistaMomentum 1`. -/
theorem erratum1_literal_fistaMomentum_one_violates_weight_eq :
    repairedFistaMomentum 1 * TauCeti.nesterovWeight 2 = TauCeti.nesterovWeight 1 - 1 ∧
      literalFistaMomentum 1 * TauCeti.nesterovWeight 2 ≠ TauCeti.nesterovWeight 1 - 1 ∧
      repairedFistaMomentum 1 < literalFistaMomentum 1 := by
  have ht2 : 0 < TauCeti.nesterovWeight 2 := TauCeti.nesterovWeight_pos 2
  have hrep :
      repairedFistaMomentum 1 * TauCeti.nesterovWeight 2 = TauCeti.nesterovWeight 1 - 1 := by
    rw [repairedFistaMomentum_def, div_mul_cancel₀ _ ht2.ne']
  have hlit : literalFistaMomentum 1 * TauCeti.nesterovWeight 2 = 1 := by
    rw [literalFistaMomentum_def, Nat.sub_self, TauCeti.nesterovWeight_zero,
      div_mul_cancel₀ _ ht2.ne']
  have ht1_lt : TauCeti.nesterovWeight 1 < 2 := by
    rw [TauCeti.nesterovWeight_succ, TauCeti.nesterovWeight_zero, one_pow, mul_one,
      show (1 + 4 : ℝ) = 5 by norm_num]
    have hsqrt : Real.sqrt 5 < 3 :=
      (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).2 (by norm_num)
    linarith
  have hlt : repairedFistaMomentum 1 < literalFistaMomentum 1 := by
    rw [repairedFistaMomentum_def, literalFistaMomentum_def, Nat.sub_self,
      TauCeti.nesterovWeight_zero]
    exact div_lt_div_of_pos_right (by linarith) ht2
  exact ⟨hrep, by rw [hlit]; linarith, hlt⟩

private lemma fista_circular_k0_unique {a : ℝ} (ha : 0 < a) :
    (∃ xBar₁ x₁' : ℝ,
      xBar₁ = 0 + a * (0 - x₁') ∧ x₁' = xBar₁ - (1 / 2) * (xBar₁ - 1) ∧ x₁' ≠ 1 / 2) ∧
    (∀ xBar₁ x₁' : ℝ,
      xBar₁ = 0 + a * (0 - x₁') → x₁' = xBar₁ - (1 / 2) * (xBar₁ - 1) → x₁' ≠ 1 / 2) := by
  have hden : 0 < 2 + a := by linarith
  refine ⟨⟨-a * (1 / (2 + a)), 1 / (2 + a), by ring, ?_, ?_⟩, fun xBar₁ x₁' h1 h2 heq ↦ ?_⟩
  · field_simp [hden.ne']
    ring
  · intro heq
    have hmul : (1 : ℝ) * 2 = 1 * (2 + a) := by
      have := (div_eq_div_iff hden.ne' (by norm_num : (2 : ℝ) ≠ 0)).1 heq
      linarith
    linarith
  · rw [heq] at h1
    linarith

private lemma fista_circular_k1_unique {a : ℝ} (ha : 0 < a) :
    (∃ xBar₂ x₂' : ℝ,
      xBar₂ = 1 / 2 + a * (1 / 2 - x₂') ∧ x₂' = xBar₂ - (1 / 2) * (xBar₂ - 1) ∧
        x₂' ≠ 3 / 4) ∧
    (∀ xBar₂ x₂' : ℝ,
      xBar₂ = 1 / 2 + a * (1 / 2 - x₂') → x₂' = xBar₂ - (1 / 2) * (xBar₂ - 1) →
        x₂' ≠ 3 / 4) := by
  have hden : 0 < 4 + 2 * a := by linarith
  refine ⟨⟨1 / 2 + a * (1 / 2 - (3 + a) / (4 + 2 * a)), (3 + a) / (4 + 2 * a), rfl, ?_, ?_⟩,
      fun xBar₂ x₂' h1 h2 heq ↦ ?_⟩
  · field_simp [hden.ne']
    ring
  · intro heq
    have hmul := (div_eq_div_iff hden.ne' (by norm_num : (4 : ℝ) ≠ 0)).1 heq
    linarith
  · rw [heq] at h1
    linarith

/-- On the `1`-strongly convex, `1`-smooth quadratic `f x = (1 / 2) * (x - 1) ^ 2` with `ψ = 0`,
`γ = 1 / 2`, and `x₀ = 0`, causal FISTA gives `x₁ = 1 / 2` and `x₂ = 3 / 4`. In contrast, the
self-referential extrapolation `xBar_{k+1} = x_k + a_k (x_k - x'_{k+1})` has a unique solution at
`k = 0` with
`literalFistaMomentum 0` and at `k = 1` with either `literalFistaMomentum 1` or
`repairedFistaMomentum 1`, and in every case it disagrees with `fistaIterX`. -/
theorem erratum1_fista_circular_step_counterexample :
    let f : ℝ → ℝ := fun x ↦ 1 / 2 * (x - 1) ^ 2
    let gradF : ℝ → ℝ := fun x ↦ x - 1
    let x₁ : ℝ := fistaIterX gradF 0 (1 / 2) 0 1
    let x₂ : ℝ := fistaIterX gradF 0 (1 / 2) 0 2
    StrongConvexOn Set.univ 1 f ∧
      TauCeti.HasLipschitzGrad 1 f gradF ∧
      IsCompositeMinimizer f 0 1 ∧
      x₁ = 1 / 2 ∧
      x₂ = 3 / 4 ∧
      (∃ xBar₁ x₁' : ℝ,
        xBar₁ = 0 + literalFistaMomentum 0 * (0 - x₁') ∧
        x₁' = xBar₁ - (1 / 2) * gradF xBar₁ ∧ x₁' ≠ x₁) ∧
      (∀ xBar₁ x₁' : ℝ,
        xBar₁ = 0 + literalFistaMomentum 0 * (0 - x₁') →
        x₁' = xBar₁ - (1 / 2) * gradF xBar₁ → x₁' ≠ x₁) ∧
      (∃ xBar₂ x₂' : ℝ,
        xBar₂ = x₁ + literalFistaMomentum 1 * (x₁ - x₂') ∧
        x₂' = xBar₂ - (1 / 2) * gradF xBar₂ ∧ x₂' ≠ x₂) ∧
      (∀ xBar₂ x₂' : ℝ,
        xBar₂ = x₁ + literalFistaMomentum 1 * (x₁ - x₂') →
        x₂' = xBar₂ - (1 / 2) * gradF xBar₂ → x₂' ≠ x₂) ∧
      (∃ xBar₂ x₂' : ℝ,
        xBar₂ = x₁ + repairedFistaMomentum 1 * (x₁ - x₂') ∧
        x₂' = xBar₂ - (1 / 2) * gradF xBar₂ ∧ x₂' ≠ x₂) ∧
      (∀ xBar₂ x₂' : ℝ,
        xBar₂ = x₁ + repairedFistaMomentum 1 * (x₁ - x₂') →
        x₂' = xBar₂ - (1 / 2) * gradF xBar₂ → x₂' ≠ x₂) := by
  intro f gradF x₁ x₂
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    refine ⟨convex_univ, fun u _ v _ a c ha hc hac ↦ ?_⟩
    have hbase := (TauCeti.strongConvexOn_half_mul_norm_sq (E := ℝ) 1).2
      (Set.mem_univ (u - 1)) (Set.mem_univ (v - 1)) ha hc hac
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at hbase ⊢
    have hshift : a * u + c * v - 1 = a * (u - 1) + c * (v - 1) := by linarith
    have hdiff : (u - 1) - (v - 1) = u - v := by ring
    dsimp only [f]
    rw [hshift]
    rw [hdiff] at hbase
    exact hbase
  have hf_sm : TauCeti.HasLipschitzGrad 1 f gradF := by
    refine (TauCeti.hasLipschitzGrad_iff).2 ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hd0 : HasFDerivAt (fun w : ℝ ↦ w - 1) (ContinuousLinearMap.id ℝ ℝ) x :=
        (hasFDerivAt_id x).sub_const 1
      have hd2 := (hd0.pow 2).const_mul (1 / 2 : ℝ)
      have hfeq : (fun w : ℝ ↦ 1 / 2 * (w - 1) ^ 2) = f := rfl
      rw [hfeq] at hd2
      refine hd2.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
        innerSL_apply_apply, RCLike.inner_apply, conj_trivial, nsmul_eq_mul, smul_eq_mul,
        Nat.cast_ofNat, gradF]
      ring
    · simp only [gradF, Real.norm_eq_abs, one_mul, sub_sub_sub_cancel_right, le_rfl]
  have hmin : IsCompositeMinimizer f 0 1 := by
    rw [isCompositeMinimizer_iff]
    intro z
    rw [TauCeti.erealCompositeObj_zero_right, TauCeti.erealCompositeObj_zero_right,
      EReal.coe_le_coe_iff]
    dsimp only [f]
    rw [sub_self]
    nlinarith [sq_nonneg (z - 1)]
  have hx₁ : x₁ = 1 / 2 := by
    dsimp only [x₁]
    rw [fistaIterX_succ gradF 0 (by norm_num) 0 0, fistaIterY_zero,
      pgdStep_zero_regularizer gradF (by norm_num), gdStep_def]
    norm_num [gradF]
  have hx₂ : x₂ = 3 / 4 := by
    dsimp only [x₂]
    rw [fistaIterX_succ gradF 0 (by norm_num) 0 1, fistaIterY_one,
      show fistaIterX gradF 0 (1 / 2) 0 1 = x₁ from rfl, hx₁,
      pgdStep_zero_regularizer gradF (by norm_num), gdStep_def]
    norm_num [gradF]
  have ha0 : 0 < literalFistaMomentum 0 := erratum1_literal_vs_repaired_fistaMomentum_zero.2.1
  have ha1_lit : 0 < literalFistaMomentum 1 := by
    rw [literalFistaMomentum_def]
    exact div_pos (TauCeti.nesterovWeight_pos _) (TauCeti.nesterovWeight_pos _)
  have ha1_rep : 0 < repairedFistaMomentum 1 := by
    rw [repairedFistaMomentum_def]
    have hlt : 1 < TauCeti.nesterovWeight 1 := by
      rw [← TauCeti.nesterovWeight_zero]
      exact TauCeti.nesterovWeight_strictMono Nat.zero_lt_one
    exact div_pos (sub_pos.2 hlt) (TauCeti.nesterovWeight_pos 2)
  have hk0 := fista_circular_k0_unique ha0
  have hk1_lit := fista_circular_k1_unique ha1_lit
  have hk1_rep := fista_circular_k1_unique ha1_rep
  refine ⟨hf_sc, hf_sm, hmin, hx₁, hx₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hx₁, gradF] using hk0.1
  · simpa only [hx₁, gradF] using hk0.2
  · simpa only [hx₁, hx₂, gradF] using hk1_lit.1
  · simpa only [hx₁, hx₂, gradF] using hk1_lit.2
  · simpa only [hx₁, hx₂, gradF] using hk1_rep.1
  · simpa only [hx₁, hx₂, gradF] using hk1_rep.2

end Erratum1

/-! ### 2. Erratum 2: Expected proximal evaluations in ProxSkip (line 255) -/

section Erratum2

/-- For every constant `C : ℝ`, there exists an `L`-smooth `μ`-strongly convex quadratic
`f u = (L / 2) * u 0 ^ 2 + (μ / 2) * u 1 ^ 2` on `EuclideanSpace ℝ (Fin 2)` (`0 < μ ≤ L = 1`,
optimal probability `p = √(μ / L) ∈ (0, 1]`, stepsize `γ = 1 / L`, `ψ = 0`) and a genuine
`ProxSkipTrajectory` reaching `𝔼[Ψ_K] ≤ ε` in `K = ⌈(L / μ) log(1 / ε)⌉` steps such that
`p * (L / μ) = 1 / p` strictly exceeds `C * (1 / √p)` (and for `0 < ε < Ψ₀`,
`C * ((1 / √p) * log(Ψ₀ / ε)) < p * ((L / μ) * log(Ψ₀ / ε))`), refuting an
`O((1 / √p) log(1 / ε))` expected-proximal-calls bound. -/
theorem erratum2_proxSkip_expected_prox_complexity_gap (C : ℝ) :
    ∃ (μ L p : ℝ), 0 < μ ∧ μ ≤ L ∧ L = 1 ∧ 0 < p ∧ p ≤ 1 ∧ p = Real.sqrt (μ / L) ∧
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (L / 2) * u 0 ^ 2 + (μ / 2) * u 1 ^ 2
      let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun u ↦ WithLp.toLp 2 ![L * u 0, μ * u 1]
      StrongConvexOn Set.univ μ f ∧
        TauCeti.HasLipschitzGrad L f gradF ∧
        IsMinOn (TauCeti.erealCompositeObj f 0) Set.univ 0 ∧
        p * (L / μ) = 1 / p ∧
        C * (1 / Real.sqrt p) < p * (L / μ) ∧
        (∀ ⦃ε Ψ₀ : ℝ⦄, 0 < ε → ε < Ψ₀ →
          C * ((1 / Real.sqrt p) * Real.log (Ψ₀ / ε)) <
            p * ((L / μ) * Real.log (Ψ₀ / ε))) ∧
        (∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (μ₀ : @Measure Ω₀ mΩ₀),
          @IsProbabilityMeasure Ω₀ mΩ₀ μ₀ ∧
          ∃ R : @ProxSkipTrajectory (EuclideanSpace ℝ (Fin 2)) _ _ _ Ω₀ mΩ₀
              gradF 0 (1 / L) p μ₀,
            R.x₀ = WithLp.toLp 2 ![1, 0] ∧ R.h₀ = 0 ∧
            proxSkipLyapunov (1 / L) p 0 (gradF 0) R.x₀ R.h₀ = 1 ∧
            ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
              let K : ℕ := Nat.ceil ((L / μ) * Real.log (1 / ε))
              ∫ ω, proxSkipLyapunov (1 / L) p 0 (gradF 0) (R.x K ω) (R.h K ω) ∂μ₀ ≤ ε ∧
              C * ((1 / Real.sqrt p) * Real.log (1 / ε)) <
                ∫ ω, (∑ k ∈ Finset.range K, if R.θ k ω then (1 : ℝ) else 0) ∂μ₀) := by
  let M : ℝ := max C 1 + 1
  have hM1 : 1 < M := lt_of_le_of_lt (le_max_right C 1) (lt_add_one _)
  have hMC : C < M := lt_of_le_of_lt (le_max_left C 1) (lt_add_one _)
  have hM0 : 0 < M := zero_lt_one.trans hM1
  let L : ℝ := 1
  let μ : ℝ := 1 / M ^ 4
  let p : ℝ := Real.sqrt (μ / L)
  have hM2 : 1 < M ^ 2 := by nlinarith
  have hM4 : 1 < M ^ 4 := by nlinarith
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hμL : μ ≤ L := by
    dsimp [μ, L]
    rw [div_le_one (by positivity)]
    exact hM4.le
  have hp_eq : p = 1 / M ^ 2 := by
    dsimp only [p, μ, L]
    rw [div_one, show (1 / M ^ 4 : ℝ) = (1 / M ^ 2) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity)]
  have hp_pos : 0 < p := hp_eq ▸ by positivity
  have hp_le : p ≤ 1 := by
    rw [hp_eq, div_le_one (by positivity)]
    exact hM2.le
  have hsqrt_p : Real.sqrt p = 1 / M := by
    rw [hp_eq, show (1 / M ^ 2 : ℝ) = (1 / M) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity)]
  have hinv_sqrt : 1 / Real.sqrt p = M := by
    rw [hsqrt_p, one_div_one_div]
  have hpLμ : p * (L / μ) = M ^ 2 := by
    rw [hp_eq]
    dsimp [L, μ]
    field_simp [hM0.ne']
  have hgap_base : C * (1 / Real.sqrt p) < p * (L / μ) := by
    rw [hinv_sqrt, hpLμ]
    nlinarith
  have hprod_eq : p * (L / μ) = 1 / p := by
    rw [hpLμ, hp_eq, one_div_one_div]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (L / 2) * u 0 ^ 2 + (μ / 2) * u 1 ^ 2
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ WithLp.toLp 2 ![L * u 0, μ * u 1]
  have hf_eq (u : EuclideanSpace ℝ (Fin 2)) :
      f u = μ / 2 * ‖u‖ ^ 2 + (L - μ) / 2 * (u 0) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    dsimp only [f]
    ring
  have hf_sc : StrongConvexOn Set.univ μ f := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hbase := (TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) μ).2
      (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    have hsq0 : (a * u 0 + b * v 0) ^ 2 ≤ a * u 0 ^ 2 + b * v 0 ^ 2 := by
      have hdiff : a * u 0 ^ 2 + b * v 0 ^ 2 - (a * u 0 + b * v 0) ^ 2 =
          a * b * (u 0 - v 0) ^ 2 := by
        conv_lhs => rw [← mul_one (a * u 0 ^ 2), ← mul_one (b * v 0 ^ 2), ← hab]
        ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (u 0 - v 0)]
    have hsmul0 : ((a • u + b • v : EuclideanSpace ℝ (Fin 2)) 0) = a * u 0 + b * v 0 := by
      simp [smul_eq_mul]
    have hcoeff : 0 ≤ (L - μ) / 2 := by linarith
    simp only [smul_eq_mul] at hbase ⊢
    rw [hf_eq (a • u + b • v), hf_eq u, hf_eq v, hsmul0]
    nlinarith
  have hf_sm : TauCeti.HasLipschitzGrad L f gradF := by
    refine (TauCeti.hasLipschitzGrad_iff).2 ⟨by linarith, fun u ↦ ?_, fun u v ↦ ?_⟩
    · have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have h0sq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (L / 2) * (w 0) ^ 2)
          ((L * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u := by
        simpa only [pow_one] using ((hp0.pow 2).const_mul (L / 2)).congr_fderiv
          (by apply ContinuousLinearMap.ext; intro w; simp [smul_eq_mul]; ring)
      have h1sq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (μ / 2) * (w 1) ^ 2)
          ((μ * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
        simpa only [pow_one] using ((hp1.pow 2).const_mul (μ / 2)).congr_fderiv
          (by apply ContinuousLinearMap.ext; intro w; simp [smul_eq_mul]; ring)
      have hsum := h0sq.add h1sq
      have hfeq : ((fun w : EuclideanSpace ℝ (Fin 2) ↦ (L / 2) * (w 0) ^ 2) +
          fun w ↦ (μ / 2) * (w 1) ^ 2) = f := by
        ext w; simp only [Pi.add_apply]; dsimp only [f]
      rw [hfeq] at hsum
      refine hsum.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro w
      simp only [add_apply, smul_apply, innerSL_apply_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, gradF, smul_eq_mul]
      change L * u 0 * w 0 + μ * u 1 * w 1 = w 0 * (L * u 0) + w 1 * (μ * u 1)
      ring
    · have hsq : ‖gradF u - gradF v‖ ^ 2 ≤ (L * ‖u - v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [gradF, WithLp.ofLp_sub, Pi.sub_apply]
        have hμsq : μ ^ 2 ≤ L ^ 2 := by nlinarith
        have h1 : (μ * u 1 - μ * v 1) ^ 2 ≤ L ^ 2 * (u 1 - v 1) ^ 2 := by
          rw [show μ * u 1 - μ * v 1 = μ * (u 1 - v 1) by ring, mul_pow]
          exact mul_le_mul_of_nonneg_right hμsq (sq_nonneg _)
        have h0 : (L * u 0 - L * v 0) ^ 2 = L ^ 2 * (u 0 - v 0) ^ 2 := by ring
        change (L * u 0 - L * v 0) ^ 2 + (μ * u 1 - μ * v 1) ^ 2 ≤
          L ^ 2 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2)
        nlinarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hmin : IsMinOn (TauCeti.erealCompositeObj f 0) Set.univ 0 := by
    rw [isMinOn_univ_iff]
    intro w
    rw [TauCeti.erealCompositeObj_zero_right, TauCeti.erealCompositeObj_zero_right,
      EReal.coe_le_coe_iff]
    have hf0 : f 0 = 0 := by simp [f]
    have hfw : 0 ≤ f w := by dsimp only [f]; positivity
    linarith
  have hlog_gap : ∀ ⦃ε Ψ₀ : ℝ⦄, 0 < ε → ε < Ψ₀ →
      C * ((1 / Real.sqrt p) * Real.log (Ψ₀ / ε)) < p * ((L / μ) * Real.log (Ψ₀ / ε)) := by
    intro ε Ψ₀ hε hεΨ
    have hlog_pos : 0 < Real.log (Ψ₀ / ε) := Real.log_pos ((one_lt_div hε).2 hεΨ)
    calc C * ((1 / Real.sqrt p) * Real.log (Ψ₀ / ε))
        = (C * (1 / Real.sqrt p)) * Real.log (Ψ₀ / ε) := by ring
      _ < (p * (L / μ)) * Real.log (Ψ₀ / ε) := mul_lt_mul_of_pos_right hgap_base hlog_pos
      _ = p * ((L / μ) * Real.log (Ψ₀ / ε)) := by ring
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  obtain ⟨Ω₀, mΩ₀, μ₀, hprob, R, hRx0, hRh0⟩ := exists_proxSkipTrajectory gradF 0
    (by norm_num [L] : (0 : ℝ) < 1 / L) hp_pos hp_le x₀ 0
  have hgrad0 : gradF 0 = 0 := by
    ext i; fin_cases i <;> simp [gradF]
  have hΨ₀ : proxSkipLyapunov (1 / L) p 0 (gradF 0) R.x₀ R.h₀ = 1 := by
    rw [proxSkipLyapunov_def, hRx0, hRh0, hgrad0, sub_zero, sub_zero, norm_zero,
      zero_pow two_ne_zero, mul_zero, add_zero, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    norm_num [x₀]
  have hconv0 : Convex ℝ
      {q : EuclideanSpace ℝ (Fin 2) × ℝ | (0 : EuclideanSpace ℝ (Fin 2) → EReal) q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hq₁ hq₂ ⊢
    norm_cast at hq₁ hq₂ ⊢
    exact add_nonneg (mul_nonneg ha hq₁) (mul_nonneg hb hq₂)
  refine ⟨μ, L, p, hμ_pos, hμL, rfl, hp_pos, hp_le, rfl, hf_sc, hf_sm, hmin, hprod_eq,
    hgap_base, hlog_gap, Ω₀, mΩ₀, μ₀, hprob, R, hRx0, hRh0, hΨ₀, fun ε hε hε1 ↦ ?_⟩
  intro K
  have hK_le : (L / μ) * Real.log (1 / ε) ≤ (K : ℝ) := Nat.le_ceil _
  have hlyap_eps := R.integral_proxSkipLyapunov_le_eps_of_log hμ_pos (by linarith : 0 < L) hμL
    hf_sc hf_sm (TauCeti.isProper_coe (0 : EuclideanSpace ℝ (Fin 2) → ℝ)) hconv0
    lowerSemicontinuous_const hmin rfl le_rfl hε zero_lt_one hΨ₀.le hK_le
  have hexp_eq := R.expected_proxCalls_eq K
  have hlt_calls : C * ((1 / Real.sqrt p) * Real.log (1 / ε)) < (K : ℝ) * p := by
    have h1 := hlog_gap hε hε1
    have h2 : p * ((L / μ) * Real.log (1 / ε)) ≤ (K : ℝ) * p := by
      rw [mul_comm (K : ℝ) p]
      exact mul_le_mul_of_nonneg_left hK_le hp_pos.le
    exact h1.trans_le h2
  exact ⟨hlyap_eps, hexp_eq ▸ hlt_calls⟩

end Erratum2

/-! ### 3. Erratum 3: Dual-ROF projection formula `\label{eq:projection_c}` (line 286) -/

section Erratum3

private lemma norm_pair_fst {a : ℝ} (ha : 0 ≤ a) :
    ‖(WithLp.toLp 2 ![a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ = a := by
  have hsq : ‖(WithLp.toLp 2 ![a, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq ha]

private lemma norm_dualField_one_one (x : DualFieldSpace 1 1) : ‖x‖ = ‖x (0, 0)‖ := by
  have hsq : ‖x‖ ^ 2 = ‖x (0, 0)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (norm_nonneg _)]

/-- At `α = 1 / 2` on a `1 × 1` dual field `x₀` with value `(2, 0)` at
`(0, 0)`, `literalGlobalProjC (1 / 2) x₀` has norm `1 > 1 / 2` and escapes `dualBall 1 1 (1 / 2)`,
whereas `projL2InfBall (1 / 2) x₀` belongs to `dualBall 1 1 (1 / 2)`. -/
theorem erratum3_literalProjC_escapes_dualBall :
    let x₀ : DualFieldSpace 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![(2 : ℝ), 0]
    ‖literalGlobalProjC (1 / 2) x₀ (0, 0)‖ = 1 ∧
      (1 / 2 : ℝ) < ‖literalGlobalProjC (1 / 2) x₀ (0, 0)‖ ∧
      literalGlobalProjC (1 / 2) x₀ ∉ dualBall 1 1 (1 / 2) ∧
      projL2InfBall (1 / 2) x₀ ∈ dualBall 1 1 (1 / 2) := by
  intro x₀
  have hx₀_pix : ‖x₀ (0, 0)‖ = 2 := norm_pair_fst (by norm_num)
  have hx₀_norm : ‖x₀‖ = 2 := (norm_dualField_one_one x₀).trans hx₀_pix
  have hnorm_lit : ‖literalGlobalProjC (1 / 2) x₀ (0, 0)‖ = 1 := by
    rw [literalGlobalProjC_apply, hx₀_norm, norm_smul, hx₀_pix,
      show max (1 / 2 : ℝ) 2 = 2 by norm_num, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hnot : literalGlobalProjC (1 / 2) x₀ ∉ dualBall 1 1 (1 / 2) := by
    intro hmem
    have hle := mem_dualBall_iff.1 hmem (0, 0)
    linarith
  exact ⟨hnorm_lit, by linarith, hnot, mem_dualBall_projL2InfBall (by norm_num) x₀⟩

/-- At `α = 1 / 2`, the feasible point `x₁ ∈ dualBall 1 1 (1 / 2)` with value `(1 / 4, 0)` at
`(0, 0)` is scaled outward to `(1 / 2, 0)` by `literalGlobalProjC (1 / 2)`, violating both the
fixed-point property on `dualBall 1 1 (1 / 2)` and idempotency, whereas `projL2InfBall (1 / 2)`
fixes `x₁`. -/
theorem erratum3_literalProjC_not_idempotent_on_dualBall :
    let x₁ : DualFieldSpace 1 1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 ![(1 / 4 : ℝ), 0]
    x₁ ∈ dualBall 1 1 (1 / 2) ∧
      literalGlobalProjC (1 / 2) x₁ ≠ x₁ ∧
      literalGlobalProjC (1 / 2) (literalGlobalProjC (1 / 2) x₁) ≠
        literalGlobalProjC (1 / 2) x₁ ∧
      projL2InfBall (1 / 2) x₁ = x₁ := by
  intro x₁
  have hx₁_pix : ‖x₁ (0, 0)‖ = 1 / 4 := norm_pair_fst (by norm_num)
  have hx₁_mem : x₁ ∈ dualBall 1 1 (1 / 2) := fun p ↦ by
    rcases p with ⟨i, j⟩
    fin_cases i; fin_cases j
    linarith
  have hx₁_norm : ‖x₁‖ = 1 / 4 := (norm_dualField_one_one x₁).trans hx₁_pix
  have hlit_val : literalGlobalProjC (1 / 2) x₁ (0, 0) 0 = 1 / 2 := by
    rw [literalGlobalProjC_apply, hx₁_norm, show max (1 / 2 : ℝ) (1 / 4) = 1 / 2 by norm_num]
    norm_num [x₁]
  have hlit_ne : literalGlobalProjC (1 / 2) x₁ ≠ x₁ := by
    intro h
    have h0 := congrArg (fun q : DualFieldSpace 1 1 ↦ q (0, 0) 0) h
    rw [hlit_val] at h0
    norm_num [x₁] at h0
  have hy_norm : ‖literalGlobalProjC (1 / 2) x₁‖ = 1 / 2 := by
    rw [norm_dualField_one_one, literalGlobalProjC_apply, hx₁_norm, norm_smul, hx₁_pix,
      show max (1 / 2 : ℝ) (1 / 4) = 1 / 2 by norm_num, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hlit2_ne :
      literalGlobalProjC (1 / 2) (literalGlobalProjC (1 / 2) x₁) ≠
        literalGlobalProjC (1 / 2) x₁ := by
    intro h
    have h0 := congrArg (fun q : DualFieldSpace 1 1 ↦ q (0, 0) 0) h
    rw [literalGlobalProjC_apply, hy_norm, show max (1 / 2 : ℝ) (1 / 2) = 1 / 2 by norm_num,
      PiLp.smul_apply, smul_eq_mul, hlit_val] at h0
    norm_num at h0
  exact ⟨hx₁_mem, hlit_ne, hlit2_ne, projL2InfBall_of_mem hx₁_mem⟩

/-- Even at `α = 1`, on the `1 × 2` dual field `x` with `(2, 0)` at pixel `(0, 0)` and
`(1 / 2, 0)` at pixel `(0, 1)`, `literalGlobalProjC 1 x` rescales pixel `(0, 1)` strictly inside
the ball to norm `1 / √17 < 1 / 2`, whereas `projL2InfBall 1 x` fixes pixel `(0, 1)` at norm
`1 / 2` and projects only pixel `(0, 0)` to norm `1`. -/
theorem erratum3_literalProjC_global_vs_pixelwise_two_pixel :
    let x : DualFieldSpace 1 2 := WithLp.toLp 2 fun p : Fin 1 × Fin 2 ↦
      if p.2 = 0 then WithLp.toLp 2 ![(2 : ℝ), 0] else WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
    ‖literalGlobalProjC 1 x (0, 1)‖ = 1 / Real.sqrt 17 ∧
      ‖literalGlobalProjC 1 x (0, 1)‖ < 1 / 2 ∧
      ‖projL2InfBall 1 x (0, 1)‖ = 1 / 2 ∧
      ‖projL2InfBall 1 x (0, 0)‖ = 1 ∧
      literalGlobalProjC 1 x ≠ projL2InfBall 1 x := by
  intro x
  have hx00 : ‖x (0, 0)‖ = 2 := by
    simpa only [x, ite_true] using norm_pair_fst (a := (2 : ℝ)) (by norm_num)
  have hx01 : ‖x (0, 1)‖ = 1 / 2 := by
    have h01 : ((1 : Fin 2) = 0) ↔ False := by decide
    simpa only [x, h01, ite_false] using norm_pair_fst (a := (1 / 2 : ℝ)) (by norm_num)
  have hx_norm : ‖x‖ = Real.sqrt 17 / 2 := by
    have hsq : ‖x‖ ^ 2 = 17 / 4 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
        hx00, hx01]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt17_gt : 2 < Real.sqrt 17 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hmax : max (1 : ℝ) ‖x‖ = Real.sqrt 17 / 2 := by
    rw [hx_norm, max_eq_right (by linarith)]
  have hlit_norm : ‖literalGlobalProjC 1 x (0, 1)‖ = 1 / Real.sqrt 17 := by
    rw [literalGlobalProjC_apply, hmax, norm_smul, hx01,
      Real.norm_of_nonneg (by positivity)]
    field_simp [(by linarith : (0 : ℝ) < Real.sqrt 17).ne']
  have hlit_lt : ‖literalGlobalProjC 1 x (0, 1)‖ < 1 / 2 := by
    rw [hlit_norm, div_lt_div_iff₀ (by linarith : (0 : ℝ) < Real.sqrt 17) (by norm_num)]
    linarith
  have hproj01 : ‖projL2InfBall 1 x (0, 1)‖ = 1 / 2 := by
    rw [projL2InfBall_apply,
      TauCeti.projClosedBall_of_norm_sub_le (by rw [sub_zero, hx01]; norm_num), hx01]
  have hproj00 : ‖projL2InfBall 1 x (0, 0)‖ = 1 := by
    rw [projL2InfBall_apply,
      TauCeti.projClosedBall_of_lt_norm_sub (by rw [sub_zero, hx00]; norm_num),
      zero_add, sub_zero, hx00, norm_smul, Real.norm_of_nonneg (by norm_num), hx00]
    norm_num
  have hne : literalGlobalProjC 1 x ≠ projL2InfBall 1 x := by
    intro h
    have h01 := congrArg (fun q : DualFieldSpace 1 2 ↦ ‖q (0, 1)‖) h
    linarith
  exact ⟨hlit_norm, hlit_lt, hproj01, hproj00, hne⟩

end Erratum3

/-! ### 4. Erratum 4: Algorithm 6 PDHGSkip-2 index shifts (lines 548–549) -/

section Erratum4

/-- On both the `3 × 3` tomographic `ℓ²`-TV problem (`witnessMeasurement3`, `σ = 1 / 4`,
`τ = 1 / 3`) and a scalar `1D` quadratic problem (`K = id`, `f y = 1 / 2 * (y - 1) ^ 2`, `g = 0`,
`σ = τ = 1 / 2`), the unextrapolated update `literalPdhgSkip2Step0` disagrees with `pdhgStep` at
`p = 1`, whereas the causal
`PDHGSkip2Trajectory` coincides almost surely with `pdhgIter` at `p = 1` for every initial control
variate `h₀`. -/
theorem erratum4_literal_pdhgSkip2_diverges_from_pdhg :
    (let K := explicitBlockOp tomoRowSumOp
     let f := explicitDataTV (m := 3) (n := 3) witnessMeasurement3 1
     let g := TauCeti.erealIndicator (nonnegOrthant 3 3)
     let y₀ : WithLp 2 (EuclideanSpace ℝ (Fin 3) × DualFieldSpace 3 3) :=
       WithLp.toLp 2 (WithLp.toLp 2 ![(-4 : ℝ), 0, 0], 0)
     literalPdhgSkip2Step0 K f g (1 / 4) (1 / 3) 1 true 0 y₀ 0 ≠
       pdhgStep K f g (1 / 4) (1 / 3) (0, y₀) ∧
     ∀ h₀ : ImageSpace 3 3,
       ∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (μ₀ : @Measure Ω₀ mΩ₀),
         @IsProbabilityMeasure Ω₀ mΩ₀ μ₀ ∧
         ∃ R : @PDHGSkip2Trajectory _ _ _ _ _ _ _ _ Ω₀ mΩ₀ K f g (1 / 4) (1 / 3) 1 μ₀,
           R.x₀ = 0 ∧ R.y₀ = y₀ ∧ R.h₀ = h₀ ∧
           ∀ᵐ ω ∂μ₀, ∀ k, (R.x k ω, R.y k ω) = pdhgIter K f g (1 / 4) (1 / 3) 0 y₀ k) ∧
    (let K₁ := ContinuousLinearMap.id ℝ ℝ
     let f₁ : ℝ → EReal := fun y ↦ (halfNormSqSub (1 : ℝ) y : EReal)
     let g₁ : ℝ → EReal := 0
     (1 / 2 : ℝ) * (1 / 2 : ℝ) * ‖K₁‖ ^ 2 < 1 ∧
     IsLinearPrimalDualSaddle K₁ f₁ g₁ 1 0 ∧
     (∀ h₀ : ℝ,
       literalPdhgSkip2Step0 K₁ f₁ g₁ (1 / 2) (1 / 2) 1 true 0 1 h₀ ≠
         pdhgStep K₁ f₁ g₁ (1 / 2) (1 / 2) (0, 1)) ∧
     ∀ h₀ : ℝ,
       ∃ (Ω₁ : Type) (mΩ₁ : MeasurableSpace Ω₁) (μ₁ : @Measure Ω₁ mΩ₁),
         @IsProbabilityMeasure Ω₁ mΩ₁ μ₁ ∧
         ∃ R₁ : @PDHGSkip2Trajectory ℝ ℝ _ _ _ _ _ _ Ω₁ mΩ₁ K₁ f₁ g₁ (1 / 2) (1 / 2) 1 μ₁,
           R₁.x₀ = 0 ∧ R₁.y₀ = 1 ∧ R₁.h₀ = h₀ ∧
           ∀ᵐ ω ∂μ₁, ∀ k, (R₁.x k ω, R₁.y k ω) = pdhgIter K₁ f₁ g₁ (1 / 2) (1 / 2) 0 1 k) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    let K := explicitBlockOp tomoRowSumOp
    let f := explicitDataTV (m := 3) (n := 3) witnessMeasurement3 1
    let g := TauCeti.erealIndicator (nonnegOrthant 3 3)
    let y₀ : WithLp 2 (EuclideanSpace ℝ (Fin 3) × DualFieldSpace 3 3) :=
      WithLp.toLp 2 (WithLp.toLp 2 ![(-4 : ℝ), 0, 0], 0)
    have hlit :
        literalPdhgSkip2Step0 K f g (1 / 4) (1 / 3) 1 true 0 y₀ 0 ≠
          pdhgStep K f g (1 / 4) (1 / 3) (0, y₀) :=
      exists_nontrivial_ell2TV_pdhg_witness.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨hlit, fun h₀ ↦ ?_⟩
    obtain ⟨Ω₀, mΩ₀, μ₀, hprob, R, hx₀, hy₀, hh₀, -⟩ := exists_pdhgSkip2Trajectory K f g
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 3) zero_lt_one le_rfl 0 y₀ h₀
    refine ⟨Ω₀, mΩ₀, μ₀, hprob, R, hx₀, hy₀, hh₀, ?_⟩
    simpa only [hx₀, hy₀] using R.ae_eq_pdhgIter_of_p_eq_one rfl
  · dsimp only
    let K₁ := ContinuousLinearMap.id ℝ ℝ
    let f₁ : ℝ → EReal := fun y ↦ (halfNormSqSub (1 : ℝ) y : EReal)
    let g₁ : ℝ → EReal := 0
    have hstep : (1 / 2 : ℝ) * (1 / 2 : ℝ) * ‖K₁‖ ^ 2 < 1 := by
      have hK : ‖K₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound K₁ zero_le_one fun u ↦ by simp [K₁]
      nlinarith [norm_nonneg K₁]
    have hsad : IsLinearPrimalDualSaddle K₁ f₁ g₁ 1 0 := by
      rw [isLinearPrimalDualSaddle_iff_mem_subdifferential (isProper_halfNormSqSub 1)
        (convex_epigraph_halfNormSqSub 1) (lowerSemicontinuous_halfNormSqSub 1)]
      refine ⟨?_, ?_⟩
      · rw [map_zero, neg_zero]
        exact (TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ ℝ)
          (TauCeti.isProper_coe (0 : ℝ → ℝ)) 1).2 fun z ↦ le_rfl
      · refine (TauCeti.mem_subdifferential_coe_iff (innerₗ ℝ) (halfNormSqSub 1)).2 fun z ↦ ?_
        rw [halfNormSqSub_def, halfNormSqSub_def]
        simp only [K₁, ContinuousLinearMap.id_apply, innerₗ_apply_apply, inner_zero_right,
          add_zero, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
        positivity
    have hne : ∀ h₀ : ℝ,
        literalPdhgSkip2Step0 K₁ f₁ g₁ (1 / 2) (1 / 2) 1 true 0 1 h₀ ≠
          pdhgStep K₁ f₁ g₁ (1 / 2) (1 / 2) (0, 1) := by
      intro h₀ h
      have h2 := congrArg Prod.snd h
      rw [literalPdhgSkip2Step0_def, pdhgStep_snd, pdhgStep_fst] at h2
      dsimp only at h2
      have hprox_g :
          TauCeti.proximalMap g₁ (Real.toNNReal (1 / 2 : ℝ))
              (0 - (1 / 2 : ℝ) • K₁.adjoint 1) =
            -(1 / 2 : ℝ) := by
        dsimp only [g₁]
        rw [← TauCeti.proxGradStep_zero_grad, TauCeti.proxGradStep_zero_regularizer,
          ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
        norm_num
      rw [hprox_g, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at h2
      have hτ_pos : (0 : ℝ≥0) < Real.toNNReal (1 / 2 : ℝ) := Real.toNNReal_pos.2 (by norm_num)
      rw [proximalMap_fenchelConjugate_halfNormSqSub 1 hτ_pos,
        proximalMap_fenchelConjugate_halfNormSqSub 1 hτ_pos] at h2
      have hτ_coe : ((Real.toNNReal (1 / 2 : ℝ) : ℝ≥0) : ℝ) = 1 / 2 :=
        Real.coe_toNNReal _ (by norm_num)
      rw [hτ_coe] at h2
      norm_num at h2
    refine ⟨hstep, hsad, hne, fun h₀ ↦ ?_⟩
    obtain ⟨Ω₁, mΩ₁, μ₁, hprob, R₁, hx₀, hy₀, hh₀, -⟩ := exists_pdhgSkip2Trajectory K₁ f₁ g₁
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one le_rfl 0 1 h₀
    refine ⟨Ω₁, mΩ₁, μ₁, hprob, R₁, hx₀, hy₀, hh₀, ?_⟩
    simpa only [hx₀, hy₀] using R₁.ae_eq_pdhgIter_of_p_eq_one rfl

/-- On the scalar `1D` problem (`K = id`, `f y = 1 / 2 * (y - 1) ^ 2`, `g = 0`, `σ = τ = 1 / 2`,
`x₀ = 0`, `y₀ = 2`, `h₀ = 0`, `p = 1`) with active proximal branch (`θ₀ = true`), the repaired
control-variate update in `PDHGSkip2Trajectory` gives `h₁ = 0`, whereas the simultaneous
self-referential update `h₁ = h₀ + (p / σ) * (x₁ - xHat₁)` (with
`xHat₁ = x₁ - σ * (K* y₁ - h₁)`) forces
`h₁ ≠ 0`. -/
theorem erratum4_literal_pdhgSkip2_h_update_mismatch :
    let K₁ := ContinuousLinearMap.id ℝ ℝ
    let f₁ : ℝ → EReal := fun y ↦ (halfNormSqSub (1 : ℝ) y : EReal)
    let g₁ : ℝ → EReal := 0
    let σ : ℝ := 1 / 2
    let τ : ℝ := 1 / 2
    let x₁ := (pdhgSkip2ProxStep K₁ f₁ g₁ σ τ 1 (0, 2, 0)).1
    let y₁ := (pdhgSkip2ProxStep K₁ f₁ g₁ σ τ 1 (0, 2, 0)).2.1
    let h₁ := (pdhgSkip2ProxStep K₁ f₁ g₁ σ τ 1 (0, 2, 0)).2.2
    x₁ = -1 ∧ y₁ = 1 / 3 ∧ h₁ = 0 ∧
      (∀ h₁' : ℝ,
        h₁' = 0 + (1 / σ) • (x₁ - (x₁ - σ • (K₁.adjoint y₁ - h₁'))) → h₁' ≠ h₁) := by
  intro K₁ f₁ g₁ σ τ x₁ y₁ h₁
  have hx₁ : x₁ = -1 := by
    dsimp only [x₁]
    rw [pdhgSkip2ProxStep_def]
    dsimp only [g₁, K₁]
    rw [← TauCeti.proxGradStep_zero_grad, TauCeti.proxGradStep_zero_regularizer,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    norm_num [σ]
  have hy₁ : y₁ = 1 / 3 := by
    dsimp only [y₁]
    rw [pdhgSkip2ProxStep_def]
    have hx_eq :
        TauCeti.proximalMap g₁ (Real.toNNReal (σ / 1))
            ((0 - σ • (K₁.adjoint 2 - 0)) - (σ / 1) • 0) =
          -1 := hx₁
    dsimp only
    rw [hx_eq, ContinuousLinearMap.id_apply]
    have hτ_pos : (0 : ℝ≥0) < Real.toNNReal τ := Real.toNNReal_pos.2 (by norm_num [τ])
    rw [proximalMap_fenchelConjugate_halfNormSqSub 1 hτ_pos]
    have hτ_coe : ((Real.toNNReal τ : ℝ≥0) : ℝ) = 1 / 2 := Real.coe_toNNReal _ (by norm_num [τ])
    rw [hτ_coe]
    norm_num [τ]
  have hh₁ : h₁ = 0 := by
    dsimp only [h₁]
    rw [pdhgSkip2ProxStep_def]
    have hx_eq :
        TauCeti.proximalMap g₁ (Real.toNNReal (σ / 1))
            ((0 - σ • (K₁.adjoint 2 - 0)) - (σ / 1) • 0) =
          -1 := hx₁
    dsimp only [K₁]
    rw [hx_eq, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    norm_num [σ]
  refine ⟨hx₁, hy₁, hh₁, fun h₁' heq heq0 ↦ ?_⟩
  rw [hh₁] at heq0
  rw [heq0, hy₁, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at heq
  norm_num [σ] at heq

end Erratum4

/-! ### 5. Erratum 5: ProjGD fixed stepsize endpoint `γ = 2 / ‖D‖ ^ 2` (line 283) -/

section Erratum5

private lemma norm_gradNeumann_two_two_sq : ‖gradNeumann 2 2‖ ^ 2 = 4 := by
  have hle : ‖gradNeumann 2 2‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    have hsq : ‖gradNeumann 2 2 u‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq]
      simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two,
        gradNeumann_apply_dy, gradNeumann_apply_dx, Fin.val_zero, Fin.val_one]
      norm_num
      nlinarith [sq_nonneg (u (0, 0) + u (1, 0)), sq_nonneg (u (0, 1) + u (1, 1)),
        sq_nonneg (u (0, 0) + u (0, 1)), sq_nonneg (u (1, 0) + u (1, 1))]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hsq_le : ‖gradNeumann 2 2‖ ^ 2 ≤ 4 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsq_ge : 4 ≤ ‖gradNeumann 2 2‖ ^ 2 := by
    have h := eight_sub_le_norm_gradNeumann_sq (m := 2) (n := 2) le_rfl le_rfl
    norm_num at h
    exact h
  exact le_antisymm hsq_le hsq_ge

private lemma divNeumann_gradNeumann_checkerboard_two_two :
    divNeumann 2 2 (gradNeumann 2 2 (checkerboardImage 2 2)) =
      (-4 : ℝ) • checkerboardImage 2 2 := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [divNeumann_apply, gradNeumann_apply_dy, gradNeumann_apply_dx, checkerboardImage_apply] <;>
    norm_num

private lemma smul_gradNeumann_checkerboard_mem_dualBall {c : ℝ} (hc : |c| ≤ 1 / 2) :
    c • gradNeumann 2 2 (checkerboardImage 2 2) ∈ dualBall 2 2 3 := by
  intro ⟨i, j⟩
  have hsq : ‖(c • gradNeumann 2 2 (checkerboardImage 2 2)) (i, j)‖ ^ 2 ≤ 3 ^ 2 := by
    rw [WithLp.ofLp_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hcsq : c ^ 2 ≤ 1 / 4 := by
      have : |c| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg c) hc 2
      rw [sq_abs] at this; linarith
    have hpix : gradNeumann 2 2 (checkerboardImage 2 2) (i, j) 0 ^ 2 +
        gradNeumann 2 2 (checkerboardImage 2 2) (i, j) 1 ^ 2 ≤ 8 := by
      fin_cases i <;> fin_cases j <;>
        simp [gradNeumann_apply_dy, gradNeumann_apply_dx, checkerboardImage_apply] <;> norm_num
    exact (mul_le_mul hcsq hpix (by positivity) (by norm_num)).trans (by norm_num)
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hsq

/-- At the endpoint stepsize `γ = 2 / ‖gradNeumann 2 2‖ ^ 2 = 1 / 2` (satisfying `γ ≤ 2 / ‖D‖²`
in `arxiv_version.tex:283`), ProjGD for Dual-ROF on the `2 × 2` checkerboard image `b` with
`α = 3` and `q₀ = 0 ∈ dualBall 2 2 3` enters a nontrivial 2-cycle (`q_{2k} = 0`,
`q_{2k+1} = (1 / 2) • gradNeumann 2 2 b ≠ 0`): neither the dual iterates `q_k` nor the primal
reconstructions `b + divNeumann 2 2 q_k` converge, and `dualROFObj b q_k = 4 > 2 = min_C F` at
every step. In contrast, every strict stepsize `0 < γ < 2 / ‖D‖ ^ 2` converges globally
(`tendsto_projGD_dualROF_of_lt_two_div`). -/
theorem erratum5_projGD_endpoint_two_cycle :
    let b := checkerboardImage 2 2
    let α : ℝ := 3
    let γ : ℝ := 2 / ‖gradNeumann 2 2‖ ^ 2
    let T := projGDStepDualROF b α γ
    let qOpt : DualFieldSpace 2 2 := (1 / 4 : ℝ) • gradNeumann 2 2 b
    ‖gradNeumann 2 2‖ ^ 2 = 4 ∧
      γ = 1 / 2 ∧
      0 < γ ∧
      0 < α ∧
      b ≠ 0 ∧
      (0 : DualFieldSpace 2 2) ∈ dualBall 2 2 α ∧
      (∀ k : ℕ, T^[2 * k] 0 = 0 ∧ T^[2 * k + 1] 0 = (1 / 2 : ℝ) • gradNeumann 2 2 b) ∧
      (1 / 2 : ℝ) • gradNeumann 2 2 b ≠ 0 ∧
      (¬ ∃ qHat : DualFieldSpace 2 2, Tendsto (fun k ↦ T^[k] 0) atTop (𝓝 qHat)) ∧
      (∀ k : ℕ, b + divNeumann 2 2 (T^[2 * k] 0) = b ∧
        b + divNeumann 2 2 (T^[2 * k + 1] 0) = -b) ∧
      -b ≠ b ∧
      (¬ ∃ uHat : ImageSpace 2 2,
        Tendsto (fun k ↦ b + divNeumann 2 2 (T^[k] 0)) atTop (𝓝 uHat)) ∧
      qOpt ∈ dualBall 2 2 α ∧
      IsMinOn (dualROFObj b) (dualBall 2 2 α) qOpt ∧
      dualROFObj b qOpt = 2 ∧
      (∀ k : ℕ, dualROFObj b (T^[k] 0) = 4) := by
  intro b α γ T qOpt
  have hD : ‖gradNeumann 2 2‖ ^ 2 = 4 := norm_gradNeumann_two_two_sq
  have hγ : γ = 1 / 2 := by dsimp only [γ]; rw [hD]; norm_num
  have hb_ne : b ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun u : ImageSpace 2 2 ↦ u (0, 0)) h
    norm_num [b, checkerboardImage_apply] at h00
  have hnegb_ne : -b ≠ b := fun h ↦ by
    have h00 := congrArg (fun u : ImageSpace 2 2 ↦ u (0, 0)) h
    simp only [PiLp.neg_apply] at h00
    norm_num [b, checkerboardImage_apply] at h00
  have hhalf_mem : (1 / 2 : ℝ) • gradNeumann 2 2 b ∈ dualBall 2 2 α :=
    smul_gradNeumann_checkerboard_mem_dualBall (by norm_num)
  have hqOpt_mem : qOpt ∈ dualBall 2 2 α :=
    smul_gradNeumann_checkerboard_mem_dualBall (by norm_num)
  have hhalf_ne : (1 / 2 : ℝ) • gradNeumann 2 2 b ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun q : DualFieldSpace 2 2 ↦ q (0, 0) 0) h
    norm_num [b, gradNeumann_apply_dy, checkerboardImage_apply] at h00
  have hT0 : T 0 = (1 / 2 : ℝ) • gradNeumann 2 2 b := by
    dsimp only [T]
    rw [projGDStepDualROF_def, hγ, map_zero, zero_add, zero_add]
    exact projL2InfBall_of_mem hhalf_mem
  have hT1 : T ((1 / 2 : ℝ) • gradNeumann 2 2 b) = 0 := by
    dsimp only [T]
    rw [projGDStepDualROF_def, hγ, map_smul, divNeumann_gradNeumann_checkerboard_two_two,
      show (1 / 2 : ℝ) • ((-4 : ℝ) • b) + b = (-1 : ℝ) • b by module, map_smul,
      show (1 / 2 : ℝ) • gradNeumann 2 2 b + (1 / 2 : ℝ) • ((-1 : ℝ) • gradNeumann 2 2 b) =
        0 by module]
    exact projL2InfBall_zero α
  have hq_cycle : ∀ k : ℕ,
      T^[2 * k] 0 = 0 ∧ T^[2 * k + 1] 0 = (1 / 2 : ℝ) • gradNeumann 2 2 b := fun k ↦ by
    induction k with
    | zero => exact ⟨rfl, hT0⟩
    | succ k ih =>
      have h2k2 : T^[2 * (k + 1)] 0 = 0 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Function.iterate_succ_apply',
          ih.2, hT1]
      exact ⟨h2k2, by rw [Function.iterate_succ_apply', h2k2, hT0]⟩
  have hu_cycle : ∀ k : ℕ,
      b + divNeumann 2 2 (T^[2 * k] 0) = b ∧
        b + divNeumann 2 2 (T^[2 * k + 1] 0) = -b := fun k ↦ by
    rw [(hq_cycle k).1, (hq_cycle k).2, map_zero, add_zero, map_smul,
      divNeumann_gradNeumann_checkerboard_two_two]
    exact ⟨rfl, by module⟩
  have ht2 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have ht21 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have hno_q : ¬ ∃ qHat : DualFieldSpace 2 2, Tendsto (fun k ↦ T^[k] 0) atTop (𝓝 qHat) := by
    rintro ⟨qHat, hq⟩
    have h2k : Tendsto (fun _ : ℕ ↦ (0 : DualFieldSpace 2 2)) atTop (𝓝 qHat) :=
      (hq.comp ht2).congr fun k ↦ (hq_cycle k).1
    have h2k1 : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ) • gradNeumann 2 2 b) atTop (𝓝 qHat) :=
      (hq.comp ht21).congr fun k ↦ (hq_cycle k).2
    exact hhalf_ne ((tendsto_nhds_unique tendsto_const_nhds h2k1).trans
      (tendsto_nhds_unique h2k tendsto_const_nhds))
  have hno_u : ¬ ∃ uHat : ImageSpace 2 2,
      Tendsto (fun k ↦ b + divNeumann 2 2 (T^[k] 0)) atTop (𝓝 uHat) := by
    rintro ⟨uHat, hu⟩
    have h2k : Tendsto (fun _ : ℕ ↦ b) atTop (𝓝 uHat) :=
      (hu.comp ht2).congr fun k ↦ (hu_cycle k).1
    have h2k1 : Tendsto (fun _ : ℕ ↦ -b) atTop (𝓝 uHat) :=
      (hu.comp ht21).congr fun k ↦ (hu_cycle k).2
    exact hnegb_ne ((tendsto_nhds_unique tendsto_const_nhds h2k1).trans
      (tendsto_nhds_unique h2k tendsto_const_nhds))
  have hqOpt_div : divNeumann 2 2 qOpt + b = 0 := by
    dsimp only [qOpt]
    rw [map_smul, divNeumann_gradNeumann_checkerboard_two_two]; module
  have hqOpt_val : dualROFObj b qOpt = 2 := by
    rw [dualROFObj_def, hqOpt_div, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
      norm_checkerboardImage_sq]; norm_num
  have hqOpt_min : IsMinOn (dualROFObj b) (dualBall 2 2 α) qOpt := fun q _ ↦ by
    change dualROFObj b qOpt ≤ dualROFObj b q
    rw [hqOpt_val, dualROFObj_def, norm_checkerboardImage_sq]
    nlinarith [sq_nonneg ‖divNeumann 2 2 q + b‖]
  have hobj_k : ∀ k : ℕ, dualROFObj b (T^[k] 0) = 4 := fun k ↦ by
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [hj, show j + j = 2 * j by omega, (hq_cycle j).1, dualROFObj_def, map_zero, zero_add,
        norm_checkerboardImage_sq]; norm_num
    · rw [hj, (hq_cycle j).2, dualROFObj_def, map_smul,
        divNeumann_gradNeumann_checkerboard_two_two,
        show (1 / 2 : ℝ) • ((-4 : ℝ) • b) + b = (-1 : ℝ) • b by module, norm_smul, norm_neg,
        norm_one, one_mul, norm_checkerboardImage_sq]; norm_num
  exact ⟨hD, hγ, by linarith, by norm_num, hb_ne, zero_mem_dualBall (by norm_num), hq_cycle,
    hhalf_ne, hno_q, hu_cycle, hnegb_ne, hno_u, hqOpt_mem, hqOpt_min, hqOpt_val, hobj_k⟩

end Erratum5

/-! ### 6. Section 2.2 caption parameter verification (lines 314, 321, 399) -/

section Section22Caption

/-- For Dual-Huber-ROF with `α = 0.55` and `p = 0.04767`, taking `ε = 0.01` yields
`√(μ / L) = 1 / 21 ∈ (0.0476, 0.0477)` satisfying `√(μ / L) ≤ p`, whereas taking `ε = 0.1`
yields `√(μ' / L') > 0.14 > p`, violating `√(μ' / L') ≤ p`. -/
theorem section22_epsilon_caption_vs_optimal_prob :
    let α : ℝ := 0.55
    let ε : ℝ := 0.01
    let ε_caption : ℝ := 0.1
    let p : ℝ := 0.04767
    let p_opt : ℝ := Real.sqrt ((ε / α) / (8 + ε / α))
    let p_opt_caption : ℝ := Real.sqrt ((ε_caption / α) / (8 + ε_caption / α))
    StrongConvexOn Set.univ (ε_caption / α) (dualHuberROFObj benchmarkImage2x2 α ε_caption) ∧
      TauCeti.HasLipschitzGrad (8 + ε_caption / α)
        (dualHuberROFObj benchmarkImage2x2 α ε_caption)
        (dualHuberROFGrad benchmarkImage2x2 α ε_caption) ∧
      p_opt = 1 / 21 ∧
      0.0476 < p_opt ∧ p_opt < 0.0477 ∧
      p_opt ≤ p ∧
      0.14 < p_opt_caption ∧
      p < p_opt_caption ∧
      ¬ (p_opt_caption ≤ p) := by
  intro α ε ε_caption p p_opt p_opt_caption
  have hsc := strongConvexOn_dualHuberROFObj benchmarkImage2x2 α ε_caption
  have hsm := hasLipschitzGrad_dualHuberROFObj_eight benchmarkImage2x2
    (by norm_num [α] : 0 < α) (by norm_num [ε_caption] : 0 < ε_caption)
  have hp_opt : p_opt = 1 / 21 := by
    dsimp only [p_opt]
    rw [show (ε / α) / (8 + ε / α) = (1 / 21 : ℝ) ^ 2 by norm_num [α, ε],
      Real.sqrt_sq (by norm_num)]
  have hp_cap : 0.14 < p_opt_caption := by
    dsimp only [p_opt_caption]
    refine (Real.lt_sqrt (by norm_num)).2 ?_
    norm_num [α, ε_caption]
  refine ⟨hsc, hsm, hp_opt, ?_, ?_, ?_, hp_cap, ?_, ?_⟩
  · rw [hp_opt]; norm_num
  · rw [hp_opt]; norm_num
  · rw [hp_opt]; norm_num [p]
  · exact lt_trans (by norm_num [p]) hp_cap
  · exact not_le_of_gt (lt_trans (by norm_num [p]) hp_cap)

end Section22Caption

end ImagingInverse

end
