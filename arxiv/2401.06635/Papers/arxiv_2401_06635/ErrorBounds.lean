module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arieh Iserles, Karolina Kropielnicka, "An
   elementary approach to splittings of unbounded operators", arXiv:2401.06635v1,
   https://arxiv.org/abs/2401.06635v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06635.ErrorExpressions
public import PaperLib.Analysis.Semigroups.LogarithmicNorm

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Logarithmic-Norm Error Bounds for Exponential Operator Splittings

Explicit norm error bounds for the Lie--Trotter, palindromic Lie--Trotter, and Strang splittings
of strongly continuous semigroups on real Banach spaces, real and complex Hilbert spaces, and
bounded linear operators, governed by quasi-contractive growth exponents and the
Lozinskii--Dahlquist logarithmic norm `ContinuousLinearMap.logNorm`.

## Main declarations

* `Papers.arxiv_2401_06635.norm_lieTrotterError_apply_le`,
  `Papers.arxiv_2401_06635.norm_lieTrotterError_apply_le_zero`,
  `Papers.arxiv_2401_06635.tendsto_lieTrotterError_bound_zero`: logarithmic-norm error bound for
  Lie--Trotter splitting, its contraction specialization `(t^2 / 2) ‖[A, B]‖ ‖u₀‖`, and its
  `ω → 0` limit.
* `Papers.arxiv_2401_06635.norm_palindromicLieTrotterError_apply_le`,
  `Papers.arxiv_2401_06635.norm_palindromicLieTrotterError_apply_le_zero`,
  `Papers.arxiv_2401_06635.tendsto_palindromicLieTrotterError_bound_zero`: logarithmic-norm error
  bound for palindromic Lie--Trotter splitting, its contraction specialization, and its `ω → 0`
  limit.
* `Papers.arxiv_2401_06635.norm_strangError_apply_le`,
  `Papers.arxiv_2401_06635.norm_strangError_apply_le_zero`,
  `Papers.arxiv_2401_06635.tendsto_strangError_bound_zero`: logarithmic-norm error bound for
  Strang splitting, its contraction specialization `(t^3 / 24) (‖[A,[A,B]]‖ + 2‖[B,[A,B]]‖) ‖u₀‖`,
  and its `ω → 0` limit.
* `Papers.arxiv_2401_06635.norm_lieTrotterError_apply_le_of_inner_le`,
  `Papers.arxiv_2401_06635.norm_strangError_apply_le_of_inner_le` (and complex-Hilbert variants):
  unbounded Hilbert-space corollaries via dissipativity `⟪x, A x⟫ ≤ μ ‖x‖^2`.
* `Papers.arxiv_2401_06635.norm_boundedLieTrotterError_le`,
  `Papers.arxiv_2401_06635.norm_boundedPalindromicLieTrotterError_le`,
  `Papers.arxiv_2401_06635.norm_boundedStrangError_le`: operator-norm bounds for bounded
  operators in terms of `A.logNorm`, `B.logNorm`, and `(A + B).logNorm`.

## Source correspondence

* `Paper1.tex` (`arXiv:2401.06635v1`, Section 3, Eqs. `(3.1)`--`(3.3)`,
  Section 3.1, Section 3.2, and Section 3.3).

## Formalization Notes

* In Section 3.2 (`Paper1.tex` lines 416--425), the printed bound for `E_PLT` omits the second
  double-commutator integral from Eq. `(2.6)` and writes `e^{-ω ξ}` instead of `e^{ω ξ}`, yielding
  `t^3 / 12` as `ω → 0`. Direct norm estimation of the complete expanded integral identity
  `palindromicLieTrotterError_eq_expanded_integral` gives `Semigroups.pltKernelLinear ω t`
  and `Semigroups.pltKernelQuad ω t`, whose `ω → 0` limit is
  `(t^3 / 4) (‖[A,[A,B]]‖ + ‖[B,[A,B]]‖) + (t^4 / 8) ‖[A,B]‖^2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2401_06635

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma isCommutatorOn_of_commutator_with {S : StronglyContinuousSemigroup X}
    {Q Q₁ : X →L[ℝ] X} {D : Submodule ℝ X}
    (h : ∀ x ∈ D, ∃ (hx : x ∈ S.domain) (hQx : Q x ∈ S.domain),
      S.generator ⟨Q x, by rw [S.generator_domain]; exact hQx⟩ -
        Q (S.generator ⟨x, by rw [S.generator_domain]; exact hx⟩) = Q₁ x) :
    IsCommutatorOn S.generator (Q.toLinearMap.toPMap ⊤) (Q₁.toLinearMap.toPMap ⊤) D := by
  rw [isCommutatorOn_iff]
  intro x hx
  obtain ⟨hxS, hQx, hcomm⟩ := h x hx
  refine ⟨by rw [S.generator_domain]; exact hxS, trivial,
    by rw [S.generator_domain]; exact hQx, trivial, trivial, hcomm⟩

private lemma isCommutatorOn_of_bounded {A B : X →ₗ.[ℝ] X} {Q : X →L[ℝ] X} {D : Submodule ℝ X}
    (hQ : IsBoundedCommutatorOn A B Q D) :
    IsCommutatorOn A B (Q.toLinearMap.toPMap ⊤) D := by
  rw [isCommutatorOn_iff]
  rw [isBoundedCommutatorOn_iff] at hQ
  intro x hx
  obtain ⟨hxA, hxB, hBA, hAB, hcomm⟩ := hQ x hx
  exact ⟨hxA, hxB, hBA, hAB, trivial, hcomm⟩

private lemma continuousAlongOn_generator_toPMap_top [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (Q : X →L[ℝ] X)
    {w : X} (hw : w ∈ S.domain) (τ : ℝ) :
    ∃ g : ℝ → X, ContinuousOn g (Set.Icc 0 τ) ∧
      ∀ ξ ∈ Set.Icc 0 τ, ∃ (hξ : S.realOperator ξ w ∈ S.domain)
        (hAs : S.generator ⟨S.realOperator ξ w, by rw [S.generator_domain]; exact hξ⟩ ∈
          (Q.toLinearMap.toPMap ⊤).domain),
        (Q.toLinearMap.toPMap ⊤) ⟨S.generator ⟨S.realOperator ξ w,
          by rw [S.generator_domain]; exact hξ⟩, hAs⟩ = g ξ := by
  refine ⟨fun ξ ↦ Q (S.realOperator ξ (S.generator ⟨w, S.generator_domain.symm ▸ hw⟩)),
    (Q.continuous.comp (S.continuous_realOperator_apply
      (S.generator ⟨w, S.generator_domain.symm ▸ hw⟩))).continuousOn, fun ξ _ ↦ ?_⟩
  refine ⟨S.realOperator_mem_domain hw, trivial, ?_⟩
  change Q (S.generator ⟨S.realOperator ξ w, _⟩) = _
  exact congrArg Q (S.realOperator_generator_map ⟨w, hw⟩)

private lemma norm_realOperator_apply_le {S : StronglyContinuousSemigroup X} {μ : ℝ}
    (hb : S.HasGrowthBound μ 1) {s : ℝ} (hs : 0 ≤ s) (x : X) :
    ‖S.realOperator s x‖ ≤ Real.exp (s * μ) * ‖x‖ := by
  have h1 : ‖S.realOperator s‖ ≤ Real.exp (s * μ) := by
    simpa only [one_mul, mul_comm μ s] using hb.bound s hs
  exact ((S.realOperator s).le_opNorm x).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg x))

private lemma norm_semigroup_op_semigroup_le {S_A S_B : StronglyContinuousSemigroup X}
    {μ_A μ_B : ℝ} (hbA : S_A.HasGrowthBound μ_A 1) (hbB : S_B.HasGrowthBound μ_B 1)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (Q : X →L[ℝ] X) (v : X) :
    ‖S_A.realOperator s₁ (Q (S_B.realOperator s₂ v))‖ ≤
      Real.exp (s₁ * μ_A) * Real.exp (s₂ * μ_B) * (‖Q‖ * ‖v‖) := by
  calc ‖S_A.realOperator s₁ (Q (S_B.realOperator s₂ v))‖
      ≤ Real.exp (s₁ * μ_A) * (‖Q‖ * (Real.exp (s₂ * μ_B) * ‖v‖)) :=
        (norm_realOperator_apply_le hbA hs₁ _).trans
          (mul_le_mul_of_nonneg_left
            ((Q.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (norm_realOperator_apply_le hbB hs₂ v) (norm_nonneg _)))
            (Real.exp_nonneg _))
    _ = Real.exp (s₁ * μ_A) * Real.exp (s₂ * μ_B) * (‖Q‖ * ‖v‖) := by ring

private lemma norm_semigroup_op_semigroup_semigroup_le {S_A S_B : StronglyContinuousSemigroup X}
    {μ_A μ_B : ℝ} (hbA : S_A.HasGrowthBound μ_A 1) (hbB : S_B.HasGrowthBound μ_B 1)
    {s₁ s₂ s₃ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) (Q : X →L[ℝ] X) (v : X) :
    ‖S_A.realOperator s₁ (Q (S_A.realOperator s₂ (S_B.realOperator s₃ v)))‖ ≤
      Real.exp ((s₁ + s₂) * μ_A) * Real.exp (s₃ * μ_B) * (‖Q‖ * ‖v‖) := by
  have hexp : Real.exp (s₁ * μ_A) * Real.exp (s₂ * μ_A) = Real.exp ((s₁ + s₂) * μ_A) := by
    rw [← Real.exp_add, add_mul]
  calc ‖S_A.realOperator s₁ (Q (S_A.realOperator s₂ (S_B.realOperator s₃ v)))‖
      ≤ Real.exp (s₁ * μ_A) * Real.exp (s₂ * μ_A) * (‖Q‖ * (Real.exp (s₃ * μ_B) * ‖v‖)) :=
        (norm_semigroup_op_semigroup_le hbA hbA hs₁ hs₂ Q _).trans
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_realOperator_apply_le hbB hs₃ v) (norm_nonneg _))
            (by positivity))
    _ = Real.exp ((s₁ + s₂) * μ_A) * Real.exp (s₃ * μ_B) * (‖Q‖ * ‖v‖) := by rw [hexp]; ring

private lemma norm_semigroup_op_semigroup_op_semigroup_le {S_A S_B : StronglyContinuousSemigroup X}
    {μ_A μ_B : ℝ} (hbA : S_A.HasGrowthBound μ_A 1) (hbB : S_B.HasGrowthBound μ_B 1)
    {s₁ s₂ s₃ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₃ : 0 ≤ s₃) (Q₁ Q₂ : X →L[ℝ] X) (v : X) :
    ‖S_A.realOperator s₁ (Q₁ (S_A.realOperator s₂ (Q₂ (S_B.realOperator s₃ v))))‖ ≤
      Real.exp ((s₁ + s₂) * μ_A) * Real.exp (s₃ * μ_B) * (‖Q₁‖ * ‖Q₂‖ * ‖v‖) := by
  have hexp : Real.exp (s₁ * μ_A) * Real.exp (s₂ * μ_A) = Real.exp ((s₁ + s₂) * μ_A) := by
    rw [← Real.exp_add, add_mul]
  have hinner : ‖Q₂ (S_B.realOperator s₃ v)‖ ≤ Real.exp (s₃ * μ_B) * (‖Q₂‖ * ‖v‖) := by
    calc ‖Q₂ (S_B.realOperator s₃ v)‖
        ≤ ‖Q₂‖ * (Real.exp (s₃ * μ_B) * ‖v‖) :=
          (Q₂.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_realOperator_apply_le hbB hs₃ v) (norm_nonneg _))
      _ = Real.exp (s₃ * μ_B) * (‖Q₂‖ * ‖v‖) := by ring
  calc ‖S_A.realOperator s₁ (Q₁ (S_A.realOperator s₂ (Q₂ (S_B.realOperator s₃ v))))‖
      ≤ Real.exp (s₁ * μ_A) * Real.exp (s₂ * μ_A) *
          (‖Q₁‖ * (Real.exp (s₃ * μ_B) * (‖Q₂‖ * ‖v‖))) :=
        (norm_semigroup_op_semigroup_le hbA hbA hs₁ hs₂ Q₁ _).trans
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinner (norm_nonneg _)) (by positivity))
    _ = Real.exp ((s₁ + s₂) * μ_A) * Real.exp (s₃ * μ_B) * (‖Q₁‖ * ‖Q₂‖ * ‖v‖) := by
        rw [hexp]; ring

private lemma integral_sub_left_eq_half_sq (τ : ℝ) :
    ∫ ξ in (0 : ℝ)..τ, (τ - ξ) = τ ^ 2 / 2 := by
  have hF : ∀ ξ ∈ uIcc (0 : ℝ) τ, HasDerivAt (fun x ↦ τ * x - x ^ 2 / 2) (τ - ξ) ξ :=
    fun ξ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ τ * x) τ ξ := by
        simpa using (hasDerivAt_id ξ).const_mul τ
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 * ξ) / 2) ξ := by
        simpa using (hasDerivAt_pow 2 ξ).div_const 2
      convert h1.sub h2 using 1
      ring
  have hint : IntervalIntegrable (fun ξ ↦ τ - ξ) volume 0 τ :=
    (Continuous.intervalIntegrable (by fun_prop) 0 τ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  ring

private lemma norm_integral_le_of_norm_le_continuous {t : ℝ} (ht : 0 ≤ t) {f : ℝ → X}
    {g : ℝ → ℝ} (hg : Continuous g) (hfg : ∀ x ∈ Icc 0 t, ‖f x‖ ≤ g x) :
    ‖∫ x in (0 : ℝ)..t, f x‖ ≤ ∫ x in (0 : ℝ)..t, g x := by
  refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ (hg.intervalIntegrable 0 t)
  filter_upwards with x hx
  exact hfg x (Ioc_subset_Icc_self hx)

private lemma norm_integral_le_mul_of_norm_le {τ : ℝ} (hτ : 0 ≤ τ) {f : ℝ → X} {C : ℝ}
    (hf : ∀ ξ ∈ Icc 0 τ, ‖f ξ‖ ≤ C) :
    ‖∫ ξ in (0 : ℝ)..τ, f ξ‖ ≤ C * τ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ) (f := f)
    (C := C) fun ξ hξ ↦ by
      rw [uIoc_of_le hτ] at hξ
      exact hf ξ (Ioc_subset_Icc_self hξ)
  rwa [sub_zero, abs_of_nonneg hτ] at h

private lemma norm_integral_sub_mul_le {τ : ℝ} (hτ : 0 ≤ τ) {f : ℝ → X} {C : ℝ}
    (hf : ∀ ξ ∈ Icc 0 τ, ‖f ξ‖ ≤ C) :
    ‖∫ ξ in (0 : ℝ)..τ, (τ - ξ) • f ξ‖ ≤ C * (τ ^ 2 / 2) := by
  calc ‖∫ ξ in (0 : ℝ)..τ, (τ - ξ) • f ξ‖
      ≤ ∫ ξ in (0 : ℝ)..τ, C * (τ - ξ) := by
        refine norm_integral_le_of_norm_le_continuous hτ (by fun_prop) fun ξ hξ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hξ.2), mul_comm]
        exact mul_le_mul_of_nonneg_right (hf ξ hξ) (sub_nonneg.mpr hξ.2)
    _ = C * ∫ ξ in (0 : ℝ)..τ, (τ - ξ) := intervalIntegral.integral_const_mul C _
    _ = C * (τ ^ 2 / 2) := by rw [integral_sub_left_eq_half_sq τ]

private lemma norm_integral_semigroup_bound {S_C : StronglyContinuousSemigroup X}
    {μ_A μ_B μ_C t C : ℝ} (hbC : S_C.HasGrowthBound μ_C 1) (ht : 0 ≤ t)
    {f : ℝ → X} {g : ℝ → ℝ} (hg : Continuous g)
    (hf : ∀ τ ∈ Icc 0 t, ‖f τ‖ ≤ Real.exp (τ * μ_A) * Real.exp (τ * μ_B) * C * g τ) :
    ‖∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ) (f τ)‖ ≤
      Real.exp (t * μ_C) * (∫ τ in (0 : ℝ)..t, g τ * Real.exp ((μ_A + μ_B - μ_C) * τ)) * C := by
  calc ‖∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ) (f τ)‖
      ≤ ∫ τ in (0 : ℝ)..t,
          (Real.exp (t * μ_C) * C) * (g τ * Real.exp ((μ_A + μ_B - μ_C) * τ)) := by
        refine norm_integral_le_of_norm_le_continuous ht (by fun_prop) fun τ hτ ↦ ?_
        have hexp : Real.exp ((t - τ) * μ_C) * (Real.exp (τ * μ_A) * Real.exp (τ * μ_B)) =
            Real.exp (t * μ_C) * Real.exp ((μ_A + μ_B - μ_C) * τ) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc ‖S_C.realOperator (t - τ) (f τ)‖
            ≤ Real.exp ((t - τ) * μ_C) *
                (Real.exp (τ * μ_A) * Real.exp (τ * μ_B) * C * g τ) :=
              (norm_realOperator_apply_le hbC (sub_nonneg.mpr hτ.2) _).trans
                (mul_le_mul_of_nonneg_left (hf τ hτ) (Real.exp_nonneg _))
          _ = (Real.exp ((t - τ) * μ_C) * (Real.exp (τ * μ_A) * Real.exp (τ * μ_B))) *
                C * g τ := by ring
          _ = (Real.exp (t * μ_C) * C) * (g τ * Real.exp ((μ_A + μ_B - μ_C) * τ)) := by
              rw [hexp]; ring
    _ = (Real.exp (t * μ_C) * C) * ∫ τ in (0 : ℝ)..t, g τ * Real.exp ((μ_A + μ_B - μ_C) * τ) :=
        intervalIntegral.integral_const_mul _ _
    _ = Real.exp (t * μ_C) * (∫ τ in (0 : ℝ)..t, g τ * Real.exp ((μ_A + μ_B - μ_C) * τ)) * C := by
        ring

end Helpers

/-! ### 1. Lie--Trotter Splitting Error Bounds -/

section LieTrotterBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Exponential growth-bound estimate for the Lie--Trotter splitting error `E_LT(A, B; t) u₀`
in terms of `ω = μ_A + μ_B - μ_C` and `Semigroups.lieTrotterKernel ω t` (`Section 3.1`,
Eq. `(3.3)`). -/
theorem norm_lieTrotterError_apply_le (S_A S_B S_C : StronglyContinuousSemigroup X)
    {μ_A μ_B μ_C : ℝ} (hbA : S_A.HasGrowthBound μ_A 1) (hbB : S_B.HasGrowthBound μ_B 1)
    (hbC : S_C.HasGrowthBound μ_C 1) {Q_AB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsBoundedCommutatorOn S_A.generator S_B.generator Q_AB D)
    {u₀ : X} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ τ ∈ Set.Icc 0 t, S_B.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ D)
    (hBA_cont : ∃ g : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g τ ξ) :
    ‖lieTrotterError S_A S_B S_C t u₀‖ ≤
      Real.exp (t * μ_C) * Semigroups.lieTrotterKernel (μ_A + μ_B - μ_C) t *
        (‖Q_AB‖ * ‖u₀‖) := by
  have hQ_cont : ContinuousAlongOn (Q_AB.toLinearMap.toPMap ⊤)
      (fun p : ℝ × ℝ ↦ S_A.realOperator p.2 (S_B.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1} :=
    continuousAlongOn_toPMap_top Q_AB
      (S_A.continuousOn_realOperator_apply continuousOn_snd
        ((S_B.continuous_realOperator_apply u₀).comp continuous_fst).continuousOn)
  rw [lieTrotterError_eq_double_integral S_A S_B S_C hsum (isCommutatorOn_of_bounded hQ)
    ht hu hBA_cont hQ_cont]
  simp only [pmapApply_toPMap_top]
  have h := norm_integral_semigroup_bound (μ_A := μ_A) (μ_B := μ_B) (C := ‖Q_AB‖ * ‖u₀‖)
    (g := fun τ ↦ τ) hbC ht continuous_id fun τ hτ ↦
    norm_integral_le_mul_of_norm_le hτ.1 fun ξ hξ ↦ by
      simpa only [sub_add_cancel] using norm_semigroup_op_semigroup_semigroup_le hbA hbB
        (sub_nonneg.mpr hξ.2) hξ.1 hτ.1 Q_AB u₀
  rwa [Semigroups.lieTrotterKernel_eq_integral] at h

/-- Contraction-semigroup specialization (`μ_A = μ_B = μ_C = 0`) of
`norm_lieTrotterError_apply_le`, giving `‖E_LT(A, B; t) u₀‖ ≤ (t ^ 2 / 2) * (‖Q_AB‖ * ‖u₀‖)`. -/
theorem norm_lieTrotterError_apply_le_zero (S_A S_B S_C : StronglyContinuousSemigroup X)
    (hbA : S_A.HasGrowthBound 0 1) (hbB : S_B.HasGrowthBound 0 1) (hbC : S_C.HasGrowthBound 0 1)
    {Q_AB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsBoundedCommutatorOn S_A.generator S_B.generator Q_AB D)
    {u₀ : X} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ τ ∈ Set.Icc 0 t, S_B.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ D)
    (hBA_cont : ∃ g : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g τ ξ) :
    ‖lieTrotterError S_A S_B S_C t u₀‖ ≤ (t ^ 2 / 2) * (‖Q_AB‖ * ‖u₀‖) := by
  have h := norm_lieTrotterError_apply_le S_A S_B S_C hbA hbB hbC hsum hQ ht hu hBA_cont
  simpa only [add_zero, sub_zero, mul_zero, Real.exp_zero, one_mul,
    Semigroups.lieTrotterKernel_zero] using h

/-- Convergence of the Lie--Trotter logarithmic-norm error bound to its contraction limit as
`ω → 0`. -/
theorem tendsto_lieTrotterError_bound_zero (t μ_C C : ℝ) :
    Tendsto (fun ω ↦ Real.exp (t * μ_C) * Semigroups.lieTrotterKernel ω t * C)
      (𝓝 0) (𝓝 (Real.exp (t * μ_C) * (t ^ 2 / 2) * C)) :=
  ((Semigroups.tendsto_lieTrotterKernel_zero t).const_mul (Real.exp (t * μ_C))).mul_const C

end LieTrotterBounds

/-! ### 2. Palindromic Lie--Trotter Splitting Error Bounds -/

section PalindromicLieTrotterBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Exponential growth-bound estimate for the palindromic Lie--Trotter splitting error
`E_PLT(A, B; t) u₀` in terms of `ω = μ_A + μ_B - μ_C`, `Semigroups.pltKernelLinear ω t`,
and `Semigroups.pltKernelQuad ω t` (`Section 3.2`). -/
theorem norm_palindromicLieTrotterError_apply_le (S_A S_B S_C : StronglyContinuousSemigroup X)
    {μ_A μ_B μ_C : ℝ} (hbA : S_A.HasGrowthBound μ_A 1) (hbB : S_B.HasGrowthBound μ_B 1)
    (hbC : S_C.HasGrowthBound μ_C 1) {Q_AB Q_AAB Q_BAB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsBoundedCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQA : ∀ x ∈ D, ∃ (hx : x ∈ S_A.domain) (hQx : Q_AB x ∈ S_A.domain),
      S_A.generator ⟨Q_AB x, S_A.generator_domain.symm ▸ hQx⟩ -
        Q_AB (S_A.generator ⟨x, S_A.generator_domain.symm ▸ hx⟩) = Q_AAB x)
    (hQB : ∀ x ∈ D, ∃ (hx : x ∈ S_B.domain) (hQx : Q_AB x ∈ S_B.domain),
      S_B.generator ⟨Q_AB x, S_B.generator_domain.symm ▸ hQx⟩ -
        Q_AB (S_B.generator ⟨x, S_B.generator_domain.symm ▸ hx⟩) = Q_BAB x)
    {u₀ : X} {t : ℝ} (ht : 0 ≤ t)
    (hu_AB : ∀ τ ∈ Set.Icc 0 t, S_B.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ D)
    (hu_BA : ∀ τ ∈ Set.Icc 0 t, S_A.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ D)
    (hQ_traj : ∀ s ∈ Set.Icc 0 t,
      (∀ η ∈ Set.Icc 0 s, S_A.realOperator η (Q_AB (S_B.realOperator s u₀)) ∈ D) ∧
      (∀ η ∈ Set.Icc 0 s, S_B.realOperator η (Q_AB (S_A.realOperator s u₀)) ∈ D))
    (hBA_cont : ∃ g₁ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₁ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g₁ τ ξ)
    (hAB_cont : ∃ g₂ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₂ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ S_B.domain)
          (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
            S_B.generator_domain.symm ▸ hξ⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
            S_B.generator_domain.symm ▸ hξ⟩,
            S_A.generator_domain.symm ▸ hBξ⟩ = g₂ τ ξ)
    (hBA_Q_cont : ∃ g₃ : ℝ → ℝ → X,
      (∀ s ∈ Set.Icc 0 t, ContinuousOn (g₃ s) (Set.Icc 0 s)) ∧
      ∀ s ∈ Set.Icc 0 t, ∀ η ∈ Set.Icc 0 s,
        ∃ (hη : S_A.realOperator η (Q_AB (S_B.realOperator s u₀)) ∈ S_A.domain)
          (hAη : S_A.generator ⟨S_A.realOperator η (Q_AB (S_B.realOperator s u₀)),
            S_A.generator_domain.symm ▸ hη⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator η (Q_AB (S_B.realOperator s u₀)),
            S_A.generator_domain.symm ▸ hη⟩,
            S_B.generator_domain.symm ▸ hAη⟩ = g₃ s η)
    (hAB_Q_cont : ∃ g₄ : ℝ → ℝ → X,
      (∀ s ∈ Set.Icc 0 t, ContinuousOn (g₄ s) (Set.Icc 0 s)) ∧
      ∀ s ∈ Set.Icc 0 t, ∀ η ∈ Set.Icc 0 s,
        ∃ (hη : S_B.realOperator η (Q_AB (S_A.realOperator s u₀)) ∈ S_B.domain)
          (hBη : S_B.generator ⟨S_B.realOperator η (Q_AB (S_A.realOperator s u₀)),
            S_B.generator_domain.symm ▸ hη⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator η (Q_AB (S_A.realOperator s u₀)),
            S_B.generator_domain.symm ▸ hη⟩,
            S_A.generator_domain.symm ▸ hBη⟩ = g₄ s η) :
    ‖palindromicLieTrotterError S_A S_B S_C t u₀‖ ≤
      Real.exp (t * μ_C) *
        (Semigroups.pltKernelLinear (μ_A + μ_B - μ_C) t *
            ((‖Q_AAB‖ + ‖Q_BAB‖) * ‖u₀‖) +
          Semigroups.pltKernelQuad (μ_A + μ_B - μ_C) t * (‖Q_AB‖ ^ 2 * ‖u₀‖)) := by
  let ω : ℝ := μ_A + μ_B - μ_C
  have hu₀_D : u₀ ∈ D := by
    simpa only [S_B.realOperator_zero_apply] using (hu_AB 0 ⟨le_rfl, ht⟩).1
  have hQ_AB_cont : ContinuousAlongOn (Q_AB.toLinearMap.toPMap ⊤)
      (fun p : ℝ × ℝ ↦ S_A.realOperator p.2 (S_B.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1} :=
    continuousAlongOn_toPMap_top Q_AB
      (S_A.continuousOn_realOperator_apply continuousOn_snd
        ((S_B.continuous_realOperator_apply u₀).comp continuous_fst).continuousOn)
  have hQ_BA_cont : ContinuousAlongOn (Q_AB.toLinearMap.toPMap ⊤)
      (fun p : ℝ × ℝ ↦ S_B.realOperator p.2 (S_A.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1} :=
    continuousAlongOn_toPMap_top Q_AB
      (S_B.continuousOn_realOperator_apply continuousOn_snd
        ((S_A.continuous_realOperator_apply u₀).comp continuous_fst).continuousOn)
  have hQAAB_cont : ContinuousAlongOn (Q_AAB.toLinearMap.toPMap ⊤)
      (fun p : ℝ × ℝ ↦ S_A.realOperator p.2 (S_B.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1} :=
    continuousAlongOn_toPMap_top Q_AAB
      (S_A.continuousOn_realOperator_apply continuousOn_snd
        ((S_B.continuous_realOperator_apply u₀).comp continuous_fst).continuousOn)
  have hQBAB_cont : ContinuousAlongOn (Q_BAB.toLinearMap.toPMap ⊤)
      (fun p : ℝ × ℝ ↦ S_B.realOperator p.2 (S_A.realOperator p.1 u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1} :=
    continuousAlongOn_toPMap_top Q_BAB
      (S_B.continuousOn_realOperator_apply continuousOn_snd
        ((S_A.continuous_realOperator_apply u₀).comp continuous_fst).continuousOn)
  have hQ_AB_Q_cont : ContinuousAlongOn (Q_AB.toLinearMap.toPMap ⊤)
      (fun p : ℝ × ℝ ↦
        S_A.realOperator p.2 (pmapApply (Q_AB.toLinearMap.toPMap ⊤) (S_B.realOperator p.1 u₀)))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1} := by
    simp only [pmapApply_toPMap_top]
    exact continuousAlongOn_toPMap_top Q_AB
      (S_A.continuousOn_realOperator_apply continuousOn_snd
        (Q_AB.continuous.comp
          ((S_B.continuous_realOperator_apply u₀).comp continuous_fst)).continuousOn)
  have hQ_BA_Q_cont : ContinuousAlongOn (Q_AB.toLinearMap.toPMap ⊤)
      (fun p : ℝ × ℝ ↦
        S_B.realOperator p.2 (pmapApply (Q_AB.toLinearMap.toPMap ⊤) (S_A.realOperator p.1 u₀)))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1} := by
    simp only [pmapApply_toPMap_top]
    exact continuousAlongOn_toPMap_top Q_AB
      (S_B.continuousOn_realOperator_apply continuousOn_snd
        (Q_AB.continuous.comp
          ((S_A.continuous_realOperator_apply u₀).comp continuous_fst)).continuousOn)
  rw [palindromicLieTrotterError_eq_expanded_integral S_A S_B S_C hsum
    (isCommutatorOn_of_bounded hQ) (isClosed_toPMap_top Q_AB)
    (isCommutatorOn_of_commutator_with hQA) (isCommutatorOn_of_commutator_with hQB) ht hu_AB hu_BA
    (by simpa only [pmapApply_toPMap_top] using hQ_traj) hBA_cont hAB_cont
    (by simpa only [pmapApply_toPMap_top] using hBA_Q_cont)
    (by simpa only [pmapApply_toPMap_top] using hAB_Q_cont)
    hQ_AB_cont hQ_BA_cont
    (fun τ hτ ↦ continuousAlongOn_generator_toPMap_top S_A Q_AB
      (by have h := (isGeneratorSumOn_iff.mp hsum _ (hu_AB τ hτ).1).1
          rwa [← S_A.generator_domain]) τ)
    (fun τ hτ ↦ continuousAlongOn_generator_toPMap_top S_B Q_AB
      (by have h := (isGeneratorSumOn_iff.mp hsum _ (hu_BA τ hτ).1).2.1
          rwa [← S_B.generator_domain]) τ)
    (continuousAlongOn_generator_toPMap_top S_B Q_AB
      (by have h := (isGeneratorSumOn_iff.mp hsum u₀ hu₀_D).2.1
          rwa [← S_B.generator_domain]) t)
    (continuousAlongOn_generator_toPMap_top S_A Q_AB
      (by have h := (isGeneratorSumOn_iff.mp hsum u₀ hu₀_D).1
          rwa [← S_A.generator_domain]) t)
    hQAAB_cont hQBAB_cont
    (continuousAlongOn_toPMap_top Q_AAB (S_A.continuous_realOperator_apply u₀).continuousOn)
    (continuousAlongOn_toPMap_top Q_BAB (S_B.continuous_realOperator_apply u₀).continuousOn)
    hQ_AB_Q_cont hQ_BA_Q_cont]
  simp only [pmapApply_toPMap_top]
  set C_lin : ℝ := (‖Q_AAB‖ + ‖Q_BAB‖) * ‖u₀‖
  set C_quad : ℝ := ‖Q_AB‖ ^ 2 * ‖u₀‖
  have hT1 :
      ‖(1 / 4 : ℝ) • (∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) • S_C.realOperator (t - ξ)
        (S_B.realOperator ξ (Q_AAB (S_A.realOperator ξ u₀)) -
          S_A.realOperator ξ (Q_BAB (S_B.realOperator ξ u₀))))‖ ≤
      Real.exp (t * μ_C) * ((1 / 4 : ℝ) * ∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) * Real.exp (ω * ξ)) *
        C_lin := by
    have hcongr : (∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) • S_C.realOperator (t - ξ)
        (S_B.realOperator ξ (Q_AAB (S_A.realOperator ξ u₀)) -
          S_A.realOperator ξ (Q_BAB (S_B.realOperator ξ u₀)))) =
        ∫ ξ in (0 : ℝ)..t, S_C.realOperator (t - ξ) ((t ^ 2 - ξ ^ 2) •
          (S_B.realOperator ξ (Q_AAB (S_A.realOperator ξ u₀)) -
            S_A.realOperator ξ (Q_BAB (S_B.realOperator ξ u₀)))) :=
      intervalIntegral.integral_congr fun ξ _ ↦
        (map_smul (S_C.realOperator (t - ξ)) (t ^ 2 - ξ ^ 2) _).symm
    rw [hcongr, norm_smul (1 / 4 : ℝ), Real.norm_of_nonneg (by positivity)]
    have h := norm_integral_semigroup_bound (μ_A := μ_A) (μ_B := μ_B) (C := C_lin)
      (g := fun ξ ↦ t ^ 2 - ξ ^ 2) hbC ht (by fun_prop) fun ξ hξ ↦ by
        have hsq : 0 ≤ t ^ 2 - ξ ^ 2 := sub_nonneg.mpr (by nlinarith [hξ.1, hξ.2])
        rw [norm_smul_of_nonneg hsq]
        have ha := norm_semigroup_op_semigroup_le hbB hbA hξ.1 hξ.1 Q_AAB u₀
        have hb := norm_semigroup_op_semigroup_le hbA hbB hξ.1 hξ.1 Q_BAB u₀
        calc (t ^ 2 - ξ ^ 2) * ‖_ - _‖
            ≤ (t ^ 2 - ξ ^ 2) * (Real.exp (ξ * μ_A) * Real.exp (ξ * μ_B) * C_lin) :=
              mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
                ((add_le_add ha hb).trans_eq (by dsimp only [C_lin]; ring))) hsq
          _ = Real.exp (ξ * μ_A) * Real.exp (ξ * μ_B) * C_lin * (t ^ 2 - ξ ^ 2) := by ring
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp only [ω]; ring)
  have hT2 :
      ‖(1 / 2 : ℝ) • (∫ τ in (0 : ℝ)..t, S_C.realOperator (t - τ)
        (∫ ξ in (0 : ℝ)..τ, (τ - ξ) •
          (S_A.realOperator (τ - ξ) (Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀))) -
            S_B.realOperator (τ - ξ) (Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀))))))‖ ≤
      Real.exp (t * μ_C) * ((1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, (τ ^ 2 / 2) * Real.exp (ω * τ)) *
        C_lin := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h := norm_integral_semigroup_bound (μ_A := μ_A) (μ_B := μ_B) (C := C_lin)
      (g := fun τ ↦ τ ^ 2 / 2) hbC ht (by fun_prop) fun τ hτ ↦
      norm_integral_sub_mul_le hτ.1 fun ξ hξ ↦ by
        have ha : ‖S_A.realOperator (τ - ξ)
            (Q_AAB (S_A.realOperator ξ (S_B.realOperator τ u₀)))‖ ≤
            Real.exp (τ * μ_A) * Real.exp (τ * μ_B) * (‖Q_AAB‖ * ‖u₀‖) := by
          simpa only [sub_add_cancel] using norm_semigroup_op_semigroup_semigroup_le hbA hbB
            (sub_nonneg.mpr hξ.2) hξ.1 hτ.1 Q_AAB u₀
        have hb : ‖S_B.realOperator (τ - ξ)
            (Q_BAB (S_B.realOperator ξ (S_A.realOperator τ u₀)))‖ ≤
            Real.exp (τ * μ_B) * Real.exp (τ * μ_A) * (‖Q_BAB‖ * ‖u₀‖) := by
          simpa only [sub_add_cancel] using norm_semigroup_op_semigroup_semigroup_le hbB hbA
            (sub_nonneg.mpr hξ.2) hξ.1 hτ.1 Q_BAB u₀
        exact (norm_sub_le _ _).trans ((add_le_add ha hb).trans_eq (by dsimp only [C_lin]; ring))
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp only [ω]; ring)
  have hT3 :
      ‖(1 / 4 : ℝ) • (∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) • S_C.realOperator (t - ξ)
        (∫ η in (0 : ℝ)..ξ,
          (S_A.realOperator (ξ - η) (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator ξ u₀)))) +
            S_B.realOperator (ξ - η)
              (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator ξ u₀)))))))‖ ≤
      Real.exp (t * μ_C) * Semigroups.pltKernelQuad ω t * C_quad := by
    have hcongr : (∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) • S_C.realOperator (t - ξ)
        (∫ η in (0 : ℝ)..ξ,
          (S_A.realOperator (ξ - η) (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator ξ u₀)))) +
            S_B.realOperator (ξ - η)
              (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator ξ u₀))))))) =
        ∫ ξ in (0 : ℝ)..t, S_C.realOperator (t - ξ) ((t ^ 2 - ξ ^ 2) •
          ∫ η in (0 : ℝ)..ξ,
            (S_A.realOperator (ξ - η) (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator ξ u₀)))) +
              S_B.realOperator (ξ - η)
                (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator ξ u₀)))))) :=
      intervalIntegral.integral_congr fun ξ _ ↦
        (map_smul (S_C.realOperator (t - ξ)) (t ^ 2 - ξ ^ 2) _).symm
    rw [hcongr, norm_smul (1 / 4 : ℝ), Real.norm_of_nonneg (by positivity)]
    let f₃ : ℝ → X := fun ξ ↦ ((t ^ 2 - ξ ^ 2 : ℝ)) •
      ∫ η in (0 : ℝ)..ξ,
        (S_A.realOperator (ξ - η) (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator ξ u₀)))) +
          S_B.realOperator (ξ - η) (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator ξ u₀)))))
    have h := norm_integral_semigroup_bound (f := f₃) (μ_A := μ_A) (μ_B := μ_B)
      (C := 2 * C_quad) (g := fun ξ ↦ (t ^ 2 - ξ ^ 2) * ξ) hbC ht (by fun_prop) fun ξ hξ ↦ by
        dsimp only [f₃]
        have hsq : 0 ≤ t ^ 2 - ξ ^ 2 := sub_nonneg.mpr (by nlinarith [hξ.1, hξ.2])
        rw [norm_smul_of_nonneg hsq]
        have hinner := norm_integral_le_mul_of_norm_le hξ.1
          (C := 2 * (Real.exp (ξ * μ_A) * Real.exp (ξ * μ_B) * C_quad)) fun η hη ↦ by
          have ha : ‖S_A.realOperator (ξ - η)
              (Q_AB (S_A.realOperator η (Q_AB (S_B.realOperator ξ u₀))))‖ ≤
              Real.exp (ξ * μ_A) * Real.exp (ξ * μ_B) * C_quad := by
            have h0 := norm_semigroup_op_semigroup_op_semigroup_le hbA hbB
              (sub_nonneg.mpr hη.2) hη.1 hξ.1 Q_AB Q_AB u₀
            simpa only [sub_add_cancel, sq, C_quad] using h0
          have hb : ‖S_B.realOperator (ξ - η)
              (Q_AB (S_B.realOperator η (Q_AB (S_A.realOperator ξ u₀))))‖ ≤
              Real.exp (ξ * μ_B) * Real.exp (ξ * μ_A) * C_quad := by
            have h0 := norm_semigroup_op_semigroup_op_semigroup_le hbB hbA
              (sub_nonneg.mpr hη.2) hη.1 hξ.1 Q_AB Q_AB u₀
            simpa only [sub_add_cancel, sq, C_quad] using h0
          exact (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
        exact (mul_le_mul_of_nonneg_left hinner hsq).trans_eq (by ring)
    calc (1 / 4 : ℝ) * ‖∫ ξ in (0 : ℝ)..t, S_C.realOperator (t - ξ) (f₃ ξ)‖
        ≤ (1 / 4 : ℝ) * (Real.exp (t * μ_C) *
            (∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) * ξ * Real.exp (ω * ξ)) * (2 * C_quad)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = Real.exp (t * μ_C) *
            ((1 / 2 : ℝ) * ∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) * ξ * Real.exp (ω * ξ)) *
            C_quad := by ring
      _ = Real.exp (t * μ_C) * Semigroups.pltKernelQuad ω t * C_quad := by
          rw [Semigroups.pltKernelQuad_eq_integral]
  calc ‖_ - _ + _‖
      ≤ ‖_ - _‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ (Real.exp (t * μ_C) *
            ((1 / 4 : ℝ) * ∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) * Real.exp (ω * ξ)) * C_lin +
          Real.exp (t * μ_C) *
            ((1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, (τ ^ 2 / 2) * Real.exp (ω * τ)) * C_lin) +
          Real.exp (t * μ_C) * Semigroups.pltKernelQuad ω t * C_quad :=
        add_le_add (add_le_add hT1 hT2) hT3
    _ = Real.exp (t * μ_C) *
          (((1 / 4 : ℝ) * ∫ ξ in (0 : ℝ)..t, (t ^ 2 - ξ ^ 2) * Real.exp (ω * ξ)) +
            (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, (τ ^ 2 / 2) * Real.exp (ω * τ)) * C_lin +
          Real.exp (t * μ_C) * Semigroups.pltKernelQuad ω t * C_quad := by ring
    _ = Real.exp (t * μ_C) *
          (Semigroups.pltKernelLinear ω t * C_lin +
            Semigroups.pltKernelQuad ω t * C_quad) := by
        rw [Semigroups.pltKernelLinear_eq_integral]; ring

/-- Contraction-semigroup specialization (`μ_A = μ_B = μ_C = 0`) of
`norm_palindromicLieTrotterError_apply_le`. -/
theorem norm_palindromicLieTrotterError_apply_le_zero (S_A S_B S_C : StronglyContinuousSemigroup X)
    (hbA : S_A.HasGrowthBound 0 1) (hbB : S_B.HasGrowthBound 0 1) (hbC : S_C.HasGrowthBound 0 1)
    {Q_AB Q_AAB Q_BAB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsBoundedCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQA : ∀ x ∈ D, ∃ (hx : x ∈ S_A.domain) (hQx : Q_AB x ∈ S_A.domain),
      S_A.generator ⟨Q_AB x, S_A.generator_domain.symm ▸ hQx⟩ -
        Q_AB (S_A.generator ⟨x, S_A.generator_domain.symm ▸ hx⟩) = Q_AAB x)
    (hQB : ∀ x ∈ D, ∃ (hx : x ∈ S_B.domain) (hQx : Q_AB x ∈ S_B.domain),
      S_B.generator ⟨Q_AB x, S_B.generator_domain.symm ▸ hQx⟩ -
        Q_AB (S_B.generator ⟨x, S_B.generator_domain.symm ▸ hx⟩) = Q_BAB x)
    {u₀ : X} {t : ℝ} (ht : 0 ≤ t)
    (hu_AB : ∀ τ ∈ Set.Icc 0 t, S_B.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ D)
    (hu_BA : ∀ τ ∈ Set.Icc 0 t, S_A.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ D)
    (hQ_traj : ∀ s ∈ Set.Icc 0 t,
      (∀ η ∈ Set.Icc 0 s, S_A.realOperator η (Q_AB (S_B.realOperator s u₀)) ∈ D) ∧
      (∀ η ∈ Set.Icc 0 s, S_B.realOperator η (Q_AB (S_A.realOperator s u₀)) ∈ D))
    (hBA_cont : ∃ g₁ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₁ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g₁ τ ξ)
    (hAB_cont : ∃ g₂ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₂ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_B.realOperator ξ (S_A.realOperator τ u₀) ∈ S_B.domain)
          (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
            S_B.generator_domain.symm ▸ hξ⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator τ u₀),
            S_B.generator_domain.symm ▸ hξ⟩,
            S_A.generator_domain.symm ▸ hBξ⟩ = g₂ τ ξ)
    (hBA_Q_cont : ∃ g₃ : ℝ → ℝ → X,
      (∀ s ∈ Set.Icc 0 t, ContinuousOn (g₃ s) (Set.Icc 0 s)) ∧
      ∀ s ∈ Set.Icc 0 t, ∀ η ∈ Set.Icc 0 s,
        ∃ (hη : S_A.realOperator η (Q_AB (S_B.realOperator s u₀)) ∈ S_A.domain)
          (hAη : S_A.generator ⟨S_A.realOperator η (Q_AB (S_B.realOperator s u₀)),
            S_A.generator_domain.symm ▸ hη⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator η (Q_AB (S_B.realOperator s u₀)),
            S_A.generator_domain.symm ▸ hη⟩,
            S_B.generator_domain.symm ▸ hAη⟩ = g₃ s η)
    (hAB_Q_cont : ∃ g₄ : ℝ → ℝ → X,
      (∀ s ∈ Set.Icc 0 t, ContinuousOn (g₄ s) (Set.Icc 0 s)) ∧
      ∀ s ∈ Set.Icc 0 t, ∀ η ∈ Set.Icc 0 s,
        ∃ (hη : S_B.realOperator η (Q_AB (S_A.realOperator s u₀)) ∈ S_B.domain)
          (hBη : S_B.generator ⟨S_B.realOperator η (Q_AB (S_A.realOperator s u₀)),
            S_B.generator_domain.symm ▸ hη⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator η (Q_AB (S_A.realOperator s u₀)),
            S_B.generator_domain.symm ▸ hη⟩,
            S_A.generator_domain.symm ▸ hBη⟩ = g₄ s η) :
    ‖palindromicLieTrotterError S_A S_B S_C t u₀‖ ≤
      (t ^ 3 / 4) * ((‖Q_AAB‖ + ‖Q_BAB‖) * ‖u₀‖) + (t ^ 4 / 8) * (‖Q_AB‖ ^ 2 * ‖u₀‖) := by
  have h := norm_palindromicLieTrotterError_apply_le S_A S_B S_C hbA hbB hbC hsum hQ hQA hQB ht
    hu_AB hu_BA hQ_traj hBA_cont hAB_cont hBA_Q_cont hAB_Q_cont
  simpa only [add_zero, sub_zero, mul_zero, Real.exp_zero, one_mul,
    Semigroups.pltKernelLinear_zero, Semigroups.pltKernelQuad_zero] using h

/-- Convergence of the palindromic Lie--Trotter logarithmic-norm error bound to its contraction
limit as `ω → 0`. -/
theorem tendsto_palindromicLieTrotterError_bound_zero (t μ_C C₁ C₂ : ℝ) :
    Tendsto
      (fun ω ↦ Real.exp (t * μ_C) *
        (Semigroups.pltKernelLinear ω t * C₁ +
          Semigroups.pltKernelQuad ω t * C₂))
      (𝓝 0) (𝓝 (Real.exp (t * μ_C) * ((t ^ 3 / 4) * C₁ + (t ^ 4 / 8) * C₂))) :=
  (((Semigroups.tendsto_pltKernelLinear_zero t).mul_const C₁).add
    ((Semigroups.tendsto_pltKernelQuad_zero t).mul_const C₂)).const_mul
      (Real.exp (t * μ_C))

end PalindromicLieTrotterBounds

/-! ### 3. Strang Splitting Error Bounds -/

section StrangBounds

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Exponential growth-bound estimate for the Strang splitting error `E_S(A, B; t) u₀` in terms
of `ω = μ_A + μ_B - μ_C` and `Semigroups.strangKernel ω t` (`Section 3.3`). -/
theorem norm_strangError_apply_le (S_A S_B S_C : StronglyContinuousSemigroup X)
    {μ_A μ_B μ_C : ℝ} (hbA : S_A.HasGrowthBound μ_A 1) (hbB : S_B.HasGrowthBound μ_B 1)
    (hbC : S_C.HasGrowthBound μ_C 1) {Q_AB Q_AAB Q_BAB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsBoundedCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQA : ∀ x ∈ D, ∃ (hx : x ∈ S_A.domain) (hQx : Q_AB x ∈ S_A.domain),
      S_A.generator ⟨Q_AB x, S_A.generator_domain.symm ▸ hQx⟩ -
        Q_AB (S_A.generator ⟨x, S_A.generator_domain.symm ▸ hx⟩) = Q_AAB x)
    (hQB : ∀ x ∈ D, ∃ (hx : x ∈ S_B.domain) (hQx : Q_AB x ∈ S_B.domain),
      S_B.generator ⟨Q_AB x, S_B.generator_domain.symm ▸ hQx⟩ -
        Q_AB (S_B.generator ⟨x, S_B.generator_domain.symm ▸ hx⟩) = Q_BAB x)
    {u₀ : X} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ τ ∈ Set.Icc 0 t,
      S_A.realOperator (τ / 2) u₀ ∈ D ∧
      (∀ ξ ∈ Set.Icc 0 τ, S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀) ∈ D) ∧
      ∀ ξ ∈ Set.Icc 0 τ,
        S_A.realOperator (ξ / 2) (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)) ∈ D)
    (hBA_cont : ∃ g₁ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₁ τ) (Set.Icc 0 (τ / 2))) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 (τ / 2),
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)) ∈
            S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ
            (S_A.realOperator (τ / 2) u₀)), S_A.generator_domain.symm ▸ hξ⟩ ∈
            S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ
            (S_A.realOperator (τ / 2) u₀)), S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g₁ τ ξ)
    (hAB_cont : ∃ g₂ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₂ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀) ∈ S_B.domain)
          (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀),
            S_B.generator_domain.symm ▸ hξ⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀),
            S_B.generator_domain.symm ▸ hξ⟩,
            S_A.generator_domain.symm ▸ hBξ⟩ = g₂ τ ξ) :
    ‖strangError S_A S_B S_C t u₀‖ ≤
      Real.exp (t * μ_C) * Semigroups.strangKernel (μ_A + μ_B - μ_C) t *
        ((‖Q_AAB‖ + 2 * ‖Q_BAB‖) * ‖u₀‖) := by
  let ω : ℝ := μ_A + μ_B - μ_C
  have hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ S_A.realOperator (p.1 / 2) u₀) univ :=
    ((S_A.continuous_realOperator_apply u₀).comp (continuous_fst.div_const 2)).continuousOn
  have hv_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ S_B.realOperator p.1 (S_A.realOperator (p.1 / 2) u₀)) univ :=
    S_B.continuousOn_realOperator_apply continuousOn_fst hw_cont
  have hcur₁_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦
        S_A.realOperator (p.2 / 2) (S_B.realOperator p.1 (S_A.realOperator (p.1 / 2) u₀)))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1} :=
    (S_A.continuousOn_realOperator_apply (continuous_snd.div_const 2).continuousOn
      hv_cont).mono fun _ _ ↦ trivial
  have hcur₂_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ S_B.realOperator (p.1 - p.2) (S_A.realOperator (p.1 / 2) u₀))
      {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 t ∧ p.2 ∈ Set.Icc 0 p.1} :=
    (S_B.continuousOn_realOperator_apply (continuous_fst.sub continuous_snd).continuousOn
      hw_cont).mono fun _ _ ↦ trivial
  rw [strangError_eq_double_integral S_A S_B S_C hsum (isCommutatorOn_of_bounded hQ)
      (isClosed_toPMap_top Q_AB) (isCommutatorOn_of_commutator_with hQA)
      (isCommutatorOn_of_commutator_with hQB) ht hu hBA_cont hAB_cont
      (continuousAlongOn_toPMap_top Q_AB hcur₁_cont)
      (continuousAlongOn_toPMap_top Q_AB hcur₂_cont)
      (fun τ hτ ↦ continuousAlongOn_generator_toPMap_top S_A Q_AB
        (by have h := (isGeneratorSumOn_iff.mp hsum _ ((hu τ hτ).2.1 τ ⟨hτ.1, le_rfl⟩)).1
            rwa [← S_A.generator_domain]) (τ / 2))
      (fun τ hτ ↦ continuousAlongOn_generator_toPMap_top S_B Q_AB
        (by have h := (isGeneratorSumOn_iff.mp hsum _ (hu τ hτ).1).2.1
            rwa [← S_B.generator_domain]) τ)
      (continuousAlongOn_toPMap_top Q_AAB hcur₁_cont)
      (continuousAlongOn_toPMap_top Q_BAB hcur₂_cont),
    norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  simp only [pmapApply_toPMap_top]
  set C : ℝ := (‖Q_AAB‖ + 2 * ‖Q_BAB‖) * ‖u₀‖
  have h := norm_integral_semigroup_bound (μ_A := μ_A) (μ_B := μ_B) (C := C)
    (g := fun τ ↦ τ ^ 2 / 2) hbC ht (by fun_prop) fun τ hτ ↦
    norm_integral_sub_mul_le hτ.1 fun η hη ↦ by
      have ha : ‖S_A.realOperator ((τ - η) / 2)
          (Q_AAB (S_A.realOperator (η / 2)
            (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀))))‖ ≤
          Real.exp (τ * μ_A) * Real.exp (τ * μ_B) * (‖Q_AAB‖ * ‖u₀‖) := by
        have h0 := norm_semigroup_op_semigroup_semigroup_le (s₁ := (τ - η) / 2) (s₂ := η / 2)
          (s₃ := τ) hbA hbB (by linarith [hη.2]) (by linarith [hη.1]) hτ.1 Q_AAB
          (S_A.realOperator (τ / 2) u₀)
        have hexp : Real.exp (((τ - η) / 2 + η / 2) * μ_A) * Real.exp ((τ / 2) * μ_A) =
            Real.exp (τ * μ_A) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ‖S_A.realOperator ((τ - η) / 2)
                (Q_AAB (S_A.realOperator (η / 2)
                  (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀))))‖
            ≤ Real.exp (((τ - η) / 2 + η / 2) * μ_A) * Real.exp (τ * μ_B) *
                (‖Q_AAB‖ * (Real.exp ((τ / 2) * μ_A) * ‖u₀‖)) :=
              h0.trans (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (norm_realOperator_apply_le hbA (by linarith [hτ.1]) u₀) (norm_nonneg _))
                (by positivity))
          _ = (Real.exp (((τ - η) / 2 + η / 2) * μ_A) * Real.exp ((τ / 2) * μ_A)) *
                Real.exp (τ * μ_B) * (‖Q_AAB‖ * ‖u₀‖) := by ring
          _ = Real.exp (τ * μ_A) * Real.exp (τ * μ_B) * (‖Q_AAB‖ * ‖u₀‖) := by rw [hexp]
      have hb : ‖(2 : ℝ) • S_A.realOperator (τ / 2)
          (S_B.realOperator η
            (Q_BAB (S_B.realOperator (τ - η) (S_A.realOperator (τ / 2) u₀))))‖ ≤
          Real.exp (τ * μ_A) * Real.exp (τ * μ_B) * ((2 * ‖Q_BAB‖) * ‖u₀‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h0 := norm_semigroup_op_semigroup_le (s₁ := η) (s₂ := τ - η) hbB hbB hη.1
          (sub_nonneg.mpr hη.2) Q_BAB (S_A.realOperator (τ / 2) u₀)
        have hexpA : Real.exp ((τ / 2) * μ_A) * Real.exp ((τ / 2) * μ_A) = Real.exp (τ * μ_A) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexpB : Real.exp (η * μ_B) * Real.exp ((τ - η) * μ_B) = Real.exp (τ * μ_B) := by
          rw [← Real.exp_add]; congr 1; ring
        calc 2 * ‖S_A.realOperator (τ / 2) _‖
            ≤ 2 * (Real.exp ((τ / 2) * μ_A) *
                (Real.exp (η * μ_B) * Real.exp ((τ - η) * μ_B) *
                  (‖Q_BAB‖ * (Real.exp ((τ / 2) * μ_A) * ‖u₀‖)))) :=
              mul_le_mul_of_nonneg_left
                ((norm_realOperator_apply_le hbA (by linarith [hτ.1]) _).trans
                  (mul_le_mul_of_nonneg_left
                    (h0.trans (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left
                        (norm_realOperator_apply_le hbA (by linarith [hτ.1]) u₀) (norm_nonneg _))
                      (by positivity)))
                    (Real.exp_nonneg _)))
                (by positivity)
          _ = (Real.exp ((τ / 2) * μ_A) * Real.exp ((τ / 2) * μ_A)) *
                (Real.exp (η * μ_B) * Real.exp ((τ - η) * μ_B)) * ((2 * ‖Q_BAB‖) * ‖u₀‖) := by
              ring
          _ = Real.exp (τ * μ_A) * Real.exp (τ * μ_B) * ((2 * ‖Q_BAB‖) * ‖u₀‖) := by
              rw [hexpA, hexpB]
      exact (norm_add_le _ _).trans ((add_le_add ha hb).trans_eq (by dsimp only [C]; ring))
  have hfn : (∫ τ in (0 : ℝ)..t, (τ ^ 2 / 2) * Real.exp (ω * τ)) =
      (1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, τ ^ 2 * Real.exp (ω * τ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ by ring
  calc (1 / 4 : ℝ) * ‖∫ τ in (0 : ℝ)..t, _‖
      ≤ (1 / 4 : ℝ) *
          (Real.exp (t * μ_C) * (∫ τ in (0 : ℝ)..t, (τ ^ 2 / 2) * Real.exp (ω * τ)) * C) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = Real.exp (t * μ_C) * ((1 / 8 : ℝ) * ∫ τ in (0 : ℝ)..t, τ ^ 2 * Real.exp (ω * τ)) * C := by
        rw [hfn]; ring
    _ = Real.exp (t * μ_C) * Semigroups.strangKernel ω t * C := by
        rw [Semigroups.strangKernel_eq_integral]

/-- Contraction-semigroup specialization (`μ_A = μ_B = μ_C = 0`) of `norm_strangError_apply_le`,
giving `‖E_S(A, B; t) u₀‖ ≤ (t ^ 3 / 24) * ((‖Q_AAB‖ + 2 * ‖Q_BAB‖) * ‖u₀‖)`. -/
theorem norm_strangError_apply_le_zero (S_A S_B S_C : StronglyContinuousSemigroup X)
    (hbA : S_A.HasGrowthBound 0 1) (hbB : S_B.HasGrowthBound 0 1) (hbC : S_C.HasGrowthBound 0 1)
    {Q_AB Q_AAB Q_BAB : X →L[ℝ] X} {D : Submodule ℝ X}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsBoundedCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQA : ∀ x ∈ D, ∃ (hx : x ∈ S_A.domain) (hQx : Q_AB x ∈ S_A.domain),
      S_A.generator ⟨Q_AB x, S_A.generator_domain.symm ▸ hQx⟩ -
        Q_AB (S_A.generator ⟨x, S_A.generator_domain.symm ▸ hx⟩) = Q_AAB x)
    (hQB : ∀ x ∈ D, ∃ (hx : x ∈ S_B.domain) (hQx : Q_AB x ∈ S_B.domain),
      S_B.generator ⟨Q_AB x, S_B.generator_domain.symm ▸ hQx⟩ -
        Q_AB (S_B.generator ⟨x, S_B.generator_domain.symm ▸ hx⟩) = Q_BAB x)
    {u₀ : X} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ τ ∈ Set.Icc 0 t,
      S_A.realOperator (τ / 2) u₀ ∈ D ∧
      (∀ ξ ∈ Set.Icc 0 τ, S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀) ∈ D) ∧
      ∀ ξ ∈ Set.Icc 0 τ,
        S_A.realOperator (ξ / 2) (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)) ∈ D)
    (hBA_cont : ∃ g₁ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₁ τ) (Set.Icc 0 (τ / 2))) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 (τ / 2),
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)) ∈
            S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ
            (S_A.realOperator (τ / 2) u₀)), S_A.generator_domain.symm ▸ hξ⟩ ∈
            S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ
            (S_A.realOperator (τ / 2) u₀)), S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g₁ τ ξ)
    (hAB_cont : ∃ g₂ : ℝ → ℝ → X,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₂ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀) ∈ S_B.domain)
          (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀),
            S_B.generator_domain.symm ▸ hξ⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀),
            S_B.generator_domain.symm ▸ hξ⟩,
            S_A.generator_domain.symm ▸ hBξ⟩ = g₂ τ ξ) :
    ‖strangError S_A S_B S_C t u₀‖ ≤ (t ^ 3 / 24) * ((‖Q_AAB‖ + 2 * ‖Q_BAB‖) * ‖u₀‖) := by
  have h :=
    norm_strangError_apply_le S_A S_B S_C hbA hbB hbC hsum hQ hQA hQB ht hu hBA_cont hAB_cont
  simpa only [add_zero, sub_zero, mul_zero, Real.exp_zero, one_mul,
    Semigroups.strangKernel_zero] using h

/-- Convergence of the Strang logarithmic-norm error bound to its contraction limit as `ω → 0`. -/
theorem tendsto_strangError_bound_zero (t μ_C C : ℝ) :
    Tendsto (fun ω ↦ Real.exp (t * μ_C) * Semigroups.strangKernel ω t * C)
      (𝓝 0) (𝓝 (Real.exp (t * μ_C) * (t ^ 3 / 24) * C)) :=
  ((Semigroups.tendsto_strangKernel_zero t).const_mul (Real.exp (t * μ_C))).mul_const C

end StrangBounds

/-! ### 4. Real and Complex Hilbert-Space Inner-Product Corollaries -/

section RealHilbertCorollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Real-Hilbert-space Lie--Trotter error bound under one-sided dissipativity conditions
`⟪x, A x⟫_ℝ ≤ μ_A ‖x‖ ^ 2`, `⟪x, B x⟫_ℝ ≤ μ_B ‖x‖ ^ 2`, and `⟪x, C x⟫_ℝ ≤ μ_C ‖x‖ ^ 2`. -/
theorem norm_lieTrotterError_apply_le_of_inner_le (S_A S_B S_C : StronglyContinuousSemigroup H)
    {μ_A μ_B μ_C : ℝ}
    (hinnerA : ∀ x : S_A.generator.domain, ⟪(x : H), S_A.generator x⟫_ℝ ≤ μ_A * ‖(x : H)‖ ^ 2)
    (hinnerB : ∀ x : S_B.generator.domain, ⟪(x : H), S_B.generator x⟫_ℝ ≤ μ_B * ‖(x : H)‖ ^ 2)
    (hinnerC : ∀ x : S_C.generator.domain, ⟪(x : H), S_C.generator x⟫_ℝ ≤ μ_C * ‖(x : H)‖ ^ 2)
    {Q_AB : H →L[ℝ] H} {D : Submodule ℝ H}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsBoundedCommutatorOn S_A.generator S_B.generator Q_AB D)
    {u₀ : H} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ τ ∈ Set.Icc 0 t, S_B.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ D)
    (hBA_cont : ∃ g : ℝ → ℝ → H,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g τ ξ) :
    ‖lieTrotterError S_A S_B S_C t u₀‖ ≤
      Real.exp (t * μ_C) * Semigroups.lieTrotterKernel (μ_A + μ_B - μ_C) t *
        (‖Q_AB‖ * ‖u₀‖) :=
  norm_lieTrotterError_apply_le S_A S_B S_C
    ((S_A.hasGrowthBound_one_iff_forall_inner_le μ_A).mpr hinnerA)
    ((S_B.hasGrowthBound_one_iff_forall_inner_le μ_B).mpr hinnerB)
    ((S_C.hasGrowthBound_one_iff_forall_inner_le μ_C).mpr hinnerC)
    hsum hQ ht hu hBA_cont

/-- Real-Hilbert-space Strang error bound under one-sided dissipativity conditions
`⟪x, A x⟫_ℝ ≤ μ_A ‖x‖ ^ 2`, `⟪x, B x⟫_ℝ ≤ μ_B ‖x‖ ^ 2`, and `⟪x, C x⟫_ℝ ≤ μ_C ‖x‖ ^ 2`. -/
theorem norm_strangError_apply_le_of_inner_le (S_A S_B S_C : StronglyContinuousSemigroup H)
    {μ_A μ_B μ_C : ℝ}
    (hinnerA : ∀ x : S_A.generator.domain, ⟪(x : H), S_A.generator x⟫_ℝ ≤ μ_A * ‖(x : H)‖ ^ 2)
    (hinnerB : ∀ x : S_B.generator.domain, ⟪(x : H), S_B.generator x⟫_ℝ ≤ μ_B * ‖(x : H)‖ ^ 2)
    (hinnerC : ∀ x : S_C.generator.domain, ⟪(x : H), S_C.generator x⟫_ℝ ≤ μ_C * ‖(x : H)‖ ^ 2)
    {Q_AB Q_AAB Q_BAB : H →L[ℝ] H} {D : Submodule ℝ H}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsBoundedCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQA : ∀ x ∈ D, ∃ (hx : x ∈ S_A.domain) (hQx : Q_AB x ∈ S_A.domain),
      S_A.generator ⟨Q_AB x, S_A.generator_domain.symm ▸ hQx⟩ -
        Q_AB (S_A.generator ⟨x, S_A.generator_domain.symm ▸ hx⟩) = Q_AAB x)
    (hQB : ∀ x ∈ D, ∃ (hx : x ∈ S_B.domain) (hQx : Q_AB x ∈ S_B.domain),
      S_B.generator ⟨Q_AB x, S_B.generator_domain.symm ▸ hQx⟩ -
        Q_AB (S_B.generator ⟨x, S_B.generator_domain.symm ▸ hx⟩) = Q_BAB x)
    {u₀ : H} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ τ ∈ Set.Icc 0 t,
      S_A.realOperator (τ / 2) u₀ ∈ D ∧
      (∀ ξ ∈ Set.Icc 0 τ, S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀) ∈ D) ∧
      ∀ ξ ∈ Set.Icc 0 τ,
        S_A.realOperator (ξ / 2) (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)) ∈ D)
    (hBA_cont : ∃ g₁ : ℝ → ℝ → H,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₁ τ) (Set.Icc 0 (τ / 2))) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 (τ / 2),
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)) ∈
            S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ
            (S_A.realOperator (τ / 2) u₀)), S_A.generator_domain.symm ▸ hξ⟩ ∈
            S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ
            (S_A.realOperator (τ / 2) u₀)), S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g₁ τ ξ)
    (hAB_cont : ∃ g₂ : ℝ → ℝ → H,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₂ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀) ∈ S_B.domain)
          (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀),
            S_B.generator_domain.symm ▸ hξ⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀),
            S_B.generator_domain.symm ▸ hξ⟩,
            S_A.generator_domain.symm ▸ hBξ⟩ = g₂ τ ξ) :
    ‖strangError S_A S_B S_C t u₀‖ ≤
      Real.exp (t * μ_C) * Semigroups.strangKernel (μ_A + μ_B - μ_C) t *
        ((‖Q_AAB‖ + 2 * ‖Q_BAB‖) * ‖u₀‖) :=
  norm_strangError_apply_le S_A S_B S_C
    ((S_A.hasGrowthBound_one_iff_forall_inner_le μ_A).mpr hinnerA)
    ((S_B.hasGrowthBound_one_iff_forall_inner_le μ_B).mpr hinnerB)
    ((S_C.hasGrowthBound_one_iff_forall_inner_le μ_C).mpr hinnerC)
    hsum hQ hQA hQB ht hu hBA_cont hAB_cont

end RealHilbertCorollaries

section ComplexHilbertCorollaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complex-Hilbert-space Lie--Trotter error bound under complex-inner-product dissipativity
conditions `(⟪x, A x⟫_ℂ).re ≤ μ_A ‖x‖ ^ 2`, `(⟪x, B x⟫_ℂ).re ≤ μ_B ‖x‖ ^ 2`, and
`(⟪x, C x⟫_ℂ).re ≤ μ_C ‖x‖ ^ 2`. -/
theorem norm_lieTrotterError_apply_le_of_re_inner_complex_le
    (S_A S_B S_C : StronglyContinuousSemigroup H)
    (hSA : S_A.IsComplexLinear) (hSB : S_B.IsComplexLinear) (hSC : S_C.IsComplexLinear)
    {μ_A μ_B μ_C : ℝ}
    (hreA : ∀ x : (S_A.complexGenerator hSA).domain,
      (⟪(x : H), S_A.complexGenerator hSA x⟫_ℂ).re ≤ μ_A * ‖(x : H)‖ ^ 2)
    (hreB : ∀ x : (S_B.complexGenerator hSB).domain,
      (⟪(x : H), S_B.complexGenerator hSB x⟫_ℂ).re ≤ μ_B * ‖(x : H)‖ ^ 2)
    (hreC : ∀ x : (S_C.complexGenerator hSC).domain,
      (⟪(x : H), S_C.complexGenerator hSC x⟫_ℂ).re ≤ μ_C * ‖(x : H)‖ ^ 2)
    {Q_AB : H →L[ℝ] H} {D : Submodule ℝ H}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsBoundedCommutatorOn S_A.generator S_B.generator Q_AB D)
    {u₀ : H} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ τ ∈ Set.Icc 0 t, S_B.realOperator τ u₀ ∈ D ∧
      ∀ ξ ∈ Set.Icc 0 τ, S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ D)
    (hBA_cont : ∃ g : ℝ → ℝ → H,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ u₀) ∈ S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩ ∈ S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ u₀),
            S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g τ ξ) :
    ‖lieTrotterError S_A S_B S_C t u₀‖ ≤
      Real.exp (t * μ_C) * Semigroups.lieTrotterKernel (μ_A + μ_B - μ_C) t *
        (‖Q_AB‖ * ‖u₀‖) :=
  norm_lieTrotterError_apply_le S_A S_B S_C
    ((S_A.hasGrowthBound_one_iff_forall_re_inner_complexGenerator_le hSA μ_A).mpr hreA)
    ((S_B.hasGrowthBound_one_iff_forall_re_inner_complexGenerator_le hSB μ_B).mpr hreB)
    ((S_C.hasGrowthBound_one_iff_forall_re_inner_complexGenerator_le hSC μ_C).mpr hreC)
    hsum hQ ht hu hBA_cont

/-- Complex-Hilbert-space Strang error bound under complex-inner-product dissipativity
conditions `(⟪x, A x⟫_ℂ).re ≤ μ_A ‖x‖ ^ 2`, `(⟪x, B x⟫_ℂ).re ≤ μ_B ‖x‖ ^ 2`, and
`(⟪x, C x⟫_ℂ).re ≤ μ_C ‖x‖ ^ 2`. -/
theorem norm_strangError_apply_le_of_re_inner_complex_le
    (S_A S_B S_C : StronglyContinuousSemigroup H)
    (hSA : S_A.IsComplexLinear) (hSB : S_B.IsComplexLinear) (hSC : S_C.IsComplexLinear)
    {μ_A μ_B μ_C : ℝ}
    (hreA : ∀ x : (S_A.complexGenerator hSA).domain,
      (⟪(x : H), S_A.complexGenerator hSA x⟫_ℂ).re ≤ μ_A * ‖(x : H)‖ ^ 2)
    (hreB : ∀ x : (S_B.complexGenerator hSB).domain,
      (⟪(x : H), S_B.complexGenerator hSB x⟫_ℂ).re ≤ μ_B * ‖(x : H)‖ ^ 2)
    (hreC : ∀ x : (S_C.complexGenerator hSC).domain,
      (⟪(x : H), S_C.complexGenerator hSC x⟫_ℂ).re ≤ μ_C * ‖(x : H)‖ ^ 2)
    {Q_AB Q_AAB Q_BAB : H →L[ℝ] H} {D : Submodule ℝ H}
    (hsum : IsGeneratorSumOn S_A.generator S_B.generator S_C.generator D)
    (hQ : IsBoundedCommutatorOn S_A.generator S_B.generator Q_AB D)
    (hQA : ∀ x ∈ D, ∃ (hx : x ∈ S_A.domain) (hQx : Q_AB x ∈ S_A.domain),
      S_A.generator ⟨Q_AB x, S_A.generator_domain.symm ▸ hQx⟩ -
        Q_AB (S_A.generator ⟨x, S_A.generator_domain.symm ▸ hx⟩) = Q_AAB x)
    (hQB : ∀ x ∈ D, ∃ (hx : x ∈ S_B.domain) (hQx : Q_AB x ∈ S_B.domain),
      S_B.generator ⟨Q_AB x, S_B.generator_domain.symm ▸ hQx⟩ -
        Q_AB (S_B.generator ⟨x, S_B.generator_domain.symm ▸ hx⟩) = Q_BAB x)
    {u₀ : H} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ τ ∈ Set.Icc 0 t,
      S_A.realOperator (τ / 2) u₀ ∈ D ∧
      (∀ ξ ∈ Set.Icc 0 τ, S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀) ∈ D) ∧
      ∀ ξ ∈ Set.Icc 0 τ,
        S_A.realOperator (ξ / 2) (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)) ∈ D)
    (hBA_cont : ∃ g₁ : ℝ → ℝ → H,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₁ τ) (Set.Icc 0 (τ / 2))) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 (τ / 2),
        ∃ (hξ : S_A.realOperator ξ (S_B.realOperator τ (S_A.realOperator (τ / 2) u₀)) ∈
            S_A.domain)
          (hAξ : S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ
            (S_A.realOperator (τ / 2) u₀)), S_A.generator_domain.symm ▸ hξ⟩ ∈
            S_B.domain),
          S_B.generator ⟨S_A.generator ⟨S_A.realOperator ξ (S_B.realOperator τ
            (S_A.realOperator (τ / 2) u₀)), S_A.generator_domain.symm ▸ hξ⟩,
            S_B.generator_domain.symm ▸ hAξ⟩ = g₁ τ ξ)
    (hAB_cont : ∃ g₂ : ℝ → ℝ → H,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g₂ τ) (Set.Icc 0 τ)) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 τ,
        ∃ (hξ : S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀) ∈ S_B.domain)
          (hBξ : S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀),
            S_B.generator_domain.symm ▸ hξ⟩ ∈ S_A.domain),
          S_A.generator ⟨S_B.generator ⟨S_B.realOperator ξ (S_A.realOperator (τ / 2) u₀),
            S_B.generator_domain.symm ▸ hξ⟩,
            S_A.generator_domain.symm ▸ hBξ⟩ = g₂ τ ξ) :
    ‖strangError S_A S_B S_C t u₀‖ ≤
      Real.exp (t * μ_C) * Semigroups.strangKernel (μ_A + μ_B - μ_C) t *
        ((‖Q_AAB‖ + 2 * ‖Q_BAB‖) * ‖u₀‖) :=
  norm_strangError_apply_le S_A S_B S_C
    ((S_A.hasGrowthBound_one_iff_forall_re_inner_complexGenerator_le hSA μ_A).mpr hreA)
    ((S_B.hasGrowthBound_one_iff_forall_re_inner_complexGenerator_le hSB μ_B).mpr hreB)
    ((S_C.hasGrowthBound_one_iff_forall_re_inner_complexGenerator_le hSC μ_C).mpr hreC)
    hsum hQ hQA hQB ht hu hBA_cont hAB_cont

end ComplexHilbertCorollaries

/-! ### 5. Bounded-Operator Logarithmic-Norm Error Bounds -/

section BoundedOperatorBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma ofBounded_mem_gen_dom (A : E →L[ℝ] E) (x : E) :
    x ∈ (StronglyContinuousSemigroup.ofBounded A).generator.domain := by
  rw [(StronglyContinuousSemigroup.ofBounded A).generator_domain]
  exact StronglyContinuousSemigroup.mem_ofBounded_domain A x

private lemma ofBounded_generator_apply (A : E →L[ℝ] E) (x : E)
    (hx : x ∈ (StronglyContinuousSemigroup.ofBounded A).generator.domain) :
    (StronglyContinuousSemigroup.ofBounded A).generator ⟨x, hx⟩ = A x := by
  revert hx
  rw [StronglyContinuousSemigroup.ofBounded_generator A]
  intro _
  rfl

private lemma ofBounded_isGeneratorSumOn (A B : E →L[ℝ] E) :
    IsGeneratorSumOn (StronglyContinuousSemigroup.ofBounded A).generator
      (StronglyContinuousSemigroup.ofBounded B).generator
      (StronglyContinuousSemigroup.ofBounded (A + B)).generator ⊤ := by
  rw [isGeneratorSumOn_iff]
  intro x _
  refine ⟨ofBounded_mem_gen_dom A x, ofBounded_mem_gen_dom B x,
    ofBounded_mem_gen_dom (A + B) x, ?_⟩
  rw [ofBounded_generator_apply A x, ofBounded_generator_apply B x,
    ofBounded_generator_apply (A + B) x, add_apply]

private lemma ofBounded_isCommutatorOn (A B : E →L[ℝ] E) :
    IsBoundedCommutatorOn (StronglyContinuousSemigroup.ofBounded A).generator
      (StronglyContinuousSemigroup.ofBounded B).generator (commutatorOp A B) ⊤ := by
  rw [isBoundedCommutatorOn_iff]
  intro x _
  refine ⟨ofBounded_mem_gen_dom A x, ofBounded_mem_gen_dom B x,
    ofBounded_mem_gen_dom A _, ofBounded_mem_gen_dom B _, ?_⟩
  rw [ofBounded_generator_apply A, ofBounded_generator_apply B x,
    ofBounded_generator_apply B, ofBounded_generator_apply A x]
  rfl

private lemma ofBounded_commutator_with (A Q : E →L[ℝ] E) (x : E) (_ : x ∈ (⊤ : Submodule ℝ E)) :
    ∃ (_hx : x ∈ (StronglyContinuousSemigroup.ofBounded A).domain)
      (_hQx : Q x ∈ (StronglyContinuousSemigroup.ofBounded A).domain),
      (StronglyContinuousSemigroup.ofBounded A).generator
          ⟨Q x, ofBounded_mem_gen_dom A (Q x)⟩ -
        Q ((StronglyContinuousSemigroup.ofBounded A).generator
          ⟨x, ofBounded_mem_gen_dom A x⟩) =
        commutatorOp A Q x := by
  refine ⟨StronglyContinuousSemigroup.mem_ofBounded_domain A x,
    StronglyContinuousSemigroup.mem_ofBounded_domain A (Q x), ?_⟩
  rw [ofBounded_generator_apply A (Q x), ofBounded_generator_apply A x]
  rfl

private lemma ofBounded_nested_cont (A B : E →L[ℝ] E) (t : ℝ) (φ : ℝ → ℝ) (ψ : ℝ → ℝ → E)
    (hψ : ∀ τ, Continuous (ψ τ)) :
    ∃ g : ℝ → ℝ → E,
      (∀ τ ∈ Set.Icc 0 t, ContinuousOn (g τ) (Set.Icc 0 (φ τ))) ∧
      ∀ τ ∈ Set.Icc 0 t, ∀ ξ ∈ Set.Icc 0 (φ τ),
        ∃ (_hξ : ψ τ ξ ∈ (StronglyContinuousSemigroup.ofBounded A).domain)
          (_hAξ : (StronglyContinuousSemigroup.ofBounded A).generator
            ⟨ψ τ ξ, ofBounded_mem_gen_dom A (ψ τ ξ)⟩ ∈
              (StronglyContinuousSemigroup.ofBounded B).domain),
          (StronglyContinuousSemigroup.ofBounded B).generator
            ⟨(StronglyContinuousSemigroup.ofBounded A).generator
              ⟨ψ τ ξ, ofBounded_mem_gen_dom A (ψ τ ξ)⟩,
              ofBounded_mem_gen_dom B _⟩ =
            g τ ξ := by
  refine ⟨fun τ ξ ↦ B (A (ψ τ ξ)),
    fun τ _ ↦ (B.continuous.comp (A.continuous.comp (hψ τ))).continuousOn,
    fun τ _ ξ _ ↦ ⟨StronglyContinuousSemigroup.mem_ofBounded_domain A _,
      StronglyContinuousSemigroup.mem_ofBounded_domain B _, ?_⟩⟩
  rw [ofBounded_generator_apply B, ofBounded_generator_apply A]

/-- Operator-norm Lie--Trotter splitting error bound for bounded operators `A, B : E →L[ℝ] E` in
terms of `A.logNorm`, `B.logNorm`, and `(A + B).logNorm` (`Section 3.1`, Eq. `(3.3)`). -/
theorem norm_boundedLieTrotterError_le (A B : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) :
    ‖boundedLieTrotterError A B t‖ ≤
      Real.exp (t * (A + B).logNorm) *
        Semigroups.lieTrotterKernel (A.logNorm + B.logNorm - (A + B).logNorm) t *
        ‖commutatorOp A B‖ := by
  set ω : ℝ := A.logNorm + B.logNorm - (A + B).logNorm
  have hnonneg :
      0 ≤ Real.exp (t * (A + B).logNorm) * Semigroups.lieTrotterKernel ω t *
        ‖commutatorOp A B‖ :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Semigroups.lieTrotterKernel_nonneg ω ht))
      (norm_nonneg _)
  set SA := StronglyContinuousSemigroup.ofBounded A
  set SB := StronglyContinuousSemigroup.ofBounded B
  set SC := StronglyContinuousSemigroup.ofBounded (A + B)
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun u₀ ↦ ?_
  rw [DFunLike.congr_fun (boundedLieTrotterError_eq_ofBounded A B ht) u₀]
  refine (norm_lieTrotterError_apply_le SA SB SC
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound_logNorm A)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound_logNorm B)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound_logNorm (A + B))
    (ofBounded_isGeneratorSumOn A B) (ofBounded_isCommutatorOn A B) ht
    (fun _ _ ↦ ⟨trivial, fun _ _ ↦ trivial⟩)
    (ofBounded_nested_cont A B t id
      (fun τ ξ ↦ SA.realOperator ξ (SB.realOperator τ u₀))
      fun τ ↦ SA.continuous_realOperator_apply _)).trans_eq ?_
  dsimp only [SA, SB, SC, ω]; ring

/-- Operator-norm palindromic Lie--Trotter splitting error bound for bounded operators
`A, B : E →L[ℝ] E` in terms of `A.logNorm`, `B.logNorm`, and `(A + B).logNorm`
(`Section 3.2`). -/
theorem norm_boundedPalindromicLieTrotterError_le (A B : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) :
    ‖boundedPalindromicLieTrotterError A B t‖ ≤
      Real.exp (t * (A + B).logNorm) *
        (Semigroups.pltKernelLinear (A.logNorm + B.logNorm - (A + B).logNorm) t *
            (‖commutatorOp A (commutatorOp A B)‖ + ‖commutatorOp B (commutatorOp A B)‖) +
          Semigroups.pltKernelQuad (A.logNorm + B.logNorm - (A + B).logNorm) t *
            ‖commutatorOp A B‖ ^ 2) := by
  set ω : ℝ := A.logNorm + B.logNorm - (A + B).logNorm
  have hnonneg :
      0 ≤ Real.exp (t * (A + B).logNorm) *
        (Semigroups.pltKernelLinear ω t *
            (‖commutatorOp A (commutatorOp A B)‖ + ‖commutatorOp B (commutatorOp A B)‖) +
          Semigroups.pltKernelQuad ω t * ‖commutatorOp A B‖ ^ 2) :=
    mul_nonneg (Real.exp_nonneg _) (add_nonneg
      (mul_nonneg (Semigroups.pltKernelLinear_nonneg ω ht) (by positivity))
      (mul_nonneg (Semigroups.pltKernelQuad_nonneg ω ht) (sq_nonneg _)))
  set SA := StronglyContinuousSemigroup.ofBounded A
  set SB := StronglyContinuousSemigroup.ofBounded B
  set SC := StronglyContinuousSemigroup.ofBounded (A + B)
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun u₀ ↦ ?_
  rw [DFunLike.congr_fun (boundedPalindromicLieTrotterError_eq_ofBounded A B ht) u₀]
  refine (norm_palindromicLieTrotterError_apply_le SA SB SC
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound_logNorm A)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound_logNorm B)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound_logNorm (A + B))
    (ofBounded_isGeneratorSumOn A B) (ofBounded_isCommutatorOn A B)
    (ofBounded_commutator_with A (commutatorOp A B))
    (ofBounded_commutator_with B (commutatorOp A B)) ht
    (fun _ _ ↦ ⟨trivial, fun _ _ ↦ trivial⟩)
    (fun _ _ ↦ ⟨trivial, fun _ _ ↦ trivial⟩)
    (fun _ _ ↦ ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩)
    (ofBounded_nested_cont A B t id
      (fun τ ξ ↦ SA.realOperator ξ (SB.realOperator τ u₀))
      fun τ ↦ SA.continuous_realOperator_apply _)
    (ofBounded_nested_cont B A t id
      (fun τ ξ ↦ SB.realOperator ξ (SA.realOperator τ u₀))
      fun τ ↦ SB.continuous_realOperator_apply _)
    (ofBounded_nested_cont A B t id
      (fun s η ↦ SA.realOperator η (commutatorOp A B (SB.realOperator s u₀)))
      fun s ↦ SA.continuous_realOperator_apply _)
    (ofBounded_nested_cont B A t id
      (fun s η ↦ SB.realOperator η (commutatorOp A B (SA.realOperator s u₀)))
      fun s ↦ SB.continuous_realOperator_apply _)).trans_eq ?_
  dsimp only [SA, SB, SC, ω]; ring

/-- Operator-norm Strang splitting error bound for bounded operators `A, B : E →L[ℝ] E` in terms
of `A.logNorm`, `B.logNorm`, and `(A + B).logNorm` (`Section 3.3`). -/
theorem norm_boundedStrangError_le (A B : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) :
    ‖boundedStrangError A B t‖ ≤
      Real.exp (t * (A + B).logNorm) *
        Semigroups.strangKernel (A.logNorm + B.logNorm - (A + B).logNorm) t *
        (‖commutatorOp A (commutatorOp A B)‖ + 2 * ‖commutatorOp B (commutatorOp A B)‖) := by
  set ω : ℝ := A.logNorm + B.logNorm - (A + B).logNorm
  have hnonneg :
      0 ≤ Real.exp (t * (A + B).logNorm) * Semigroups.strangKernel ω t *
        (‖commutatorOp A (commutatorOp A B)‖ + 2 * ‖commutatorOp B (commutatorOp A B)‖) :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Semigroups.strangKernel_nonneg ω ht))
      (by positivity)
  set SA := StronglyContinuousSemigroup.ofBounded A
  set SB := StronglyContinuousSemigroup.ofBounded B
  set SC := StronglyContinuousSemigroup.ofBounded (A + B)
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun u₀ ↦ ?_
  rw [DFunLike.congr_fun (boundedStrangError_eq_ofBounded A B ht) u₀]
  refine (norm_strangError_apply_le SA SB SC
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound_logNorm A)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound_logNorm B)
    (StronglyContinuousSemigroup.ofBounded_hasGrowthBound_logNorm (A + B))
    (ofBounded_isGeneratorSumOn A B) (ofBounded_isCommutatorOn A B)
    (ofBounded_commutator_with A (commutatorOp A B))
    (ofBounded_commutator_with B (commutatorOp A B)) ht
    (fun _ _ ↦ ⟨trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩)
    (ofBounded_nested_cont A B t (fun τ ↦ τ / 2)
      (fun τ ξ ↦ SA.realOperator ξ (SB.realOperator τ (SA.realOperator (τ / 2) u₀)))
      fun τ ↦ SA.continuous_realOperator_apply _)
    (ofBounded_nested_cont B A t id
      (fun τ ξ ↦ SB.realOperator ξ (SA.realOperator (τ / 2) u₀))
      fun τ ↦ SB.continuous_realOperator_apply _)).trans_eq ?_
  dsimp only [SA, SB, SC, ω]; ring

end BoundedOperatorBounds

end Papers.arxiv_2401_06635

end
