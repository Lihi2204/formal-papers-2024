module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alkousa, Fedor Stonyakin, Asmaa
   Abdo, Mohammad Alcheikh, "Optimal Convergence Rate for Mirror Descent Methods with special
   Time-Varying Step Sizes Rules", arXiv:2401.04754, https://arxiv.org/abs/2401.04754. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2401_04754.CompositeMirrorCore

import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Mirror-C Descent Convergence Rates, Counterexamples, and Euclidean Witness

This module formalizes the time-varying step-size convergence corollaries (`m = -1` and `m = 0`),
counterexamples to the unamended corollaries on genuine Euclidean carriers, and an
arbitrary-dimensional Euclidean composite benchmark witness under standard Lean axioms for
`arXiv:2401.04754` ("Optimal Convergence Rate for Mirror Descent Methods with special Time-Varying
Step Sizes Rules"), re-exporting `CompositeMirrorProx` and `CompositeMirrorCore`.

## Main declarations

- Repaired convergence corollaries (`m = -1` and `m = 0`):
  `corollary_mirror_m_minus1_C`, `corollary_mirror_m_minus1_C_unconditional`,
  `corollary_mirror_m_minus1_C_of_lipschitzOn_open`, `corollary_mirror_m_0_C`,
  `corollary_mirror_m_0_C_of_lipschitzOn_open`.
- Counterexamples to unamended corollaries and Euclidean benchmark witness:
  `erealHalfNormSq`, `erealHalfNormSq_def`, `toReal_erealHalfNormSq`, `effDom_erealHalfNormSq`,
  `corollary_mirror_m_0_C_unamended_counterexample`,
  `corollary_mirror_m_minus1_C_unamended_counterexample`, `hingeBallReg`, `hingeBallReg_def`,
  `compositeHingeBall_witness`.

## Source correspondence

- `mainFullpaper.tex`:
  - `\label{corollary_mirror_m_minus1_C}`:
    `corollary_mirror_m_minus1_C`, `corollary_mirror_m_minus1_C_of_lipschitzOn_open`,
    `corollary_mirror_m_minus1_C_unamended_counterexample`.
  - `\label{corollary_mirror_m_0_C}`: `corollary_mirror_m_0_C`,
    `corollary_mirror_m_0_C_of_lipschitzOn_open`, `corollary_mirror_m_0_C_unamended_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for the discrepancy in `\label{corollary_mirror_m_minus1_C}`
and `\label{corollary_mirror_m_0_C}`: assuming `f` is `M_f`-Lipschitz only on `dom(h)` in
`\label{assump_composite_problem}` does not ensure `‖∇f(x^k)‖_* ≤ M_f` at boundary points of
`dom(h)`, allowing counterexamples to both unamended corollaries
(`corollary_mirror_m_0_C_unamended_counterexample` at `N = 9` and
`corollary_mirror_m_minus1_C_unamended_counterexample` at `N = 100`). Adding
`∀ k ∈ Finset.Icc 1 N, ‖df k‖ ≤ M_f` (or `M_f`-Lipschitz continuity of `f` on an open
neighborhood of `dom(h)`) restores both bounds verbatim.
-/

@[expose] public section

open Filter Finset Set PaperLib
open scoped NNReal Topology

namespace Papers.arxiv_2401_04754

/-! ### Convergence Rate Corollaries (`m = -1` and `m = 0`) -/

section ConvergenceCorollaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Shared algebraic bound reducing the `m = -1` `canonicalStepSize` quotient to the closed-form
`O(log(N) / √N)` rate. -/
private lemma m_minus1_canonical_rate_bound {σ M_f h1 V1 θ : ℝ} {N : ℕ}
    {df : ℕ → StrongDual ℝ E} (hN : 1 ≤ N) (hσ : 0 < σ) (hM : 0 < M_f)
    (hh1 : 0 ≤ h1) (hV1 : 0 ≤ V1) (hθ : V1 ≤ θ)
    (hdf_bound : ∀ k ∈ Finset.Icc 1 N, ‖df k‖ ≤ M_f) :
    (∑ k ∈ Finset.Icc 1 N, canonicalStepSize σ M_f k)⁻¹ *
      (canonicalStepSize σ M_f 1 * h1 + V1 +
        (2 * σ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, ‖df k‖ ^ 2 * (canonicalStepSize σ M_f k) ^ 2) ≤
      M_f / Real.sqrt σ *
        (Real.sqrt (2 * σ) / M_f * h1 + θ + 1 + Real.log (N : ℝ)) *
        (Real.sqrt (N : ℝ))⁻¹ := by
  set γ := canonicalStepSize σ M_f
  set s : Finset ℕ := Finset.Icc 1 N
  have h2σ_pos : 0 < 2 * σ := by positivity
  have hsqrt2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr h2σ_pos
  have hsqrtσ_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hθ_nonneg : 0 ≤ θ := hV1.trans hθ
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  have hden_eq : ∑ k ∈ s, γ k = Real.sqrt (2 * σ) / M_f * ∑ k ∈ s, (Real.sqrt (k : ℝ))⁻¹ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [γ]; rw [canonicalStepSize_def]; ring
  have hden_lb : M_f⁻¹ * Real.sqrt σ * Real.sqrt (N : ℝ) ≤ ∑ k ∈ s, γ k := by
    rw [hden_eq]
    have h1_sum : 2 * (Real.sqrt ((N : ℝ) + 1) - 1) ≤ ∑ k ∈ s, (Real.sqrt (k : ℝ))⁻¹ := by
      linarith [two_mul_sqrt_succ_sub_two_le_sum_inv_sqrt hN]
    have h2_sum : Real.sqrt (N : ℝ) / Real.sqrt 2 ≤ 2 * (Real.sqrt ((N : ℝ) + 1) - 1) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
      linarith [sqrt_le_two_sqrt_two_mul_sqrt_succ_sub_one hN]
    have hmul := mul_le_mul_of_nonneg_left (h2_sum.trans h1_sum) (div_pos hsqrt2σ_pos hM).le
    refine hmul.trans' (le_of_eq ?_)
    rw [Real.sqrt_mul zero_le_two σ]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hM_ne : M_f ≠ 0 := hM.ne'
    field_simp
  have hden_lb_pos : 0 < M_f⁻¹ * Real.sqrt σ * Real.sqrt (N : ℝ) := by positivity
  have hsum_pos : 0 < ∑ k ∈ s, γ k := hden_lb_pos.trans_le hden_lb
  have hterm1 : γ 1 * h1 = Real.sqrt (2 * σ) / M_f * h1 := by
    dsimp only [γ]; rw [canonicalStepSize_def]; simp
  have hterm3 : (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 * (γ k) ^ 2 ≤ 1 + Real.log (N : ℝ) := by
    have hk_sq : ∀ k ∈ s, (2 * σ)⁻¹ * (‖df k‖ ^ 2 * (γ k) ^ 2) ≤ (k : ℝ)⁻¹ := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      have hdf_sq : ‖df k‖ ^ 2 ≤ M_f ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hdf_bound k hk) 2
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hdf_sq (sq_nonneg _)) (by positivity)).trans_eq ?_
      dsimp only [γ]; rw [canonicalStepSize_def, div_pow, mul_pow, Real.sq_sqrt h2σ_pos.le,
        Real.sq_sqrt hk_pos.le]
      have hM_ne : M_f ≠ 0 := hM.ne'
      have hσ_ne : σ ≠ 0 := hσ.ne'
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      field_simp
    calc
      (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 * (γ k) ^ 2
          = ∑ k ∈ s, (2 * σ)⁻¹ * (‖df k‖ ^ 2 * (γ k) ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ s, (k : ℝ)⁻¹ := Finset.sum_le_sum hk_sq
      _ ≤ 1 + Real.log (N : ℝ) := sum_inv_le_one_add_log hN
  have hnum_nonneg : 0 ≤ Real.sqrt (2 * σ) / M_f * h1 + θ + 1 + Real.log (N : ℝ) := by positivity
  have hnum_le : γ 1 * h1 + V1 + (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 * (γ k) ^ 2 ≤
      Real.sqrt (2 * σ) / M_f * h1 + θ + 1 + Real.log (N : ℝ) := by linarith
  calc
    (∑ k ∈ s, γ k)⁻¹ * (γ 1 * h1 + V1 + (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 * (γ k) ^ 2)
        ≤ (∑ k ∈ s, γ k)⁻¹ * (Real.sqrt (2 * σ) / M_f * h1 + θ + 1 + Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hsum_pos.le)
    _ ≤ (M_f⁻¹ * Real.sqrt σ * Real.sqrt (N : ℝ))⁻¹ *
          (Real.sqrt (2 * σ) / M_f * h1 + θ + 1 + Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (inv_anti₀ hden_lb_pos hden_lb) hnum_nonneg
    _ = M_f / Real.sqrt σ *
          (Real.sqrt (2 * σ) / M_f * h1 + θ + 1 + Real.log (N : ℝ)) *
          (Real.sqrt (N : ℝ))⁻¹ := by
      have hM_ne : M_f ≠ 0 := hM.ne'
      have hsσ_ne : Real.sqrt σ ≠ 0 := hsqrtσ_pos.ne'
      have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := hsqrtN_pos.ne'
      field_simp

private lemma canonicalStepSize_pos_and_anti {σ M_f : ℝ} (hσ : 0 < σ) (hM : 0 < M_f) (N : ℕ) :
    (∀ k ∈ Finset.Icc 1 N, 0 < canonicalStepSize σ M_f k) ∧
      (∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N, k₁ ≤ k₂ →
        canonicalStepSize σ M_f k₂ ≤ canonicalStepSize σ M_f k₁) :=
  ⟨fun _ hk ↦ canonicalStepSize_pos hσ hM (Finset.mem_Icc.mp hk).1,
    fun _ hk₁ _ _ hle ↦ canonicalStepSize_anti σ hM (Finset.mem_Icc.mp hk₁).1 hle⟩

/-- **Repaired sub-optimal `O(log(N) / √N)` rate (`m = -1`)** for composite mirror descent under
`canonicalStepSize σ M_f` with the required dual-norm subgradient bound
`∀ k ∈ Finset.Icc 1 N, ‖df k‖ ≤ M_f`. -/
theorem corollary_mirror_m_minus1_C [FiniteDimensional ℝ E] {ψ f h : E → EReal}
    {σ M_f θ : ℝ} {N : ℕ} {df : ℕ → StrongDual ℝ E} {x : ℕ → E} {xStar : E}
    (hN : 1 ≤ N) (hσ : 0 < σ)
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ z ∈ subdiffDom ψ,
      z ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun w ↦ (ψ w).toReal) z)
    (hψ_sc : StrongConvexOn (compositeDom h ψ) σ (fun z ↦ (ψ z).toReal))
    (hA : IsCompositeAssumption f h M_f)
    (hh_nonneg : ∀ z ∈ effDom h, 0 ≤ (h z).toReal)
    (hrun : IsMirrorCDescentRun ψ f h (canonicalStepSize σ M_f) df x N)
    (hdf_bound : ∀ k ∈ Finset.Icc 1 N, ‖df k‖ ≤ M_f)
    (hxStar : xStar ∈ compositeDom h ψ)
    (hxStar_min : IsMinOn (compositeObj f h) (compositeDom h ψ) xStar)
    (hcond : ∀ z ∈ compositeDom h ψ,
      Optimization.erealBregmanDiv ψ xStar z ≤ Optimization.erealBregmanDiv ψ xStar (x 1))
    (hθ : Optimization.erealBregmanDiv ψ xStar (x 1) ≤ θ) :
    compositeMirrorAvg (canonicalStepSize σ M_f) (-1) N x ∈ compositeDom h ψ ∧
      compositeMirrorAvg (canonicalStepSize σ M_f) (-1) N x =
        weightedAvg (Finset.Icc 1 N) (fun k ↦ (Real.sqrt (k : ℝ))⁻¹) x ∧
      0 ≤ compositeObj f h (compositeMirrorAvg (canonicalStepSize σ M_f) (-1) N x) -
          compositeObj f h xStar ∧
      compositeObj f h (compositeMirrorAvg (canonicalStepSize σ M_f) (-1) N x) -
          compositeObj f h xStar ≤
        M_f / Real.sqrt σ *
          (Real.sqrt (2 * σ) / M_f * (h (x 1)).toReal + θ + 1 + Real.log (N : ℝ)) *
          (Real.sqrt (N : ℝ))⁻¹ := by
  obtain ⟨hγ_pos, hγ_anti⟩ := canonicalStepSize_pos_and_anti hσ hA.M_pos N
  obtain ⟨hx_mem, hlow, hmain⟩ := theo_main_ineq_mirrorC hN hσ le_rfl (by norm_num : (-1 : ℝ) ≤ 0)
    hψ hψ_diff hψ_sc hA hh_nonneg hrun hγ_pos hγ_anti hxStar hxStar_min hcond
  refine ⟨hx_mem, compositeMirrorAvg_canonicalStepSize_neg_one hσ hA.M_pos N x, hlow,
    hmain.trans ?_⟩
  set γ := canonicalStepSize σ M_f
  set s : Finset ℕ := Finset.Icc 1 N
  have hV_nonneg : 0 ≤ Optimization.erealBregmanDiv ψ xStar (x 1) := by
    rw [Optimization.erealBregmanDiv_def]
    exact (bregmanDivergence_ge_half_sigma_norm_sq hψ_sc hxStar hrun.1
      (hψ_diff (x 1) hrun.1.2).2).trans' (by positivity)
  have heq : (∑ k ∈ s, (γ k) ^ (-(-1 : ℝ)))⁻¹ *
      ((h (x 1)).toReal / (γ 1) ^ (-1 : ℝ) +
        Optimization.erealBregmanDiv ψ xStar (x 1) / (γ N) ^ ((-1 : ℝ) + 1) +
        (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 / (γ k) ^ ((-1 : ℝ) - 1)) =
      (∑ k ∈ s, γ k)⁻¹ *
        (γ 1 * (h (x 1)).toReal + Optimization.erealBregmanDiv ψ xStar (x 1) +
          (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 * (γ k) ^ 2) := by
    have hsum : ∑ k ∈ s, (γ k) ^ (-(-1 : ℝ)) = ∑ k ∈ s, γ k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [neg_neg, Real.rpow_one]
    have ht1 : (h (x 1)).toReal / (γ 1) ^ (-1 : ℝ) = γ 1 * (h (x 1)).toReal := by
      rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
    have ht2 : Optimization.erealBregmanDiv ψ xStar (x 1) / (γ N) ^ ((-1 : ℝ) + 1) =
        Optimization.erealBregmanDiv ψ xStar (x 1) := by
      rw [neg_add_cancel, Real.rpow_zero, div_one]
    have ht3 : ∑ k ∈ s, ‖df k‖ ^ 2 / (γ k) ^ ((-1 : ℝ) - 1) =
        ∑ k ∈ s, ‖df k‖ ^ 2 * (γ k) ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by ring, Real.rpow_neg (hγ_pos k hk).le, Real.rpow_two,
          div_inv_eq_mul]
    rw [hsum, ht1, ht2, ht3]
  rw [heq]
  exact m_minus1_canonical_rate_bound hN hσ hA.M_pos (hh_nonneg (x 1) hrun.1.1) hV_nonneg hθ
    hdf_bound

/-- Direct `m = -1` convergence bound without needing `hcond` (`V_ψ(xStar, z) ≤ V_ψ(xStar, x 1)`),
since at `m = -1` the Bregman telescope weight `(γ k)^0 = 1` cancels intermediate terms. -/
theorem corollary_mirror_m_minus1_C_unconditional [FiniteDimensional ℝ E] {ψ f h : E → EReal}
    {σ M_f θ : ℝ} {N : ℕ} {df : ℕ → StrongDual ℝ E} {x : ℕ → E} {xStar : E}
    (hN : 1 ≤ N) (hσ : 0 < σ)
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ z ∈ subdiffDom ψ,
      z ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun w ↦ (ψ w).toReal) z)
    (hψ_sc : StrongConvexOn (compositeDom h ψ) σ (fun z ↦ (ψ z).toReal))
    (hA : IsCompositeAssumption f h M_f)
    (hh_nonneg : ∀ z ∈ effDom h, 0 ≤ (h z).toReal)
    (hrun : IsMirrorCDescentRun ψ f h (canonicalStepSize σ M_f) df x N)
    (hdf_bound : ∀ k ∈ Finset.Icc 1 N, ‖df k‖ ≤ M_f)
    (hxStar : xStar ∈ compositeDom h ψ)
    (hxStar_min : IsMinOn (compositeObj f h) (compositeDom h ψ) xStar)
    (hθ : Optimization.erealBregmanDiv ψ xStar (x 1) ≤ θ) :
    compositeMirrorAvg (canonicalStepSize σ M_f) (-1) N x ∈ compositeDom h ψ ∧
      compositeMirrorAvg (canonicalStepSize σ M_f) (-1) N x =
        weightedAvg (Finset.Icc 1 N) (fun k ↦ (Real.sqrt (k : ℝ))⁻¹) x ∧
      0 ≤ compositeObj f h (compositeMirrorAvg (canonicalStepSize σ M_f) (-1) N x) -
          compositeObj f h xStar ∧
      compositeObj f h (compositeMirrorAvg (canonicalStepSize σ M_f) (-1) N x) -
          compositeObj f h xStar ≤
        M_f / Real.sqrt σ *
          (Real.sqrt (2 * σ) / M_f * (h (x 1)).toReal + θ + 1 + Real.log (N : ℝ)) *
          (Real.sqrt (N : ℝ))⁻¹ := by
  set γ := canonicalStepSize σ M_f
  set xtilde := compositeMirrorAvg γ (-1) N x
  set s : Finset ℕ := Finset.Icc 1 N
  obtain ⟨hγ_pos, hγ_anti⟩ := canonicalStepSize_pos_and_anti hσ hA.M_pos N
  have hQ_conv : Convex ℝ (compositeDom h ψ) := convex_compositeDom hA.hh hψ hψ_diff
  have hx_mem : ∀ k ∈ s, x k ∈ compositeDom h ψ := fun k hk ↦ (hrun.2 k hk).1
  have hxtilde_mem : xtilde ∈ compositeDom h ψ :=
    compositeMirrorAvg_mem hQ_conv (-1) hN hγ_pos hx_mem
  have hlow : 0 ≤ compositeObj f h xtilde - compositeObj f h xStar :=
    sub_nonneg.mpr (hxStar_min hxtilde_mem)
  have hV_nonneg : ∀ z ∈ compositeDom h ψ, ∀ w ∈ compositeDom h ψ,
      0 ≤ Optimization.erealBregmanDiv ψ z w := fun z hz w hw ↦ by
    rw [Optimization.erealBregmanDiv_def]
    exact (bregmanDivergence_ge_half_sigma_norm_sq hψ_sc hz hw (hψ_diff w hw.2).2).trans'
      (by positivity)
  have hsum_step :
      ∑ k ∈ s, γ k * ((f (x k)).toReal + (h (x (k + 1))).toReal - compositeObj f h xStar) ≤
        Optimization.erealBregmanDiv ψ xStar (x 1) +
          (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 * (γ k) ^ 2 := by
    have hk_le : ∀ k ∈ s,
        γ k * ((f (x k)).toReal + (h (x (k + 1))).toReal - compositeObj f h xStar) ≤
          (Optimization.erealBregmanDiv ψ xStar (x k) -
            Optimization.erealBregmanDiv ψ xStar (x (k + 1))) +
            (2 * σ)⁻¹ * (‖df k‖ ^ 2 * (γ k) ^ 2) := fun k hk ↦ by
      obtain ⟨hxk, hxk1, hdfk, hmink⟩ := hrun.2 k hk
      have hdec := compositeStep_decrease hσ hψ hψ_diff hψ_sc hA (hγ_pos k hk) hxk hxk1 hxStar
        hdfk hmink
      linarith [show (γ k) ^ 2 / (2 * σ) * ‖df k‖ ^ 2 = (2 * σ)⁻¹ * (‖df k‖ ^ 2 * (γ k) ^ 2) by
        ring]
    have hsum1 := Finset.sum_le_sum hk_le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
    have hxN1 : x (N + 1) ∈ compositeDom h ψ :=
      (hrun.2 N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).2.1
    have hVN1 : 0 ≤ Optimization.erealBregmanDiv ψ xStar (x (N + 1)) :=
      hV_nonneg xStar hxStar (x (N + 1)) hxN1
    have htel := sum_Icc_sub_succ hN (fun k ↦ Optimization.erealBregmanDiv ψ xStar (x k))
    linarith
  have hH_nonneg : ∀ k ∈ Finset.Icc 2 (N + 1), 0 ≤ (h (x k)).toReal := fun k hk ↦ by
    have hk' := Finset.mem_Icc.mp hk
    have hxk : x k ∈ compositeDom h ψ := by
      have hstep := (hrun.2 (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2.1
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hstep
    exact hh_nonneg (x k) hxk.1
  have hshift := weighted_composite_shift_le (H := fun k ↦ (h (x k)).toReal) hN hγ_pos hγ_anti
    (by norm_num : (-1 : ℝ) ≤ 0) hH_nonneg
  simp only [neg_neg, Real.rpow_one] at hshift
  have hsum_F : ∑ k ∈ s, γ k * (compositeObj f h (x k) - compositeObj f h xStar) ≤
      γ 1 * (h (x 1)).toReal +
        ∑ k ∈ s, γ k * ((f (x k)).toReal + (h (x (k + 1))).toReal - compositeObj f h xStar) := by
    have heq1 : ∑ k ∈ s, γ k * (compositeObj f h (x k) - compositeObj f h xStar) =
        (∑ k ∈ s, γ k * ((f (x k)).toReal - compositeObj f h xStar)) +
          ∑ k ∈ s, γ k * (h (x k)).toReal := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [compositeObj_apply]; ring
    have heq2 : ∑ k ∈ s, γ k * ((f (x k)).toReal + (h (x (k + 1))).toReal -
        compositeObj f h xStar) =
        (∑ k ∈ s, γ k * ((f (x k)).toReal - compositeObj f h xStar)) +
          ∑ k ∈ s, γ k * (h (x (k + 1))).toReal := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hj := convexOn_weightedAvg_le_of_pos (convexOn_compositeObj hψ hψ_diff hA)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ hγ_pos hx_mem xStar
  have hsum_γ_pos : 0 < ∑ k ∈ s, γ k :=
    Finset.sum_pos hγ_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hdiv_step := mul_le_mul_of_nonneg_left (by
    linarith : (∑ k ∈ s, γ k) * (compositeObj f h (weightedAvg s γ x) - compositeObj f h xStar) ≤
      γ 1 * (h (x 1)).toReal + Optimization.erealBregmanDiv ψ xStar (x 1) +
        (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 * (γ k) ^ 2) (inv_nonneg.mpr hsum_γ_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hsum_γ_pos.ne', one_mul] at hdiv_step
  have havg_eq : xtilde = weightedAvg s γ x := compositeMirrorAvg_neg_one γ N x
  refine ⟨hxtilde_mem, compositeMirrorAvg_canonicalStepSize_neg_one hσ hA.M_pos N x, hlow, ?_⟩
  rw [havg_eq]
  exact hdiv_step.trans (m_minus1_canonical_rate_bound hN hσ hA.M_pos (hh_nonneg (x 1) hrun.1.1)
    (hV_nonneg xStar hxStar (x 1) hrun.1) hθ hdf_bound)

/-- Constructive `m = -1` convergence rate when `f` is `M_f`-Lipschitz on an open neighborhood
`U ⊇ effDom h` (`U ⊆ effDom f`). -/
theorem corollary_mirror_m_minus1_C_of_lipschitzOn_open [FiniteDimensional ℝ E]
    {ψ f h : E → EReal} {U : Set E} {σ M_f θ : ℝ} {N : ℕ} {x1 xStar : E}
    (hN : 1 ≤ N) (hσ : 0 < σ)
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ z ∈ subdiffDom ψ,
      z ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun w ↦ (ψ w).toReal) z)
    (hψ_sc : StrongConvexOn (effDom h ∩ effDom ψ) σ (fun z ↦ (ψ z).toReal))
    (hf : IsProperClosedConvex f) (hh : IsProperClosedConvex h)
    (hsub : subdiffDom h ⊆ subdiffDom ψ) (hh_nonneg : ∀ z ∈ effDom h, 0 ≤ (h z).toReal)
    (hU_open : IsOpen U) (hh_U : effDom h ⊆ U) (hU_f : U ⊆ effDom f) (hM : 0 < M_f)
    (hlip : ∀ u ∈ U, ∀ v ∈ U, |(f u).toReal - (f v).toReal| ≤ M_f * ‖u - v‖)
    (hx1 : x1 ∈ compositeDom h ψ) (hxStar : xStar ∈ compositeDom h ψ)
    (hxStar_min : IsMinOn (compositeObj f h) (compositeDom h ψ) xStar)
    (hθ : Optimization.erealBregmanDiv ψ xStar x1 ≤ θ) :
    compositeMirrorAvg (canonicalStepSize σ M_f) (-1) N
        (mirrorCDescentRun ψ f h (canonicalStepSize σ M_f) x1) ∈ compositeDom h ψ ∧
      compositeMirrorAvg (canonicalStepSize σ M_f) (-1) N
          (mirrorCDescentRun ψ f h (canonicalStepSize σ M_f) x1) =
        weightedAvg (Finset.Icc 1 N) (fun k ↦ (Real.sqrt (k : ℝ))⁻¹)
          (mirrorCDescentRun ψ f h (canonicalStepSize σ M_f) x1) ∧
      0 ≤ compositeObj f h (compositeMirrorAvg (canonicalStepSize σ M_f) (-1) N
            (mirrorCDescentRun ψ f h (canonicalStepSize σ M_f) x1)) - compositeObj f h xStar ∧
      compositeObj f h (compositeMirrorAvg (canonicalStepSize σ M_f) (-1) N
            (mirrorCDescentRun ψ f h (canonicalStepSize σ M_f) x1)) - compositeObj f h xStar ≤
        M_f / Real.sqrt σ *
          (Real.sqrt (2 * σ) / M_f * (h x1).toReal + θ + 1 + Real.log (N : ℝ)) *
          (Real.sqrt (N : ℝ))⁻¹ := by
  set x := mirrorCDescentRun ψ f h (canonicalStepSize σ M_f) x1
  have hA : IsCompositeAssumption f h M_f :=
    ⟨hf, hh, hh_U.trans (interior_maximal hU_f hU_open), hM,
      fun u hu v hv ↦ hlip u (hh_U hu) v (hh_U hv)⟩
  have hrun := mirrorCDescentRun_isMirrorCDescentRun (canonicalStepSize σ M_f) N hψ hψ_diff hA
    hsub hσ hψ_sc (canonicalStepSize_pos_and_anti hσ hM N).1 hx1
  have hdf_bound : ∀ k ∈ Finset.Icc 1 N, ‖chooseErealSubgrad f (x k)‖ ≤ M_f := fun k hk ↦
    norm_le_of_mem_normedSubdiff_lipschitzOn_open hU_open hU_f hM.le hlip
      (hh_U (hrun.2 k hk).1.1) (hrun.2 k hk).2.2.1
  simpa only [x, mirrorCDescentRun_one] using
    corollary_mirror_m_minus1_C_unconditional hN hσ hψ hψ_diff
      (strongConvexOn_compositeDom hh hψ hψ_diff hψ_sc) hA hh_nonneg hrun hdf_bound hxStar
      hxStar_min (by simpa only [x, mirrorCDescentRun_one] using hθ)

/-- **Repaired optimal `O(1 / √N)` rate (`m = 0`)** for composite mirror descent under
`canonicalStepSize σ M_f` when `(h (x 1)).toReal = 0` and the subgradient dual-norm bound
`∀ k ∈ Finset.Icc 1 N, ‖df k‖ ≤ M_f` holds. -/
theorem corollary_mirror_m_0_C [FiniteDimensional ℝ E] {ψ f h : E → EReal}
    {σ M_f θ : ℝ} {N : ℕ} {df : ℕ → StrongDual ℝ E} {x : ℕ → E} {xStar : E}
    (hN : 1 ≤ N) (hσ : 0 < σ)
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ z ∈ subdiffDom ψ,
      z ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun w ↦ (ψ w).toReal) z)
    (hψ_sc : StrongConvexOn (compositeDom h ψ) σ (fun z ↦ (ψ z).toReal))
    (hA : IsCompositeAssumption f h M_f)
    (hh_nonneg : ∀ z ∈ effDom h, 0 ≤ (h z).toReal)
    (hh1 : (h (x 1)).toReal = 0)
    (hrun : IsMirrorCDescentRun ψ f h (canonicalStepSize σ M_f) df x N)
    (hdf_bound : ∀ k ∈ Finset.Icc 1 N, ‖df k‖ ≤ M_f)
    (hxStar : xStar ∈ compositeDom h ψ)
    (hxStar_min : IsMinOn (compositeObj f h) (compositeDom h ψ) xStar)
    (hcond : ∀ z ∈ compositeDom h ψ,
      Optimization.erealBregmanDiv ψ xStar z ≤ Optimization.erealBregmanDiv ψ xStar (x 1))
    (hθ : Optimization.erealBregmanDiv ψ xStar (x 1) ≤ θ) :
    compositeMirrorAvg (canonicalStepSize σ M_f) 0 N x ∈ compositeDom h ψ ∧
      compositeMirrorAvg (canonicalStepSize σ M_f) 0 N x =
        (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N, x k ∧
      0 ≤ compositeObj f h (compositeMirrorAvg (canonicalStepSize σ M_f) 0 N x) -
          compositeObj f h xStar ∧
      compositeObj f h (compositeMirrorAvg (canonicalStepSize σ M_f) 0 N x) -
          compositeObj f h xStar ≤
        (2 + θ) * M_f / Real.sqrt (2 * σ) * (Real.sqrt (N : ℝ))⁻¹ := by
  set γ := canonicalStepSize σ M_f
  set xbar := compositeMirrorAvg γ 0 N x
  set s : Finset ℕ := Finset.Icc 1 N
  have hM : 0 < M_f := hA.M_pos
  obtain ⟨hγ_pos, hγ_anti⟩ := canonicalStepSize_pos_and_anti hσ hM N
  obtain ⟨hx_mem, hlow, hmain⟩ := theo_main_ineq_mirrorC hN hσ (by norm_num : (-1 : ℝ) ≤ 0) le_rfl
    hψ hψ_diff hψ_sc hA hh_nonneg hrun hγ_pos hγ_anti hxStar hxStar_min hcond
  have hxbar_eq : xbar = (N : ℝ)⁻¹ • ∑ k ∈ s, x k := by
    change compositeMirrorAvg γ 0 N x = (N : ℝ)⁻¹ • ∑ k ∈ s, x k
    rw [compositeMirrorAvg_zero]
    simp [s]
  refine ⟨hx_mem, hxbar_eq, hlow, hmain.trans ?_⟩
  have hsum_one : ∑ k ∈ s, (γ k) ^ (-(0 : ℝ)) = (N : ℝ) := by
    simp only [neg_zero, Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp [s]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have h2σ_pos : 0 < 2 * σ := by positivity
  have hsqrt2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr h2σ_pos
  have hN_mem : N ∈ s := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  have hterm0 : (h (x 1)).toReal / (γ 1) ^ (0 : ℝ) = 0 := by rw [hh1, zero_div]
  have hterm1 : Optimization.erealBregmanDiv ψ xStar (x 1) / (γ N) ^ ((0 : ℝ) + 1) ≤
      θ * (M_f * Real.sqrt (N : ℝ) / Real.sqrt (2 * σ)) := by
    rw [zero_add, Real.rpow_one]
    refine (div_le_div_of_nonneg_right hθ (hγ_pos N hN_mem).le).trans_eq ?_
    rw [canonicalStepSize_def, div_div_eq_mul_div, mul_div_assoc]
  have hterm2 : (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 / (γ k) ^ ((0 : ℝ) - 1) ≤
      (M_f / Real.sqrt (2 * σ)) * (2 * Real.sqrt (N : ℝ)) := by
    have hk_le : ∀ k ∈ s,
        (2 * σ)⁻¹ * (‖df k‖ ^ 2 / (γ k) ^ ((0 : ℝ) - 1)) ≤
          (M_f / Real.sqrt (2 * σ)) * (Real.sqrt (k : ℝ))⁻¹ := fun k hk ↦ by
      have hdf_sq : ‖df k‖ ^ 2 ≤ M_f ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hdf_bound k hk) 2
      rw [zero_sub, Real.rpow_neg_one, div_inv_eq_mul]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hdf_sq (hγ_pos k hk).le) (by positivity)).trans_eq ?_
      rw [canonicalStepSize_def]
      have hM_ne : M_f ≠ 0 := hM.ne'
      have hσ_ne : σ ≠ 0 := hσ.ne'
      have hs_ne' : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
      field_simp
      rw [Real.sq_sqrt h2σ_pos.le]
    calc
      (2 * σ)⁻¹ * ∑ k ∈ s, ‖df k‖ ^ 2 / (γ k) ^ ((0 : ℝ) - 1)
          = ∑ k ∈ s, (2 * σ)⁻¹ * (‖df k‖ ^ 2 / (γ k) ^ ((0 : ℝ) - 1)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ s, (M_f / Real.sqrt (2 * σ)) * (Real.sqrt (k : ℝ))⁻¹ := Finset.sum_le_sum hk_le
      _ = (M_f / Real.sqrt (2 * σ)) * ∑ k ∈ s, (Real.sqrt (k : ℝ))⁻¹ :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ (M_f / Real.sqrt (2 * σ)) * (2 * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_two_mul_sqrt hN) (by positivity)
  rw [hsum_one, hterm0, zero_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
    (inv_nonneg.mpr hN_pos.le)).trans_eq ?_
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := hsqrtN_pos.ne'
  have hs2σ_ne : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
  field_simp
  rw [Real.sq_sqrt hN_pos.le]; ring

/-- Constructive `m = 0` convergence rate when `f` is `M_f`-Lipschitz on an open neighborhood
`U ⊇ effDom h` (`U ⊆ effDom f`) and `(h x1).toReal = 0`. -/
theorem corollary_mirror_m_0_C_of_lipschitzOn_open [FiniteDimensional ℝ E]
    {ψ f h : E → EReal} {U : Set E} {σ M_f θ : ℝ} {N : ℕ} {x1 xStar : E}
    (hN : 1 ≤ N) (hσ : 0 < σ)
    (hψ : IsProperClosedConvex ψ)
    (hψ_diff : ∀ z ∈ subdiffDom ψ,
      z ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun w ↦ (ψ w).toReal) z)
    (hψ_sc : StrongConvexOn (effDom h ∩ effDom ψ) σ (fun z ↦ (ψ z).toReal))
    (hf : IsProperClosedConvex f) (hh : IsProperClosedConvex h)
    (hsub : subdiffDom h ⊆ subdiffDom ψ) (hh_nonneg : ∀ z ∈ effDom h, 0 ≤ (h z).toReal)
    (hh1 : (h x1).toReal = 0)
    (hU_open : IsOpen U) (hh_U : effDom h ⊆ U) (hU_f : U ⊆ effDom f) (hM : 0 < M_f)
    (hlip : ∀ u ∈ U, ∀ v ∈ U, |(f u).toReal - (f v).toReal| ≤ M_f * ‖u - v‖)
    (hx1 : x1 ∈ compositeDom h ψ) (hxStar : xStar ∈ compositeDom h ψ)
    (hxStar_min : IsMinOn (compositeObj f h) (compositeDom h ψ) xStar)
    (hcond : ∀ z ∈ compositeDom h ψ,
      Optimization.erealBregmanDiv ψ xStar z ≤ Optimization.erealBregmanDiv ψ xStar x1)
    (hθ : Optimization.erealBregmanDiv ψ xStar x1 ≤ θ) :
    compositeMirrorAvg (canonicalStepSize σ M_f) 0 N
        (mirrorCDescentRun ψ f h (canonicalStepSize σ M_f) x1) ∈ compositeDom h ψ ∧
      compositeMirrorAvg (canonicalStepSize σ M_f) 0 N
          (mirrorCDescentRun ψ f h (canonicalStepSize σ M_f) x1) =
        (N : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 N,
          mirrorCDescentRun ψ f h (canonicalStepSize σ M_f) x1 k ∧
      0 ≤ compositeObj f h (compositeMirrorAvg (canonicalStepSize σ M_f) 0 N
            (mirrorCDescentRun ψ f h (canonicalStepSize σ M_f) x1)) - compositeObj f h xStar ∧
      compositeObj f h (compositeMirrorAvg (canonicalStepSize σ M_f) 0 N
            (mirrorCDescentRun ψ f h (canonicalStepSize σ M_f) x1)) - compositeObj f h xStar ≤
        (2 + θ) * M_f / Real.sqrt (2 * σ) * (Real.sqrt (N : ℝ))⁻¹ := by
  set x := mirrorCDescentRun ψ f h (canonicalStepSize σ M_f) x1
  have hA : IsCompositeAssumption f h M_f :=
    ⟨hf, hh, hh_U.trans (interior_maximal hU_f hU_open), hM,
      fun u hu v hv ↦ hlip u (hh_U hu) v (hh_U hv)⟩
  have hγ_pos : ∀ k ∈ Finset.Icc 1 N, 0 < canonicalStepSize σ M_f k :=
    fun k hk ↦ canonicalStepSize_pos hσ hM (Finset.mem_Icc.mp hk).1
  have hrun := mirrorCDescentRun_isMirrorCDescentRun (canonicalStepSize σ M_f) N hψ hψ_diff hA
    hsub hσ hψ_sc hγ_pos hx1
  have hdf_bound : ∀ k ∈ Finset.Icc 1 N, ‖chooseErealSubgrad f (x k)‖ ≤ M_f := fun k hk ↦
    norm_le_of_mem_normedSubdiff_lipschitzOn_open hU_open hU_f hM.le hlip
      (hh_U (hrun.2 k hk).1.1) (hrun.2 k hk).2.2.1
  simpa only [x, mirrorCDescentRun_one] using
    corollary_mirror_m_0_C hN hσ hψ hψ_diff (strongConvexOn_compositeDom hh hψ hψ_diff hψ_sc) hA
      hh_nonneg (by simpa only [x, mirrorCDescentRun_one] using hh1) hrun hdf_bound hxStar
      hxStar_min (by simpa only [x, mirrorCDescentRun_one] using hcond)
      (by simpa only [x, mirrorCDescentRun_one] using hθ)

end ConvergenceCorollaries

/-! ### Counterexamples to Unamended Corollaries and Euclidean Benchmark Witness -/

section CounterexamplesAndWitness

private lemma isProperClosedConvex_ite_of_convexOn {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ}
    (hΩ_closed : IsClosed Ω) (hΩ_ne : Ω.Nonempty) (hu_cont : Continuous u)
    (hu_conv : ConvexOn ℝ Ω u) :
    IsProperClosedConvex (fun x ↦ if x ∈ Ω then ((u x : ℝ) : EReal) else ⊤) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  refine ⟨TauCeti.ite_ne_bot, ⟨x₀, by simp [hx₀]⟩, ?_,
    TauCeti.convexOn_iff_convex_epigraph_ite.mp hu_conv⟩
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | bot =>
    convert isClosed_empty
    ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
    split_ifs <;> simp
  | top =>
    convert isClosed_univ
    ext x; simp
  | coe r =>
    have hpre : (fun x ↦ if x ∈ Ω then ((u x : ℝ) : EReal) else ⊤) ⁻¹' Set.Iic (r : EReal) =
        Ω ∩ u ⁻¹' Set.Iic r := by
      ext x; by_cases hx : x ∈ Ω <;> simp [hx]
    rw [hpre]
    exact hΩ_closed.inter (isClosed_Iic.preimage hu_cont)

private lemma isProperClosedConvex_coe {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu_cont : Continuous u) (hu_conv : ConvexOn ℝ Set.univ u) :
    IsProperClosedConvex (fun x ↦ ((u x : ℝ) : EReal)) := by
  simpa using isProperClosedConvex_ite_of_convexOn (Ω := Set.univ) isClosed_univ ⟨0, trivial⟩
    hu_cont hu_conv

private lemma convexOn_univ_linear_add_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ : StrongDual ℝ E) (c : ℝ) : ConvexOn ℝ Set.univ (fun x ↦ ℓ x + c) :=
  ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    simp only [map_add, map_smul, smul_eq_mul]
    linarith [show (a + b) * c = c by rw [hab, one_mul]]⟩

/-- Extended-real Euclidean prox-function `ψ(x) = ((1 / 2 * ‖x‖ ^ 2 : ℝ) : EReal)` on
`EuclideanSpace ℝ (Fin n)` (`σ = 1`). -/
noncomputable def erealHalfNormSq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)

theorem erealHalfNormSq_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    erealHalfNormSq n x = (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =]
theorem toReal_erealHalfNormSq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (erealHalfNormSq n x).toReal = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

@[simp, grind =]
theorem effDom_erealHalfNormSq (n : ℕ) : effDom (erealHalfNormSq n) = Set.univ := by
  ext x
  simp only [mem_effDom_iff, erealHalfNormSq_def, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, and_self, Set.mem_univ]

private lemma isProperClosedConvex_erealHalfNormSq (n : ℕ) :
    IsProperClosedConvex (erealHalfNormSq n) := by
  refine isProperClosedConvex_coe ((continuous_const.mul (continuous_norm.pow 2))) ?_
  have hsc := Optimization.strongConvexOn_half_norm_sq (H := EuclideanSpace ℝ (Fin n)) convex_univ
  exact ⟨convex_univ, fun x hx y hy a b ha hb hab ↦
    (hsc.2 hx hy ha hb hab).trans (sub_le_self _ (by positivity))⟩

private lemma hψ_diff_erealHalfNormSq (n : ℕ) :
    ∀ z ∈ subdiffDom (erealHalfNormSq n),
      z ∈ interior (effDom (erealHalfNormSq n)) ∧
        DifferentiableAt ℝ (fun w ↦ (erealHalfNormSq n w).toReal) z := fun z _ ↦ by
  rw [effDom_erealHalfNormSq, interior_univ]
  exact ⟨trivial, (hasFDerivAt_half_norm_sq z).differentiableAt⟩

@[simp]
private lemma subdiffDom_erealHalfNormSq (n : ℕ) :
    subdiffDom (erealHalfNormSq n) = Set.univ := by
  rw [subdiffDom_eq_interior_effDom (isProperClosedConvex_erealHalfNormSq n)
    (hψ_diff_erealHalfNormSq n), effDom_erealHalfNormSq, interior_univ]

@[simp]
private lemma erealBregmanDiv_erealHalfNormSq (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    Optimization.erealBregmanDiv (erealHalfNormSq n) x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [Optimization.erealBregmanDiv_def]; exact bregmanDivergence_half_norm_sq x y

private def triDom : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| ≤ x 1 ∧ x 1 ≤ 1}

private noncomputable def triPt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

@[simp]
private lemma triPt_zero (a b : ℝ) : (triPt a b) 0 = a := rfl

@[simp]
private lemma triPt_one (a b : ℝ) : (triPt a b) 1 = b := rfl

private noncomputable def triInd : EuclideanSpace ℝ (Fin 2) → EReal := by
  classical exact fun x ↦ if x ∈ triDom then 0 else ⊤

private noncomputable def triGradNeg (C : ℝ) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (-2 * C) • EuclideanSpace.proj 0 + (-C) • EuclideanSpace.proj 1

private noncomputable def triGradPos (C : ℝ) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (2 * C) • EuclideanSpace.proj 0 + (-C) • EuclideanSpace.proj 1

private noncomputable def triObjReal (C : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (x 1) (max (triGradNeg C x + (1 - C)) (triGradPos C x + (1 - C)))

private noncomputable def triObj (C : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((triObjReal C x : ℝ) : EReal)

private lemma triObjReal_eq_on_triDom {C : ℝ} (hC : 1 ≤ C) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ triDom) : triObjReal C x = x 1 := by
  obtain ⟨habs, hx1⟩ := hx
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have hneg : triGradNeg C x + (1 - C) ≤ x 1 := by
    simp only [triGradNeg, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    nlinarith
  have hpos : triGradPos C x + (1 - C) ≤ x 1 := by
    simp only [triGradPos, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    nlinarith
  exact max_eq_left (max_le hneg hpos)

private noncomputable def triIter (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if Even k then triPt 1 1 else triPt (-1) 1

private noncomputable def triSubgrad (C : ℝ) (k : ℕ) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  if Even k then triGradPos C else triGradNeg C

private lemma triIter_mem_triDom (k : ℕ) : triIter k ∈ triDom := by
  unfold triIter; split_ifs <;> simp [triDom]

private lemma triInd_toReal (z : EuclideanSpace ℝ (Fin 2)) : (triInd z).toReal = 0 := by
  classical
  by_cases hz : z ∈ triDom <;> simp [triInd, hz]

private lemma triSubgrad_mem_normedSubdiff {C : ℝ} (hC : 1 ≤ C) (k : ℕ) :
    triSubgrad C k ∈ normedSubdiff (triObj C) (triIter k) := by
  have hne : ∀ x, triObj C x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  rw [mem_normedSubdiff_iff_toReal hne (EReal.coe_ne_top _)]
  intro y _
  simp only [triObj, EReal.toReal_coe]
  by_cases hev : Even k
  · have hxk : triIter k = triPt 1 1 := ite_eq_left hev
    have hdfk : triSubgrad C k = triGradPos C := ite_eq_left hev
    have hpPos : triPt 1 1 ∈ triDom := by simp [triDom]
    rw [hxk, hdfk, triObjReal_eq_on_triDom hC hpPos]
    have hle : triGradPos C y + (1 - C) ≤ triObjReal C y :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hval : (triPt 1 1) 1 + (triGradPos C) (y - triPt 1 1) =
        triGradPos C y + (1 - C) := by
      simp [triGradPos, map_sub]; ring
    linarith
  · have hxk : triIter k = triPt (-1) 1 := ite_eq_right hev
    have hdfk : triSubgrad C k = triGradNeg C := ite_eq_right hev
    have hpNeg : triPt (-1) 1 ∈ triDom := by simp [triDom]
    rw [hxk, hdfk, triObjReal_eq_on_triDom hC hpNeg]
    have hle : triGradNeg C y + (1 - C) ≤ triObjReal C y :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hval : (triPt (-1) 1) 1 + (triGradNeg C) (y - triPt (-1) 1) =
        triGradNeg C y + (1 - C) := by
      simp [triGradNeg, map_sub]; ring
    linarith

private lemma isMinOn_compositeStepObj_triIter {C γk : ℝ} (hγCk : 1 ≤ γk * C) (k : ℕ) :
    IsMinOn (compositeStepObj (erealHalfNormSq 2) triInd γk (triSubgrad C k) (triIter k))
      triDom (triIter (k + 1)) := by
  intro z hz
  change compositeStepObj (erealHalfNormSq 2) triInd γk (triSubgrad C k) (triIter k)
      (triIter (k + 1)) ≤
    compositeStepObj (erealHalfNormSq 2) triInd γk (triSubgrad C k) (triIter k) z
  obtain ⟨hza, hz1⟩ := hz
  obtain ⟨hz_lo, hz_hi⟩ := abs_le.mp hza
  have hz0_lo : -1 ≤ z 0 := by linarith
  have hz0_hi : z 0 ≤ 1 := by linarith
  simp only [compositeStepObj_def, triInd_toReal, mul_zero, add_zero,
    erealBregmanDiv_erealHalfNormSq]
  by_cases hev : Even k
  · have hxk : triIter k = triPt 1 1 := ite_eq_left hev
    have hxk1 : triIter (k + 1) = triPt (-1) 1 :=
      ite_eq_right (by simpa [Nat.even_add_one] using hev)
    have hdfk : triSubgrad C k = triGradPos C := ite_eq_left hev
    rw [hxk, hxk1, hdfk, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, triGradPos, add_apply, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, triPt_zero, triPt_one]
    nlinarith [sq_nonneg (z 1 - 1), mul_nonneg (by linarith : 0 ≤ z 0 + 1)
      (by linarith : 0 ≤ 3 - z 0)]
  · have hxk : triIter k = triPt (-1) 1 := ite_eq_right hev
    have hxk1 : triIter (k + 1) = triPt 1 1 :=
      ite_eq_left (Nat.even_add_one.mpr hev)
    have hdfk : triSubgrad C k = triGradNeg C := ite_eq_right hev
    rw [hxk, hxk1, hdfk, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, triGradNeg, add_apply, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, triPt_zero, triPt_one]
    nlinarith [sq_nonneg (z 1 - 1), mul_nonneg (by linarith : 0 ≤ 1 - z 0)
      (by linarith : 0 ≤ z 0 + 3)]

private lemma triCounterexample_run {C : ℝ} (hC : 1 ≤ C) {N : ℕ} (hN : 1 ≤ N)
    (hγC : ∀ k ∈ Finset.Icc 1 N, 1 ≤ canonicalStepSize 1 1 k * C) :
    IsCompositeAssumption (triObj C) triInd 1 ∧
      subdiffDom triInd ⊆ subdiffDom (erealHalfNormSq 2) ∧
      (∀ z ∈ effDom triInd, 0 ≤ (triInd z).toReal) ∧ (triInd (triIter 1)).toReal = 0 ∧
      IsMirrorCDescentRun (erealHalfNormSq 2) (triObj C) triInd (canonicalStepSize 1 1)
        (triSubgrad C) triIter N ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ compositeDom triInd (erealHalfNormSq 2) ∧
      IsMinOn (compositeObj (triObj C) triInd) (compositeDom triInd (erealHalfNormSq 2)) 0 ∧
      (∀ z ∈ compositeDom triInd (erealHalfNormSq 2),
        Optimization.erealBregmanDiv (erealHalfNormSq 2) 0 z ≤
          Optimization.erealBregmanDiv (erealHalfNormSq 2) 0 (triIter 1)) ∧
      Optimization.erealBregmanDiv (erealHalfNormSq 2) 0 (triIter 1) ≤ 1 ∧
      ∀ m : ℝ, compositeObj (triObj C) triInd
          (compositeMirrorAvg (canonicalStepSize 1 1) m N triIter) -
          compositeObj (triObj C) triInd 0 = 1 := by
  classical
  have htri_closed : IsClosed triDom := by
    have heq : triDom = {z : EuclideanSpace ℝ (Fin 2) | |z 0| ≤ z 1} ∩
        {z : EuclideanSpace ℝ (Fin 2) | z 1 ≤ 1} := rfl
    rw [heq]
    exact (isClosed_le (continuous_abs.comp (EuclideanSpace.proj 0).continuous)
      (EuclideanSpace.proj 1).continuous).inter
      (isClosed_le (EuclideanSpace.proj 1).continuous continuous_const)
  have htri_conv : Convex ℝ triDom := fun u hu v hv a b ha hb hab ↦ by
    obtain ⟨hua, hu1⟩ := hu; obtain ⟨hva, hv1⟩ := hv
    obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hua; obtain ⟨hv_lo, hv_hi⟩ := abs_le.mp hva
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> nlinarith
  have h0_tri : (0 : EuclideanSpace ℝ (Fin 2)) ∈ triDom := by simp [triDom]
  have hh_pcc : IsProperClosedConvex triInd := by
    rw [show triInd = _ from rfl]
    exact isProperClosedConvex_ite_of_convexOn htri_closed ⟨0, h0_tri⟩ continuous_const
      (convexOn_const 0 htri_conv)
  have hf_pcc : IsProperClosedConvex (triObj C) := by
    have hcont : Continuous (triObjReal C) :=
      (EuclideanSpace.proj 1).continuous.max
        (((triGradNeg C).continuous.add continuous_const).max
          ((triGradPos C).continuous.add continuous_const))
    have hconv : ConvexOn ℝ Set.univ (triObjReal C) :=
      (convexOn_univ_linear_add_const (EuclideanSpace.proj 1) 0 |>.congr fun z _ ↦ by simp).sup
        ((convexOn_univ_linear_add_const (triGradNeg C) (1 - C)).sup
          (convexOn_univ_linear_add_const (triGradPos C) (1 - C)))
    exact isProperClosedConvex_coe hcont hconv
  have heff_h : effDom triInd = triDom := by
    ext z; by_cases hz : z ∈ triDom <;> simp [triInd, hz]
  have hQ_eq : compositeDom triInd (erealHalfNormSq 2) = triDom := by
    rw [compositeDom_def, heff_h, subdiffDom_erealHalfNormSq, Set.inter_univ]
  have hA : IsCompositeAssumption (triObj C) triInd 1 := by
    refine ⟨hf_pcc, hh_pcc, ?_, zero_lt_one, fun u hu v hv ↦ ?_⟩
    · have heff_f : effDom (triObj C) = Set.univ := by ext z; simp [triObj]
      rw [heff_f, interior_univ]; exact Set.subset_univ _
    · rw [heff_h] at hu hv
      simp only [triObj, EReal.toReal_coe, triObjReal_eq_on_triDom hC hu,
        triObjReal_eq_on_triDom hC hv, one_mul]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 1
  have hx1_eq : triIter 1 = triPt (-1) 1 := by simp [triIter]
  have hrun : IsMirrorCDescentRun (erealHalfNormSq 2) (triObj C) triInd (canonicalStepSize 1 1)
      (triSubgrad C) triIter N :=
    ⟨hQ_eq.symm ▸ triIter_mem_triDom 1, fun k hk ↦
      ⟨hQ_eq.symm ▸ triIter_mem_triDom k, hQ_eq.symm ▸ triIter_mem_triDom (k + 1),
        triSubgrad_mem_normedSubdiff hC k,
        hQ_eq.symm ▸ isMinOn_compositeStepObj_triIter (hγC k hk) k⟩⟩
  have hmin0 : IsMinOn (compositeObj (triObj C) triInd)
      (compositeDom triInd (erealHalfNormSq 2)) 0 := by
    rw [hQ_eq]; intro z hz
    change compositeObj (triObj C) triInd 0 ≤ compositeObj (triObj C) triInd z
    simp only [compositeObj_apply, triObj, EReal.toReal_coe, triInd_toReal, add_zero]
    rw [triObjReal_eq_on_triDom hC hz, triObjReal_eq_on_triDom hC h0_tri, PiLp.zero_apply]
    exact (abs_nonneg _).trans hz.1
  have hV_x1 : Optimization.erealBregmanDiv (erealHalfNormSq 2) 0 (triIter 1) = 1 := by
    rw [hx1_eq, erealBregmanDiv_erealHalfNormSq, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp; norm_num
  have hcond : ∀ z ∈ compositeDom triInd (erealHalfNormSq 2),
      Optimization.erealBregmanDiv (erealHalfNormSq 2) 0 z ≤
        Optimization.erealBregmanDiv (erealHalfNormSq 2) 0 (triIter 1) := by
    rw [hQ_eq, hV_x1]; intro z ⟨hza, hz1⟩
    obtain ⟨hz_lo, hz_hi⟩ := abs_le.mp hza
    rw [erealBregmanDiv_erealHalfNormSq, zero_sub, norm_neg, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0_sq : (z 0) ^ 2 ≤ 1 := by nlinarith
    have h1_sq : (z 1) ^ 2 ≤ 1 := by nlinarith
    linarith
  refine ⟨hA, by rw [subdiffDom_erealHalfNormSq]; exact Set.subset_univ _,
    fun z _ ↦ by rw [triInd_toReal], triInd_toReal _, hrun, by rw [hQ_eq]; exact h0_tri, hmin0,
    hcond, hV_x1.le, fun m ↦ ?_⟩
  set s := Finset.Icc 1 N
  set w : ℕ → ℝ := fun k ↦ (canonicalStepSize 1 1 k) ^ (-m)
  have hw_pos : ∀ k ∈ s, 0 < w k := fun k hk ↦
    Real.rpow_pos_of_pos (canonicalStepSize_pos zero_lt_one zero_lt_one (Finset.mem_Icc.mp hk).1) _
  have hsum_pos : 0 < ∑ k ∈ s, w k := Finset.sum_pos hw_pos ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have havg_tri : compositeMirrorAvg (canonicalStepSize 1 1) m N triIter ∈ triDom :=
    compositeMirrorAvg_mem htri_conv m hN
      (fun k hk ↦ canonicalStepSize_pos zero_lt_one zero_lt_one (Finset.mem_Icc.mp hk).1)
      (fun k _ ↦ triIter_mem_triDom k)
  have havg_c1 : (compositeMirrorAvg (canonicalStepSize 1 1) m N triIter) 1 = 1 := by
    have hsum_c1 : (∑ k ∈ s, w k • triIter k) 1 = ∑ k ∈ s, w k * (triIter k) 1 := by simp
    have hkx1 : ∀ k ∈ s, w k * (triIter k) 1 = w k := fun k _ ↦ by
      have hx1k : (triIter k) 1 = 1 := by unfold triIter; split_ifs <;> simp
      rw [hx1k, mul_one]
    rw [compositeMirrorAvg_def, weightedAvg_def, PiLp.smul_apply, smul_eq_mul, hsum_c1,
      Finset.sum_congr rfl hkx1, inv_mul_cancel₀ hsum_pos.ne']
  simp only [compositeObj_apply, triObj, EReal.toReal_coe, triInd_toReal, add_zero]
  rw [triObjReal_eq_on_triDom hC havg_tri, triObjReal_eq_on_triDom hC h0_tri, havg_c1,
    PiLp.zero_apply, sub_zero]

private lemma one_le_canonicalStepSize_mul_of_sqrt {N : ℕ} {C : ℝ} (hC : Real.sqrt (N : ℝ) = C) :
    ∀ k ∈ Finset.Icc 1 N, 1 ≤ canonicalStepSize 1 1 k * C := fun k hk ↦ by
  have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
  have hsk : Real.sqrt (k : ℝ) ≤ C := hC ▸ Real.sqrt_le_sqrt hk_le
  have hsk_pos : 0 < Real.sqrt (k : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1)
  have hs2 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [canonicalStepSize_def, one_mul, mul_one, div_mul_eq_mul_div, le_div_iff₀ hsk_pos]
  nlinarith

/-- **Counterexample to the unamended `m = 0` composite rate** at `N = 9` on
`EuclideanSpace ℝ (Fin 2)`: all standing and local assumptions hold with `σ = 1`, `M_f = 1`,
`θ = 1`, and `(h (x 1)).toReal = 0`, yet `(2 + θ) * M_f / √(2σ) * (√N)⁻¹ = 1 / √2 < 1 =
F(xbar) - F(xStar)` because boundary subgradients of `f` exceed `M_f`. -/
theorem corollary_mirror_m_0_C_unamended_counterexample :
    ∃ (ψ f h : EuclideanSpace ℝ (Fin 2) → EReal)
      (df : ℕ → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 2)),
      IsProperClosedConvex ψ ∧
      (∀ z ∈ subdiffDom ψ,
        z ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun w ↦ (ψ w).toReal) z) ∧
      StrongConvexOn (compositeDom h ψ) 1 (fun z ↦ (ψ z).toReal) ∧
      IsCompositeAssumption f h 1 ∧ subdiffDom h ⊆ subdiffDom ψ ∧
      (∀ z ∈ effDom h, 0 ≤ (h z).toReal) ∧ (h (x 1)).toReal = 0 ∧
      IsMirrorCDescentRun ψ f h (canonicalStepSize 1 1) df x 9 ∧
      xStar ∈ compositeDom h ψ ∧ IsMinOn (compositeObj f h) (compositeDom h ψ) xStar ∧
      (∀ z ∈ compositeDom h ψ,
        Optimization.erealBregmanDiv ψ xStar z ≤ Optimization.erealBregmanDiv ψ xStar (x 1)) ∧
      Optimization.erealBregmanDiv ψ xStar (x 1) ≤ 1 ∧
      (2 + (1 : ℝ)) * 1 / Real.sqrt (2 * 1) * (Real.sqrt (9 : ℝ))⁻¹ <
        compositeObj f h (compositeMirrorAvg (canonicalStepSize 1 1) 0 9 x) -
          compositeObj f h xStar := by
  have hs9 : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨hA, hsub, hh_nn, hh1, hrun, hxStar, hmin, hcond, hθ, hval⟩ :=
    triCounterexample_run (by norm_num : (1 : ℝ) ≤ 3) (by omega : 1 ≤ 9)
      (one_le_canonicalStepSize_mul_of_sqrt hs9)
  have hψ := isProperClosedConvex_erealHalfNormSq 2
  have hψ_diff := hψ_diff_erealHalfNormSq 2
  refine ⟨_, _, _, _, _, 0, hψ, hψ_diff,
    Optimization.strongConvexOn_half_norm_sq (convex_compositeDom hA.hh hψ hψ_diff),
    hA, hsub, hh_nn, hh1, hrun, hxStar, hmin, hcond, hθ, ?_⟩
  rw [hval 0, hs9, show (2 : ℝ) * 1 = 2 by ring,
    show (2 + (1 : ℝ)) * 1 / Real.sqrt 2 * 3⁻¹ = (Real.sqrt 2)⁻¹ by ring]
  exact inv_lt_one_of_one_lt₀ (by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two)

/-- **Counterexample to the unamended `m = -1` composite rate** at `N = 100` on
`EuclideanSpace ℝ (Fin 2)`: all standing and local assumptions hold with `σ = 1`, `M_f = 1`,
`θ = 1`, and `(h (x 1)).toReal = 0`, yet `M_f / √σ * (√(2σ)/M_f * h(x 1) + θ + 1 + log N) *
(√N)⁻¹ < F(xtilde) - F(xStar)` because boundary subgradients of `f` exceed `M_f`. -/
theorem corollary_mirror_m_minus1_C_unamended_counterexample :
    ∃ (ψ f h : EuclideanSpace ℝ (Fin 2) → EReal)
      (df : ℕ → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 2)),
      IsProperClosedConvex ψ ∧
      (∀ z ∈ subdiffDom ψ,
        z ∈ interior (effDom ψ) ∧ DifferentiableAt ℝ (fun w ↦ (ψ w).toReal) z) ∧
      StrongConvexOn (compositeDom h ψ) 1 (fun z ↦ (ψ z).toReal) ∧
      IsCompositeAssumption f h 1 ∧ subdiffDom h ⊆ subdiffDom ψ ∧
      (∀ z ∈ effDom h, 0 ≤ (h z).toReal) ∧
      IsMirrorCDescentRun ψ f h (canonicalStepSize 1 1) df x 100 ∧
      xStar ∈ compositeDom h ψ ∧ IsMinOn (compositeObj f h) (compositeDom h ψ) xStar ∧
      (∀ z ∈ compositeDom h ψ,
        Optimization.erealBregmanDiv ψ xStar z ≤ Optimization.erealBregmanDiv ψ xStar (x 1)) ∧
      Optimization.erealBregmanDiv ψ xStar (x 1) ≤ 1 ∧
      (1 : ℝ) / Real.sqrt 1 *
          (Real.sqrt (2 * 1) / 1 * (h (x 1)).toReal + 1 + 1 + Real.log (100 : ℝ)) *
          (Real.sqrt (100 : ℝ))⁻¹ <
        compositeObj f h (compositeMirrorAvg (canonicalStepSize 1 1) (-1) 100 x) -
          compositeObj f h xStar := by
  have hs100 : Real.sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨hA, hsub, hh_nn, hh1, hrun, hxStar, hmin, hcond, hθ, hval⟩ :=
    triCounterexample_run (by norm_num : (1 : ℝ) ≤ 10) (by omega : 1 ≤ 100)
      (one_le_canonicalStepSize_mul_of_sqrt hs100)
  have hψ := isProperClosedConvex_erealHalfNormSq 2
  have hψ_diff := hψ_diff_erealHalfNormSq 2
  refine ⟨_, _, _, _, _, 0, hψ, hψ_diff,
    Optimization.strongConvexOn_half_norm_sq (convex_compositeDom hA.hh hψ hψ_diff),
    hA, hsub, hh_nn, hrun, hxStar, hmin, hcond, hθ, ?_⟩
  rw [hval (-1), hh1]
  have hlog100 : Real.log (100 : ℝ) < 7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : (2 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ zero_le_two hexp1 7
    rw [← Real.exp_nat_mul, mul_one] at hpow
    push_cast at hpow
    linarith [show (100 : ℝ) < 2 ^ 7 by norm_num]
  rw [Real.sqrt_one, hs100]
  linarith

/-- Non-indicator nonsmooth composite regularizer on `EuclideanSpace ℝ (Fin n)` (`[NeZero n]`):
`hingeBallReg n x = max 0 (-x 0)` on `Metric.closedBall 0 1` and `⊤` outside. -/
noncomputable def hingeBallReg (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : EReal := by
  classical exact if x ∈ Metric.closedBall 0 1 then ((max (0 : ℝ) (-x 0) : ℝ) : EReal) else ⊤

theorem hingeBallReg_def (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    hingeBallReg n x =
      @ite EReal (x ∈ Metric.closedBall 0 1) (Classical.propDecidable _)
        ((max (0 : ℝ) (-x 0) : ℝ) : EReal) ⊤ := rfl

/-- **Arbitrary-dimensional Euclidean non-vacuity witness** (`EuclideanSpace ℝ (Fin n)`,
`[NeZero n]`, `1 ≤ N`) simultaneously instantiating
`corollary_mirror_m_minus1_C_of_lipschitzOn_open`
and `corollary_mirror_m_0_C_of_lipschitzOn_open` on nonsmooth `f(x) = ‖x‖`, non-indicator
nonsmooth `h = hingeBallReg n`, `ψ = erealHalfNormSq n`, `x1 = EuclideanSpace.single 0 1 ≠ 0`,
and `xStar = 0`. -/
theorem compositeHingeBall_witness (n : ℕ) [NeZero n] {N : ℕ} (hN : 1 ≤ N) :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)) ≠ 0 ∧
      (hingeBallReg n (-EuclideanSpace.single 0 1)).toReal = 1 ∧
      (hingeBallReg n (EuclideanSpace.single 0 1)).toReal = 0 ∧
      IsCompositeAssumption (fun x : EuclideanSpace ℝ (Fin n) ↦ ((‖x‖ : ℝ) : EReal))
        (hingeBallReg n) 1 ∧
      compositeObj (fun x ↦ ((‖x‖ : ℝ) : EReal)) (hingeBallReg n)
          (compositeMirrorAvg (canonicalStepSize 1 1) (-1) N
            (mirrorCDescentRun (erealHalfNormSq n) (fun x ↦ ((‖x‖ : ℝ) : EReal))
              (hingeBallReg n) (canonicalStepSize 1 1) (EuclideanSpace.single 0 1))) ≤
        (3 / 2 + Real.log (N : ℝ)) * (Real.sqrt (N : ℝ))⁻¹ ∧
      compositeObj (fun x ↦ ((‖x‖ : ℝ) : EReal)) (hingeBallReg n)
          (compositeMirrorAvg (canonicalStepSize 1 1) 0 N
            (mirrorCDescentRun (erealHalfNormSq n) (fun x ↦ ((‖x‖ : ℝ) : EReal))
              (hingeBallReg n) (canonicalStepSize 1 1) (EuclideanSpace.single 0 1))) ≤
        (5 / 2 : ℝ) / Real.sqrt 2 * (Real.sqrt (N : ℝ))⁻¹ := by
  classical
  set ψ := erealHalfNormSq n
  set f : EuclideanSpace ℝ (Fin n) → EReal := fun x ↦ ((‖x‖ : ℝ) : EReal)
  set h := hingeBallReg n
  set x1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have hx1_norm : ‖x1‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have hx1_c0 : x1 0 = 1 := by simp [x1]
  have hx1_ne : x1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx1_norm; norm_num at hx1_norm
  have hx1_ball : x1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [Metric.mem_closedBall, hx1_norm]
  have hnx1_ball : -x1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [Metric.mem_closedBall, hx1_norm]
  have hh_nx1 : (h (-x1)).toReal = 1 := by
    dsimp only [h]
    rw [hingeBallReg_def, ite_eq_left hnx1_ball, EReal.toReal_coe, PiLp.neg_apply, hx1_c0, neg_neg]
    norm_num
  have hh_x1 : (h x1).toReal = 0 := by
    dsimp only [h]; rw [hingeBallReg_def, ite_eq_left hx1_ball, EReal.toReal_coe, hx1_c0]; norm_num
  have hf_pcc : IsProperClosedConvex f :=
    isProperClosedConvex_coe continuous_norm
      ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ by
        calc
          ‖a • u + b • v‖ ≤ ‖a • u‖ + ‖b • v‖ := norm_add_le _ _
          _ = a * ‖u‖ + b * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]⟩
  have hh_pcc : IsProperClosedConvex h := by
    have hconv : ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun z ↦ max (0 : ℝ) (-z 0)) :=
      ((convexOn_const 0 convex_univ).sup
        (convexOn_univ_linear_add_const (-EuclideanSpace.proj 0) 0 |>.congr
          fun z _ ↦ by simp)).subset (Set.subset_univ _) (convex_closedBall 0 1)
    dsimp only [h]
    rw [show hingeBallReg n = _ from funext (hingeBallReg_def n)]
    exact isProperClosedConvex_ite_of_convexOn Metric.isClosed_closedBall
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      (continuous_const.max (EuclideanSpace.proj 0).continuous.neg) hconv
  have heff_f : effDom f = Set.univ := by
    ext z
    simp only [f, mem_effDom_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true,
      and_self, Set.mem_univ]
  have heff_h : effDom h = Metric.closedBall 0 1 := by
    ext z; by_cases hz : z ∈ Metric.closedBall 0 1 <;> simp [h, hingeBallReg_def, hz]
  have hQ_eq : compositeDom h ψ = Metric.closedBall 0 1 := by
    rw [compositeDom_def, heff_h, subdiffDom_erealHalfNormSq, Set.inter_univ]
  have hlip : ∀ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))), ∀ v ∈ Set.univ,
      |(f u).toReal - (f v).toReal| ≤ 1 * ‖u - v‖ := fun u _ v _ ↦ by
    simpa [f] using abs_norm_sub_norm_le u v
  have hA : IsCompositeAssumption f h 1 :=
    ⟨hf_pcc, hh_pcc, by rw [heff_f, interior_univ]; exact Set.subset_univ _, zero_lt_one,
      fun u _ v _ ↦ hlip u trivial v trivial⟩
  have hh_nn : ∀ z ∈ effDom h, 0 ≤ (h z).toReal := fun z hz ↦ by
    rw [heff_h] at hz; simp [h, hingeBallReg_def, hz]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ compositeDom h ψ := by
    rw [hQ_eq]; exact Metric.mem_closedBall_self zero_le_one
  have hx1_mem : x1 ∈ compositeDom h ψ := by rwa [hQ_eq]
  have hF0 : compositeObj f h 0 = 0 := by
    simp [compositeObj_apply, f, h, hingeBallReg_def, zero_le_one]
  have hmin0 : IsMinOn (compositeObj f h) (compositeDom h ψ) 0 := fun z hz ↦ by
    change compositeObj f h 0 ≤ compositeObj f h z
    rw [hF0, compositeObj_apply]
    have hf_nn : 0 ≤ (f z).toReal := by simp [f]
    exact add_nonneg hf_nn (hh_nn z hz.1)
  have hV_x1 : Optimization.erealBregmanDiv ψ 0 x1 = 1 / 2 := by
    rw [erealBregmanDiv_erealHalfNormSq, zero_sub, norm_neg, hx1_norm]; norm_num
  have hcond : ∀ z ∈ compositeDom h ψ,
      Optimization.erealBregmanDiv ψ 0 z ≤ Optimization.erealBregmanDiv ψ 0 x1 := fun z hz ↦ by
    rw [hQ_eq, Metric.mem_closedBall, dist_zero_right] at hz
    rw [hV_x1, erealBregmanDiv_erealHalfNormSq, zero_sub, norm_neg]
    nlinarith [norm_nonneg z]
  have hψ := isProperClosedConvex_erealHalfNormSq n
  have hψ_diff := hψ_diff_erealHalfNormSq n
  have hψ_sc : StrongConvexOn (effDom h ∩ effDom ψ) 1 (fun z ↦ (ψ z).toReal) :=
    Optimization.strongConvexOn_half_norm_sq (hh_pcc.convex_effDom.inter hψ.convex_effDom)
  have hsub : subdiffDom h ⊆ subdiffDom ψ := by
    rw [subdiffDom_erealHalfNormSq]; exact Set.subset_univ _
  have hm1 := (corollary_mirror_m_minus1_C_of_lipschitzOn_open hN zero_lt_one hψ hψ_diff hψ_sc
    hf_pcc hh_pcc hsub hh_nn isOpen_univ (Set.subset_univ _) (heff_f ▸ Set.Subset.rfl) zero_lt_one
    hlip hx1_mem h0_mem hmin0 hV_x1.le).2.2.2
  have hm0 := (corollary_mirror_m_0_C_of_lipschitzOn_open hN zero_lt_one hψ hψ_diff hψ_sc
    hf_pcc hh_pcc hsub hh_nn hh_x1 isOpen_univ (Set.subset_univ _) (heff_f ▸ Set.Subset.rfl)
    zero_lt_one hlip hx1_mem h0_mem hmin0 hcond hV_x1.le).2.2.2
  rw [hF0, sub_zero, hh_x1] at hm1
  rw [hF0, sub_zero] at hm0
  refine ⟨hx1_ne, hh_nx1, hh_x1, hA, hm1.trans_eq ?_, hm0.trans_eq ?_⟩
  · rw [Real.sqrt_one]; ring
  · rw [show (2 : ℝ) * 1 = 2 by ring]; ring

end CounterexamplesAndWitness

end Papers.arxiv_2401_04754
