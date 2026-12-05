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

public import Papers.arxiv_2401_04754.FunctionalConstraintsCore

import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Convex.Strong

/-!
# Functionally Constrained Mirror Descent: Complexity Corollaries and Convergence Rates

This module formalizes the iteration-complexity corollaries (`m ≥ 1` and `m = 0`) and the `m = -1`
sub-optimal convergence rate bounds (sum form, initial-prefix `O(log(N) / √|I|)` form, and
unconditional general-`I` worst-case closed form) for functionally constrained mirror descent in
standard Lean axioms for `arXiv:2401.04754` ("Optimal Convergence Rate for Mirror Descent
Methods with special Time-Varying Step Sizes Rules"). Companion genuine-carrier counterexamples live
in `Papers.arxiv_2401_04754.FunctionalConstraintsRatesExamples`.

## Main declarations

- Complexity corollaries for functionally constrained mirror descent:
  `corollary_alg3_m_ge_one`, `corollary_alg3_m_ge_one_ceil`,
  `corollary_alg3_m_zero`, `corollary_alg3_m_zero_ceil`.
- Sub-optimal `m = -1` convergence rate bounds:
  `remark_alg3_m_neg_one`, `sum_inv_sqrt_ge_of_eq_Icc`, `remark_alg3_m_neg_one_prefix`,
  `remark_alg3_m_neg_one_worst_case`.

## Source correspondence

- `mainFullpaper.tex`:
  - `\label{steps_rulse_alg3}`, `\label{iter_bound_alg3}` (`m ≥ 1` complexity corollary):
    `corollary_alg3_m_ge_one`, `corollary_alg3_m_ge_one_ceil`.
  - `\label{steps_rulse_alg3}` (`m = 0` complexity corollary):
    `corollary_alg3_m_zero`, `corollary_alg3_m_zero_ceil`.
  - `\label{steps_rulse_alg3}` (`m = -1` sub-optimal convergence rate remark):
    `remark_alg3_m_neg_one`, `sum_inv_sqrt_ge_of_eq_Icc`, `remark_alg3_m_neg_one_prefix`,
    `remark_alg3_m_neg_one_worst_case`.

## Formalization Notes

See `README.md#formalization-notes` and
`Papers.arxiv_2401_04754.FunctionalConstraintsRatesExamples` for the companion counterexamples:
- In `\label{iter_bound_alg3}` (`m ≥ 1`), lower-bounding `∑_{k=1}^N (√k)^m` requires the integral
  factor `2 / (m + 2)` rather than `N * (√N)^m`, introducing the factor `(m + 2)^2 / 4` in the
  iteration complexity (`corollary_alg3_m_ge_one`, `corollary_alg3_m_ge_one_ceil`); both the
  repaired `m ≥ 1` corollary and the `m = 0` corollary (`corollary_alg3_m_zero`,
  `corollary_alg3_m_zero_ceil`) hold under distinct step sizes `(5.12)` even when `M_f ≠ M_g`.
- In the `m = -1` convergence-rate remark following `\label{steps_rulse_alg3}`, lower-bounding
  `∑_{k ∈ I} (√k)⁻¹` by `2 * √(|I| + 1) - 2` holds when `I` is the initial prefix
  `Finset.Icc 1 |I|` (`remark_alg3_m_neg_one_prefix`); for arbitrary nonempty `I ⊆ Finset.Icc 1 N`,
  `∑_{k ∈ I} (√k)⁻¹ ≥ |I| / √N` yields the unconditional closed-form bound
  `M * √N * (θ_1 + 1 + log N) / (√(2 * σ) * |I|)` (`remark_alg3_m_neg_one_worst_case`),
  complementing the exact sum-form rate (`remark_alg3_m_neg_one`).
-/

@[expose] public section

open Filter Finset Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2401_04754

/-! ### Complexity Corollaries and Convergence Rate Remarks -/

section ComplexityRates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma canonical_rescaled_step_le {σ L m : ℝ} {k : ℕ} {Δ nsq : ℝ}
    (hσ : 0 < σ) (hL : 0 < L) (hk : 1 ≤ k) (hnsq : nsq ≤ L ^ 2) :
    L⁻¹ * (canonicalStepSize σ 1 k) ^ (-m) *
        (Δ / canonicalStepSize σ L k + canonicalStepSize σ L k * nsq / (2 * σ)) ≤
      (canonicalStepSize σ 1 k) ^ (-(m + 1)) * Δ +
        (Real.sqrt (2 * σ)) ^ (-(m + 1)) * (Real.sqrt (k : ℝ)) ^ (m - 1) := by
  set α := canonicalStepSize σ 1 k
  set γ := canonicalStepSize σ L k
  have h2σ_pos : 0 < 2 * σ := by positivity
  have hsqrt2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr h2σ_pos
  have hα_pos : 0 < α := canonicalStepSize_pos hσ zero_lt_one hk
  have hγ_pos : 0 < γ := canonicalStepSize_pos hσ hL hk
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hL_ne : L ≠ 0 := hL.ne'
  have hs2σ_ne : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
  have hsk_ne : Real.sqrt (k : ℝ) ≠ 0 := hsk_pos.ne'
  have h1 : L⁻¹ * α ^ (-m) * (Δ / γ) = α ^ (-(m + 1)) * Δ := by
    have hdiv : L⁻¹ * (Δ / γ) = α⁻¹ * Δ := by
      dsimp only [α, γ]; rw [canonicalStepSize_def, canonicalStepSize_def, one_mul]; field_simp
    calc
      L⁻¹ * α ^ (-m) * (Δ / γ) = α ^ (-m) * (L⁻¹ * (Δ / γ)) := by ring
      _ = (α ^ (-m) * α ^ (-1 : ℝ)) * Δ := by rw [hdiv, Real.rpow_neg_one]; ring
      _ = α ^ (-(m + 1)) * Δ := by
        rw [← Real.rpow_add hα_pos, show -m + -1 = -(m + 1) by ring]
  have h2 : L⁻¹ * α ^ (-m) * (γ * nsq / (2 * σ)) ≤
      L⁻¹ * α ^ (-m) * (γ * L ^ 2 / (2 * σ)) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnsq hγ_pos.le) h2σ_pos.le)
      (mul_nonneg (inv_nonneg.mpr hL.le) (Real.rpow_nonneg hα_pos.le _))
  have h3 : L⁻¹ * α ^ (-m) * (γ * L ^ 2 / (2 * σ)) =
      (Real.sqrt (2 * σ)) ^ (-(m + 1)) * (Real.sqrt (k : ℝ)) ^ (m - 1) := by
    have hγL : L⁻¹ * (γ * L ^ 2 / (2 * σ)) = (2 * σ)⁻¹ * α := by
      dsimp only [α, γ]; rw [canonicalStepSize_def, canonicalStepSize_def, one_mul]; field_simp
    have hα_pow : α ^ (-m) * α = α ^ (-(m - 1)) := by
      rw [← Real.rpow_add_one hα_pos.ne', show -m + 1 = -(m - 1) by ring]
    have hα_expand : α ^ (-(m - 1)) =
        (Real.sqrt (2 * σ)) ^ (-(m - 1)) * (Real.sqrt (k : ℝ)) ^ (m - 1) := by
      dsimp only [α]
      rw [canonicalStepSize_rpow_neg hσ zero_le_one hk (m - 1), one_div,
        Real.inv_rpow hsqrt2σ_pos.le, ← Real.rpow_neg hsqrt2σ_pos.le]
    have hs_sq : (2 * σ)⁻¹ = (Real.sqrt (2 * σ)) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℝ)) by ring, Real.rpow_neg hsqrt2σ_pos.le, Real.rpow_two,
        Real.sq_sqrt h2σ_pos.le]
    calc
      L⁻¹ * α ^ (-m) * (γ * L ^ 2 / (2 * σ))
          = (2 * σ)⁻¹ * (α ^ (-m) * α) := by
            calc
              L⁻¹ * α ^ (-m) * (γ * L ^ 2 / (2 * σ))
                  = α ^ (-m) * (L⁻¹ * (γ * L ^ 2 / (2 * σ))) := by ring
              _ = (2 * σ)⁻¹ * (α ^ (-m) * α) := by rw [hγL]; ring
      _ = ((Real.sqrt (2 * σ)) ^ (-2 : ℝ) * (Real.sqrt (2 * σ)) ^ (-(m - 1))) *
            (Real.sqrt (k : ℝ)) ^ (m - 1) := by rw [hα_pow, hα_expand, hs_sq]; ring
      _ = (Real.sqrt (2 * σ)) ^ (-(m + 1)) * (Real.sqrt (k : ℝ)) ^ (m - 1) := by
        rw [← Real.rpow_add hsqrt2σ_pos, show (-2 : ℝ) + -(m - 1) = -(m + 1) by ring]
  rw [mul_add, h1]; linarith [h2.trans_eq h3]

private lemma rescaled_funcConstr_weighted_sum_le {Q : Set E} {ψ f g : E → ℝ}
    {Mf Mg M σ ε θ1 m : ℝ} {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hN : 1 ≤ N) (hMf : 0 < Mf) (hMg : 0 < Mg) (hM : M = max Mf Mg)
    (hσ : 0 < σ) (hε : 0 < ε) (hm : -1 ≤ m)
    (hψ : StrongConvexOn Q σ ψ) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε (canonicalStepSize σ Mf) (canonicalStepSize σ Mg)
      df dg x N)
    (hdf : ∀ k ∈ productiveSteps g ε x N, ‖df k‖ ≤ Mf)
    (hdg : ∀ k ∈ nonproductiveSteps g ε x N, ‖dg k‖ ≤ Mg)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1) :
    Mf⁻¹ * (∑ k ∈ productiveSteps g ε x N, (Real.sqrt (k : ℝ)) ^ m * (f (x k) - f xStar)) +
        (ε / M) * (∑ k ∈ nonproductiveSteps g ε x N, (Real.sqrt (k : ℝ)) ^ m) ≤
      (Real.sqrt (2 * σ))⁻¹ *
        (θ1 * (Real.sqrt (N : ℝ)) ^ (m + 1) +
          ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1)) := by
  set γf := canonicalStepSize σ Mf
  set γg := canonicalStepSize σ Mg
  set α := canonicalStepSize σ 1
  set I := productiveSteps g ε x N
  set J := nonproductiveSteps g ε x N
  set V : ℕ → ℝ := fun k ↦ bregmanDivergence ψ xStar (x k)
  obtain ⟨hx_mem, hsteps⟩ := (isFuncConstrMirrorRun_def Q ψ f g ε γf γg df dg x N).mp hrun
  have hMg_le_M : Mg ≤ M := hM ▸ le_max_right Mf Mg
  have hsqrt2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr (by positivity)
  have hα_pos : ∀ k ∈ Finset.Icc 1 N, 0 < α k := fun k hk ↦
    canonicalStepSize_pos hσ zero_lt_one (Finset.mem_Icc.mp hk).1
  have hI_step : ∀ k ∈ I, Mf⁻¹ * (α k) ^ (-m) * (f (x k) - f xStar) ≤
      (α k) ^ (-(m + 1)) * (V k - V (k + 1)) +
        (Real.sqrt (2 * σ)) ^ (-(m + 1)) * (Real.sqrt (k : ℝ)) ^ (m - 1) := by
    intro k hk
    obtain ⟨hk_Icc, hgk⟩ := mem_productiveSteps_iff.mp hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_Icc).1
    obtain ⟨hdf_sub, -, hmin⟩ := hsteps k hk_Icc
    rw [ite_eq_left hgk, combinedStepSize_of_mem_productiveSteps γf γg hk] at hmin
    have hxk : x k ∈ Q := hx_mem k (Finset.mem_Icc.mpr ⟨hk1,
      Nat.le_succ_of_le (Finset.mem_Icc.mp hk_Icc).2⟩)
    have hxk1 : x (k + 1) ∈ Q := hx_mem (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k,
      Nat.add_le_add_right (Finset.mem_Icc.mp hk_Icc).2 1⟩)
    have hms := mirror_step_subgrad_le hψ hσ (canonicalStepSize_pos hσ hMf hk1) hxk1 hxk
      hxStar_Q hmin (hdiff _ hxk1) (hdiff _ hxk) hdf_sub
    have hw_nn : 0 ≤ Mf⁻¹ * (α k) ^ (-m) :=
      mul_nonneg (inv_nonneg.mpr hMf.le) (Real.rpow_nonneg (hα_pos k hk_Icc).le _)
    exact (mul_le_mul_of_nonneg_left hms hw_nn).trans
      (canonical_rescaled_step_le hσ hMf hk1 (pow_le_pow_left₀ (norm_nonneg _) (hdf k hk) 2))
  have hJ_step : ∀ k ∈ J, (ε / M) * (α k) ^ (-m) ≤
      (α k) ^ (-(m + 1)) * (V k - V (k + 1)) +
        (Real.sqrt (2 * σ)) ^ (-(m + 1)) * (Real.sqrt (k : ℝ)) ^ (m - 1) := by
    intro k hk
    obtain ⟨hk_Icc, hgk⟩ := mem_nonproductiveSteps_iff.mp hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_Icc).1
    obtain ⟨-, hdg_sub, hmin⟩ := hsteps k hk_Icc
    rw [ite_eq_right (not_le.mpr hgk), combinedStepSize_of_mem_nonproductiveSteps γf γg hk] at hmin
    have hxk : x k ∈ Q := hx_mem k (Finset.mem_Icc.mpr ⟨hk1,
      Nat.le_succ_of_le (Finset.mem_Icc.mp hk_Icc).2⟩)
    have hxk1 : x (k + 1) ∈ Q := hx_mem (k + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k,
      Nat.add_le_add_right (Finset.mem_Icc.mp hk_Icc).2 1⟩)
    have hαk_nn : 0 ≤ (α k) ^ (-m) := Real.rpow_nonneg (hα_pos k hk_Icc).le _
    have hε_le : (ε / M) * (α k) ^ (-m) ≤ Mg⁻¹ * (α k) ^ (-m) * (g (x k) - g xStar) := by
      have h1 : ε / M ≤ Mg⁻¹ * (g (x k) - g xStar) :=
        (div_eq_inv_mul ε M ▸ mul_le_mul_of_nonneg_right (inv_anti₀ hMg hMg_le_M) hε.le).trans
          (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hMg.le))
      exact (mul_le_mul_of_nonneg_right h1 hαk_nn).trans_eq (by ring)
    have hms := mirror_step_subgrad_le hψ hσ (canonicalStepSize_pos hσ hMg hk1) hxk1 hxk
      hxStar_Q hmin (hdiff _ hxk1) (hdiff _ hxk) hdg_sub
    exact hε_le.trans ((mul_le_mul_of_nonneg_left hms
      (mul_nonneg (inv_nonneg.mpr hMg.le) hαk_nn)).trans
        (canonical_rescaled_step_le hσ hMg hk1 (pow_le_pow_left₀ (norm_nonneg _) (hdg k hk) 2)))
  have hsum_IJ :
      (∑ k ∈ I, Mf⁻¹ * (α k) ^ (-m) * (f (x k) - f xStar)) +
          (∑ k ∈ J, (ε / M) * (α k) ^ (-m)) ≤
        (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
          (θ1 * (Real.sqrt (N : ℝ)) ^ (m + 1) +
            ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1)) := by
    have hs := add_le_add (Finset.sum_le_sum hI_step) (Finset.sum_le_sum hJ_step)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
    have hpartV := sum_productiveSteps_add_nonproductiveSteps g ε x N
      (fun k ↦ (α k) ^ (-(m + 1)) * (V k - V (k + 1)))
    have hpartS := sum_productiveSteps_add_nonproductiveSteps g ε x N
      (fun k ↦ (Real.sqrt (2 * σ)) ^ (-(m + 1)) * (Real.sqrt (k : ℝ)) ^ (m - 1))
    have hα_anti : ∀ k₁ ∈ Finset.Icc 1 N, ∀ k₂ ∈ Finset.Icc 1 N, k₁ ≤ k₂ → α k₂ ≤ α k₁ :=
      fun _ hk₁ _ _ hle ↦ canonicalStepSize_anti σ zero_lt_one (Finset.mem_Icc.mp hk₁).1 hle
    have hxN1_Q : x (N + 1) ∈ Q :=
      hx_mem (N + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 N, le_rfl⟩)
    have htel := weighted_bregman_telescope_le hN (V := V) hα_pos hα_anti hm
      ((by positivity : 0 ≤ (σ / 2) * ‖x (N + 1) - xStar‖ ^ 2).trans
        (bregmanDivergence_ge_half_sigma_norm_sq hψ hxStar_Q hxN1_Q (hdiff _ hxN1_Q)))
      (fun k hk ↦ hbreg_dom (x k) (hx_mem k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        Nat.le_succ_of_le (Finset.mem_Icc.mp hk).2⟩)))
    have hαN : (α N) ^ (-(m + 1)) =
        (Real.sqrt (2 * σ)) ^ (-(m + 1)) * (Real.sqrt (N : ℝ)) ^ (m + 1) := by
      dsimp only [α]
      rw [canonicalStepSize_rpow_neg hσ zero_le_one hN (m + 1), one_div,
        Real.inv_rpow hsqrt2σ_pos.le, ← Real.rpow_neg hsqrt2σ_pos.le]
    have htel_θ : (α N) ^ (-(m + 1)) * V 1 ≤
        (Real.sqrt (2 * σ)) ^ (-(m + 1)) * (θ1 * (Real.sqrt (N : ℝ)) ^ (m + 1)) :=
      (mul_le_mul_of_nonneg_left hθ1
        (Real.rpow_nonneg (hα_pos N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).le _)).trans_eq
        (by rw [hαN]; ring)
    have hrhs_eq :
        (∑ k ∈ I, (Real.sqrt (2 * σ)) ^ (-(m + 1)) * (Real.sqrt (k : ℝ)) ^ (m - 1)) +
          (∑ k ∈ J, (Real.sqrt (2 * σ)) ^ (-(m + 1)) * (Real.sqrt (k : ℝ)) ^ (m - 1)) =
        (Real.sqrt (2 * σ)) ^ (-(m + 1)) *
          ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1) := by
      rw [hpartS, ← Finset.mul_sum]
    linarith [htel.trans htel_θ]
  have hα_rpow : ∀ {k : ℕ}, 1 ≤ k →
      (α k) ^ (-m) = (Real.sqrt (2 * σ)) ^ (-m) * (Real.sqrt (k : ℝ)) ^ m := fun hk ↦ by
    dsimp only [α]
    rw [canonicalStepSize_rpow_neg hσ zero_le_one hk m, one_div,
      Real.inv_rpow hsqrt2σ_pos.le, ← Real.rpow_neg hsqrt2σ_pos.le]
  have hI_rw : (∑ k ∈ I, Mf⁻¹ * (α k) ^ (-m) * (f (x k) - f xStar)) =
      (Real.sqrt (2 * σ)) ^ (-m) *
        (Mf⁻¹ * ∑ k ∈ I, (Real.sqrt (k : ℝ)) ^ m * (f (x k) - f xStar)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hα_rpow (Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1).1]; ring
  have hJ_rw : (∑ k ∈ J, (ε / M) * (α k) ^ (-m)) =
      (Real.sqrt (2 * σ)) ^ (-m) * ((ε / M) * ∑ k ∈ J, (Real.sqrt (k : ℝ)) ^ m) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hα_rpow (Finset.mem_Icc.mp (mem_nonproductiveSteps_iff.mp hk).1).1]; ring
  have hmul := mul_le_mul_of_nonneg_left hsum_IJ (Real.rpow_nonneg hsqrt2σ_pos.le m)
  rw [hI_rw, hJ_rw, ← mul_add, ← mul_assoc, ← Real.rpow_add hsqrt2σ_pos, add_neg_cancel,
    Real.rpow_zero, one_mul, ← mul_assoc, ← Real.rpow_add hsqrt2σ_pos,
    show m + -(m + 1) = (-1 : ℝ) by ring, Real.rpow_neg_one] at hmul
  exact hmul

private lemma eps_solution_of_rescaled_productive_sum_lt {Q : Set E} {f g : E → ℝ}
    {Mf Mg M σ ε m : ℝ} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hMf : 0 < Mf) (hM : M = max Mf Mg) (hσ : 0 < σ) (hε : 0 < ε)
    (hQ_conv : Convex ℝ Q) (hf_conv : ConvexOn ℝ Q f) (hg_conv : ConvexOn ℝ Q g)
    (hx_mem : ∀ k ∈ Finset.Icc 1 (N + 1), x k ∈ Q)
    (hmain_lt :
      Mf⁻¹ * (∑ k ∈ productiveSteps g ε x N, (Real.sqrt (k : ℝ)) ^ m * (f (x k) - f xStar)) <
        (ε / M) * ∑ k ∈ productiveSteps g ε x N, (Real.sqrt (k : ℝ)) ^ m) :
    let xHat := funcConstrAvg g ε (canonicalStepSize σ Mf) m x N
    (productiveSteps g ε x N).Nonempty ∧ xHat ∈ Q ∧ f xHat - f xStar < ε ∧ g xHat ≤ ε := by
  set I := productiveSteps g ε x N
  set w : ℕ → ℝ := fun k ↦ (Real.sqrt (k : ℝ)) ^ m
  have hMf_le_M : Mf ≤ M := hM ▸ le_max_left Mf Mg
  have hM_pos : 0 < M := hMf.trans_le hMf_le_M
  have hI_ne : I.Nonempty := by
    by_contra hI_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hI_emp
    simp [I, hI_emp] at hmain_lt
  have hI_ge1 : ∀ k ∈ I, 1 ≤ k :=
    fun k hk ↦ (Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1).1
  have hw_pos : ∀ k ∈ I, 0 < w k := fun k hk ↦
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hI_ge1 k hk))) m
  have hw_sum_pos : 0 < ∑ k ∈ I, w k := Finset.sum_pos hw_pos hI_ne
  have hxI_Q : ∀ k ∈ I, x k ∈ Q := fun k hk ↦
    hx_mem k (Finset.mem_Icc.mpr ⟨hI_ge1 k hk,
      Nat.le_succ_of_le (Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1).2⟩)
  set xHat := funcConstrAvg g ε (canonicalStepSize σ Mf) m x N
  have hxHat_eq : xHat = weightedAvg I w x := by
    dsimp only [xHat]; rw [funcConstrAvg_def]
    exact weightedAvg_canonicalStepSize_rpow hσ hMf hI_ge1 m x
  have hxHat_Q : xHat ∈ Q := hxHat_eq ▸ weightedAvg_mem_of_pos hQ_conv hI_ne hw_pos hxI_Q
  have hg_xHat : g xHat ≤ ε := hxHat_eq ▸ convexOn_weightedAvg_le_const hg_conv
    (fun k hk ↦ (hw_pos k hk).le) hw_sum_pos hxI_Q (fun k hk ↦ (mem_productiveSteps_iff.mp hk).2)
  have hjensen := convexOn_weightedAvg_le_of_pos hf_conv hI_ne hw_pos hxI_Q xStar
  rw [← hxHat_eq] at hjensen
  have hgap_lt : Mf⁻¹ * (f xHat - f xStar) < ε / M := by
    have hmul_j := (mul_le_mul_of_nonneg_left hjensen (inv_nonneg.mpr hMf.le)).trans_lt hmain_lt
    have hrew : Mf⁻¹ * ((∑ k ∈ I, w k) * (f xHat - f xStar)) =
        (∑ k ∈ I, w k) * (Mf⁻¹ * (f xHat - f xStar)) := by ring
    have hrhs_rew : (ε / M) * ∑ k ∈ I, w k = (∑ k ∈ I, w k) * (ε / M) := by ring
    rw [hrew, hrhs_rew] at hmul_j
    exact lt_of_mul_lt_mul_left hmul_j hw_sum_pos.le
  refine ⟨hI_ne, hxHat_Q, ?_, hg_xHat⟩
  rcases le_or_gt (f xHat - f xStar) 0 with hnonpos | hpos
  · linarith
  · have hM_gap : M⁻¹ * (f xHat - f xStar) < M⁻¹ * ε :=
      (mul_le_mul_of_nonneg_right (inv_anti₀ hMf hMf_le_M) hpos.le).trans_lt
        (hgap_lt.trans_eq (div_eq_inv_mul ε M))
    exact lt_of_mul_lt_mul_left hM_gap (inv_nonneg.mpr hM_pos.le)

/-- **Repaired `m ≥ 1` iteration-complexity guarantee for functionally constrained mirror descent**:
under distinct canonical step sizes `γf = canonicalStepSize σ Mf` and `γg = canonicalStepSize σ Mg`
(`M = max Mf Mg`, **without** requiring `Mf = Mg` or monotonicity of `combinedStepSize`), `1 ≤ m`,
and horizon `(N : ℝ) ≥ ((m + 2) ^ 2 / 4) * (M ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2))`, the set of
productive iterations is nonempty and the power-weighted ergodic output
`xHat = funcConstrAvg g ε (canonicalStepSize σ Mf) m x N` satisfies `xHat ∈ Q`,
`f xHat - f xStar < ε`, and `g xHat ≤ ε`. -/
theorem corollary_alg3_m_ge_one {Q : Set E} {ψ f g : E → ℝ} {Mf Mg M σ ε θ1 m : ℝ}
    {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hN : 1 ≤ N) (hMf : 0 < Mf) (hMg : 0 < Mg) (hM : M = max Mf Mg)
    (hσ : 0 < σ) (hε : 0 < ε) (hθ1_pos : 0 < θ1) (hm : 1 ≤ m)
    (hψ : StrongConvexOn Q σ ψ) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ConvexOn ℝ Q g)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε (canonicalStepSize σ Mf) (canonicalStepSize σ Mg)
      df dg x N)
    (hdf : ∀ k ∈ productiveSteps g ε x N, ‖df k‖ ≤ Mf)
    (hdg : ∀ k ∈ nonproductiveSteps g ε x N, ‖dg k‖ ≤ Mg)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hN_bound : ((m + 2) ^ 2 / 4) * (M ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)) ≤ (N : ℝ)) :
    let xHat := funcConstrAvg g ε (canonicalStepSize σ Mf) m x N
    (productiveSteps g ε x N).Nonempty ∧ xHat ∈ Q ∧ f xHat - f xStar < ε ∧ g xHat ≤ ε := by
  obtain ⟨hx_mem, -⟩ :=
    (isFuncConstrMirrorRun_def Q ψ f g ε (canonicalStepSize σ Mf) (canonicalStepSize σ Mg)
      df dg x N).mp hrun
  have hM_pos : 0 < M := hMf.trans_le (hM ▸ le_max_left Mf Mg)
  have h1θ_pos : 0 < 1 + θ1 := by linarith
  have hm_pos : 0 < m := by linarith
  have hm2_pos : 0 < m + 2 := by linarith
  have h2σ_pos : 0 < 2 * σ := by positivity
  have hsqrt2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr h2σ_pos
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hrescaled := rescaled_funcConstr_weighted_sum_le hN hMf hMg hM hσ hε
    (by linarith : -1 ≤ m) hψ hdiff hxStar_Q hg_xStar hrun hdf hdg hbreg_dom hθ1
  have hsum_m1 : (Real.sqrt (2 * σ))⁻¹ *
        (θ1 * (Real.sqrt (N : ℝ)) ^ (m + 1) +
          ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (m - 1)) ≤
      (1 + θ1) * (Real.sqrt (N : ℝ)) ^ (m + 1) / Real.sqrt (2 * σ) := by
    have hs := sum_sqrt_rpow_sub_one_le N hm
    rw [div_eq_inv_mul]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add_right hs (θ1 * (Real.sqrt (N : ℝ)) ^ (m + 1)))
      (inv_nonneg.mpr hsqrt2σ_pos.le)).trans_eq ?_
    ring
  set B : ℝ := (m + 2) * M * (1 + θ1) / (2 * Real.sqrt (2 * σ) * ε)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hB_sq : B ^ 2 = ((m + 2) ^ 2 / 4) * (M ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)) := by
    dsimp only [B]
    have hε_ne : ε ≠ 0 := hε.ne'
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hs2σ_ne : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
    field_simp; rw [Real.sq_sqrt h2σ_pos.le]; ring
  have hB_le : B ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq hB_pos.le]; exact Real.sqrt_le_sqrt (hB_sq ▸ hN_bound)
  have hkey : (1 + θ1) / Real.sqrt (2 * σ) ≤ (ε / M) * (2 * Real.sqrt (N : ℝ) / (m + 2)) := by
    have h1 := mul_le_mul_of_nonneg_right hB_le (by positivity : 0 ≤ 2 * ε / ((m + 2) * M))
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hm2_ne : m + 2 ≠ 0 := hm2_pos.ne'
    have hBeq : B * (2 * ε / ((m + 2) * M)) = (1 + θ1) / Real.sqrt (2 * σ) := by
      dsimp only [B]
      have hε_ne : ε ≠ 0 := hε.ne'
      have hs2σ_ne : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
      field_simp
    rw [hBeq] at h1
    exact h1.trans_eq (by field_simp)
  have hmid_le : (1 + θ1) * (Real.sqrt (N : ℝ)) ^ (m + 1) / Real.sqrt (2 * σ) ≤
      (ε / M) * (2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2)) := by
    have hN_split : (Real.sqrt (N : ℝ)) ^ (m + 2) =
        (Real.sqrt (N : ℝ)) ^ (m + 1) * Real.sqrt (N : ℝ) := by
      rw [show m + 2 = (m + 1) + 1 by ring, Real.rpow_add hsqrtN_pos, Real.rpow_one]
    calc
      (1 + θ1) * (Real.sqrt (N : ℝ)) ^ (m + 1) / Real.sqrt (2 * σ)
          = ((1 + θ1) / Real.sqrt (2 * σ)) * (Real.sqrt (N : ℝ)) ^ (m + 1) := by ring
      _ ≤ ((ε / M) * (2 * Real.sqrt (N : ℝ) / (m + 2))) * (Real.sqrt (N : ℝ)) ^ (m + 1) :=
        mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg hsqrtN_pos.le _)
      _ = (ε / M) * (2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2)) := by rw [hN_split]; ring
  have hstrict : (ε / M) * (2 * (Real.sqrt (N : ℝ)) ^ (m + 2) / (m + 2)) <
      (ε / M) * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ m :=
    mul_lt_mul_of_pos_left (two_mul_sqrt_rpow_div_lt_sum_sqrt_rpow hN hm_pos) (div_pos hε hM_pos)
  have htot_lt := (hrescaled.trans (hsum_m1.trans hmid_le)).trans_lt hstrict
  rw [← sum_productiveSteps_add_nonproductiveSteps g ε x N (fun k ↦ (Real.sqrt (k : ℝ)) ^ m),
    mul_add] at htot_lt
  exact eps_solution_of_rescaled_productive_sum_lt hMf hM hσ hε hψ.1 hf_conv hg_conv hx_mem
    (by linarith)

/-- **Ceiling-form repaired `m ≥ 1` iteration complexity**: at the exact integer horizon
`N = Nat.ceil (((m + 2) ^ 2 / 4) * (M ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)))` under distinct
canonical step sizes `γf = canonicalStepSize σ Mf` and `γg = canonicalStepSize σ Mg`, `1 ≤ N` holds
automatically and `funcConstrAvg g ε (canonicalStepSize σ Mf) m x N` achieves `f xHat - f xStar < ε`
and `g xHat ≤ ε`. -/
theorem corollary_alg3_m_ge_one_ceil {Q : Set E} {ψ f g : E → ℝ} {Mf Mg M σ ε θ1 m : ℝ}
    {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hMf : 0 < Mf) (hMg : 0 < Mg) (hM : M = max Mf Mg)
    (hσ : 0 < σ) (hε : 0 < ε) (hθ1_pos : 0 < θ1) (hm : 1 ≤ m)
    (hψ : StrongConvexOn Q σ ψ) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ConvexOn ℝ Q g)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε (canonicalStepSize σ Mf) (canonicalStepSize σ Mg)
      df dg x N)
    (hdf : ∀ k ∈ productiveSteps g ε x N, ‖df k‖ ≤ Mf)
    (hdg : ∀ k ∈ nonproductiveSteps g ε x N, ‖dg k‖ ≤ Mg)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hN : N = Nat.ceil (((m + 2) ^ 2 / 4) * (M ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)))) :
    let xHat := funcConstrAvg g ε (canonicalStepSize σ Mf) m x N
    (productiveSteps g ε x N).Nonempty ∧ xHat ∈ Q ∧ f xHat - f xStar < ε ∧ g xHat ≤ ε := by
  have hM_pos : 0 < M := hMf.trans_le (hM ▸ le_max_left Mf Mg)
  have hm2_pos : 0 < m + 2 := by linarith
  have h1θ_pos : 0 < 1 + θ1 := by linarith
  have hbound_pos : 0 < ((m + 2) ^ 2 / 4) * (M ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)) := by
    positivity
  have hN1 : 1 ≤ N := hN ▸ Nat.ceil_pos.mpr hbound_pos
  have hN_bound : ((m + 2) ^ 2 / 4) * (M ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)) ≤ (N : ℝ) :=
    hN ▸ Nat.le_ceil _
  exact corollary_alg3_m_ge_one hN1 hMf hMg hM hσ hε hθ1_pos hm hψ hdiff hf_conv hg_conv
    hxStar_Q hg_xStar hrun hdf hdg hbreg_dom hθ1 hN_bound

/-- **Exact `m = 0` iteration-complexity guarantee for functionally constrained mirror descent**:
under distinct canonical step sizes `γf = canonicalStepSize σ Mf` and `γg = canonicalStepSize σ Mg`
(`M = max Mf Mg`, **without** requiring `Mf = Mg` or monotonicity of `combinedStepSize`), whenever
`M ^ 2 * (2 + θ1) ^ 2 / (2 * σ * ε ^ 2) ≤ (N : ℝ)`, the productive step set is nonempty and the
arithmetic average `xBar = funcConstrAvg g ε (canonicalStepSize σ Mf) 0 x N` satisfies `xBar ∈ Q`,
`f xBar - f xStar < ε`, and `g xBar ≤ ε`. -/
theorem corollary_alg3_m_zero {Q : Set E} {ψ f g : E → ℝ} {Mf Mg M σ ε θ1 : ℝ}
    {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hN : 1 ≤ N) (hMf : 0 < Mf) (hMg : 0 < Mg) (hM : M = max Mf Mg)
    (hσ : 0 < σ) (hε : 0 < ε) (hθ1_pos : 0 < θ1)
    (hψ : StrongConvexOn Q σ ψ) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ConvexOn ℝ Q g)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε (canonicalStepSize σ Mf) (canonicalStepSize σ Mg)
      df dg x N)
    (hdf : ∀ k ∈ productiveSteps g ε x N, ‖df k‖ ≤ Mf)
    (hdg : ∀ k ∈ nonproductiveSteps g ε x N, ‖dg k‖ ≤ Mg)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hN_bound : M ^ 2 * (2 + θ1) ^ 2 / (2 * σ * ε ^ 2) ≤ (N : ℝ)) :
    let xBar := funcConstrAvg g ε (canonicalStepSize σ Mf) 0 x N
    (productiveSteps g ε x N).Nonempty ∧ xBar ∈ Q ∧ f xBar - f xStar < ε ∧ g xBar ≤ ε := by
  obtain ⟨hx_mem, -⟩ :=
    (isFuncConstrMirrorRun_def Q ψ f g ε (canonicalStepSize σ Mf) (canonicalStepSize σ Mg)
      df dg x N).mp hrun
  have hM_pos : 0 < M := hMf.trans_le (hM ▸ le_max_left Mf Mg)
  have h2θ_pos : 0 < 2 + θ1 := by linarith
  have h2σ_pos : 0 < 2 * σ := by positivity
  have hsqrt2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr h2σ_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hrescaled := rescaled_funcConstr_weighted_sum_le hN hMf hMg hM hσ hε
    (by norm_num : (-1 : ℝ) ≤ 0) hψ hdiff hxStar_Q hg_xStar hrun hdf hdg hbreg_dom hθ1
  have hsum_m1 : (Real.sqrt (2 * σ))⁻¹ *
        (θ1 * (Real.sqrt (N : ℝ)) ^ ((0 : ℝ) + 1) +
          ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ ((0 : ℝ) - 1)) <
      (2 + θ1) * Real.sqrt (N : ℝ) / Real.sqrt (2 * σ) := by
    have hinv_eq : (∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ ((0 : ℝ) - 1)) =
        ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ))⁻¹ :=
      Finset.sum_congr rfl fun k _ ↦ by rw [zero_sub, Real.rpow_neg_one]
    rw [zero_add, Real.rpow_one, hinv_eq, div_eq_inv_mul]
    refine (mul_lt_mul_of_pos_left
      (add_lt_add_right (sum_inv_sqrt_lt_two_mul_sqrt hN) (θ1 * Real.sqrt (N : ℝ)))
      (inv_pos.mpr hsqrt2σ_pos)).trans_eq ?_
    ring
  set B : ℝ := M * (2 + θ1) / (Real.sqrt (2 * σ) * ε)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hB_sq : B ^ 2 = M ^ 2 * (2 + θ1) ^ 2 / (2 * σ * ε ^ 2) := by
    dsimp only [B]
    have hε_ne : ε ≠ 0 := hε.ne'
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hs2σ_ne : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
    field_simp; rw [Real.sq_sqrt h2σ_pos.le]
  have hB_le : B ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq hB_pos.le]; exact Real.sqrt_le_sqrt (hB_sq ▸ hN_bound)
  have hthresh_le : (2 + θ1) * Real.sqrt (N : ℝ) / Real.sqrt (2 * σ) ≤
      (ε / M) * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (0 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hB_le (mul_pos (div_pos hε hM_pos) hsqrtN_pos).le
    have hlhs : B * ((ε / M) * Real.sqrt (N : ℝ)) =
        (2 + θ1) * Real.sqrt (N : ℝ) / Real.sqrt (2 * σ) := by
      dsimp only [B]
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have hε_ne : ε ≠ 0 := hε.ne'
      have hs2σ_ne : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
      field_simp
    have hrhs : Real.sqrt (N : ℝ) * ((ε / M) * Real.sqrt (N : ℝ)) =
        (ε / M) * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (0 : ℝ) := by
      have hsum0 : (∑ k ∈ Finset.Icc 1 N, (Real.sqrt (k : ℝ)) ^ (0 : ℝ)) = (N : ℝ) := by
        simp [Nat.card_Icc, show N + 1 - 1 = N by omega]
      rw [hsum0, show Real.sqrt (N : ℝ) * ((ε / M) * Real.sqrt (N : ℝ)) =
        (ε / M) * Real.sqrt (N : ℝ) ^ 2 by ring, Real.sq_sqrt hN_pos.le]
    rwa [hlhs, hrhs] at hmul
  have htot_lt := (hrescaled.trans_lt hsum_m1).trans_le hthresh_le
  rw [← sum_productiveSteps_add_nonproductiveSteps g ε x N (fun k ↦ (Real.sqrt (k : ℝ)) ^ (0 : ℝ)),
    mul_add] at htot_lt
  exact eps_solution_of_rescaled_productive_sum_lt hMf hM hσ hε hψ.1 hf_conv hg_conv hx_mem
    (by linarith)

/-- **Ceiling-form exact `m = 0` iteration complexity**: at the exact integer horizon
`N = Nat.ceil (M ^ 2 * (2 + θ1) ^ 2 / (2 * σ * ε ^ 2))` under distinct canonical step sizes
`γf = canonicalStepSize σ Mf` and `γg = canonicalStepSize σ Mg`, `1 ≤ N` holds automatically and
`funcConstrAvg g ε (canonicalStepSize σ Mf) 0 x N` achieves `f xBar - f xStar < ε` and
`g xBar ≤ ε`. -/
theorem corollary_alg3_m_zero_ceil {Q : Set E} {ψ f g : E → ℝ} {Mf Mg M σ ε θ1 : ℝ}
    {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hMf : 0 < Mf) (hMg : 0 < Mg) (hM : M = max Mf Mg)
    (hσ : 0 < σ) (hε : 0 < ε) (hθ1_pos : 0 < θ1)
    (hψ : StrongConvexOn Q σ ψ) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ConvexOn ℝ Q g)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε (canonicalStepSize σ Mf) (canonicalStepSize σ Mg)
      df dg x N)
    (hdf : ∀ k ∈ productiveSteps g ε x N, ‖df k‖ ≤ Mf)
    (hdg : ∀ k ∈ nonproductiveSteps g ε x N, ‖dg k‖ ≤ Mg)
    (hbreg_dom : ∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1))
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hN : N = Nat.ceil (M ^ 2 * (2 + θ1) ^ 2 / (2 * σ * ε ^ 2))) :
    let xBar := funcConstrAvg g ε (canonicalStepSize σ Mf) 0 x N
    (productiveSteps g ε x N).Nonempty ∧ xBar ∈ Q ∧ f xBar - f xStar < ε ∧ g xBar ≤ ε := by
  have hM_pos : 0 < M := hMf.trans_le (hM ▸ le_max_left Mf Mg)
  have h2θ_pos : 0 < 2 + θ1 := by linarith
  have hbound_pos : 0 < M ^ 2 * (2 + θ1) ^ 2 / (2 * σ * ε ^ 2) := by positivity
  have hN1 : 1 ≤ N := hN ▸ Nat.ceil_pos.mpr hbound_pos
  have hN_bound : M ^ 2 * (2 + θ1) ^ 2 / (2 * σ * ε ^ 2) ≤ (N : ℝ) := hN ▸ Nat.le_ceil _
  exact corollary_alg3_m_zero hN1 hMf hMg hM hσ hε hθ1_pos hψ hdiff hf_conv hg_conv
    hxStar_Q hg_xStar hrun hdf hdg hbreg_dom hθ1 hN_bound

/-- **Sub-optimal `m = -1` convergence bound under canonical step sizes**: for
`γf = canonicalStepSize σ Mf` and `γg = canonicalStepSize σ Mg` (`M = max Mf Mg`, `0 ≤ ε`,
`1 ≤ N`) with nonempty `I = productiveSteps g ε x N`, the inverse-square-root weighted output
`xTilde = funcConstrAvg g ε (canonicalStepSize σ Mf) (-1) x N` satisfies `xTilde ∈ Q`,
`g xTilde ≤ ε`, and
`f xTilde - f xStar ≤ (M / √(2 * σ)) * (θ1 + 1 + log N) / (∑ k ∈ I, (√k)⁻¹)` without requiring
combined step-size monotonicity or initial Bregman domination across `Q`. -/
theorem remark_alg3_m_neg_one {Q : Set E} {ψ f g : E → ℝ} {Mf Mg M σ ε θ1 : ℝ}
    {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hN : 1 ≤ N) (hMf : 0 < Mf) (hMg : 0 < Mg) (hM : M = max Mf Mg)
    (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hψ : StrongConvexOn Q σ ψ) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ConvexOn ℝ Q g)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε (canonicalStepSize σ Mf) (canonicalStepSize σ Mg)
      df dg x N)
    (hdf : ∀ k ∈ productiveSteps g ε x N, ‖df k‖ ≤ Mf)
    (hdg : ∀ k ∈ nonproductiveSteps g ε x N, ‖dg k‖ ≤ Mg)
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hI_ne : (productiveSteps g ε x N).Nonempty) :
    let I := productiveSteps g ε x N
    let xTilde := funcConstrAvg g ε (canonicalStepSize σ Mf) (-1) x N
    xTilde ∈ Q ∧ g xTilde ≤ ε ∧
      f xTilde - f xStar ≤
        (M / Real.sqrt (2 * σ)) * (θ1 + 1 + Real.log (N : ℝ)) /
          (∑ k ∈ I, (Real.sqrt (k : ℝ))⁻¹) := by
  set γf := canonicalStepSize σ Mf
  set γg := canonicalStepSize σ Mg
  set I := productiveSteps g ε x N
  set J := nonproductiveSteps g ε x N
  have hMf_le_M : Mf ≤ M := hM ▸ le_max_left Mf Mg
  have hγf_pos : ∀ k ∈ I, 0 < γf k := fun k hk ↦
    canonicalStepSize_pos hσ hMf (Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1).1
  have hγg_pos : ∀ k ∈ J, 0 < γg k := fun k hk ↦
    canonicalStepSize_pos hσ hMg (Finset.mem_Icc.mp (mem_nonproductiveSteps_iff.mp hk).1).1
  obtain ⟨hxTilde_Q, hg_xTilde, hf_le⟩ := theorem_alg3_m_neg_one_le hN hψ hσ hdiff hf_conv hg_conv
    hxStar_Q hg_xStar hrun hγf_pos hγg_pos hI_ne
  refine ⟨hxTilde_Q, hg_xTilde, hf_le.trans ?_⟩
  obtain ⟨hx_mem, -⟩ := (isFuncConstrMirrorRun_def Q ψ f g ε γf γg df dg x N).mp hrun
  have hx1_Q : x 1 ∈ Q := hx_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hV1_nn : 0 ≤ bregmanDivergence ψ xStar (x 1) :=
    (by positivity : 0 ≤ (σ / 2) * ‖x 1 - xStar‖ ^ 2).trans
      (bregmanDivergence_ge_half_sigma_norm_sq hψ hxStar_Q hx1_Q (hdiff _ hx1_Q))
  have hθ1_nn : 0 ≤ θ1 := hV1_nn.trans hθ1
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  have h2σ_pos : 0 < 2 * σ := by positivity
  have hsqrt2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr h2σ_pos
  have hsq_term : ∀ {L : ℝ}, 0 < L → ∀ {k : ℕ}, 1 ≤ k → ∀ {nsq : ℝ}, nsq ≤ L ^ 2 →
      (2 * σ)⁻¹ * ((canonicalStepSize σ L k) ^ (2 : ℝ) * nsq) ≤ ((k : ℝ))⁻¹ := by
    intro L hL k hk nsq hnsq
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.rpow_two]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hnsq (sq_nonneg _)) (by positivity)).trans_eq ?_
    rw [canonicalStepSize_def, div_pow, mul_pow, Real.sq_sqrt h2σ_pos.le, Real.sq_sqrt hk_pos.le]
    have hL_ne : L ≠ 0 := hL.ne'
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    field_simp
  have hI_sq : (2 * σ)⁻¹ * ∑ k ∈ I, (γf k) ^ (2 : ℝ) * ‖df k‖ ^ 2 ≤ ∑ k ∈ I, ((k : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦
      hsq_term hMf (Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1).1
        (pow_le_pow_left₀ (norm_nonneg _) (hdf k hk) 2)
  have hJ_sq : (2 * σ)⁻¹ * ∑ k ∈ J, (γg k) ^ (2 : ℝ) * ‖dg k‖ ^ 2 ≤ ∑ k ∈ J, ((k : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦
      hsq_term hMg (Finset.mem_Icc.mp (mem_nonproductiveSteps_iff.mp hk).1).1
        (pow_le_pow_left₀ (norm_nonneg _) (hdg k hk) 2)
  have hharm : (∑ k ∈ I, ((k : ℝ))⁻¹) + (∑ k ∈ J, ((k : ℝ))⁻¹) ≤ 1 + Real.log (N : ℝ) := by
    rw [sum_productiveSteps_add_nonproductiveSteps g ε x N (fun k ↦ ((k : ℝ))⁻¹)]
    exact sum_inv_le_one_add_log hN
  have hJ_nonneg : 0 ≤ ε * ∑ k ∈ J, γg k :=
    mul_nonneg hε (Finset.sum_nonneg fun k hk ↦ (hγg_pos k hk).le)
  have hnum_le : bregmanDivergence ψ xStar (x 1) +
        (2 * σ)⁻¹ * (∑ k ∈ I, (γf k) ^ (2 : ℝ) * ‖df k‖ ^ 2) +
        (2 * σ)⁻¹ * (∑ k ∈ J, (γg k) ^ (2 : ℝ) * ‖dg k‖ ^ 2) -
        ε * (∑ k ∈ J, γg k) ≤
      θ1 + 1 + Real.log (N : ℝ) := by linarith
  have hsum_inv_pos : 0 < ∑ k ∈ I, (Real.sqrt (k : ℝ))⁻¹ :=
    Finset.sum_pos (fun k hk ↦ inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1).1))) hI_ne
  have hden_eq : ∑ k ∈ I, γf k =
      (Real.sqrt (2 * σ) / Mf) * ∑ k ∈ I, (Real.sqrt (k : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [γf]; rw [canonicalStepSize_def]; ring
  have hsum_γf_pos : 0 < ∑ k ∈ I, γf k := Finset.sum_pos hγf_pos hI_ne
  calc
    (∑ k ∈ I, γf k)⁻¹ *
        (bregmanDivergence ψ xStar (x 1) +
          (2 * σ)⁻¹ * (∑ k ∈ I, (γf k) ^ (2 : ℝ) * ‖df k‖ ^ 2) +
          (2 * σ)⁻¹ * (∑ k ∈ J, (γg k) ^ (2 : ℝ) * ‖dg k‖ ^ 2) -
          ε * (∑ k ∈ J, γg k))
        ≤ (∑ k ∈ I, γf k)⁻¹ * (θ1 + 1 + Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hsum_γf_pos.le)
    _ = (Mf / Real.sqrt (2 * σ)) * (θ1 + 1 + Real.log (N : ℝ)) /
          (∑ k ∈ I, (Real.sqrt (k : ℝ))⁻¹) := by
      rw [hden_eq]
      have hMf_ne : Mf ≠ 0 := hMf.ne'
      have hs2σ_ne : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
      have hsinv_ne : ∑ k ∈ I, (Real.sqrt (k : ℝ))⁻¹ ≠ 0 := hsum_inv_pos.ne'
      field_simp
    _ ≤ (M / Real.sqrt (2 * σ)) * (θ1 + 1 + Real.log (N : ℝ)) /
          (∑ k ∈ I, (Real.sqrt (k : ℝ))⁻¹) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hMf_le_M hsqrt2σ_pos.le)
          (by linarith))
        hsum_inv_pos.le

/-- Companion prefix lemma: whenever a nonempty index set `s : Finset ℕ` is an initial segment
`Finset.Icc 1 s.card`, its inverse-square-root sum satisfies
`2 * Real.sqrt ((s.card : ℝ) + 1) - 2 ≤ ∑ k ∈ s, (Real.sqrt (k : ℝ))⁻¹`. -/
theorem sum_inv_sqrt_ge_of_eq_Icc {s : Finset ℕ} (hs_ne : s.Nonempty)
    (hs_eq : s = Finset.Icc 1 s.card) :
    2 * Real.sqrt ((s.card : ℝ) + 1) - 2 ≤ ∑ k ∈ s, (Real.sqrt (k : ℝ))⁻¹ := by
  have h1 : 1 ≤ s.card := Finset.card_pos.mpr hs_ne
  have hbound := two_mul_sqrt_succ_sub_two_le_sum_inv_sqrt h1
  rwa [← hs_eq] at hbound

/-- **Closed-form `O(log(N) / √|I|)` `m = -1` convergence bound on an initial productive prefix**:
when the nonempty productive index set `I = productiveSteps g ε x N` forms the initial segment
`Finset.Icc 1 I.card` (in particular whenever all iterations are productive, `I = Finset.Icc 1 N`),
the inverse-square-root weighted output
`xTilde = funcConstrAvg g ε (canonicalStepSize σ Mf) (-1) x N` satisfies
`f xTilde - f xStar ≤ M * (θ1 + 1 + log N) / (√σ * √|I|)`. -/
theorem remark_alg3_m_neg_one_prefix {Q : Set E} {ψ f g : E → ℝ} {Mf Mg M σ ε θ1 : ℝ}
    {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hN : 1 ≤ N) (hMf : 0 < Mf) (hMg : 0 < Mg) (hM : M = max Mf Mg)
    (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hψ : StrongConvexOn Q σ ψ) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ConvexOn ℝ Q g)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε (canonicalStepSize σ Mf) (canonicalStepSize σ Mg)
      df dg x N)
    (hdf : ∀ k ∈ productiveSteps g ε x N, ‖df k‖ ≤ Mf)
    (hdg : ∀ k ∈ nonproductiveSteps g ε x N, ‖dg k‖ ≤ Mg)
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hI_ne : (productiveSteps g ε x N).Nonempty)
    (hI_prefix : productiveSteps g ε x N = Finset.Icc 1 (productiveSteps g ε x N).card) :
    let I := productiveSteps g ε x N
    let xTilde := funcConstrAvg g ε (canonicalStepSize σ Mf) (-1) x N
    xTilde ∈ Q ∧ g xTilde ≤ ε ∧
      f xTilde - f xStar ≤
        M * (θ1 + 1 + Real.log (N : ℝ)) / (Real.sqrt σ * Real.sqrt (I.card : ℝ)) := by
  set I := productiveSteps g ε x N
  have hI_sum : 2 * Real.sqrt ((I.card : ℝ) + 1) - 2 ≤ ∑ k ∈ I, (Real.sqrt (k : ℝ))⁻¹ :=
    sum_inv_sqrt_ge_of_eq_Icc hI_ne hI_prefix
  obtain ⟨hxTilde_Q, hg_xTilde, hf_le⟩ := remark_alg3_m_neg_one hN hMf hMg hM hσ hε hψ hdiff
    hf_conv hg_conv hxStar_Q hg_xStar hrun hdf hdg hθ1 hI_ne
  refine ⟨hxTilde_Q, hg_xTilde, hf_le.trans ?_⟩
  have hM_pos : 0 < M := hMf.trans_le (hM ▸ le_max_left Mf Mg)
  obtain ⟨hx_mem, -⟩ :=
    (isFuncConstrMirrorRun_def Q ψ f g ε (canonicalStepSize σ Mf) (canonicalStepSize σ Mg)
      df dg x N).mp hrun
  have hx1_Q : x 1 ∈ Q := hx_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hθ1_nn : 0 ≤ θ1 :=
    ((by positivity : 0 ≤ (σ / 2) * ‖x 1 - xStar‖ ^ 2).trans
      (bregmanDivergence_ge_half_sigma_norm_sq hψ hxStar_Q hx1_Q (hdiff _ hx1_Q))).trans hθ1
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  have hI_card1 : 1 ≤ I.card := Finset.card_pos.mpr hI_ne
  have hsqrtI_pos : 0 < Real.sqrt (I.card : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrtσ_pos : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have hden_lb : Real.sqrt (I.card : ℝ) / Real.sqrt 2 ≤ ∑ k ∈ I, (Real.sqrt (k : ℝ))⁻¹ := by
    refine (div_le_iff₀ hsqrt2_pos).mpr ?_
    calc
      Real.sqrt (I.card : ℝ)
          ≤ 2 * Real.sqrt 2 * (Real.sqrt ((I.card : ℝ) + 1) - 1) :=
        sqrt_le_two_sqrt_two_mul_sqrt_succ_sub_one hI_card1
      _ = (2 * Real.sqrt ((I.card : ℝ) + 1) - 2) * Real.sqrt 2 := by ring
      _ ≤ (∑ k ∈ I, (Real.sqrt (k : ℝ))⁻¹) * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_right hI_sum hsqrt2_pos.le
  have hlb_pos : 0 < Real.sqrt (I.card : ℝ) / Real.sqrt 2 := div_pos hsqrtI_pos hsqrt2_pos
  have hnum_nn : 0 ≤ (M / Real.sqrt (2 * σ)) * (θ1 + 1 + Real.log (N : ℝ)) :=
    mul_nonneg (div_nonneg hM_pos.le (Real.sqrt_nonneg _)) (by linarith)
  calc
    (M / Real.sqrt (2 * σ)) * (θ1 + 1 + Real.log (N : ℝ)) / (∑ k ∈ I, (Real.sqrt (k : ℝ))⁻¹)
        ≤ (M / Real.sqrt (2 * σ)) * (θ1 + 1 + Real.log (N : ℝ)) /
            (Real.sqrt (I.card : ℝ) / Real.sqrt 2) :=
      div_le_div_of_nonneg_left hnum_nn hlb_pos hden_lb
    _ = M * (θ1 + 1 + Real.log (N : ℝ)) / (Real.sqrt σ * Real.sqrt (I.card : ℝ)) := by
      rw [Real.sqrt_mul zero_le_two σ]
      have hs2_ne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
      have hsσ_ne : Real.sqrt σ ≠ 0 := hsqrtσ_pos.ne'
      have hsI_ne : Real.sqrt (I.card : ℝ) ≠ 0 := hsqrtI_pos.ne'
      field_simp

/-- **Unconditional worst-case closed-form `m = -1` convergence bound**: for any nonempty productive
index set `I = productiveSteps g ε x N` without any prefix restriction on `I`, lower-bounding each
term `(√k)⁻¹ ≥ (√N)⁻¹` yields
`f xTilde - f xStar ≤ M * √N * (θ1 + 1 + log N) / (√(2 * σ) * |I|)`. -/
theorem remark_alg3_m_neg_one_worst_case {Q : Set E} {ψ f g : E → ℝ} {Mf Mg M σ ε θ1 : ℝ}
    {df dg : ℕ → StrongDual ℝ E} {x : ℕ → E} {N : ℕ} {xStar : E}
    (hN : 1 ≤ N) (hMf : 0 < Mf) (hMg : 0 < Mg) (hM : M = max Mf Mg)
    (hσ : 0 < σ) (hε : 0 ≤ ε)
    (hψ : StrongConvexOn Q σ ψ) (hdiff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hf_conv : ConvexOn ℝ Q f) (hg_conv : ConvexOn ℝ Q g)
    (hxStar_Q : xStar ∈ Q) (hg_xStar : g xStar ≤ 0)
    (hrun : IsFuncConstrMirrorRun Q ψ f g ε (canonicalStepSize σ Mf) (canonicalStepSize σ Mg)
      df dg x N)
    (hdf : ∀ k ∈ productiveSteps g ε x N, ‖df k‖ ≤ Mf)
    (hdg : ∀ k ∈ nonproductiveSteps g ε x N, ‖dg k‖ ≤ Mg)
    (hθ1 : bregmanDivergence ψ xStar (x 1) ≤ θ1)
    (hI_ne : (productiveSteps g ε x N).Nonempty) :
    let I := productiveSteps g ε x N
    let xTilde := funcConstrAvg g ε (canonicalStepSize σ Mf) (-1) x N
    xTilde ∈ Q ∧ g xTilde ≤ ε ∧
      f xTilde - f xStar ≤
        M * Real.sqrt (N : ℝ) * (θ1 + 1 + Real.log (N : ℝ)) /
          (Real.sqrt (2 * σ) * (I.card : ℝ)) := by
  set I := productiveSteps g ε x N
  obtain ⟨hxTilde_Q, hg_xTilde, hf_le⟩ := remark_alg3_m_neg_one hN hMf hMg hM hσ hε hψ hdiff
    hf_conv hg_conv hxStar_Q hg_xStar hrun hdf hdg hθ1 hI_ne
  refine ⟨hxTilde_Q, hg_xTilde, hf_le.trans ?_⟩
  have hM_pos : 0 < M := hMf.trans_le (hM ▸ le_max_left Mf Mg)
  obtain ⟨hx_mem, -⟩ :=
    (isFuncConstrMirrorRun_def Q ψ f g ε (canonicalStepSize σ Mf) (canonicalStepSize σ Mg)
      df dg x N).mp hrun
  have hx1_Q : x 1 ∈ Q := hx_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hθ1_nn : 0 ≤ θ1 :=
    ((by positivity : 0 ≤ (σ / 2) * ‖x 1 - xStar‖ ^ 2).trans
      (bregmanDivergence_ge_half_sigma_norm_sq hψ hxStar_Q hx1_Q (hdiff _ hx1_Q))).trans hθ1
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsqrt2σ_pos : 0 < Real.sqrt (2 * σ) := Real.sqrt_pos.mpr (by positivity)
  have hI_card_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI_ne)
  have hden_lb : (I.card : ℝ) * (Real.sqrt (N : ℝ))⁻¹ ≤ ∑ k ∈ I, (Real.sqrt (k : ℝ))⁻¹ := by
    calc
      (I.card : ℝ) * (Real.sqrt (N : ℝ))⁻¹
          = ∑ _k ∈ I, (Real.sqrt (N : ℝ))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ I, (Real.sqrt (k : ℝ))⁻¹ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1
        have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
        exact inv_anti₀ hsk_pos (Real.sqrt_le_sqrt (Nat.cast_le.mpr hkN))
  have hlb_pos : 0 < (I.card : ℝ) * (Real.sqrt (N : ℝ))⁻¹ :=
    mul_pos hI_card_pos (inv_pos.mpr hsqrtN_pos)
  have hnum_nn : 0 ≤ (M / Real.sqrt (2 * σ)) * (θ1 + 1 + Real.log (N : ℝ)) :=
    mul_nonneg (div_nonneg hM_pos.le hsqrt2σ_pos.le) (by linarith)
  calc
    (M / Real.sqrt (2 * σ)) * (θ1 + 1 + Real.log (N : ℝ)) / (∑ k ∈ I, (Real.sqrt (k : ℝ))⁻¹)
        ≤ (M / Real.sqrt (2 * σ)) * (θ1 + 1 + Real.log (N : ℝ)) /
            ((I.card : ℝ) * (Real.sqrt (N : ℝ))⁻¹) :=
      div_le_div_of_nonneg_left hnum_nn hlb_pos hden_lb
    _ = M * Real.sqrt (N : ℝ) * (θ1 + 1 + Real.log (N : ℝ)) /
          (Real.sqrt (2 * σ) * (I.card : ℝ)) := by
      have hs2σ_ne : Real.sqrt (2 * σ) ≠ 0 := hsqrt2σ_pos.ne'
      have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := hsqrtN_pos.ne'
      have hI_ne_zero : (I.card : ℝ) ≠ 0 := hI_card_pos.ne'
      field_simp

end ComplexityRates

end Papers.arxiv_2401_04754
