module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yufeng Yang, Erin E. Tripp, Yifan Sun, Shaofeng Zou, and Yi Zhou, "Adaptive Gradient Normalization
and Independent Sampling for (Stochastic) Generalized-Smooth Optimization", arXiv:2410.14054 (TMLR
07/2025 camera-ready source), https://arxiv.org/abs/2410.14054. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2410_14054.DeterministicConvergence
public import Papers.arxiv_2410_14054.IANSGDConvergence
public import Papers.arxiv_2410_14054.IANSGDPL
public import Papers.arxiv_2410_14054.PhaseRetrieval

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Global Impossibility (`0 < ρ < 2`), Errata Counterexamples, and Intended-Domain Witnesses

Mathematical analysis of global hypothesis interactions, compiling counterexamples for the errata
in `README.md#formalization-notes`, and joint non-vacuity witnesses on genuine intended-domain
objectives for Yang, Tripp, Sun, Zou, and Zhou, *Adaptive Gradient Normalization and Independent
Sampling for (Stochastic) Generalized-Smooth Optimization* (`arXiv:2410.14054`, TMLR 07/2025
camera-ready source).

## Main declarations

1. **Global impossibility under Assumptions 1 + 2 with `0 < ρ < 2`**
   (`README.md#formalization-notes` Item 1):
   - `Optimization.const_of_isAsymGenSmooth_of_isGenPL_lt_two`: on ANY real Hilbert space `E`
     (without requiring finite dimensionality or properness), any objective `f : E → ℝ` satisfying
     both global asymmetric `(L₀, L₁, α)`-generalized smoothness (Assumption 1) and global
     generalized PŁ geometry with `0 < ρ < 2` (Assumption 2) must be constant
     (`∀ w, f w = ⨅ x, f x`).
2. **Global `ρ = 2` curvature bound and Theorem 1 Case III counterexamples**
   (`README.md#formalization-notes` Item 2):
   - `Optimization.mu_le_add_of_isAsymGenSmooth_of_isGenPL_two`: for any non-constant objective
     satisfying global Assumption 1 `(L₀, L₁, α)` and global Assumption 2 `(μ, 2)`, necessarily
     `μ ≤ L₀ + L₁`.
   - `Optimization.case3_threshold_lt_eps_of_rho_two`: consequently, for `ρ = 2` and any
     `β ∈ (0, 1]`, the Case III superlinear threshold `M = (C * γ) ^ (2 / β)` satisfies
     `M < ε / 256` (so any `T₀` with `Δ_{T₀} < M` already has `Δ_{T₀} ≤ ε`).
   - `Optimization.case3_paper_log_bound_counterexample`: concrete counterexample to Appendix E's
     upper-bounding step `log(M / Δ_{T₀}) ≤ M / Δ_{T₀}` showing that solving
     `ω ^ k * (M / Δ_{T₀}) ≥ log(M / ε)` does not guarantee `M * (Δ_{T₀} / M) ^ (ω ^ k) ≤ ε`.
   - `Optimization.case3_eq9_fresnel_counterexample`: genuine-carrier counterexample on
     `fresnelQuadratic` (`L₀ = 5, L₁ = 1, α = 1, μ = 2, ρ = 2, β = 1, ε = 1 / 10 ≤ min 1 (1/(2μ))`)
     showing that the inner argument of `log (log (...))` in Theorem 1 Case III eq. (9) equals
     `10 / 2401 < 1`, so its inner logarithm is strictly negative.
3. **Intended-domain joint non-vacuity witnesses**:
   - `Optimization.fresnelQuadratic`: nonconvex, non-`L`-smooth (unbounded curvature) objective
     `f(x) = 2 * x ^ 2 + (1 / 2) * ∫ t in 0..x, sin (t ^ 2)` on `ℝ` satisfying global
     `IsAsymGenSmooth 5 1 1` and global `IsGenPL 2 2`, jointly inhabiting Theorem 1 Case III
     (`α = β = 1, ρ = 2`), Theorem 2 (`ianSgd_convergence`), and Lemma 3 (`ianSgd_genPL_descent`).
   - `Optimization.cosQuadratic`: nonconvex objective
     `f(x) = 2 * x ^ 2 + (3 / 2) * (1 - cos (2 * x))` on `ℝ` satisfying global
     `IsAsymGenSmooth 9 1 0` and global `IsGenPL (2 / 5) 2` with `γ ≤ 2 / μ`, jointly inhabiting
     Theorem 1 Case II (`α = β = 0, ρ = 2`).
   - `Optimization.phaseRetrieval_fin2_witness`: explicit nonconvex phase retrieval objective on
     `EuclideanSpace ℝ (Fin 2)` with `α = 2 / 3`.
   - `Optimization.ianSgd_stochastic_witness`: explicit stochastic IAN-SGD system on `E = ℝ`,
     `Ξ = Bool` with uniform probability measure `P` and i.i.d. coordinate streams on
     `Ω = (ℕ × Bool) → Bool` with genuine affine noise `τ₁ = 1 / 4`, `τ₂ = 1`, jointly satisfying
     all hypotheses of Theorem 2 (`ianSgd_convergence`) and Lemma 3 (`ianSgd_genPL_descent`) on
     `fresnelQuadratic`.

## Source correspondence

Read against `main.tex` (compiled section numbering):
- Section 4 Assumption 1 & Section 5 Assumption 2:
  `const_of_isAsymGenSmooth_of_isGenPL_lt_two`, `mu_le_add_of_isAsymGenSmooth_of_isGenPL_two`.
- Section 5 Theorem 1 Case III (lines 317–321, Appendix E lines 1182–1250):
  `case3_threshold_lt_eps_of_rho_two`, `case3_paper_log_bound_counterexample`,
  `case3_eq9_fresnel_counterexample`.
- Joint intended-domain witnesses for Theorem 1 (Cases II & III), Theorem 2, Lemma 3, and
  Appendix C: `fresnelQuadratic_*`, `cosQuadratic_*`, `phaseRetrieval_fin2_witness`,
  `ianSgd_stochastic_witness`.

## Formalization Notes

Documents and formalizes the compiling proofs and counterexamples for
`README.md#formalization-notes`.
-/

@[expose] public section

open Set Metric MeasureTheory ProbabilityTheory Finset
open scoped Gradient RealInnerProductSpace ENNReal

namespace Optimization

/-! ### Part 1: Global impossibility under Assumptions 1 and 2 when `0 < ρ < 2` -/

section GlobalImpossibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One-step ascent along `+∇ f w` using `IsAsymGenSmooth`: at any point `w` with `G = ‖∇ f w‖ > 0`,
taking `t = min 1 G / (2 * (L₀ + L₁)) ≤ 1 / (2 * (L₀ + L₁))` gives a point `w'` with
`‖w' - w‖ = t` and `f w' - f w ≥ (3 / 4) * t * G`. -/
private lemma ascent_step_of_isAsymGenSmooth {L₀ L₁ α : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ α f) {w : E} (hg : ∇ f w ≠ 0) :
    ∃ w' : E, ‖w' - w‖ ≤ 1 / (2 * (L₀ + L₁)) ∧
      f w + (3 / (8 * (L₀ + L₁))) * min (‖∇ f w‖ ^ 2) ‖∇ f w‖ ≤ f w' := by
  have hL : 0 < L₀ + L₁ := add_pos hf.L₀_pos hf.L₁_pos
  set G : ℝ := ‖∇ f w‖
  have hG : 0 < G := norm_pos_iff.2 hg
  set t : ℝ := min 1 G / (2 * (L₀ + L₁))
  have ht_pos : 0 < t := div_pos (lt_min zero_lt_one hG) (by positivity)
  have ht_le : t ≤ 1 / (2 * (L₀ + L₁)) :=
    div_le_div_of_nonneg_right (min_le_left 1 G) (by positivity)
  set u : E := (G⁻¹) • ∇ f w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hG), inv_mul_cancel₀ hG.ne']
  set w' : E := w + t • u
  have hdiff : w' - w = t • u := by simp [w']
  have hnorm_diff : ‖w' - w‖ = t := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu_norm, mul_one]
  have hinner : ⟪∇ f w, w' - w⟫ = t * G := by
    rw [hdiff, inner_smul_right, show u = G⁻¹ • ∇ f w from rfl, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have : G⁻¹ * G ^ 2 = G := by field_simp [hG.ne']
    rw [this]
  have hKt : (L₀ + L₁ * G ^ α) * t ≤ G / 2 := by
    rcases le_total G 1 with hG1 | hG1
    · have hGα : G ^ α ≤ 1 := Real.rpow_le_one hG.le hG1 hf.alpha_nonneg
      have hK : L₀ + L₁ * G ^ α ≤ L₀ + L₁ := by nlinarith [hf.L₁_pos]
      have ht_eq : t = G / (2 * (L₀ + L₁)) := by simp only [t, min_eq_right hG1]
      rw [ht_eq]
      calc (L₀ + L₁ * G ^ α) * (G / (2 * (L₀ + L₁)))
          ≤ (L₀ + L₁) * (G / (2 * (L₀ + L₁))) :=
            mul_le_mul_of_nonneg_right hK (div_nonneg hG.le (by positivity))
        _ = G / 2 := by field_simp [hL.ne']
    · have hGα : G ^ α ≤ G := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hG1 hf.alpha_le_one
      have hK : L₀ + L₁ * G ^ α ≤ (L₀ + L₁) * G := by nlinarith [hf.L₀_pos, hf.L₁_pos]
      have ht_eq : t = 1 / (2 * (L₀ + L₁)) := by simp only [t, min_eq_left hG1]
      rw [ht_eq]
      calc (L₀ + L₁ * G ^ α) * (1 / (2 * (L₀ + L₁)))
          ≤ ((L₀ + L₁) * G) * (1 / (2 * (L₀ + L₁))) :=
            mul_le_mul_of_nonneg_right hK (by positivity)
        _ = G / 2 := by field_simp [hL.ne']
  have hdesc := hf.le_of_descent w' w
  rw [hinner, hnorm_diff] at hdesc
  have hquad : (1 / 2 : ℝ) * (L₀ + L₁ * G ^ α) * t ^ 2 ≤ (1 / 4 : ℝ) * t * G := by
    have hmul := mul_le_mul_of_nonneg_left hKt
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ht_pos.le)
    linarith
  have htG : t * G = min (G ^ 2) G / (2 * (L₀ + L₁)) := by
    simp only [t]
    rcases le_total G 1 with hG1 | hG1
    · rw [min_eq_right hG1, min_eq_left (by nlinarith : G ^ 2 ≤ G)]; ring
    · rw [min_eq_left hG1, min_eq_right (by nlinarith : G ≤ G ^ 2)]; ring
  refine ⟨w', hnorm_diff ▸ ht_le, ?_⟩
  have hfinal : (3 / (8 * (L₀ + L₁))) * min (G ^ 2) G = (3 / 4 : ℝ) * (t * G) := by
    rw [htG]; field_simp [hL.ne']; ring
  linarith

/-- Global quadratic upper bound on `f w - f*` under `IsAsymGenSmooth`: there exists `B > 0` such
that `f w - ⨅ x, f x ≤ B * (1 + ‖w‖) ^ 2` for all `w : E`. -/
private lemma sub_iInf_le_quad {L₀ L₁ α : ℝ} {f : E → ℝ} (hf : IsAsymGenSmooth L₀ L₁ α f) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : E, f w - ⨅ x, f x ≤ B * (1 + ‖w‖) ^ 2 := by
  set K0 : ℝ := L₀ + L₁ * ‖∇ f 0‖ ^ α
  have hK0 : 0 ≤ K0 :=
    add_nonneg hf.L₀_pos.le (mul_nonneg hf.L₁_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
  set B : ℝ := (f 0 - ⨅ x, f x) + ‖∇ f 0‖ + (1 / 2 : ℝ) * K0 + 1
  have hB : 0 < B := by
    have h1 := hf.sub_iInf_nonneg 0
    have h2 := norm_nonneg (∇ f 0)
    change 0 < (f 0 - ⨅ x, f x) + ‖∇ f 0‖ + (1 / 2 : ℝ) * K0 + 1
    linarith
  refine ⟨B, hB, fun w ↦ ?_⟩
  have hdesc := hf.descent w 0
  rw [sub_zero] at hdesc
  have hinner : ⟪∇ f 0, w⟫ ≤ ‖∇ f 0‖ * ‖w‖ := real_inner_le_norm (∇ f 0) w
  have hw1 : ‖w‖ ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
  have hw2 : ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
  have h1sq : (1 : ℝ) ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
  have hgap0 : 0 ≤ f 0 - ⨅ x, f x := hf.sub_iInf_nonneg 0
  have hbound : (f 0 - ⨅ x, f x) + ‖∇ f 0‖ * ‖w‖ + (1 / 2 : ℝ) * K0 * ‖w‖ ^ 2 ≤
      B * (1 + ‖w‖) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left h1sq hgap0
    have h2 := mul_le_mul_of_nonneg_left hw1 (norm_nonneg (∇ f 0))
    have h3 := mul_le_mul_of_nonneg_left hw2 (by positivity : 0 ≤ (1 / 2 : ℝ) * K0)
    have h4 : 0 ≤ (1 + ‖w‖) ^ 2 := sq_nonneg _
    simp only [B]
    linarith
  linarith

/-- No sequence `m : ℕ → ℝ` with `m 0 > 0` and exponential growth `m (k + 1) ≥ (1 + c) * m k`
(`c > 0`) can stay bounded by a quadratic `A * (k + K) ^ 2`. -/
private lemma not_exp_le_quad {c A K : ℝ} {m : ℕ → ℝ} (hc : 0 < c) (hA : 0 < A) (hK : 0 ≤ K)
    (hm0 : 0 < m 0) (hstep : ∀ k, (1 + c) * m k ≤ m (k + 1))
    (hquad : ∀ k, m k ≤ A * ((k : ℝ) + K) ^ 2) : False := by
  have hpow : ∀ k : ℕ, (1 + c) ^ k * m 0 ≤ m k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 + c)
      calc (1 + c) ^ (k + 1) * m 0 = (1 + c) * ((1 + c) ^ k * m 0) := by ring
        _ ≤ (1 + c) * m k := h1
        _ ≤ m (k + 1) := hstep k
  have hcube : ∀ k : ℕ, 3 ≤ k →
      (c ^ 3 / 6) * ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) ≤ (1 + c) ^ k := by
    intro k hk
    have hbin : (Nat.choose k 3 : ℝ) * c ^ 3 ≤ (1 + c) ^ k := by
      rw [add_comm 1 c, add_pow]
      have hmem : 3 ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
      have hsingle := Finset.single_le_sum (f := fun i ↦ c ^ i * 1 ^ (k - i) * (k.choose i : ℝ))
        (fun i _ ↦ by positivity) hmem
      simp only [one_pow, mul_one] at hsingle
      have hsum_eq : ∑ i ∈ Finset.range (k + 1), c ^ i * 1 ^ (k - i) * (k.choose i : ℝ) =
          ∑ i ∈ Finset.range (k + 1), c ^ i * (k.choose i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
      linarith
    have hchoose : (Nat.choose k 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 := by
      have hdesc : k.choose 3 * 6 = k * (k - 1) * (k - 2) := by
        have h1 : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
          simp [Nat.descFactorial_succ]; ring
        have h2 := Nat.descFactorial_eq_factorial_mul_choose k 3
        have h3 : Nat.factorial 3 = 6 := by decide
        rw [h1, h3] at h2
        linarith
      have hcast : (k.choose 3 : ℝ) * 6 = ((k * (k - 1) * (k - 2) : ℕ) : ℝ) := by
        exact_mod_cast hdesc
      have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
      have hsub2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
      push_cast at hcast
      rw [hsub1, hsub2] at hcast
      linarith
    rw [hchoose] at hbin
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max 6 (max K (48 * A / (c ^ 3 * m 0) + 1)))
  have hN6 : (6 : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hNK : K < (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
  have hNbig : 48 * A / (c ^ 3 * m 0) + 1 < (N : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
  have hN3 : 3 ≤ N := by
    have : (3 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this.le
  have hprod : (N : ℝ) ^ 3 / 2 ≤ (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
    have : (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) - (N : ℝ) ^ 3 / 2 =
        (N : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ 2 - 3 * (N : ℝ) + 2) := by ring
    have hq : 0 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ 2 - 3 * (N : ℝ) + 2 := by nlinarith
    nlinarith
  have hlow : (c ^ 3 * m 0 / 12) * (N : ℝ) ^ 3 ≤ m N := by
    have h1 := hcube N hN3
    have h2 : (c ^ 3 / 12) * (N : ℝ) ^ 3 ≤ (1 + c) ^ N := by
      have := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ c ^ 3 / 6)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hm0.le
    exact (by linarith : (c ^ 3 * m 0 / 12) * (N : ℝ) ^ 3 ≤ (1 + c) ^ N * m 0).trans (hpow N)
  have hup : m N ≤ 4 * A * (N : ℝ) ^ 2 := by
    have h1 := hquad N
    have h2 : ((N : ℝ) + K) ^ 2 ≤ (2 * (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have hcomb : (c ^ 3 * m 0 / 12) * (N : ℝ) ^ 3 ≤ 4 * A * (N : ℝ) ^ 2 := hlow.trans hup
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNpos
  have hlin : (c ^ 3 * m 0 / 12) * (N : ℝ) ≤ 4 * A := by nlinarith
  have hdiv : (N : ℝ) ≤ 48 * A / (c ^ 3 * m 0) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith

/-- For `p ∈ (1 / 2, 1)` (corresponding to `p = 1 / ρ` with `1 < ρ < 2`), no positive sequence
`m : ℕ → ℝ` satisfying `m (k + 1) ≥ m k + c * (m k) ^ p` (`c > 0`) can stay bounded by a
quadratic `A * (k + K) ^ 2`. -/
private lemma not_sublinear_superquad_le_quad {p c A K : ℝ} {m : ℕ → ℝ}
    (hp_gt : 1 / 2 < p) (hp_lt : p < 1) (hc : 0 < c) (hA : 0 < A) (hK : 0 ≤ K)
    (hm0 : 0 < m 0) (hstep : ∀ k, m k + c * (m k) ^ p ≤ m (k + 1))
    (hquad : ∀ k, m k ≤ A * ((k : ℝ) + K) ^ 2) : False := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 - p := by linarith
  have hm_pos : ∀ k, 0 < m k := by
    intro k
    induction k with
    | zero => exact hm0
    | succ k ih =>
      have : 0 ≤ c * (m k) ^ p := mul_nonneg hc.le (Real.rpow_nonneg ih.le p)
      linarith [hstep k]
  have hm_mono : ∀ k, m 0 ≤ m k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have : 0 ≤ c * (m k) ^ p := mul_nonneg hc.le (Real.rpow_nonneg (hm_pos k).le p)
      linarith [hstep k]
  set C_lin : ℝ := min ((1 - p) * (2 : ℝ) ^ (-p) * c) (((2 : ℝ) ^ (1 - p) - 1) * (m 0) ^ (1 - p))
  have hC_pos : 0 < C_lin := by
    have h1 : 0 < (1 - p) * (2 : ℝ) ^ (-p) * c :=
      mul_pos (mul_pos hq (Real.rpow_pos_of_pos two_pos (-p))) hc
    have h2 : 0 < ((2 : ℝ) ^ (1 - p) - 1) * (m 0) ^ (1 - p) := by
      have : (1 : ℝ) < (2 : ℝ) ^ (1 - p) := Real.one_lt_rpow one_lt_two hq
      exact mul_pos (by linarith) (Real.rpow_pos_of_pos hm0 _)
    exact lt_min h1 h2
  have hz_step : ∀ k, (m k) ^ (1 - p) + C_lin ≤ (m (k + 1)) ^ (1 - p) := by
    intro k
    set u := m k
    set v := m (k + 1)
    have hu : 0 < u := hm_pos k
    have hv : 0 < v := hm_pos (k + 1)
    have huv : u ≤ v := by
      have : 0 ≤ c * u ^ p := mul_nonneg hc.le (Real.rpow_nonneg hu.le p)
      linarith [hstep k]
    by_cases h2u : v ≤ 2 * u
    · have hderiv : ∀ t ∈ Icc u v,
          HasDerivAt (fun x : ℝ ↦ x ^ (1 - p)) ((1 - p) * t ^ (-p)) t := fun t ht ↦ by
        have htpos : 0 < t := hu.trans_le ht.1
        simpa [show (1 - p : ℝ) - 1 = -p by ring] using
          Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl htpos.ne')
      have hmvt : (1 - p) * v ^ (-p) * (v - u) ≤ v ^ (1 - p) - u ^ (1 - p) := by
        rcases eq_or_lt_of_le huv with heq | hlt
        · rw [heq]; simp
        · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - p))
            (fun t ↦ (1 - p) * t ^ (-p)) hlt
            (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
            (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
          have hξpos : 0 < ξ := hu.trans hξ.1
          have hdiff : v ^ (1 - p) - u ^ (1 - p) = (1 - p) * ξ ^ (-p) * (v - u) := by
            have := (div_eq_iff (sub_ne_zero.2 hlt.ne')).1 hξeq.symm
            linarith
          rw [hdiff]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hq.le) (sub_nonneg.2 huv)
          rw [Real.rpow_neg hv.le, Real.rpow_neg hξpos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hξpos p)
            (Real.rpow_le_rpow hξpos.le hξ.2.le hp0.le)
      have hv_ge : (2 : ℝ) ^ (-p) * u ^ (-p) ≤ v ^ (-p) := by
        rw [← Real.mul_rpow zero_le_two hu.le, Real.rpow_neg (by positivity), Real.rpow_neg hv.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hv p) (Real.rpow_le_rpow hv.le h2u hp0.le)
      have hvu : c * u ^ p ≤ v - u := by linarith [hstep k]
      have hprod : (1 - p) * (2 : ℝ) ^ (-p) * c ≤ (1 - p) * v ^ (-p) * (v - u) := by
        have hu_cancel : u ^ (-p) * u ^ p = 1 := by
          rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
        have h1 : (1 - p) * ((2 : ℝ) ^ (-p) * u ^ (-p)) * (c * u ^ p) ≤
            (1 - p) * v ^ (-p) * (v - u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hv_ge hq.le) hvu (by positivity)
            (mul_nonneg hq.le (Real.rpow_nonneg hv.le _))
        have h2 : (1 - p) * ((2 : ℝ) ^ (-p) * u ^ (-p)) * (c * u ^ p) =
            (1 - p) * (2 : ℝ) ^ (-p) * c * (u ^ (-p) * u ^ p) := by ring
        rw [h2, hu_cancel, mul_one] at h1
        exact h1
      have hmin : C_lin ≤ (1 - p) * (2 : ℝ) ^ (-p) * c := min_le_left _ _
      linarith
    · push Not at h2u
      have hv_pow : (2 : ℝ) ^ (1 - p) * u ^ (1 - p) ≤ v ^ (1 - p) := by
        rw [← Real.mul_rpow zero_le_two hu.le]
        exact Real.rpow_le_rpow (by positivity) h2u.le hq.le
      have hu0_pow : (m 0) ^ (1 - p) ≤ u ^ (1 - p) :=
        Real.rpow_le_rpow hm0.le (hm_mono k) hq.le
      have h2_pos : 0 ≤ (2 : ℝ) ^ (1 - p) - 1 := by
        have := Real.one_le_rpow one_le_two hq.le; linarith
      have hmin : C_lin ≤ ((2 : ℝ) ^ (1 - p) - 1) * (m 0) ^ (1 - p) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_left hu0_pow h2_pos
      linarith
  have hz_lin : ∀ k : ℕ, C_lin * (k : ℝ) ≤ (m k) ^ (1 - p) := by
    intro k
    have hfull : (m 0) ^ (1 - p) + C_lin * (k : ℝ) ≤ (m k) ^ (1 - p) := by
      induction k with
      | zero => simp
      | succ k ih => push_cast; linarith [hz_step k]
    linarith [Real.rpow_pos_of_pos hm0 (1 - p)]
  -- Exponent 1 / (1 - p) > 2 because p > 1/2, so (C_lin * k) ^ (1 / (1 - p)) > 4 * A * k ^ 2
  set δ : ℝ := 1 / (1 - p) - 2
  have hδ : 0 < δ := by
    simp only [δ]
    rw [sub_pos, lt_div_iff₀ hq]
    linarith
  have hδ_pos : 0 < 1 / (1 - p) := div_pos one_pos hq
  set M_req : ℝ := (4 * A / C_lin ^ (1 / (1 - p))) ^ (1 / δ) + 1
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max K M_req))
  have hN1 : (1 : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hNK : K < (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
  have hNM : M_req < (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlow : (C_lin * (N : ℝ)) ^ (1 / (1 - p)) ≤ m N := by
    have h1 := Real.rpow_le_rpow (mul_nonneg hC_pos.le hNpos.le) (hz_lin N) hδ_pos.le
    rwa [← Real.rpow_mul (hm_pos N).le, mul_one_div_cancel hq.ne', Real.rpow_one] at h1
  have hup : m N ≤ 4 * A * (N : ℝ) ^ 2 := by
    have h1 := hquad N
    have h2 : ((N : ℝ) + K) ^ 2 ≤ (2 * (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have hcomb : C_lin ^ (1 / (1 - p)) * (N : ℝ) ^ (1 / (1 - p)) ≤ 4 * A * (N : ℝ) ^ 2 := by
    rw [← Real.mul_rpow hC_pos.le hNpos.le]
    exact hlow.trans hup
  have hN_split : (N : ℝ) ^ (1 / (1 - p)) = (N : ℝ) ^ 2 * (N : ℝ) ^ δ := by
    rw [← Real.rpow_two (N : ℝ), ← Real.rpow_add hNpos]
    congr 1; simp only [δ]; ring
  rw [hN_split] at hcomb
  have hN2pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hNpos
  have hNδ_le : (N : ℝ) ^ δ ≤ 4 * A / C_lin ^ (1 / (1 - p)) := by
    have hCpow : 0 < C_lin ^ (1 / (1 - p)) := Real.rpow_pos_of_pos hC_pos _
    rw [le_div_iff₀ hCpow]
    nlinarith
  have hN_le : (N : ℝ) ≤ (4 * A / C_lin ^ (1 / (1 - p))) ^ (1 / δ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le δ) hNδ_le (div_nonneg zero_le_one hδ.le)
    rwa [← Real.rpow_mul hNpos.le, mul_one_div_cancel hδ.ne', Real.rpow_one] at h1
  simp only [M_req] at hNM
  linarith

private lemma ascent_step_gap_of_isGenPL {L₀ L₁ α μ ρ : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ α f) (hpl : IsGenPL μ ρ f) {w : E}
    (hgw : 0 < f w - ⨅ x, f x) :
    ∃ w' : E, ‖w' - w‖ ≤ 1 / (2 * (L₀ + L₁)) ∧
      (f w - ⨅ x, f x) + (3 / (8 * (L₀ + L₁))) *
        min ((2 * μ * (f w - ⨅ x, f x)) ^ (2 / ρ))
          ((2 * μ * (f w - ⨅ x, f x)) ^ (1 / ρ)) ≤ f w' - ⨅ x, f x := by
  have hgrad_ne : ∇ f w ≠ 0 := fun h0 ↦ by
    have := hpl.sub_iInf_eq_zero_of_gradient_eq_zero (hf.sub_iInf_nonneg w) h0
    linarith
  obtain ⟨w', hw'_dist, hw'_inc⟩ := ascent_step_of_isAsymGenSmooth hf hgrad_ne
  have hpl1 : (2 * μ * (f w - ⨅ x, f x)) ^ (1 / ρ) ≤ ‖∇ f w‖ := by
    have h1 := hpl.mul_rpow_le_norm_gradient_rpow (hf.sub_iInf_nonneg w) (s := 1) zero_le_one
    rwa [Real.rpow_one] at h1
  have hpl2 : (2 * μ * (f w - ⨅ x, f x)) ^ (2 / ρ) ≤ ‖∇ f w‖ ^ 2 := by
    have h1 := hpl.mul_rpow_le_norm_gradient_rpow (hf.sub_iInf_nonneg w) (s := 2) zero_le_two
    rwa [Real.rpow_two] at h1
  have hmin_le := min_le_min hpl2 hpl1
  have hcoeff_nn : 0 ≤ 3 / (8 * (L₀ + L₁)) := by
    have : 0 < L₀ + L₁ := add_pos hf.L₀_pos hf.L₁_pos; positivity
  have hmul := mul_le_mul_of_nonneg_left hmin_le hcoeff_nn
  exact ⟨w', hw'_dist, by linarith⟩

/-- Global impossibility for `0 < ρ < 2`: on any real Hilbert space `E`, any objective `f : E → ℝ`
satisfying both global asymmetric `(L₀, L₁, α)`-generalized smoothness (`IsAsymGenSmooth`) and
global generalized PŁ geometry with `0 < ρ < 2` (`IsGenPL`) must be constant:
`∀ w, f w = ⨅ x, f x`. -/
theorem const_of_isAsymGenSmooth_of_isGenPL_lt_two
    {L₀ L₁ α μ ρ : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ α f) (hpl : IsGenPL μ ρ f) (hρ2 : ρ < 2) :
    ∀ w : E, f w = ⨅ x, f x := by
  intro w_target
  by_contra hne
  have hgap_pos : 0 < f w_target - ⨅ x, f x :=
    lt_of_le_of_ne (hf.sub_iInf_nonneg w_target) (Ne.symm (sub_ne_zero.2 hne))
  set fstar : ℝ := ⨅ x, f x
  set g : E → ℝ := fun w ↦ f w - fstar
  set δ₀ : ℝ := 1 / (2 * (L₀ + L₁))
  have hδ₀ : 0 < δ₀ := div_pos one_pos (by linarith [hf.L₀_pos, hf.L₁_pos])
  set R₀ : ℝ := ‖w_target‖
  -- Build a recursive ascent sequence `seq : ℕ → {w : E // 0 < g w}` directly in `E`
  -- without invoking compactness or properness.
  let nextPt : {w : E // 0 < g w} → {w : E // 0 < g w} := fun p ↦
    let h := ascent_step_gap_of_isGenPL hf hpl p.2
    ⟨h.choose, by
      have h2 := h.choose_spec.2
      have h2μg : 0 < 2 * μ * g p.1 := mul_pos (mul_pos two_pos hpl.mu_pos) p.2
      have hL : 0 < L₀ + L₁ := add_pos hf.L₀_pos hf.L₁_pos
      have hinc : 0 < (3 / (8 * (L₀ + L₁))) *
          min ((2 * μ * g p.1) ^ (2 / ρ)) ((2 * μ * g p.1) ^ (1 / ρ)) :=
        mul_pos (by positivity)
          (lt_min (Real.rpow_pos_of_pos h2μg _) (Real.rpow_pos_of_pos h2μg _))
      linarith [p.2]⟩
  let seq : ℕ → {w : E // 0 < g w} := Nat.rec ⟨w_target, hgap_pos⟩ (fun _ p ↦ nextPt p)
  set m : ℕ → ℝ := fun k ↦ g (seq k).1
  have hm_pos : ∀ k, 0 < m k := fun k ↦ (seq k).2
  have hseq_dist : ∀ k, ‖(seq (k + 1)).1 - (seq k).1‖ ≤ δ₀ := fun k ↦
    (ascent_step_gap_of_isGenPL hf hpl (seq k).2).choose_spec.1
  have hm_step_raw : ∀ k,
      m k + (3 / (8 * (L₀ + L₁))) *
        min ((2 * μ * m k) ^ (2 / ρ)) ((2 * μ * m k) ^ (1 / ρ)) ≤ m (k + 1) := fun k ↦
    (ascent_step_gap_of_isGenPL hf hpl (seq k).2).choose_spec.2
  have hseq_norm : ∀ k : ℕ, ‖(seq k).1‖ ≤ R₀ + (k : ℝ) * δ₀ := by
    intro k
    induction k with
    | zero => simp [seq, R₀]
    | succ k ih =>
      have htri : ‖(seq (k + 1)).1‖ ≤ ‖(seq (k + 1)).1 - (seq k).1‖ + ‖(seq k).1‖ := by
        simpa [sub_add_cancel] using norm_add_le ((seq (k + 1)).1 - (seq k).1) (seq k).1
      have hd := hseq_dist k
      push_cast
      linarith
  obtain ⟨B, hB_pos, hB⟩ := sub_iInf_le_quad hf
  have hm_quad : ∀ k : ℕ, m k ≤ B * (1 + (R₀ + (k : ℝ) * δ₀)) ^ 2 := fun k ↦ by
    have hsq : (1 + ‖(seq k).1‖) ^ 2 ≤ (1 + (R₀ + (k : ℝ) * δ₀)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [hseq_norm k]) 2
    exact (hB (seq k).1).trans (mul_le_mul_of_nonneg_left hsq hB_pos.le)
  have hm_step_le : ∀ k, m k ≤ m (k + 1) := fun k ↦ by
    have h2μ : 0 < 2 * μ * m k := mul_pos (mul_pos two_pos hpl.mu_pos) (hm_pos k)
    have hL : 0 < L₀ + L₁ := add_pos hf.L₀_pos hf.L₁_pos
    have hnn : 0 ≤ (3 / (8 * (L₀ + L₁))) *
        min ((2 * μ * m k) ^ (2 / ρ)) ((2 * μ * m k) ^ (1 / ρ)) :=
      mul_nonneg (by positivity)
        (le_min (Real.rpow_nonneg h2μ.le _) (Real.rpow_nonneg h2μ.le _))
    linarith [hm_step_raw k]
  have hm_mono : Monotone m := monotone_nat_of_le_succ hm_step_le
  set c_init : ℝ := (3 / (8 * (L₀ + L₁))) *
    min ((2 * μ * m 0) ^ (2 / ρ)) ((2 * μ * m 0) ^ (1 / ρ))
  have h2μm0_pos : 0 < 2 * μ * m 0 := mul_pos (mul_pos two_pos hpl.mu_pos) (hm_pos 0)
  have hc_init_pos : 0 < c_init := by
    have hL : 0 < L₀ + L₁ := add_pos hf.L₀_pos hf.L₁_pos
    exact mul_pos (by positivity)
      (lt_min (Real.rpow_pos_of_pos h2μm0_pos _) (Real.rpow_pos_of_pos h2μm0_pos _))
  have hm_lin : ∀ k : ℕ, m 0 + c_init * (k : ℝ) ≤ m k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmk_ge : 2 * μ * m 0 ≤ 2 * μ * m k :=
        mul_le_mul_of_nonneg_left (hm_mono (Nat.zero_le k)) (by linarith [hpl.mu_pos])
      have hmin_mono : min ((2 * μ * m 0) ^ (2 / ρ)) ((2 * μ * m 0) ^ (1 / ρ)) ≤
          min ((2 * μ * m k) ^ (2 / ρ)) ((2 * μ * m k) ^ (1 / ρ)) :=
        min_le_min
          (Real.rpow_le_rpow h2μm0_pos.le hmk_ge (div_nonneg zero_le_two hpl.rho_pos.le))
          (Real.rpow_le_rpow h2μm0_pos.le hmk_ge (div_nonneg zero_le_one hpl.rho_pos.le))
      have hL : 0 < L₀ + L₁ := add_pos hf.L₀_pos hf.L₁_pos
      have hcm := mul_le_mul_of_nonneg_left hmin_mono
        (by positivity : 0 ≤ 3 / (8 * (L₀ + L₁)))
      push_cast
      linarith [hm_step_raw k]
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (max 1 (1 / (2 * μ)) / c_init)
  have hmK₁_ge : max 1 (1 / (2 * μ)) ≤ m K₁ := by
    have h1 := (div_lt_iff₀ hc_init_pos).1 hK₁
    linarith [hm_lin K₁, hm_pos 0]
  set m' : ℕ → ℝ := fun j ↦ m (K₁ + j)
  have hm'_ge1 : ∀ j, 1 ≤ m' j := fun j ↦
    (le_max_left _ _).trans (hmK₁_ge.trans (hm_mono (Nat.le_add_right K₁ j)))
  have hm'_2μ : ∀ j, 1 ≤ 2 * μ * m' j := fun j ↦ by
    have h1 : 1 / (2 * μ) ≤ m' j :=
      (le_max_right _ _).trans (hmK₁_ge.trans (hm_mono (Nat.le_add_right K₁ j)))
    have := (div_le_iff₀ (mul_pos two_pos hpl.mu_pos)).1 h1
    linarith
  set c_step : ℝ := (3 / (8 * (L₀ + L₁))) * (2 * μ) ^ (1 / ρ)
  have hc_step_pos : 0 < c_step :=
    mul_pos (div_pos (by norm_num) (by linarith [hf.L₀_pos, hf.L₁_pos]))
      (Real.rpow_pos_of_pos (mul_pos two_pos hpl.mu_pos) _)
  have hm'_step : ∀ j, m' j + c_step * (m' j) ^ (1 / ρ) ≤ m' (j + 1) := fun j ↦ by
    have hst := hm_step_raw (K₁ + j)
    have h1 : 1 ≤ 2 * μ * m' j := hm'_2μ j
    have hpow_le : (2 * μ * m' j) ^ (1 / ρ) ≤ (2 * μ * m' j) ^ (2 / ρ) :=
      Real.rpow_le_rpow_of_exponent_le h1
        (div_le_div_of_nonneg_right one_le_two hpl.rho_pos.le)
    have hmin_eq : min ((2 * μ * m' j) ^ (2 / ρ)) ((2 * μ * m' j) ^ (1 / ρ)) =
        (2 * μ * m' j) ^ (1 / ρ) := min_eq_right hpow_le
    have hsplit : (2 * μ * m' j) ^ (1 / ρ) = (2 * μ) ^ (1 / ρ) * (m' j) ^ (1 / ρ) :=
      Real.mul_rpow (by linarith [hpl.mu_pos]) (by linarith [hm'_ge1 j])
    change m' j + (3 / (8 * (L₀ + L₁))) *
        min ((2 * μ * m' j) ^ (2 / ρ)) ((2 * μ * m' j) ^ (1 / ρ)) ≤ m' (j + 1) at hst
    rw [hmin_eq, hsplit] at hst
    simp only [c_step]; linarith
  have hm'_quad : ∀ j : ℕ, m' j ≤ (B * δ₀ ^ 2) * ((j : ℝ) + ((1 + R₀) / δ₀ + (K₁ : ℝ))) ^ 2 := by
    intro j
    have hq := hm_quad (K₁ + j)
    have hrew : (1 + (R₀ + ((K₁ + j : ℕ) : ℝ) * δ₀)) ^ 2 =
        δ₀ ^ 2 * ((j : ℝ) + ((1 + R₀) / δ₀ + (K₁ : ℝ))) ^ 2 := by
      push_cast; field_simp [hδ₀.ne']; ring
    rw [hrew] at hq
    simp only [m']
    linarith
  have hA_pos : 0 < B * δ₀ ^ 2 := by positivity
  have hK_nn : 0 ≤ (1 + R₀) / δ₀ + (K₁ : ℝ) := by positivity
  have hm'0_pos : 0 < m' 0 := by linarith [hm'_ge1 0]
  rcases le_or_gt ρ 1 with hρ1 | hρ1
  · have hinv_ge1 : 1 ≤ 1 / ρ := (one_le_div hpl.rho_pos).2 hρ1
    have hexp : ∀ j, (1 + c_step) * m' j ≤ m' (j + 1) := fun j ↦ by
      have h1 : m' j ≤ (m' j) ^ (1 / ρ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (hm'_ge1 j) hinv_ge1
      have h2 := mul_le_mul_of_nonneg_left h1 hc_step_pos.le
      linarith [hm'_step j]
    exact not_exp_le_quad hc_step_pos hA_pos hK_nn hm'0_pos hexp hm'_quad
  · have hp_gt : 1 / 2 < 1 / ρ := by
      rw [div_lt_div_iff₀ two_pos hpl.rho_pos]; linarith
    have hp_lt : 1 / ρ < 1 := (div_lt_one hpl.rho_pos).2 hρ1
    exact not_sublinear_superquad_le_quad hp_gt hp_lt hc_step_pos hA_pos hK_nn hm'0_pos
      hm'_step hm'_quad

/-! ### Part 2: Global `ρ = 2` curvature bound and superlinear-regime counterexamples -/

/-- Curvature bound at `ρ = 2`: for any non-constant objective `f : E → ℝ` satisfying global
asymmetric generalized smoothness (`IsAsymGenSmooth L₀ L₁ α f`) and global quadratic PŁ geometry
(`IsGenPL μ 2 f`), necessarily `μ ≤ L₀ + L₁`. -/
theorem mu_le_add_of_isAsymGenSmooth_of_isGenPL_two {L₀ L₁ α μ : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ α f) (hpl : IsGenPL μ 2 f)
    (hnc : ∃ w₀ : E, f w₀ ≠ ⨅ x, f x) :
    μ ≤ L₀ + L₁ := by
  by_contra hgt
  push Not at hgt
  -- Pick `w` with `0 < f w - fstar ≤ 1 / (4 * (L₀ + L₁))`; then `‖∇ f w‖ ≤ 1` automatically.
  set fstar : ℝ := ⨅ x, f x
  have hL : 0 < L₀ + L₁ := add_pos hf.L₀_pos hf.L₁_pos
  have hgrad_sq_le : ∀ w : E,
      ‖∇ f w‖ ^ 2 ≤ 2 * (L₀ + L₁ * ‖∇ f w‖ ^ α) * (f w - fstar) := fun w ↦ by
    set K : ℝ := L₀ + L₁ * ‖∇ f w‖ ^ α
    have hK : 0 < K := add_pos_of_pos_of_nonneg hf.L₀_pos
      (mul_nonneg hf.L₁_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
    have hdesc := hf.descent (w - K⁻¹ • ∇ f w) w
    have hsub : w - K⁻¹ • ∇ f w - w = -(K⁻¹ • ∇ f w) := by abel
    rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hK)] at hdesc
    have hcalc : -(K⁻¹ * ‖∇ f w‖ ^ 2) + (1 / 2 : ℝ) * K * (K⁻¹ * ‖∇ f w‖) ^ 2 =
        -(1 / 2 : ℝ) * K⁻¹ * ‖∇ f w‖ ^ 2 := by
      field_simp [hK.ne']; ring
    have hlow : fstar ≤ f (w - K⁻¹ • ∇ f w) := ciInf_le hf.bddBelow _
    have h1 : (1 / 2 : ℝ) * K⁻¹ * ‖∇ f w‖ ^ 2 ≤ f w - fstar := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * K)
    have hlhs : 2 * K * ((1 / 2 : ℝ) * K⁻¹ * ‖∇ f w‖ ^ 2) = ‖∇ f w‖ ^ 2 := by
      field_simp [hK.ne']
    linarith
  obtain ⟨w₀, hw₀_ne⟩ := hnc
  have hw₀_pos : 0 < f w₀ - fstar :=
    lt_of_le_of_ne (hf.sub_iInf_nonneg w₀) (Ne.symm (sub_ne_zero.2 hw₀_ne))
  set δ : ℝ := min (f w₀ - fstar) (1 / (4 * (L₀ + L₁)))
  have hδ_pos : 0 < δ := lt_min hw₀_pos (div_pos one_pos (by positivity))
  have hex_w1 : ∃ w₁ : E, f w₁ < fstar + δ / 2 := by
    have hlt : fstar < fstar + δ / 2 := by linarith
    exact exists_lt_of_ciInf_lt hlt
  obtain ⟨w₁, hw₁⟩ := hex_w1
  let φ : ℝ → ℝ := fun t ↦ f (w₁ + t • (w₀ - w₁))
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (hf.differentiable.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hmem_Icc : fstar + δ / 2 ∈ Icc (φ 0) (φ 1) := by
    refine ⟨?_, ?_⟩
    · simp only [φ, zero_smul, add_zero]; exact hw₁.le
    · simp only [φ, one_smul, add_sub_cancel]
      have : δ ≤ f w₀ - fstar := min_le_left _ _
      linarith
  obtain ⟨t, _, ht_eq⟩ := intermediate_value_Icc zero_le_one hφ_cont hmem_Icc
  set w : E := w₁ + t • (w₀ - w₁)
  have hgap_eq : f w - fstar = δ / 2 := by
    have : f w = fstar + δ / 2 := ht_eq
    linarith
  have hgap_le : f w - fstar ≤ 1 / (4 * (L₀ + L₁)) := by
    have : δ ≤ 1 / (4 * (L₀ + L₁)) := min_le_right _ _
    linarith
  have hgrad_le1 : ‖∇ f w‖ ≤ 1 := by
    by_contra h1
    push Not at h1
    have hα : ‖∇ f w‖ ^ α ≤ ‖∇ f w‖ := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1.le hf.alpha_le_one
    have hK : L₀ + L₁ * ‖∇ f w‖ ^ α ≤ (L₀ + L₁) * ‖∇ f w‖ := by
      nlinarith [hf.L₀_pos, hf.L₁_pos]
    have hsq := hgrad_sq_le w
    have h2 : 2 * (L₀ + L₁ * ‖∇ f w‖ ^ α) * (f w - fstar) ≤
        2 * ((L₀ + L₁) * ‖∇ f w‖) * (1 / (4 * (L₀ + L₁))) := by
      have hmul1 : (L₀ + L₁ * ‖∇ f w‖ ^ α) * (f w - fstar) ≤
          ((L₀ + L₁) * ‖∇ f w‖) * (1 / (4 * (L₀ + L₁))) :=
        mul_le_mul hK hgap_le (hf.sub_iInf_nonneg w) (by positivity)
      linarith
    have hsimp : 2 * ((L₀ + L₁) * ‖∇ f w‖) * (1 / (4 * (L₀ + L₁))) = ‖∇ f w‖ / 2 := by
      field_simp [hL.ne']; ring
    rw [hsimp] at h2
    nlinarith
  have hα1 : ‖∇ f w‖ ^ α ≤ 1 := Real.rpow_le_one (norm_nonneg _) hgrad_le1 hf.alpha_nonneg
  have hK1 : L₀ + L₁ * ‖∇ f w‖ ^ α ≤ L₀ + L₁ := by nlinarith [hf.L₁_pos]
  have hpl_w := hpl.mul_sub_iInf_le w
  rw [Real.rpow_two] at hpl_w
  have hsq_w := hgrad_sq_le w
  have hcomb : 2 * μ * (f w - fstar) ≤ 2 * (L₀ + L₁) * (f w - fstar) := by
    have := mul_le_mul_of_nonneg_right hK1 (hf.sub_iInf_nonneg w)
    linarith
  have hgap_pos : 0 < f w - fstar := by linarith
  nlinarith

/-- Threshold ordering at `ρ = 2`: for any non-constant objective satisfying global
`IsAsymGenSmooth L₀ L₁ α f` and `IsGenPL μ 2 f`, and any `β ∈ (0, 1]` and `ε > 0`,
the superlinear threshold `M = (C * γ) ^ (ω / (ω - 1))` satisfies `M < ε / 256`. -/
theorem case3_threshold_lt_eps_of_rho_two {L₀ L₁ α μ β ε : ℝ} {f : E → ℝ}
    (hf : IsAsymGenSmooth L₀ L₁ α f) (hpl : IsGenPL μ 2 f)
    (hnc : ∃ w₀ : E, f w₀ ≠ ⨅ x, f x)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hε : 0 < ε) :
    let γ := anGdStepSize L₀ L₁ μ 2 β ε
    let ω := (2 : ℝ) / (2 - β)
    let C := (2 * μ) ^ ((2 - β) / 2) / 4
    (C * γ) ^ (ω / (ω - 1)) < ε / 256 := by
  intro γ ω C
  have hμL : μ ≤ L₀ + L₁ := mu_le_add_of_isAsymGenSmooth_of_isGenPL_two hf hpl hnc
  have hL : 0 < L₀ + L₁ := add_pos hf.L₀_pos hf.L₁_pos
  have hden_pos : 0 < 8 * (L₀ + L₁) + 1 := by linarith
  have hden4_pos : 0 < 32 * (L₀ + L₁) + 4 := by linarith
  have h2β : 0 < 2 - β := by linarith
  have hω_exp : ω / (ω - 1) = 2 / β := by
    simp only [ω]
    have hne : (2 : ℝ) / (2 - β) - 1 ≠ 0 := by
      have : (2 : ℝ) / (2 - β) - 1 = β / (2 - β) := by field_simp [h2β.ne']; ring
      rw [this]; exact div_ne_zero hβ0.ne' h2β.ne'
    field_simp [h2β.ne', hβ0.ne', hne]
    ring
  have hCγ_eq : C * γ = (2 * μ / (32 * (L₀ + L₁) + 4)) * ε ^ (β / 2) := by
    simp only [C, γ]
    rw [anGdStepSize_def, Real.mul_rpow (by linarith [hpl.mu_pos] : 0 ≤ 2 * μ) hε.le]
    have h2μ_comb : (2 * μ) ^ ((2 - β) / 2) * (2 * μ) ^ (β / 2) = 2 * μ := by
      rw [← Real.rpow_add (mul_pos two_pos hpl.mu_pos)]
      have : (2 - β) / 2 + β / 2 = 1 := by ring
      rw [this, Real.rpow_one]
    have h4den : (4 : ℝ) * (8 * (L₀ + L₁) + 1) = 32 * (L₀ + L₁) + 4 := by ring
    calc (2 * μ) ^ ((2 - β) / 2) / 4 * ((2 * μ) ^ (β / 2) * ε ^ (β / 2) / (8 * (L₀ + L₁) + 1))
        = ((2 * μ) ^ ((2 - β) / 2) * (2 * μ) ^ (β / 2)) / (4 * (8 * (L₀ + L₁) + 1)) *
            ε ^ (β / 2) := by field_simp [hden_pos.ne']
      _ = (2 * μ / (32 * (L₀ + L₁) + 4)) * ε ^ (β / 2) := by rw [h2μ_comb, h4den]
  have hfrac_nn : 0 ≤ 2 * μ / (32 * (L₀ + L₁) + 4) :=
    div_nonneg (mul_nonneg zero_le_two hpl.mu_pos.le) hden4_pos.le
  rw [hω_exp, hCγ_eq, Real.mul_rpow hfrac_nn (Real.rpow_nonneg hε.le _),
    ← Real.rpow_mul hε.le,
    show β / 2 * (2 / β) = 1 by field_simp [hβ0.ne'], Real.rpow_one]
  have hfrac_lt : 2 * μ / (32 * (L₀ + L₁) + 4) < 1 / 16 := by
    rw [div_lt_div_iff₀ hden4_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  have h2divβ : (2 : ℝ) ≤ 2 / β := by
    rw [le_div_iff₀ hβ0]; linarith
  have hpow_lt : (2 * μ / (32 * (L₀ + L₁) + 4)) ^ (2 / β) < (1 / 16 : ℝ) ^ (2 : ℝ) := by
    have h1 : (2 * μ / (32 * (L₀ + L₁) + 4)) ^ (2 / β) < (1 / 16 : ℝ) ^ (2 / β) :=
      Real.rpow_lt_rpow hfrac_nn hfrac_lt (div_pos two_pos hβ0)
    have h2 : (1 / 16 : ℝ) ^ (2 / β) ≤ (1 / 16 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h2divβ
    exact h1.trans_le h2
  have h16sq : (1 / 16 : ℝ) ^ (2 : ℝ) = 1 / 256 := by
    rw [Real.rpow_two]; norm_num
  rw [h16sq] at hpow_lt
  have hmul := mul_lt_mul_of_pos_right hpow_lt hε
  linarith

end GlobalImpossibility

section CaseIIICounterexample

/-- Counterexample showing that replacing `log (M / Δ₀)` by `M / Δ₀` in the superlinear contraction
inequality reverses the required direction: for `ω = 3 / 2`, `M = 1000`, `Δ₀ = 500`, `ε = 1`, and
`k = 4`, `log (M / ε) ≤ ω ^ k * (M / Δ₀)` holds while `ε < M * (Δ₀ / M) ^ (ω ^ k)`. -/
theorem case3_paper_log_bound_counterexample :
    let ω : ℝ := 3 / 2
    let M : ℝ := 1000
    let Δ₀ : ℝ := 500
    let ε : ℝ := 1
    let k : ℕ := 4
    Real.log (M / ε) ≤ ω ^ k * (M / Δ₀) ∧ ε < M * (Δ₀ / M) ^ (ω ^ k) := by
  intro ω M Δ₀ ε k
  have hω4 : ω ^ k = 81 / 16 := by norm_num [ω, k]
  have hlog1000 : Real.log (1000 : ℝ) < 10 := by
    have h1 : (1000 : ℝ) < Real.exp 10 := by
      have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
      have hpow : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
        pow_lt_pow_left₀ he2 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    have := Real.log_lt_log (by norm_num) h1
    rwa [Real.log_exp] at this
  constructor
  · simp only [M, Δ₀, ε, div_one]
    rw [hω4]
    norm_num
    linarith
  · simp only [M, Δ₀, ε]
    rw [hω4]
    have hhalf_eq : (500 / 1000 : ℝ) = 1 / 2 := by norm_num
    rw [hhalf_eq]
    have hpow_ge : (1 / 2 : ℝ) ^ (6 : ℝ) ≤ (1 / 2 : ℝ) ^ (81 / 16 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h6 : (1 / 2 : ℝ) ^ (6 : ℝ) = 1 / 64 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    linarith

end CaseIIICounterexample

/-! ### Part 3: Intended-domain joint non-vacuity witnesses -/

section Witnesses

/-- Nonconvex, non-`L`-smooth (unbounded curvature) objective on `ℝ`:
`fresnelQuadratic x = 2 * x ^ 2 + (1 / 2) * ∫ t in 0..x, Real.sin (t ^ 2)`.
Its derivative is `4 * x + (1 / 2) * sin (x ^ 2)` and its second derivative is
`4 + x * cos (x ^ 2)`, which is both unbounded and takes arbitrarily negative values. -/
noncomputable def fresnelQuadratic (x : ℝ) : ℝ :=
  2 * x ^ 2 + (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, Real.sin (t ^ 2)

/-- Definitional unfolding of `Optimization.fresnelQuadratic`. -/
theorem fresnelQuadratic_def (x : ℝ) :
    fresnelQuadratic x = 2 * x ^ 2 + (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..x, Real.sin (t ^ 2) := rfl

/-- Exact derivative of `fresnelQuadratic`: `f'(x) = 4 * x + (1 / 2) * sin (x ^ 2)`. -/
theorem hasDerivAt_fresnelQuadratic (x : ℝ) :
    HasDerivAt fresnelQuadratic (4 * x + (1 / 2 : ℝ) * Real.sin (x ^ 2)) x := by
  have hcont : Continuous (fun t : ℝ ↦ Real.sin (t ^ 2)) :=
    Real.continuous_sin.comp (continuous_pow 2)
  have hint : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, Real.sin (t ^ 2)) (Real.sin (x ^ 2)) x :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter volume (nhds x)) hcont.continuousAt
  have hquad : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 2) (4 * x) x := by
    simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using
      ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).congr_deriv (by ring)
  exact hquad.add (hint.const_mul (1 / 2 : ℝ))

/-- Exact gradient of `fresnelQuadratic` on `ℝ`. -/
@[simp]
theorem gradient_fresnelQuadratic (x : ℝ) :
    ∇ fresnelQuadratic x = 4 * x + (1 / 2 : ℝ) * Real.sin (x ^ 2) := by
  have h := (hasDerivAt_fresnelQuadratic x).hasFDerivAt
  have hgrad : HasGradientAt fresnelQuadratic (4 * x + (1 / 2 : ℝ) * Real.sin (x ^ 2)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h.congr_fderiv ?_
    ext
    simp [mul_comm]
  exact hgrad.gradient

/-- Value of `fresnelQuadratic` at `0`. -/
@[simp]
theorem fresnelQuadratic_zero : fresnelQuadratic 0 = 0 := by
  simp [fresnelQuadratic]

/-- Global two-sided quadratic sandwich:
`(3 / 2) * x ^ 2 ≤ fresnelQuadratic x ≤ (5 / 2) * x ^ 2`. -/
theorem fresnelQuadratic_bounds (x : ℝ) :
    (3 / 2 : ℝ) * x ^ 2 ≤ fresnelQuadratic x ∧ fresnelQuadratic x ≤ (5 / 2 : ℝ) * x ^ 2 := by
  have hsin_le : ∀ t : ℝ, |Real.sin (t ^ 2)| ≤ min 1 (t ^ 2) := fun t ↦
    le_min (Real.abs_sin_le_one _) (by
      have := Real.abs_sin_le_abs (x := t ^ 2)
      rwa [abs_of_nonneg (sq_nonneg t)] at this)
  have habs_int : |∫ t in (0 : ℝ)..x, Real.sin (t ^ 2)| ≤ x ^ 2 := by
    by_cases hx1 : |x| ≤ 1
    · have hpt : ∀ t ∈ uIoc (0 : ℝ) x, ‖Real.sin (t ^ 2)‖ ≤ x ^ 2 := fun t ht ↦ by
        rw [Real.norm_eq_abs]
        have ht_le : |t| ≤ |x| := by
          rcases le_total 0 x with hx0 | hx0
          · rw [uIoc_of_le hx0] at ht
            rw [abs_of_nonneg ht.1.le, abs_of_nonneg hx0]; exact ht.2
          · rw [uIoc_of_ge hx0] at ht
            rw [abs_of_nonpos ht.2, abs_of_nonpos hx0]; linarith [ht.1]
        have hsq : t ^ 2 ≤ x ^ 2 := by
          rw [← sq_abs t, ← sq_abs x]
          exact pow_le_pow_left₀ (abs_nonneg _) ht_le 2
        exact ((hsin_le t).trans (min_le_right _ _)).trans hsq
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero] at hnorm
      have hmul : x ^ 2 * |x| ≤ x ^ 2 := mul_le_of_le_one_right (sq_nonneg x) hx1
      linarith
    · push Not at hx1
      have hpt : ∀ t ∈ uIoc (0 : ℝ) x, ‖Real.sin (t ^ 2)‖ ≤ 1 := fun t _ ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [Real.norm_eq_abs, sub_zero, one_mul] at hnorm
      have hsq : |x| ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith
      linarith
  have hlo := (abs_le.1 habs_int).1
  have hhi := (abs_le.1 habs_int).2
  simp only [fresnelQuadratic]
  constructor <;> linarith

/-- Global infimum of `fresnelQuadratic` is `0`. -/
@[simp]
theorem iInf_fresnelQuadratic : (⨅ x : ℝ, fresnelQuadratic x) = 0 := by
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow (range fresnelQuadratic) :=
      ⟨0, fun y hy ↦ by
        rcases hy with ⟨x, rfl⟩
        linarith [(fresnelQuadratic_bounds x).1, sq_nonneg x]⟩
    simpa [fresnelQuadratic_zero] using ciInf_le hbdd 0
  · exact le_ciInf fun x ↦ by linarith [(fresnelQuadratic_bounds x).1, sq_nonneg x]

private lemma abs_sin_sq_le_abs (y : ℝ) : |Real.sin (y ^ 2)| ≤ |y| := by
  by_cases hy1 : |y| ≤ 1
  · have h1 := Real.abs_sin_le_abs (x := y ^ 2)
    rw [abs_of_nonneg (sq_nonneg y)] at h1
    have h2 : y ^ 2 ≤ |y| := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    exact h1.trans h2
  · push Not at hy1
    exact (Real.abs_sin_le_one _).trans hy1.le

private lemma seven_halves_abs_le_grad_fresnel (y : ℝ) :
    (7 / 2 : ℝ) * |y| ≤ |4 * y + (1 / 2 : ℝ) * Real.sin (y ^ 2)| := by
  have hsin_y : |Real.sin (y ^ 2)| ≤ |y| := abs_sin_sq_le_abs y
  have htri : |4 * y| - |(1 / 2 : ℝ) * Real.sin (y ^ 2)| ≤
      |4 * y + (1 / 2 : ℝ) * Real.sin (y ^ 2)| := by
    simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub (4 * y) (-((1 / 2 : ℝ) * Real.sin (y ^ 2)))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
  linarith

/-- Global asymmetric `(5, 1, 1)`-generalized smoothness of `fresnelQuadratic`. -/
theorem fresnelQuadratic_isAsymGenSmooth : IsAsymGenSmooth 5 1 1 fresnelQuadratic := by
  have hdiff : Differentiable ℝ fresnelQuadratic := fun x ↦
    (hasDerivAt_fresnelQuadratic x).differentiableAt
  have hbdd : BddBelow (range fresnelQuadratic) :=
    ⟨0, fun y hy ↦ by
      rcases hy with ⟨x, rfl⟩
      linarith [(fresnelQuadratic_bounds x).1, sq_nonneg x]⟩
  refine ⟨hdiff, hbdd, by norm_num, by norm_num, by norm_num, by norm_num, fun x y ↦ ?_⟩
  rw [gradient_fresnelQuadratic, gradient_fresnelQuadratic, Real.rpow_one, one_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have hy_grad : (7 / 2 : ℝ) * |y| ≤ |4 * y + (1 / 2 : ℝ) * Real.sin (y ^ 2)| :=
    seven_halves_abs_le_grad_fresnel y
  have hsplit : |4 * x + (1 / 2 : ℝ) * Real.sin (x ^ 2) -
        (4 * y + (1 / 2 : ℝ) * Real.sin (y ^ 2))| ≤
      4 * |x - y| + (1 / 2 : ℝ) * |Real.sin (x ^ 2) - Real.sin (y ^ 2)| := by
    have heq : 4 * x + (1 / 2 : ℝ) * Real.sin (x ^ 2) - (4 * y + (1 / 2 : ℝ) * Real.sin (y ^ 2)) =
        4 * (x - y) + (1 / 2 : ℝ) * (Real.sin (x ^ 2) - Real.sin (y ^ 2)) := by ring
    rw [heq]
    calc |4 * (x - y) + (1 / 2 : ℝ) * (Real.sin (x ^ 2) - Real.sin (y ^ 2))|
        ≤ |4 * (x - y)| + |(1 / 2 : ℝ) * (Real.sin (x ^ 2) - Real.sin (y ^ 2))| := abs_add_le _ _
      _ = 4 * |x - y| + (1 / 2 : ℝ) * |Real.sin (x ^ 2) - Real.sin (y ^ 2)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  by_cases hxy : 1 ≤ |x - y|
  · have hsin_diff : |Real.sin (x ^ 2) - Real.sin (y ^ 2)| ≤ 2 * |x - y| := by
      have h1 : |Real.sin (x ^ 2) - Real.sin (y ^ 2)| ≤ 2 := by
        have := abs_sub (Real.sin (x ^ 2)) (Real.sin (y ^ 2))
        linarith [Real.abs_sin_le_one (x ^ 2), Real.abs_sin_le_one (y ^ 2)]
      linarith
    have hnn : 0 ≤ |4 * y + (1 / 2 : ℝ) * Real.sin (y ^ 2)| * |x - y| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  · push Not at hxy
    have hsin_lip : |Real.sin (x ^ 2) - Real.sin (y ^ 2)| ≤ |x ^ 2 - y ^ 2| :=
      Real.abs_sin_sub_sin_le (x ^ 2) (y ^ 2)
    have hsq_diff : |x ^ 2 - y ^ 2| ≤ (2 * |y| + 1) * |x - y| := by
      rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, abs_mul]
      have hsum : |x + y| ≤ 2 * |y| + 1 := by
        have h1 : |x + y| = |(x - y) + 2 * y| := by congr 1; ring
        rw [h1]
        have h2 := abs_add_le (x - y) (2 * y)
        have h2y : |2 * y| = 2 * |y| := by rw [abs_mul, abs_of_pos two_pos]
        linarith
      exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
    have hbound_coeff : (1 / 2 : ℝ) * (2 * |y| + 1) ≤
        1 + |4 * y + (1 / 2 : ℝ) * Real.sin (y ^ 2)| := by
      have hy0 : 0 ≤ |y| := abs_nonneg y
      linarith
    have hmul := mul_le_mul_of_nonneg_right hbound_coeff (abs_nonneg (x - y))
    linarith

/-- Global generalized PŁ geometry (`μ = 2, ρ = 2`) of `fresnelQuadratic`. -/
theorem fresnelQuadratic_isGenPL : IsGenPL 2 2 fresnelQuadratic := by
  refine ⟨by norm_num, by norm_num, le_rfl, fun x ↦ ?_⟩
  rw [iInf_fresnelQuadratic, sub_zero, gradient_fresnelQuadratic, Real.rpow_two, Real.norm_eq_abs,
    sq_abs]
  have hgrad_low : (7 / 2 : ℝ) * |x| ≤ |4 * x + (1 / 2 : ℝ) * Real.sin (x ^ 2)| :=
    seven_halves_abs_le_grad_fresnel x
  have hsq_low : (49 / 4 : ℝ) * x ^ 2 ≤ (4 * x + (1 / 2 : ℝ) * Real.sin (x ^ 2)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hgrad_low 2
    rw [sq_abs, mul_pow, sq_abs] at h1
    linarith
  have hup := (fresnelQuadratic_bounds x).2
  linarith [sq_nonneg x]

/-- `fresnelQuadratic` is NOT globally `L`-smooth for any `L : ℝ` (confirming it lies strictly
outside classical `L`-smooth optimization). -/
theorem fresnelQuadratic_not_lipschitzGrad :
    ∀ L : ℝ, ∃ x y : ℝ, L * |x - y| < |∇ fresnelQuadratic x - ∇ fresnelQuadratic y| := by
  intro L
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (((|L| + 4) * Real.pi) ^ 2))
  have hm1 : (1 : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hmL : ((|L| + 4) * Real.pi) ^ 2 < (m : ℝ) := (le_max_right _ _).trans_lt hm
  set x' : ℝ := Real.sqrt (2 * Real.pi * (m : ℝ) + Real.pi / 2)
  set y' : ℝ := Real.sqrt (2 * Real.pi * (m : ℝ))
  have hx'2 : x' ^ 2 = 2 * Real.pi * (m : ℝ) + Real.pi / 2 := Real.sq_sqrt (by positivity)
  have hy'2 : y' ^ 2 = 2 * Real.pi * (m : ℝ) := Real.sq_sqrt (by positivity)
  have hy'_pos : 0 < y' := Real.sqrt_pos.2 (by positivity)
  have hx'_gt : y' < x' := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hsin_x' : Real.sin (x' ^ 2) = 1 := by
    rw [hx'2, show 2 * Real.pi * (m : ℝ) + Real.pi / 2 = Real.pi / 2 + (m : ℝ) * (2 * Real.pi) by
      ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin_y' : Real.sin (y' ^ 2) = 0 := by
    rw [hy'2, show 2 * Real.pi * (m : ℝ) = 0 + (m : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  have hdiff' : x' - y' = (Real.pi / 2) / (x' + y') := by
    have hpos : 0 < x' + y' := by linarith
    rw [eq_div_iff hpos.ne']
    have : (x' - y') * (x' + y') = x' ^ 2 - y' ^ 2 := by ring
    rw [this, hx'2, hy'2]; ring
  have hy'_gt : (|L| + 4) * Real.pi < y' := by
    have hsq_lt : ((|L| + 4) * Real.pi) ^ 2 < y' ^ 2 := by
      rw [hy'2]; nlinarith [Real.pi_gt_three]
    have hnn : 0 ≤ (|L| + 4) * Real.pi := by positivity
    nlinarith [sq_nonneg (y' - (|L| + 4) * Real.pi)]
  refine ⟨x', y', ?_⟩
  rw [gradient_fresnelQuadratic, gradient_fresnelQuadratic, hsin_x', hsin_y',
    abs_of_pos (sub_pos.2 hx'_gt)]
  have hgrad_diff : 4 * x' + (1 / 2 : ℝ) * 1 - (4 * y' + (1 / 2 : ℝ) * 0) =
      4 * (x' - y') + 1 / 2 := by ring
  rw [hgrad_diff, abs_of_pos (by linarith)]
  have hxy_small : (|L| + 4) * (x' - y') < 1 / 2 := by
    rw [hdiff']
    have hpos : 0 < x' + y' := by linarith
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    nlinarith [abs_nonneg L]
  have hL_le : L * (x' - y') ≤ |L| * (x' - y') :=
    mul_le_mul_of_nonneg_right (le_abs_self L) (sub_pos.2 hx'_gt).le
  linarith

/-- `fresnelQuadratic` is NOT convex on `ℝ` (`∇ f` is non-monotone: `∃ x < y, ∇ f y < ∇ f x`). -/
theorem fresnelQuadratic_not_monotone_gradient :
    ∃ x y : ℝ, x < y ∧ ∇ fresnelQuadratic y < ∇ fresnelQuadratic x := by
  set x : ℝ := Real.sqrt (200 * Real.pi + Real.pi / 2)
  set y : ℝ := Real.sqrt (200 * Real.pi + 3 * Real.pi / 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx2 : x ^ 2 = 200 * Real.pi + Real.pi / 2 := Real.sq_sqrt (by positivity)
  have hy2 : y ^ 2 = 200 * Real.pi + 3 * Real.pi / 2 := Real.sq_sqrt (by positivity)
  have hxy : x < y := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hsin_x : Real.sin (x ^ 2) = 1 := by
    rw [hx2, show 200 * Real.pi + Real.pi / 2 = Real.pi / 2 + ((100 : ℕ) : ℝ) * (2 * Real.pi) by
      norm_num; ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin_y : Real.sin (y ^ 2) = -1 := by
    rw [hy2,
      show 200 * Real.pi + 3 * Real.pi / 2 =
        (Real.pi / 2 + Real.pi) + ((100 : ℕ) : ℝ) * (2 * Real.pi) by norm_num; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  have hx_ge : 20 < x := by
    have : (20 : ℝ) ^ 2 < x ^ 2 := by rw [hx2]; linarith [Real.pi_gt_three]
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    nlinarith
  have hdiff : y - x < 1 / 4 := by
    have hpos : 0 < y + x := by linarith
    have hprod : (y - x) * (y + x) = Real.pi := by
      have : (y - x) * (y + x) = y ^ 2 - x ^ 2 := by ring
      rw [this, hx2, hy2]; ring
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    nlinarith
  refine ⟨x, y, hxy, ?_⟩
  rw [gradient_fresnelQuadratic, gradient_fresnelQuadratic, hsin_x, hsin_y]
  linarith

/-- Genuine-carrier counterexample to the iterated-logarithm expression in the superlinear regime:
on the nonconvex, non-`L`-smooth objective `fresnelQuadratic` (which satisfies global
`IsAsymGenSmooth 5 1 1` and global `IsGenPL 2 2`), taking `β = 1` and valid target accuracy
`ε = 1 / 10` (`0 < ε ≤ min 1 (1 / (2 * μ))` and `anGdStepSize ≤ 2 / μ`), the inner argument
`(2 * μ) ^ (2 / (ρ + β - 2)) / ((32 * (L₀ + L₁) + 4) ^ (ρ / (ρ + β - 2)) * ε)` equals
`10 / 2401 < 1`, so its inner logarithm is strictly negative. -/
theorem case3_eq9_fresnel_counterexample :
    let L₀ : ℝ := 5
    let L₁ : ℝ := 1
    let α : ℝ := 1
    let μ : ℝ := 2
    let ρ : ℝ := 2
    let β : ℝ := 1
    let ε : ℝ := 1 / 10
    IsAsymGenSmooth L₀ L₁ α fresnelQuadratic ∧
    IsGenPL μ ρ fresnelQuadratic ∧
    0 < ε ∧ ε ≤ min 1 (1 / (2 * μ)) ∧
    anGdStepSize L₀ L₁ μ ρ β ε ≤ 2 / μ ∧
    Real.log ((2 * μ) ^ (2 / (ρ + β - 2)) /
      ((32 * (L₀ + L₁) + 4) ^ (ρ / (ρ + β - 2)) * ε)) < 0 := by
  intro L₀ L₁ α μ ρ β ε
  refine ⟨fresnelQuadratic_isAsymGenSmooth, fresnelQuadratic_isGenPL, by norm_num [ε], ?_, ?_, ?_⟩
  · norm_num [μ, ε]
  · rw [anGdStepSize_def]
    have hpow : (2 * μ * ε) ^ (β / ρ) ≤ 1 :=
      Real.rpow_le_one (by norm_num [μ, ε]) (by norm_num [μ, ε]) (by norm_num [β, ρ])
    have hden : (0 : ℝ) < 8 * (L₀ + L₁) + 1 := by norm_num [L₀, L₁]
    have h1 : (2 * μ * ε) ^ (β / ρ) / (8 * (L₀ + L₁) + 1) ≤ 1 / (8 * (L₀ + L₁) + 1) :=
      div_le_div_of_nonneg_right hpow hden.le
    have h2 : 1 / (8 * (L₀ + L₁) + 1) ≤ 2 / μ := by norm_num [L₀, L₁, μ]
    exact h1.trans h2
  · have harg : (2 * μ) ^ (2 / (ρ + β - 2)) /
        ((32 * (L₀ + L₁) + 4) ^ (ρ / (ρ + β - 2)) * ε) = 10 / 2401 := by
      simp only [L₀, L₁, μ, ρ, β, ε]
      norm_num [Real.rpow_two]
    rw [harg]
    exact Real.log_neg (by norm_num) (by norm_num)

/-- Nonconvex objective on `ℝ` inhabiting the linear-convergence regime (`α = β = 0`, `ρ = 2`):
`cosQuadratic x = 2 * x ^ 2 + (3 / 2) * (1 - cos (2 * x))`.
Its derivative is `4 * x + 3 * sin (2 * x)` and its second derivative is `4 + 6 * cos (2 * x)`,
which takes negative values near `x = π / 2` (confirming nonconvexity). -/
noncomputable def cosQuadratic (x : ℝ) : ℝ :=
  2 * x ^ 2 + (3 / 2 : ℝ) * (1 - Real.cos (2 * x))

/-- Definitional unfolding of `Optimization.cosQuadratic`. -/
theorem cosQuadratic_def (x : ℝ) :
    cosQuadratic x = 2 * x ^ 2 + (3 / 2 : ℝ) * (1 - Real.cos (2 * x)) := rfl

/-- Exact derivative of `cosQuadratic`: `f'(x) = 4 * x + 3 * sin (2 * x)`. -/
theorem hasDerivAt_cosQuadratic (x : ℝ) :
    HasDerivAt cosQuadratic (4 * x + 3 * Real.sin (2 * x)) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 2) (4 * x) x := by
    simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using
      ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (2 * u)) (-Real.sin (2 * x) * 2) x :=
    (Real.hasDerivAt_cos (2 * x)).comp x h2
  have h3 : HasDerivAt (fun u : ℝ ↦ (3 / 2 : ℝ) * (1 - Real.cos (2 * u)))
      (3 * Real.sin (2 * x)) x := by
    have := ((hasDerivAt_const x (1 : ℝ)).sub hcos).const_mul (3 / 2 : ℝ)
    exact this.congr_deriv (by ring)
  exact h1.add h3

/-- Exact gradient of `cosQuadratic` on `ℝ`. -/
@[simp]
theorem gradient_cosQuadratic (x : ℝ) :
    ∇ cosQuadratic x = 4 * x + 3 * Real.sin (2 * x) := by
  have h := (hasDerivAt_cosQuadratic x).hasFDerivAt
  have hgrad : HasGradientAt cosQuadratic (4 * x + 3 * Real.sin (2 * x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h.congr_fderiv ?_
    ext
    simp [mul_comm]
  exact hgrad.gradient

/-- Value of `cosQuadratic` at `0`. -/
@[simp]
theorem cosQuadratic_zero : cosQuadratic 0 = 0 := by
  simp [cosQuadratic]

/-- Global infimum of `cosQuadratic` is `0`. -/
@[simp]
theorem iInf_cosQuadratic : (⨅ x : ℝ, cosQuadratic x) = 0 := by
  have hnn : ∀ x : ℝ, 0 ≤ cosQuadratic x := fun x ↦ by
    simp only [cosQuadratic]
    have hc : Real.cos (2 * x) ≤ 1 := Real.cos_le_one (2 * x)
    nlinarith [sq_nonneg x]
  refine le_antisymm ?_ (le_ciInf hnn)
  have hbdd : BddBelow (range cosQuadratic) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hnn x⟩
  simpa [cosQuadratic_zero] using ciInf_le hbdd 0

/-- Global asymmetric `(9, 1, 0)`-generalized smoothness of `cosQuadratic` (Lipschitz constant
`10 = 9 + 1`, with `α = 0`). -/
theorem cosQuadratic_isAsymGenSmooth : IsAsymGenSmooth 9 1 0 cosQuadratic := by
  have hdiff : Differentiable ℝ cosQuadratic := fun x ↦
    (hasDerivAt_cosQuadratic x).differentiableAt
  have hbdd : BddBelow (range cosQuadratic) := ⟨0, by
    rintro _ ⟨x, rfl⟩
    simp only [cosQuadratic]
    have hc : Real.cos (2 * x) ≤ 1 := Real.cos_le_one (2 * x)
    nlinarith [sq_nonneg x]⟩
  refine ⟨hdiff, hbdd, by norm_num, by norm_num, le_rfl, zero_le_one, fun x y ↦ ?_⟩
  rw [gradient_cosQuadratic, gradient_cosQuadratic, Real.rpow_zero, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hsin : |Real.sin (2 * x) - Real.sin (2 * y)| ≤ 2 * |x - y| := by
    have h1 := Real.abs_sin_sub_sin_le (2 * x) (2 * y)
    have h2 : |2 * x - 2 * y| = 2 * |x - y| := by
      rw [show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul, abs_of_pos two_pos]
    linarith
  have heq : 4 * x + 3 * Real.sin (2 * x) - (4 * y + 3 * Real.sin (2 * y)) =
      4 * (x - y) + 3 * (Real.sin (2 * x) - Real.sin (2 * y)) := by ring
  rw [heq]
  calc |4 * (x - y) + 3 * (Real.sin (2 * x) - Real.sin (2 * y))|
      ≤ |4 * (x - y)| + |3 * (Real.sin (2 * x) - Real.sin (2 * y))| := abs_add_le _ _
    _ = 4 * |x - y| + 3 * |Real.sin (2 * x) - Real.sin (2 * y)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ (9 + 1) * |x - y| := by linarith

/-- Global quadratic PŁ geometry (`μ = 2 / 5`, `ρ = 2`) of `cosQuadratic`. -/
theorem cosQuadratic_isGenPL : IsGenPL (2 / 5) 2 cosQuadratic := by
  refine ⟨by norm_num, by norm_num, le_rfl, fun x ↦ ?_⟩
  rw [iInf_cosQuadratic, sub_zero, gradient_cosQuadratic, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hf_up : cosQuadratic x ≤ 5 * x ^ 2 := by
    simp only [cosQuadratic]
    have hcos : 1 - Real.cos (2 * x) ≤ 2 * x ^ 2 := by
      have h1 : 1 - Real.cos (2 * x) = 2 * (Real.sin x) ^ 2 := by
        have := Real.cos_two_mul x
        have := Real.sin_sq_add_cos_sq x
        linarith
      have h2 : (Real.sin x) ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs (Real.sin x), ← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
      linarith
    linarith
  have hgrad_low : 4 * x ^ 2 ≤ (4 * x + 3 * Real.sin (2 * x)) ^ 2 := by
    by_cases hx : |x| ≤ 3 / 2
    · -- On `|x| ≤ 3/2 < π/2`, `x` and `sin (2 * x)` share the same sign, so `x * sin (2 * x) ≥ 0`.
      have h2x_lt : |2 * x| < Real.pi := by
        rw [abs_mul, abs_of_pos two_pos]
        linarith [Real.pi_gt_three]
      have hprod_nn : 0 ≤ x * Real.sin (2 * x) := by
        rcases le_total 0 x with hx0 | hx0
        · have h2x_nn : 0 ≤ 2 * x := by linarith
          have h2x_le : 2 * x ≤ Real.pi := by
            rw [abs_of_nonneg h2x_nn] at h2x_lt; exact h2x_lt.le
          exact mul_nonneg hx0 (Real.sin_nonneg_of_nonneg_of_le_pi h2x_nn h2x_le)
        · have h2x_nn : 0 ≤ -(2 * x) := by linarith
          have h2x_le : -(2 * x) ≤ Real.pi := by
            rw [abs_of_nonpos (by linarith : 2 * x ≤ 0)] at h2x_lt; exact h2x_lt.le
          have hsin_le : Real.sin (2 * x) ≤ 0 := by
            have := Real.sin_nonneg_of_nonneg_of_le_pi h2x_nn h2x_le
            rw [Real.sin_neg] at this
            linarith
          exact mul_nonneg_of_nonpos_of_nonpos hx0 hsin_le
      nlinarith [sq_nonneg (Real.sin (2 * x))]
    · push Not at hx
      have htri : 4 * |x| - 3 ≤ |4 * x + 3 * Real.sin (2 * x)| := by
        have h1 := abs_sub_abs_le_abs_sub (4 * x) (-(3 * Real.sin (2 * x)))
        rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
        linarith [Real.abs_sin_le_one (2 * x)]
      have h2 : 2 * |x| ≤ |4 * x + 3 * Real.sin (2 * x)| := by linarith
      have hsq := pow_le_pow_left₀ (by positivity) h2 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      linarith
  linarith

/-- `cosQuadratic` is not convex on `ℝ` (`∇ cosQuadratic` is non-monotone around `π / 2`). -/
theorem cosQuadratic_not_monotone_gradient :
    ∃ x y : ℝ, x < y ∧ ∇ cosQuadratic y < ∇ cosQuadratic x := by
  refine ⟨Real.pi / 2 - Real.pi / 6, Real.pi / 2 + Real.pi / 6, by linarith [Real.pi_pos], ?_⟩
  rw [gradient_cosQuadratic, gradient_cosQuadratic]
  have hsin1 : Real.sin (2 * (Real.pi / 2 - Real.pi / 6)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 2 - Real.pi / 6) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsin2 : Real.sin (2 * (Real.pi / 2 + Real.pi / 6)) = -(Real.sqrt 3 / 2) := by
    rw [show 2 * (Real.pi / 2 + Real.pi / 6) = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]
  rw [hsin1, hsin2]
  have hsqrt3 : (17 / 10 : ℝ) < Real.sqrt 3 := by
    have : ((17 / 10 : ℝ)) ^ 2 < 3 := by norm_num
    have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  linarith

/-- Joint intended-domain witness for `anGd_convergence_case2` (`α = β = 0`, `ρ = 2`):
`cosQuadratic` is nonconvex, satisfies global `IsAsymGenSmooth 9 1 0` and global `IsGenPL (2/5) 2`,
and satisfies `anGdStepSize 9 1 (2/5) 2 0 ε ≤ 2 / (2/5)` for every `ε : ℝ`. -/
theorem cosQuadratic_case2_witness (ε : ℝ) :
    IsAsymGenSmooth 9 1 0 cosQuadratic ∧
    IsGenPL (2 / 5) 2 cosQuadratic ∧
    anGdStepSize 9 1 (2 / 5) 2 0 ε ≤ 2 / (2 / 5 : ℝ) := by
  refine ⟨cosQuadratic_isAsymGenSmooth, cosQuadratic_isGenPL, ?_⟩
  rw [anGdStepSize_def]
  have hzero : (0 : ℝ) / 2 = 0 := zero_div 2
  rw [hzero, Real.rpow_zero]
  norm_num

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: a 2-sample nonconvex phase retrieval
objective on `ℝ²` satisfying the finite-sum symmetric `(L₀, L₁, 2 / 3)`-generalized smoothness
inequality with `aMax = 1` and `yMax = 1`. -/
theorem phaseRetrieval_fin2_witness :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
    let y : Fin 2 → ℝ := fun _ ↦ 1
    ∀ w w' : EuclideanSpace ℝ (Fin 2),
      ‖∇ (phaseRetrievalEmpiricalLoss Finset.univ a y) w -
        ∇ (phaseRetrievalEmpiricalLoss Finset.univ a y) w'‖ ≤
      ‖w - w'‖ *
        (8 + (9 / 2 : ℝ) *
          ∑ i : Fin 2,
            (‖∇ (phaseRetrievalSampleLoss (a i) (y i)) w‖ ^ (2 / 3 : ℝ) +
              ‖∇ (phaseRetrievalSampleLoss (a i) (y i)) w'‖ ^ (2 / 3 : ℝ)) / 2) := by
  intro a y w w'
  have ha : ∀ i ∈ (Finset.univ : Finset (Fin 2)), ‖a i‖ ≤ 1 := fun i _ ↦ by
    simp [a]
  have hy : ∀ i ∈ (Finset.univ : Finset (Fin 2)), |y i| ≤ 1 := fun i _ ↦ by
    simp [y]
  have h := phaseRetrievalEmpirical_norm_gradient_sub_le
    (s := (Finset.univ : Finset (Fin 2))) Finset.univ_nonempty a y 1 1 ha hy w w'
  simpa [Finset.card_univ, Fintype.card_fin] using h

private lemma ianSgd_witness_factor
    {g : Bool → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (γ β A Γ δ w₀ : ℝ) :
    let ξ : ℕ → ((ℕ × Bool) → Bool) → Bool := fun t ω ↦ ω (t, false)
    let ξ' : ℕ → ((ℕ × Bool) → Bool) → Bool := fun t ω ↦ ω (t, true)
    ∀ k : ℕ, ∃ Fk : ((Finset.range k ×ˢ (Finset.univ : Finset Bool)) → Bool) → ℝ,
      Measurable Fk ∧ ∀ ω, ianSgdIterate g γ β A Γ δ w₀ ξ ξ' k ω =
        Fk ((Finset.range k ×ˢ (Finset.univ : Finset Bool)).restrict ω) := by
  intro ξ ξ' k
  let S : ℕ → Finset (ℕ × Bool) := fun n ↦ Finset.range n ×ˢ Finset.univ
  change ∃ Fk : ((S k) → Bool) → ℝ,
    Measurable Fk ∧ ∀ ω, ianSgdIterate g γ β A Γ δ w₀ ξ ξ' k ω = Fk ((S k).restrict ω)
  induction k with
  | zero => exact ⟨fun _ ↦ w₀, measurable_const, fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨Fk, hFk_meas, hFk_eq⟩ := ih
    have hsub : S k ⊆ S (k + 1) := by
      intro p hp
      simp only [S, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hp ⊢
      omega
    have hk_f : (k, false) ∈ S (k + 1) := by simp [S]
    have hk_t : (k, true) ∈ S (k + 1) := by simp [S]
    let prev : ((S (k + 1)) → Bool) → ℝ := fun z ↦ Fk (fun q : S k ↦ z ⟨q.1, hsub q.2⟩)
    have hprev_meas : Measurable prev :=
      hFk_meas.comp (Measurable.of_eval fun q : S k ↦
        measurable_pi_apply (⟨q.1, hsub q.2⟩ : S (k + 1)))
    let Fnext : ((S (k + 1)) → Bool) → ℝ := fun z ↦
      ianSgdStep γ β A Γ δ (g (z ⟨(k, false), hk_f⟩) (prev z))
        (g (z ⟨(k, true), hk_t⟩) (prev z)) (prev z)
    have hFnext_meas : Measurable Fnext := by
      have hg1 : Measurable (fun z : (S (k + 1)) → Bool ↦ g (z ⟨(k, false), hk_f⟩) (prev z)) :=
        hg_meas.comp ((measurable_pi_apply (⟨(k, false), hk_f⟩ : S (k + 1))).prodMk hprev_meas)
      have hg2 : Measurable (fun z : (S (k + 1)) → Bool ↦ g (z ⟨(k, true), hk_t⟩) (prev z)) :=
        hg_meas.comp ((measurable_pi_apply (⟨(k, true), hk_t⟩ : S (k + 1))).prodMk hprev_meas)
      have hnorm : Measurable (fun z ↦ ianSgdNorm A Γ δ (g (z ⟨(k, true), hk_t⟩) (prev z))) :=
        measurable_const.max
          (measurable_const.mul ((measurable_const.mul hg2.norm).add measurable_const))
      exact hprev_meas.sub ((measurable_const.div (hnorm.pow_const β)).smul hg1)
    refine ⟨Fnext, hFnext_meas, fun ω ↦ ?_⟩
    simp only [ianSgdIterate_succ, Fnext, prev, Finset.restrict, ξ, ξ']
    rw [hFk_eq ω]
    rfl

private lemma infinitePi_indepFun_restrict_eval (P : Measure Bool) [IsProbabilityMeasure P]
    (I : Finset (ℕ × Bool)) (j : ℕ × Bool) (hj : j ∉ I) :
    IndepFun (I.restrict : ((ℕ × Bool) → Bool) → (I → Bool)) (fun ω ↦ ω j)
      (Measure.infinitePi (fun _ : ℕ × Bool ↦ P)) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (Finset.measurable_restrict I).aemeasurable
    (measurable_pi_apply j).aemeasurable]
  rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_eval]
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply ((Finset.measurable_restrict I).prodMk (measurable_pi_apply j))
    (hs.prod ht)]
  let J : Finset (ℕ × Bool) := insert j I
  have hI_sub : I ⊆ J := Finset.subset_insert j I
  have hj_mem : j ∈ J := Finset.mem_insert_self j I
  have hpre : (fun ω : (ℕ × Bool) → Bool ↦ (I.restrict ω, ω j)) ⁻¹' (s ×ˢ t) =
      J.restrict ⁻¹' {z : J → Bool |
        (fun q : I ↦ z ⟨q.1, hI_sub q.2⟩) ∈ s ∧ z ⟨j, hj_mem⟩ ∈ t} := by
    ext ω; rfl
  rw [hpre]
  have hprojI : Measurable (fun z : J → Bool ↦ fun q : I ↦ z ⟨q.1, hI_sub q.2⟩) :=
    Measurable.of_eval fun q : I ↦ measurable_pi_apply (⟨q.1, hI_sub q.2⟩ : J)
  have hprojj : Measurable (fun z : J → Bool ↦ z ⟨j, hj_mem⟩) :=
    measurable_pi_apply (⟨j, hj_mem⟩ : J)
  have hset_meas : MeasurableSet {z : J → Bool |
      (fun q : I ↦ z ⟨q.1, hI_sub q.2⟩) ∈ s ∧ z ⟨j, hj_mem⟩ ∈ t} :=
    (hprojI hs).inter (hprojj ht)
  rw [← Measure.map_apply (Finset.measurable_restrict J) hset_meas,
    Measure.infinitePi_map_restrict]
  have hpi_ind : iIndepFun (fun (i : J) (z : J → Bool) ↦ z i) (Measure.pi fun _ : J ↦ P) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  let emb : I ↪ J :=
    ⟨fun q ↦ ⟨q.1, hI_sub q.2⟩, fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  let S_J : Finset J := I.attach.map emb
  have hdisj : Disjoint S_J {⟨j, hj_mem⟩} := by
    rw [Finset.disjoint_singleton_right]
    simp only [S_J, emb, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, not_exists]
    intro x hx hEq
    have : x = j := congrArg Subtype.val hEq
    exact hj (this ▸ hx)
  have hsub_ind := hpi_ind.indepFun_finset S_J {⟨j, hj_mem⟩} hdisj
    (fun i ↦ measurable_pi_apply i)
  have hcomp_ind : IndepFun (fun z : J → Bool ↦ fun q : I ↦ z ⟨q.1, hI_sub q.2⟩)
      (fun z : J → Bool ↦ z ⟨j, hj_mem⟩) (Measure.pi fun _ : J ↦ P) := by
    let φ₁ : (S_J → Bool) → (I → Bool) :=
      fun f q ↦ f ⟨emb q, Finset.mem_map.2 ⟨q, Finset.mem_attach _ _, rfl⟩⟩
    let φ₂ : (({⟨j, hj_mem⟩} : Finset J) → Bool) → Bool :=
      fun f ↦ f ⟨⟨j, hj_mem⟩, Finset.mem_singleton_self _⟩
    have hφ₁ : Measurable φ₁ := Measurable.of_eval fun q : I ↦
      measurable_pi_apply (⟨emb q, Finset.mem_map.2 ⟨q, Finset.mem_attach _ _, rfl⟩⟩ : S_J)
    have hφ₂ : Measurable φ₂ := measurable_pi_apply
      (⟨⟨j, hj_mem⟩, Finset.mem_singleton_self _⟩ : ({⟨j, hj_mem⟩} : Finset J))
    exact hsub_ind.comp hφ₁ hφ₂
  have hmap_pair := (indepFun_iff_map_prod_eq_prod_map_map hprojI.aemeasurable
    hprojj.aemeasurable).1 hcomp_ind
  have hA_eq : (Measure.pi fun _ : J ↦ P).map
      (fun z : J → Bool ↦ fun q : I ↦ z ⟨q.1, hI_sub q.2⟩) = Measure.pi fun _ : I ↦ P := by
    have hcomp_eq : (fun z : J → Bool ↦ fun q : I ↦ z ⟨q.1, hI_sub q.2⟩) ∘
        (J.restrict : ((ℕ × Bool) → Bool) → (J → Bool)) = I.restrict := by
      ext ω q; rfl
    rw [← Measure.infinitePi_map_restrict (μ := fun _ : ℕ × Bool ↦ P) (I := J),
      Measure.map_map hprojI (Finset.measurable_restrict J), hcomp_eq,
      Measure.infinitePi_map_restrict]
  have hB_eq : (Measure.pi fun _ : J ↦ P).map (fun z : J → Bool ↦ z ⟨j, hj_mem⟩) = P :=
    (measurePreserving_eval (fun _ : J ↦ P) ⟨j, hj_mem⟩).map_eq
  have hpre2 : (fun z : J → Bool ↦ ((fun q : I ↦ z ⟨q.1, hI_sub q.2⟩), z ⟨j, hj_mem⟩)) ⁻¹'
      (s ×ˢ t) = {z : J → Bool |
        (fun q : I ↦ z ⟨q.1, hI_sub q.2⟩) ∈ s ∧ z ⟨j, hj_mem⟩ ∈ t} := rfl
  rw [← hpre2, ← Measure.map_apply (hprojI.prodMk hprojj) (hs.prod ht),
    hmap_pair, hA_eq, hB_eq, Measure.prod_prod]

/-- Joint intended-domain stochastic witness for `ianSgd_convergence` and `ianSgd_genPL_descent`
on the nonconvex, non-`L`-smooth objective `fresnelQuadratic : ℝ → ℝ` with affine gradient noise
(`τ₁ = 1 / 4`, `τ₂ = 1`) over `Ξ = Bool` with uniform probability measure `P` and i.i.d. sampling
streams on the product probability space `Ω = (ℕ × Bool) → Bool`. -/
theorem ianSgd_stochastic_witness :
    let P : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let μ : Measure ((ℕ × Bool) → Bool) := Measure.infinitePi (fun _ : ℕ × Bool ↦ P)
    let g : Bool → ℝ → ℝ := fun b w ↦
      if b then (5 / 4 : ℝ) * ∇ fresnelQuadratic w + 1
      else (3 / 4 : ℝ) * ∇ fresnelQuadratic w - 1
    let ξ : ℕ → ((ℕ × Bool) → Bool) → Bool := fun t ω ↦ ω (t, false)
    let ξ' : ℕ → ((ℕ × Bool) → Bool) → Bool := fun t ω ↦ ω (t, true)
    IsProbabilityMeasure P ∧
    IsProbabilityMeasure μ ∧
    IsAsymGenSmooth 5 1 1 fresnelQuadratic ∧
    IsGenPL 2 2 fresnelQuadratic ∧
    IsUnbiasedStochasticGrad P fresnelQuadratic g ∧
    HasAffineGradError P (1 / 4) 1 fresnelQuadratic g ∧
    Measurable (Function.uncurry g) ∧
    (∀ t, Measurable (ξ t)) ∧ (∀ t, Measurable (ξ' t)) ∧
    (∀ t, μ.map (ξ t) = P) ∧ (∀ t, μ.map (ξ' t) = P) ∧
    (∀ (γ β A Γ δ : ℝ) (w₀ : ℝ) (t : ℕ),
      IndepFun (fun ω ↦ (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω, ξ' t ω)) (ξ t) μ ∧
      IndepFun (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t) (ξ' t) μ) := by
  intro P μ g ξ ξ'
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hF_gs := fresnelQuadratic_isAsymGenSmooth
  have hF_pl := fresnelQuadratic_isGenPL
  have hunb : IsUnbiasedStochasticGrad P fresnelQuadratic g := fun w ↦ by
    have hfin_t : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have hfin_f : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have hint_t : Integrable (fun b ↦ g b w) ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      Integrable.of_finite
    have hint_f : Integrable (fun b ↦ g b w) ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      Integrable.of_finite
    simp only [P]
    rw [integral_add_measure hint_t hint_f, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [g, ite_true, Bool.false_eq_true, ite_false, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  have herr : HasAffineGradError P (1 / 4) 1 fresnelQuadratic g := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun w ↦ Filter.Eventually.of_forall fun b ↦ ?_⟩
    have hrew : |g b w - ∇ fresnelQuadratic w| = |(1 / 4 : ℝ) * ∇ fresnelQuadratic w + 1| := by
      cases b
      · simp only [g, Bool.false_eq_true, ite_false]
        rw [show (3 / 4 : ℝ) * ∇ fresnelQuadratic w - 1 - ∇ fresnelQuadratic w =
          -((1 / 4 : ℝ) * ∇ fresnelQuadratic w + 1) by ring, abs_neg]
      · simp only [g, ite_true]
        rw [show (5 / 4 : ℝ) * ∇ fresnelQuadratic w + 1 - ∇ fresnelQuadratic w =
          (1 / 4 : ℝ) * ∇ fresnelQuadratic w + 1 by ring]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hrew]
    calc |(1 / 4 : ℝ) * ∇ fresnelQuadratic w + 1|
        ≤ |(1 / 4 : ℝ) * ∇ fresnelQuadratic w| + |1| := abs_add_le _ _
      _ = (1 / 4 : ℝ) * |∇ fresnelQuadratic w| + 1 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_one]
  have hg_meas : Measurable (Function.uncurry g) := by
    have hg_eq : Function.uncurry g = fun p : Bool × ℝ ↦
        if p.1 then (5 / 4 : ℝ) * ∇ fresnelQuadratic p.2 + 1
        else (3 / 4 : ℝ) * ∇ fresnelQuadratic p.2 - 1 := rfl
    rw [hg_eq]
    have hgrad : Measurable (fun p : Bool × ℝ ↦ ∇ fresnelQuadratic p.2) :=
      hF_gs.continuous_gradient.measurable.comp measurable_snd
    exact Measurable.ite (measurable_fst (MeasurableSet.singleton true))
      ((measurable_const.mul hgrad).add measurable_const)
      ((measurable_const.mul hgrad).sub measurable_const)
  have hξ_meas : ∀ t, Measurable (ξ t) := fun t ↦ measurable_pi_apply (t, false)
  have hξ'_meas : ∀ t, Measurable (ξ' t) := fun t ↦ measurable_pi_apply (t, true)
  have hξ_map : ∀ t, μ.map (ξ t) = P := fun t ↦ Measure.infinitePi_map_eval (fun _ ↦ P) (t, false)
  have hξ'_map : ∀ t, μ.map (ξ' t) = P := fun t ↦ Measure.infinitePi_map_eval (fun _ ↦ P) (t, true)
  have hind_all : ∀ (γ β A Γ δ : ℝ) (w₀ : ℝ) (t : ℕ),
      IndepFun (fun ω ↦ (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω, ξ' t ω)) (ξ t) μ ∧
      IndepFun (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t) (ξ' t) μ := by
    intro γ β A Γ δ w₀ t
    let S : ℕ → Finset (ℕ × Bool) := fun k ↦ Finset.range k ×ˢ Finset.univ
    obtain ⟨Ft, hFt_meas, hFt_eq⟩ := ianSgd_witness_factor hg_meas γ β A Γ δ w₀ t
    constructor
    · let I1 : Finset (ℕ × Bool) := insert (t, true) (S t)
      have hnot : (t, false) ∉ I1 := by simp [I1, S]
      have hind1 := infinitePi_indepFun_restrict_eval P I1 (t, false) hnot
      have hSt_sub : S t ⊆ I1 := Finset.subset_insert _ _
      have ht_mem : (t, true) ∈ I1 := Finset.mem_insert_self _ _
      let G1 : (I1 → Bool) → ℝ × Bool := fun z ↦
        (Ft (fun q : S t ↦ z ⟨q.1, hSt_sub q.2⟩), z ⟨(t, true), ht_mem⟩)
      have hG1_meas : Measurable G1 :=
        (hFt_meas.comp (Measurable.of_eval fun q : S t ↦
          measurable_pi_apply (⟨q.1, hSt_sub q.2⟩ : I1))).prodMk
          (measurable_pi_apply (⟨(t, true), ht_mem⟩ : I1))
      have hcomp := hind1.comp hG1_meas measurable_id
      have hfun_eq : G1 ∘ I1.restrict =
          fun ω ↦ (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω, ξ' t ω) := by
        ext ω
        · exact (hFt_eq ω).symm
        · rfl
      simpa [hfun_eq] using hcomp
    · have hnot : (t, true) ∉ S t := by simp [S]
      have hind2 := infinitePi_indepFun_restrict_eval P (S t) (t, true) hnot
      have hcomp := hind2.comp hFt_meas measurable_id
      have hfun_eq : Ft ∘ (S t).restrict = ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t := by
        ext ω; exact (hFt_eq ω).symm
      simpa [hfun_eq] using hcomp
  exact ⟨hP_prob, hμ_prob, hF_gs, hF_pl, hunb, herr, hg_meas, hξ_meas, hξ'_meas, hξ_map,
    hξ'_map, hind_all⟩

end Witnesses

end Optimization
