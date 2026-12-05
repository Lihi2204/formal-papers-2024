module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaoyuan Zhang, Liang Zhao,
Yingying Yu, Xi Lin, Yifan Chen, Han Zhao, and Qingfu Zhang, "LibMOON: A
Gradient-based MultiObjective OptimizatioN Library in PyTorch",
arXiv:2409.02969 (v1), https://arxiv.org/abs/2409.02969. Original paper
copyright (c) 2024 the author(s), licensed under Creative Commons Attribution
4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2409_02969/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2409_02969.Aggregation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Smooth, Norm-Based, and Augmented Multiobjective Scalarizations

This module formalizes the remaining multiobjective scalarizations and their properties from
Section 3.2 (lines 237–240), Section 4.1 (lines 448–455), and Appendix A.2 (`\label{sec:agg}`,
items 1, 5, 6, 7, and 8; Equations 4, 8, 9, 10, and 11; lines 639–687) of `arXiv:2409.02969v1`:

- **Smooth Tchebycheff and Smooth Modified Tchebycheff (`stcheAgg`, `smtcheAgg`, Appendix A.2
  item 5, Eq. 8)**: strict monotonicity (`isStrictlyDecreasingAgg_stcheAgg`), strict Pareto
  optimality of minimizers (`isEfficient_of_isMinOn_stcheAgg`, `isEfficient_of_isMinOn_smtcheAgg`),
  two-sided uniform log-sum-exp bounds (`tcheAgg_le_stcheAgg`,
  `stcheAgg_le_tcheAgg_add_log_card_div`), convexity preservation (Section 4.1, line 450:
  `convexOn_stcheAgg`, `convexOn_smtcheAgg`), and $C^n$-smoothness preservation (Appendix A.2
  item 5, line 666: `contDiff_stcheAgg`, `contDiff_smtcheAgg`).
- **Euclidean $L^2$ norm (`l2Norm`) and COSMOS (`cosmosAgg`, Appendix A.2 item 1, Eq. 4)**:
  nonnegativity, squaring, vanishing, nonnegative scaling, canonical bridge
  `l2Norm_eq_norm_euclideanSpace` to Mathlib's `EuclideanSpace ℝ ι`, ray evaluation
  (`cosmosAgg_eq_lsAgg_sub_mu_of_pos_smul`), and the improper-penalty counterexample
  `exists_isMinOn_cosmosAgg_not_isWeaklyEfficient` (Section 3.2, lines 239–240).
- **Penalty-Based Intersection (`pbiD1`, `pbiD2`, `pbiAgg`, Appendix A.2 item 6, Eq. 9)**:
  Pythagorean identity (`pbiD1_sq_add_pbiD2_sq`), improper-penalty counterexample
  (`exists_isMinOn_pbiAgg_not_isWeaklyEfficient`), and convex-objective non-convexity counterexample
  `exists_convex_objectives_not_convexOn_pbiAgg` (Section 4.1, line 449).
- **Weighted $p$-norm (`pnormAgg`, Appendix A.2 item 7, Eq. 10) and AASF (`aasfAgg`, Appendix A.2
  item 8, Eq. 11)**: nonnegativity, $p = 1$ reduction to `lsAgg`, strict Pareto optimality
  (`isEfficient_of_isMinOn_pnormAgg`, `isEfficient_of_isMinOn_pnormAgg_one`,
  `isEfficient_of_isMinOn_aasfAgg`), and convexity preservation (`convexOn_aasfAgg`).

## Main declarations

- `Papers.arxiv_2409_02969.stcheAgg`, `Papers.arxiv_2409_02969.smtcheAgg`,
  `Papers.arxiv_2409_02969.isStrictlyDecreasingAgg_stcheAgg`,
  `Papers.arxiv_2409_02969.isEfficient_of_isMinOn_stcheAgg`,
  `Papers.arxiv_2409_02969.isEfficient_of_isMinOn_smtcheAgg`,
  `Papers.arxiv_2409_02969.tcheAgg_le_stcheAgg`,
  `Papers.arxiv_2409_02969.stcheAgg_le_tcheAgg_add_log_card_div`,
  `Papers.arxiv_2409_02969.convexOn_stcheAgg`, `Papers.arxiv_2409_02969.convexOn_smtcheAgg`,
  `Papers.arxiv_2409_02969.contDiff_stcheAgg`, `Papers.arxiv_2409_02969.contDiff_smtcheAgg`.
- `Papers.arxiv_2409_02969.l2Norm`, `Papers.arxiv_2409_02969.l2Norm_eq_norm_euclideanSpace`,
  `Papers.arxiv_2409_02969.cosmosAgg`, `Papers.arxiv_2409_02969.cosmosAgg_zero_mu`,
  `Papers.arxiv_2409_02969.cosmosAgg_eq_lsAgg_sub_mu_of_pos_smul`,
  `Papers.arxiv_2409_02969.exists_isMinOn_cosmosAgg_not_isWeaklyEfficient`.
- `Papers.arxiv_2409_02969.pbiD1`, `Papers.arxiv_2409_02969.pbiD2`,
  `Papers.arxiv_2409_02969.pbiAgg`, `Papers.arxiv_2409_02969.pbiD1_sq_add_pbiD2_sq`,
  `Papers.arxiv_2409_02969.exists_isMinOn_pbiAgg_not_isWeaklyEfficient`,
  `Papers.arxiv_2409_02969.exists_convex_objectives_not_convexOn_pbiAgg`.
- `Papers.arxiv_2409_02969.pnormAgg`,
  `Papers.arxiv_2409_02969.pnormAgg_one_eq_lsAgg_of_nonneg`,
  `Papers.arxiv_2409_02969.isEfficient_of_isMinOn_pnormAgg`,
  `Papers.arxiv_2409_02969.isEfficient_of_isMinOn_pnormAgg_one`,
  `Papers.arxiv_2409_02969.aasfAgg`, `Papers.arxiv_2409_02969.isStrictlyDecreasingAgg_aasfAgg`,
  `Papers.arxiv_2409_02969.isEfficient_of_isMinOn_aasfAgg`,
  `Papers.arxiv_2409_02969.convexOn_aasfAgg`.
-/

public section

namespace Papers.arxiv_2409_02969

open Multiobjective

/-! ### Smooth Tchebycheff and Smooth Modified Tchebycheff (Appendix A.2 item 5) -/

section SmoothTchebycheff

/-- Smooth Tchebycheff aggregation function
`stcheAgg h lam z L θ := (1 / h) * log (∑ i, exp (h * (lam i * (L θ i - z i))))`
with inverse-temperature smoothing parameter `h` (Appendix A.2 item 5, Eq. 8). -/
noncomputable def stcheAgg {U ι : Type*} [Fintype ι] (h : ℝ) (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) : ℝ :=
  (1 / h) * Real.log (∑ i, Real.exp (h * (lam i * (L θ i - z i))))

/-- Definitional equality for `stcheAgg`. -/
theorem stcheAgg_def {U ι : Type*} [Fintype ι] (h : ℝ) (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    stcheAgg h lam z L θ =
      (1 / h) * Real.log (∑ i, Real.exp (h * (lam i * (L θ i - z i)))) := by rfl

/-- Evaluation lemma for `stcheAgg`. -/
@[simp, grind =]
theorem stcheAgg_apply {U ι : Type*} [Fintype ι] (h : ℝ) (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    stcheAgg h lam z L θ =
      (1 / h) * Real.log (∑ i, Real.exp (h * (lam i * (L θ i - z i)))) := by rfl

/-- Smooth Modified Tchebycheff aggregation function
`smtcheAgg h lam z L θ := stcheAgg h (fun i ↦ (lam i)⁻¹) z L θ` (Appendix A.2 item 5, line 666). -/
noncomputable def smtcheAgg {U ι : Type*} [Fintype ι] (h : ℝ) (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) : ℝ :=
  stcheAgg h (fun i ↦ (lam i)⁻¹) z L θ

/-- Definitional equality for `smtcheAgg`. -/
theorem smtcheAgg_def {U ι : Type*} [Fintype ι] (h : ℝ) (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    smtcheAgg h lam z L θ = stcheAgg h (fun i ↦ (lam i)⁻¹) z L θ := by rfl

/-- Evaluation lemma for `smtcheAgg`. -/
@[simp, grind =]
theorem smtcheAgg_apply {U ι : Type*} [Fintype ι] (h : ℝ) (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    smtcheAgg h lam z L θ = stcheAgg h (fun i ↦ (lam i)⁻¹) z L θ := by rfl

/-- **Strict monotonicity of Smooth Tchebycheff aggregation**: for `0 < h` and strictly positive
weights `∀ i, 0 < lam i`, the smooth Tchebycheff aggregation function satisfies
`IsStrictlyDecreasingAgg`. -/
theorem isStrictlyDecreasingAgg_stcheAgg {ι : Type*} [Fintype ι] {h : ℝ} {lam : ι → ℝ}
    (z : ι → ℝ) (hh : 0 < h) (hlam : ∀ i, 0 < lam i) :
    IsStrictlyDecreasingAgg
      (fun y : ι → ℝ ↦
        (1 / h) * Real.log (∑ i, Real.exp (h * (lam i * (y i - z i))))) := by
  rw [isStrictlyDecreasingAgg_iff]
  intro y₁ y₂ hlt
  obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.mp hlt
  have hsum_pos : 0 < ∑ i, Real.exp (h * (lam i * (y₁ i - z i))) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨i₀, Finset.mem_univ i₀⟩
  have hsum_lt :
      ∑ i, Real.exp (h * (lam i * (y₁ i - z i))) <
        ∑ i, Real.exp (h * (lam i * (y₂ i - z i))) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (hle i) (z i)) (hlam i).le) hh.le)
    · exact Real.exp_lt_exp.mpr
        (mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_left (sub_lt_sub_right hi₀ (z i₀)) (hlam i₀)) hh)
  exact mul_lt_mul_of_pos_left (Real.log_lt_log hsum_pos hsum_lt) (one_div_pos.mpr hh)

/-- **Strict Pareto optimality of Smooth Tchebycheff minimizers**: for `0 < h` and strictly
positive weights `∀ i, 0 < lam i`, any feasible minimizer of `stcheAgg h lam z L` on `S` is
strictly Pareto optimal (`IsEfficient S L θStar`, contrasting with non-smooth `tcheAgg`). -/
theorem isEfficient_of_isMinOn_stcheAgg {U ι : Type*} [Fintype ι] {S : Set U} {L : U → ι → ℝ}
    {h : ℝ} {lam z : ι → ℝ} {θStar : U} (hθStar : θStar ∈ S) (hh : 0 < h)
    (hlam : ∀ i, 0 < lam i) (hmin : IsMinOn (stcheAgg h lam z L) S θStar) :
    IsEfficient S L θStar :=
  isEfficient_of_isMinOn_strictlyDecreasingAgg
    (isStrictlyDecreasingAgg_stcheAgg z hh hlam) hθStar hmin

/-- **Strict Pareto optimality of Smooth Modified Tchebycheff minimizers**: for `0 < h` and
strictly positive weights `∀ i, 0 < lam i`, any feasible minimizer of `smtcheAgg h lam z L` on `S`
is strictly Pareto optimal (`IsEfficient S L θStar`). -/
theorem isEfficient_of_isMinOn_smtcheAgg {U ι : Type*} [Fintype ι] {S : Set U} {L : U → ι → ℝ}
    {h : ℝ} {lam z : ι → ℝ} {θStar : U} (hθStar : θStar ∈ S) (hh : 0 < h)
    (hlam : ∀ i, 0 < lam i) (hmin : IsMinOn (smtcheAgg h lam z L) S θStar) :
    IsEfficient S L θStar :=
  isEfficient_of_isMinOn_stcheAgg hθStar hh (fun i ↦ inv_pos.mpr (hlam i)) hmin

/-- Lower uniform approximation bound for Smooth Tchebycheff: for `0 < h`,
`tcheAgg lam z L θ ≤ stcheAgg h lam z L θ`. -/
theorem tcheAgg_le_stcheAgg {U ι : Type*} [Fintype ι] [Nonempty ι] {h : ℝ} (hh : 0 < h)
    (lam z : ι → ℝ) (L : U → ι → ℝ) (θ : U) :
    tcheAgg lam z L θ ≤ stcheAgg h lam z L θ := by
  rw [tcheAgg_le_iff]
  intro i
  have hexp_le : Real.exp (h * (lam i * (L θ i - z i))) ≤
      ∑ j, Real.exp (h * (lam j * (L θ j - z j))) :=
    Finset.single_le_sum (f := fun j ↦ Real.exp (h * (lam j * (L θ j - z j))))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
  have hlog_le : h * (lam i * (L θ i - z i)) ≤
      Real.log (∑ j, Real.exp (h * (lam j * (L θ j - z j)))) := by
    rw [← Real.log_exp (h * (lam i * (L θ i - z i)))]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  calc lam i * (L θ i - z i)
      = (1 / h) * (h * (lam i * (L θ i - z i))) := by rw [one_div, inv_mul_cancel_left₀ hh.ne']
    _ ≤ stcheAgg h lam z L θ := mul_le_mul_of_nonneg_left hlog_le (one_div_pos.mpr hh).le

/-- Upper uniform approximation bound for Smooth Tchebycheff: for `0 < h`,
`stcheAgg h lam z L θ ≤ tcheAgg lam z L θ + Real.log (Fintype.card ι) / h`. -/
theorem stcheAgg_le_tcheAgg_add_log_card_div {U ι : Type*} [Fintype ι] [Nonempty ι] {h : ℝ}
    (hh : 0 < h) (lam z : ι → ℝ) (L : U → ι → ℝ) (θ : U) :
    stcheAgg h lam z L θ ≤ tcheAgg lam z L θ + Real.log (Fintype.card ι) / h := by
  let M : ℝ := tcheAgg lam z L θ
  have hsum_pos : 0 < ∑ i, Real.exp (h * (lam i * (L θ i - z i))) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hsum_le :
      ∑ i, Real.exp (h * (lam i * (L θ i - z i))) ≤ (Fintype.card ι : ℝ) * Real.exp (h * M) := by
    calc ∑ i, Real.exp (h * (lam i * (L θ i - z i)))
        ≤ ∑ _i : ι, Real.exp (h * M) :=
          Finset.sum_le_sum fun i _ ↦
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_tcheAgg lam z L θ i) hh.le)
      _ = (Fintype.card ι : ℝ) * Real.exp (h * M) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_le :
      Real.log (∑ i, Real.exp (h * (lam i * (L θ i - z i)))) ≤
        Real.log (Fintype.card ι) + h * M := by
    calc Real.log (∑ i, Real.exp (h * (lam i * (L θ i - z i))))
        ≤ Real.log ((Fintype.card ι : ℝ) * Real.exp (h * M)) := Real.log_le_log hsum_pos hsum_le
      _ = Real.log (Fintype.card ι) + Real.log (Real.exp (h * M)) :=
          Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne'
      _ = Real.log (Fintype.card ι) + h * M := by rw [Real.log_exp]
  calc stcheAgg h lam z L θ
      ≤ (1 / h) * (Real.log (Fintype.card ι) + h * M) :=
        mul_le_mul_of_nonneg_left hlog_le (one_div_pos.mpr hh).le
    _ = M + Real.log (Fintype.card ι) / h := by
        rw [mul_add, one_div_mul_eq_div, one_div, inv_mul_cancel_left₀ hh.ne', add_comm]

/-- **Convexity preservation of Smooth Tchebycheff scalarization** (Section 4.1, line 450): if `S`
is convex, `0 < h`, `∀ i, 0 ≤ lam i`, and each objective `θ ↦ L θ i` is convex on `S`, then
`stcheAgg h lam z L` is convex on `S`. -/
theorem convexOn_stcheAgg {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] [Nonempty ι] {S : Set E} {h : ℝ} {lam z : ι → ℝ} {L : E → ι → ℝ}
    (hS : Convex ℝ S) (hh : 0 < h) (hlam : ∀ i, 0 ≤ lam i)
    (hL : ∀ i, ConvexOn ℝ S (fun θ ↦ L θ i)) :
    ConvexOn ℝ S (stcheAgg h lam z L) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp only [zero_smul, zero_add, one_smul, smul_eq_mul, zero_mul, one_mul, le_rfl]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp only [zero_smul, add_zero, one_smul, smul_eq_mul, one_mul, zero_mul, le_rfl]
  let u : ι → ℝ := fun i ↦ h * (lam i * (L x i - z i))
  let v : ι → ℝ := fun i ↦ h * (lam i * (L y i - z i))
  let w : ι → ℝ := fun i ↦ h * (lam i * (L (a • x + b • y) i - z i))
  have hpoint : ∀ i, Real.exp (w i) ≤ Real.exp (u i) ^ a * Real.exp (v i) ^ b := by
    intro i
    have hsub : L (a • x + b • y) i - z i ≤ a * (L x i - z i) + b * (L y i - z i) := by
      have hconv := (hL i).2 hx hy ha hb hab
      calc L (a • x + b • y) i - z i
          ≤ (a * L x i + b * L y i) - (a + b) * z i := by
            rw [hab, one_mul]; exact sub_le_sub_right hconv (z i)
        _ = a * (L x i - z i) + b * (L y i - z i) := by ring
    have hw_le : w i ≤ a * u i + b * v i := by
      calc w i = h * lam i * (L (a • x + b • y) i - z i) := by simp only [w]; ring
        _ ≤ h * lam i * (a * (L x i - z i) + b * (L y i - z i)) :=
            mul_le_mul_of_nonneg_left hsub (mul_nonneg hh.le (hlam i))
        _ = a * u i + b * v i := by simp only [u, v]; ring
    calc Real.exp (w i)
        ≤ Real.exp (a * u i + b * v i) := Real.exp_le_exp.mpr hw_le
      _ = Real.exp (u i * a) * Real.exp (v i * b) := by
          rw [Real.exp_add, mul_comm a (u i), mul_comm b (v i)]
      _ = Real.exp (u i) ^ a * Real.exp (v i) ^ b := by
          rw [← Real.exp_mul (u i) a, ← Real.exp_mul (v i) b]
  have hpq := Real.holderConjugate_one_div ha_pos hb_pos hab
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (f := fun i ↦ Real.exp (u i) ^ a) (g := fun i ↦ Real.exp (v i) ^ b)
    (fun i _ ↦ Real.rpow_nonneg (Real.exp_pos _).le a)
    (fun i _ ↦ Real.rpow_nonneg (Real.exp_pos _).le b)
  have hpow : ∀ (t c : ℝ), 0 < c → (Real.exp t ^ c) ^ (1 / c) = Real.exp t := fun t c hc ↦ by
    rw [← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel hc.ne', Real.rpow_one]
  have hsum_le :
      ∑ i, Real.exp (w i) ≤ (∑ i, Real.exp (u i)) ^ a * (∑ i, Real.exp (v i)) ^ b := by
    calc ∑ i, Real.exp (w i)
        ≤ ∑ i, Real.exp (u i) ^ a * Real.exp (v i) ^ b := Finset.sum_le_sum fun i _ ↦ hpoint i
      _ ≤ (∑ i, (Real.exp (u i) ^ a) ^ (1 / a)) ^ (1 / (1 / a)) *
            (∑ i, (Real.exp (v i) ^ b) ^ (1 / b)) ^ (1 / (1 / b)) := hholder
      _ = (∑ i, Real.exp (u i)) ^ a * (∑ i, Real.exp (v i)) ^ b := by
          simp_rw [hpow _ a ha_pos, hpow _ b hb_pos, one_div_one_div]
  have hpos : ∀ f : ι → ℝ, 0 < ∑ i, Real.exp (f i) :=
    fun f ↦ Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hlog_le :
      Real.log (∑ i, Real.exp (w i)) ≤
        a * Real.log (∑ i, Real.exp (u i)) + b * Real.log (∑ i, Real.exp (v i)) := by
    calc Real.log (∑ i, Real.exp (w i))
        ≤ Real.log ((∑ i, Real.exp (u i)) ^ a * (∑ i, Real.exp (v i)) ^ b) :=
          Real.log_le_log (hpos w) hsum_le
      _ = Real.log ((∑ i, Real.exp (u i)) ^ a) + Real.log ((∑ i, Real.exp (v i)) ^ b) :=
          Real.log_mul (Real.rpow_pos_of_pos (hpos u) a).ne' (Real.rpow_pos_of_pos (hpos v) b).ne'
      _ = a * Real.log (∑ i, Real.exp (u i)) + b * Real.log (∑ i, Real.exp (v i)) := by
          rw [Real.log_rpow (hpos u), Real.log_rpow (hpos v)]
  simp only [stcheAgg_apply, smul_eq_mul]
  calc (1 / h) * Real.log (∑ i, Real.exp (w i))
      ≤ (1 / h) * (a * Real.log (∑ i, Real.exp (u i)) + b * Real.log (∑ i, Real.exp (v i))) :=
        mul_le_mul_of_nonneg_left hlog_le (one_div_pos.mpr hh).le
    _ = a * ((1 / h) * Real.log (∑ i, Real.exp (u i))) +
          b * ((1 / h) * Real.log (∑ i, Real.exp (v i))) := by ring

/-- **Convexity preservation of Smooth Modified Tchebycheff scalarization** (Section 4.1,
line 450): if `S` is convex, `0 < h`, `∀ i, 0 < lam i`, and each objective `θ ↦ L θ i` is convex on
`S`, then `smtcheAgg h lam z L` is convex on `S`. -/
theorem convexOn_smtcheAgg {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    [Fintype ι] [Nonempty ι] {S : Set E} {h : ℝ} {lam z : ι → ℝ} {L : E → ι → ℝ}
    (hS : Convex ℝ S) (hh : 0 < h) (hlam : ∀ i, 0 < lam i)
    (hL : ∀ i, ConvexOn ℝ S (fun θ ↦ L θ i)) :
    ConvexOn ℝ S (smtcheAgg h lam z L) := by
  have hfun : smtcheAgg h lam z L = stcheAgg h (fun i ↦ (lam i)⁻¹) z L := by
    ext θ; exact smtcheAgg_apply h lam z L θ
  rw [hfun]
  exact convexOn_stcheAgg hS hh (fun i ↦ (inv_pos.mpr (hlam i)).le) hL

/-- **$C^n$-smoothness preservation of Smooth Tchebycheff scalarization** (Appendix A.2 item 5,
line 666): if each objective `θ ↦ L θ i` is `ContDiff ℝ n` on `E`, then `stcheAgg h lam z L` is
`ContDiff ℝ n` on `E`. -/
theorem contDiff_stcheAgg {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Nonempty ι] {n : WithTop ℕ∞} {h : ℝ} (lam z : ι → ℝ) {L : E → ι → ℝ}
    (hL : ∀ i, ContDiff ℝ n (fun θ ↦ L θ i)) :
    ContDiff ℝ n (stcheAgg h lam z L) := by
  have hfun :
      stcheAgg h lam z L =
        fun θ ↦ (1 / h) * Real.log (∑ i, Real.exp (h * (lam i * (L θ i - z i)))) := by
    ext θ; exact stcheAgg_apply h lam z L θ
  rw [hfun]
  refine contDiff_const.mul (ContDiff.log (ContDiff.sum fun i _ ↦ ?_) fun θ ↦ ?_)
  · exact (contDiff_const.mul (contDiff_const.mul ((hL i).sub contDiff_const))).exp
  · exact (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

/-- **$C^n$-smoothness preservation of Smooth Modified Tchebycheff scalarization** (Appendix A.2
item 5, line 666): if each objective `θ ↦ L θ i` is `ContDiff ℝ n` on `E`, then
`smtcheAgg h lam z L` is `ContDiff ℝ n` on `E`. -/
theorem contDiff_smtcheAgg {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Nonempty ι] {n : WithTop ℕ∞} {h : ℝ} (lam z : ι → ℝ) {L : E → ι → ℝ}
    (hL : ∀ i, ContDiff ℝ n (fun θ ↦ L θ i)) :
    ContDiff ℝ n (smtcheAgg h lam z L) := by
  have hfun : smtcheAgg h lam z L = stcheAgg h (fun i ↦ (lam i)⁻¹) z L := by
    ext θ; exact smtcheAgg_apply h lam z L θ
  rw [hfun]
  exact contDiff_stcheAgg (fun i ↦ (lam i)⁻¹) z hL

end SmoothTchebycheff

/-! ### Euclidean $L^2$ norm, COSMOS, and PBI aggregation (Appendix A.2 items 1 and 6) -/

section CosmosAndPbi

/-- Coordinate Euclidean $L^2$ norm `l2Norm y := √(∑ i, y i ^ 2)` on `ι → ℝ`. -/
noncomputable def l2Norm {ι : Type*} [Fintype ι] (y : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, y i ^ 2)

/-- Definitional equality for `l2Norm`. -/
theorem l2Norm_def {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    l2Norm y = Real.sqrt (∑ i, y i ^ 2) := by rfl

/-- Evaluation lemma for `l2Norm`. -/
@[simp, grind =]
theorem l2Norm_apply {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    l2Norm y = Real.sqrt (∑ i, y i ^ 2) := by rfl

/-- `l2Norm y` is always nonnegative. -/
theorem l2Norm_nonneg {ι : Type*} [Fintype ι] (y : ι → ℝ) : 0 ≤ l2Norm y :=
  Real.sqrt_nonneg _

/-- The square of `l2Norm y` equals `∑ i, y i ^ 2`. -/
theorem l2Norm_sq {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    l2Norm y ^ 2 = ∑ i, y i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i))

/-- `l2Norm y = 0` if and only if `y = 0`. -/
theorem l2Norm_eq_zero_iff {ι : Type*} [Fintype ι] {y : ι → ℝ} :
    l2Norm y = 0 ↔ y = 0 := by
  rw [l2Norm_apply, Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i)),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (y i))]
  simp only [Finset.mem_univ, sq_eq_zero_iff, forall_const, funext_iff, Pi.zero_apply]

/-- Homogeneous scaling of `l2Norm` under nonnegative scalar multiplication (`0 ≤ c`). -/
theorem l2Norm_smul_of_nonneg {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (y : ι → ℝ) :
    l2Norm (c • y) = c * l2Norm y := by
  simp only [l2Norm_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- Canonical bridge identifying `l2Norm y` with the norm on Mathlib's `EuclideanSpace ℝ ι`. -/
theorem l2Norm_eq_norm_euclideanSpace {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    l2Norm y = ‖(WithLp.toLp 2 y : EuclideanSpace ℝ ι)‖ := by
  rw [l2Norm_apply, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- COSMOS aggregation function
`cosmosAgg mu lam L θ := (∑ i, lam i * L θ i) - mu * ((∑ i, lam i * L θ i) /`
`(l2Norm lam * l2Norm (L θ)))` with cosine-similarity alignment weight `mu`
(Appendix A.2 item 1, Eq. 4). -/
noncomputable def cosmosAgg {U ι : Type*} [Fintype ι] (mu : ℝ) (lam : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) : ℝ :=
  (∑ i, lam i * L θ i) - mu * ((∑ i, lam i * L θ i) / (l2Norm lam * l2Norm (L θ)))

/-- Definitional equality for `cosmosAgg`. -/
theorem cosmosAgg_def {U ι : Type*} [Fintype ι] (mu : ℝ) (lam : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    cosmosAgg mu lam L θ =
      (∑ i, lam i * L θ i) -
        mu * ((∑ i, lam i * L θ i) / (l2Norm lam * l2Norm (L θ))) := by rfl

/-- Evaluation lemma for `cosmosAgg`. -/
@[simp, grind =]
theorem cosmosAgg_apply {U ι : Type*} [Fintype ι] (mu : ℝ) (lam : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    cosmosAgg mu lam L θ =
      (∑ i, lam i * L θ i) -
        mu * ((∑ i, lam i * L θ i) / (l2Norm lam * l2Norm (L θ))) := by rfl

/-- At `mu = 0`, `cosmosAgg` reduces to linear scalarization `lsAgg`. -/
theorem cosmosAgg_zero_mu {U ι : Type*} [Fintype ι] (lam : ι → ℝ) (L : U → ι → ℝ) (θ : U) :
    cosmosAgg 0 lam L θ = lsAgg lam L θ := by
  simp only [cosmosAgg_apply, lsAgg_apply, zero_mul, sub_zero]

/-- Along any positive ray `L θ = c • lam` (`0 < c`, `l2Norm lam ≠ 0`) aligned with the preference
vector `lam`, the cosine-similarity ratio in `cosmosAgg` equals `1` and
`cosmosAgg mu lam L θ = lsAgg lam L θ - mu`. -/
theorem cosmosAgg_eq_lsAgg_sub_mu_of_pos_smul {U ι : Type*} [Fintype ι] {mu c : ℝ}
    {lam : ι → ℝ} {L : U → ι → ℝ} {θ : U} (hc : 0 < c) (hlam : l2Norm lam ≠ 0)
    (hL : L θ = c • lam) :
    cosmosAgg mu lam L θ = lsAgg lam L θ - mu := by
  have hdot : ∑ i, lam i * L θ i = c * l2Norm lam ^ 2 := by
    rw [hL, l2Norm_sq]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdenom : l2Norm lam * l2Norm (L θ) = c * l2Norm lam ^ 2 := by
    rw [hL, l2Norm_smul_of_nonneg hc.le]
    ring
  have hne : c * l2Norm lam ^ 2 ≠ 0 := mul_ne_zero hc.ne' (pow_ne_zero 2 hlam)
  rw [cosmosAgg_apply, lsAgg_apply, hdot, hdenom, div_self hne, mul_one]

/-- **Minimizing `cosmosAgg` with an improper penalty parameter `mu > 0` can yield a non-(weakly)
Pareto-optimal solution** (Section 3.2, lines 239–240): for
`lam = ![1 / 2, 1 / 2] ∈ posSimplexSet (Fin 2)`, `mu = 25 > 0`, and `S = {![1, 7], ![8, 8]}`
(on which every `θ ∈ S` satisfies `∀ i, 0 < θ i` and `l2Norm θ ≠ 0`), the point
`θStar = ![8, 8] ∈ S` minimizes `cosmosAgg mu lam id` on `S`
(`cosmosAgg 25 lam id ![8, 8] = -17 < -16 = cosmosAgg 25 lam id ![1, 7]`), even though
`![1, 7] ∈ S` strongly dominates `![8, 8]` (`1 < 8` and `7 < 8`) so `![8, 8]` is not even weakly
Pareto optimal. -/
theorem exists_isMinOn_cosmosAgg_not_isWeaklyEfficient :
    ∃ (mu : ℝ) (lam : Fin 2 → ℝ) (S : Set (Fin 2 → ℝ)) (θStar : Fin 2 → ℝ),
      0 < mu ∧
      lam ∈ posSimplexSet (Fin 2) ∧
      (∀ θ ∈ S, ∀ i, 0 < θ i) ∧
      (∀ θ ∈ S, l2Norm θ ≠ 0) ∧
      θStar ∈ S ∧
      IsMinOn (cosmosAgg mu lam id) S θStar ∧
      (∃ θ ∈ S, StronglyDominates θ θStar) ∧
      ¬ IsWeaklyEfficient S id θStar := by
  let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let S : Set (Fin 2 → ℝ) := {![1, 7], ![8, 8]}
  have hS_pos : ∀ θ ∈ S, ∀ i, 0 < θ i := fun θ hθ i ↦ by
    rcases hθ with rfl | rfl <;> fin_cases i <;> norm_num
  have hS_norm : ∀ θ ∈ S, l2Norm θ ≠ 0 := fun θ hθ hzero ↦
    (hS_pos θ hθ 0).ne' (congr_fun (l2Norm_eq_zero_iff.mp hzero) 0)
  have hnorm_17 : l2Norm lam * l2Norm (![1, 7] : Fin 2 → ℝ) = 5 := by
    simp only [l2Norm_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, lam]
    rw [← Real.sqrt_mul (by norm_num),
      show ((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2) * (1 ^ 2 + 7 ^ 2) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hnorm_88 : l2Norm lam * l2Norm (![8, 8] : Fin 2 → ℝ) = 8 := by
    simp only [l2Norm_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, lam]
    rw [← Real.sqrt_mul (by norm_num),
      show ((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2) * (8 ^ 2 + 8 ^ 2) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hval_17 : cosmosAgg 25 lam id ![1, 7] = -16 := by
    rw [cosmosAgg_apply, id_eq, hnorm_17]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, lam]; norm_num
  have hval_88 : cosmosAgg 25 lam id ![8, 8] = -17 := by
    rw [cosmosAgg_apply, id_eq, hnorm_88]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, lam]; norm_num
  have hmin : IsMinOn (cosmosAgg 25 lam id) S ![8, 8] :=
    isMinOn_iff.mpr fun θ hθ ↦ by rcases hθ with rfl | rfl <;> linarith
  have hdom : StronglyDominates (![1, 7] : Fin 2 → ℝ) ![8, 8] := by
    rw [stronglyDominates_fin_two]; norm_num
  exact ⟨25, lam, S, ![8, 8], by norm_num, half_half_mem_posSimplexSet, hS_pos, hS_norm,
    Set.mem_insert_of_mem _ rfl, hmin, ⟨![1, 7], Set.mem_insert _ _, hdom⟩,
    fun hW ↦ hW.not_stronglyDominates (Set.mem_insert _ _) hdom⟩

/-- First PBI distance component `pbiD1 lam y := (∑ i, lam i * y i) / l2Norm lam`, the signed
projection length of `y` along the preference vector `lam` (Appendix A.2 item 6, Eq. 9). -/
noncomputable def pbiD1 {ι : Type*} [Fintype ι] (lam y : ι → ℝ) : ℝ :=
  (∑ i, lam i * y i) / l2Norm lam

/-- Definitional equality for `pbiD1`. -/
theorem pbiD1_def {ι : Type*} [Fintype ι] (lam y : ι → ℝ) :
    pbiD1 lam y = (∑ i, lam i * y i) / l2Norm lam := by rfl

/-- Evaluation lemma for `pbiD1`. -/
@[simp, grind =]
theorem pbiD1_apply {ι : Type*} [Fintype ι] (lam y : ι → ℝ) :
    pbiD1 lam y = (∑ i, lam i * y i) / l2Norm lam := by rfl

/-- Second PBI distance component
`pbiD2 lam y := l2Norm (fun i ↦ y i - (pbiD1 lam y / l2Norm lam) * lam i)`, the perpendicular
Euclidean distance from `y` to the line spanned by `lam` (Appendix A.2 item 6, Eq. 9). -/
noncomputable def pbiD2 {ι : Type*} [Fintype ι] (lam y : ι → ℝ) : ℝ :=
  l2Norm (fun i ↦ y i - (pbiD1 lam y / l2Norm lam) * lam i)

/-- Definitional equality for `pbiD2`. -/
theorem pbiD2_def {ι : Type*} [Fintype ι] (lam y : ι → ℝ) :
    pbiD2 lam y = l2Norm (fun i ↦ y i - (pbiD1 lam y / l2Norm lam) * lam i) := by rfl

/-- Evaluation lemma for `pbiD2`. -/
@[simp, grind =]
theorem pbiD2_apply {ι : Type*} [Fintype ι] (lam y : ι → ℝ) :
    pbiD2 lam y = l2Norm (fun i ↦ y i - (pbiD1 lam y / l2Norm lam) * lam i) := by rfl

/-- Penalty-Based Intersection (PBI) aggregation function
`pbiAgg mu lam L θ := pbiD1 lam (L θ) + mu * pbiD2 lam (L θ)` with penalty factor `mu`
(Appendix A.2 item 6, Eq. 9). -/
noncomputable def pbiAgg {U ι : Type*} [Fintype ι] (mu : ℝ) (lam : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) : ℝ :=
  pbiD1 lam (L θ) + mu * pbiD2 lam (L θ)

/-- Definitional equality for `pbiAgg`. -/
theorem pbiAgg_def {U ι : Type*} [Fintype ι] (mu : ℝ) (lam : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    pbiAgg mu lam L θ = pbiD1 lam (L θ) + mu * pbiD2 lam (L θ) := by rfl

/-- Evaluation lemma for `pbiAgg`. -/
@[simp, grind =]
theorem pbiAgg_apply {U ι : Type*} [Fintype ι] (mu : ℝ) (lam : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    pbiAgg mu lam L θ = pbiD1 lam (L θ) + mu * pbiD2 lam (L θ) := by rfl

/-- The perpendicular PBI distance `pbiD2 lam y` is always nonnegative. -/
theorem pbiD2_nonneg {ι : Type*} [Fintype ι] (lam y : ι → ℝ) : 0 ≤ pbiD2 lam y :=
  l2Norm_nonneg _

/-- Along any scalar multiple `c • lam` of a nonzero preference vector (`l2Norm lam ≠ 0`),
`pbiD1 lam (c • lam) = c * l2Norm lam`. -/
theorem pbiD1_smul_self {ι : Type*} [Fintype ι] {lam : ι → ℝ} (c : ℝ) (hlam : l2Norm lam ≠ 0) :
    pbiD1 lam (c • lam) = c * l2Norm lam := by
  have hdot : ∑ i, lam i * (c • lam) i = c * l2Norm lam ^ 2 := by
    rw [l2Norm_sq]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [pbiD1_apply, hdot, sq, ← mul_assoc, mul_div_cancel_right₀ _ hlam]

/-- Along any scalar multiple `c • lam` of a nonzero preference vector (`l2Norm lam ≠ 0`), the
perpendicular PBI distance vanishes: `pbiD2 lam (c • lam) = 0`. -/
theorem pbiD2_smul_self {ι : Type*} [Fintype ι] {lam : ι → ℝ} (c : ℝ) (hlam : l2Norm lam ≠ 0) :
    pbiD2 lam (c • lam) = 0 := by
  rw [pbiD2_apply, pbiD1_smul_self c hlam, mul_div_cancel_right₀ c hlam]
  simp only [Pi.smul_apply, smul_eq_mul, sub_self, l2Norm_eq_zero_iff]
  rfl

/-- **Pythagorean decomposition for PBI distances**: for any nonzero preference vector
(`l2Norm lam ≠ 0`) and objective vector `y : ι → ℝ`,
`pbiD1 lam y ^ 2 + pbiD2 lam y ^ 2 = l2Norm y ^ 2`. -/
theorem pbiD1_sq_add_pbiD2_sq {ι : Type*} [Fintype ι] {lam : ι → ℝ} (y : ι → ℝ)
    (hlam : l2Norm lam ≠ 0) :
    pbiD1 lam y ^ 2 + pbiD2 lam y ^ 2 = l2Norm y ^ 2 := by
  let a : ℝ := pbiD1 lam y / l2Norm lam
  have ha_mul : a * l2Norm lam = pbiD1 lam y := div_mul_cancel₀ (pbiD1 lam y) hlam
  have ha_dot : ∑ i, lam i * y i = a * l2Norm lam ^ 2 := by
    calc ∑ i, lam i * y i = pbiD1 lam y * l2Norm lam := (div_mul_cancel₀ _ hlam).symm
      _ = (a * l2Norm lam) * l2Norm lam := by rw [ha_mul]
      _ = a * l2Norm lam ^ 2 := by ring
  have hexpand : ∑ i, (y i - a * lam i) ^ 2 =
      (∑ i, y i ^ 2) - 2 * a * (∑ i, lam i * y i) + a ^ 2 * (∑ i, lam i ^ 2) := by
    have hterm : ∀ i : ι, (y i - a * lam i) ^ 2 =
        (y i ^ 2 - 2 * a * (lam i * y i)) + a ^ 2 * lam i ^ 2 := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [pbiD2_apply, l2Norm_sq, hexpand, ← l2Norm_sq y, ← l2Norm_sq lam, ha_dot]
  calc pbiD1 lam y ^ 2 + (l2Norm y ^ 2 - 2 * a * (a * l2Norm lam ^ 2) + a ^ 2 * l2Norm lam ^ 2)
      = l2Norm y ^ 2 + (pbiD1 lam y ^ 2 - (a * l2Norm lam) ^ 2) := by ring
    _ = l2Norm y ^ 2 := by rw [ha_mul, sub_self, add_zero]

/-- **Minimizing `pbiAgg` with an improper penalty parameter `mu > 0` can yield a non-(weakly)
Pareto-optimal solution** (Section 3.2, lines 239–240): for
`lam = ![1 / 2, 1 / 2] ∈ posSimplexSet (Fin 2)`, `mu = 3 > 0`, and `S = {![1, 3], ![4, 4]}`, the
point `θStar = ![4, 4] ∈ S` minimizes `pbiAgg mu lam id` on `S`, even though `![1, 3] ∈ S`
strongly dominates `![4, 4]` (`1 < 4` and `3 < 4`) so `![4, 4]` is not even weakly Pareto
optimal. -/
theorem exists_isMinOn_pbiAgg_not_isWeaklyEfficient :
    ∃ (mu : ℝ) (lam : Fin 2 → ℝ) (S : Set (Fin 2 → ℝ)) (θStar : Fin 2 → ℝ),
      0 < mu ∧
      lam ∈ posSimplexSet (Fin 2) ∧
      θStar ∈ S ∧
      IsMinOn (pbiAgg mu lam id) S θStar ∧
      (∃ θ ∈ S, StronglyDominates θ θStar) ∧
      ¬ IsWeaklyEfficient S id θStar := by
  let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let S : Set (Fin 2 → ℝ) := {![1, 3], ![4, 4]}
  have hnorm_lam_sq : l2Norm lam ^ 2 = 1 / 2 := by
    rw [l2Norm_sq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, lam]; norm_num
  have hnorm_lam_pos : 0 < l2Norm lam :=
    lt_of_le_of_ne (l2Norm_nonneg lam) fun h ↦ by rw [← h] at hnorm_lam_sq; norm_num at hnorm_lam_sq
  have h44_eq : (![4, 4] : Fin 2 → ℝ) = (8 : ℝ) • lam := by ext i; fin_cases i <;> norm_num [lam]
  have hval_44 : pbiAgg 3 lam id ![4, 4] = 8 * l2Norm lam := by
    rw [pbiAgg_apply, id_eq, h44_eq, pbiD1_smul_self 8 hnorm_lam_pos.ne',
      pbiD2_smul_self 8 hnorm_lam_pos.ne', mul_zero, add_zero]
  have hd1_13 : pbiD1 lam ![1, 3] = 4 * l2Norm lam := by
    have hdot : ∑ i, lam i * (![1, 3] : Fin 2 → ℝ) i = 2 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, lam]; norm_num
    rw [pbiD1_apply, hdot, show (2 : ℝ) = 4 * (1 / 2) by norm_num, ← hnorm_lam_sq, sq,
      ← mul_assoc, mul_div_cancel_right₀ _ hnorm_lam_pos.ne']
  have hd2_13 : pbiD2 lam ![1, 3] = 2 * l2Norm lam := by
    rw [pbiD2_apply, hd1_13, mul_div_cancel_right₀ 4 hnorm_lam_pos.ne']
    have hsq : l2Norm (fun i ↦ (![1, 3] : Fin 2 → ℝ) i - 4 * lam i) ^ 2 = (2 * l2Norm lam) ^ 2 := by
      rw [l2Norm_sq, mul_pow, hnorm_lam_sq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, lam]; norm_num
    nlinarith [l2Norm_nonneg (fun i ↦ (![1, 3] : Fin 2 → ℝ) i - 4 * lam i), hnorm_lam_pos]
  have hval_13 : pbiAgg 3 lam id ![1, 3] = 10 * l2Norm lam := by
    rw [pbiAgg_apply, id_eq, hd1_13, hd2_13]; ring
  have hmin : IsMinOn (pbiAgg 3 lam id) S ![4, 4] :=
    isMinOn_iff.mpr fun θ hθ ↦ by rcases hθ with rfl | rfl <;> linarith
  have hdom : StronglyDominates (![1, 3] : Fin 2 → ℝ) ![4, 4] := by
    rw [stronglyDominates_fin_two]; norm_num
  exact ⟨3, lam, S, ![4, 4], by norm_num, half_half_mem_posSimplexSet,
    Set.mem_insert_of_mem _ rfl, hmin, ⟨![1, 3], Set.mem_insert _ _, hdom⟩,
    fun hW ↦ hW.not_stronglyDominates (Set.mem_insert _ _) hdom⟩

/-- **PBI does not preserve convexity of multiobjective problems** (Section 4.1, line 449):
for `mu = 3 > 0`, `lam = ![1 / 2, 1 / 2] ∈ posSimplexSet (Fin 2)`, and the convex coordinate
objectives `L θ = ![θ ^ 2, 1]` on `Set.univ`, `pbiAgg mu lam L` violates midpoint convexity at
`θ = 0 = (1 / 2) • (-1) + (1 / 2) • 1` (`pbiAgg 3 lam L 0 = 4 * l2Norm lam > 2 * l2Norm lam =`
`(1 / 2) * pbiAgg 3 lam L (-1) + (1 / 2) * pbiAgg 3 lam L 1`). -/
theorem exists_convex_objectives_not_convexOn_pbiAgg :
    ∃ (mu : ℝ) (lam : Fin 2 → ℝ) (L : ℝ → Fin 2 → ℝ),
      0 < mu ∧
      lam ∈ posSimplexSet (Fin 2) ∧
      (∀ i, ConvexOn ℝ Set.univ (fun θ ↦ L θ i)) ∧
      ¬ ConvexOn ℝ Set.univ (pbiAgg mu lam L) := by
  let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let L : ℝ → Fin 2 → ℝ := fun θ ↦ ![θ ^ 2, 1]
  have hL_conv : ∀ i, ConvexOn ℝ Set.univ (fun θ ↦ L θ i) := by
    intro i
    fin_cases i <;> [exact even_two.convexOn_pow; exact convexOn_const (1 : ℝ) convex_univ]
  refine ⟨3, lam, L, by norm_num, half_half_mem_posSimplexSet, hL_conv, fun hconv ↦ ?_⟩
  have hnorm_sq : l2Norm lam ^ 2 = 1 / 2 := by
    rw [l2Norm_sq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, lam]; norm_num
  have hnorm_pos : 0 < l2Norm lam :=
    lt_of_le_of_ne (l2Norm_nonneg lam) fun h ↦ by rw [← h] at hnorm_sq; norm_num at hnorm_sq
  have hpbi_pm : ∀ s : ℝ, s = -1 ∨ s = 1 → pbiAgg 3 lam L s = 2 * l2Norm lam := by
    intro s hs
    have hLs : L s = (2 : ℝ) • lam := by
      ext i; rcases hs with rfl | rfl <;> fin_cases i <;> norm_num [L, lam]
    rw [pbiAgg_apply, hLs, pbiD1_smul_self 2 hnorm_pos.ne',
      pbiD2_smul_self 2 hnorm_pos.ne', mul_zero, add_zero]
  have hd1_zero : pbiD1 lam (L 0) = l2Norm lam := by
    have hdot : ∑ i, lam i * L 0 i = 1 / 2 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, L, lam]; norm_num
    rw [pbiD1_apply, hdot, ← hnorm_sq, sq, mul_div_cancel_right₀ _ hnorm_pos.ne']
  have hd2_zero : pbiD2 lam (L 0) = l2Norm lam := by
    rw [pbiD2_apply, hd1_zero, div_self hnorm_pos.ne']
    simp_rw [one_mul]
    have hsq : l2Norm (fun i ↦ L 0 i - lam i) ^ 2 = l2Norm lam ^ 2 := by
      rw [l2Norm_sq, hnorm_sq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, L, lam]; norm_num
    nlinarith [l2Norm_nonneg (fun i ↦ L 0 i - lam i), hnorm_pos]
  have hpbi_zero : pbiAgg 3 lam L 0 = 4 * l2Norm lam := by
    rw [pbiAgg_apply, hd1_zero, hd2_zero]; ring
  have hineq := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
  rw [hmid, hpbi_zero, hpbi_pm (-1) (Or.inl rfl), hpbi_pm 1 (Or.inr rfl)] at hineq
  simp only [smul_eq_mul] at hineq
  linarith

end CosmosAndPbi

/-! ### Weighted $p$-norm and AASF aggregation (Appendix A.2 items 7–8) -/

section PnormAndAasf

/-- Weighted $p$-norm aggregation function
`pnormAgg p lam z L θ := (∑ i, |lam i * L θ i - z i| ^ p) ^ (1 / p)` relative to exponent `p`,
preference weights `lam`, and reference point `z` (Appendix A.2 item 7, Eq. 10). -/
noncomputable def pnormAgg {U ι : Type*} [Fintype ι] (p : ℝ) (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) : ℝ :=
  (∑ i, |lam i * L θ i - z i| ^ p) ^ (1 / p)

/-- Definitional equality for `pnormAgg`. -/
theorem pnormAgg_def {U ι : Type*} [Fintype ι] (p : ℝ) (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    pnormAgg p lam z L θ = (∑ i, |lam i * L θ i - z i| ^ p) ^ (1 / p) := by rfl

/-- Evaluation lemma for `pnormAgg`. -/
@[simp, grind =]
theorem pnormAgg_apply {U ι : Type*} [Fintype ι] (p : ℝ) (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    pnormAgg p lam z L θ = (∑ i, |lam i * L θ i - z i| ^ p) ^ (1 / p) := by rfl

/-- `pnormAgg p lam z L θ` is always nonnegative. -/
theorem pnormAgg_nonneg {U ι : Type*} [Fintype ι] (p : ℝ) (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    0 ≤ pnormAgg p lam z L θ :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (1 / p)

/-- At `p = 1` and `z = 0`, `pnormAgg 1 lam 0 L θ` coincides with linear scalarization
`lsAgg lam L θ` whenever `∀ i, 0 ≤ lam i * L θ i`. -/
theorem pnormAgg_one_eq_lsAgg_of_nonneg {U ι : Type*} [Fintype ι] {lam : ι → ℝ}
    {L : U → ι → ℝ} {θ : U} (h : ∀ i, 0 ≤ lam i * L θ i) :
    pnormAgg 1 lam 0 L θ = lsAgg lam L θ := by
  simp only [pnormAgg_apply, lsAgg_apply, Pi.zero_apply, sub_zero, div_one, Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (h i)

/-- **Pareto optimality of weighted $p$-norm minimizers** (`0 < p`): if `∀ i, 0 < lam i` and
`∀ θ ∈ S, ∀ i, z i ≤ lam i * L θ i`, then any feasible minimizer of `pnormAgg p lam z L` on `S` is
Pareto optimal (`IsEfficient S L θStar`). -/
theorem isEfficient_of_isMinOn_pnormAgg {U ι : Type*} [Fintype ι] {S : Set U} {L : U → ι → ℝ}
    {p : ℝ} {lam z : ι → ℝ} {θStar : U} (hθStar : θStar ∈ S) (hp : 0 < p)
    (hlam : ∀ i, 0 < lam i) (hz : ∀ θ ∈ S, ∀ i, z i ≤ lam i * L θ i)
    (hmin : IsMinOn (pnormAgg p lam z L) S θStar) : IsEfficient S L θStar := by
  refine isEfficient_of_isMinOn_of_strictMonoOn
    (g := fun y : ι → ℝ ↦ (∑ i, |lam i * y i - z i| ^ p) ^ (1 / p))
    hθStar (fun θ hθ hlt ↦ ?_) hmin
  obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.mp hlt
  have hsum_nonneg : 0 ≤ ∑ i, |lam i * L θ i - z i| ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hsum_lt : ∑ i, |lam i * L θ i - z i| ^ p < ∑ i, |lam i * L θStar i - z i| ^ p := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have h0 : 0 ≤ lam i * L θ i - z i := sub_nonneg.mpr (hz θ hθ i)
      have hle_i : lam i * L θ i - z i ≤ lam i * L θStar i - z i :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left (hle i) (hlam i).le) (z i)
      rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hle_i)]
      exact Real.rpow_le_rpow h0 hle_i hp.le
    · have h0 : 0 ≤ lam i₀ * L θ i₀ - z i₀ := sub_nonneg.mpr (hz θ hθ i₀)
      have hlt_i : lam i₀ * L θ i₀ - z i₀ < lam i₀ * L θStar i₀ - z i₀ :=
        sub_lt_sub_right (mul_lt_mul_of_pos_left hi₀ (hlam i₀)) (z i₀)
      rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hlt_i.le)]
      exact Real.rpow_lt_rpow h0 hlt_i hp
  exact Real.rpow_lt_rpow hsum_nonneg hsum_lt (one_div_pos.mpr hp)

/-- Special case of `isEfficient_of_isMinOn_pnormAgg` at `p = 1`: when `∀ i, 0 < lam i` and
`∀ θ ∈ S, ∀ i, z i ≤ lam i * L θ i`, any feasible minimizer of `pnormAgg 1 lam z L` on `S` is
Pareto optimal (`IsEfficient S L θStar`). -/
theorem isEfficient_of_isMinOn_pnormAgg_one {U ι : Type*} [Fintype ι] {S : Set U}
    {L : U → ι → ℝ} {lam z : ι → ℝ} {θStar : U} (hθStar : θStar ∈ S) (hlam : ∀ i, 0 < lam i)
    (hz : ∀ θ ∈ S, ∀ i, z i ≤ lam i * L θ i) (hmin : IsMinOn (pnormAgg 1 lam z L) S θStar) :
    IsEfficient S L θStar :=
  isEfficient_of_isMinOn_pnormAgg hθStar zero_lt_one hlam hz hmin

/-- Augmented Achievement Scalarization Function (AASF)
`aasfAgg rho lam z L θ := mtcheAgg lam z L θ + rho * lsAgg lam L θ` with augmentation coefficient
`rho` (Appendix A.2 item 8, Eq. 11). -/
noncomputable def aasfAgg {U ι : Type*} [Fintype ι] [Nonempty ι] (rho : ℝ) (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) : ℝ :=
  mtcheAgg lam z L θ + rho * lsAgg lam L θ

/-- Definitional equality for `aasfAgg`. -/
theorem aasfAgg_def {U ι : Type*} [Fintype ι] [Nonempty ι] (rho : ℝ) (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    aasfAgg rho lam z L θ = mtcheAgg lam z L θ + rho * lsAgg lam L θ := by rfl

/-- Evaluation lemma for `aasfAgg`. -/
@[simp, grind =]
theorem aasfAgg_apply {U ι : Type*} [Fintype ι] [Nonempty ι] (rho : ℝ) (lam z : ι → ℝ)
    (L : U → ι → ℝ) (θ : U) :
    aasfAgg rho lam z L θ = mtcheAgg lam z L θ + rho * lsAgg lam L θ := by rfl

/-- **Strict monotonicity of AASF**: for `0 < rho` and strictly positive preference weights
`∀ i, 0 < lam i`, the AASF aggregation function satisfies `IsStrictlyDecreasingAgg`. -/
theorem isStrictlyDecreasingAgg_aasfAgg {ι : Type*} [Fintype ι] [Nonempty ι] {rho : ℝ}
    {lam : ι → ℝ} (z : ι → ℝ) (hrho : 0 < rho) (hlam : ∀ i, 0 < lam i) :
    IsStrictlyDecreasingAgg
      (fun y : ι → ℝ ↦
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (y i - z i) / lam i) +
          rho * ∑ i, lam i * y i) := by
  rw [isStrictlyDecreasingAgg_iff]
  intro y₁ y₂ hlt
  have h1 := isDecreasingAgg_iff.mp (isDecreasingAgg_mtcheAgg z hlam) hlt
  have h2 := isStrictlyDecreasingAgg_iff.mp (isStrictlyDecreasingAgg_lsAgg hlam) hlt
  exact add_lt_add_of_le_of_lt h1 (mul_lt_mul_of_pos_left h2 hrho)

/-- **Strict Pareto optimality of AASF minimizers**: for `0 < rho` and strictly positive preference
weights `∀ i, 0 < lam i`, any feasible minimizer of `aasfAgg rho lam z L` on `S` is strictly Pareto
optimal (`IsEfficient S L θStar`). -/
theorem isEfficient_of_isMinOn_aasfAgg {U ι : Type*} [Fintype ι] [Nonempty ι] {S : Set U}
    {L : U → ι → ℝ} {rho : ℝ} {lam z : ι → ℝ} {θStar : U} (hθStar : θStar ∈ S)
    (hrho : 0 < rho) (hlam : ∀ i, 0 < lam i) (hmin : IsMinOn (aasfAgg rho lam z L) S θStar) :
    IsEfficient S L θStar := by
  have hmin' : IsMinOn (fun θ ↦
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ (L θ i - z i) / lam i) +
        rho * ∑ i, lam i * L θ i) S θStar := by
    refine isMinOn_iff.mpr fun θ hθ ↦ ?_
    simpa only [aasfAgg_apply, mtcheAgg_apply, lsAgg_apply] using isMinOn_iff.mp hmin θ hθ
  exact isEfficient_of_isMinOn_strictlyDecreasingAgg
    (isStrictlyDecreasingAgg_aasfAgg z hrho hlam) hθStar hmin'

/-- Convexity preservation of AASF on a convex set `S` when `0 ≤ rho`, `∀ i, 0 < lam i`, and each
coordinate objective `θ ↦ L θ i` is convex on `S`. -/
theorem convexOn_aasfAgg {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι] [Nonempty ι]
    {S : Set E} {rho : ℝ} {lam z : ι → ℝ} {L : E → ι → ℝ} (hS : Convex ℝ S) (hrho : 0 ≤ rho)
    (hlam : ∀ i, 0 < lam i) (hL : ∀ i, ConvexOn ℝ S (fun θ ↦ L θ i)) :
    ConvexOn ℝ S (aasfAgg rho lam z L) := by
  have hmtche := convexOn_mtcheAgg (z := z) hS hlam hL
  have hls := convexOn_lsAgg hS (fun i ↦ (hlam i).le) hL
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [aasfAgg_apply, smul_eq_mul]
  have h1 := hmtche.2 hx hy ha hb hab
  have h2 := mul_le_mul_of_nonneg_left (hls.2 hx hy ha hb hab) hrho
  simp only [smul_eq_mul] at h1 h2
  linarith

end PnormAndAasf

end Papers.arxiv_2409_02969
