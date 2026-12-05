module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "The
   Bohr radius for operator valued functions on simply connected domain", arXiv:2411.04000 (v1),
   https://arxiv.org/abs/2411.04000v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04000.Foundations
public import Papers.arxiv_2411_04000.OperatorCoefficientBounds
public import Papers.arxiv_2411_04000.WeightSequences

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence

/-!
# Operator-Valued Improved and Weighted Bohr Inequalities on Simply Connected Domains

This module formalizes in Lean under standard Lean axioms the operator-valued improved,
quadratic-coefficient, refined squared-remainder, and sequence-weighted Bohr inequalities on
simply connected planar domains containing the open unit disk from Section 2 of Ahammed and
Ahamed, *The Bohr radius for operator valued functions on simply connected domain*
(`arXiv:2411.04000v1`, `arXiv:2411.04000`).

1. The degree-`m` subdisk-area polynomial `areaPoly`, the area-improved operator Bohr functional
   `bohrAreaPolySum`, its sharp bound `≤ 1` on `[0, 1 / (1 + 2 * lambdaH H Ω)]` for
   scalar-initial contractions, and the equality characterization `f = c • 1` with `‖c‖ = 1`.
2. The quadratic-coefficient Bohr functional `bohrQuadCoeffSum`, its sharp bound `≤ 1` for
   `0 ≤ β ≤ 1 / (4 * lambdaH H Ω)` and `0 ≤ r ≤ 1 / (1 + 2 * lambdaH H Ω)`, and its equality
   characterization.
3. The refined squared-coefficient functional `bohrRefinedSqSum`, an explicit `ℂ⁶` diagonal
   Möbius-block counterexample showing that the printed coefficient `β = 2 / 3` exceeds `1` at
   `r = 1 / 3` on `B(0, 1)`, and the sharp repaired theorem and equality characterization for
   `0 ≤ β ≤ 1 / 2` (specializing at `β = 1 / 2` to the classical scalar remainder).
4. Holomorphic zero-factoring `f z = z ^ m • h z` on simply connected domains `Ω ⊇ B(0, 1)`, an
   explicit counterexample for unconstrained continuous `μ`, the sharp `μ`-bounded weighted
   refined Bohr inequality, per-function and scalar-operator Bohr radius bounds, and vanishing of
   the unconditioned operator Bohr radius on `ℂ²`.

## Main declarations

* `Papers.arxiv_2411_04000.areaPoly`, `Papers.arxiv_2411_04000.bohrAreaPolySum`,
  `Papers.arxiv_2411_04000.bohr_areaPoly_le_one`,
  `Papers.arxiv_2411_04000.bohr_areaPoly_eq_one_iff`.
* `Papers.arxiv_2411_04000.bohrQuadCoeffSum`,
  `Papers.arxiv_2411_04000.bohr_quadCoeff_le_one`,
  `Papers.arxiv_2411_04000.bohr_quadCoeff_eq_one_iff`.
* `Papers.arxiv_2411_04000.bohrRefinedSqSum`,
  `Papers.arxiv_2411_04000.exists_counterexample_thm23_printed_finSix`,
  `Papers.arxiv_2411_04000.bohr_refinedSq_le_one`,
  `Papers.arxiv_2411_04000.bohr_refinedSq_half_le_one`,
  `Papers.arxiv_2411_04000.bohr_refinedSq_eq_one_iff`.
* `Papers.arxiv_2411_04000.exists_pow_smul_isUnitBallHolomorphicOn`,
  `Papers.arxiv_2411_04000.exists_counterexample_thm24_unconstrained_mu`,
  `Papers.arxiv_2411_04000.refined_weighted_bohr_simplyConnected_le`,
  `Papers.arxiv_2411_04000.le_refinedWeightedBohrFuncRadius_of_simplyConnected`,
  `Papers.arxiv_2411_04000.le_refinedWeightedBohrRadius_complex_clm`,
  `Papers.arxiv_2411_04000.refinedWeightedBohrRadius_complex_clm_pos`,
  `Papers.arxiv_2411_04000.refinedWeightedBohrRadius_finTwo_eq_zero`.

## Source correspondence

* Section 2.1 (`main.tex` lines 383–418, 675–762): equation `\label{e-2.3a}` (`areaPoly`),
  Theorem 2.1 `\label{th-3.3}` (`bohrAreaPolySum`, `bohr_areaPoly_le_one`,
  `bohr_areaPoly_eq_one_iff`), Theorem 2.2 `\label{th-3.4}` (`bohrQuadCoeffSum`,
  `bohr_quadCoeff_le_one`, `bohr_quadCoeff_eq_one_iff`), and Theorem 2.3 `\label{th-3.5}`
  (`bohrRefinedSqSum`, `exists_counterexample_thm23_printed_finSix`, `bohr_refinedSq_le_one`,
  `bohr_refinedSq_half_le_one`, `bohr_refinedSq_eq_one_iff`).
* Section 2.2 (`main.tex` lines 466–492, 764–789): Theorem 2.4 `\label{BS-thm-4.9}`
  (`exists_pow_smul_isUnitBallHolomorphicOn`, `exists_counterexample_thm24_unconstrained_mu`,
  `refined_weighted_bohr_simplyConnected_le`,
  `le_refinedWeightedBohrFuncRadius_of_simplyConnected`,
  `le_refinedWeightedBohrRadius_complex_clm`, `refinedWeightedBohrRadius_complex_clm_pos`,
  `refinedWeightedBohrRadius_finTwo_eq_zero`).

## Formalization Notes

* Scalar initial term in Section 2.1: the
  proofs on `main.tex` lines 676, 715, and 744 assume `A_0 = a_0 I`, which is omitted from the
  displayed statements; as shown by `exists_counterexample_nonscalar_a0_finTwo` in
  `Papers.arxiv_2411_04000.OperatorCoefficientBounds` (and
  `refinedWeightedBohrRadius_finTwo_eq_zero` below), without `A_0 = a_0 I` already the unimproved
  Bohr majorant exceeds `1` for every `r ∈ (0, 1)` on `ℂ²`.
* Theorem 2.3 (`\label{th-3.5}`, `main.tex` lines 412–418 and 746–747): in `main.tex` line 747,
  combining `a + (1 - a^2) / 2` with the squared-remainder upper bound divides the remainder by
  `48` instead of `24`. With the printed factor `2 / 3` on `(1 + λ_H) r / (1 - r)`,
  `exists_counterexample_thm23_printed_finSix` constructs a scalar-initial contraction on
  `B(0, 1)` valued in `B(ℂ⁶)` at `r = 1 / 3` for which `𝒜 > 1`. Replacing `2 / 3` by any
  `β ∈ [0, 1 / 2]` (with sharp endpoint `β = 1 / 2`, matching equation `(1.4)` when `Ω = B(0, 1)`)
  yields the valid bound and equality characterization in `bohr_refinedSq_le_one`,
  `bohr_refinedSq_half_le_one`, and `bohr_refinedSq_eq_one_iff`.
* Theorem 2.4 (`\label{BS-thm-4.9}`, `main.tex` lines 478–492 and 783–787): in `main.tex` lines
  783–786, checking `lim_{|a_m| → 1⁻} 𝒩*(|a_m|, φ_m) ≤ 0` does not ensure `𝒩*(|a_m|, φ_m) ≤ 0`
  for all `|a_m| ∈ [0, 1)` when `μ : [0, 1] → [0, ∞)` is unconstrained;
  `exists_counterexample_thm24_unconstrained_mu` exhibits a counterexample at `Ω = B(0, 1)`,
  `H = ℂ`, `m = 0`, `p = 1`, `φ_n(r) = r^n`, `μ = 10`, and `r = 1 / 4 < 1 / 3`. Imposing the
  quantitative upper bound on `μ(r)` from the second-order power estimate
  (`one_sub_rpow_ge_half_add`) establishes `refined_weighted_bohr_simplyConnected_le` (recovering
  `μ = 1` on `[0, 1 / 3]` in the classical geometric case). Moreover, in Definition 2.2
  (`main.tex` lines 471–473), the infimum defining `R^μ_{p,q,m,φ}(Ω, B(H))` ranges over maps
  without requiring `A_m = a_m I`, so for `dim H ≥ 2` the unconditioned radius vanishes
  (`refinedWeightedBohrRadius_finTwo_eq_zero`), whereas on `H = ℂ` every operator is scalar and
  `le_refinedWeightedBohrRadius_complex_clm` holds unconditionally.
-/

public section

namespace Papers.arxiv_2411_04000

open Filter Finset Metric Set Topology
open scoped BigOperators ComplexConjugate InnerProductSpace Real

/-! ### Section 1: Shared Operator and Majorant Helpers -/

private lemma norm_smul_one_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] (c : ℂ) : ‖c • (1 : H →L[ℂ] H)‖ = ‖c‖ := by
  rw [norm_smul, show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
    ContinuousLinearMap.norm_id, mul_one]

private lemma isPreconnected_of_isSimplyConnected {Ω : Set ℂ} (hΩs : IsSimplyConnected Ω) :
    IsPreconnected Ω := by
  have : SimplyConnectedSpace Ω := hΩs
  exact isPreconnected_iff_preconnectedSpace.mpr inferInstance

private lemma opBohrMajorant_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : E) (r : ℝ) : opBohrMajorant (fun _ : ℂ ↦ c) r = ‖c‖ := by
  rw [opBohrMajorant_def, show (fun n : ℕ ↦ ‖maclaurinCoeff (fun _ : ℂ ↦ c) n‖ * r ^ n) =
    fun n ↦ if n = 0 then ‖c‖ else 0 from funext fun n ↦ by
      rw [maclaurinCoeff_const]; split_ifs with hn <;> simp [hn], tsum_ite_eq]

private lemma opSubdiskArea_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : E) (r : ℝ) : opSubdiskArea (fun _ : ℂ ↦ c) r = 0 := by
  rw [opSubdiskArea_def, show
      (fun n : ℕ ↦ (n : ℝ) * ‖maclaurinCoeff (fun _ : ℂ ↦ c) n‖ ^ 2 * r ^ (2 * n)) = fun _ ↦ 0
    from funext fun n ↦ by rw [maclaurinCoeff_const]; split_ifs with hn <;> simp [hn], tsum_zero]

private lemma opBohrMajorant_le_add_half_one_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ)
    (hball : ball (0 : ℂ) 1 ⊆ Ω) {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (1 + 2 * lambdaH H Ω)) :
    0 < lambdaH H Ω ∧ r < 1 ∧ ‖a₀‖ ≤ 1 ∧
      opBohrMajorant f r ≤ ‖a₀‖ + (1 - ‖a₀‖ ^ 2) / 2 := by
  set lam := lambdaH H Ω
  have hlam_pos : 0 < lam := lambdaH_pos H hΩo hΩs hΩ hball
  have hr1 : r < 1 := hr.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hf0 : f 0 = a₀ • (1 : H →L[ℂ] H) := by simpa using ha₀
  have ha1 : ‖a₀‖ ≤ 1 := by
    have h1 := hf.norm_le_one (hball (mem_ball_self zero_lt_one))
    rwa [hf0, norm_smul_one_eq] at h1
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) := (hf.mono hball).differentiableOn
  rw [opBohrMajorant_eq_norm_zero_add_tsum hf_diff hr0 hr1, hf0, norm_smul_one_eq]
  have hcoeff : ∀ n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ≤ lam * (1 - ‖a₀‖ ^ 2) :=
    fun n ↦ norm_maclaurinCoeff_le_lambdaH_mul hball hf ha₀ (Nat.succ_pos n)
  have hs_lhs : Summable fun n : ℕ ↦ ‖maclaurinCoeff f (n + 1)‖ * r ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_norm_maclaurinCoeff_mul_pow hf_diff hr0 hr1)
  have hs_rhs : Summable fun n : ℕ ↦ (lam * (1 - ‖a₀‖ ^ 2) * r) * r ^ n :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have htsum : ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ * r ^ (n + 1) ≤
      lam * (1 - ‖a₀‖ ^ 2) * (r / (1 - r)) := by
    refine (hs_lhs.tsum_le_tsum (fun n ↦ ?_) hs_rhs).trans_eq ?_
    · rw [show (lam * (1 - ‖a₀‖ ^ 2) * r) * r ^ n = lam * (1 - ‖a₀‖ ^ 2) * r ^ (n + 1) by ring]
      exact mul_le_mul_of_nonneg_right (hcoeff n) (pow_nonneg hr0 (n + 1))
    · rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, mul_assoc, div_eq_mul_inv]
  have hlam_r : lam * (r / (1 - r)) ≤ 1 / 2 := by
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hr_mul : r * (1 + 2 * lam) ≤ 1 := (le_div_iff₀ (by positivity)).mp hr
    rw [← mul_div_assoc, div_le_iff₀ h1r]
    linarith
  have h1a2 : 0 ≤ 1 - ‖a₀‖ ^ 2 := by nlinarith [norm_nonneg a₀]
  refine ⟨hlam_pos, hr1, ha1, ?_⟩
  have hstep : lam * (1 - ‖a₀‖ ^ 2) * (r / (1 - r)) ≤ (1 - ‖a₀‖ ^ 2) / 2 := by
    calc lam * (1 - ‖a₀‖ ^ 2) * (r / (1 - r))
        = (1 - ‖a₀‖ ^ 2) * (lam * (r / (1 - r))) := by ring
      _ ≤ (1 - ‖a₀‖ ^ 2) * (1 / 2) := mul_le_mul_of_nonneg_left hlam_r h1a2
      _ = (1 - ‖a₀‖ ^ 2) / 2 := by ring
  linarith

/-! ### Section 2: Area Polynomial and Improved Operator Bohr Inequality -/

/-- The degree-`m` area polynomial
`P(w) = ∑_{j=1}^m ((1 + lam) / (1 + 2 * lam)) ^ (2 * j) * w ^ j`. -/
noncomputable def areaPoly (lam : ℝ) (m : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, ((1 + lam) / (1 + 2 * lam)) ^ (2 * j) * w ^ j

theorem areaPoly_def (lam : ℝ) (m : ℕ) (w : ℝ) :
    areaPoly lam m w =
      ∑ j ∈ Finset.Icc 1 m, ((1 + lam) / (1 + 2 * lam)) ^ (2 * j) * w ^ j := by
  rfl

@[simp, grind =]
theorem areaPoly_zero_right (lam : ℝ) (m : ℕ) : areaPoly lam m 0 = 0 := by
  rw [areaPoly_def]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega), mul_zero]

@[simp, grind =]
theorem areaPoly_zero_deg (lam w : ℝ) : areaPoly lam 0 w = 0 := by
  simp [areaPoly_def]

/-- Non-negativity of `areaPoly lam m w` for `0 ≤ w`. -/
theorem areaPoly_nonneg (lam : ℝ) (m : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ areaPoly lam m w := by
  rw [areaPoly_def]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (pow_nonneg hw j)
  rw [mul_comm 2 j, pow_mul]
  exact sq_nonneg _

/-- Monotonicity of `areaPoly lam m` on `[0, ∞)`. -/
theorem areaPoly_mono (lam : ℝ) (m : ℕ) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    areaPoly lam m w₁ ≤ areaPoly lam m w₂ := by
  rw [areaPoly_def, areaPoly_def]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₁ hw j) ?_
  rw [mul_comm 2 j, pow_mul]
  exact sq_nonneg _

/-- The area-improved operator Bohr functional
`𝒜_{λ_H}^f(r) = opBohrMajorant f r + areaPoly (lambdaH H Ω) m (opSubdiskArea f r)`. -/
noncomputable def bohrAreaPolySum (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ω : Set ℂ) (m : ℕ)
    (f : ℂ → H →L[ℂ] H) (r : ℝ) : ℝ :=
  opBohrMajorant f r + areaPoly (lambdaH H Ω) m (opSubdiskArea f r)

theorem bohrAreaPolySum_def (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ω : Set ℂ) (m : ℕ)
    (f : ℂ → H →L[ℂ] H) (r : ℝ) :
    bohrAreaPolySum H Ω m f r =
      opBohrMajorant f r + areaPoly (lambdaH H Ω) m (opSubdiskArea f r) := by
  rfl

@[simp, grind =]
theorem bohrAreaPolySum_zero (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ω : Set ℂ) (m : ℕ)
    (f : ℂ → H →L[ℂ] H) :
    bohrAreaPolySum H Ω m f 0 = ‖f 0‖ := by
  simp [bohrAreaPolySum_def]

private lemma sum_Icc_one_sixteenth_pow_le (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (1 / 16 : ℝ) ^ j ≤ 1 / 15 := by
  have heq : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, (1 / 16 : ℝ) ^ j =
      (1 - (1 / 16 : ℝ) ^ k) / 15 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, pow_succ]
      ring
  rw [heq m]
  have hnn : 0 ≤ (1 / 16 : ℝ) ^ m := by positivity
  linarith

private lemma bohrAreaPolySum_le_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ)
    (hball : ball (0 : ℂ) 1 ⊆ Ω) {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) (m : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (1 + 2 * lambdaH H Ω)) :
    ‖a₀‖ ≤ 1 ∧ bohrAreaPolySum H Ω m f r ≤ 1 - (7 / 30) * (1 - ‖a₀‖) ^ 2 := by
  obtain ⟨hlam_pos, hr1, ha1, hmaj⟩ :=
    opBohrMajorant_le_add_half_one_sub_sq hΩo hΩs hΩ hball hf ha₀ hr0 hr
  set lam := lambdaH H Ω
  set a := ‖a₀‖
  have ha0 : 0 ≤ a := norm_nonneg a₀
  have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  have h1a2_le : 1 - a ^ 2 ≤ 1 := by nlinarith
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) := (hf.mono hball).differentiableOn
  have harea_coeff : opSubdiskArea f r ≤
      (lam * (1 - a ^ 2)) ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 2 :=
    opSubdiskArea_le_of_coeff_bound hf_diff
      (fun n ↦ norm_maclaurinCoeff_le_lambdaH_mul hball hf ha₀ (Nat.succ_pos n)) hr0 hr1
  have hquot_le : lam * r / (1 - r ^ 2) ≤ (1 + 2 * lam) / (4 * (1 + lam)) := by
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
    have hden_pos : 0 < 4 * (1 + lam) := by positivity
    have hr_mul : r * (1 + 2 * lam) ≤ 1 := (le_div_iff₀ (by positivity)).mp hr
    rw [div_le_div_iff₀ h1r2 hden_pos]
    have hdiff : (1 + 2 * lam) * (1 - r ^ 2) - lam * r * (4 * (1 + lam)) =
        (1 - r * (1 + 2 * lam)) * (1 + 2 * lam + r) := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hr_mul) (by positivity : 0 ≤ 1 + 2 * lam + r)]
  have harea_le : opSubdiskArea f r ≤
      ((1 + 2 * lam) / (4 * (1 + lam))) ^ 2 * (1 - a ^ 2) ^ 2 := by
    refine harea_coeff.trans ?_
    rw [show (lam * (1 - a ^ 2)) ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 2 =
        (lam * r / (1 - r ^ 2)) ^ 2 * (1 - a ^ 2) ^ 2 by rw [div_pow]; ring]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (mul_nonneg hlam_pos.le hr0) (by nlinarith)) hquot_le 2)
      (sq_nonneg _)
  have hpoly_le : areaPoly lam m (opSubdiskArea f r) ≤ (1 - a ^ 2) ^ 2 / 15 := by
    refine (areaPoly_mono lam m (opSubdiskArea_nonneg f r) harea_le).trans ?_
    rw [areaPoly_def]
    have h12_ne : 1 + 2 * lam ≠ 0 := by positivity
    have h11_ne : 1 + lam ≠ 0 := by positivity
    have hterm_le : ∀ j ∈ Finset.Icc 1 m,
        ((1 + lam) / (1 + 2 * lam)) ^ (2 * j) *
          (((1 + 2 * lam) / (4 * (1 + lam))) ^ 2 * (1 - a ^ 2) ^ 2) ^ j ≤
        (1 - a ^ 2) ^ 2 * (1 / 16 : ℝ) ^ j := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hbase : ((1 + lam) / (1 + 2 * lam)) ^ 2 *
          ((1 + 2 * lam) / (4 * (1 + lam))) ^ 2 = (1 / 16 : ℝ) := by
        field_simp [h12_ne, h11_ne]
        ring
      have hsimp : ((1 + lam) / (1 + 2 * lam)) ^ (2 * j) *
          (((1 + 2 * lam) / (4 * (1 + lam))) ^ 2 * (1 - a ^ 2) ^ 2) ^ j =
          ((1 - a ^ 2) ^ 2) ^ j * (1 / 16 : ℝ) ^ j := by
        rw [pow_mul, mul_pow, ← mul_assoc, ← mul_pow, hbase, mul_comm]
      rw [hsimp]
      have hpow_le : ((1 - a ^ 2) ^ 2) ^ j ≤ (1 - a ^ 2) ^ 2 := by
        simpa using pow_le_pow_of_le_one (sq_nonneg _)
          (by nlinarith : (1 - a ^ 2) ^ 2 ≤ 1) hj1
      exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.mul_sum]
    calc (1 - a ^ 2) ^ 2 * ∑ j ∈ Finset.Icc 1 m, (1 / 16 : ℝ) ^ j
        ≤ (1 - a ^ 2) ^ 2 * (1 / 15) :=
          mul_le_mul_of_nonneg_left (sum_Icc_one_sixteenth_pow_le m) (sq_nonneg _)
      _ = (1 - a ^ 2) ^ 2 / 15 := by ring
  refine ⟨ha1, ?_⟩
  rw [bohrAreaPolySum_def]
  have hid : a + (1 - a ^ 2) / 2 + (1 - a ^ 2) ^ 2 / 15 =
      1 - (1 - a) ^ 2 * (15 - 2 * (1 + a) ^ 2) / 30 := by ring
  have hquad : 7 ≤ 15 - 2 * (1 + a) ^ 2 := by nlinarith
  have hrem : (7 / 30 : ℝ) * (1 - a) ^ 2 ≤ (1 - a) ^ 2 * (15 - 2 * (1 + a) ^ 2) / 30 := by
    nlinarith [sq_nonneg (1 - a)]
  linarith

/-- **Area-improved operator Bohr inequality on simply connected domains**: for any proper open
simply connected domain `Ω ⊇ B(0, 1)`, any unit-ball holomorphic map `f : ℂ → H →L[ℂ] H` on `Ω`
with scalar initial term `maclaurinCoeff f 0 = a₀ • 1`, any degree `m : ℕ`, and any
`0 ≤ r ≤ 1 / (1 + 2 * lambdaH H Ω)`, we have `bohrAreaPolySum H Ω m f r ≤ 1`. -/
theorem bohr_areaPoly_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω) (m : ℕ)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (1 + 2 * lambdaH H Ω)) :
    bohrAreaPolySum H Ω m f r ≤ 1 := by
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [bohrAreaPolySum_def, opBohrMajorant_def, opSubdiskArea_def]
    simp [Subsingleton.elim (maclaurinCoeff f _) (0 : H →L[ℂ] H)]
  · obtain ⟨_, hbd⟩ := bohrAreaPolySum_le_sub_sq hΩo hΩs hΩ hball hf ha₀ m hr0 hr
    nlinarith [sq_nonneg (1 - ‖a₀‖)]

/-- **Equality characterization for the area-improved operator Bohr inequality**: on a nontrivial
Hilbert space `H` and proper open simply connected domain `Ω ⊇ B(0, 1)`, equality
`bohrAreaPolySum H Ω m f r = 1` holds for `0 ≤ r ≤ 1 / (1 + 2 * lambdaH H Ω)` if and only if
`f` is identically `c • 1` on `Ω` with `‖c‖ = 1`. -/
theorem bohr_areaPoly_eq_one_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω) (m : ℕ)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (1 + 2 * lambdaH H Ω)) :
    bohrAreaPolySum H Ω m f r = 1 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun _ ↦ c • (1 : H →L[ℂ] H)) Ω := by
  constructor
  · intro heq
    obtain ⟨_, hbd⟩ := bohrAreaPolySum_le_sub_sq hΩo hΩs hΩ hball hf ha₀ m hr0 hr
    have ha_sq : (1 - ‖a₀‖) ^ 2 ≤ 0 := by linarith
    have ha_eq : ‖a₀‖ = 1 := by nlinarith [sq_nonneg (1 - ‖a₀‖)]
    refine ⟨a₀, ha_eq, eqOn_const_of_maclaurinCoeff_zero_eq_smul_one_of_isConnected hΩo
      (isPreconnected_of_isSimplyConnected hΩs) hball hf ha_eq (by simpa using ha₀)⟩
  · rintro ⟨c, hc, hEq⟩
    have hball_eq : EqOn f (fun _ ↦ c • (1 : H →L[ℂ] H)) (ball 0 1) := hEq.mono hball
    rw [bohrAreaPolySum_def, opBohrMajorant_congr hball_eq, opSubdiskArea_congr hball_eq,
      opBohrMajorant_const, opSubdiskArea_const, areaPoly_zero_right, add_zero, norm_smul_one_eq,
      hc]

/-! ### Section 3: Quadratic-Coefficient Operator Bohr Inequality -/

/-- The quadratic-coefficient operator Bohr functional
`ℬ_{λ_H}^f(β, r) = ‖maclaurinCoeff f 0‖ + ∑' n, (‖A_{n+1}‖ + β * ‖A_{n+1}‖ ^ 2) * r ^ (n + 1)`. -/
noncomputable def bohrQuadCoeffSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (β r : ℝ) : ℝ :=
  ‖maclaurinCoeff f 0‖ +
    ∑' n : ℕ, (‖maclaurinCoeff f (n + 1)‖ + β * ‖maclaurinCoeff f (n + 1)‖ ^ 2) * r ^ (n + 1)

theorem bohrQuadCoeffSum_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (β r : ℝ) :
    bohrQuadCoeffSum f β r =
      ‖maclaurinCoeff f 0‖ +
        ∑' n : ℕ,
          (‖maclaurinCoeff f (n + 1)‖ + β * ‖maclaurinCoeff f (n + 1)‖ ^ 2) * r ^ (n + 1) := by
  rfl

@[simp, grind =]
theorem bohrQuadCoeffSum_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (β : ℝ) : bohrQuadCoeffSum f β 0 = ‖f 0‖ := by
  simp [bohrQuadCoeffSum_def]

private lemma bohrQuadCoeffSum_le_sub_cube {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ)
    (hball : ball (0 : ℂ) 1 ⊆ Ω) {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (4 * lambdaH H Ω))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (1 + 2 * lambdaH H Ω)) :
    ‖a₀‖ ≤ 1 ∧ bohrQuadCoeffSum f β r ≤ 1 - (3 / 8) * (1 - ‖a₀‖) ^ 3 := by
  set lam := lambdaH H Ω
  set a := ‖a₀‖
  have hlam_pos : 0 < lam := lambdaH_pos H hΩo hΩs hΩ hball
  have hr1 : r < 1 := hr.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have hf0 : f 0 = a₀ • (1 : H →L[ℂ] H) := by simpa using ha₀
  have ha1 : a ≤ 1 := by
    have h1 := hf.norm_le_one (hball (mem_ball_self zero_lt_one))
    rwa [hf0, norm_smul_one_eq] at h1
  have ha0 : 0 ≤ a := norm_nonneg a₀
  have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  let C : ℝ := lam * (1 - a ^ 2) + β * (lam * (1 - a ^ 2)) ^ 2
  have hterm_le : ∀ n : ℕ,
      (‖maclaurinCoeff f (n + 1)‖ + β * ‖maclaurinCoeff f (n + 1)‖ ^ 2) * r ^ (n + 1) ≤
      (C * r) * r ^ n := by
    intro n
    have hc := norm_maclaurinCoeff_le_lambdaH_mul hball hf ha₀ (Nat.succ_pos n)
    have hsq : ‖maclaurinCoeff f (n + 1)‖ ^ 2 ≤ (lam * (1 - a ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hc 2
    rw [show (C * r) * r ^ n = C * r ^ (n + 1) by ring]
    exact mul_le_mul_of_nonneg_right
      (add_le_add hc (mul_le_mul_of_nonneg_left hsq hβ0)) (pow_nonneg hr0 (n + 1))
  have hs_rhs : Summable fun n : ℕ ↦ (C * r) * r ^ n :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (C * r)
  have hs_lhs : Summable fun n : ℕ ↦
      (‖maclaurinCoeff f (n + 1)‖ + β * ‖maclaurinCoeff f (n + 1)‖ ^ 2) * r ^ (n + 1) :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hterm_le hs_rhs
  have htsum_le : ∑' n : ℕ,
      (‖maclaurinCoeff f (n + 1)‖ + β * ‖maclaurinCoeff f (n + 1)‖ ^ 2) * r ^ (n + 1) ≤
      C * (r / (1 - r)) :=
    (hs_lhs.tsum_le_tsum hterm_le hs_rhs).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, mul_assoc, div_eq_mul_inv])
  have hlam_r : lam * (r / (1 - r)) ≤ 1 / 2 := by
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    have hr_mul : r * (1 + 2 * lam) ≤ 1 := (le_div_iff₀ (by positivity)).mp hr
    rw [← mul_div_assoc, div_le_iff₀ h1r]
    linarith
  have hbeta_lam : β * lam ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * lam)).mp hβ
    linarith
  have hCr : C * (r / (1 - r)) ≤ (1 - a ^ 2) / 2 + (1 - a ^ 2) ^ 2 / 8 := by
    have h1 : C * (r / (1 - r)) =
        ((1 - a ^ 2) + (β * lam) * (1 - a ^ 2) ^ 2) * (lam * (r / (1 - r))) := by
      dsimp [C]; ring
    rw [h1]
    have h2 : (1 - a ^ 2) + (β * lam) * (1 - a ^ 2) ^ 2 ≤
        (1 - a ^ 2) + (1 / 4) * (1 - a ^ 2) ^ 2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hbeta_lam (sq_nonneg _))
    calc ((1 - a ^ 2) + (β * lam) * (1 - a ^ 2) ^ 2) * (lam * (r / (1 - r)))
        ≤ ((1 - a ^ 2) + (1 / 4) * (1 - a ^ 2) ^ 2) * (1 / 2) :=
          mul_le_mul h2 hlam_r (by positivity) (by positivity)
      _ = (1 - a ^ 2) / 2 + (1 - a ^ 2) ^ 2 / 8 := by ring
  refine ⟨ha1, ?_⟩
  rw [bohrQuadCoeffSum_def, ha₀, norm_smul_one_eq]
  have hid : a + (1 - a ^ 2) / 2 + (1 - a ^ 2) ^ 2 / 8 =
      1 - (1 - a) ^ 3 * (3 + a) / 8 := by ring
  have hcube_nn : 0 ≤ (1 - a) ^ 3 := pow_nonneg (sub_nonneg.mpr ha1) 3
  have hrem : (3 / 8 : ℝ) * (1 - a) ^ 3 ≤ (1 - a) ^ 3 * (3 + a) / 8 := by nlinarith
  linarith

/-- **Quadratic-coefficient operator Bohr inequality on simply connected domains**: for a proper
open simply connected domain `Ω ⊇ B(0, 1)`, a unit-ball holomorphic map `f : ℂ → H →L[ℂ] H` on
`Ω` with `maclaurinCoeff f 0 = a₀ • 1`, `0 ≤ β ≤ 1 / (4 * lambdaH H Ω)`, and
`0 ≤ r ≤ 1 / (1 + 2 * lambdaH H Ω)`, we have `bohrQuadCoeffSum f β r ≤ 1`. -/
theorem bohr_quadCoeff_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (4 * lambdaH H Ω))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (1 + 2 * lambdaH H Ω)) :
    bohrQuadCoeffSum f β r ≤ 1 := by
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [bohrQuadCoeffSum_def]
    simp [Subsingleton.elim (maclaurinCoeff f _) (0 : H →L[ℂ] H)]
  · obtain ⟨ha1, hbd⟩ := bohrQuadCoeffSum_le_sub_cube hΩo hΩs hΩ hball hf ha₀ hβ0 hβ hr0 hr
    have hcube_nn : 0 ≤ (1 - ‖a₀‖) ^ 3 := pow_nonneg (sub_nonneg.mpr ha1) 3
    linarith

/-- **Equality characterization for the quadratic-coefficient operator Bohr inequality**: on a
nontrivial Hilbert space `H` and proper open simply connected domain `Ω ⊇ B(0, 1)`, equality
`bohrQuadCoeffSum f β r = 1` holds if and only if `f` is identically `c • 1` on `Ω` with
`‖c‖ = 1`. -/
theorem bohr_quadCoeff_eq_one_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (4 * lambdaH H Ω))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (1 + 2 * lambdaH H Ω)) :
    bohrQuadCoeffSum f β r = 1 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun _ ↦ c • (1 : H →L[ℂ] H)) Ω := by
  constructor
  · intro heq
    obtain ⟨ha1, hbd⟩ := bohrQuadCoeffSum_le_sub_cube hΩo hΩs hΩ hball hf ha₀ hβ0 hβ hr0 hr
    have hcube_le : (1 - ‖a₀‖) ^ 3 ≤ 0 := by linarith
    have ha_eq : ‖a₀‖ = 1 := by
      by_contra hne
      have hpos : 0 < 1 - ‖a₀‖ := sub_pos.mpr (lt_of_le_of_ne ha1 hne)
      linarith [pow_pos hpos 3]
    refine ⟨a₀, ha_eq, eqOn_const_of_maclaurinCoeff_zero_eq_smul_one_of_isConnected hΩo
      (isPreconnected_of_isSimplyConnected hΩs) hball hf ha_eq (by simpa using ha₀)⟩
  · rintro ⟨c, hc, hEq⟩
    have hball_eq : EqOn f (fun _ ↦ c • (1 : H →L[ℂ] H)) (ball 0 1) := hEq.mono hball
    rw [bohrQuadCoeffSum_def]
    simp_rw [maclaurinCoeff_congr hball_eq, maclaurinCoeff_const]
    simp [hc]

/-! ### Section 4: Refined Squared-Remainder Bohr Inequality and `ℂ⁶` Counterexample -/

/-- The refined squared-coefficient operator Bohr functional with parameter `β`:
`opBohrMajorant f r + ((1 + λ_H) / (2 * λ_H * (1 + ‖A_0‖)) + β * (1 + λ_H) * r / (1 - r)) *
  ∑' n, ‖A_{n+1}‖ ^ 2 * r ^ (2 * (n + 1))`. -/
noncomputable def bohrRefinedSqSum (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ω : Set ℂ) (β : ℝ)
    (f : ℂ → H →L[ℂ] H) (r : ℝ) : ℝ :=
  opBohrMajorant f r +
    ((1 + lambdaH H Ω) / (2 * lambdaH H Ω * (1 + ‖maclaurinCoeff f 0‖)) +
      β * (1 + lambdaH H Ω) * r / (1 - r)) *
      ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))

theorem bohrRefinedSqSum_def (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ω : Set ℂ) (β : ℝ)
    (f : ℂ → H →L[ℂ] H) (r : ℝ) :
    bohrRefinedSqSum H Ω β f r =
      opBohrMajorant f r +
        ((1 + lambdaH H Ω) / (2 * lambdaH H Ω * (1 + ‖maclaurinCoeff f 0‖)) +
          β * (1 + lambdaH H Ω) * r / (1 - r)) *
          ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) := by
  rfl

@[simp, grind =]
theorem bohrRefinedSqSum_zero (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Ω : Set ℂ) (β : ℝ)
    (f : ℂ → H →L[ℂ] H) : bohrRefinedSqSum H Ω β f 0 = ‖f 0‖ := by
  simp [bohrRefinedSqSum_def]

/-- **Counterexample on `ℂ⁶` to the printed `2 / 3` prefactor**: on `Ω = B(0, 1)` (proper open
simply connected containing `B(0, 1)`, with `lambdaH (ℂ⁶) Ω = 1`) and `r = 1 / 3 =
1 / (1 + 2 * lambdaH (ℂ⁶) Ω)`, there exists a unit-ball holomorphic operator map `f` on `B(0, 1)`
with scalar initial value `maclaurinCoeff f 0 = (9 / 10) • 1` (`‖(9 / 10 : ℂ)‖ < 1`) such that
`1 < bohrRefinedSqSum (EuclideanSpace ℂ (Fin 6)) (ball 0 1) (2 / 3) f (1 / 3)`. -/
theorem exists_counterexample_thm23_printed_finSix :
    ∃ (f : ℂ → EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ (Fin 6)) (a₀ : ℂ),
      IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) f ∧
      ‖a₀‖ < 1 ∧
      maclaurinCoeff f 0 = a₀ • (1 : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ (Fin 6)) ∧
      1 < bohrRefinedSqSum (EuclideanSpace ℂ (Fin 6)) (ball (0 : ℂ) 1) (2 / 3) f (1 / 3) := by
  let H := EuclideanSpace ℂ (Fin 6)
  let e : Fin 6 → H := fun k ↦ EuclideanSpace.single k (1 : ℂ)
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 6)
  have he_norm : ∀ k : Fin 6, ‖e k‖ = 1 := horth.1
  have he_inner : ∀ (k : Fin 6) (x : H), ⟪e k, x⟫_ℂ = x.ofLp k := fun k x ↦ by
    dsimp [e]; rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  let P : Fin 6 → H →L[ℂ] H := fun k ↦ (innerSL ℂ (e k)).smulRight (e k)
  let ψ : Fin 6 → ℂ → ℂ := fun k z ↦ Complex.diskMoebiusAdd (9 / 10 : ℝ) (z ^ (k.val + 1))
  let f : ℂ → H →L[ℂ] H := fun z ↦ ∑ k : Fin 6, ψ k z • P k
  have hsc_m : Complex.IsDiskSchur (Complex.diskMoebiusAdd (9 / 10 : ℝ)) :=
    Complex.isDiskSchur_diskMoebiusAdd (by norm_num)
  have hpow_maps : ∀ k : Fin 6, MapsTo (fun z : ℂ ↦ z ^ (k.val + 1)) (ball 0 1) (ball 0 1) :=
    fun k z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (Nat.succ_ne_zero _)
  have hψ_diff : ∀ k : Fin 6, DifferentiableOn ℂ (ψ k) (ball 0 1) := fun k ↦
    hsc_m.differentiableOn.comp (differentiable_pow (k.val + 1)).differentiableOn (hpow_maps k)
  have hψ_le : ∀ (k : Fin 6) {z : ℂ}, z ∈ ball (0 : ℂ) 1 → ‖ψ k z‖ ≤ 1 := fun k _ hz ↦
    hsc_m.norm_le_one (hpow_maps k hz)
  have hfz_coord : ∀ (z : ℂ) (x : H) (j : Fin 6), (f z x).ofLp j = ψ j z * x.ofLp j := by
    intro z x j
    rw [← he_inner j (f z x)]
    dsimp only [f, P]
    rw [sum_apply, inner_sum, Finset.sum_eq_single j]
    · rw [smul_apply, ContinuousLinearMap.smulRight_apply, inner_smul_right, inner_smul_right,
        show (innerSL ℂ (e j)) x = x.ofLp j from he_inner j x, inner_self_eq_norm_sq_to_K,
        he_norm]
      simp
    · intro k _ hkj
      rw [smul_apply, ContinuousLinearMap.smulRight_apply, inner_smul_right, inner_smul_right,
        horth.2 hkj.symm, mul_zero, mul_zero]
    · simp
  have hf : IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) f := by
    refine ⟨(DifferentiableOn.sum (u := Finset.univ) fun k _ ↦
        (hψ_diff k).smul_const (P k)).congr (fun z _ ↦ by simp [f]),
      fun z hz ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hfz_coord z x j, norm_mul, mul_pow]
    have hψ2 : ‖ψ j z‖ ^ 2 ≤ 1 := by nlinarith [hψ_le j hz, norm_nonneg (ψ j z)]
    nlinarith [sq_nonneg ‖x.ofLp j‖]
  have hf0 : maclaurinCoeff f 0 = ((9 / 10 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    rw [maclaurinCoeff_zero]
    ext x
    refine ext_inner_left ℂ fun y ↦ ?_
    have hdiff_zero : ‖f 0 x - ((9 / 10 : ℝ) : ℂ) • x‖ ^ 2 ≤ 0 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).le
      have hψ0 : ψ j 0 = ((9 / 10 : ℝ) : ℂ) := by
        simp [ψ, Complex.diskMoebiusAdd_apply, zero_pow (Nat.succ_ne_zero _)]
      have hsub : (f 0 x - ((9 / 10 : ℝ) : ℂ) • x).ofLp j = 0 := by
        change (f 0 x).ofLp j - ((9 / 10 : ℝ) : ℂ) * x.ofLp j = 0
        rw [hfz_coord, hψ0, sub_self]
      rw [hsub, norm_zero, sq, mul_zero]
    have hzero : f 0 x = ((9 / 10 : ℝ) : ℂ) • x :=
      sub_eq_zero.mp
        (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (f 0 x - ((9 / 10 : ℝ) : ℂ) • x)]))
    rw [hzero]; rfl
  have hcoeff_ge : ∀ k : Fin 6, (19 / 100 : ℝ) ≤ ‖maclaurinCoeff f (k.val + 1)‖ := by
    intro k
    set m := k.val + 1
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ (e k)).comp (ContinuousLinearMap.apply ℂ H (e k))
    have hL_le : ∀ T : H →L[ℂ] H, ‖L T‖ ≤ ‖T‖ := fun T ↦ by
      change ‖⟪e k, T (e k)⟫_ℂ‖ ≤ ‖T‖
      calc ‖⟪e k, T (e k)⟫_ℂ‖ ≤ ‖e k‖ * ‖T (e k)‖ := norm_inner_le_norm _ _
        _ ≤ ‖e k‖ * (‖T‖ * ‖e k‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm (e k)) (norm_nonneg _)
        _ = ‖T‖ := by rw [he_norm]; ring
    have hLf_eq : L ∘ f = ψ k := by
      ext z
      change ⟪e k, f z (e k)⟫_ℂ = ψ k z
      have hek_k : (e k).ofLp k = 1 := by
        rw [← he_inner, inner_self_eq_norm_sq_to_K, he_norm]; simp
      rw [he_inner, hfz_coord, hek_k, mul_one]
    let g : ℂ → ℂ := fun z ↦ ((19 / 100 : ℝ) : ℂ) * (1 + ((9 / 10 : ℝ) : ℂ) * z ^ m)⁻¹
    have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 + ((9 / 10 : ℝ) : ℂ) * z ^ m ≠ 0 := by
      intro z hz h0
      have hlt : ‖((9 / 10 : ℝ) : ℂ) * z ^ m‖ < 1 := by
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10)]
        have hzm : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
        linarith
      have h1 : ‖((9 / 10 : ℝ) : ℂ) * z ^ m‖ = 1 := by
        have := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one]
      linarith
    have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun z hz ↦
      (((differentiableWithinAt_const (1 : ℂ)).add
        ((differentiableWithinAt_const _).mul (differentiableWithinAt_id.pow m))).inv
        (hden_ne z hz)).const_mul _
    have hψ_decomp : EqOn (ψ k) (fun z ↦ ((9 / 10 : ℝ) : ℂ) + z ^ m • g z) (ball 0 1) := by
      intro z hz
      have hne := hden_ne z hz
      dsimp only [ψ, g, m] at hne ⊢
      rw [Complex.diskMoebiusAdd_apply, smul_eq_mul]
      field_simp [hne]
      push_cast
      ring
    have hψ_coeff : maclaurinCoeff (ψ k) m = ((19 / 100 : ℝ) : ℂ) := by
      rw [maclaurinCoeff_congr hψ_decomp m]
      have hcd1 : ContDiffAt ℂ m (fun _ : ℂ ↦ ((9 / 10 : ℝ) : ℂ)) 0 := contDiffAt_const
      have hcd2 : ContDiffAt ℂ m (fun z : ℂ ↦ z ^ m • g z) 0 :=
        (((differentiable_pow m).differentiableOn.smul hg_diff).contDiffOn isOpen_ball
          |>.contDiffAt (ball_mem_nhds 0 one_pos)).of_le (le_top : (m : WithTop ℕ∞) ≤ ⊤)
      rw [maclaurinCoeff_def, iteratedDeriv_fun_add hcd1 hcd2, smul_add,
        ← maclaurinCoeff_def, ← maclaurinCoeff_def, maclaurinCoeff_const,
        ite_eq_right_iff.mpr (fun hm0 ↦ absurd hm0 (Nat.succ_ne_zero _)), zero_add,
        maclaurinCoeff_pow_smul hg_diff m m, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
        Nat.sub_self, maclaurinCoeff_zero]
      simp [g]
    have hnorm_L : ‖L (maclaurinCoeff f m)‖ = 19 / 100 := by
      rw [map_maclaurinCoeff L hf.1 m, hLf_eq, hψ_coeff,
        Complex.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 100)]
    linarith [hL_le (maclaurinCoeff f m)]
  have hc0_norm : ‖maclaurinCoeff f 0‖ = 9 / 10 := by
    rw [hf0, norm_smul_one_eq, Complex.norm_of_nonneg (by norm_num)]
  have hc_ge : ∀ n : ℕ, n < 6 → (19 / 100 : ℝ) ≤ ‖maclaurinCoeff f (n + 1)‖ :=
    fun n hn ↦ hcoeff_ge ⟨n, hn⟩
  have hs1 : Summable fun n : ℕ ↦ ‖maclaurinCoeff f n‖ * (1 / 3 : ℝ) ^ n :=
    summable_norm_maclaurinCoeff_mul_pow hf.1 (by norm_num) (by norm_num)
  have hmaj_ge : (72526 / 72900 : ℝ) ≤ opBohrMajorant f (1 / 3) := by
    rw [opBohrMajorant_def]
    have hsum7 := hs1.sum_le_tsum (Finset.range 7) (fun n _ ↦ by positivity)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hc0_norm] at hsum7
    have h1 := hc_ge 0 (by decide)
    have h2 := hc_ge 1 (by decide)
    have h3 := hc_ge 2 (by decide)
    have h4 := hc_ge 3 (by decide)
    have h5 := hc_ge 4 (by decide)
    have h6 := hc_ge 5 (by decide)
    linarith
  have hs2 : Summable fun n : ℕ ↦ ‖maclaurinCoeff f (n + 1)‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (n + 1)) :=
    (summable_nat_add_iff 1).mpr
      (summable_norm_maclaurinCoeff_sq_mul_pow hf.1 (by norm_num) (by norm_num))
  have hsq_ge : (361 / 81000 : ℝ) ≤
      ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ 2 * (1 / 3 : ℝ) ^ (2 * (n + 1)) := by
    have hsum2 := hs2.sum_le_tsum (Finset.range 2) (fun n _ ↦ by positivity)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum2
    have h1 : (19 / 100 : ℝ) ^ 2 ≤ ‖maclaurinCoeff f 1‖ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (hc_ge 0 (by decide)) 2
    have h2 : (19 / 100 : ℝ) ^ 2 ≤ ‖maclaurinCoeff f 2‖ ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (hc_ge 1 (by decide)) 2
    linarith
  refine ⟨f, ((9 / 10 : ℝ) : ℂ), hf, ?_, hf0, ?_⟩
  · rw [Complex.norm_of_nonneg (by norm_num)]; norm_num
  · rw [bohrRefinedSqSum_def, lambdaH_ball_zero_one H, hc0_norm]
    have hpref : (1 + (1 : ℝ)) / (2 * 1 * (1 + 9 / 10)) +
        (2 / 3 : ℝ) * (1 + 1) * (1 / 3) / (1 - 1 / 3) = 68 / 57 := by norm_num
    rw [hpref]
    linarith

private lemma bohrRefinedSqSum_le_sub_cube {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {Ω : Set ℂ}
    (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω) (hΩ : Ω ≠ Set.univ)
    (hball : ball (0 : ℂ) 1 ⊆ Ω) {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (1 + 2 * lambdaH H Ω)) :
    ‖a₀‖ ≤ 1 ∧ bohrRefinedSqSum H Ω β f r ≤ 1 - (5 / 16) * (1 - ‖a₀‖) ^ 3 := by
  obtain ⟨hlam_pos, hr1, ha1, hmaj⟩ :=
    opBohrMajorant_le_add_half_one_sub_sq hΩo hΩs hΩ hball hf ha₀ hr0 hr
  set lam := lambdaH H Ω
  set a := ‖a₀‖
  have ha0 : 0 ≤ a := norm_nonneg a₀
  have hf_diff : DifferentiableOn ℂ f (ball 0 1) := (hf.mono hball).differentiableOn
  have hs_lhs : Summable fun n : ℕ ↦ ‖maclaurinCoeff f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_norm_maclaurinCoeff_sq_mul_pow hf_diff hr0 hr1)
  have hr2_lt : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 two_ne_zero
  have hs_rhs : Summable fun n : ℕ ↦ ((lam * (1 - a ^ 2)) ^ 2 * r ^ 2) * (r ^ 2) ^ n :=
    (summable_geometric_of_lt_one (sq_nonneg r) hr2_lt).mul_left _
  have hsq_tsum : ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) ≤
      (lam * (1 - a ^ 2)) ^ 2 * (r ^ 2 / (1 - r ^ 2)) := by
    refine (hs_lhs.tsum_le_tsum (fun n ↦ ?_) hs_rhs).trans_eq ?_
    · have hc := norm_maclaurinCoeff_le_lambdaH_mul hball hf ha₀ (Nat.succ_pos n)
      have hsq : ‖maclaurinCoeff f (n + 1)‖ ^ 2 ≤ (lam * (1 - a ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hc 2
      rw [show ((lam * (1 - a ^ 2)) ^ 2 * r ^ 2) * (r ^ 2) ^ n =
          (lam * (1 - a ^ 2)) ^ 2 * r ^ (2 * (n + 1)) by ring]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    · rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg r) hr2_lt, mul_assoc, div_eq_mul_inv]
  have hr_mul : r * (1 + 2 * lam) ≤ 1 := (le_div_iff₀ (by positivity)).mp hr
  have hlam2_r2 : lam ^ 2 * (r ^ 2 / (1 - r ^ 2)) ≤ lam / (4 * (1 + lam)) := by
    have h1r2 : 0 < 1 - r ^ 2 := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ h1r2 (by positivity : 0 < 4 * (1 + lam))]
    have hdiff : lam * (1 - r ^ 2) - lam ^ 2 * r ^ 2 * (4 * (1 + lam)) =
        lam * (1 - r * (1 + 2 * lam)) * (1 + r * (1 + 2 * lam)) := by ring
    nlinarith [mul_nonneg (mul_nonneg hlam_pos.le (sub_nonneg.mpr hr_mul))
      (by positivity : 0 ≤ 1 + r * (1 + 2 * lam))]
  have hsq_bd : ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)) ≤
      (lam / (4 * (1 + lam))) * (1 - a ^ 2) ^ 2 := by
    refine hsq_tsum.trans ?_
    rw [show (lam * (1 - a ^ 2)) ^ 2 * (r ^ 2 / (1 - r ^ 2)) =
        (lam ^ 2 * (r ^ 2 / (1 - r ^ 2))) * (1 - a ^ 2) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hlam2_r2 (sq_nonneg _)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hr_div : r / (1 - r) ≤ 1 / (2 * lam) := by
    rw [div_le_div_iff₀ h1r (by positivity : 0 < 2 * lam)]
    linarith
  have hpref_nn : 0 ≤ (1 + lam) / (2 * lam * (1 + a)) +
      β * (1 + lam) * r / (1 - r) := by positivity
  have hpref_le : (1 + lam) / (2 * lam * (1 + a)) + β * (1 + lam) * r / (1 - r) ≤
      ((1 + lam) / (2 * lam)) * (1 / (1 + a) + 1 / 2) := by
    have hterm2 : β * (1 + lam) * r / (1 - r) ≤ ((1 + lam) / (2 * lam)) * (1 / 2) := by
      rw [show β * (1 + lam) * r / (1 - r) = β * (1 + lam) * (r / (1 - r)) by ring]
      calc β * (1 + lam) * (r / (1 - r))
          ≤ (1 / 2) * (1 + lam) * (1 / (2 * lam)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hβ (by positivity)) hr_div
              (by positivity) (by positivity)
        _ = ((1 + lam) / (2 * lam)) * (1 / 2) := by ring
    have hterm1 : (1 + lam) / (2 * lam * (1 + a)) =
        ((1 + lam) / (2 * lam)) * (1 / (1 + a)) := by
      rw [div_mul_div_comm, mul_one]
    linarith
  have hprod_le :
      ((1 + lam) / (2 * lam * (1 + a)) + β * (1 + lam) * r / (1 - r)) *
        (∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1))) ≤
      (1 + a) * (3 + a) * (1 - a) ^ 2 / 16 := by
    calc ((1 + lam) / (2 * lam * (1 + a)) + β * (1 + lam) * r / (1 - r)) *
          (∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ 2 * r ^ (2 * (n + 1)))
        ≤ (((1 + lam) / (2 * lam)) * (1 / (1 + a) + 1 / 2)) *
            ((lam / (4 * (1 + lam))) * (1 - a ^ 2) ^ 2) :=
          mul_le_mul hpref_le hsq_bd (tsum_nonneg fun _ ↦ by positivity) (by positivity)
      _ = (1 + a) * (3 + a) * (1 - a) ^ 2 / 16 := by
          have hlam_ne : lam ≠ 0 := hlam_pos.ne'
          have h1lam_ne : 1 + lam ≠ 0 := by positivity
          have h1a_ne : 1 + a ≠ 0 := by positivity
          field_simp [hlam_ne, h1lam_ne, h1a_ne]
          ring
  refine ⟨ha1, ?_⟩
  rw [bohrRefinedSqSum_def, ha₀, norm_smul_one_eq]
  have hid : a + (1 - a ^ 2) / 2 + (1 + a) * (3 + a) * (1 - a) ^ 2 / 16 =
      1 - (1 - a) ^ 3 * (5 + a) / 16 := by ring
  have hcube_nn : 0 ≤ (1 - a) ^ 3 := pow_nonneg (sub_nonneg.mpr ha1) 3
  have hrem : (5 / 16 : ℝ) * (1 - a) ^ 3 ≤ (1 - a) ^ 3 * (5 + a) / 16 := by nlinarith
  linarith

/-- **Sharp repaired refined squared-coefficient operator Bohr inequality**: for any proper open
simply connected domain `Ω ⊇ B(0, 1)`, any unit-ball holomorphic map `f : ℂ → H →L[ℂ] H` on `Ω`
with `maclaurinCoeff f 0 = a₀ • 1`, any `0 ≤ β ≤ 1 / 2`, and any
`0 ≤ r ≤ 1 / (1 + 2 * lambdaH H Ω)`, we have `bohrRefinedSqSum H Ω β f r ≤ 1`. -/
theorem bohr_refinedSq_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (1 + 2 * lambdaH H Ω)) :
    bohrRefinedSqSum H Ω β f r ≤ 1 := by
  rcases subsingleton_or_nontrivial H with _ | _
  · rw [bohrRefinedSqSum_def, opBohrMajorant_def]
    simp [Subsingleton.elim (maclaurinCoeff f _) (0 : H →L[ℂ] H)]
  · obtain ⟨ha1, hbd⟩ := bohrRefinedSqSum_le_sub_cube hΩo hΩs hΩ hball hf ha₀ hβ0 hβ hr0 hr
    have hcube_nn : 0 ≤ (1 - ‖a₀‖) ^ 3 := pow_nonneg (sub_nonneg.mpr ha1) 3
    linarith

/-- Endpoint specialization at the sharp parameter `β = 1 / 2`, reducing on `Ω = B(0, 1)` to the
classical prefactor `1 / (1 + ‖A_0‖) + r / (1 - r)`. -/
theorem bohr_refinedSq_half_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (1 + 2 * lambdaH H Ω)) :
    bohrRefinedSqSum H Ω (1 / 2) f r ≤ 1 :=
  bohr_refinedSq_le_one hΩo hΩs hΩ hball hf ha₀ (by norm_num) le_rfl hr0 hr

/-- **Equality characterization for the refined squared-coefficient operator Bohr inequality**:
for `0 ≤ β ≤ 1 / 2` and `0 ≤ r ≤ 1 / (1 + 2 * lambdaH H Ω)` on a nontrivial Hilbert space `H`
and proper open simply connected domain `Ω ⊇ B(0, 1)`, equality `bohrRefinedSqSum H Ω β f r = 1`
holds if and only if `f` is identically `c • 1` on `Ω` with `‖c‖ = 1`. -/
theorem bohr_refinedSq_eq_one_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    (hΩ : Ω ≠ Set.univ) (hball : ball (0 : ℂ) 1 ⊆ Ω)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (1 + 2 * lambdaH H Ω)) :
    bohrRefinedSqSum H Ω β f r = 1 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn f (fun _ ↦ c • (1 : H →L[ℂ] H)) Ω := by
  constructor
  · intro heq
    obtain ⟨ha1, hbd⟩ := bohrRefinedSqSum_le_sub_cube hΩo hΩs hΩ hball hf ha₀ hβ0 hβ hr0 hr
    have hcube_le : (1 - ‖a₀‖) ^ 3 ≤ 0 := by linarith
    have ha_eq : ‖a₀‖ = 1 := by
      by_contra hne
      have hpos : 0 < 1 - ‖a₀‖ := sub_pos.mpr (lt_of_le_of_ne ha1 hne)
      linarith [pow_pos hpos 3]
    refine ⟨a₀, ha_eq, eqOn_const_of_maclaurinCoeff_zero_eq_smul_one_of_isConnected hΩo
      (isPreconnected_of_isSimplyConnected hΩs) hball hf ha_eq (by simpa using ha₀)⟩
  · rintro ⟨c, hc, hEq⟩
    have hball_eq : EqOn f (fun _ ↦ c • (1 : H →L[ℂ] H)) (ball 0 1) := hEq.mono hball
    rw [bohrRefinedSqSum_def, opBohrMajorant_congr hball_eq, opBohrMajorant_const]
    simp_rw [maclaurinCoeff_congr hball_eq, maclaurinCoeff_const]
    simp [hc]

/-! ### Section 5: Zero-Factoring and Weighted Refined Bohr Inequalities on `Ω` -/

private lemma isUnitBallHolomorphicOn_dslope_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hball : ball (0 : ℂ) 1 ⊆ Ω) {f : ℂ → E}
    (hf : IsUnitBallHolomorphicOn Ω f) (hf0 : f 0 = 0) :
    IsUnitBallHolomorphicOn Ω (dslope f 0) := by
  have h0_mem : (0 : ℂ) ∈ Ω := hball (mem_ball_self zero_lt_one)
  have hd_diff : DifferentiableOn ℂ (dslope f 0) Ω :=
    (Complex.differentiableOn_dslope (hΩo.mem_nhds h0_mem)).mpr hf.differentiableOn
  have hmul : ∀ z : ℂ, z • dslope f 0 z = f z := fun z ↦ by
    simpa [hf0] using sub_smul_dslope f 0 z
  refine isUnitBallHolomorphicOn_iff.mpr ⟨hd_diff, fun z₀ hz₀ ↦ ?_⟩
  by_cases hΩ_univ : Ω = Set.univ
  · subst hΩ_univ
    have hbd : Bornology.IsBounded (Set.range f) :=
      (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset
        fun _ ⟨w, hw⟩ ↦ hw ▸ mem_closedBall_zero_iff.mpr (hf.norm_le_one (mem_univ w))
    have hf_zero : f = fun _ ↦ 0 := funext fun z ↦ by
      rw [(differentiableOn_univ.mp hf.differentiableOn).apply_eq_apply_of_bounded hbd z 0, hf0]
    have hd_zero : dslope f 0 z₀ = 0 := by
      rw [hf_zero]
      by_cases hz : z₀ = 0 <;> simp [dslope, hz, slope]
    rw [hd_zero, norm_zero]
    exact zero_le_one
  · obtain ⟨ψ, hbij, hψ_diff, hg_diff, hleft, hright⟩ :=
      TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hΩo hΩs hΩ_univ
    set g := Function.invFunOn ψ Ω
    have hg_maps : MapsTo g (ball 0 1) Ω := fun w hw ↦ (Function.invFunOn_pos (hbij.surjOn hw)).1
    have hgψ : g (ψ z₀) = z₀ := hleft hz₀
    have hε_le : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ‖dslope f 0 z₀‖ ≤ (1 - ε)⁻¹ := by
      rintro ε ⟨hε0, hε1⟩
      have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
      have hcb_sub : closedBall (0 : ℂ) (1 - ε) ⊆ Ω :=
        (closedBall_subset_ball (by linarith : 1 - ε < 1)).trans hball
      let K : Set ℂ := ψ '' closedBall 0 (1 - ε)
      have hK_comp : IsCompact K :=
        (isCompact_closedBall 0 (1 - ε)).image_of_continuousOn (hψ_diff.continuousOn.mono hcb_sub)
      have hK_ne : K.Nonempty := ⟨ψ 0, 0, mem_closedBall_self h1ε_pos.le, rfl⟩
      obtain ⟨w₁, hw₁K, hw₁_max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
      have hw₁_lt : ‖w₁‖ < 1 := by
        rcases hw₁K with ⟨u, hu, rfl⟩
        exact mem_ball_zero_iff.mp (hbij.mapsTo (hcb_sub hu))
      have hψz₀_lt : ‖ψ z₀‖ < 1 := mem_ball_zero_iff.mp (hbij.mapsTo hz₀)
      let r : ℝ := (max ‖ψ z₀‖ ‖w₁‖ + 1) / 2
      have hr0 : 0 < r := by dsimp [r]; positivity
      have hr1 : r < 1 := by dsimp [r]; linarith [max_lt hψz₀_lt hw₁_lt]
      have hψz₀_r : ‖ψ z₀‖ < r := by
        dsimp [r]; linarith [le_max_left ‖ψ z₀‖ ‖w₁‖, max_lt hψz₀_lt hw₁_lt]
      have hw₁_r : ‖w₁‖ < r := by
        dsimp [r]; linarith [le_max_right ‖ψ z₀‖ ‖w₁‖, max_lt hψz₀_lt hw₁_lt]
      let F : ℂ → E := dslope f 0 ∘ g
      have hF_diff : DifferentiableOn ℂ F (closedBall 0 r) :=
        (hd_diff.comp hg_diff hg_maps).mono (closedBall_subset_ball hr1)
      have hF_dc : DiffContOnCl ℂ F (ball 0 r) :=
        ⟨hF_diff.mono ball_subset_closedBall,
          hF_diff.continuousOn.mono closure_ball_subset_closedBall⟩
      have hfront : ∀ w ∈ frontier (ball (0 : ℂ) r), ‖F w‖ ≤ (1 - ε)⁻¹ := by
        intro w hw
        rw [frontier_ball 0 hr0.ne', mem_sphere_zero_iff_norm] at hw
        have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw.trans_lt hr1)
        have hgw_mem : g w ∈ Ω := hg_maps hw_ball
        have hψgw : ψ (g w) = w := hright hw_ball
        have hgw_gt : 1 - ε < ‖g w‖ := by
          by_contra hle
          push Not at hle
          have hw_memK : w ∈ K := ⟨g w, mem_closedBall_zero_iff.mpr hle, hψgw⟩
          have hle_w₁ : ‖w‖ ≤ ‖w₁‖ := hw₁_max hw_memK
          linarith
        have hprod : (1 - ε) * ‖F w‖ ≤ 1 := by
          calc (1 - ε) * ‖dslope f 0 (g w)‖
              ≤ ‖g w‖ * ‖dslope f 0 (g w)‖ :=
                mul_le_mul_of_nonneg_right hgw_gt.le (norm_nonneg _)
            _ = ‖g w • dslope f 0 (g w)‖ := (norm_smul _ _).symm
            _ = ‖f (g w)‖ := by rw [hmul]
            _ ≤ 1 := hf.norm_le_one hgw_mem
        simpa [one_div] using (le_div_iff₀' h1ε_pos).mpr hprod
      have hmax_F := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hF_dc hfront
        (subset_closure (mem_ball_zero_iff.mpr hψz₀_r))
      simpa [F, hgψ] using hmax_F
    have htend : Tendsto (fun ε : ℝ ↦ (1 - ε)⁻¹) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (1 - ε)⁻¹) 0 :=
        (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hε_le)

/-- **Holomorphic zero-factoring on simply connected domains**: if `Ω ⊆ ℂ` is open and simply
connected with `B(0, 1) ⊆ Ω`, and `f : ℂ → E` is a unit-ball holomorphic map into a Banach space
`E` whose derivatives of order `< m` vanish at `0`, then `f z = z ^ m • h z` on `Ω` for a
unit-ball holomorphic map `h : ℂ → E` on `Ω` with `maclaurinCoeff f (m + k) = maclaurinCoeff h k`.
-/
theorem exists_pow_smul_isUnitBallHolomorphicOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hball : ball (0 : ℂ) 1 ⊆ Ω) (m : ℕ) {f : ℂ → E}
    (hf : IsUnitBallHolomorphicOn Ω f) (hzero : ∀ j < m, iteratedDeriv j f 0 = 0) :
    ∃ h : ℂ → E, IsUnitBallHolomorphicOn Ω h ∧
      (∀ z ∈ Ω, f z = z ^ m • h z) ∧
      ∀ k : ℕ, maclaurinCoeff f (m + k) = maclaurinCoeff h k := by
  suffices hmain : ∃ h : ℂ → E, IsUnitBallHolomorphicOn Ω h ∧ ∀ z ∈ Ω, f z = z ^ m • h z by
    obtain ⟨h, hh, hfh⟩ := hmain
    refine ⟨h, hh, hfh, fun k ↦ ?_⟩
    rw [maclaurinCoeff_congr (fun z hz ↦ hfh z (hball hz)) (m + k),
      maclaurinCoeff_pow_smul (hh.mono hball).differentiableOn m (m + k),
      ite_eq_left_iff.mpr (fun hle ↦ absurd (Nat.le_add_right m k) hle),
      Nat.add_sub_cancel_left]
  induction m generalizing f with
  | zero => exact ⟨f, hf, fun z _ ↦ by simp⟩
  | succ m ih =>
    have hf0 : f 0 = 0 := by simpa using hzero 0 (Nat.succ_pos m)
    let h₁ : ℂ → E := dslope f 0
    have hh₁ : IsUnitBallHolomorphicOn Ω h₁ :=
      isUnitBallHolomorphicOn_dslope_zero hΩo hΩs hball hf hf0
    have hfh₁ : ∀ z : ℂ, f z = z • h₁ z := fun z ↦ by
      simpa [h₁, hf0] using (sub_smul_dslope f 0 z).symm
    have hzero₁ : ∀ j < m, iteratedDeriv j h₁ 0 = 0 := by
      intro j hj
      have hjf : maclaurinCoeff f (j + 1) = 0 := by
        rw [maclaurinCoeff_def, hzero (j + 1) (Nat.succ_lt_succ hj), smul_zero]
      have hpow1 : maclaurinCoeff f (j + 1) = maclaurinCoeff h₁ j := by
        rw [show f = fun z : ℂ ↦ z ^ 1 • h₁ z from funext fun z ↦ by rw [pow_one, hfh₁ z],
          maclaurinCoeff_pow_smul (hh₁.mono hball).differentiableOn 1 (j + 1),
          ite_eq_left_iff.mpr (fun hle ↦ absurd (Nat.le_add_left 1 j) hle),
          Nat.add_sub_cancel]
      rw [hpow1, maclaurinCoeff_def] at hjf
      exact (smul_eq_zero.mp hjf).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
    obtain ⟨h, hh, hh₁h⟩ := ih hh₁ hzero₁
    refine ⟨h, hh, fun z hz ↦ ?_⟩
    rw [hfh₁ z, hh₁h z hz, smul_smul, ← pow_succ']

/-- **Counterexample to unconstrained continuous `μ` in the weighted refined Bohr inequality**:
at `Ω = B(0, 1)`, `H = ℂ` (`lambdaH ℂ Ω = 1`), `m = 0`, `p = 1 ∈ (0, 2]`, `φ = geomWeightSeq`,
minimal root `R = 1 / 3`, and continuous non-negative `μ = fun _ ↦ 10`, the unit-ball holomorphic
contraction `f(z) = z • 1` (`f 0 = 0 • 1`, `‖(0 : ℂ)‖ < 1`) violates the refined weighted Bohr
inequality at `r = 1 / 4 < 1 / 3` and forces `refinedWeightedBohrRadius < 1 / 3`. -/
theorem exists_counterexample_thm24_unconstrained_mu :
    ∃ (μ : ℝ → ℝ) (f : ℂ → ℂ →L[ℂ] ℂ) (a₀ : ℂ),
      Continuous μ ∧ (∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ μ r) ∧
      IsBohrWeightSeq geomWeightSeq ∧
      (∀ r ∈ Set.Ico (0 : ℝ) (1 / 3),
        2 * lambdaH ℂ (ball 0 1) * weightTailSum geomWeightSeq 1 r < 1 * geomWeightSeq 0 r) ∧
      2 * lambdaH ℂ (ball 0 1) * weightTailSum geomWeightSeq 1 (1 / 3) =
        1 * geomWeightSeq 0 (1 / 3) ∧
      IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) f ∧
      ‖a₀‖ < 1 ∧ maclaurinCoeff f 0 = a₀ • (1 : ℂ →L[ℂ] ℂ) ∧
      geomWeightSeq 0 (1 / 4) <
        ‖maclaurinCoeff f 0‖ ^ (1 : ℝ) * geomWeightSeq 0 (1 / 4) +
          (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * geomWeightSeq (1 + k) (1 / 4)) +
          μ (1 / 4) * refinedBohrTerm f 0 geomWeightSeq (1 / 4) ∧
      refinedWeightedBohrRadius (ℂ →L[ℂ] ℂ) μ 1 1 0 geomWeightSeq (ball (0 : ℂ) 1) < 1 / 3 := by
  let μ : ℝ → ℝ := fun _ ↦ 10
  let f : ℂ → ℂ →L[ℂ] ℂ := fun z ↦ z • (1 : ℂ →L[ℂ] ℂ)
  have hf : IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) f :=
    ⟨differentiableOn_id.smul_const _, fun z hz ↦ by
      dsimp [f]; rw [norm_smul_one_eq]; exact (mem_ball_zero_iff.mp hz).le⟩
  have hf0 : maclaurinCoeff f 0 = (0 : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by simp [f]
  have hf1 : maclaurinCoeff f 1 = (1 : ℂ →L[ℂ] ℂ) := by
    rw [maclaurinCoeff_one]
    exact ((hasDerivAt_id (0 : ℂ)).smul_const (1 : ℂ →L[ℂ] ℂ)).deriv.trans (one_smul _ _)
  have hf_ge2 : ∀ k : ℕ, maclaurinCoeff f (k + 2) = 0 := by
    intro k
    rw [show f = fun z : ℂ ↦ z ^ 1 • (1 : ℂ →L[ℂ] ℂ) from funext fun z ↦ by simp [f],
      maclaurinCoeff_pow_smul (differentiableOn_const _) 1 (k + 2),
      ite_eq_left_iff.mpr (fun hle ↦ absurd (by omega : 1 ≤ k + 2) hle),
      show k + 2 - 1 = k + 1 by omega, maclaurinCoeff_const,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k)]
  have hlin_sum : ∀ r : ℝ,
      (∑' k : ℕ, ‖maclaurinCoeff f (1 + k)‖ * geomWeightSeq (1 + k) r) = r := fun r ↦ by
    rw [show (fun k : ℕ ↦ ‖maclaurinCoeff f (1 + k)‖ * geomWeightSeq (1 + k) r) =
        fun k ↦ if k = 0 then r else 0 from funext fun k ↦ by
          cases k with
          | zero => simp [hf1, geomWeightSeq_apply]
          | succ m =>
            rw [show 1 + (m + 1) = m + 2 by omega, hf_ge2 m]
            simp, tsum_ite_eq]
  have href_val : ∀ r ∈ Set.Ico (0 : ℝ) 1,
      refinedBohrTerm f 0 geomWeightSeq r = (1 + r / (1 - r)) * r ^ 2 := by
    intro r hr
    rw [refinedBohrTerm_zero_geomWeightSeq f hr]
    simp_rw [← maclaurinCoeff_def]
    have hf0_z : ‖f 0‖ = 0 := by simp [f]
    have hsq_sum : (∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ^ (2 * (n + 1)) * r ^ (2 * (n + 1))) =
        r ^ 2 := by
      rw [show (fun n : ℕ ↦ ‖maclaurinCoeff f (n + 1)‖ ^ (2 * (n + 1)) * r ^ (2 * (n + 1))) =
          fun n ↦ if n = 0 then r ^ 2 else 0 from funext fun n ↦ by
            cases n with
            | zero => simp [hf1]
            | succ m => simp [hf_ge2 m], tsum_ite_eq]
    rw [hf0_z, add_zero, div_one, hsq_sum]
  refine ⟨μ, f, 0, continuous_const, fun _ _ ↦ by norm_num [μ],
    isBohrWeightSeq_geomWeightSeq, ?_, ?_, hf, by norm_num, hf0, ?_, ?_⟩
  · intro r hr
    rw [lambdaH_ball_zero_one ℂ, weightTailSum_geomWeightSeq 1 ⟨hr.1, hr.2.trans (by norm_num)⟩,
      geomWeightSeq_apply, pow_zero, pow_one, one_mul, mul_one, mul_div_assoc',
      div_lt_one (by linarith [hr.2])]
    linarith [hr.2]
  · rw [lambdaH_ball_zero_one ℂ, weightTailSum_geomWeightSeq 1 ⟨by norm_num, by norm_num⟩,
      geomWeightSeq_apply]
    norm_num
  · rw [hf0, zero_smul, norm_zero, Real.zero_rpow one_ne_zero, zero_mul, zero_add, hlin_sum,
      href_val (1 / 4) ⟨by norm_num, by norm_num⟩, geomWeightSeq_apply]
    norm_num [μ]
  · have hfunc_le : refinedWeightedBohrFuncRadius μ 1 1 0 geomWeightSeq f ≤ 1 / 4 := by
      rw [refinedWeightedBohrFuncRadius_def]
      refine Real.sSup_le (fun r ⟨hr, hineq⟩ ↦ ?_) (by norm_num)
      by_contra hgt
      push Not at hgt
      simp_rw [zero_add, ← maclaurinCoeff_def] at hineq
      rw [hf0, zero_smul, norm_zero, Real.zero_rpow one_ne_zero, zero_mul, zero_add,
        Real.rpow_one, hlin_sum, href_val r hr, geomWeightSeq_apply, pow_zero] at hineq
      have h1r : 0 < 1 - r := sub_pos.mpr hr.2
      have hr2 : (1 / 16 : ℝ) ≤ r ^ 2 := by nlinarith
      have hdiv : (1 / 3 : ℝ) ≤ r / (1 - r) := by rw [le_div_iff₀ h1r]; linarith
      have hpos : (1 / 3 : ℝ) * (1 / 16) ≤ r / (1 - r) * r ^ 2 :=
        mul_le_mul hdiv hr2 (by norm_num) (by positivity)
      dsimp [μ] at hineq
      rw [add_mul, one_mul] at hineq
      linarith
    have hbdd : BddBelow {R : ℝ | ∃ g : ℂ → ℂ →L[ℂ] ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1) ∧ (∀ j < 0, iteratedDeriv j g 0 = 0) ∧
        R = refinedWeightedBohrFuncRadius μ 1 1 0 geomWeightSeq g} := by
      refine ⟨0, ?_⟩
      rintro R ⟨g, -, -, -, rfl⟩
      rw [refinedWeightedBohrFuncRadius_def]
      exact Real.sSup_nonneg fun r hr ↦ hr.1.1
    have hrad_le : refinedWeightedBohrRadius (ℂ →L[ℂ] ℂ) μ 1 1 0 geomWeightSeq (ball 0 1) ≤
        refinedWeightedBohrFuncRadius μ 1 1 0 geomWeightSeq f := by
      rw [refinedWeightedBohrRadius_def]
      exact csInf_le hbdd ⟨f, hf.differentiableOn, hf.2,
        fun _ hj ↦ absurd hj (Nat.not_lt_zero _), rfl⟩
    linarith

/-- **Sharp `μ`-bounded weighted refined operator Bohr inequality on simply connected domains**:
let `Ω ⊆ ℂ` be open and simply connected with `B(0, 1) ⊆ Ω`, `p ∈ (0, 2]`, `φ ∈ ℱ`, and `f` be a
unit-ball holomorphic map on `Ω` whose derivatives of order `< m` vanish at `0` and whose `m`-th
Maclaurin coefficient is scalar `a_m • 1`. If `r ∈ [0, 1)` satisfies `0 ≤ μ r`,
`2 * lambdaH H Ω * weightTailSum φ (m + 1) r ≤ p * φ m r`, and either `μ r = 0` or the explicit
second-order `μ`-bound holds, then the `μ`-refined weighted Bohr sum is at most `φ m r`. -/
theorem refined_weighted_bohr_simplyConnected_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hball : ball (0 : ℂ) 1 ⊆ Ω)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) (m : ℕ)
    {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    {μ : ℝ → ℝ} {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (hμ_nn : 0 ≤ μ r)
    (hcond : 2 * lambdaH H Ω * weightTailSum φ (m + 1) r ≤ p * φ m r)
    (hμ_bd : μ r = 0 ∨
      (Summable (fun k : ℕ ↦
          φ (2 * (m + 1 + k)) r + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) r) ∧
        μ r * (lambdaH H Ω) ^ 2 *
          (∑' k : ℕ, (φ (2 * (m + 1 + k)) r + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) r)) ≤
          ((p / 2) * φ m r - lambdaH H Ω * weightTailSum φ (m + 1) r) +
            (p * (2 - p) / 4) * φ m r))
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    (hzero : ∀ j < m, iteratedDeriv j f 0 = 0)
    {a_m : ℂ} (ha_m : maclaurinCoeff f m = a_m • (1 : H →L[ℂ] H)) :
    ‖maclaurinCoeff f m‖ ^ p * φ m r +
      (∑' k : ℕ, ‖maclaurinCoeff f (m + 1 + k)‖ * φ (m + 1 + k) r) +
      μ r * refinedBohrTerm f m φ r ≤ φ m r := by
  rcases subsingleton_or_nontrivial H with _ | _
  · have hmc0 : ∀ n : ℕ, maclaurinCoeff f n = 0 := fun _ ↦ Subsingleton.elim _ _
    have hpow0 : ∀ k : ℕ, (0 : ℝ) ^ (2 * (m + 1 + k)) = 0 := fun k ↦ zero_pow (by omega)
    rw [refinedBohrTerm_def]
    simp_rw [← maclaurinCoeff_def, hmc0, norm_zero, Real.zero_rpow hp.1.ne', hpow0, zero_mul,
      tsum_zero, mul_zero, add_zero]
    exact hφ.nonneg m hr
  · obtain ⟨h, hh, -, hcoeff_eq⟩ :=
      exists_pow_smul_isUnitBallHolomorphicOn hΩo hΩs hball m hf hzero
    have hh0_mac : maclaurinCoeff h 0 = a_m • (1 : H →L[ℂ] H) := by
      simpa using (hcoeff_eq 0).symm.trans ha_m
    set a := ‖a_m‖
    set lam := lambdaH H Ω
    have ha0 : 0 ≤ a := norm_nonneg a_m
    have ha1 : a ≤ 1 := by
      have h1 := hh.norm_le_one (hball (mem_ball_self zero_lt_one))
      have hh0 : h 0 = a_m • (1 : H →L[ℂ] H) := by simpa using hh0_mac
      rwa [hh0, norm_smul_one_eq] at h1
    have hfm_norm : ‖maclaurinCoeff f m‖ = a := by rw [ha_m, norm_smul_one_eq]
    have hAn_le : ∀ k : ℕ, ‖maclaurinCoeff f (m + 1 + k)‖ ≤ lam * (1 - a ^ 2) := fun k ↦ by
      rw [show m + 1 + k = m + (k + 1) by omega, hcoeff_eq (k + 1)]
      exact norm_maclaurinCoeff_le_lambdaH_mul hball hh hh0_mac (Nat.succ_pos k)
    have hAn_one : ∀ k : ℕ, ‖maclaurinCoeff f (m + 1 + k)‖ ≤ 1 :=
      fun k ↦ hf.norm_maclaurinCoeff_le_one hball (m + 1 + k)
    have hφ_shift_sum : Summable (fun k : ℕ ↦ φ (m + 1 + k) r) :=
      (hφ.shift (m + 1)).summable hr
    have hlin_sum : Summable (fun k : ℕ ↦ ‖maclaurinCoeff f (m + 1 + k)‖ * φ (m + 1 + k) r) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (norm_nonneg _) (hφ.nonneg _ hr))
        (fun k ↦ mul_le_mul_of_nonneg_right (hAn_le k) (hφ.nonneg _ hr))
        (hφ_shift_sum.mul_left (lam * (1 - a ^ 2)))
    have hlin_le : (∑' k : ℕ, ‖maclaurinCoeff f (m + 1 + k)‖ * φ (m + 1 + k) r) ≤
        (1 - a ^ 2) * (lam * weightTailSum φ (m + 1) r) := by
      refine (hlin_sum.tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_right (hAn_le k) (hφ.nonneg _ hr))
        (hφ_shift_sum.mul_left (lam * (1 - a ^ 2)))).trans_eq ?_
      rw [tsum_mul_left, weightTailSum_def]
      ring
    have hpow_ineq := one_sub_rpow_ge_half_add hp ⟨ha0, ha1⟩
    have hφm_nn : 0 ≤ φ m r := hφ.nonneg m hr
    have hΔ_nn : 0 ≤ (p / 2) * φ m r - lam * weightTailSum φ (m + 1) r := by linarith
    rcases hμ_bd with hμ0 | ⟨hS_sum, hQ_le⟩
    · rw [hfm_norm, hμ0, zero_mul, add_zero]
      have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
      have h1 : (1 - a ^ 2) * (lam * weightTailSum φ (m + 1) r) ≤
          (1 - a ^ 2) * ((p / 2) * φ m r) :=
        mul_le_mul_of_nonneg_left (by linarith) h1a2
      have h2 : a ^ p * φ m r + (1 - a ^ 2) * ((p / 2) * φ m r) ≤ φ m r := by
        have hextra : 0 ≤ (p * (2 - p) / 4) * (1 - a) ^ 2 * (1 + a) :=
          mul_nonneg (mul_nonneg (by nlinarith [hp.1, hp.2]) (sq_nonneg _)) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right (by linarith : (p / 2) * (1 - a ^ 2) ≤ 1 - a ^ p)
          hφm_nn]
      linarith
    · have href_term_le : ∀ k : ℕ,
          ‖maclaurinCoeff f (m + 1 + k)‖ ^ (2 * (m + 1 + k)) *
            (φ (2 * (m + 1 + k)) r / (1 + a) + weightTailSum φ (2 * (m + 1 + k) + 1) r) ≤
          (lam ^ 2 * ((1 - a) ^ 2 * (1 + a))) *
            (φ (2 * (m + 1 + k)) r + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) r) := by
        intro k
        have hpow2 : ‖maclaurinCoeff f (m + 1 + k)‖ ^ (2 * (m + 1 + k)) ≤
            (lam * (1 - a ^ 2)) ^ 2 := by
          calc ‖maclaurinCoeff f (m + 1 + k)‖ ^ (2 * (m + 1 + k))
              ≤ ‖maclaurinCoeff f (m + 1 + k)‖ ^ 2 :=
                pow_le_pow_of_le_one (norm_nonneg _) (hAn_one k) (by omega)
            _ ≤ (lam * (1 - a ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hAn_le k) 2
        have hφ2n_nn : 0 ≤ φ (2 * (m + 1 + k)) r := hφ.nonneg _ hr
        have hΦ_nn : 0 ≤ weightTailSum φ (2 * (m + 1 + k) + 1) r := hφ.weightTailSum_nonneg _ hr
        calc ‖maclaurinCoeff f (m + 1 + k)‖ ^ (2 * (m + 1 + k)) *
              (φ (2 * (m + 1 + k)) r / (1 + a) + weightTailSum φ (2 * (m + 1 + k) + 1) r)
            ≤ (lam * (1 - a ^ 2)) ^ 2 *
                (φ (2 * (m + 1 + k)) r / (1 + a) + weightTailSum φ (2 * (m + 1 + k) + 1) r) :=
              mul_le_mul_of_nonneg_right hpow2 (by positivity)
          _ = lam ^ 2 * ((1 - a) ^ 2 * (1 + a)) *
                (φ (2 * (m + 1 + k)) r + (1 + a) * weightTailSum φ (2 * (m + 1 + k) + 1) r) := by
              have h1a_ne : 1 + a ≠ 0 := by positivity
              field_simp [h1a_ne]
              ring
          _ ≤ (lam ^ 2 * ((1 - a) ^ 2 * (1 + a))) *
                (φ (2 * (m + 1 + k)) r + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) r) := by
              refine mul_le_mul_of_nonneg_left ?_
                (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by positivity)))
              linarith [mul_le_mul_of_nonneg_right (by linarith : 1 + a ≤ 2) hΦ_nn]
      have href_le : refinedBohrTerm f m φ r ≤
          (lam ^ 2 * ((1 - a) ^ 2 * (1 + a))) *
            ∑' k : ℕ, (φ (2 * (m + 1 + k)) r + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) r) := by
        rw [refinedBohrTerm_def]
        simp_rw [← maclaurinCoeff_def, hfm_norm]
        have hs_ref : Summable fun k : ℕ ↦
            ‖maclaurinCoeff f (m + 1 + k)‖ ^ (2 * (m + 1 + k)) *
              (φ (2 * (m + 1 + k)) r / (1 + a) + weightTailSum φ (2 * (m + 1 + k) + 1) r) :=
          Summable.of_nonneg_of_le
            (fun k ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _)
              (add_nonneg (div_nonneg (hφ.nonneg _ hr) (by positivity))
                (hφ.weightTailSum_nonneg _ hr)))
            href_term_le (hS_sum.mul_left _)
        exact (hs_ref.tsum_le_tsum href_term_le (hS_sum.mul_left _)).trans_eq tsum_mul_left
      have hμ_ref_le : μ r * refinedBohrTerm f m φ r ≤
          (1 - a) ^ 2 * (1 + a) *
            (((p / 2) * φ m r - lam * weightTailSum φ (m + 1) r) +
              (p * (2 - p) / 4) * φ m r) := by
        calc μ r * refinedBohrTerm f m φ r
            ≤ μ r * ((lam ^ 2 * ((1 - a) ^ 2 * (1 + a))) *
                ∑' k : ℕ, (φ (2 * (m + 1 + k)) r +
                  2 * weightTailSum φ (2 * (m + 1 + k) + 1) r)) :=
              mul_le_mul_of_nonneg_left href_le hμ_nn
          _ = (1 - a) ^ 2 * (1 + a) *
                (μ r * lam ^ 2 *
                  ∑' k : ℕ, (φ (2 * (m + 1 + k)) r +
                    2 * weightTailSum φ (2 * (m + 1 + k) + 1) r)) := by ring
          _ ≤ (1 - a) ^ 2 * (1 + a) *
                (((p / 2) * φ m r - lam * weightTailSum φ (m + 1) r) +
                  (p * (2 - p) / 4) * φ m r) :=
              mul_le_mul_of_nonneg_left hQ_le (mul_nonneg (sq_nonneg _) (by positivity))
      have hΔ_step : (1 - a) ^ 2 * (1 + a) *
          ((p / 2) * φ m r - lam * weightTailSum φ (m + 1) r) ≤
          (1 - a ^ 2) * ((p / 2) * φ m r - lam * weightTailSum φ (m + 1) r) := by
        have hfac : (1 - a) ^ 2 * (1 + a) ≤ 1 - a ^ 2 := by
          have : 1 - a ^ 2 - (1 - a) ^ 2 * (1 + a) = a * (1 - a) * (1 + a) := by ring
          nlinarith [mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr ha1)) (by positivity : 0 ≤ 1 + a)]
        exact mul_le_mul_of_nonneg_right hfac hΔ_nn
      have hcomb : a ^ p * φ m r + (1 - a ^ 2) * (lam * weightTailSum φ (m + 1) r) +
          (1 - a) ^ 2 * (1 + a) *
            (((p / 2) * φ m r - lam * weightTailSum φ (m + 1) r) +
              (p * (2 - p) / 4) * φ m r) ≤ φ m r := by
        have h1 : a ^ p * φ m r + (1 - a ^ 2) * (lam * weightTailSum φ (m + 1) r) +
            (1 - a) ^ 2 * (1 + a) *
              (((p / 2) * φ m r - lam * weightTailSum φ (m + 1) r) +
                (p * (2 - p) / 4) * φ m r) ≤
            (a ^ p + ((p / 2) * (1 - a ^ 2) + (p * (2 - p) / 4) * (1 - a) ^ 2 * (1 + a))) *
              φ m r := by
          linarith
        have h2 : (a ^ p + ((p / 2) * (1 - a ^ 2) + (p * (2 - p) / 4) * (1 - a) ^ 2 * (1 + a))) *
            φ m r ≤ 1 * φ m r :=
          mul_le_mul_of_nonneg_right (by linarith) hφm_nn
        linarith
      rw [hfm_norm]
      linarith

/-- **Per-function refined weighted Bohr radius lower bound**: under the hypotheses of
`refined_weighted_bohr_simplyConnected_le` at `R ∈ [0, 1)`, we have
`R ≤ refinedWeightedBohrFuncRadius μ p 1 m φ f`. -/
theorem le_refinedWeightedBohrFuncRadius_of_simplyConnected {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hball : ball (0 : ℂ) 1 ⊆ Ω)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) (m : ℕ)
    {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    {μ : ℝ → ℝ} {R : ℝ} (hR : R ∈ Set.Ico (0 : ℝ) 1) (hμ_nn : 0 ≤ μ R)
    (hcond : 2 * lambdaH H Ω * weightTailSum φ (m + 1) R ≤ p * φ m R)
    (hμ_bd : μ R = 0 ∨
      (Summable (fun k : ℕ ↦
          φ (2 * (m + 1 + k)) R + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) R) ∧
        μ R * (lambdaH H Ω) ^ 2 *
          (∑' k : ℕ, (φ (2 * (m + 1 + k)) R + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) R)) ≤
          ((p / 2) * φ m R - lambdaH H Ω * weightTailSum φ (m + 1) R) +
            (p * (2 - p) / 4) * φ m R))
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn Ω f)
    (hzero : ∀ j < m, iteratedDeriv j f 0 = 0)
    {a_m : ℂ} (ha_m : maclaurinCoeff f m = a_m • (1 : H →L[ℂ] H)) :
    R ≤ refinedWeightedBohrFuncRadius μ p 1 m φ f := by
  have hineq := refined_weighted_bohr_simplyConnected_le hΩo hΩs hball hp m hφ hR hμ_nn hcond
    hμ_bd hf hzero ha_m
  rw [refinedWeightedBohrFuncRadius_def]
  refine le_csSup ⟨1, fun r hr ↦ hr.1.2.le⟩ ⟨hR, ?_⟩
  simp_rw [← maclaurinCoeff_def, Real.rpow_one]
  linarith

/-- **Uniform refined weighted Bohr radius lower bound on `ℂ →L[ℂ] ℂ`**: because every bounded
linear operator on `ℂ` is a scalar multiple of the identity, for any `R ∈ [0, 1)` satisfying the
root and `μ`-bound conditions on a simply connected domain `Ω ⊇ B(0, 1)`,
`R ≤ refinedWeightedBohrRadius (ℂ →L[ℂ] ℂ) μ p 1 m φ Ω`. -/
theorem le_refinedWeightedBohrRadius_complex_clm {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hball : ball (0 : ℂ) 1 ⊆ Ω)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) (m : ℕ)
    {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    {μ : ℝ → ℝ} {R : ℝ} (hR : R ∈ Set.Ico (0 : ℝ) 1) (hμ_nn : 0 ≤ μ R)
    (hcond : 2 * lambdaH ℂ Ω * weightTailSum φ (m + 1) R ≤ p * φ m R)
    (hμ_bd : μ R = 0 ∨
      (Summable (fun k : ℕ ↦
          φ (2 * (m + 1 + k)) R + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) R) ∧
        μ R * (lambdaH ℂ Ω) ^ 2 *
          (∑' k : ℕ, (φ (2 * (m + 1 + k)) R + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) R)) ≤
          ((p / 2) * φ m R - lambdaH ℂ Ω * weightTailSum φ (m + 1) R) +
            (p * (2 - p) / 4) * φ m R)) :
    R ≤ refinedWeightedBohrRadius (ℂ →L[ℂ] ℂ) μ p 1 m φ Ω := by
  rw [refinedWeightedBohrRadius_def]
  have hne : {R' : ℝ | ∃ f : ℂ → ℂ →L[ℂ] ℂ, DifferentiableOn ℂ f Ω ∧ (∀ z ∈ Ω, ‖f z‖ ≤ 1) ∧
      (∀ j < m, iteratedDeriv j f 0 = 0) ∧
      R' = refinedWeightedBohrFuncRadius μ p 1 m φ f}.Nonempty :=
    ⟨refinedWeightedBohrFuncRadius μ p 1 m φ 0, 0, differentiableOn_const 0, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp, rfl⟩
  refine le_csInf hne ?_
  rintro R' ⟨f, hf_diff, hf_bd, hzero, rfl⟩
  have hscalar : maclaurinCoeff f m = (maclaurinCoeff f m 1) • (1 : ℂ →L[ℂ] ℂ) := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simpa [smul_eq_mul, mul_comm] using map_smul (maclaurinCoeff f m) z (1 : ℂ)
  exact le_refinedWeightedBohrFuncRadius_of_simplyConnected hΩo hΩs hball hp m hφ hR hμ_nn hcond
    hμ_bd (isUnitBallHolomorphicOn_iff.mpr ⟨hf_diff, hf_bd⟩) hzero hscalar

/-- **Strict positivity of the refined weighted Bohr radius on `ℂ →L[ℂ] ℂ`** whenever a witness
`R ∈ (0, 1)` satisfies the root and `μ`-bound conditions. -/
theorem refinedWeightedBohrRadius_complex_clm_pos {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) (hball : ball (0 : ℂ) 1 ⊆ Ω)
    {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 2) (m : ℕ)
    {φ : ℕ → ℝ → ℝ} (hφ : IsBohrWeightSeq φ)
    {μ : ℝ → ℝ} {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1) (hμ_nn : 0 ≤ μ R)
    (hcond : 2 * lambdaH ℂ Ω * weightTailSum φ (m + 1) R ≤ p * φ m R)
    (hμ_bd : μ R = 0 ∨
      (Summable (fun k : ℕ ↦
          φ (2 * (m + 1 + k)) R + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) R) ∧
        μ R * (lambdaH ℂ Ω) ^ 2 *
          (∑' k : ℕ, (φ (2 * (m + 1 + k)) R + 2 * weightTailSum φ (2 * (m + 1 + k) + 1) R)) ≤
          ((p / 2) * φ m R - lambdaH ℂ Ω * weightTailSum φ (m + 1) R) +
            (p * (2 - p) / 4) * φ m R)) :
    0 < refinedWeightedBohrRadius (ℂ →L[ℂ] ℂ) μ p 1 m φ Ω :=
  hR.1.trans_le (le_refinedWeightedBohrRadius_complex_clm hΩo hΩs hball hp m hφ
    ⟨hR.1.le, hR.2⟩ hμ_nn hcond hμ_bd)

/-- **Vanishing of the unconditioned operator refined Bohr radius on `ℂ²`**: without restricting
the infimum to scalar leading coefficients `A_m = a_m • 1`, already at `μ = 0`, `p = 1`, `q = 1`,
`m = 0`, `φ = geomWeightSeq`, and `Ω = B(0, 1)` we have
`refinedWeightedBohrRadius (B(ℂ²)) (fun _ ↦ 0) 1 1 0 geomWeightSeq (B(0, 1)) = 0`. -/
theorem refinedWeightedBohrRadius_finTwo_eq_zero :
    refinedWeightedBohrRadius
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (fun _ ↦ 0) 1 1 0 geomWeightSeq (ball (0 : ℂ) 1) = 0 := by
  let H := EuclideanSpace ℂ (Fin 2)
  let e₀ : H := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : H := EuclideanSpace.single 1 (1 : ℂ)
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he₀ : ‖e₀‖ = 1 := horth.1 0
  have he₁ : ‖e₁‖ = 1 := horth.1 1
  have he_orth : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  let P₀ : H →L[ℂ] H := (innerSL ℂ e₀).smulRight e₀
  let P₁ : H →L[ℂ] H := (innerSL ℂ e₁).smulRight e₁
  let f : ℂ → H →L[ℂ] H := fun z ↦ P₀ + z • P₁
  have hf : IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) f := by
    refine ⟨(differentiableOn_const _).add (differentiableOn_id.smul_const _), fun z hz ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have horth_x : RCLike.re ⟪P₀ x, (z • P₁) x⟫_ℂ = 0 := by
      simp only [P₀, P₁, smul_apply, ContinuousLinearMap.smulRight_apply, inner_smul_left,
        inner_smul_right, show (innerSL ℂ e₀) x = ⟪e₀, x⟫_ℂ from rfl,
        show (innerSL ℂ e₁) x = ⟪e₁, x⟫_ℂ from rfl, he_orth, mul_zero, RCLike.zero_re]
    rw [show f z x = P₀ x + (z • P₁) x by simp [f], norm_add_sq (𝕜 := ℂ), horth_x, mul_zero,
      add_zero]
    have h0_coord : ‖P₀ x‖ = ‖x.ofLp 0‖ := by
      have hin : ⟪e₀, x⟫_ℂ = x.ofLp 0 := by
        dsimp [e₀]; rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [show P₀ x = ⟪e₀, x⟫_ℂ • e₀ from rfl, norm_smul, he₀, mul_one, hin]
    have h1_coord : ‖(z • P₁) x‖ = ‖z‖ * ‖x.ofLp 1‖ := by
      have hin : ⟪e₁, x⟫_ℂ = x.ofLp 1 := by
        dsimp [e₁]; rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [smul_apply, show P₁ x = ⟪e₁, x⟫_ℂ • e₁ from rfl, smul_smul, norm_smul, he₁, mul_one,
        norm_mul, hin]
    rw [h0_coord, h1_coord, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [sq_nonneg ‖x.ofLp 1‖]
  have hf0_norm : ‖f 0‖ = 1 := by
    refine le_antisymm (hf.norm_le_one (mem_ball_self zero_lt_one)) ?_
    have hfe₀ : ‖f 0 e₀‖ = 1 := by
      simp [f, P₀, inner_self_eq_norm_sq_to_K, he₀]
    simpa [he₀, hfe₀] using (f 0).le_opNorm e₀
  have hf1_eq : maclaurinCoeff f 1 = P₁ := by
    rw [maclaurinCoeff_one]
    exact (by simpa [f] using ((hasDerivAt_id (0 : ℂ)).smul_const P₁).const_add P₀ :
      HasDerivAt f P₁ 0).deriv
  have hf1_norm : ‖maclaurinCoeff f 1‖ = 1 := by
    refine le_antisymm (hf.norm_maclaurinCoeff_le_one Subset.rfl 1) ?_
    rw [hf1_eq]
    have hPe₁ : ‖P₁ e₁‖ = 1 := by simp [P₁, inner_self_eq_norm_sq_to_K, he₁]
    simpa [he₁, hPe₁] using P₁.le_opNorm e₁
  have hfunc_zero : weightedBohrFuncRadius 1 1 geomWeightSeq f = 0 := by
    rw [weightedBohrFuncRadius_def]
    refine le_antisymm (Real.sSup_le (fun r ⟨hr, hineq⟩ ↦ ?_) le_rfl)
      (Real.sSup_nonneg fun r hr ↦ hr.1.1)
    by_contra hr_pos
    push Not at hr_pos
    simp_rw [← maclaurinCoeff_def] at hineq
    rw [hf0_norm, Real.one_rpow, geomWeightSeq_apply, pow_zero, one_mul, Real.rpow_one] at hineq
    have hs : Summable fun n : ℕ ↦ ‖maclaurinCoeff f (n + 1)‖ * geomWeightSeq (n + 1) r := by
      simpa [geomWeightSeq_apply] using
        (summable_nat_add_iff 1).mpr (summable_norm_maclaurinCoeff_mul_pow hf.1 hr.1 hr.2)
    have hge : ‖maclaurinCoeff f 1‖ * geomWeightSeq 1 r ≤
        ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ * geomWeightSeq (n + 1) r :=
      hs.le_tsum 0 fun n _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 _)
    rw [hf1_norm, geomWeightSeq_apply, pow_one, one_mul] at hge
    linarith
  rw [refinedWeightedBohrRadius_zero_eq, weightedBohrRadius_def]
  have hlb : ∀ R ∈ {R : ℝ | ∃ g : ℂ → H →L[ℂ] H, DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1) ∧ R = weightedBohrFuncRadius 1 1 geomWeightSeq g},
      0 ≤ R := by
    rintro R ⟨g, -, -, rfl⟩
    rw [weightedBohrFuncRadius_def]
    exact Real.sSup_nonneg fun r hr ↦ hr.1.1
  refine le_antisymm ?_
    (le_csInf ⟨0, f, hf.differentiableOn, hf.2, hfunc_zero.symm⟩ hlb)
  exact (csInf_le ⟨0, hlb⟩ ⟨f, hf.differentiableOn, hf.2, rfl⟩).trans_eq hfunc_zero

end Papers.arxiv_2411_04000
