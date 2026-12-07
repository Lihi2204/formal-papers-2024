module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingvar Ziemann, "A Vector Bernstein
   Inequality for Self-Normalized Martingales", arXiv:2412.20949 (v1, 2024-12-30),
   https://arxiv.org/abs/2412.20949v2. Original paper copyright (c) 2024 Ingvar Ziemann, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2412_20949.Ellipsoid
public import Papers.arxiv_2412_20949.ExponentialMartingale

import Mathlib.Analysis.Complex.Exponential
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Standing-Assumption-Compliant Counterexamples for Rescaling and Prior-Ellipsoid Thresholds

This file constructs finite discrete probability spaces and bounded centered martingale difference
processes under standard Lean axioms witnessing two parameter-scaling discrepancies in
arXiv:2412.20949v2 while satisfying all standing and local assumptions of the source paper.

## Main declarations

* `Papers.arxiv_2412_20949.exists_counterexample_unrescaled_selfNormalized_bernstein`:
  a three-point probability space, discrete filtration, predictable covariates, non-degenerate
  bounded martingale difference noise, finite stopping time, and positive definite matrices $V$ and
  $\Gamma$ satisfying every hypothesis of the unrescaled self-normalized Bernstein inequality yet
  violating the $1 - \delta$ probability bound.
* `Papers.arxiv_2412_20949.exists_counterexample_unrescaled_bernstein_inv_eps_sq`:
  strengthening showing that the same witness also satisfies the $\varepsilon^{-2}$ burn-in matrix
  inequality when $\sigma_{\mathrm{var},\varepsilon}^{-2}$ rescaling of $B_W^2 B_X^2$ is omitted.
* `Papers.arxiv_2412_20949.exists_mem_ellipsoid_prior_gt_eps_sq`:
  for every $\varepsilon \in (0, 1)$, under the $\varepsilon^{-1}$ matrix lower bound on $V$, the
  prior ellipsoid contains vectors $\lambda$ with $\|\lambda\|_{B_W^2 B_X^2}^2 = \varepsilon >
  \varepsilon^2$.
* `Papers.arxiv_2412_20949.exists_counterexample_prior_mgf_inv_eps`:
  a two-point probability space and bounded non-degenerate martingale difference process for which
  a vector $\lambda$ inside the $\varepsilon^{-1}$-threshold prior ellipsoid has stopped Bernstein
  exponential expectation strictly exceeding $1$.
* `Papers.arxiv_2412_20949.exists_counterexample_prior_ellipsoid_inv_eps`:
  combined statement pairing the prior-ellipsoid domain escape for arbitrary $\varepsilon \in
  (0, 1)$ with the strict failure of the unit stopped moment-generating function bound.

## Source correspondence

* Unrescaled self-normalized Bernstein inequality statement: Section 1.1 (`sections/paper.tex`,
  lines 33–40).
* Reduction to unit tilted variance $\sigma_{\mathrm{var},\varepsilon}^2 = 1$ and prior-ellipsoid
  matrix condition $V \succeq \varepsilon^{-1} e^{-1}(d + 2) B_W^2 B_X^2$: Section 2.2
  (`\label{proof:selfnormalizedbernstein}`, `sections/paper.tex`, lines 166 and 186).
* Stopped Bernstein moment-generating function bound on $\|\lambda\|_{B_W^2 B_X^2}^2 \le
  \varepsilon^2$: Section 3 (`\label{lem:emartingale}`, `sections/paper.tex`, lines 214–220).

## Formalization Notes

1. **Missing $\sigma_{\mathrm{var},\varepsilon}$ rescaling in `\label{thm:selfnormalizedbernstein}`
   (arXiv:2412.20949v2, Section 1.1, lines 33–40, and Section 2.2, line 166):** Section 2.2 proves
   the inequality under the normalization $\sigma_{\mathrm{var},\varepsilon}^2 = 1$ and notes that
   the general case follows by rescaling. Dividing the noise sequence $W_k$ (and hence $S_\tau$) by
   $\sigma_{\mathrm{var},\varepsilon} > 0$ rescales the almost-sure noise bound to
   $\widetilde{B}_W = B_W / \sigma_{\mathrm{var},\varepsilon}$, multiplying $B_W^2 B_X^2$ by
   $\sigma_{\mathrm{var},\varepsilon}^{-2}$ in the burn-in condition and dividing $S_\tau$ by
   $\sigma_{\mathrm{var},\varepsilon}$ inside $\alpha$. Without this rescaling, when
   $0 < \sigma_{\mathrm{var}}^2 \ll B_W^2$, the stated probability bound can fall strictly below
   $1 - \delta$, as shown in `exists_counterexample_unrescaled_selfNormalized_bernstein` (and even
   with $\varepsilon^{-2}$ in `exists_counterexample_unrescaled_bernstein_inv_eps_sq`).
2. **Exponent of $\varepsilon$ in the prior-ellipsoid lower bound on $V$ (arXiv:2412.20949v2,
   Section 2.2, line 186, and Section 1.1, line 36):** Applying `\label{lem:emartingale}` across the
   prior ellipsoid $\{x \in \mathbb{R}^d : x^\top V x \le e^{-1}(d + 2)\}$ requires
   $\|\lambda\|_{B_W^2 B_X^2}^2 \le \varepsilon^2$, which corresponds to
   $V \succeq \varepsilon^{-2} e^{-1}(d + 2) B_W^2 B_X^2$ rather than $\varepsilon^{-1}$. Under the
   weaker $\varepsilon^{-1}$ threshold, `exists_mem_ellipsoid_prior_gt_eps_sq` and
   `exists_counterexample_prior_mgf_inv_eps` show that both the ellipsoid containment in
   $\{\lambda : \|\lambda\|_{B_W^2 B_X^2}^2 \le \varepsilon^2\}$ and the stopped MGF bound
   $\mathbb{E}[M_\tau(\lambda)] \le 1$ fail.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Set
open scoped MatrixOrder RealInnerProductSpace ENNReal NNReal Nat

namespace Papers.arxiv_2412_20949

/-! ### 1. Discrete two-step filtrations, one-dimensional geometry, and elementary bounds -/

section Helpers

private def twoStepFiltration {Ω : Type*} [MeasurableSpace Ω] :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq k := if k = 0 then ⊥ else ‹MeasurableSpace Ω›
  mono' i j hij := by
    dsimp; split_ifs with hi hj
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' k := by split_ifs <;> [exact bot_le; exact le_rfl]

private lemma twoStepFiltration_zero {Ω : Type*} [MeasurableSpace Ω] :
    (twoStepFiltration : Filtration ℕ ‹MeasurableSpace Ω›) 0 = ⊥ := rfl

private lemma twoStepFiltration_pos {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (hk : 1 ≤ k) :
    (twoStepFiltration : Filtration ℕ ‹MeasurableSpace Ω›) k = ‹MeasurableSpace Ω› := by
  change (if k = 0 then ⊥ else ‹MeasurableSpace Ω›) = ‹MeasurableSpace Ω›
  split_ifs with hk0 <;> [omega; rfl]

private lemma condVarSup_twoStepFiltration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℕ → Ω → ℝ} (hW_other : ∀ k, k ≠ 1 → W k = 0) :
    condVarSup twoStepFiltration μ W = ∫ ω, (W 1 ω) ^ 2 ∂μ := by
  let v : ℝ := ∫ ω, (W 1 ω) ^ 2 ∂μ
  have hv_nonneg : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  have hk1 : essSup (fun ω ↦
      ENNReal.ofReal (μ[fun ω' ↦ (W 1 ω') ^ 2 | twoStepFiltration (1 - 1)] ω)) μ =
      ENNReal.ofReal v := by
    rw [Nat.sub_self, twoStepFiltration_zero, condExp_bot]; exact essSup_const' (ENNReal.ofReal v)
  have hsup : (⨆ k : {k : ℕ // 1 ≤ k},
      essSup (fun ω ↦
        ENNReal.ofReal (μ[fun ω' ↦ (W k.1 ω') ^ 2 | twoStepFiltration (k.1 - 1)] ω)) μ) =
      ENNReal.ofReal v := by
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · by_cases hk : k.1 = 1
      · rw [hk, hk1]
      · have hsq0 : (fun ω' ↦ (W k.1 ω') ^ 2) = (0 : Ω → ℝ) := by ext ω'; simp [hW_other k.1 hk]
        rw [hsq0, condExp_zero]
        have hconst0 : (fun ω : Ω ↦ ENNReal.ofReal ((0 : Ω → ℝ) ω)) = fun _ ↦ (0 : ℝ≥0∞) := by
          ext ω; simp
        rw [hconst0, essSup_const']; exact bot_le
    · rw [← hk1]
      exact le_iSup (fun k : {k : ℕ // 1 ≤ k} ↦
        essSup (fun ω ↦
          ENNReal.ofReal (μ[fun ω' ↦ (W k.1 ω') ^ 2 | twoStepFiltration (k.1 - 1)] ω)) μ)
        ⟨1, le_rfl⟩
  rw [condVarSup_def, hsup, ENNReal.toReal_ofReal hv_nonneg]

private lemma vecOuter_single_one :
    vecOuter (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j, vecOuter_apply]; simp

private lemma single_eq_smul_single_one (r : ℝ) :
    EuclideanSpace.single (0 : Fin 1) r = r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i; rw [Fin.eq_zero i]; simp

private lemma norm_single_one : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 :=
  EuclideanSpace.orthonormal_single.1 (0 : Fin 1)

private lemma mahalanobisSq_smul_one_single (c r : ℝ) :
    mahalanobisSq (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (EuclideanSpace.single (0 : Fin 1) r) =
      c * r ^ 2 := by
  rw [single_eq_smul_single_one r, mahalanobisSq_smul_left, mahalanobisSq_smul_right,
    mahalanobisSq_one, norm_single_one, one_pow, mul_one]

private lemma inv_smul_one {d : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma smul_one_le_smul_one {d : ℕ} {a b : ℝ} (hab : a ≤ b) :
    a • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ b • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Matrix.le_iff, ← sub_smul]; exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hab)

private lemma isBoundedMartingaleProcess_twoStepFiltration {Ω : Type*}
    [Countable Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℕ → Ω → ℝ} {B_W : ℝ} (hBW : 0 < B_W)
    (hW_other : ∀ k, k ≠ 1 → W k = 0) (hW_mean : ∫ ω, W 1 ω ∂μ = 0)
    (hW_bdd : ∀ ω, |W 1 ω| ≤ B_W) :
    IsBoundedMartingaleProcess twoStepFiltration μ
      (fun _ _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) W
      B_W (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [isBoundedMartingaleProcess_iff]
  refine ⟨hBW, Matrix.PosDef.one, fun _ _ ↦ stronglyMeasurable_const, ?_, ?_, ?_, ?_⟩
  · intro k hk; rw [twoStepFiltration_pos hk]; exact StronglyMeasurable.of_discrete
  · intro k _
    by_cases hk1 : k = 1
    · subst hk1; rw [Nat.sub_self, twoStepFiltration_zero, condExp_bot]
      exact Eventually.of_forall fun _ ↦ hW_mean
    · rw [hW_other k hk1, condExp_zero]
  · intro k _; refine Eventually.of_forall fun ω ↦ ?_
    by_cases hk1 : k = 1
    · subst hk1; exact hW_bdd ω
    · simp [hW_other k hk1, hBW.le]
  · intro _ _; refine Eventually.of_forall fun _ ↦ ?_; rw [vecOuter_single_one, one_pow]

private lemma stoppedValue_designCov_const_one {Ω : Type*} (ω : Ω) :
    stoppedValue (designCov fun (_ : ℕ) (_ : Ω) ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) ω = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  change designCov (fun _ _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 1 ω = 1
  rw [designCov_def, Finset.Icc_self, Finset.sum_singleton, vecOuter_single_one]

private lemma stoppedValue_martingaleSum_const_one {Ω : Type*} (W : ℕ → Ω → ℝ) (ω : Ω) :
    stoppedValue
      (martingaleSum (fun (_ : ℕ) (_ : Ω) ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) W)
      (fun _ ↦ ((1 : ℕ) : WithTop ℕ)) ω = EuclideanSpace.single (0 : Fin 1) (W 1 ω) := by
  change martingaleSum (fun _ _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) W 1 ω = _
  rw [martingaleSum_def, Finset.Icc_self, Finset.sum_singleton, ← single_eq_smul_single_one]

private lemma log_le_sub_one_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have hexp := Real.add_one_le_exp (Real.log x); rw [Real.exp_log hx] at hexp; linarith

private lemma log_20000_le_fifteen : Real.log 20000 ≤ 15 := by
  have hlog : Real.log 20000 ≤ Real.log ((2 : ℝ) ^ 15) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hlog; norm_num at hlog
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma exp_tenth_ge : (6631 / 6000 : ℝ) ≤ Real.exp (1 / 10) := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum; exact hsum

private lemma exp_neg_inv_1000_ge : (5998000 / 6004001 : ℝ) ≤ Real.exp (-(1 / 1000 : ℝ)) := by
  have hup := Real.exp_le_one_add_add_sq_div_of_le (le_refl (1 / 1000 : ℝ))
    (by norm_num) (by norm_num)
  have hnum : (1 : ℝ) + 1 / 1000 + (1 / 1000) ^ 2 / (2 * (1 - (1 / 1000) / 3)) =
      6004001 / 5998000 := by norm_num
  rw [hnum] at hup
  have hprod : Real.exp (-(1 / 1000 : ℝ)) * Real.exp (1 / 1000 : ℝ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (1 / 1000 : ℝ),
    mul_le_mul_of_nonneg_left hup (Real.exp_pos (-(1 / 1000 : ℝ))).le]

end Helpers

/-! ### 2. Counterexample to the unrescaled self-normalized Bernstein inequality -/

section UnrescaledBernsteinCounterexample

private noncomputable def unrescaledCounterexampleMeasure : Measure (Fin 3) :=
  ((20000⁻¹ : ℝ≥0) • Measure.dirac 0 + (20000⁻¹ : ℝ≥0) • Measure.dirac 1) +
    (9999 / 10000 : ℝ≥0) • Measure.dirac 2

private instance : IsProbabilityMeasure unrescaledCounterexampleMeasure where
  measure_univ := by
    have hsum : (20000⁻¹ : ℝ≥0) + 20000⁻¹ + 9999 / 10000 = 1 := by norm_num
    rw [unrescaledCounterexampleMeasure, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
      Measure.dirac_apply_of_mem (Set.mem_univ _), ← add_smul, ← add_smul, hsum, one_smul]

private lemma integral_unrescaledCounterexampleMeasure (f : Fin 3 → ℝ) :
    ∫ ω, f ω ∂unrescaledCounterexampleMeasure =
      (20000 : ℝ)⁻¹ * f 0 + (20000 : ℝ)⁻¹ * f 1 + (9999 / 10000 : ℝ) * f 2 := by
  have hint0 : Integrable f ((20000⁻¹ : ℝ≥0) • Measure.dirac (0 : Fin 3)) := Integrable.of_finite
  have hint1 : Integrable f ((20000⁻¹ : ℝ≥0) • Measure.dirac (1 : Fin 3)) := Integrable.of_finite
  have hint2 : Integrable f ((9999 / 10000 : ℝ≥0) • Measure.dirac (2 : Fin 3)) :=
    Integrable.of_finite
  rw [unrescaledCounterexampleMeasure, integral_add_measure (hint0.add_measure hint1) hint2,
    integral_add_measure hint0 hint1]
  simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_inv, NNReal.coe_div, NNReal.coe_ofNat]

private def unrescaledCounterexampleW (k : ℕ) (ω : Fin 3) : ℝ :=
  if k = 1 then
    match ω with
    | 0 => 1
    | 1 => -1
    | 2 => 0
  else 0

private lemma unrescaledCounterexampleW_ne_one (k : ℕ) (hk : k ≠ 1) :
    unrescaledCounterexampleW k = 0 := by
  ext ω; simp [unrescaledCounterexampleW, hk]

private lemma condVarSup_unrescaledCounterexample :
    condVarSup (twoStepFiltration (Ω := Fin 3)) unrescaledCounterexampleMeasure
      unrescaledCounterexampleW = (10000 : ℝ)⁻¹ := by
  rw [condVarSup_twoStepFiltration unrescaledCounterexampleW_ne_one,
    integral_unrescaledCounterexampleMeasure]
  simp only [unrescaledCounterexampleW, ↓reduceIte]
  norm_num

private lemma measureReal_singleton_two_unrescaled :
    unrescaledCounterexampleMeasure.real ({2} : Set (Fin 3)) = 9999 / 10000 := by
  have h0 : Measure.dirac (0 : Fin 3) ({2} : Set (Fin 3)) = 0 := by
    simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have h1 : Measure.dirac (1 : Fin 3) ({2} : Set (Fin 3)) = 0 := by
    simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  have h2 : Measure.dirac (2 : Fin 3) ({2} : Set (Fin 3)) = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_singleton 2)
  have hm : unrescaledCounterexampleMeasure ({2} : Set (Fin 3)) =
      ((9999 / 10000 : ℝ≥0) : ℝ≥0∞) := by
    rw [unrescaledCounterexampleMeasure, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      h0, h1, h2, smul_zero, add_zero, zero_add, ENNReal.smul_def, smul_eq_mul, mul_one]
  simp [measureReal_def, hm]

private lemma bernsteinAlpha_unrescaled_eq_zero {r : ℝ} (hr : r ^ 2 = 1) :
    bernsteinAlpha (1 / 2) ((27 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      ((12 * Real.exp (-1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (EuclideanSpace.single (0 : Fin 1) r) = 0 := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := (27 : ℝ) • 1
  let V : Matrix (Fin 1) (Fin 1) ℝ := (12 * Real.exp (-1)) • 1
  let s : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) r
  have hM_inv : M⁻¹ = (27 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := inv_smul_one (by norm_num)
  have hMVM : M⁻¹ * V * M⁻¹ =
      (4 / 243 * Real.exp (-1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp only [hM_inv, V, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 1
    ring
  have hsq_s : mahalanobisSq (M⁻¹ * V * M⁻¹) s = 4 / 243 * Real.exp (-1) := by
    rw [hMVM, mahalanobisSq_smul_one_single, hr, mul_one]
  let q : ℝ := √(Real.exp 1) * (1 + 1 / 2) * mahalanobisNorm (M⁻¹ * V * M⁻¹) s /
    ((1 / 2) * √(((1 : ℕ) : ℝ) + 2))
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by norm_num))
      (mahalanobisNorm_nonneg _ _)) (by positivity)
  have hsq_nonneg : 0 ≤ 4 / 243 * Real.exp (-1) :=
    mul_nonneg (by norm_num) (Real.exp_pos (-1)).le
  have hd2_nonneg : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) + 2 := by positivity
  have hq_sq : q ^ 2 = 4 / 81 := by
    dsimp [q]
    rw [mahalanobisNorm_def, hsq_s, div_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (Real.exp_pos 1).le, Real.sq_sqrt hsq_nonneg, Real.sq_sqrt hd2_nonneg,
      Nat.cast_one]
    have hexp_cancel : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (4 / 81 : ℝ) * hexp_cancel
  have hq_le_one : q ≤ 1 := by nlinarith
  rw [bernsteinAlpha_def, max_eq_right_iff]
  change q - 1 ≤ 0
  linarith

/-- Standing-assumption-compliant counterexample to the unrescaled self-normalized vector Bernstein
inequality when $0 < \sigma_{\mathrm{var}}^2 \ll B_W^2$: there exist a probability space, a
filtration $\mathcal{F}$, a bounded predictable covariate process $X$ and bounded centered
martingale difference sequence $W$ with $\sigma_{\mathrm{var}}^2 > 0$, a finite stopping time
$\tau$, parameters $\delta, \varepsilon, \nu \in (0, 1)$, and positive definite matrices
$\Gamma, V \in \mathbb{R}^{1 \times 1}$ satisfying both $(1 + \nu)^2 \varepsilon^{-2} (d + 2)
B_W^2 B_X^2 \preceq e(1 + \nu)^2 V$ and $(1 + \nu)^2 \varepsilon^{-1} (d + 2) B_W^2 B_X^2
\preceq e(1 + \nu)^2 V \preceq V_\tau + \Gamma$ everywhere, yet for which the unrescaled deviation
event holds with probability strictly less than $1 - \delta$. -/
theorem exists_counterexample_unrescaled_bernstein_inv_eps_sq :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (W : ℕ → Ω → ℝ)
      (B_W : ℝ) (B_X : Matrix (Fin 1) (Fin 1) ℝ) (τ : Ω → WithTop ℕ)
      (δ ε ν : ℝ) (Γ V : Matrix (Fin 1) (Fin 1) ℝ),
      IsBoundedMartingaleProcess ℱ μ X W B_W B_X ∧ 0 < condVarSup ℱ μ W ∧
      IsStoppingTime ℱ τ ∧ (∀ ω, τ ω ≠ ⊤) ∧
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ ν ∈ Set.Ioo (0 : ℝ) 1 ∧
      Γ.PosSemidef ∧ Γ.PosDef ∧ V.PosDef ∧
      ((1 + ν) ^ 2 * (ε ^ 2)⁻¹ * ((1 : ℝ) + 2)) • (B_W ^ 2 • B_X ^ 2) ≤
        (Real.exp 1 * (1 + ν) ^ 2) • V ∧
      (∀ ω, (Real.exp 1 * (1 + ν) ^ 2) • V ≤ stoppedValue (designCov X) τ ω + Γ) ∧
      (let α : Ω → ℝ := fun ω ↦ bernsteinAlpha ν (stoppedValue (designCov X) τ ω + Γ) V
          (stoppedValue (martingaleSum X W) τ ω);
        μ.real {ω |
          mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
              (stoppedValue (martingaleSum X W) τ ω) ≤
            ((1 + α ω) ^ 2 / (1 + 2 * α ω) * (1 / (1 - ε))) * condVarSup ℱ μ W *
              (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / V.det) +
                2 * Real.log (1 / δ))} < 1 - δ) := by
  let μ := unrescaledCounterexampleMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 3)) := twoStepFiltration
  let X : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ EuclideanSpace.single 0 1
  let W : ℕ → Fin 3 → ℝ := unrescaledCounterexampleW
  let B_W : ℝ := 1
  let B_X : Matrix (Fin 1) (Fin 1) ℝ := 1
  let τ : Fin 3 → WithTop ℕ := fun _ ↦ ((1 : ℕ) : WithTop ℕ)
  let δ : ℝ := 1 / 20000
  let ε : ℝ := 1 / 2
  let ν : ℝ := 1 / 2
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := (26 : ℝ) • 1
  let V : Matrix (Fin 1) (Fin 1) ℝ := (12 * Real.exp (-1)) • 1
  have hV_scale : (Real.exp 1 * (1 + ν) ^ 2) • V = (27 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp [V, ν]; rw [smul_smul]; congr 1
    have hexp_cancel : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (27 : ℝ) * hexp_cancel
  have hM_eq : ∀ ω, stoppedValue (designCov X) τ ω + Γ =
      (27 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun ω ↦ by
    rw [stoppedValue_designCov_const_one]; ext i j
    simp only [Γ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  refine ⟨Fin 3, inferInstance, μ, inferInstance, ℱ, X, W, B_W, B_X, τ, δ, ε, ν, Γ, V,
    ?_, ?_, isStoppingTime_const ℱ (1 : ℕ), fun _ ↦ WithTop.coe_ne_top,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 26)).posSemidef,
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 26),
    Matrix.PosDef.one.smul (by positivity), ?_, fun ω ↦ by rw [hV_scale, hM_eq ω], ?_⟩
  · refine isBoundedMartingaleProcess_twoStepFiltration (by norm_num)
      unrescaledCounterexampleW_ne_one ?_ ?_
    · rw [integral_unrescaledCounterexampleMeasure]
      simp only [W, unrescaledCounterexampleW, ↓reduceIte]; norm_num
    · intro ω; fin_cases ω <;> simp [W, unrescaledCounterexampleW, B_W]
  · rw [condVarSup_unrescaledCounterexample]; norm_num
  · rw [hV_scale]; dsimp [B_W, B_X, ε, ν]; rw [one_pow, one_pow, one_smul]
    exact smul_one_le_smul_one (by norm_num)
  · intro α
    have hlog_ratio : Real.log (((27 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det / V.det) ≤
        9 / 4 := by
      have hdetM : ((27 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = 27 := by simp
      have hdetV : V.det = 12 * Real.exp (-1) := by simp [V]
      have hdiv : (27 : ℝ) / (12 * Real.exp (-1)) = (9 / 4) * Real.exp 1 := by
        rw [Real.exp_neg]; field_simp [(Real.exp_pos 1).ne']; ring
      rw [hdetM, hdetV, hdiv, Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]
    have hsub : {ω : Fin 3 |
        mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
            (stoppedValue (martingaleSum X W) τ ω) ≤
          ((1 + α ω) ^ 2 / (1 + 2 * α ω) * (1 / (1 - ε))) * condVarSup ℱ μ W *
            (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / V.det) +
              2 * Real.log (1 / δ))} ⊆ ({2} : Set (Fin 3)) := by
      intro ω hω
      rw [Set.mem_ofPred_eq, hM_eq ω, stoppedValue_martingaleSum_const_one,
        condVarSup_unrescaledCounterexample] at hω
      have hα_eq : α ω = bernsteinAlpha (1 / 2) ((27 : ℝ) • 1) V
          (EuclideanSpace.single 0 (W 1 ω)) := by
        dsimp [α, ν]; rw [hM_eq ω, stoppedValue_martingaleSum_const_one]
      rw [hα_eq] at hω
      have hinv27 : ((27 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (27 : ℝ)⁻¹ • 1 :=
        inv_smul_one (by norm_num)
      have hlogδ : Real.log (1 / δ) ≤ 15 := by
        have h1δ : 1 / δ = 20000 := by dsimp [δ]; norm_num
        rw [h1δ]; exact log_20000_le_fifteen
      fin_cases ω
      · exfalso; dsimp at hω
        have hw0 : W 1 0 = 1 := rfl
        rw [hw0, hinv27, mahalanobisSq_smul_one_single,
          bernsteinAlpha_unrescaled_eq_zero (by norm_num : (1 : ℝ) ^ 2 = 1)] at hω
        dsimp [ε] at hω; nlinarith [hlog_ratio, hlogδ]
      · exfalso; dsimp at hω
        have hw1 : W 1 1 = -1 := rfl
        rw [hw1, hinv27, mahalanobisSq_smul_one_single,
          bernsteinAlpha_unrescaled_eq_zero (by norm_num : (-1 : ℝ) ^ 2 = 1)] at hω
        dsimp [ε] at hω; nlinarith [hlog_ratio, hlogδ]
      · exact Set.mem_singleton 2
    have hprob_le := (measureReal_mono (μ := μ) hsub).trans_eq measureReal_singleton_two_unrescaled
    dsimp [δ]; linarith

/-- Standing-assumption-compliant counterexample to the unrescaled self-normalized vector Bernstein
inequality under the literal $\varepsilon^{-1}$ burn-in matrix condition: there exist a probability
space, filtration $\mathcal{F}$, bounded predictable covariate process $X$, bounded non-degenerate
centered martingale difference sequence $W$, finite stopping time $\tau$, parameters
$\delta, \varepsilon, \nu \in (0, 1)$, and positive definite matrices $\Gamma, V \in
\mathbb{R}^{1 \times 1}$ satisfying $(1 + \nu)^2 \varepsilon^{-1} (d + 2) B_W^2 B_X^2 \preceq
e(1 + \nu)^2 V \preceq V_\tau + \Gamma$ everywhere, yet violating the $1 - \delta$ probability
bound. -/
theorem exists_counterexample_unrescaled_selfNormalized_bernstein :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (W : ℕ → Ω → ℝ)
      (B_W : ℝ) (B_X : Matrix (Fin 1) (Fin 1) ℝ) (τ : Ω → WithTop ℕ)
      (δ ε ν : ℝ) (Γ V : Matrix (Fin 1) (Fin 1) ℝ),
      IsBoundedMartingaleProcess ℱ μ X W B_W B_X ∧ 0 < condVarSup ℱ μ W ∧
      IsStoppingTime ℱ τ ∧ (∀ ω, τ ω ≠ ⊤) ∧
      δ ∈ Set.Ioo (0 : ℝ) 1 ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ ν ∈ Set.Ioo (0 : ℝ) 1 ∧
      Γ.PosSemidef ∧ Γ.PosDef ∧ V.PosDef ∧
      ((1 + ν) ^ 2 * ε⁻¹ * ((1 : ℝ) + 2)) • (B_W ^ 2 • B_X ^ 2) ≤
        (Real.exp 1 * (1 + ν) ^ 2) • V ∧
      (∀ ω, (Real.exp 1 * (1 + ν) ^ 2) • V ≤ stoppedValue (designCov X) τ ω + Γ) ∧
      (let α : Ω → ℝ := fun ω ↦ bernsteinAlpha ν (stoppedValue (designCov X) τ ω + Γ) V
          (stoppedValue (martingaleSum X W) τ ω);
        μ.real {ω |
          mahalanobisSq (stoppedValue (designCov X) τ ω + Γ)⁻¹
              (stoppedValue (martingaleSum X W) τ ω) ≤
            ((1 + α ω) ^ 2 / (1 + 2 * α ω) * (1 / (1 - ε))) * condVarSup ℱ μ W *
              (Real.log ((stoppedValue (designCov X) τ ω + Γ).det / V.det) +
                2 * Real.log (1 / δ))} < 1 - δ) := by
  obtain ⟨Ω, m0, μ, hμ, ℱ, X, W, B_W, B_X, τ, δ, ε, ν, Γ, V,
    hbdd, hvar, hτ, hτ_fin, hδ, hε, hν, hΓ_psd, hΓ_pd, hV_pd, hloew1, hloew2, hfail⟩ :=
    exists_counterexample_unrescaled_bernstein_inv_eps_sq
  refine ⟨Ω, m0, μ, hμ, ℱ, X, W, B_W, B_X, τ, δ, ε, ν, Γ, V,
    hbdd, hvar, hτ, hτ_fin, hδ, hε, hν, hΓ_psd, hΓ_pd, hV_pd, ?_, hloew2, hfail⟩
  refine le_trans ?_ hloew1
  rw [Matrix.le_iff, ← sub_smul]
  have hBM_psd : (B_W ^ 2 • B_X ^ 2).PosSemidef :=
    (hbdd.posDef_B_X.posSemidef.pow 2).smul (sq_nonneg B_W)
  have hinv_le : ε⁻¹ ≤ (ε ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hε.1) (by nlinarith [hε.1, hε.2])
  exact hBM_psd.smul (by nlinarith [sq_nonneg (1 + ν)])

end UnrescaledBernsteinCounterexample

/-! ### 3. Counterexample to the prior-ellipsoid $\varepsilon^{-1}$ threshold and stopped MGF -/

section PriorEllipsoidInvEpsCounterexample

/-- Under the $\varepsilon^{-1}$ lower bound $V = \varepsilon^{-1} e^{-1}(d + 2) B_W^2 B_X^2$ in
dimension $d = 1$, for every $\varepsilon \in (0, 1)$ the prior ellipsoid
$\mathrm{ellipsoid}(e^{-1}(d + 2) V^{-1})$ is positive definite yet contains a vector $\lambda$
with $\|\lambda\|_{B_W^2 B_X^2}^2 = \varepsilon > \varepsilon^2$. -/
theorem exists_mem_ellipsoid_prior_gt_eps_sq {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let B_W : ℝ := 1
    let B_X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V : Matrix (Fin 1) (Fin 1) ℝ :=
      (ε⁻¹ * Real.exp (-1) * ((1 : ℝ) + 2)) • (B_W ^ 2 • B_X ^ 2)
    V.PosDef ∧
      (ε⁻¹ * Real.exp (-1) * ((1 : ℝ) + 2)) • (B_W ^ 2 • B_X ^ 2) ≤ V ∧
      ∃ lam ∈ ellipsoid ((Real.exp (-1) * ((1 : ℝ) + 2)) • V⁻¹),
        ε ^ 2 < mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam := by
  intro B_W B_X V
  have hε_pos : 0 < ε := hε.1
  have hcoef_pos : 0 < ε⁻¹ * Real.exp (-1) * ((1 : ℝ) + 2) := by positivity
  have hBM_eq : B_W ^ 2 • B_X ^ 2 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by dsimp [B_W, B_X]; simp
  have hV_eq : V = (ε⁻¹ * Real.exp (-1) * ((1 : ℝ) + 2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp [V]; rw [hBM_eq]
  refine ⟨by rw [hV_eq]; exact Matrix.PosDef.one.smul hcoef_pos, le_rfl,
    EuclideanSpace.single (0 : Fin 1) √ε, ?_, ?_⟩
  · have hSπ : (Real.exp (-1) * ((1 : ℝ) + 2)) • V⁻¹ = ε • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hV_eq, inv_smul_one hcoef_pos.ne', smul_smul]; congr 1
      have hexp_ne : Real.exp (-1) ≠ 0 := (Real.exp_pos (-1)).ne'
      field_simp [hε_pos.ne', hexp_ne]
    rw [mem_ellipsoid, hSπ, inv_smul_one hε_pos.ne', mahalanobisSq_smul_one_single,
      Real.sq_sqrt hε_pos.le, inv_mul_cancel₀ hε_pos.ne']
  · rw [hBM_eq, ← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ), mahalanobisSq_smul_one_single,
      one_mul, Real.sq_sqrt hε_pos.le]
    nlinarith [hε.1, hε.2]

private noncomputable def mgfCounterexampleMeasure : Measure Bool :=
  (101⁻¹ : ℝ≥0) • Measure.dirac true + (100 / 101 : ℝ≥0) • Measure.dirac false

private instance : IsProbabilityMeasure mgfCounterexampleMeasure where
  measure_univ := by
    have hsum : (101⁻¹ : ℝ≥0) + 100 / 101 = 1 := by norm_num
    rw [mgfCounterexampleMeasure, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Measure.dirac_apply_of_mem (Set.mem_univ _),
      ← add_smul, hsum, one_smul]

private lemma integral_mgfCounterexampleMeasure (f : Bool → ℝ) :
    ∫ ω, f ω ∂mgfCounterexampleMeasure = (101 : ℝ)⁻¹ * f true + (100 / 101 : ℝ) * f false := by
  have hint_t : Integrable f ((101⁻¹ : ℝ≥0) • Measure.dirac true) := Integrable.of_finite
  have hint_f : Integrable f ((100 / 101 : ℝ≥0) • Measure.dirac false) := Integrable.of_finite
  rw [mgfCounterexampleMeasure, integral_add_measure hint_t hint_f]
  simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_inv, NNReal.coe_div, NNReal.coe_ofNat]

private noncomputable def mgfCounterexampleW (k : ℕ) (ω : Bool) : ℝ :=
  if k = 1 then (if ω then 1 else -(1 / 100 : ℝ)) else 0

private lemma mgfCounterexampleW_ne_one (k : ℕ) (hk : k ≠ 1) : mgfCounterexampleW k = 0 := by
  ext ω; simp [mgfCounterexampleW, hk]

/-- Dynamic counterexample showing that the $\varepsilon^{-1}$ prior-ellipsoid threshold does not
suffice for the unit stopped Bernstein moment-generating function bound: there exist a probability
space, filtration $\mathcal{F}$, bounded predictable covariate process $X$, bounded non-degenerate
centered martingale difference sequence $W$, finite stopping time $\tau$, $\varepsilon \in (0, 1)$,
$V = \varepsilon^{-1} e^{-1}(d + 2) B_W^2 B_X^2 \succ 0$, and $\lambda \in
\mathrm{ellipsoid}(e^{-1}(d + 2) V^{-1})$ for which
$\mathbb{E}[\exp(\langle \lambda, S_\tau\rangle - \frac{1}{2}\sigma_{\mathrm{var},\varepsilon}^2
\|\lambda\|_{V_\tau}^2)] > 1$. -/
theorem exists_counterexample_prior_mgf_inv_eps :
    ∃ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (W : ℕ → Ω → ℝ)
      (B_W : ℝ) (B_X : Matrix (Fin 1) (Fin 1) ℝ) (τ : Ω → WithTop ℕ)
      (ε : ℝ) (V : Matrix (Fin 1) (Fin 1) ℝ) (lam : EuclideanSpace ℝ (Fin 1)),
      IsBoundedMartingaleProcess ℱ μ X W B_W B_X ∧ 0 < condVarSup ℱ μ W ∧
      IsStoppingTime ℱ τ ∧ (∀ ω, τ ω ≠ ⊤) ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ V.PosDef ∧
      (ε⁻¹ * Real.exp (-1) * ((1 : ℝ) + 2)) • (B_W ^ 2 • B_X ^ 2) ≤ V ∧
      lam ∈ ellipsoid ((Real.exp (-1) * ((1 : ℝ) + 2)) • V⁻¹) ∧
      1 < ∫ ω, Real.exp (⟪lam, stoppedValue (martingaleSum X W) τ ω⟫ -
        tiltedCondVarSup ℱ μ W ε * mahalanobisSq (stoppedValue (designCov X) τ ω) lam / 2) ∂μ := by
  let μ := mgfCounterexampleMeasure
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) := twoStepFiltration
  let X : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ EuclideanSpace.single 0 1
  let W : ℕ → Bool → ℝ := mgfCounterexampleW
  let B_W : ℝ := 1
  let B_X : Matrix (Fin 1) (Fin 1) ℝ := 1
  let τ : Bool → WithTop ℕ := fun _ ↦ ((1 : ℕ) : WithTop ℕ)
  let ε : ℝ := 1 / 100
  let V : Matrix (Fin 1) (Fin 1) ℝ :=
    (ε⁻¹ * Real.exp (-1) * ((1 : ℝ) + 2)) • (B_W ^ 2 • B_X ^ 2)
  let lam : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 10)
  have hvar : condVarSup ℱ μ W = 1 / 100 := by
    rw [condVarSup_twoStepFiltration mgfCounterexampleW_ne_one, integral_mgfCounterexampleMeasure]
    simp only [mgfCounterexampleW, ↓reduceIte]; norm_num
  have htilted : tiltedCondVarSup ℱ μ W ε = 1 / 99 := by
    rw [tiltedCondVarSup_def, hvar]; dsimp [ε]; norm_num
  have hV_eq : V = (300 * Real.exp (-1)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    dsimp [V, ε, B_W, B_X]; rw [one_pow, one_pow, one_smul]; congr 1; norm_num; ring
  refine ⟨Bool, inferInstance, μ, inferInstance, ℱ, X, W, B_W, B_X, τ, ε, V, lam,
    ?_, by rw [hvar]; norm_num, isStoppingTime_const ℱ (1 : ℕ), fun _ ↦ WithTop.coe_ne_top,
    ⟨by norm_num, by norm_num⟩, by rw [hV_eq]; exact Matrix.PosDef.one.smul (by positivity),
    le_rfl, ?_, ?_⟩
  · refine isBoundedMartingaleProcess_twoStepFiltration (by norm_num)
      mgfCounterexampleW_ne_one ?_ ?_
    · rw [integral_mgfCounterexampleMeasure]
      simp only [W, mgfCounterexampleW, ↓reduceIte]; norm_num
    · intro ω
      cases ω <;> simp [W, mgfCounterexampleW, B_W]; norm_num
  · have hSπ : (Real.exp (-1) * ((1 : ℝ) + 2)) • V⁻¹ =
        (1 / 100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hV_eq, inv_smul_one (by positivity), smul_smul]; congr 1
      have hexp_ne : Real.exp (-1) ≠ 0 := (Real.exp_pos (-1)).ne'
      field_simp [hexp_ne]; ring
    rw [mem_ellipsoid, hSπ, inv_smul_one (by norm_num), mahalanobisSq_smul_one_single]; norm_num
  · rw [integral_mgfCounterexampleMeasure]
    have hquad : ∀ ω : Bool,
        tiltedCondVarSup ℱ μ W ε * mahalanobisSq (stoppedValue (designCov X) τ ω) lam / 2 =
          1 / 19800 := fun ω ↦ by
      rw [htilted, stoppedValue_designCov_const_one, ← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ),
        mahalanobisSq_smul_one_single]; norm_num
    have hinner_t : ⟪lam, stoppedValue (martingaleSum X W) τ true⟫ = 1 / 10 := by
      rw [stoppedValue_martingaleSum_const_one, EuclideanSpace.inner_single_left]
      simp only [W, mgfCounterexampleW, ↓reduceIte, conj_trivial, PiLp.single_apply]; norm_num
    have hinner_f : ⟪lam, stoppedValue (martingaleSum X W) τ false⟫ = -(1 / 1000 : ℝ) := by
      rw [stoppedValue_martingaleSum_const_one, EuclideanSpace.inner_single_left]
      simp only [W, mgfCounterexampleW, ↓reduceIte, Bool.false_eq_true, conj_trivial,
        PiLp.single_apply]; norm_num
    rw [hquad true, hquad false, hinner_t, hinner_f]
    have hsplit : ∀ a : ℝ, Real.exp (a - 1 / 19800) = Real.exp a * Real.exp (-(1 / 19800 : ℝ)) :=
      fun a ↦ by rw [sub_eq_add_neg, Real.exp_add]
    rw [hsplit (1 / 10), hsplit (-(1 / 1000 : ℝ))]
    have hz : (19799 / 19800 : ℝ) ≤ Real.exp (-(1 / 19800 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 19800 : ℝ))]
    have hsum_ge : (101 : ℝ)⁻¹ * (6631 / 6000) + (100 / 101 : ℝ) * (5998000 / 6004001) ≤
        (101 : ℝ)⁻¹ * Real.exp (1 / 10) + (100 / 101 : ℝ) * Real.exp (-(1 / 1000 : ℝ)) := by
      nlinarith [exp_tenth_ge, exp_neg_inv_1000_ge]
    have hprod_ge : ((101 : ℝ)⁻¹ * (6631 / 6000) + (100 / 101 : ℝ) * (5998000 / 6004001)) *
          (19799 / 19800) ≤
        ((101 : ℝ)⁻¹ * Real.exp (1 / 10) + (100 / 101 : ℝ) * Real.exp (-(1 / 1000 : ℝ))) *
          Real.exp (-(1 / 19800 : ℝ)) :=
      mul_le_mul hsum_ge hz (by norm_num) (add_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
        (mul_nonneg (by norm_num) (Real.exp_pos _).le))
    have hgt1 : (1 : ℝ) < ((101 : ℝ)⁻¹ * (6631 / 6000) + (100 / 101 : ℝ) * (5998000 / 6004001)) *
        (19799 / 19800) := by norm_num
    linarith

/-- Combined counterexample showing both geometric domain escape for every $\varepsilon \in (0, 1)$
and failure of the unit stopped Bernstein moment-generating function bound under the
$\varepsilon^{-1}$ prior-ellipsoid matrix threshold $V \succeq \varepsilon^{-1} e^{-1}(d + 2)
B_W^2 B_X^2$. -/
theorem exists_counterexample_prior_ellipsoid_inv_eps :
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      let B_W : ℝ := 1
      let B_X : Matrix (Fin 1) (Fin 1) ℝ := 1
      let V : Matrix (Fin 1) (Fin 1) ℝ :=
        (ε⁻¹ * Real.exp (-1) * ((1 : ℝ) + 2)) • (B_W ^ 2 • B_X ^ 2)
      V.PosDef ∧ (ε⁻¹ * Real.exp (-1) * ((1 : ℝ) + 2)) • (B_W ^ 2 • B_X ^ 2) ≤ V ∧
        ∃ lam ∈ ellipsoid ((Real.exp (-1) * ((1 : ℝ) + 2)) • V⁻¹),
          ε ^ 2 < mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam) ∧
    (∃ (Ω : Type) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (W : ℕ → Ω → ℝ)
      (B_W : ℝ) (B_X : Matrix (Fin 1) (Fin 1) ℝ) (τ : Ω → WithTop ℕ)
      (ε : ℝ) (V : Matrix (Fin 1) (Fin 1) ℝ) (lam : EuclideanSpace ℝ (Fin 1)),
      IsBoundedMartingaleProcess ℱ μ X W B_W B_X ∧ 0 < condVarSup ℱ μ W ∧
      IsStoppingTime ℱ τ ∧ (∀ ω, τ ω ≠ ⊤) ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ V.PosDef ∧
      (ε⁻¹ * Real.exp (-1) * ((1 : ℝ) + 2)) • (B_W ^ 2 • B_X ^ 2) ≤ V ∧
      lam ∈ ellipsoid ((Real.exp (-1) * ((1 : ℝ) + 2)) • V⁻¹) ∧
      1 < ∫ ω, Real.exp (⟪lam, stoppedValue (martingaleSum X W) τ ω⟫ -
        tiltedCondVarSup ℱ μ W ε * mahalanobisSq (stoppedValue (designCov X) τ ω) lam / 2) ∂μ) :=
  ⟨fun _ hε ↦ exists_mem_ellipsoid_prior_gt_eps_sq hε, exists_counterexample_prior_mgf_inv_eps⟩

end PriorEllipsoidInvEpsCounterexample

end Papers.arxiv_2412_20949
