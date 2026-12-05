module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, Abhay
   Sharma, "Optimal Tree-Based Mechanisms for Differentially Private Approximate CDFs",
   arXiv:2409.18573, https://arxiv.org/abs/2409.18573, DOI:
   https://doi.org/10.1109/tit.2026.3704677. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Common Branching Factor for Level-Uniform Tree-Based CDF Mechanisms

This module formalizes the continuous and integer optimization of the common branching factor
$\beta$ for level-uniform tree-based differentially private approximate CDF mechanisms from
Section IV.2 (`l2-opt.tex:233-248`, `arXiv:2409.18573`) of
Rameshwar, Tandon, and Sharma under standard Lean axioms:

1. **Branching objective and optimal-height squared $\ell_2$-error**: normalized objective
   $f(\beta) = (\beta - 1) / (\log \beta)^3$ (`branchingFactorFactor`), optimal-height error
   $E_2^{\mathrm{OPT}}(\beta) = \frac{4 K (\log K)^3}{N^2 \varepsilon^2} f(\beta)$
   (`optHeightTreeSqL2`), and crossing gap $\log \beta - 3(\beta - 1)/\beta$ (`branchingEqGap`).
2. **Derivative and crossing analysis**: exact derivatives of $f(\beta)$ and
   $\mathrm{branchingEqGap}(\beta)$, strict monotonicity of $\alpha_1(\beta) = \log \beta$ and
   $\alpha_2(\beta) = 3(\beta - 1)/\beta$ on $(0, \infty)$, negativity of the gap on $(1, 3]$
   (including $\log 3 < 2$), and strict monotonicity of the gap on $[3, \infty)$.
3. **Sharp enclosure and unimodality**: Taylor bounds proving
   $\mathrm{branchingEqGap}(16) < 0 < \mathrm{branchingEqGap}(17)$, existence and uniqueness of
   $\beta^\star \in (16, 17)$ solving $\log \beta^\star = 3(\beta^\star - 1)/\beta^\star$
   (`optimalBranchingFactor`), strict decrease of $f$ on $(1, \beta^\star]$, and strict increase
   of $f$ on $[\beta^\star, \infty)$.
4. **Continuous and integer minimizers**: global optimality of $\beta^\star$ over $\beta > 1$
   (hence over $\beta \ge 2$), the comparison $f(17) < f(16)$, and unique integer optimality of
   $\beta_{\mathrm{int}}^\star = 17$ over all integers $b \ge 2$.

## Main declarations

- `Papers.arxiv_2409_18573.branchingFactorFactor`,
  `Papers.arxiv_2409_18573.optHeightTreeSqL2`, `Papers.arxiv_2409_18573.branchingEqGap`:
  objective $f(\beta)$, optimal-height error $E_2^{\mathrm{OPT}}(\beta)$, and crossing gap.
- `Papers.arxiv_2409_18573.hasDerivAt_branchingFactorFactor`,
  `Papers.arxiv_2409_18573.hasDerivAt_branchingFactorFactor_expanded`:
  derivative formulas for $f(\beta)$ on $(1, \infty)$.
- `Papers.arxiv_2409_18573.existsUnique_optimalBranchingFactor`,
  `Papers.arxiv_2409_18573.optimalBranchingFactor`,
  `Papers.arxiv_2409_18573.optimalBranchingFactor_mem_Ioo`:
  unique root $\beta^\star > 1$ of $\log \beta = 3(\beta - 1)/\beta$ in $(16, 17)$.
- `Papers.arxiv_2409_18573.strictAntiOn_branchingFactorFactor_Icc`,
  `Papers.arxiv_2409_18573.strictMonoOn_branchingFactorFactor_Ici`:
  unimodality of `branchingFactorFactor` around $\beta^\star$.
- `Papers.arxiv_2409_18573.branchingFactorFactor_optimal_le`,
  `Papers.arxiv_2409_18573.optHeightTreeSqL2_optimal_le`: global minimum at $\beta^\star$.
- `Papers.arxiv_2409_18573.branchingFactorFactor_seventeen_lt_sixteen`,
  `Papers.arxiv_2409_18573.branchingFactorFactor_seventeen_le_nat`,
  `Papers.arxiv_2409_18573.optHeightTreeSqL2_seventeen_le_nat`:
  unique integer minimization at $\beta_{\mathrm{int}}^\star = 17$ over integers $b \ge 2$.

## Source correspondence

From `l2-opt.tex` (Section IV.2):

- Lemma `\label{lem:optbranch}` (`l2-opt.tex:233-247`): `branchingFactorFactor`,
  `optHeightTreeSqL2`, `branchingEqGap`, `hasDerivAt_branchingFactorFactor`,
  `existsUnique_optimalBranchingFactor`, `optimalBranchingFactor`,
  `optimalBranchingFactor_mem_Ioo`, `branchingFactorFactor_optimal_le`,
  `branchingFactorFactor_seventeen_lt_sixteen`, `branchingFactorFactor_seventeen_le_nat`,
  `optHeightTreeSqL2_optimal_le`, `optHeightTreeSqL2_seventeen_le_nat`.

## Formalization Notes

- In the proof of `\label{lem:optbranch}` (`l2-opt.tex:243`), the intermediate crossing remark
  writes $\alpha_1(\beta) < \alpha_2(\beta)$ for $\beta < 3$. Within the lemma's domain
  $\beta \ge 2$ (and for all $\beta \in (1, 3]$), $\alpha_1(\beta) < \alpha_2(\beta)$ holds
  strictly, whereas $\alpha_1(1) = \alpha_2(1) = 0$ and $\alpha_1(\beta) > \alpha_2(\beta)$ for
  $\beta \in (0, 1)$ since $\alpha_1'(\beta) - \alpha_2'(\beta) = (\beta - 3)/\beta^2 < 0$ on
  $(0, 3)$.
-/

@[expose] public section

namespace Papers.arxiv_2409_18573

open scoped BigOperators

/-! ### Branching Factor Objective and Crossing-Gap Function -/

section Definitions

/-- Normalized branching-factor objective $f(\beta) = \frac{\beta - 1}{(\log \beta)^3}$ governing
the dependence of the level-uniform tree squared $\ell_2$-error on the common branching factor
$\beta$. -/
noncomputable def branchingFactorFactor (β : ℝ) : ℝ := (β - 1) / (Real.log β) ^ 3

lemma branchingFactorFactor_def (β : ℝ) :
    branchingFactorFactor β = (β - 1) / (Real.log β) ^ 3 := rfl

@[simp] lemma branchingFactorFactor_apply (β : ℝ) :
    branchingFactorFactor β = (β - 1) / (Real.log β) ^ 3 := rfl

/-- For every $\beta > 1$, the branching-factor objective $f(\beta)$ is strictly positive. -/
theorem branchingFactorFactor_pos {β : ℝ} (hβ : 1 < β) : 0 < branchingFactorFactor β :=
  div_pos (sub_pos.mpr hβ) (pow_pos (Real.log_pos hβ) 3)

/-- Optimal-height level-uniform tree squared $\ell_2$-error
$E_2^{\mathrm{OPT}}(\beta) = \frac{4 K (\log K)^3}{N^2 \varepsilon^2} \cdot
\frac{\beta - 1}{(\log \beta)^3}$ as a function of the common branching factor $\beta$. -/
noncomputable def optHeightTreeSqL2 (K N ε β : ℝ) : ℝ :=
  4 * K * (Real.log K) ^ 3 / (N ^ 2 * ε ^ 2) * branchingFactorFactor β

lemma optHeightTreeSqL2_def (K N ε β : ℝ) :
    optHeightTreeSqL2 K N ε β =
      4 * K * (Real.log K) ^ 3 / (N ^ 2 * ε ^ 2) * branchingFactorFactor β := rfl

@[simp] lemma optHeightTreeSqL2_apply (K N ε β : ℝ) :
    optHeightTreeSqL2 K N ε β =
      4 * K * (Real.log K) ^ 3 / (N ^ 2 * ε ^ 2) * branchingFactorFactor β := rfl

private lemma optHeightScale_pos {K N ε : ℝ} (hK : 1 < K) (hN : 0 < N) (hε : 0 < ε) :
    0 < 4 * K * (Real.log K) ^ 3 / (N ^ 2 * ε ^ 2) := by
  have hK0 : 0 < K := lt_trans zero_lt_one hK
  have hlogK : 0 < Real.log K := Real.log_pos hK
  positivity

/-- For $K > 1$, $N > 0$, $\varepsilon > 0$, and $\beta > 1$, $E_2^{\mathrm{OPT}}(\beta) > 0$. -/
theorem optHeightTreeSqL2_pos {K N ε β : ℝ} (hK : 1 < K) (hN : 0 < N) (hε : 0 < ε)
    (hβ : 1 < β) : 0 < optHeightTreeSqL2 K N ε β :=
  mul_pos (optHeightScale_pos hK hN hε) (branchingFactorFactor_pos hβ)

/-- Difference $\alpha_1(\beta) - \alpha_2(\beta) = \log \beta - \frac{3(\beta - 1)}{\beta}$
whose sign controls the derivative of `branchingFactorFactor` on $(1, \infty)$. -/
noncomputable def branchingEqGap (β : ℝ) : ℝ := Real.log β - 3 * (β - 1) / β

lemma branchingEqGap_def (β : ℝ) : branchingEqGap β = Real.log β - 3 * (β - 1) / β := rfl

@[simp] lemma branchingEqGap_apply (β : ℝ) :
    branchingEqGap β = Real.log β - 3 * (β - 1) / β := rfl

lemma branchingEqGap_one : branchingEqGap 1 = 0 := by simp

lemma branchingEqGap_eq_zero_iff (β : ℝ) :
    branchingEqGap β = 0 ↔ Real.log β = 3 * (β - 1) / β := sub_eq_zero

end Definitions

/-! ### Derivative and Crossing Analysis -/

section DerivativeAndCrossing

/-- On $(1, \infty)$, the branching-factor objective $f(\beta) = (\beta - 1)/(\log \beta)^3$ has
derivative $f'(\beta) = \mathrm{branchingEqGap}(\beta) / (\log \beta)^4$. -/
theorem hasDerivAt_branchingFactorFactor {β : ℝ} (hβ : 1 < β) :
    HasDerivAt branchingFactorFactor (branchingEqGap β / (Real.log β) ^ 4) β := by
  have hβ_ne : β ≠ 0 := (lt_trans zero_lt_one hβ).ne'
  have hlog_ne : Real.log β ≠ 0 := (Real.log_pos hβ).ne'
  have hu : HasDerivAt (fun x : ℝ ↦ x - 1) 1 β := (hasDerivAt_id β).sub_const 1
  have hv : HasDerivAt (fun x : ℝ ↦ (Real.log x) ^ 3) (3 * (Real.log β) ^ 2 * β⁻¹) β := by
    have hp := (Real.hasDerivAt_log hβ_ne).pow 3
    change HasDerivAt (fun x ↦ (Real.log x) ^ 3) _ β at hp
    exact hp.congr_deriv (by simp)
  refine (hu.fun_div hv (pow_ne_zero 3 hlog_ne)).congr_deriv ?_
  rw [branchingEqGap_def]
  field_simp [hβ_ne, hlog_ne]

/-- Expanded rational-logarithmic form
$f'(\beta) = \frac{\beta \log \beta - 3(\beta - 1)}{\beta (\log \beta)^4}$ of the derivative of
`branchingFactorFactor` for $\beta > 1$. -/
theorem hasDerivAt_branchingFactorFactor_expanded {β : ℝ} (hβ : 1 < β) :
    HasDerivAt branchingFactorFactor
      ((β * Real.log β - 3 * (β - 1)) / (β * (Real.log β) ^ 4)) β := by
  have hβ_ne : β ≠ 0 := (lt_trans zero_lt_one hβ).ne'
  have hlog_ne : Real.log β ≠ 0 := (Real.log_pos hβ).ne'
  refine (hasDerivAt_branchingFactorFactor hβ).congr_deriv ?_
  rw [branchingEqGap_def]
  field_simp [hβ_ne, hlog_ne]

/-- Continuity of `branchingFactorFactor` on $(1, \infty)$. -/
theorem continuousOn_branchingFactorFactor_Ioi :
    ContinuousOn branchingFactorFactor (Set.Ioi 1) :=
  fun _ hβ ↦ (hasDerivAt_branchingFactorFactor hβ).continuousAt.continuousWithinAt

/-- The curve $\alpha_1(\beta) = \log \beta$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_log_Ioi : StrictMonoOn Real.log (Set.Ioi 0) :=
  fun _ hx _ _ hxy ↦ Real.log_lt_log hx hxy

/-- The curve $\alpha_2(\beta) = 3(\beta - 1)/\beta$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_three_mul_sub_one_div :
    StrictMonoOn (fun β : ℝ ↦ 3 * (β - 1) / β) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hdiv : 3 / y < 3 / x := div_lt_div_of_pos_left (by norm_num) hx' hxy
  have h1 : 3 * (x - 1) / x = 3 - 3 / x := by field_simp [hx'.ne']
  have h2 : 3 * (y - 1) / y = 3 - 3 / y := by field_simp [hy'.ne']
  linarith

private lemma hasDerivAt_three_mul_sub_one_div {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (fun x : ℝ ↦ 3 * (x - 1) / x) (3 / β ^ 2) β := by
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hev : (fun x : ℝ ↦ 3 * (x - 1) / x) =ᶠ[nhds β] fun x : ℝ ↦ 3 - 3 * x⁻¹ := by
    filter_upwards [eventually_ne_nhds hβ_ne] with x hx
    field_simp [hx]
  have haux : HasDerivAt (fun x : ℝ ↦ 3 - 3 * x⁻¹) (0 - 3 * (-(β ^ 2)⁻¹)) β :=
    (hasDerivAt_const β (3 : ℝ)).sub ((hasDerivAt_inv hβ_ne).const_mul 3)
  exact (haux.congr_deriv (by ring)).congr_of_eventuallyEq hev

/-- For $\beta > 0$, the crossing gap $\mathrm{branchingEqGap}(\beta)$ has derivative
$(\beta - 3) / \beta^2$. -/
theorem hasDerivAt_branchingEqGap {β : ℝ} (hβ : 0 < β) :
    HasDerivAt branchingEqGap ((β - 3) / β ^ 2) β := by
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hsub := (Real.hasDerivAt_log hβ_ne).sub (hasDerivAt_three_mul_sub_one_div hβ)
  change HasDerivAt branchingEqGap (β⁻¹ - 3 / β ^ 2) β at hsub
  exact hsub.congr_deriv (by field_simp [hβ_ne])

/-- For $\beta > 0$, $\alpha_1'(\beta) < \alpha_2'(\beta)$ holds if and only if $\beta < 3$. -/
theorem deriv_log_lt_deriv_three_mul_sub_one_div_iff {β : ℝ} (hβ : 0 < β) :
    deriv Real.log β < deriv (fun x : ℝ ↦ 3 * (x - 1) / x) β ↔ β < 3 := by
  have hβ_ne : β ≠ 0 := hβ.ne'
  rw [(Real.hasDerivAt_log hβ_ne).deriv, (hasDerivAt_three_mul_sub_one_div hβ).deriv]
  have hrew : β⁻¹ = β / β ^ 2 := by field_simp [hβ_ne]
  rw [hrew, div_lt_div_iff_of_pos_right (sq_pos_of_pos hβ)]

private lemma continuousOn_branchingEqGap_Ioi : ContinuousOn branchingEqGap (Set.Ioi 0) :=
  fun _ hβ ↦ (hasDerivAt_branchingEqGap hβ).continuousAt.continuousWithinAt

/-- On $(0, 3]$, `branchingEqGap` is strictly decreasing. -/
theorem strictAntiOn_branchingEqGap_Ioc_three : StrictAntiOn branchingEqGap (Set.Ioc 0 3) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 3)
    (continuousOn_branchingEqGap_Ioi.mono Set.Ioc_subset_Ioi_self) ?_
  rw [interior_Ioc]
  intro β hβ
  rw [(hasDerivAt_branchingEqGap hβ.1).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hβ.2) (sq_pos_of_pos hβ.1)

/-- For $1 < \beta \le 3$, $\mathrm{branchingEqGap}(\beta) < 0$, so
$\log \beta < 3(\beta - 1)/\beta$. -/
theorem branchingEqGap_neg_of_le_three {β : ℝ} (hβ₁ : 1 < β) (hβ₃ : β ≤ 3) :
    branchingEqGap β < 0 := by
  simpa only [branchingEqGap_one] using strictAntiOn_branchingEqGap_Ioc_three
    ⟨zero_lt_one, by norm_num⟩ ⟨lt_trans zero_lt_one hβ₁, hβ₃⟩ hβ₁

/-- At $\beta = 3$, $\alpha_1(3) = \log 3 < 2 = \alpha_2(3)$. -/
theorem log_three_lt_two : Real.log 3 < 2 := by
  have h := branchingEqGap_neg_of_le_three (by norm_num : (1 : ℝ) < 3) le_rfl
  rw [branchingEqGap_def] at h
  linarith

/-- On $[3, \infty)$, `branchingEqGap` is strictly increasing. -/
theorem strictMonoOn_branchingEqGap_Ici_three : StrictMonoOn branchingEqGap (Set.Ici 3) := by
  have hsub : Set.Ici (3 : ℝ) ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le (by norm_num) hx
  refine strictMonoOn_of_deriv_pos (convex_Ici 3) (continuousOn_branchingEqGap_Ioi.mono hsub) ?_
  rw [interior_Ici]
  intro β hβ
  have hβ0 : 0 < β := lt_trans (by norm_num) hβ
  rw [(hasDerivAt_branchingEqGap hβ0).deriv]
  exact div_pos (sub_pos.mpr hβ) (sq_pos_of_pos hβ0)

end DerivativeAndCrossing

/-! ### Sharp Enclosure $\beta^\star \in (16, 17)$, Unique Root, and Unimodality -/

section OptimalRoot

private lemma log_two_lt_sixty_one_div_eighty_eight : Real.log 2 < 61 / 88 := by
  rw [Real.log_lt_iff_lt_exp zero_lt_two]
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 61 / 88) 7
  have hnum : (2 : ℝ) < ∑ i ∈ Finset.range 7, ((61 : ℝ) / 88) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_lt_of_le hnum hsum

private lemma log_sixteen_lt : Real.log 16 < 61 / 22 := by
  have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h16, Real.log_pow, Nat.cast_ofNat]
  linarith [log_two_lt_sixty_one_div_eighty_eight]

private lemma lt_log_seventeen : 1544 / 545 < Real.log 17 := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have hexp_pow : Real.exp (1544 / 545) = (Real.exp (386 / 545)) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp_pow]
  have hbound :=
    Real.exp_bound' (x := (386 : ℝ) / 545) (by positivity) (by norm_num) (n := 6) (by decide)
  set B : ℝ := (∑ m ∈ Finset.range 6, ((386 : ℝ) / 545) ^ m / (Nat.factorial m : ℝ)) +
    ((386 : ℝ) / 545) ^ 6 * ((6 : ℕ) + 1) / ((Nat.factorial 6 : ℝ) * (6 : ℕ))
  have hpow : (Real.exp (386 / 545)) ^ (4 : ℕ) ≤ B ^ (4 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_nonneg _) hbound 4
  have hB : B ^ (4 : ℕ) < 17 := by norm_num [B, Finset.sum_range_succ, Nat.factorial]
  exact lt_of_le_of_lt hpow hB

/-- At $\beta = 16$, the crossing gap is strictly negative ($\log 16 < 45 / 16$). -/
theorem branchingEqGap_sixteen_neg : branchingEqGap 16 < 0 := by
  rw [branchingEqGap_def]; linarith [log_sixteen_lt]

/-- At $\beta = 17$, the crossing gap is strictly positive ($48 / 17 < \log 17$). -/
theorem branchingEqGap_seventeen_pos : 0 < branchingEqGap 17 := by
  rw [branchingEqGap_def]; linarith [lt_log_seventeen]

private lemma exists_root_mem_Icc : ∃ β ∈ Set.Icc (16 : ℝ) 17, branchingEqGap β = 0 :=
  intermediate_value_Icc (by norm_num : (16 : ℝ) ≤ 17)
    (continuousOn_branchingEqGap_Ioi.mono fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1)
    ⟨branchingEqGap_sixteen_neg.le, branchingEqGap_seventeen_pos.le⟩

/-- There exists a unique real number $\beta > 1$ satisfying the optimality equation
$\log \beta = 3(\beta - 1)/\beta$. -/
theorem existsUnique_optimalBranchingFactor :
    ∃! β : ℝ, 1 < β ∧ Real.log β = 3 * (β - 1) / β := by
  obtain ⟨β₀, hβ₀_mem, hβ₀_gap⟩ := exists_root_mem_Icc
  refine ⟨β₀, ⟨lt_of_lt_of_le (by norm_num) hβ₀_mem.1,
    (branchingEqGap_eq_zero_iff β₀).mp hβ₀_gap⟩, ?_⟩
  rintro β ⟨hβ₁, hβ_eq⟩
  have hβ_gap : branchingEqGap β = 0 := (branchingEqGap_eq_zero_iff β).mpr hβ_eq
  have hβ_gt_three : 3 < β := by
    by_contra hle
    exact (branchingEqGap_neg_of_le_three hβ₁ (not_lt.mp hle)).ne hβ_gap
  exact strictMonoOn_branchingEqGap_Ici_three.injOn
    (le_of_lt hβ_gt_three) (le_trans (by norm_num) hβ₀_mem.1) (hβ_gap.trans hβ₀_gap.symm)

/-- The unique continuous optimal common branching factor $\beta^\star > 1$ solving
$\log \beta^\star = 3(\beta^\star - 1)/\beta^\star$. -/
noncomputable def optimalBranchingFactor : ℝ :=
  Classical.choose existsUnique_optimalBranchingFactor.exists

lemma optimalBranchingFactor_def :
    optimalBranchingFactor = Classical.choose existsUnique_optimalBranchingFactor.exists := rfl

/-- The optimal continuous branching factor satisfies $\beta^\star > 1$. -/
theorem optimalBranchingFactor_gt_one : 1 < optimalBranchingFactor :=
  (Classical.choose_spec existsUnique_optimalBranchingFactor.exists).1

/-- The optimal continuous branching factor satisfies the stationary-point equation
$\log \beta^\star = 3(\beta^\star - 1)/\beta^\star$. -/
theorem optimalBranchingFactor_eq :
    Real.log optimalBranchingFactor =
      3 * (optimalBranchingFactor - 1) / optimalBranchingFactor :=
  (Classical.choose_spec existsUnique_optimalBranchingFactor.exists).2

/-- The crossing gap vanishes at `optimalBranchingFactor`. -/
theorem branchingEqGap_optimalBranchingFactor : branchingEqGap optimalBranchingFactor = 0 :=
  (branchingEqGap_eq_zero_iff optimalBranchingFactor).mpr optimalBranchingFactor_eq

/-- Uniqueness characterization of `optimalBranchingFactor`: any $\beta > 1$ satisfying
$\log \beta = 3(\beta - 1)/\beta$ equals `optimalBranchingFactor`. -/
theorem eq_optimalBranchingFactor_of_eq {β : ℝ} (hβ : 1 < β)
    (heq : Real.log β = 3 * (β - 1) / β) : β = optimalBranchingFactor :=
  existsUnique_optimalBranchingFactor.unique ⟨hβ, heq⟩
    ⟨optimalBranchingFactor_gt_one, optimalBranchingFactor_eq⟩

/-- Sharp unit-interval enclosure $\beta^\star \in (16, 17)$ for the continuous optimal branching
factor. -/
theorem optimalBranchingFactor_mem_Ioo : optimalBranchingFactor ∈ Set.Ioo 16 17 := by
  obtain ⟨β₀, hβ₀_mem, hβ₀_gap⟩ := exists_root_mem_Icc
  have hEq : β₀ = optimalBranchingFactor :=
    eq_optimalBranchingFactor_of_eq (lt_of_lt_of_le (by norm_num) hβ₀_mem.1)
      ((branchingEqGap_eq_zero_iff β₀).mp hβ₀_gap)
  rw [← hEq]
  refine ⟨lt_of_le_of_ne hβ₀_mem.1 ?_, lt_of_le_of_ne hβ₀_mem.2 ?_⟩
  · rintro rfl; exact branchingEqGap_sixteen_neg.ne hβ₀_gap
  · rintro rfl; exact branchingEqGap_seventeen_pos.ne' hβ₀_gap

/-- In particular, the continuous optimal branching factor lies in $[2, \infty)$. -/
theorem two_le_optimalBranchingFactor : 2 ≤ optimalBranchingFactor :=
  le_trans (by norm_num) optimalBranchingFactor_mem_Ioo.1.le

/-- For $1 < \beta < \beta^\star$, the crossing gap is strictly negative. -/
theorem branchingEqGap_neg_of_lt_optimalBranchingFactor {β : ℝ} (hβ₁ : 1 < β)
    (hβ : β < optimalBranchingFactor) : branchingEqGap β < 0 := by
  rcases le_or_gt β 3 with hle | hgt
  · exact branchingEqGap_neg_of_le_three hβ₁ hle
  · have h3_opt : (3 : ℝ) ≤ optimalBranchingFactor :=
      le_trans (by norm_num) optimalBranchingFactor_mem_Ioo.1.le
    simpa only [branchingEqGap_optimalBranchingFactor] using
      strictMonoOn_branchingEqGap_Ici_three hgt.le h3_opt hβ

/-- For $\beta > \beta^\star$, the crossing gap is strictly positive. -/
theorem branchingEqGap_pos_of_optimalBranchingFactor_lt {β : ℝ}
    (hβ : optimalBranchingFactor < β) : 0 < branchingEqGap β := by
  have h3_opt : (3 : ℝ) ≤ optimalBranchingFactor :=
    le_trans (by norm_num) optimalBranchingFactor_mem_Ioo.1.le
  simpa only [branchingEqGap_optimalBranchingFactor] using
    strictMonoOn_branchingEqGap_Ici_three h3_opt (le_trans h3_opt hβ.le) hβ

/-- On $(1, \beta^\star]$, `branchingFactorFactor` is strictly decreasing. -/
theorem strictAntiOn_branchingFactorFactor_Icc :
    StrictAntiOn branchingFactorFactor (Set.Ioc 1 optimalBranchingFactor) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 1 optimalBranchingFactor)
    (continuousOn_branchingFactorFactor_Ioi.mono Set.Ioc_subset_Ioi_self) ?_
  rw [interior_Ioc]
  intro β hβ
  rw [(hasDerivAt_branchingFactorFactor hβ.1).deriv]
  exact div_neg_of_neg_of_pos (branchingEqGap_neg_of_lt_optimalBranchingFactor hβ.1 hβ.2)
    (pow_pos (Real.log_pos hβ.1) 4)

/-- On $[\beta^\star, \infty)$, `branchingFactorFactor` is strictly increasing. -/
theorem strictMonoOn_branchingFactorFactor_Ici :
    StrictMonoOn branchingFactorFactor (Set.Ici optimalBranchingFactor) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici optimalBranchingFactor)
    (continuousOn_branchingFactorFactor_Ioi.mono
      fun _ hx ↦ lt_of_lt_of_le optimalBranchingFactor_gt_one hx) ?_
  rw [interior_Ici]
  intro β hβ
  have hβ₁ : 1 < β := lt_trans optimalBranchingFactor_gt_one hβ
  rw [(hasDerivAt_branchingFactorFactor hβ₁).deriv]
  exact div_pos (branchingEqGap_pos_of_optimalBranchingFactor_lt hβ)
    (pow_pos (Real.log_pos hβ₁) 4)

end OptimalRoot

/-! ### Continuous and Integer Minimizers ($17$ Beats $16$) -/

section Minimizers

/-- Every $\beta > 1$ with $\beta \neq \beta^\star$ satisfies $f(\beta^\star) < f(\beta)$. -/
theorem branchingFactorFactor_optimal_lt_of_ne {β : ℝ} (hβ : 1 < β)
    (hne : β ≠ optimalBranchingFactor) :
    branchingFactorFactor optimalBranchingFactor < branchingFactorFactor β := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_branchingFactorFactor_Icc
      ⟨hβ, hlt.le⟩ ⟨optimalBranchingFactor_gt_one, le_rfl⟩ hlt
  · exact strictMonoOn_branchingFactorFactor_Ici le_rfl hgt.le hgt

/-- Global continuous minimization of `branchingFactorFactor` over all $\beta > 1$ (and hence over
all $\beta \ge 2$): $f(\beta^\star) \le f(\beta)$. -/
theorem branchingFactorFactor_optimal_le {β : ℝ} (hβ : 1 < β) :
    branchingFactorFactor optimalBranchingFactor ≤ branchingFactorFactor β := by
  rcases eq_or_ne β optimalBranchingFactor with rfl | hne
  · exact le_rfl
  · exact (branchingFactorFactor_optimal_lt_of_ne hβ hne).le

/-- For $\beta > 1$, $f(\beta) = f(\beta^\star)$ holds if and only if $\beta = \beta^\star$. -/
theorem branchingFactorFactor_eq_optimal_iff {β : ℝ} (hβ : 1 < β) :
    branchingFactorFactor β = branchingFactorFactor optimalBranchingFactor ↔
      β = optimalBranchingFactor := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  exact (branchingFactorFactor_optimal_lt_of_ne hβ hne).ne' heq

/-- Numerical comparison between the two integers straddling $\beta^\star \in (16, 17)$:
$f(17) < f(16)$, i.e., $\frac{16}{(\log 17)^3} < \frac{15}{(\log 16)^3}$. -/
theorem branchingFactorFactor_seventeen_lt_sixteen :
    branchingFactorFactor 17 < branchingFactorFactor 16 := by
  rw [branchingFactorFactor_def, branchingFactorFactor_def]
  have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hlog17_pos : 0 < Real.log 17 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (pow_pos hlog17_pos 3) (pow_pos hlog16_pos 3)]
  have h16_cube : (Real.log 16) ^ 3 < (61 / 22 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ log_sixteen_lt hlog16_pos.le (by decide)
  have h17_cube : (1544 / 545 : ℝ) ^ 3 < (Real.log 17) ^ 3 :=
    pow_lt_pow_left₀ lt_log_seventeen (by positivity) (by decide)
  have hrat : (17 - 1 : ℝ) * (61 / 22 : ℝ) ^ 3 < (16 - 1 : ℝ) * (1544 / 545 : ℝ) ^ 3 := by
    norm_num
  linarith

/-- Strict integer optimality of $17$ for `branchingFactorFactor`: for every integer $b \ge 2$
with $b \neq 17$, $f(17) < f(b)$. -/
theorem branchingFactorFactor_seventeen_lt_nat_of_ne {b : ℕ} (hb : 2 ≤ b) (hne : b ≠ 17) :
    branchingFactorFactor 17 < branchingFactorFactor (b : ℝ) := by
  have hcases : b ≤ 16 ∨ 18 ≤ b := by omega
  rcases hcases with hle16 | hge18
  · have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hb
    have hb_le16 : (b : ℝ) ≤ 16 := by exact_mod_cast hle16
    have h16_opt : (16 : ℝ) ≤ optimalBranchingFactor := optimalBranchingFactor_mem_Ioo.1.le
    have hle : branchingFactorFactor 16 ≤ branchingFactorFactor (b : ℝ) :=
      strictAntiOn_branchingFactorFactor_Icc.antitoneOn
        ⟨hb_gt1, le_trans hb_le16 h16_opt⟩ ⟨by norm_num, h16_opt⟩ hb_le16
    exact lt_of_lt_of_le branchingFactorFactor_seventeen_lt_sixteen hle
  · have h17_opt : optimalBranchingFactor ≤ 17 := optimalBranchingFactor_mem_Ioo.2.le
    have h17_lt_b : (17 : ℝ) < (b : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by decide : 17 < 18) hge18
    exact strictMonoOn_branchingFactorFactor_Ici h17_opt (le_trans h17_opt h17_lt_b.le) h17_lt_b

/-- Integer minimization of `branchingFactorFactor` over all integers $b \ge 2$:
$f(17) \le f(b)$. -/
theorem branchingFactorFactor_seventeen_le_nat {b : ℕ} (hb : 2 ≤ b) :
    branchingFactorFactor 17 ≤ branchingFactorFactor (b : ℝ) := by
  rcases eq_or_ne b 17 with rfl | hne
  · norm_num
  · exact (branchingFactorFactor_seventeen_lt_nat_of_ne hb hne).le

/-- Equality $f(b) = f(17)$ among integers $b \ge 2$ holds if and only if $b = 17$. -/
theorem branchingFactorFactor_nat_eq_seventeen_iff {b : ℕ} (hb : 2 ≤ b) :
    branchingFactorFactor (b : ℝ) = branchingFactorFactor 17 ↔ b = 17 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; norm_num⟩
  by_contra hne
  exact (branchingFactorFactor_seventeen_lt_nat_of_ne hb hne).ne' heq

/-- Global continuous minimization of $E_2^{\mathrm{OPT}}(\beta)$ over $\beta > 1$ (hence over
$\beta \ge 2$) when $K > 1$, $N > 0$, and $\varepsilon > 0$. -/
theorem optHeightTreeSqL2_optimal_le {K N ε β : ℝ} (hK : 1 < K) (hN : 0 < N) (hε : 0 < ε)
    (hβ : 1 < β) :
    optHeightTreeSqL2 K N ε optimalBranchingFactor ≤ optHeightTreeSqL2 K N ε β :=
  mul_le_mul_of_nonneg_left (branchingFactorFactor_optimal_le hβ) (optHeightScale_pos hK hN hε).le

/-- For $K > 1$, $N > 0$, $\varepsilon > 0$, and $\beta > 1$,
$E_2^{\mathrm{OPT}}(\beta) = E_2^{\mathrm{OPT}}(\beta^\star) \iff \beta = \beta^\star$. -/
theorem optHeightTreeSqL2_eq_optimal_iff {K N ε β : ℝ} (hK : 1 < K) (hN : 0 < N) (hε : 0 < ε)
    (hβ : 1 < β) :
    optHeightTreeSqL2 K N ε β = optHeightTreeSqL2 K N ε optimalBranchingFactor ↔
      β = optimalBranchingFactor := by
  rw [optHeightTreeSqL2_def, optHeightTreeSqL2_def, mul_eq_mul_left_iff,
    or_iff_left (optHeightScale_pos hK hN hε).ne', branchingFactorFactor_eq_optimal_iff hβ]

/-- Strict integer optimality of $\beta_{\mathrm{int}}^\star = 17$ for $E_2^{\mathrm{OPT}}(\beta)$
over integers $b \ge 2$ with $b \neq 17$. -/
theorem optHeightTreeSqL2_seventeen_lt_nat_of_ne {K N ε : ℝ} (hK : 1 < K) (hN : 0 < N)
    (hε : 0 < ε) {b : ℕ} (hb : 2 ≤ b) (hne : b ≠ 17) :
    optHeightTreeSqL2 K N ε 17 < optHeightTreeSqL2 K N ε (b : ℝ) :=
  mul_lt_mul_of_pos_left (branchingFactorFactor_seventeen_lt_nat_of_ne hb hne)
    (optHeightScale_pos hK hN hε)

/-- Integer minimization of $E_2^{\mathrm{OPT}}(\beta)$ over all integers $b \ge 2$ when $K > 1$,
$N > 0$, and $\varepsilon > 0$: $E_2^{\mathrm{OPT}}(17) \le E_2^{\mathrm{OPT}}(b)$. -/
theorem optHeightTreeSqL2_seventeen_le_nat {K N ε : ℝ} (hK : 1 < K) (hN : 0 < N) (hε : 0 < ε)
    {b : ℕ} (hb : 2 ≤ b) :
    optHeightTreeSqL2 K N ε 17 ≤ optHeightTreeSqL2 K N ε (b : ℝ) :=
  mul_le_mul_of_nonneg_left (branchingFactorFactor_seventeen_le_nat hb)
    (optHeightScale_pos hK hN hε).le

/-- Among integers $b \ge 2$, $E_2^{\mathrm{OPT}}(b) = E_2^{\mathrm{OPT}}(17)$ holds if and only
if $b = 17$ (under $K > 1$, $N > 0$, and $\varepsilon > 0$). -/
theorem optHeightTreeSqL2_nat_eq_seventeen_iff {K N ε : ℝ} (hK : 1 < K) (hN : 0 < N)
    (hε : 0 < ε) {b : ℕ} (hb : 2 ≤ b) :
    optHeightTreeSqL2 K N ε (b : ℝ) = optHeightTreeSqL2 K N ε 17 ↔ b = 17 := by
  rw [optHeightTreeSqL2_def, optHeightTreeSqL2_def,
    mul_eq_mul_left_iff, or_iff_left (optHeightScale_pos hK hN hε).ne',
    branchingFactorFactor_nat_eq_seventeen_iff hb]

end Minimizers

end Papers.arxiv_2409_18573
