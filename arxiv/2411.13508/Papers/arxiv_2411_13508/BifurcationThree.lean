module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan P. Creedon, "Existence of All Wilton
   Ripples of the Kawahara Equation", arXiv:2411.13508 (arXiv:2411.13508v2),
   https://arxiv.org/abs/2411.13508, DOI: https://doi.org/10.1007/s00021-026-01014-9. Original
   paper copyright (c) 2026 Ryan P. Creedon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2411_13508.BifurcationSetup
import Mathlib.Topology.Order.IntermediateValue

/-!
# Kawahara Equation: Local Bifurcation Branches for $K = 3$

Exact cubic bifurcation expansion, interval isolation of the three ordered real roots of the true
limit cubic $(109/189) b^3 + b^2 - (5/21) b - 1/3$, rescaled analytic bifurcation map
$\tilde{\tilde{\mathcal{B}}}$ via `Bifurcation.dividedPow 3`, nondegenerate partial-Jacobian check,
the three real-analytic Wilton ripple solution branches `(cK3 σ, uK3 σ)` (`σ : Fin 3`) for $K = 3$
($\beta = 1/10$, $c_0 = 9/10$), bimodal cosine-coefficient non-vanishing on punctured neighborhoods
of $a = 0$, and counterexamples for the printed $K = 3$ cubic and Jacobian formulas. All results
are proved under standard Lean axioms.

## Main declarations

- **Leading bifurcation expansion and root isolation (`K = 3`)**:
  `Papers.arxiv_2411_13508.termT1_three`, `Papers.arxiv_2411_13508.termT2_ur2Quad_three_one`,
  `Papers.arxiv_2411_13508.termT2_ur2Quad_three_three`,
  `Papers.arxiv_2411_13508.isBigO_tildeB_three_sub`, `Papers.arxiv_2411_13508.trueK3Cubic`,
  `Papers.arxiv_2411_13508.trueK3Cubic_def`, `Papers.arxiv_2411_13508.limitPK3`,
  `Papers.arxiv_2411_13508.limitPK3_eq_zero_iff`, `Papers.arxiv_2411_13508.k3Root`,
  `Papers.arxiv_2411_13508.k3Cr0`, `Papers.arxiv_2411_13508.k3Cr0_def`,
  `Papers.arxiv_2411_13508.trueK3Cubic_k3Root`, `Papers.arxiv_2411_13508.k3Root_bounds`,
  `Papers.arxiv_2411_13508.k3Root_strictMono`, `Papers.arxiv_2411_13508.k3Cr0_bounds`.
- **Rescaled map and real-analytic branches (`K = 3`)**: `Papers.arxiv_2411_13508.rescaleK3`,
  `Papers.arxiv_2411_13508.tildeTildeBK3`, `Papers.arxiv_2411_13508.k3BranchB`,
  `Papers.arxiv_2411_13508.k3BranchCr`, `Papers.arxiv_2411_13508.k3Branch_analyticAt`,
  `Papers.arxiv_2411_13508.k3Branch_zero`, `Papers.arxiv_2411_13508.k3Branch_local_unique`,
  `Papers.arxiv_2411_13508.uK3`, `Papers.arxiv_2411_13508.uK3_def`,
  `Papers.arxiv_2411_13508.cK3`, `Papers.arxiv_2411_13508.cK3_def`,
  `Papers.arxiv_2411_13508.k3Branch_solves_kawaharaOp`,
  `Papers.arxiv_2411_13508.k3Branch_cosCoeff_ne_zero`.
- **Printed-formula counterexamples (`K = 3`)**: `Papers.arxiv_2411_13508.printedK3Cubic`,
  `Papers.arxiv_2411_13508.printedK3Cubic_def`,
  `Papers.arxiv_2411_13508.printedK3Cubic_sub_trueK3Cubic`,
  `Papers.arxiv_2411_13508.exists_printedK3Cubic_root_not_limit_root`,
  `Papers.arxiv_2411_13508.k3Root_not_printedK3Cubic_root`,
  `Papers.arxiv_2411_13508.printedK3JacobianMatrix`,
  `Papers.arxiv_2411_13508.trueK3JacobianMatrix`,
  `Papers.arxiv_2411_13508.trueK3Jacobian_ne_printed`.

## Source correspondence

In `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`,
Section 2.3.2):
- `\label{3T2_exp_final}`--`\label{BtildeExp3}`: `Papers.arxiv_2411_13508.termT1_three`,
  `Papers.arxiv_2411_13508.termT2_ur2Quad_three_one`,
  `Papers.arxiv_2411_13508.termT2_ur2Quad_three_three`,
  `Papers.arxiv_2411_13508.isBigO_tildeB_three_sub`.
- `\label{rescale3}`--`\label{btildenum}`: `Papers.arxiv_2411_13508.rescaleK3`,
  `Papers.arxiv_2411_13508.tildeTildeBK3`, `Papers.arxiv_2411_13508.trueK3Cubic`,
  `Papers.arxiv_2411_13508.k3Root`, `Papers.arxiv_2411_13508.k3Cr0`,
  `Papers.arxiv_2411_13508.k3Root_bounds`, `Papers.arxiv_2411_13508.k3Cr0_bounds`,
  `Papers.arxiv_2411_13508.k3BranchB`, `Papers.arxiv_2411_13508.k3BranchCr`,
  `Papers.arxiv_2411_13508.uK3`, `Papers.arxiv_2411_13508.cK3`,
  `Papers.arxiv_2411_13508.k3Branch_solves_kawaharaOp`,
  `Papers.arxiv_2411_13508.k3Branch_cosCoeff_ne_zero`.

## Formalization Notes

In `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`,
Section 2.3.2):
1. `\label{crbeqns}` (line 465): the printed monic cubic
   $\tilde{b}^3 + \tilde{b}^2 - \frac{5}{21}\tilde{b} - \frac{1}{3} = 0$ omits the leading
   coefficient $\frac{211}{189} - \frac{34}{63} = \frac{109}{189}$ obtained when substituting
   $\tilde{c}_r = \frac{7}{9} - \tilde{b} + \frac{34}{63}\tilde{b}^2$ into the second equation of
   `\label{BtildeExp3}` (note that the numerical root approximations reported in `\label{btildenum}`
   match the true cubic `trueK3Cubic`, not the monic cubic). Disproved in
   `Papers.arxiv_2411_13508.exists_printedK3Cubic_root_not_limit_root` and
   `Papers.arxiv_2411_13508.k3Root_not_printedK3Cubic_root`.
2. Jacobian display (line 481): the printed $K = 3$ Jacobian matrix omits $-\frac{68}{63} b_0$ in
   the $(0, 0)$ entry and $c_{r,0} - \frac{211}{63} b_0^2$ in the $(1, 0)$ entry. Both the matrix
   and determinant inequalities at every true $a = 0$ solution are proved in
   `Papers.arxiv_2411_13508.trueK3Jacobian_ne_printed`.
-/

public section

noncomputable section

open Bifurcation Filter MeasureTheory Set Topology
open TauCeti (CircleSobolev)
open AddCircle (EvenCircleSobolev)
open scoped ContDiff Real

namespace Papers.arxiv_2411_13508

local instance instFactTwoPiPosBifThree : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local instance instFactHalfLtFourBifThree : Fact ((1 / 2 : ℝ) < 4) := ⟨by norm_num⟩

/-! ### 1. Leading Expansion, Root Isolation, and Analytic Branches for $K = 3$ -/

section CaseK3

/-- Both quadratic mode interactions $\mathcal{T}_{1, 1}$ and $\mathcal{T}_{3, 1}$ vanish
identically when $K = 3$. -/
theorem termT1_three (k : ℕ) (hk : k = 1 ∨ k = 3) (a b : ℝ) : termT1 3 k a b = 0 := by
  change EvenCircleSobolev.cosCoeffCLM 4 k
    ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 3) ^ 2) = 0
  simp only [sq, add_mul, mul_add, smul_mul_smul_comm, map_add, map_smul, smul_eq_mul,
    cosCoeffCLM_cosMode_mul, EvenCircleSobolev.cosCoeffCLM_cosMode]
  rcases hk with rfl | rfl <;> norm_num

/-- Cubic `ur2Quad` contribution to the first-harmonic interaction term $\mathcal{T}_{1, 2}$ when
$K = 3$. -/
theorem termT2_ur2Quad_three_one (a b : ℝ) :
    EvenCircleSobolev.cosCoeffCLM 4 1 ((2 : ℝ) •
      ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 3) *
        ur2Quad 3 (by norm_num) a b)) =
      -(7 / 9 : ℝ) * a ^ 3 + a ^ 2 * b - (34 / 63 : ℝ) * a * b ^ 2 := by
  rw [ur2Quad_eq, ur200_ge_three (le_refl 3), ur110_ge_three (le_refl 3),
    ur020_ge_three (le_refl 3)]
  have hs0 : baseSpeed 3 = 9 / 10 := by rw [baseSpeed_eq]; norm_num
  have hs2 : shiftedLinSymbol 3 2 = -(3 / 2 : ℝ) := by rw [shiftedLinSymbol_def]; norm_num
  have hs4 : shiftedLinSymbol 3 4 = 21 / 2 := by rw [shiftedLinSymbol_def]; norm_num
  have hs6 : shiftedLinSymbol 3 6 = 189 / 2 := by rw [shiftedLinSymbol_def]; norm_num
  rw [hs0, show ((3 : ℕ) : ℤ) - 1 = (2 : ℤ) by norm_num,
    show ((3 : ℕ) : ℤ) + 1 = (4 : ℤ) by norm_num,
    show 2 * ((3 : ℕ) : ℤ) = (6 : ℤ) by norm_num,
    hs2, hs4, hs6]
  simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 + 1 : ℕ) = 4 by rfl,
    show (2 * 3 : ℕ) = 6 by rfl, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    map_add, map_sub, map_smul, smul_eq_mul, cosCoeffCLM_cosMode_mul,
    EvenCircleSobolev.cosCoeffCLM_cosMode]
  norm_num; ring

/-- Cubic `ur2Quad` contribution to the third-harmonic interaction term $\mathcal{T}_{3, 2}$ when
$K = 3$. -/
theorem termT2_ur2Quad_three_three (a b : ℝ) :
    EvenCircleSobolev.cosCoeffCLM 4 3 ((2 : ℝ) •
      ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 3) *
        ur2Quad 3 (by norm_num) a b)) =
      (1 / 3 : ℝ) * a ^ 3 - (34 / 63 : ℝ) * a ^ 2 * b - (211 / 189 : ℝ) * b ^ 3 := by
  rw [ur2Quad_eq, ur200_ge_three (le_refl 3), ur110_ge_three (le_refl 3),
    ur020_ge_three (le_refl 3)]
  have hs0 : baseSpeed 3 = 9 / 10 := by rw [baseSpeed_eq]; norm_num
  have hs2 : shiftedLinSymbol 3 2 = -(3 / 2 : ℝ) := by rw [shiftedLinSymbol_def]; norm_num
  have hs4 : shiftedLinSymbol 3 4 = 21 / 2 := by rw [shiftedLinSymbol_def]; norm_num
  have hs6 : shiftedLinSymbol 3 6 = 189 / 2 := by rw [shiftedLinSymbol_def]; norm_num
  rw [hs0, show ((3 : ℕ) : ℤ) - 1 = (2 : ℤ) by norm_num,
    show ((3 : ℕ) : ℤ) + 1 = (4 : ℤ) by norm_num,
    show 2 * ((3 : ℕ) : ℤ) = (6 : ℤ) by norm_num,
    hs2, hs4, hs6]
  simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 + 1 : ℕ) = 4 by rfl,
    show (2 * 3 : ℕ) = 6 by rfl, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    map_add, map_sub, map_smul, smul_eq_mul, cosCoeffCLM_cosMode_mul,
    EvenCircleSobolev.cosCoeffCLM_cosMode]
  norm_num; ring

/-- Quartic remainder bound for the explicit homogeneous cubic Taylor polynomial of `tildeB 3` near
$(0, 0, 0)$. -/
theorem isBigO_tildeB_three_sub :
    (fun p : ℝ × ℝ × ℝ ↦ tildeB 3 (by norm_num) p -
      (p.1 * p.2.2 - (7 / 9 : ℝ) * p.1 ^ 3 + p.1 ^ 2 * p.2.1 - (34 / 63 : ℝ) * p.1 * p.2.1 ^ 2,
        p.2.1 * p.2.2 + (1 / 3 : ℝ) * p.1 ^ 3 - (34 / 63 : ℝ) * p.1 ^ 2 * p.2.1 -
          (211 / 189 : ℝ) * p.2.1 ^ 3)) =O[𝓝 (0 : ℝ × ℝ × ℝ)] (fun p ↦ ‖p‖ ^ 4) := by
  have h1 : (fun p : ℝ × ℝ × ℝ ↦ (tildeB 3 (by norm_num) p).1 -
      (p.1 * p.2.2 - (7 / 9 : ℝ) * p.1 ^ 3 + p.1 ^ 2 * p.2.1 -
        (34 / 63 : ℝ) * p.1 * p.2.1 ^ 2)) =
      fun p ↦ (termT2 3 (by norm_num) 1 p -
        EvenCircleSobolev.cosCoeffCLM 4 1 ((2 : ℝ) •
          ((p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 3) *
            ur2Quad 3 (by norm_num) p.1 p.2.1))) + termT3 3 (by norm_num) 1 p := by
    ext p
    rw [tildeB_fst_eq, termT1_three 1 (Or.inl rfl), termT2_ur2Quad_three_one]
    ring
  have h2 : (fun p : ℝ × ℝ × ℝ ↦ (tildeB 3 (by norm_num) p).2 -
      (p.2.1 * p.2.2 + (1 / 3 : ℝ) * p.1 ^ 3 - (34 / 63 : ℝ) * p.1 ^ 2 * p.2.1 -
        (211 / 189 : ℝ) * p.2.1 ^ 3)) =
      fun p ↦ (termT2 3 (by norm_num) 3 p -
        EvenCircleSobolev.cosCoeffCLM 4 3 ((2 : ℝ) •
          ((p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 3) *
            ur2Quad 3 (by norm_num) p.1 p.2.1))) + termT3 3 (by norm_num) 3 p := by
    ext p
    rw [tildeB_snd_eq, termT1_three 3 (Or.inr rfl), termT2_ur2Quad_three_three]
    ring
  have ho1 : (fun p : ℝ × ℝ × ℝ ↦ (tildeB 3 (by norm_num) p).1 -
      (p.1 * p.2.2 - (7 / 9 : ℝ) * p.1 ^ 3 + p.1 ^ 2 * p.2.1 -
        (34 / 63 : ℝ) * p.1 * p.2.1 ^ 2)) =O[𝓝 0] (fun p ↦ ‖p‖ ^ 4) := by
    rw [h1]
    exact (isBigO_termT2_sub_ur2Quad 3 (by norm_num) 1).add (isBigO_termT3 3 (by norm_num) 1)
  have ho2 : (fun p : ℝ × ℝ × ℝ ↦ (tildeB 3 (by norm_num) p).2 -
      (p.2.1 * p.2.2 + (1 / 3 : ℝ) * p.1 ^ 3 - (34 / 63 : ℝ) * p.1 ^ 2 * p.2.1 -
        (211 / 189 : ℝ) * p.2.1 ^ 3)) =O[𝓝 0] (fun p ↦ ‖p‖ ^ 4) := by
    rw [h2]
    exact (isBigO_termT2_sub_ur2Quad 3 (by norm_num) 3).add (isBigO_termT3 3 (by norm_num) 3)
  exact ho1.prod_left ho2

/-- Exact $a = 0$ cubic polynomial $\frac{109}{189} b^3 + b^2 - \frac{5}{21} b - \frac{1}{3}$
governing the three rescaled amplitude ratios for $K = 3$. -/
@[expose] def trueK3Cubic (b : ℝ) : ℝ :=
  (109 / 189 : ℝ) * b ^ 3 + b ^ 2 - (5 / 21 : ℝ) * b - 1 / 3

/-- Definitional unfolding of `trueK3Cubic`. -/
theorem trueK3Cubic_def (b : ℝ) :
    trueK3Cubic b = (109 / 189 : ℝ) * b ^ 3 + b ^ 2 - (5 / 21 : ℝ) * b - 1 / 3 := rfl

/-- Exact polynomial limit map $P_3(\tilde{b}, \tilde{c}_r)$ of `tildeTildeBK3` at $a = 0$. -/
@[expose] def limitPK3 (y : ℝ × ℝ) : ℝ × ℝ :=
  (-(7 / 9 : ℝ) + y.2 + y.1 - (34 / 63 : ℝ) * y.1 ^ 2,
    (1 / 3 : ℝ) - (34 / 63 : ℝ) * y.1 + y.1 * y.2 - (211 / 189 : ℝ) * y.1 ^ 3)

/-- Definitional unfolding of `limitPK3`. -/
theorem limitPK3_def (y : ℝ × ℝ) :
    limitPK3 y =
      (-(7 / 9 : ℝ) + y.2 + y.1 - (34 / 63 : ℝ) * y.1 ^ 2,
        (1 / 3 : ℝ) - (34 / 63 : ℝ) * y.1 + y.1 * y.2 - (211 / 189 : ℝ) * y.1 ^ 3) := rfl

/-- Zero-set characterization of `limitPK3` via the quadratic elimination of $\tilde{c}_r$ and
`trueK3Cubic`. -/
theorem limitPK3_eq_zero_iff (y : ℝ × ℝ) :
    limitPK3 y = 0 ↔
      y.2 = 7 / 9 - y.1 + (34 / 63 : ℝ) * y.1 ^ 2 ∧ trueK3Cubic y.1 = 0 := by
  rw [Prod.ext_iff]
  simp only [limitPK3_def, Prod.fst_zero, Prod.snd_zero, trueK3Cubic_def]
  constructor
  · rintro ⟨h1, h2⟩
    have hc : y.2 = 7 / 9 - y.1 + (34 / 63 : ℝ) * y.1 ^ 2 := by linarith
    refine ⟨hc, ?_⟩
    rw [hc] at h2
    linarith
  · rintro ⟨hc, hcub⟩
    refine ⟨by linarith, ?_⟩
    rw [hc]
    linarith

private lemma exists_k3Root_in_interval (lo hi : ℝ) (hlo : lo ≤ hi)
    (hsign : (trueK3Cubic lo ≤ 0 ∧ 0 ≤ trueK3Cubic hi) ∨
      (trueK3Cubic hi ≤ 0 ∧ 0 ≤ trueK3Cubic lo)) :
    ∃ b ∈ Set.Icc lo hi, trueK3Cubic b = 0 := by
  have hcont : ContinuousOn trueK3Cubic (Set.Icc lo hi) := by
    have hc : Continuous trueK3Cubic := by
      simp only [funext trueK3Cubic_def]; fun_prop
    exact hc.continuousOn
  rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact intermediate_value_Icc hlo hcont ⟨h1, h2⟩
  · exact intermediate_value_Icc' hlo hcont ⟨h1, h2⟩

private lemma exists_k3Root_0 :
    ∃ b : ℝ, b ∈ Set.Ioo (-(178374 / 100000 : ℝ)) (-(178373 / 100000 : ℝ)) ∧
      trueK3Cubic b = 0 := by
  obtain ⟨b, hb_icc, hb0⟩ := exists_k3Root_in_interval (-(178374 / 100000 : ℝ))
    (-(178373 / 100000 : ℝ)) (by norm_num) (Or.inl ⟨by norm_num [trueK3Cubic_def],
      by norm_num [trueK3Cubic_def]⟩)
  refine ⟨b, ⟨lt_of_le_of_ne hb_icc.1 ?_, lt_of_le_of_ne hb_icc.2 ?_⟩, hb0⟩
  · intro h; rw [← h] at hb0; norm_num [trueK3Cubic_def] at hb0
  · intro h; rw [h] at hb0; norm_num [trueK3Cubic_def] at hb0

private lemma exists_k3Root_1 :
    ∃ b : ℝ, b ∈ Set.Ioo (-(54489 / 100000 : ℝ)) (-(54488 / 100000 : ℝ)) ∧
      trueK3Cubic b = 0 := by
  obtain ⟨b, hb_icc, hb0⟩ := exists_k3Root_in_interval (-(54489 / 100000 : ℝ))
    (-(54488 / 100000 : ℝ)) (by norm_num) (Or.inr ⟨by norm_num [trueK3Cubic_def],
      by norm_num [trueK3Cubic_def]⟩)
  refine ⟨b, ⟨lt_of_le_of_ne hb_icc.1 ?_, lt_of_le_of_ne hb_icc.2 ?_⟩, hb0⟩
  · intro h; rw [← h] at hb0; norm_num [trueK3Cubic_def] at hb0
  · intro h; rw [h] at hb0; norm_num [trueK3Cubic_def] at hb0

private lemma exists_k3Root_2 :
    ∃ b : ℝ, b ∈ Set.Ioo (59467 / 100000 : ℝ) (59468 / 100000 : ℝ) ∧ trueK3Cubic b = 0 := by
  obtain ⟨b, hb_icc, hb0⟩ := exists_k3Root_in_interval (59467 / 100000 : ℝ)
    (59468 / 100000 : ℝ) (by norm_num) (Or.inl ⟨by norm_num [trueK3Cubic_def],
      by norm_num [trueK3Cubic_def]⟩)
  refine ⟨b, ⟨lt_of_le_of_ne hb_icc.1 ?_, lt_of_le_of_ne hb_icc.2 ?_⟩, hb0⟩
  · intro h; rw [← h] at hb0; norm_num [trueK3Cubic_def] at hb0
  · intro h; rw [h] at hb0; norm_num [trueK3Cubic_def] at hb0

/-- Ordered real roots $\tilde{b}_0^{(\sigma)}$ (`σ : Fin 3`) of `trueK3Cubic`. -/
def k3Root (σ : Fin 3) : ℝ :=
  match σ with
  | 0 => exists_k3Root_0.choose
  | 1 => exists_k3Root_1.choose
  | 2 => exists_k3Root_2.choose

/-- Leading rescaled speed correction
$\tilde{c}_{r,0}^{(\sigma)} = \frac{7}{9} - \tilde{b}_0^{(\sigma)} +
\frac{34}{63} (\tilde{b}_0^{(\sigma)})^2$ associated with `k3Root σ`. -/
@[expose] def k3Cr0 (σ : Fin 3) : ℝ :=
  7 / 9 - k3Root σ + (34 / 63 : ℝ) * k3Root σ ^ 2

/-- Definitional unfolding of `k3Cr0`. -/
theorem k3Cr0_def (σ : Fin 3) :
    k3Cr0 σ = 7 / 9 - k3Root σ + (34 / 63 : ℝ) * k3Root σ ^ 2 := rfl

/-- Each `k3Root σ` is an exact root of `trueK3Cubic`. -/
@[simp] theorem trueK3Cubic_k3Root (σ : Fin 3) : trueK3Cubic (k3Root σ) = 0 := by
  fin_cases σ
  · exact exists_k3Root_0.choose_spec.2
  · exact exists_k3Root_1.choose_spec.2
  · exact exists_k3Root_2.choose_spec.2

/-- Strict rational interval enclosures of width $10^{-5}$ for the three roots `k3Root σ`. -/
theorem k3Root_bounds (σ : Fin 3) :
    match σ with
    | 0 => k3Root 0 ∈ Set.Ioo (-(178374 / 100000 : ℝ)) (-(178373 / 100000 : ℝ))
    | 1 => k3Root 1 ∈ Set.Ioo (-(54489 / 100000 : ℝ)) (-(54488 / 100000 : ℝ))
    | 2 => k3Root 2 ∈ Set.Ioo (59467 / 100000 : ℝ) (59468 / 100000 : ℝ) := by
  fin_cases σ
  · exact exists_k3Root_0.choose_spec.1
  · exact exists_k3Root_1.choose_spec.1
  · exact exists_k3Root_2.choose_spec.1

/-- Strict monotonicity `k3Root 0 < k3Root 1 < k3Root 2`. -/
theorem k3Root_strictMono : StrictMono k3Root := by
  have h01 : k3Root 0 < k3Root 1 := by
    have h0 := (k3Root_bounds 0).2
    have h1 := (k3Root_bounds 1).1
    linarith
  have h12 : k3Root 1 < k3Root 2 := by
    have h1 := (k3Root_bounds 1).2
    have h2 := (k3Root_bounds 2).1
    linarith
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all; linarith

/-- Strict rational interval enclosures for the three leading speed corrections `k3Cr0 σ`. -/
theorem k3Cr0_bounds (σ : Fin 3) :
    match σ with
    | 0 => k3Cr0 0 ∈ Set.Ioo (427860 / 100000 : ℝ) (427866 / 100000 : ℝ)
    | 1 => k3Cr0 1 ∈ Set.Ioo (148287 / 100000 : ℝ) (148292 / 100000 : ℝ)
    | 2 => k3Cr0 2 ∈ Set.Ioo (37393 / 100000 : ℝ) (37398 / 100000 : ℝ) := by
  fin_cases σ
  · obtain ⟨hlo, hhi⟩ := k3Root_bounds 0
    refine ⟨?_, ?_⟩ <;> rw [k3Cr0_def] <;> nlinarith
  · obtain ⟨hlo, hhi⟩ := k3Root_bounds 1
    refine ⟨?_, ?_⟩ <;> rw [k3Cr0_def] <;> nlinarith
  · obtain ⟨hlo, hhi⟩ := k3Root_bounds 2
    refine ⟨?_, ?_⟩ <;> rw [k3Cr0_def] <;> nlinarith

private lemma k3_true_det_ne_zero (σ : Fin 3) :
    (1 - (68 / 63 : ℝ) * k3Root σ) * k3Root σ -
      (-(34 / 63 : ℝ) + k3Cr0 σ - (211 / 63 : ℝ) * k3Root σ ^ 2) ≠ 0 := by
  have hdet_eq : (1 - (68 / 63 : ℝ) * k3Root σ) * k3Root σ -
      (-(34 / 63 : ℝ) + k3Cr0 σ - (211 / 63 : ℝ) * k3Root σ ^ 2) =
      (109 / 63 : ℝ) * k3Root σ ^ 2 + 2 * k3Root σ - 5 / 21 := by
    rw [k3Cr0_def]; ring
  rw [hdet_eq]
  fin_cases σ
  · obtain ⟨hlo, hhi⟩ := k3Root_bounds 0
    change (109 / 63 : ℝ) * k3Root 0 ^ 2 + 2 * k3Root 0 - 5 / 21 ≠ 0
    nlinarith
  · obtain ⟨hlo, hhi⟩ := k3Root_bounds 1
    change (109 / 63 : ℝ) * k3Root 1 ^ 2 + 2 * k3Root 1 - 5 / 21 ≠ 0
    nlinarith
  · obtain ⟨hlo, hhi⟩ := k3Root_bounds 2
    change (109 / 63 : ℝ) * k3Root 2 ^ 2 + 2 * k3Root 2 - 5 / 21 ≠ 0
    nlinarith

/-- Weighted parameter blow-up map $(a, (\tilde{b}, \tilde{c}_r)) \mapsto
(a, a\tilde{b}, a^2\tilde{c}_r)$ for $K = 3$. -/
@[expose] def rescaleK3 (a : ℝ) (y : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a, a * y.1, a ^ 2 * y.2)

/-- Definitional unfolding of `rescaleK3`. -/
theorem rescaleK3_def (a : ℝ) (y : ℝ × ℝ) :
    rescaleK3 a y = (a, a * y.1, a ^ 2 * y.2) := rfl

/-- Rescaled $K = 3$ bifurcation map $\tilde{\tilde{\mathcal{B}}}(a, \tilde{b}, \tilde{c}_r)$
obtained from `tildeB 3` via `Bifurcation.dividedPow 3`. -/
@[expose] def tildeTildeBK3 (q : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  Bifurcation.dividedPow 3 (fun r : ℝ × (ℝ × ℝ) ↦ tildeB 3 (by norm_num) (rescaleK3 r.1 r.2))
    (q.1, (q.2.1, q.2.2))

/-- Definitional unfolding of `tildeTildeBK3`. -/
theorem tildeTildeBK3_def (q : ℝ × ℝ × ℝ) :
    tildeTildeBK3 q =
      Bifurcation.dividedPow 3 (fun r : ℝ × (ℝ × ℝ) ↦ tildeB 3 (by norm_num) (rescaleK3 r.1 r.2))
        (q.1, (q.2.1, q.2.2)) := rfl

private lemma hasFDerivAt_limitPK3 (y : ℝ × ℝ) :
    HasFDerivAt limitPK3
      ({ toFun := fun d : ℝ × ℝ ↦
          ((1 - (68 / 63 : ℝ) * y.1) * d.1 + d.2,
            (-(34 / 63 : ℝ) + y.2 - (211 / 63 : ℝ) * y.1 ^ 2) * d.1 + y.1 * d.2)
         map_add' := fun _ _ ↦ by ext <;> simp <;> ring
         map_smul' := fun r d ↦ by
           ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
         cont := by fun_prop } : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) y := by
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
    hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := y)
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
    hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := y)
  have hfst_sq : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2)
      ((y.1 + y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) y := by
    simpa [sq, add_smul] using hfst.fun_mul hfst
  have hfst_cub : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 3)
      ((3 * y.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) y := by
    have hmul := hfst_sq.fun_mul hfst
    refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)).congr_fderiv
      (ContinuousLinearMap.ext fun d ↦ ?_)
    simp; ring
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ -(7 / 9 : ℝ) + z.2 + z.1 - (34 / 63 : ℝ) * z.1 ^ 2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ + ContinuousLinearMap.fst ℝ ℝ ℝ -
        (34 / 63 : ℝ) • ((y.1 + y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) y := by
    simpa using (((hasFDerivAt_const (-(7 / 9 : ℝ)) y).fun_add hsnd).fun_add hfst).fun_sub
      (hfst_sq.const_mul (34 / 63 : ℝ))
  have h2 : HasFDerivAt
      (fun z : ℝ × ℝ ↦ (1 / 3 : ℝ) - (34 / 63 : ℝ) * z.1 + z.1 * z.2 - (211 / 189 : ℝ) * z.1 ^ 3)
      (-(34 / 63 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + y.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) -
        (211 / 189 : ℝ) • ((3 * y.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)) y := by
    simpa using (((hasFDerivAt_const (1 / 3 : ℝ) y).fun_sub
      (hfst.const_mul (34 / 63 : ℝ))).fun_add (hfst.fun_mul hsnd)).fun_sub
      (hfst_cub.const_mul (211 / 189 : ℝ))
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun d ↦ Prod.ext ?_ ?_)
  · simp; ring
  · simp; ring

private lemma tildeTildeBK3_bridge (y₀ : ℝ × ℝ) :
    AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ tildeTildeBK3 (r.1, r.2.1, r.2.2)) ((0 : ℝ), y₀) ∧
      (∀ᶠ r : ℝ × (ℝ × ℝ) in 𝓝 ((0 : ℝ), y₀),
        r.1 ^ 3 • tildeTildeBK3 (r.1, r.2.1, r.2.2) = tildeB 3 (by norm_num) (rescaleK3 r.1 r.2)) ∧
      tildeTildeBK3 (0, y₀.1, y₀.2) = limitPK3 y₀ ∧
      fderiv ℝ (fun y : ℝ × ℝ ↦ tildeTildeBK3 (0, y.1, y.2)) y₀ = fderiv ℝ limitPK3 y₀ := by
  let h : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun r ↦ tildeB 3 (by norm_num) (rescaleK3 r.1 r.2)
  have hh : AnalyticAt ℝ h ((0 : ℝ), y₀) := by
    have hr0 : rescaleK3 0 y₀ ∈ auxOpen 3 (by norm_num) := by
      simpa [rescaleK3_def] using zero_mem_auxOpen 3 (by norm_num)
    have hres_an : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ rescaleK3 r.1 r.2) ((0 : ℝ), y₀) := by
      have hf1 : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.1) ((0 : ℝ), y₀) := analyticAt_fst
      have hf21 : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.2.1) ((0 : ℝ), y₀) :=
        analyticAt_fst.comp analyticAt_snd
      have hf22 : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.2.2) ((0 : ℝ), y₀) :=
        analyticAt_snd.comp analyticAt_snd
      exact hf1.prod ((hf1.mul hf21).prod ((hf1.pow 2).mul hf22))
    exact (analyticOnNhd_tildeB 3 (by norm_num) _ hr0).comp_of_eq hres_an rfl
  have hrem : ∀ᶠ y : ℝ × ℝ in 𝓝 y₀,
      (fun a : ℝ ↦ h (a, y) - a ^ 3 • limitPK3 y) =O[𝓝 (0 : ℝ)] (fun a : ℝ ↦ a ^ 4) := by
    refine Eventually.of_forall fun y ↦ ?_
    have h4 := isBigO_comp_rescale_norm4 (c₁ := 1) (c₂ := 1) (by norm_num : 1 ≤ 2)
      isBigO_tildeB_three_sub y
    simp only [one_mul] at h4
    have hdiff_id : (fun a : ℝ ↦ h (a, y) - a ^ 3 • limitPK3 y) =
        fun a ↦ tildeB 3 (by norm_num) (a, a * y.1, a ^ 2 * y.2) -
          (a * (a ^ 2 * y.2) - (7 / 9 : ℝ) * a ^ 3 + a ^ 2 * (a * y.1) -
            (34 / 63 : ℝ) * a * (a * y.1) ^ 2,
            (a * y.1) * (a ^ 2 * y.2) + (1 / 3 : ℝ) * a ^ 3 - (34 / 63 : ℝ) * a ^ 2 * (a * y.1) -
            (211 / 189 : ℝ) * (a * y.1) ^ 3) := by
      ext a <;> (simp [h, rescaleK3_def, limitPK3_def]; ring)
    rwa [hdiff_id]
  have hdiv := dividedPow_analytic_of_sub_isBigO 3 hh hrem
  have heq : Bifurcation.dividedPow 3 h =
      fun r : ℝ × (ℝ × ℝ) ↦ tildeTildeBK3 (r.1, r.2.1, r.2.2) :=
    funext fun r ↦ by dsimp only [tildeTildeBK3, h]
  refine ⟨heq ▸ hdiv.1, ?_, (congrFun heq (0, y₀)).symm.trans hdiv.2.2.1, ?_⟩
  · filter_upwards [hdiv.2.1] with r hr
    exact (congrArg (r.1 ^ 3 • ·) (congrFun heq r)).symm.trans hr
  · exact (congrArg (fun F : ℝ × (ℝ × ℝ) → ℝ × ℝ ↦ fderiv ℝ (fun y : ℝ × ℝ ↦ F (0, y)) y₀)
      heq).symm.trans hdiv.2.2.2

private lemma exists_k3Branch_raw (σ : Fin 3) :
    ∃ (b_t c_t : ℝ → ℝ),
      AnalyticAt ℝ b_t 0 ∧ AnalyticAt ℝ c_t 0 ∧ b_t 0 = k3Root σ ∧ c_t 0 = k3Cr0 σ ∧
      (∀ᶠ a : ℝ in 𝓝 0, tildeTildeBK3 (a, b_t a, c_t a) = 0) ∧
      (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, k3Root σ, k3Cr0 σ),
        tildeTildeBK3 q = 0 ↔ b_t q.1 = q.2.1 ∧ c_t q.1 = q.2.2) := by
  obtain ⟨hh, _, hval, hder⟩ := tildeTildeBK3_bridge (k3Root σ, k3Cr0 σ)
  have hh0 : tildeTildeBK3 (0, k3Root σ, k3Cr0 σ) = 0 := by
    rw [hval, limitPK3_eq_zero_iff]
    exact ⟨k3Cr0_def σ, trueK3Cubic_k3Root σ⟩
  have hP : ∀ x : ℝ × ℝ, fderiv ℝ limitPK3 (k3Root σ, k3Cr0 σ) x =
      ((1 - (68 / 63 : ℝ) * k3Root σ) * x.1 + 1 * x.2,
        (-(34 / 63 : ℝ) + k3Cr0 σ - (211 / 63 : ℝ) * k3Root σ ^ 2) * x.1 +
          k3Root σ * x.2) := fun x ↦ by
    rw [(hasFDerivAt_limitPK3 (k3Root σ, k3Cr0 σ)).fderiv]
    simp
  have hdet : (1 - (68 / 63 : ℝ) * k3Root σ) * k3Root σ -
      1 * (-(34 / 63 : ℝ) + k3Cr0 σ - (211 / 63 : ℝ) * k3Root σ ^ 2) ≠ 0 := by
    simpa only [one_mul] using k3_true_det_ne_zero σ
  have hinv := isInvertible_inr_comp_fderiv hh hder hP hdet
  exact analytic_implicit_pair_exists hh hh0 hinv

/-- Rescaled third-harmonic amplitude ratio $\tilde{b}^{(\sigma)}(a)$ for the three $K = 3$
branches (`σ : Fin 3`). -/
def k3BranchB (σ : Fin 3) : ℝ → ℝ := (exists_k3Branch_raw σ).choose

/-- Rescaled wave-speed correction $\tilde{c}_r^{(\sigma)}(a)$ for the three $K = 3$ branches
(`σ : Fin 3`). -/
def k3BranchCr (σ : Fin 3) : ℝ → ℝ := (exists_k3Branch_raw σ).choose_spec.choose

private lemma k3Branch_spec (σ : Fin 3) :
    AnalyticAt ℝ (k3BranchB σ) 0 ∧ AnalyticAt ℝ (k3BranchCr σ) 0 ∧
      k3BranchB σ 0 = k3Root σ ∧ k3BranchCr σ 0 = k3Cr0 σ ∧
      (∀ᶠ a : ℝ in 𝓝 0, tildeTildeBK3 (a, k3BranchB σ a, k3BranchCr σ a) = 0) ∧
      (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, k3Root σ, k3Cr0 σ),
        tildeTildeBK3 q = 0 ↔ k3BranchB σ q.1 = q.2.1 ∧ k3BranchCr σ q.1 = q.2.2) :=
  (exists_k3Branch_raw σ).choose_spec.choose_spec

/-- Real-analyticity at $a = 0$ of the rescaled $K = 3$ branch functions `k3BranchB σ` and
`k3BranchCr σ`. -/
theorem k3Branch_analyticAt (σ : Fin 3) :
    AnalyticAt ℝ (k3BranchB σ) 0 ∧ AnalyticAt ℝ (k3BranchCr σ) 0 :=
  ⟨(k3Branch_spec σ).1, (k3Branch_spec σ).2.1⟩

/-- Values at $a = 0$ of `k3BranchB σ` and `k3BranchCr σ` (`k3Root σ` and `k3Cr0 σ`). -/
theorem k3Branch_zero (σ : Fin 3) :
    k3BranchB σ 0 = k3Root σ ∧ k3BranchCr σ 0 = k3Cr0 σ :=
  ⟨(k3Branch_spec σ).2.2.1, (k3Branch_spec σ).2.2.2.1⟩

/-- Local uniqueness of `(k3BranchB σ, k3BranchCr σ)` as the solution of `tildeTildeBK3 = 0` near
`(0, k3Root σ, k3Cr0 σ)`. -/
theorem k3Branch_local_unique (σ : Fin 3) :
    ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, k3Root σ, k3Cr0 σ),
      tildeTildeBK3 q = 0 ↔ k3BranchB σ q.1 = q.2.1 ∧ k3BranchCr σ q.1 = q.2.2 :=
  (k3Branch_spec σ).2.2.2.2.2

/-- Constructed $K = 3$ Wilton ripple profiles in `EvenCircleSobolev 4`. -/
@[expose] def uK3 (σ : Fin 3) (a : ℝ) : EvenCircleSobolev 4 :=
  a • EvenCircleSobolev.cosMode 4 1 + (a * k3BranchB σ a) • EvenCircleSobolev.cosMode 4 3 +
    ur 3 (by norm_num) (a, a * k3BranchB σ a, a ^ 2 * k3BranchCr σ a)

/-- Definitional unfolding of `uK3`. -/
theorem uK3_def (σ : Fin 3) (a : ℝ) :
    uK3 σ a =
      a • EvenCircleSobolev.cosMode 4 1 + (a * k3BranchB σ a) • EvenCircleSobolev.cosMode 4 3 +
        ur 3 (by norm_num) (a, a * k3BranchB σ a, a ^ 2 * k3BranchCr σ a) := rfl

/-- Constructed $K = 3$ Wilton ripple wave speeds $\frac{9}{10} + a^2 \tilde{c}_r^{(\sigma)}(a)$. -/
@[expose] def cK3 (σ : Fin 3) (a : ℝ) : ℝ :=
  (9 / 10 : ℝ) + a ^ 2 * k3BranchCr σ a

/-- Definitional unfolding of `cK3`. -/
theorem cK3_def (σ : Fin 3) (a : ℝ) :
    cK3 σ a = (9 / 10 : ℝ) + a ^ 2 * k3BranchCr σ a := rfl

/-- Locally near $a = 0$, `(cK3 σ a, uK3 σ a)` solves `kawaharaOp 3 = 0`, admits a $C^\infty$
real-valued periodic spatial representative, and lifts to `EvenCircleSobolev 6`. -/
theorem k3Branch_solves_kawaharaOp (σ : Fin 3) :
    ∀ᶠ a : ℝ in 𝓝 (0 : ℝ),
      kawaharaOp 3 (cK3 σ a, uK3 σ a) = 0 ∧
      ContDiff ℝ ∞ (fun x : ℝ ↦
        EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uK3 σ a) x) ∧
      (∃ v : EvenCircleSobolev 6, EvenCircleSobolev.inclusion (by norm_num) v = uK3 σ a) := by
  let y₀ : ℝ × ℝ := (k3Root σ, k3Cr0 σ)
  have hbridge := (tildeTildeBK3_bridge y₀).2.1
  have hcont_b : ContinuousAt (k3BranchB σ) 0 := (k3Branch_analyticAt σ).1.continuousAt
  have hcont_c : ContinuousAt (k3BranchCr σ) 0 := (k3Branch_analyticAt σ).2.continuousAt
  have hcont_pair : ContinuousAt (fun a : ℝ ↦ (a, (k3BranchB σ a, k3BranchCr σ a))) 0 :=
    continuousAt_id.prodMk (hcont_b.prodMk hcont_c)
  have hzero_pair : ((0 : ℝ), (k3BranchB σ 0, k3BranchCr σ 0)) = (0, y₀) := by
    simp [y₀, (k3Branch_zero σ).1, (k3Branch_zero σ).2]
  have hev_fac : ∀ᶠ a : ℝ in 𝓝 0,
      a ^ 3 • tildeTildeBK3 (a, k3BranchB σ a, k3BranchCr σ a) =
        tildeB 3 (by norm_num) (rescaleK3 a (k3BranchB σ a, k3BranchCr σ a)) :=
    hcont_pair.tendsto.eventually (hzero_pair ▸ hbridge)
  let p : ℝ → ℝ × ℝ × ℝ := fun a ↦ (a, a * k3BranchB σ a, a ^ 2 * k3BranchCr σ a)
  have hp_cont : ContinuousAt p 0 :=
    continuousAt_id.prodMk ((continuousAt_id.mul hcont_b).prodMk
      ((continuousAt_id.pow 2).mul hcont_c))
  have hp0 : p 0 = (0, 0, 0) := by simp [p]
  have hp_open : ∀ᶠ a : ℝ in 𝓝 0, p a ∈ auxOpen 3 (by norm_num) :=
    hp_cont.tendsto.eventually (hp0 ▸ auxOpen_mem_nhds 3 (by norm_num))
  filter_upwards [(k3Branch_spec σ).2.2.2.2.1, hev_fac, hp_open] with a htilde0 hfac hp_mem
  have hres_eq : rescaleK3 a (k3BranchB σ a, k3BranchCr σ a) = p a := rfl
  have htildeB0 : tildeB 3 (by norm_num) (p a) = 0 := by
    rw [← hres_eq, ← hfac, htilde0, smul_zero]
  have hkop : kawaharaOp 3 (cK3 σ a, uK3 σ a) = 0 := by
    have h910 : baseSpeed 3 = 9 / 10 := by rw [baseSpeed_eq]; norm_num
    have hpair := (kawaharaOp_eq_zero_iff_urAux 3 (by norm_num) hp_mem
      (urAux_mem_auxValOpen 3 (by norm_num) hp_mem)).mpr ⟨rfl, htildeB0⟩
    simpa [cK3_def, uK3_def, p, h910, add_assoc] using hpair
  refine ⟨hkop, contDiff_toRealContinuousMap_of_kawaharaOp_eq_zero 3 hkop, ?_⟩
  obtain ⟨v, hv⟩ := exists_evenCircleSobolev_of_kawaharaOp_eq_zero 3 hkop 1
  exact ⟨EvenCircleSobolev.inclusion (by norm_num) v,
    EvenCircleSobolev.ext_realCoeff fun n ↦ by
      simpa using congrArg (fun x : EvenCircleSobolev 4 ↦ x.realCoeff n) hv⟩

/-- Along each of the three real-analytic $K = 3$ branches, the first cosine Fourier coefficient
of `uK3 σ a` equals `a` and the third cosine Fourier coefficient is nonzero on a punctured
neighborhood of $a = 0$. -/
theorem k3Branch_cosCoeff_ne_zero (σ : Fin 3) :
    ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ),
      EvenCircleSobolev.cosCoeffCLM 4 1 (uK3 σ a) = a ∧
        EvenCircleSobolev.cosCoeffCLM 4 3 (uK3 σ a) ≠ 0 := by
  have hb_cont : ContinuousAt (k3BranchB σ) 0 := (k3Branch_analyticAt σ).1.continuousAt
  have hb0_ne : k3BranchB σ 0 ≠ 0 := by
    rw [(k3Branch_zero σ).1]
    intro h0
    have hcub := trueK3Cubic_k3Root σ
    rw [h0] at hcub
    norm_num [trueK3Cubic_def] at hcub
  have hb_ne : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), k3BranchB σ a ≠ 0 := hb_cont.eventually_ne hb0_ne
  filter_upwards [self_mem_nhdsWithin, hb_ne.filter_mono nhdsWithin_le_nhds] with a ha0 hba
  refine ⟨?_, ?_⟩
  · rw [uK3_def]
    simp [EvenCircleSobolev.cosCoeffCLM_cosMode, cosCoeffCLM_ur_one 3 (by norm_num)]
  · have h3 : EvenCircleSobolev.cosCoeffCLM 4 3 (uK3 σ a) = a * k3BranchB σ a := by
      rw [uK3_def]
      simp [EvenCircleSobolev.cosCoeffCLM_cosMode, cosCoeffCLM_ur_K 3 (by norm_num)]
    rw [h3]
    exact mul_ne_zero ha0 hba

end CaseK3

/-! ### 2. Cubic and Partial-Jacobian Comparisons for $K = 3$ -/

section FormulaComparisonsK3

/-- Monic cubic polynomial $b^3 + b^2 - \frac{5}{21} b - \frac{1}{3}$ differing from `trueK3Cubic`
by $\frac{80}{189} b^3$. -/
@[expose] def printedK3Cubic (b : ℝ) : ℝ :=
  b ^ 3 + b ^ 2 - (5 / 21 : ℝ) * b - 1 / 3

/-- Definitional unfolding of `printedK3Cubic`. -/
theorem printedK3Cubic_def (b : ℝ) :
    printedK3Cubic b = b ^ 3 + b ^ 2 - (5 / 21 : ℝ) * b - 1 / 3 := rfl

/-- Exact cubic difference `printedK3Cubic b - trueK3Cubic b = (80 / 189) * b ^ 3`. -/
theorem printedK3Cubic_sub_trueK3Cubic (b : ℝ) :
    printedK3Cubic b - trueK3Cubic b = (80 / 189 : ℝ) * b ^ 3 := by
  simp only [printedK3Cubic_def, trueK3Cubic_def]; ring

/-- `printedK3Cubic` admits a real root in $(1 / 3, 1)$ for which no $c_r \in \mathbb{R}$ solves
the $a = 0$ bifurcation equation `tildeTildeBK3 (0, b, c_r) = 0`. -/
theorem exists_printedK3Cubic_root_not_limit_root :
    ∃ b ∈ Set.Ioo (1 / 3 : ℝ) 1,
      printedK3Cubic b = 0 ∧
      ∀ c_r : ℝ, tildeTildeBK3 (0, b, c_r) ≠ 0 := by
  have hcont : ContinuousOn printedK3Cubic (Set.Icc (1 / 3 : ℝ) 1) := by
    have hc : Continuous printedK3Cubic := by
      simp only [funext printedK3Cubic_def]; fun_prop
    exact hc.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (printedK3Cubic (1 / 3)) (printedK3Cubic 1) :=
    ⟨by norm_num [printedK3Cubic_def], by norm_num [printedK3Cubic_def]⟩
  obtain ⟨b, hb_icc, hb0⟩ := intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 1) hcont hmem
  have hb_ioo : b ∈ Set.Ioo (1 / 3 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hb_icc.1 ?_, lt_of_le_of_ne hb_icc.2 ?_⟩
    · intro h; rw [← h] at hb0; norm_num [printedK3Cubic_def] at hb0
    · intro h; rw [h] at hb0; norm_num [printedK3Cubic_def] at hb0
  refine ⟨b, hb_ioo, hb0, fun c_r hlim ↦ ?_⟩
  rw [(tildeTildeBK3_bridge (b, c_r)).2.2.1, limitPK3_eq_zero_iff] at hlim
  have hdiff := printedK3Cubic_sub_trueK3Cubic b
  rw [hb0, hlim.2, sub_zero] at hdiff
  have hb_pos : 0 < (80 / 189 : ℝ) * b ^ 3 := by
    have : 0 < b := lt_trans (by norm_num) hb_ioo.1
    positivity
  linarith

/-- Every solution `(b, c_r)` of the $a = 0$ bifurcation limit `tildeTildeBK3 (0, b, c_r) = 0`
satisfies `trueK3Cubic b = 0` and `printedK3Cubic b ≠ 0`. -/
theorem k3Root_not_printedK3Cubic_root {b c_r : ℝ} (hlim : tildeTildeBK3 (0, b, c_r) = 0) :
    trueK3Cubic b = 0 ∧ printedK3Cubic b ≠ 0 := by
  rw [(tildeTildeBK3_bridge (b, c_r)).2.2.1, limitPK3_eq_zero_iff] at hlim
  refine ⟨hlim.2, fun hprint ↦ ?_⟩
  have hdiff := printedK3Cubic_sub_trueK3Cubic b
  rw [hprint, hlim.2, sub_self] at hdiff
  have hb0 : b = 0 := by
    have : b ^ 3 = 0 := by linarith
    exact eq_zero_of_pow_eq_zero this
  have htc : trueK3Cubic 0 = -(1 / 3 : ℝ) := by norm_num [trueK3Cubic_def]
  rw [hb0, htc] at hlim
  norm_num at hlim

/-- Candidate $2 \times 2$ matrix with entries $(1, 1; -34/63, b_0)$ for comparison against the
exact $a = 0$ partial Jacobian of `tildeTildeBK3`. -/
@[expose] def printedK3JacobianMatrix (b₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => -(34 / 63 : ℝ)
    | 1, 1 => b₀

/-- Exact $2 \times 2$ partial Jacobian matrix of `(b, c_r) ↦ tildeTildeBK3 (0, b, c_r)` at
`(b₀, c₀)`. -/
@[expose] def trueK3JacobianMatrix (b₀ c₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (fderiv ℝ (fun y : ℝ × ℝ ↦ tildeTildeBK3 (0, y.1, y.2)) (b₀, c₀) (1, 0)).1
    | 0, 1 => (fderiv ℝ (fun y : ℝ × ℝ ↦ tildeTildeBK3 (0, y.1, y.2)) (b₀, c₀) (0, 1)).1
    | 1, 0 => (fderiv ℝ (fun y : ℝ × ℝ ↦ tildeTildeBK3 (0, y.1, y.2)) (b₀, c₀) (1, 0)).2
    | 1, 1 => (fderiv ℝ (fun y : ℝ × ℝ ↦ tildeTildeBK3 (0, y.1, y.2)) (b₀, c₀) (0, 1)).2

/-- At every solution `(b₀, c₀)` of `tildeTildeBK3 (0, b₀, c₀) = 0` (in particular at each of the
three pairs `(k3Root σ, k3Cr0 σ)`), `trueK3JacobianMatrix b₀ c₀` differs from
`printedK3JacobianMatrix b₀`, and their determinants differ as well. -/
theorem trueK3Jacobian_ne_printed {b₀ c₀ : ℝ} (hlim : tildeTildeBK3 (0, b₀, c₀) = 0) :
    trueK3JacobianMatrix b₀ c₀ ≠ printedK3JacobianMatrix b₀ ∧
      (trueK3JacobianMatrix b₀ c₀).det ≠ (printedK3JacobianMatrix b₀).det := by
  have hb0_ne : b₀ ≠ 0 := by
    intro hb
    have ht := (k3Root_not_printedK3Cubic_root hlim).1
    rw [hb] at ht
    norm_num [trueK3Cubic_def] at ht
  have hder := (tildeTildeBK3_bridge (b₀, c₀)).2.2.2
  have hfd : ∀ d : ℝ × ℝ,
      fderiv ℝ (fun y : ℝ × ℝ ↦ tildeTildeBK3 (0, y.1, y.2)) (b₀, c₀) d =
        ((1 - (68 / 63 : ℝ) * b₀) * d.1 + d.2,
          (-(34 / 63 : ℝ) + c₀ - (211 / 63 : ℝ) * b₀ ^ 2) * d.1 + b₀ * d.2) := fun d ↦ by
    rw [hder, (hasFDerivAt_limitPK3 (b₀, c₀)).fderiv]
    rfl
  have hne_mat : trueK3JacobianMatrix b₀ c₀ ≠ printedK3JacobianMatrix b₀ := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [trueK3JacobianMatrix, printedK3JacobianMatrix, Matrix.of_apply, hfd (1, 0),
      mul_one, add_zero] at h00
    have : (68 / 63 : ℝ) * b₀ = 0 := by linarith
    exact hb0_ne (by linarith)
  refine ⟨hne_mat, fun hdet ↦ ?_⟩
  rw [(tildeTildeBK3_bridge (b₀, c₀)).2.2.1, limitPK3_eq_zero_iff] at hlim
  rw [Matrix.det_fin_two, Matrix.det_fin_two] at hdet
  simp only [trueK3JacobianMatrix, printedK3JacobianMatrix, Matrix.of_apply,
    hfd (1, 0), hfd (0, 1)] at hdet
  have hc₀ : c₀ = 7 / 9 - b₀ + (34 / 63 : ℝ) * b₀ ^ 2 := hlim.1
  have hcub : trueK3Cubic b₀ = 0 := hlim.2
  have hq0 : (109 / 63 : ℝ) * b₀ ^ 2 + b₀ - 7 / 9 = 0 := by
    have hdiff_det :
        ((1 - (68 / 63 : ℝ) * b₀) * 1 + 0) * ((-(34 / 63 : ℝ) + c₀ -
          (211 / 63 : ℝ) * b₀ ^ 2) * 0 + b₀ * 1) -
          ((1 - (68 / 63 : ℝ) * b₀) * 0 + 1) * ((-(34 / 63 : ℝ) + c₀ -
            (211 / 63 : ℝ) * b₀ ^ 2) * 1 + b₀ * 0) - (1 * b₀ - 1 * -(34 / 63 : ℝ)) =
          (109 / 63 : ℝ) * b₀ ^ 2 + b₀ - 7 / 9 := by
      rw [hc₀]; ring
    linarith
  have hcomb : (189 : ℝ) * trueK3Cubic b₀ - (63 * b₀ + 7938 / 109) *
      ((109 / 63 : ℝ) * b₀ ^ 2 + b₀ - 7 / 9) =
      -(7502 / 109 : ℝ) * b₀ - 693 / 109 := by
    simp only [trueK3Cubic_def]; ring
  rw [hcub, hq0, mul_zero, mul_zero, sub_zero] at hcomb
  have hb₀_val : b₀ = -(63 / 682 : ℝ) := by linarith
  rw [hb₀_val] at hq0
  norm_num at hq0

end FormulaComparisonsK3

end Papers.arxiv_2411_13508

end
