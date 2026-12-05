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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2411_13508.BifurcationSetup

/-!
# Kawahara Equation: Local Bifurcation Branches for $K = 2$

Exact leading-order quadratic and cubic bifurcation expansions, rescaled analytic bifurcation map
$\tilde{\tilde{\mathcal{B}}}$ via `Bifurcation.dividedPow 2`, nondegenerate partial-Jacobian check,
the two real-analytic Wilton ripple solution branches `(cK2 plus, uK2 plus)` for $K = 2$
($\beta = 1/5$, $c_0 = 4/5$), bimodal cosine-coefficient non-vanishing on punctured neighborhoods
of $a = 0$, and a matrix/determinant counterexample for the printed $K = 2$ Jacobian display. All
results are proved under standard Lean axioms.

## Main declarations

- **Leading bifurcation expansion (`K = 2`)**: `Papers.arxiv_2411_13508.termT1_two_one`,
  `Papers.arxiv_2411_13508.termT1_two_two`, `Papers.arxiv_2411_13508.termT2_ur2Quad_two_one`,
  `Papers.arxiv_2411_13508.termT2_ur2Quad_two_two`,
  `Papers.arxiv_2411_13508.isBigO_tildeB_two_sub`.
- **Rescaled map and real-analytic branches (`K = 2`)**: `Papers.arxiv_2411_13508.rescaleK2`,
  `Papers.arxiv_2411_13508.tildeTildeBK2`, `Papers.arxiv_2411_13508.k2BranchB`,
  `Papers.arxiv_2411_13508.k2BranchCr`, `Papers.arxiv_2411_13508.k2Branch_analyticAt`,
  `Papers.arxiv_2411_13508.k2Branch_zero`, `Papers.arxiv_2411_13508.k2Branch_local_unique`,
  `Papers.arxiv_2411_13508.uK2`, `Papers.arxiv_2411_13508.uK2_def`,
  `Papers.arxiv_2411_13508.cK2`, `Papers.arxiv_2411_13508.cK2_def`,
  `Papers.arxiv_2411_13508.k2Branch_solves_kawaharaOp`,
  `Papers.arxiv_2411_13508.k2Branch_cosCoeff_ne_zero`.
- **Printed-Jacobian comparison (`K = 2`)**: `Papers.arxiv_2411_13508.printedK2JacobianMatrix`,
  `Papers.arxiv_2411_13508.trueK2JacobianMatrix`,
  `Papers.arxiv_2411_13508.trueK2Jacobian_ne_printed`.

## Source correspondence

In `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`,
Section 2.3.1):
- `\label{2T1_exp_final}`--`\label{BtildeExp}`: `Papers.arxiv_2411_13508.termT1_two_one`,
  `Papers.arxiv_2411_13508.termT1_two_two`, `Papers.arxiv_2411_13508.termT2_ur2Quad_two_one`,
  `Papers.arxiv_2411_13508.termT2_ur2Quad_two_two`,
  `Papers.arxiv_2411_13508.isBigO_tildeB_two_sub`.
- `\label{BtildetildeExp}`--`\label{usolnK2}`: `Papers.arxiv_2411_13508.rescaleK2`,
  `Papers.arxiv_2411_13508.tildeTildeBK2`, `Papers.arxiv_2411_13508.k2BranchB`,
  `Papers.arxiv_2411_13508.k2BranchCr`, `Papers.arxiv_2411_13508.uK2`,
  `Papers.arxiv_2411_13508.cK2`, `Papers.arxiv_2411_13508.k2Branch_solves_kawaharaOp`,
  `Papers.arxiv_2411_13508.k2Branch_cosCoeff_ne_zero`.

## Formalization Notes

In `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`,
Section 2.3.1, line 419): the printed $K = 2$ Jacobian display writes `\mp 1` in both entries of
the bottom row instead of `\mp 1 / 2` (since the second component of `\label{BtildetildeExp}` at
$a = 0$ is $(1 - \tilde{b}\tilde{c}_r) / 2$). Both matrices are nonsingular at $(\pm 1, \pm 1)$,
so the implicit-function existence proof is unaffected; the discrepancy between the matrices and
between their determinants is proved in `Papers.arxiv_2411_13508.trueK2Jacobian_ne_printed`.
-/

public section

noncomputable section

open Bifurcation Filter MeasureTheory Set Topology
open TauCeti (CircleSobolev)
open AddCircle (EvenCircleSobolev)
open scoped ContDiff Real

namespace Papers.arxiv_2411_13508

local instance instFactTwoPiPosBifTwo : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local instance instFactHalfLtFourBifTwo : Fact ((1 / 2 : ℝ) < 4) := ⟨by norm_num⟩

/-! ### 1. Leading Expansion and Analytic Branches for $K = 2$ -/

section CaseK2

/-- First-harmonic quadratic mode interaction $\mathcal{T}_{1, 1}(a, b) = a b$ for $K = 2$. -/
theorem termT1_two_one (a b : ℝ) : termT1 2 1 a b = a * b := by
  change EvenCircleSobolev.cosCoeffCLM 4 1
    ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 2) ^ 2) = a * b
  simp only [sq, add_mul, mul_add, smul_mul_smul_comm, map_add, map_smul, smul_eq_mul,
    cosCoeffCLM_cosMode_mul, EvenCircleSobolev.cosCoeffCLM_cosMode]
  norm_num; ring

/-- Second-harmonic quadratic mode interaction $\mathcal{T}_{2, 1}(a, b) = \frac{1}{2} a^2$ for
$K = 2$. -/
theorem termT1_two_two (a b : ℝ) : termT1 2 2 a b = (1 / 2 : ℝ) * a ^ 2 := by
  change EvenCircleSobolev.cosCoeffCLM 4 2
    ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 2) ^ 2) =
    (1 / 2 : ℝ) * a ^ 2
  simp only [sq, add_mul, mul_add, smul_mul_smul_comm, map_add, map_smul, smul_eq_mul,
    cosCoeffCLM_cosMode_mul, EvenCircleSobolev.cosCoeffCLM_cosMode]
  norm_num; ring

/-- Cubic `ur2Quad` contribution to the first-harmonic interaction term $\mathcal{T}_{1, 2}$ when
$K = 2$. -/
theorem termT2_ur2Quad_two_one (a b : ℝ) :
    EvenCircleSobolev.cosCoeffCLM 4 1 ((2 : ℝ) •
      ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 2) *
        ur2Quad 2 (le_refl 2) a b)) =
      -(5 / 4 : ℝ) * a ^ 3 - (11 / 8 : ℝ) * a * b ^ 2 := by
  rw [ur2Quad_eq, ur200_two, ur110_two, ur020_two]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_sub, map_smul,
    smul_eq_mul, cosCoeffCLM_cosMode_mul, EvenCircleSobolev.cosCoeffCLM_cosMode]
  norm_num; ring

/-- Cubic `ur2Quad` contribution to the second-harmonic interaction term $\mathcal{T}_{2, 2}$ when
$K = 2$. -/
theorem termT2_ur2Quad_two_two (a b : ℝ) :
    EvenCircleSobolev.cosCoeffCLM 4 2 ((2 : ℝ) •
      ((a • EvenCircleSobolev.cosMode 4 1 + b • EvenCircleSobolev.cosMode 4 2) *
        ur2Quad 2 (le_refl 2) a b)) =
      -(11 / 8 : ℝ) * a ^ 2 * b - (91 / 72 : ℝ) * b ^ 3 := by
  rw [ur2Quad_eq, ur200_two, ur110_two, ur020_two]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_sub, map_smul,
    smul_eq_mul, cosCoeffCLM_cosMode_mul, EvenCircleSobolev.cosCoeffCLM_cosMode]
  norm_num; ring

/-- Quartic remainder bound for the explicit cubic Taylor polynomial of `tildeB 2` near
$(0, 0, 0)$. -/
theorem isBigO_tildeB_two_sub :
    (fun p : ℝ × ℝ × ℝ ↦ tildeB 2 (le_refl 2) p -
      (p.1 * p.2.1 + p.1 * p.2.2 - (5 / 4 : ℝ) * p.1 ^ 3 - (11 / 8 : ℝ) * p.1 * p.2.1 ^ 2,
        (1 / 2 : ℝ) * p.1 ^ 2 + p.2.1 * p.2.2 - (11 / 8 : ℝ) * p.1 ^ 2 * p.2.1 -
          (91 / 72 : ℝ) * p.2.1 ^ 3)) =O[𝓝 (0 : ℝ × ℝ × ℝ)] (fun p ↦ ‖p‖ ^ 4) := by
  have h1 : (fun p : ℝ × ℝ × ℝ ↦ (tildeB 2 (le_refl 2) p).1 -
      (p.1 * p.2.1 + p.1 * p.2.2 - (5 / 4 : ℝ) * p.1 ^ 3 - (11 / 8 : ℝ) * p.1 * p.2.1 ^ 2)) =
      fun p ↦ (termT2 2 (le_refl 2) 1 p -
        EvenCircleSobolev.cosCoeffCLM 4 1 ((2 : ℝ) •
          ((p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 2) *
            ur2Quad 2 (le_refl 2) p.1 p.2.1))) + termT3 2 (le_refl 2) 1 p := by
    ext p
    rw [tildeB_fst_eq, termT1_two_one, termT2_ur2Quad_two_one]
    ring
  have h2 : (fun p : ℝ × ℝ × ℝ ↦ (tildeB 2 (le_refl 2) p).2 -
      ((1 / 2 : ℝ) * p.1 ^ 2 + p.2.1 * p.2.2 - (11 / 8 : ℝ) * p.1 ^ 2 * p.2.1 -
        (91 / 72 : ℝ) * p.2.1 ^ 3)) =
      fun p ↦ (termT2 2 (le_refl 2) 2 p -
        EvenCircleSobolev.cosCoeffCLM 4 2 ((2 : ℝ) •
          ((p.1 • EvenCircleSobolev.cosMode 4 1 + p.2.1 • EvenCircleSobolev.cosMode 4 2) *
            ur2Quad 2 (le_refl 2) p.1 p.2.1))) + termT3 2 (le_refl 2) 2 p := by
    ext p
    rw [tildeB_snd_eq, termT1_two_two, termT2_ur2Quad_two_two]
    ring
  have ho1 : (fun p : ℝ × ℝ × ℝ ↦ (tildeB 2 (le_refl 2) p).1 -
      (p.1 * p.2.1 + p.1 * p.2.2 - (5 / 4 : ℝ) * p.1 ^ 3 - (11 / 8 : ℝ) * p.1 * p.2.1 ^ 2)) =O[𝓝 0]
      (fun p ↦ ‖p‖ ^ 4) := by
    rw [h1]
    exact (isBigO_termT2_sub_ur2Quad 2 (le_refl 2) 1).add (isBigO_termT3 2 (le_refl 2) 1)
  have ho2 : (fun p : ℝ × ℝ × ℝ ↦ (tildeB 2 (le_refl 2) p).2 -
      ((1 / 2 : ℝ) * p.1 ^ 2 + p.2.1 * p.2.2 - (11 / 8 : ℝ) * p.1 ^ 2 * p.2.1 -
        (91 / 72 : ℝ) * p.2.1 ^ 3)) =O[𝓝 0]
      (fun p ↦ ‖p‖ ^ 4) := by
    rw [h2]
    exact (isBigO_termT2_sub_ur2Quad 2 (le_refl 2) 2).add (isBigO_termT3 2 (le_refl 2) 2)
  exact ho1.prod_left ho2

/-- Parameter blow-up map $(a, (\tilde{b}, \tilde{c}_r)) \mapsto
(a, (a / \sqrt{2})\tilde{b}, -(a / \sqrt{2})\tilde{c}_r)$ for $K = 2$. -/
@[expose] def rescaleK2 (a : ℝ) (y : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a, (1 / √2) * a * y.1, -(1 / √2) * a * y.2)

/-- Definitional unfolding of `rescaleK2`. -/
theorem rescaleK2_def (a : ℝ) (y : ℝ × ℝ) :
    rescaleK2 a y = (a, (1 / √2) * a * y.1, -(1 / √2) * a * y.2) := rfl

/-- Rescaled $K = 2$ bifurcation map $\tilde{\tilde{\mathcal{B}}}(a, \tilde{b}, \tilde{c}_r)$
obtained from `tildeB 2` via `Bifurcation.dividedPow 2`. -/
@[expose] def tildeTildeBK2 (q : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  Bifurcation.dividedPow 2 (fun r : ℝ × (ℝ × ℝ) ↦ tildeB 2 (le_refl 2) (rescaleK2 r.1 r.2))
    (q.1, (q.2.1, q.2.2))

/-- Definitional unfolding of `tildeTildeBK2`. -/
theorem tildeTildeBK2_def (q : ℝ × ℝ × ℝ) :
    tildeTildeBK2 q =
      Bifurcation.dividedPow 2 (fun r : ℝ × (ℝ × ℝ) ↦ tildeB 2 (le_refl 2) (rescaleK2 r.1 r.2))
        (q.1, (q.2.1, q.2.2)) := rfl

private def limitPK2 (y : ℝ × ℝ) : ℝ × ℝ :=
  ((y.1 - y.2) / √2, (1 - y.1 * y.2) / 2)

private lemma hasFDerivAt_limitPK2 (y : ℝ × ℝ) :
    HasFDerivAt limitPK2
      ({ toFun := fun d : ℝ × ℝ ↦ ((d.1 - d.2) / √2, (-y.2 * d.1 - y.1 * d.2) / 2)
         map_add' := fun _ _ ↦ by ext <;> simp <;> ring
         map_smul' := fun r d ↦ by
           ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
         cont := by fun_prop } : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) y := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ (z.1 - z.2) / √2)
      ((√2)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) y := by
    simpa [div_eq_inv_mul] using
      (hasFDerivAt_fst.sub hasFDerivAt_snd).const_mul (√2)⁻¹
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ (1 - z.1 * z.2) / 2)
      ((1 / 2 : ℝ) • (-(y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ +
        y.2 • ContinuousLinearMap.fst ℝ ℝ ℝ))) y := by
    have hmul : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 * z.2)
        (y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + y.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
      hasFDerivAt_fst.mul hasFDerivAt_snd
    simpa [div_eq_inv_mul] using ((hasFDerivAt_const (1 : ℝ) y).sub hmul).const_mul (1 / 2 : ℝ)
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun d ↦ Prod.ext ?_ ?_)
  · simp [div_eq_inv_mul]
  · simp [div_eq_inv_mul]; ring

private lemma tildeTildeBK2_bridge (y₀ : ℝ × ℝ) :
    AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ tildeTildeBK2 (r.1, r.2.1, r.2.2)) ((0 : ℝ), y₀) ∧
      (∀ᶠ r : ℝ × (ℝ × ℝ) in 𝓝 ((0 : ℝ), y₀),
        r.1 ^ 2 • tildeTildeBK2 (r.1, r.2.1, r.2.2) = tildeB 2 (le_refl 2) (rescaleK2 r.1 r.2)) ∧
      tildeTildeBK2 (0, y₀.1, y₀.2) = limitPK2 y₀ ∧
      fderiv ℝ (fun y : ℝ × ℝ ↦ tildeTildeBK2 (0, y.1, y.2)) y₀ = fderiv ℝ limitPK2 y₀ := by
  let h : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun r ↦ tildeB 2 (le_refl 2) (rescaleK2 r.1 r.2)
  have hh : AnalyticAt ℝ h ((0 : ℝ), y₀) := by
    have hr0 : rescaleK2 0 y₀ ∈ auxOpen 2 (le_refl 2) := by
      simpa [rescaleK2_def] using zero_mem_auxOpen 2 (le_refl 2)
    have hres_an : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ rescaleK2 r.1 r.2) ((0 : ℝ), y₀) := by
      have hf1 : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.1) ((0 : ℝ), y₀) := analyticAt_fst
      have hf21 : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.2.1) ((0 : ℝ), y₀) :=
        analyticAt_fst.comp analyticAt_snd
      have hf22 : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) ↦ r.2.2) ((0 : ℝ), y₀) :=
        analyticAt_snd.comp analyticAt_snd
      exact hf1.prod (((analyticAt_const.mul hf1).mul hf21).prod
        ((analyticAt_const.mul hf1).mul hf22))
    exact (analyticOnNhd_tildeB 2 (le_refl 2) _ hr0).comp_of_eq hres_an rfl
  have hrem : ∀ᶠ y : ℝ × ℝ in 𝓝 y₀,
      (fun a : ℝ ↦ h (a, y) - a ^ 2 • limitPK2 y) =O[𝓝 (0 : ℝ)] (fun a : ℝ ↦ a ^ 3) := by
    refine Eventually.of_forall fun y ↦ ?_
    have h4 := isBigO_comp_rescale_norm4 (c₁ := 1 / √2) (c₂ := -(1 / √2))
      (le_refl 1) isBigO_tildeB_two_sub y
    simp only [pow_one] at h4
    have hdiff_id : (fun a : ℝ ↦
        (a * ((1 / √2) * a * y.1) + a * (-(1 / √2) * a * y.2) - (5 / 4 : ℝ) * a ^ 3 -
          (11 / 8 : ℝ) * a * ((1 / √2) * a * y.1) ^ 2,
          (1 / 2 : ℝ) * a ^ 2 + ((1 / √2) * a * y.1) * (-(1 / √2) * a * y.2) -
          (11 / 8 : ℝ) * a ^ 2 * ((1 / √2) * a * y.1) -
          (91 / 72 : ℝ) * ((1 / √2) * a * y.1) ^ 3) - a ^ 2 • limitPK2 y) =
        fun a ↦ a ^ 3 •
          (-(5 / 4 : ℝ) - (11 / 16 : ℝ) * y.1 ^ 2,
            -(11 / 8 / √2) * y.1 - (91 / 144 / √2) * y.1 ^ 3) := by
      have hsqrt_ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hcub2 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, hsq2]
      ext a
      · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, limitPK2, div_eq_mul_inv, one_mul,
          mul_pow, inv_pow, hsq2]
        field_simp [hsqrt_ne]
        ring
      · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, limitPK2, div_eq_mul_inv, one_mul,
          mul_pow, inv_pow, hsq2, hcub2]
        field_simp [hsqrt_ne]
        rw [hsq2]
        ring
    have hcub : (fun a : ℝ ↦ a ^ 3 •
        (-(5 / 4 : ℝ) - (11 / 16 : ℝ) * y.1 ^ 2,
          -(11 / 8 / √2) * y.1 - (91 / 144 / √2) * y.1 ^ 3)) =O[𝓝 0] (fun a : ℝ ↦ a ^ 3) := by
      let v : ℝ × ℝ := (-(5 / 4 : ℝ) - (11 / 16 : ℝ) * y.1 ^ 2,
        -(11 / 8 / √2) * y.1 - (91 / 144 / √2) * y.1 ^ 3)
      refine Asymptotics.isBigO_iff.2 ⟨‖v‖, Eventually.of_forall fun a ↦ ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_pow]
      exact (mul_comm _ _).le
    have hsum := (h4.trans isBigO_pow_four_pow_three).add (hdiff_id ▸ hcub)
    have hcomb : (fun a : ℝ ↦ h (a, y) - a ^ 2 • limitPK2 y) =
        fun a ↦ (tildeB 2 (le_refl 2) (a, (1 / √2) * a * y.1, -(1 / √2) * a * y.2) -
          (a * ((1 / √2) * a * y.1) + a * (-(1 / √2) * a * y.2) - (5 / 4 : ℝ) * a ^ 3 -
            (11 / 8 : ℝ) * a * ((1 / √2) * a * y.1) ^ 2,
            (1 / 2 : ℝ) * a ^ 2 + ((1 / √2) * a * y.1) * (-(1 / √2) * a * y.2) -
            (11 / 8 : ℝ) * a ^ 2 * ((1 / √2) * a * y.1) -
            (91 / 72 : ℝ) * ((1 / √2) * a * y.1) ^ 3)) +
          ((a * ((1 / √2) * a * y.1) + a * (-(1 / √2) * a * y.2) - (5 / 4 : ℝ) * a ^ 3 -
            (11 / 8 : ℝ) * a * ((1 / √2) * a * y.1) ^ 2,
            (1 / 2 : ℝ) * a ^ 2 + ((1 / √2) * a * y.1) * (-(1 / √2) * a * y.2) -
            (11 / 8 : ℝ) * a ^ 2 * ((1 / √2) * a * y.1) -
            (91 / 72 : ℝ) * ((1 / √2) * a * y.1) ^ 3) - a ^ 2 • limitPK2 y) := by
      ext a <;> simp [h, rescaleK2_def]
    rwa [hcomb]
  have hdiv := dividedPow_analytic_of_sub_isBigO 2 hh hrem
  have heq : Bifurcation.dividedPow 2 h =
      fun r : ℝ × (ℝ × ℝ) ↦ tildeTildeBK2 (r.1, r.2.1, r.2.2) :=
    funext fun r ↦ by dsimp only [tildeTildeBK2, h]
  refine ⟨heq ▸ hdiv.1, ?_, (congrFun heq (0, y₀)).symm.trans hdiv.2.2.1, ?_⟩
  · filter_upwards [hdiv.2.1] with r hr
    exact (congrArg (r.1 ^ 2 • ·) (congrFun heq r)).symm.trans hr
  · exact (congrArg (fun F : ℝ × (ℝ × ℝ) → ℝ × ℝ ↦ fderiv ℝ (fun y : ℝ × ℝ ↦ F (0, y)) y₀)
      heq).symm.trans hdiv.2.2.2

private lemma exists_k2Branches_raw :
    ∃ (bP crP bM crM : ℝ → ℝ),
      (AnalyticAt ℝ bP 0 ∧ AnalyticAt ℝ crP 0 ∧ bP 0 = 1 ∧ crP 0 = 1 ∧
        (∀ᶠ a : ℝ in 𝓝 0, tildeTildeBK2 (a, bP a, crP a) = 0) ∧
        (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, 1, 1),
          tildeTildeBK2 q = 0 ↔ bP q.1 = q.2.1 ∧ crP q.1 = q.2.2)) ∧
      (AnalyticAt ℝ bM 0 ∧ AnalyticAt ℝ crM 0 ∧ bM 0 = -1 ∧ crM 0 = -1 ∧
        (∀ᶠ a : ℝ in 𝓝 0, tildeTildeBK2 (a, bM a, crM a) = 0) ∧
        (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, -1, -1),
          tildeTildeBK2 q = 0 ↔ bM q.1 = q.2.1 ∧ crM q.1 = q.2.2)) := by
  have mkBranch : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      ∃ (b_t c_t : ℝ → ℝ),
        AnalyticAt ℝ b_t 0 ∧ AnalyticAt ℝ c_t 0 ∧ b_t 0 = s ∧ c_t 0 = s ∧
        (∀ᶠ a : ℝ in 𝓝 0, tildeTildeBK2 (a, b_t a, c_t a) = 0) ∧
        (∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, s, s),
          tildeTildeBK2 q = 0 ↔ b_t q.1 = q.2.1 ∧ c_t q.1 = q.2.2) := by
    intro s hs
    obtain ⟨hh, _, hval, hder⟩ := tildeTildeBK2_bridge (s, s)
    have hh0 : tildeTildeBK2 (0, s, s) = 0 := by
      rw [hval]; dsimp only [limitPK2]; ext <;> rcases hs with rfl | rfl <;> norm_num
    have hP : ∀ x : ℝ × ℝ, fderiv ℝ limitPK2 (s, s) x =
        ((1 / √2) * x.1 + (-(1 / √2)) * x.2, (-s / 2) * x.1 + (-s / 2) * x.2) := fun x ↦ by
      rw [(hasFDerivAt_limitPK2 (s, s)).fderiv]
      ext <;> simp <;> ring
    have hdet : (1 / √2) * (-s / 2) - (-(1 / √2)) * (-s / 2) ≠ 0 := by
      have hsqrt_ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      rcases hs with rfl | rfl <;> field_simp [hsqrt_ne] <;> norm_num
    have hinv := isInvertible_inr_comp_fderiv hh hder hP hdet
    exact analytic_implicit_pair_exists hh hh0 hinv
  obtain ⟨bP, crP, hP⟩ := mkBranch 1 (Or.inl rfl)
  obtain ⟨bM, crM, hM⟩ := mkBranch (-1) (Or.inr rfl)
  exact ⟨bP, crP, bM, crM, hP, hM⟩

/-- Rescaled second-harmonic amplitude ratio $\tilde{b}^{\pm}(a)$ for the two $K = 2$ branches
(`true` for the $+1$ branch, `false` for the $-1$ branch). -/
def k2BranchB (plus : Bool) : ℝ → ℝ :=
  if plus then exists_k2Branches_raw.choose
  else exists_k2Branches_raw.choose_spec.choose_spec.choose

/-- Rescaled wave-speed correction $\tilde{c}_r^{\pm}(a)$ for the two $K = 2$ branches (`true` for
the $+1$ branch, `false` for the $-1$ branch). -/
def k2BranchCr (plus : Bool) : ℝ → ℝ :=
  if plus then exists_k2Branches_raw.choose_spec.choose
  else exists_k2Branches_raw.choose_spec.choose_spec.choose_spec.choose

private lemma k2Branch_spec (plus : Bool) :
    AnalyticAt ℝ (k2BranchB plus) 0 ∧ AnalyticAt ℝ (k2BranchCr plus) 0 ∧
      k2BranchB plus 0 = (if plus then 1 else -1) ∧
      k2BranchCr plus 0 = (if plus then 1 else -1) ∧
      (∀ᶠ a : ℝ in 𝓝 0, tildeTildeBK2 (a, k2BranchB plus a, k2BranchCr plus a) = 0) ∧
      (∀ᶠ q : ℝ × ℝ × ℝ in
          𝓝 (0, if plus then (1 : ℝ) else -1, if plus then (1 : ℝ) else -1),
        tildeTildeBK2 q = 0 ↔ k2BranchB plus q.1 = q.2.1 ∧ k2BranchCr plus q.1 = q.2.2) := by
  have hs := exists_k2Branches_raw.choose_spec.choose_spec.choose_spec.choose_spec
  cases plus
  · simpa [k2BranchB, k2BranchCr] using hs.2
  · simpa [k2BranchB, k2BranchCr] using hs.1

/-- Real-analyticity at $a = 0$ of the rescaled $K = 2$ branch functions `k2BranchB plus` and
`k2BranchCr plus`. -/
theorem k2Branch_analyticAt (plus : Bool) :
    AnalyticAt ℝ (k2BranchB plus) 0 ∧ AnalyticAt ℝ (k2BranchCr plus) 0 :=
  ⟨(k2Branch_spec plus).1, (k2Branch_spec plus).2.1⟩

/-- Values at $a = 0$ of `k2BranchB plus` and `k2BranchCr plus` (`1` for `true`, `-1` for
`false`). -/
theorem k2Branch_zero (plus : Bool) :
    k2BranchB plus 0 = (if plus then 1 else -1) ∧
      k2BranchCr plus 0 = (if plus then 1 else -1) :=
  ⟨(k2Branch_spec plus).2.2.1, (k2Branch_spec plus).2.2.2.1⟩

/-- Local uniqueness of `(k2BranchB plus, k2BranchCr plus)` as the solution of
`tildeTildeBK2 = 0` near `(0, ±1, ±1)`. -/
theorem k2Branch_local_unique (plus : Bool) :
    ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0, if plus then (1 : ℝ) else -1, if plus then (1 : ℝ) else -1),
      tildeTildeBK2 q = 0 ↔ k2BranchB plus q.1 = q.2.1 ∧ k2BranchCr plus q.1 = q.2.2 :=
  (k2Branch_spec plus).2.2.2.2.2

/-- Constructed $K = 2$ Wilton ripple profiles in `EvenCircleSobolev 4`. -/
@[expose] def uK2 (plus : Bool) (a : ℝ) : EvenCircleSobolev 4 :=
  a • EvenCircleSobolev.cosMode 4 1 + (a / √2 * k2BranchB plus a) • EvenCircleSobolev.cosMode 4 2 +
    ur 2 (le_refl 2) (a, a / √2 * k2BranchB plus a, -(a / √2) * k2BranchCr plus a)

/-- Definitional unfolding of `uK2`. -/
theorem uK2_def (plus : Bool) (a : ℝ) :
    uK2 plus a =
      a • EvenCircleSobolev.cosMode 4 1 +
        (a / √2 * k2BranchB plus a) • EvenCircleSobolev.cosMode 4 2 +
        ur 2 (le_refl 2) (a, a / √2 * k2BranchB plus a, -(a / √2) * k2BranchCr plus a) := rfl

/-- Constructed $K = 2$ Wilton ripple wave speeds $\frac{4}{5} - \frac{a}{\sqrt{2}}
\tilde{c}_r^{\pm}(a)$. -/
@[expose] def cK2 (plus : Bool) (a : ℝ) : ℝ :=
  (4 / 5 : ℝ) - (a / √2) * k2BranchCr plus a

/-- Definitional unfolding of `cK2`. -/
theorem cK2_def (plus : Bool) (a : ℝ) :
    cK2 plus a = (4 / 5 : ℝ) - (a / √2) * k2BranchCr plus a := rfl

/-- Locally near $a = 0$, `(cK2 plus a, uK2 plus a)` solves `kawaharaOp 2 = 0`, admits a $C^\infty$
real-valued periodic spatial representative, and lifts to `EvenCircleSobolev 6`. -/
theorem k2Branch_solves_kawaharaOp (plus : Bool) :
    ∀ᶠ a : ℝ in 𝓝 (0 : ℝ),
      kawaharaOp 2 (cK2 plus a, uK2 plus a) = 0 ∧
      ContDiff ℝ ∞ (fun x : ℝ ↦
        EvenCircleSobolev.toRealContinuousMap (2 * π) (by norm_num) (uK2 plus a) x) ∧
      (∃ v : EvenCircleSobolev 6, EvenCircleSobolev.inclusion (by norm_num) v = uK2 plus a) := by
  let y₀ : ℝ × ℝ := (if plus then 1 else -1, if plus then 1 else -1)
  have hbridge := (tildeTildeBK2_bridge y₀).2.1
  have hcont_b : ContinuousAt (k2BranchB plus) 0 := (k2Branch_analyticAt plus).1.continuousAt
  have hcont_c : ContinuousAt (k2BranchCr plus) 0 := (k2Branch_analyticAt plus).2.continuousAt
  have hcont_pair : ContinuousAt (fun a : ℝ ↦ (a, (k2BranchB plus a, k2BranchCr plus a))) 0 :=
    continuousAt_id.prodMk (hcont_b.prodMk hcont_c)
  have hzero_pair : ((0 : ℝ), (k2BranchB plus 0, k2BranchCr plus 0)) = (0, y₀) := by
    simp [y₀, (k2Branch_zero plus).1, (k2Branch_zero plus).2]
  have hev_fac : ∀ᶠ a : ℝ in 𝓝 0,
      a ^ 2 • tildeTildeBK2 (a, k2BranchB plus a, k2BranchCr plus a) =
        tildeB 2 (le_refl 2) (rescaleK2 a (k2BranchB plus a, k2BranchCr plus a)) :=
    hcont_pair.tendsto.eventually (hzero_pair ▸ hbridge)
  let p : ℝ → ℝ × ℝ × ℝ := fun a ↦ (a, a / √2 * k2BranchB plus a, -(a / √2) * k2BranchCr plus a)
  have hp_cont : ContinuousAt p 0 :=
    continuousAt_id.prodMk (((continuousAt_id.div_const _).mul hcont_b).prodMk
      (((continuousAt_id.div_const _).neg).mul hcont_c))
  have hp0 : p 0 = (0, 0, 0) := by simp [p]
  have hp_open : ∀ᶠ a : ℝ in 𝓝 0, p a ∈ auxOpen 2 (le_refl 2) :=
    hp_cont.tendsto.eventually (hp0 ▸ auxOpen_mem_nhds 2 (le_refl 2))
  filter_upwards [(k2Branch_spec plus).2.2.2.2.1, hev_fac, hp_open] with a htilde0 hfac hp_mem
  have hres_eq : rescaleK2 a (k2BranchB plus a, k2BranchCr plus a) = p a := by
    simp only [rescaleK2_def, p]; ext <;> ring
  have htildeB0 : tildeB 2 (le_refl 2) (p a) = 0 := by
    rw [← hres_eq, ← hfac, htilde0, smul_zero]
  have hkop : kawaharaOp 2 (cK2 plus a, uK2 plus a) = 0 := by
    have h45 : baseSpeed 2 = 4 / 5 := by rw [baseSpeed_eq]; norm_num
    have hpair := (kawaharaOp_eq_zero_iff_urAux 2 (le_refl 2) hp_mem
      (urAux_mem_auxValOpen 2 (le_refl 2) hp_mem)).mpr ⟨rfl, htildeB0⟩
    simpa [cK2_def, uK2_def, p, h45, sub_eq_add_neg, add_assoc] using hpair
  refine ⟨hkop, contDiff_toRealContinuousMap_of_kawaharaOp_eq_zero 2 hkop, ?_⟩
  obtain ⟨v, hv⟩ := exists_evenCircleSobolev_of_kawaharaOp_eq_zero 2 hkop 1
  exact ⟨EvenCircleSobolev.inclusion (by norm_num) v,
    EvenCircleSobolev.ext_realCoeff fun n ↦ by
      simpa using congrArg (fun x : EvenCircleSobolev 4 ↦ x.realCoeff n) hv⟩

/-- Along both real-analytic $K = 2$ branches, the first cosine Fourier coefficient of
`uK2 plus a` equals `a` and the second cosine Fourier coefficient is nonzero on a punctured
neighborhood of $a = 0$. -/
theorem k2Branch_cosCoeff_ne_zero (plus : Bool) :
    ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ),
      EvenCircleSobolev.cosCoeffCLM 4 1 (uK2 plus a) = a ∧
        EvenCircleSobolev.cosCoeffCLM 4 2 (uK2 plus a) ≠ 0 := by
  have hb_cont : ContinuousAt (k2BranchB plus) 0 := (k2Branch_analyticAt plus).1.continuousAt
  have hb0_ne : k2BranchB plus 0 ≠ 0 := by
    rw [(k2Branch_zero plus).1]
    cases plus <;> norm_num
  have hb_ne : ∀ᶠ a : ℝ in 𝓝 (0 : ℝ), k2BranchB plus a ≠ 0 := hb_cont.eventually_ne hb0_ne
  filter_upwards [self_mem_nhdsWithin, hb_ne.filter_mono nhdsWithin_le_nhds] with a ha0 hba
  have hsqrt : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [uK2_def]
    simp [EvenCircleSobolev.cosCoeffCLM_cosMode, cosCoeffCLM_ur_one 2 (le_refl 2)]
  · have h2 : EvenCircleSobolev.cosCoeffCLM 4 2 (uK2 plus a) = a / √2 * k2BranchB plus a := by
      rw [uK2_def]
      simp [EvenCircleSobolev.cosCoeffCLM_cosMode, cosCoeffCLM_ur_K 2 (le_refl 2)]
    rw [h2]
    exact mul_ne_zero (div_ne_zero ha0 hsqrt) hba

end CaseK2

/-! ### 2. Partial-Jacobian Matrix Comparison for $K = 2$ -/

section JacobianComparisonK2

/-- Candidate $2 \times 2$ matrix with bottom row $(-s, -s)$ for comparison against the exact
$a = 0$ partial Jacobian of `tildeTildeBK2` at $(s, s)$. -/
@[expose] def printedK2JacobianMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / √2
    | 0, 1 => -(1 / √2)
    | 1, 0 => -s
    | 1, 1 => -s

/-- Exact $2 \times 2$ partial Jacobian matrix of `(b, c_r) ↦ tildeTildeBK2 (0, b, c_r)` at
`(s, s)`. -/
@[expose] def trueK2JacobianMatrix (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (fderiv ℝ (fun y : ℝ × ℝ ↦ tildeTildeBK2 (0, y.1, y.2)) (s, s) (1, 0)).1
    | 0, 1 => (fderiv ℝ (fun y : ℝ × ℝ ↦ tildeTildeBK2 (0, y.1, y.2)) (s, s) (0, 1)).1
    | 1, 0 => (fderiv ℝ (fun y : ℝ × ℝ ↦ tildeTildeBK2 (0, y.1, y.2)) (s, s) (1, 0)).2
    | 1, 1 => (fderiv ℝ (fun y : ℝ × ℝ ↦ tildeTildeBK2 (0, y.1, y.2)) (s, s) (0, 1)).2

/-- For both $K = 2$ limit roots `(s, s)` with `s ∈ {1, -1}`, the exact partial Jacobian matrix
`trueK2JacobianMatrix s` has bottom row `(-s / 2, -s / 2)` rather than `(-s, -s)`, so both the
matrices and their determinants differ (`-s / √2 ≠ -s * √2`). -/
theorem trueK2Jacobian_ne_printed {s : ℝ} (hs : s = 1 ∨ s = -1) :
    trueK2JacobianMatrix s ≠ printedK2JacobianMatrix s ∧
      (trueK2JacobianMatrix s).det ≠ (printedK2JacobianMatrix s).det := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hder := (tildeTildeBK2_bridge (s, s)).2.2.2
  have hfd : ∀ d : ℝ × ℝ,
      fderiv ℝ (fun y : ℝ × ℝ ↦ tildeTildeBK2 (0, y.1, y.2)) (s, s) d =
        ((d.1 - d.2) / √2, (-s * d.1 - s * d.2) / 2) := fun d ↦ by
    rw [hder, (hasFDerivAt_limitPK2 (s, s)).fderiv]
    rfl
  refine ⟨fun heq ↦ ?_, fun hdet ↦ ?_⟩
  · have h10 := congrFun (congrFun heq 1) 0
    simp only [trueK2JacobianMatrix, printedK2JacobianMatrix, Matrix.of_apply, hfd (1, 0),
      mul_one, mul_zero, sub_zero] at h10
    have : s = 0 := by linarith
    exact hs_ne this
  · rw [Matrix.det_fin_two, Matrix.det_fin_two] at hdet
    simp only [trueK2JacobianMatrix, printedK2JacobianMatrix, Matrix.of_apply,
      hfd (1, 0), hfd (0, 1)] at hdet
    have hsqrt_ne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hdet_diff : ((1 - 0) / √2) * ((-s * 0 - s * 1) / 2) -
        ((0 - 1) / √2) * ((-s * 1 - s * 0) / 2) -
        ((1 / √2) * (-s) - (-(1 / √2)) * (-s)) = s / √2 := by
      field_simp [hsqrt_ne]; ring
    have hs_zero : s / √2 = 0 := by linarith
    exact hs_ne ((div_eq_zero_iff.mp hs_zero).resolve_right hsqrt_ne)

end JacobianComparisonK2

end Papers.arxiv_2411_13508

end
