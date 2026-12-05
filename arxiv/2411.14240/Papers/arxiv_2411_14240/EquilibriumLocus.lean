module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: E. Martínez, J. Vidarte, and J. L. Zapata,
"Modeling and dynamics near irregular elongated asteroids", arXiv:2411.14240 (v1),
https://arxiv.org/abs/2411.14240. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Algebraic and Analytic Equilibrium Locus of the Non-Homogeneous Straight Segment

This module formalizes the algebraic and analytic relative-equilibrium locus for circular orbits
around a non-homogeneous straight segment with linear mass density (`arXiv:2411.14240v1`,
Section 4). In auxiliary elliptic-hyperbolic coordinates $(s, d) = (r_1 + r_2, r_1 - r_2)$ with
$s > 2$ and $d \in (-2, 2)$, equilibria of the axially reduced Hamiltonian system with conserved
polar angular momentum $P_\theta = c$ correspond to common roots of the pair $(F_1, F_2)$.

## Main declarations

- **Equilibrium functions and unperturbed circular branch**:
  - `reducedEqF1`, `reducedEqF2`, `reducedEqPair`: the reduced
    equilibrium functions $F_1(A, c, s, d)$ and $F_2(A, s, d)$ and their bundled map on
    $\mathbb{R} \times (\mathbb{R} \times \mathbb{R})$.
  - `unperturbedSum`, `two_lt_unperturbedSum`, `unperturbedSum_sq_eq`,
    `reducedEqPair_unperturbed`: the homogeneous-segment root
    $s_0(c) = (c^2 + \sqrt{c^4 + 16}) / 2 > 2$ at $A = 0, d = 0$.
- **Implicit-function continuation for small $A$**:
  - `contDiffAt_reducedEqPair`, `fderiv_reducedEqPair_comp_inr_apply`,
    `isInvertible_fderiv_reducedEqPair_comp_inr`: smoothness and invertibility of the
    partial Jacobian of $(F_1, F_2)$ with respect to $(s, d)$ at $(0, (s_0(c), 0))$ for $c \neq 0$.
  - `perturbedCircularSum`, `perturbedCircularDiff`: smooth local continuation
    $(s(A), d(A))$ obtained from the implicit function theorem, together with
    `eventually_reducedEq_perturbedCircular`,
    `eventually_reducedEq_iff_perturbedCircular`,
    `deriv_perturbedCircularSum_zero`, `isBigO_perturbedCircularSum_sub`,
    `isBigO_perturbedCircularDiff_sub`, and
    `eventually_perturbedCircular_admissible`.
- **Global quadratic roots, asymptotic limits, and strict analytic bounds**:
  - `circularDiffRadicand`, `circularDiffPlus`, `circularDiffMinus`,
    `circularDiffRadicand_pos`, `reducedEqF2_eq_zero_iff`: quadratic solution
    branches $d_\pm(s; A)$ of $F_2(A, s, d) = 0$.
  - `tendsto_circularDiffMinus_nhdsGT_two`,
    `tendsto_circularDiffMinus_atTop`,
    `tendsto_circularDiffPlus_nhdsGT_two`,
    `tendsto_circularDiffPlus_atTop`: all four endpoint limits as $s \to 2^+$ and
    $s \to +\infty$.
  - `circularDiffMinus_lt_neg_two`, `circularDiffPlus_mem_Ioo`,
    `existsUnique_mem_Icc_reducedEqF2_eq_zero`: unconditional analytic proofs that
    $d_-(s; A) < -2$ and $0 < d_+(s; A) < 2$ for all $A \in (0, 1/3]$ and $s > 2$, establishing a
    unique root of $F_2$ in $[-2, 2]$.
- **Angular momentum magnitude and Taylor shift slope**:
  - `circularAngMomMag`, `circularAngMomMag_pos`,
    `reducedEqF1_eq_zero_iff_abs_eq`, `reducedEqF1_paperAngMom_lt_zero`,
    `reducedEqF1_paperAngMom_ne_zero`: exact angular momentum magnitude solving $F_1 = 0$
    and concrete counterexample to the factor-$1/2$ display in the preprint.
  - `circularShiftSlope`, `deriv_perturbedCircularDiff_zero`,
    `bijective_circularShiftParam`, `circularShiftSlope_pos`,
    `tendsto_circularShiftSlope_atTop`, `strictAntiOn_circularShiftSlope`:
    first-order orbital shift $d'(0)$ as a positive, strictly decreasing function of
    $x = \sqrt{c^4 + 16} + c^2 \in (4, +\infty)$ vanishing at $+\infty$.

## Source correspondence

- Reduced equilibrium system (Section 4, eq. (16)) and unperturbed equilibrium
  (lines 338–350): `reducedEqF1`, `reducedEqF2`, `reducedEqPair`,
  `unperturbedSum`, `reducedEqPair_unperturbed`.
- Small-$A$ continuation theorem and Jacobian (lines 352–361):
  `fderiv_reducedEqPair_comp_inr_apply`,
  `isInvertible_fderiv_reducedEqPair_comp_inr`, `perturbedCircularSum`,
  `perturbedCircularDiff`, `eventually_reducedEq_perturbedCircular`,
  `eventually_reducedEq_iff_perturbedCircular`, `isBigO_perturbedCircularSum_sub`,
  `isBigO_perturbedCircularDiff_sub`.
- Quadratic root branches (Section 4, eq. (17)) and asymptotic/bound analysis (lines 373–384):
  `circularDiffRadicand`, `circularDiffPlus`, `circularDiffMinus`,
  `reducedEqF2_eq_zero_iff`, `tendsto_circularDiffMinus_nhdsGT_two`,
  `tendsto_circularDiffMinus_atTop`, `tendsto_circularDiffPlus_nhdsGT_two`,
  `tendsto_circularDiffPlus_atTop`, `circularDiffMinus_lt_neg_two`,
  `circularDiffPlus_mem_Ioo`, `existsUnique_mem_Icc_reducedEqF2_eq_zero`,
  `circularAngMomMag`, `reducedEqF1_eq_zero_iff_abs_eq`.
- Leftward orbital shift (Remark 2, eq. (19), lines 414–421):
  `circularShiftSlope`, `deriv_perturbedCircularDiff_zero`,
  `bijective_circularShiftParam`, `circularShiftSlope_pos`,
  `tendsto_circularShiftSlope_atTop`, `strictAntiOn_circularShiftSlope`.

## Formalization notes

- **Angular momentum prefactor (`arXiv:2411.14240v1`, Section 4, line 380)**: solving
  $F_1 = (d^2 - 4)^2 (s^2 - 4) (3 A d + s) + 16 c^2 (d^2 - s^2) = 0$ (eq. (16)) for $|c|$
  requires dividing
  by $\sqrt{16} = 4$, giving prefactor $(4 - d^2) / 4$ (`circularAngMomMag` and
  `reducedEqF1_eq_zero_iff_abs_eq`), whereas the unnumbered display on line 380 writes
  $(4 - d^{*2}) / 2$ (double the root). `reducedEqF1_paperAngMom_lt_zero` and
  `reducedEqF1_paperAngMom_ne_zero` verify at $A = 1/4, s = 10, d = d_+(10; 1/4)$ that
  the factor-$1/2$ expression gives $F_1 < 0$.
- **Analytic upgrade of numerical root bounds (`arXiv:2411.14240v1`, Section 4, line 383)**: where
  the preprint cites numerical plots for $d_-(s; A) \in (-\infty, -2)$ and $d_+(s; A) \in (0, 2)$,
  `circularDiffMinus_lt_neg_two` and `circularDiffPlus_mem_Ioo` establish both
  strict inclusions analytically for all $A \in (0, 1/3]$ and $s > 2$.
-/

public section

open Filter Set
open scoped Asymptotics ContDiff Topology

namespace Papers.arxiv_2411_14240

/-! ### Part 1: Equilibrium functions and unperturbed circular root -/

/-- First reduced equilibrium polynomial
$F_1(A, c, s, d) = (d^2 - 4)^2 (s^2 - 4) (3 A d + s) + 16 c^2 (d^2 - s^2)$ associated with radial
force balance at polar angular momentum $c$. -/
def reducedEqF1 (A c s d : ℝ) : ℝ :=
  (d ^ 2 - 4) ^ 2 * (s ^ 2 - 4) * (3 * A * d + s) + 16 * c ^ 2 * (d ^ 2 - s ^ 2)

theorem reducedEqF1_def (A c s d : ℝ) :
    reducedEqF1 A c s d =
      (d ^ 2 - 4) ^ 2 * (s ^ 2 - 4) * (3 * A * d + s) + 16 * c ^ 2 * (d ^ 2 - s ^ 2) := by
  rfl

/-- Second reduced equilibrium function
$F_2(A, s, d) = 3 A s + d + \frac{3}{4} A (d^2 - s^2) \ln\left(\frac{s + 2}{s - 2}\right)$
associated with axial force balance along the segment. -/
noncomputable def reducedEqF2 (A s d : ℝ) : ℝ :=
  3 * A * s + d + (3 / 4) * A * (d ^ 2 - s ^ 2) * Real.log ((s + 2) / (s - 2))

theorem reducedEqF2_def (A s d : ℝ) :
    reducedEqF2 A s d =
      3 * A * s + d + (3 / 4) * A * (d ^ 2 - s ^ 2) * Real.log ((s + 2) / (s - 2)) := by
  rfl

@[simp]
theorem reducedEqF2_zero_left (s d : ℝ) : reducedEqF2 0 s d = d := by
  simp [reducedEqF2]

/-- Bundled reduced equilibrium map $p = (A, (s, d)) \mapsto (F_1(A, c, s, d), F_2(A, s, d))$
at fixed angular momentum parameter $c$. -/
noncomputable def reducedEqPair (c : ℝ) (p : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  (reducedEqF1 p.1 c p.2.1 p.2.2, reducedEqF2 p.1 p.2.1 p.2.2)

theorem reducedEqPair_def (c : ℝ) (p : ℝ × (ℝ × ℝ)) :
    reducedEqPair c p = (reducedEqF1 p.1 c p.2.1 p.2.2, reducedEqF2 p.1 p.2.1 p.2.2) := by
  rfl

@[simp]
theorem fst_reducedEqPair (c : ℝ) (p : ℝ × (ℝ × ℝ)) :
    (reducedEqPair c p).1 = reducedEqF1 p.1 c p.2.1 p.2.2 := by
  rfl

@[simp]
theorem snd_reducedEqPair (c : ℝ) (p : ℝ × (ℝ × ℝ)) :
    (reducedEqPair c p).2 = reducedEqF2 p.1 p.2.1 p.2.2 := by
  rfl

/-- Unperturbed sum coordinate $s_0(c) = (c^2 + \sqrt{c^4 + 16}) / 2$ of the equatorial circular
orbit around a homogeneous straight segment ($A = 0$). -/
noncomputable def unperturbedSum (c : ℝ) : ℝ :=
  (c ^ 2 + √(c ^ 4 + 16)) / 2

theorem unperturbedSum_def (c : ℝ) : unperturbedSum c = (c ^ 2 + √(c ^ 4 + 16)) / 2 := by
  rfl

@[simp]
theorem unperturbedSum_zero : unperturbedSum 0 = 2 := by
  rw [unperturbedSum_def]
  have h16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h16]

@[simp]
theorem unperturbedSum_neg (c : ℝ) : unperturbedSum (-c) = unperturbedSum c := by
  have h4 : (-c) ^ 4 = c ^ 4 := by ring
  simp [unperturbedSum_def, h4]

/-- For every real angular momentum $c$, the unperturbed sum coordinate satisfies
$2 \le s_0(c)$. -/
theorem two_le_unperturbedSum (c : ℝ) : 2 ≤ unperturbedSum c := by
  rw [unperturbedSum_def]
  have hc4 : 0 ≤ c ^ 4 := by positivity
  have h4 : (4 : ℝ) ≤ √(c ^ 4 + 16) := by
    rw [show (4 : ℝ) = √16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith [sq_nonneg c]

/-- For every nonzero angular momentum $c \neq 0$, the unperturbed sum coordinate satisfies
$2 < s_0(c)$, placing the circular orbit strictly outside the segment. -/
theorem two_lt_unperturbedSum {c : ℝ} (hc : c ≠ 0) : 2 < unperturbedSum c := by
  rw [unperturbedSum_def]
  have hc4 : 0 ≤ c ^ 4 := by positivity
  have h4 : (4 : ℝ) ≤ √(c ^ 4 + 16) := by
    rw [show (4 : ℝ) = √16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith [sq_pos_of_ne_zero hc]

/-- Quadratic relation $s_0(c)^2 = c^2 s_0(c) + 4$ characterizing the homogeneous-segment
equilibrium sum coordinate. -/
theorem unperturbedSum_sq_eq (c : ℝ) :
    unperturbedSum c ^ 2 = c ^ 2 * unperturbedSum c + 4 := by
  rw [unperturbedSum_def]
  have hsq : √(c ^ 4 + 16) ^ 2 = c ^ 4 + 16 := Real.sq_sqrt (by positivity)
  linear_combination (1 / 4 : ℝ) * hsq

@[simp]
theorem reducedEqF1_zero_unperturbedSum (c : ℝ) :
    reducedEqF1 0 c (unperturbedSum c) 0 = 0 := by
  rw [reducedEqF1_def]
  linear_combination 16 * unperturbedSum c * unperturbedSum_sq_eq c

/-- At $A = 0$ and $(s, d) = (s_0(c), 0)$, both reduced equilibrium equations vanish. -/
@[simp]
theorem reducedEqPair_unperturbed (c : ℝ) :
    reducedEqPair c (0, (unperturbedSum c, 0)) = (0, 0) := by
  ext <;> simp

/-! ### Part 2: Smoothness, Jacobian, and Implicit Function Theorem continuation -/

/-- First-order orbital shift coefficient
$m(x) = \frac{3 x}{16}\left(x \ln\left(\frac{x + 4}{x - 4}\right) - 8\right)$ governing the linear
response $d'(0)$ of $d(A)$ at $A = 0$ in terms of $x = \sqrt{c^4 + 16} + c^2 > 4$. -/
noncomputable def circularShiftSlope (x : ℝ) : ℝ :=
  (3 * x / 16) * (x * Real.log ((x + 4) / (x - 4)) - 8)

theorem circularShiftSlope_def (x : ℝ) :
    circularShiftSlope x = (3 * x / 16) * (x * Real.log ((x + 4) / (x - 4)) - 8) := by
  rfl

/-- At any nonzero angular momentum $c \neq 0$, the bundled equilibrium map `reducedEqPair c` is
$C^\infty$ at the unperturbed equilibrium $(0, (s_0(c), 0))$. -/
theorem contDiffAt_reducedEqPair {c : ℝ} (hc : c ≠ 0) :
    ContDiffAt ℝ ∞ (reducedEqPair c) (0, (unperturbedSum c, 0)) := by
  have hs0 : 2 < unperturbedSum c := two_lt_unperturbedSum hc
  have hsub_ne : unperturbedSum c - 2 ≠ 0 := by linarith
  have hdiv_ne : (unperturbedSum c + 2) / (unperturbedSum c - 2) ≠ 0 :=
    div_ne_zero (by linarith) hsub_ne
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1) (0, (unperturbedSum c, 0)) :=
    contDiffAt_fst.comp _ contDiffAt_snd
  have hd : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) (0, (unperturbedSum c, 0)) :=
    contDiffAt_snd.comp _ contDiffAt_snd
  have hA : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.1) (0, (unperturbedSum c, 0)) :=
    contDiffAt_fst
  have hquot : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ (p.2.1 + 2) / (p.2.1 - 2))
      (0, (unperturbedSum c, 0)) :=
    (hs.add contDiffAt_const).div (hs.sub contDiffAt_const) hsub_ne
  have hlog : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ Real.log ((p.2.1 + 2) / (p.2.1 - 2)))
      (0, (unperturbedSum c, 0)) :=
    hquot.log hdiv_ne
  have hf1 : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ reducedEqF1 p.1 c p.2.1 p.2.2)
      (0, (unperturbedSum c, 0)) := by
    simp only [reducedEqF1_def]
    fun_prop
  have hf2 : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ reducedEqF2 p.1 p.2.1 p.2.2)
      (0, (unperturbedSum c, 0)) := by
    simp only [reducedEqF2_def]
    exact (((contDiffAt_const.mul hA).mul hs).add hd).add
      (((contDiffAt_const.mul hA).mul ((hd.pow 2).sub (hs.pow 2))).mul hlog)
  exact hf1.prodMk hf2

private noncomputable def unperturbedJacobianF1Coeff (c : ℝ) : ℝ :=
  8 * (c ^ 4 + √(c ^ 4 + 16) * c ^ 2 + 16)

private lemma unperturbedJacobianF1Coeff_pos (c : ℝ) : 0 < unperturbedJacobianF1Coeff c := by
  unfold unperturbedJacobianF1Coeff
  positivity

private noncomputable def reducedEqPairFDerivCLM (c : ℝ) : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) :=
  let L_A : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let L_sd : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let L_s : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L_sd
  let L_d : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L_sd
  (unperturbedJacobianF1Coeff c • L_s).prod
    (L_d - circularShiftSlope (√(c ^ 4 + 16) + c ^ 2) • L_A)

private lemma hasFDerivAt_reducedEqPair {c : ℝ} (hc : c ≠ 0) :
    HasFDerivAt (reducedEqPair c) (reducedEqPairFDerivCLM c) (0, (unperturbedSum c, 0)) := by
  set s0 := unperturbedSum c
  set u0 : ℝ × (ℝ × ℝ) := (0, (s0, 0))
  have hs0 : 2 < s0 := two_lt_unperturbedSum hc
  have hsub_ne : s0 - 2 ≠ 0 := by linarith
  have hdiv_ne : (s0 + 2) / (s0 - 2) ≠ 0 := div_ne_zero (by linarith) hsub_ne
  let L_A : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let L_sd : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  let L_s : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp L_sd
  let L_d : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp L_sd
  have hdA : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) ↦ p.1) L_A u0 := hasFDerivAt_fst
  have hds : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1) L_s u0 :=
    hasFDerivAt_fst.comp u0 hasFDerivAt_snd
  have hdd : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) L_d u0 :=
    hasFDerivAt_snd.comp u0 hasFDerivAt_snd
  have hdf1_raw :=
    ((((hdd.pow 2).sub (hasFDerivAt_const (4 : ℝ) u0)).pow 2).mul
      ((hds.pow 2).sub (hasFDerivAt_const (4 : ℝ) u0))).mul
        (((hdA.const_mul (3 : ℝ)).mul hdd).add hds) |>.add
      (((hdd.pow 2).sub (hds.pow 2)).const_mul (16 * c ^ 2))
  have hdf1 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) ↦ reducedEqF1 p.1 c p.2.1 p.2.2)
      (unperturbedJacobianF1Coeff c • L_s) u0 := by
    refine hdf1_raw.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨δA, δs, δd⟩ ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.mul_apply, Pi.sub_apply,
      Pi.add_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      u0, L_A, L_s, L_d, L_sd, unperturbedJacobianF1Coeff]
    have hsq : s0 ^ 2 = c ^ 2 * s0 + 4 := unperturbedSum_sq_eq c
    have hs0_def : s0 = (c ^ 2 + √(c ^ 4 + 16)) / 2 := rfl
    linear_combination (48 * δs) * hsq + (16 * c ^ 2 * δs) * hs0_def
  let auxG : (ℝ × (ℝ × ℝ)) → ℝ := fun p ↦
    3 * p.2.1 + (3 / 4) * (p.2.2 ^ 2 - p.2.1 ^ 2) * Real.log ((p.2.1 + 2) / (p.2.1 - 2))
  have hauxG_cd : ContDiffAt ℝ ∞ auxG u0 := by
    have hs_cd : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.1) u0 :=
      contDiffAt_fst.comp _ contDiffAt_snd
    have hd_cd : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2) u0 :=
      contDiffAt_snd.comp _ contDiffAt_snd
    have hlog_cd : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × ℝ) ↦ Real.log ((p.2.1 + 2) / (p.2.1 - 2)))
        u0 :=
      ((hs_cd.add contDiffAt_const).div (hs_cd.sub contDiffAt_const) hsub_ne).log hdiv_ne
    exact (contDiffAt_const.mul hs_cd).add
      ((contDiffAt_const.mul ((hd_cd.pow 2).sub (hs_cd.pow 2))).mul hlog_cd)
  have hauxG_df : HasFDerivAt auxG (fderiv ℝ auxG u0) u0 :=
    (hauxG_cd.differentiableAt (by simp)).hasFDerivAt
  have hdf2_mul : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) ↦ p.2.2 + p.1 * auxG p)
      (L_d - circularShiftSlope (√(c ^ 4 + 16) + c ^ 2) • L_A) u0 := by
    refine (hdd.add (hdA.mul hauxG_df)).congr_fderiv ?_
    have hx_eq : √(c ^ 4 + 16) + c ^ 2 = 2 * s0 := by
      simp only [s0, unperturbedSum_def]
      ring
    have hquot_eq : (s0 + 2) / (s0 - 2) = (2 * s0 + 4) / (2 * s0 - 4) := by
      rw [div_eq_div_iff hsub_ne (by linarith)]
      ring
    refine ContinuousLinearMap.ext fun ⟨δA, δs, δd⟩ ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      u0, auxG, hx_eq, hquot_eq, circularShiftSlope_def, L_A, L_d, L_sd]
    ring
  have hdf2 : HasFDerivAt (fun p : ℝ × (ℝ × ℝ) ↦ reducedEqF2 p.1 p.2.1 p.2.2)
      (L_d - circularShiftSlope (√(c ^ 4 + 16) + c ^ 2) • L_A) u0 := by
    refine hdf2_mul.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
    simp only [reducedEqF2_def, auxG]
    ring
  exact hdf1.prodMk hdf2

private lemma fderiv_reducedEqPair_eq {c : ℝ} (hc : c ≠ 0) :
    fderiv ℝ (reducedEqPair c) (0, (unperturbedSum c, 0)) = reducedEqPairFDerivCLM c :=
  (hasFDerivAt_reducedEqPair hc).fderiv

/-- Explicit action of the partial Fréchet derivative of `reducedEqPair c` with respect to $(s, d)$
at $(0, (s_0(c), 0))$, matching the diagonal $2 \times 2$ Jacobian matrix
$\mathrm{diag}(8(c^4 + \sqrt{c^4 + 16}\,c^2 + 16),\, 1)$. -/
theorem fderiv_reducedEqPair_comp_inr_apply {c : ℝ} (hc : c ≠ 0) (δs δd : ℝ) :
    (fderiv ℝ (reducedEqPair c) (0, (unperturbedSum c, 0)) ∘L
        ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (δs, δd) =
      (8 * (c ^ 4 + √(c ^ 4 + 16) * c ^ 2 + 16) * δs, δd) := by
  rw [fderiv_reducedEqPair_eq hc]
  simp [reducedEqPairFDerivCLM, unperturbedJacobianF1Coeff]

private noncomputable def unperturbedJacobianInvCLM (c : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((unperturbedJacobianF1Coeff c)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- At any nonzero angular momentum $c \neq 0$, the partial Fréchet derivative of `reducedEqPair c`
with respect to $(s, d)$ at $(0, (s_0(c), 0))$ is invertible as a continuous linear map. -/
theorem isInvertible_fderiv_reducedEqPair_comp_inr {c : ℝ} (hc : c ≠ 0) :
    (fderiv ℝ (reducedEqPair c) (0, (unperturbedSum c, 0)) ∘L
        ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).IsInvertible := by
  have hκ : unperturbedJacobianF1Coeff c ≠ 0 := (unperturbedJacobianF1Coeff_pos c).ne'
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := unperturbedJacobianInvCLM c) ?_ ?_
  · ext <;>
      simp [fderiv_reducedEqPair_eq hc, reducedEqPairFDerivCLM, unperturbedJacobianInvCLM,
        mul_inv_cancel₀ hκ]
  · ext <;>
      simp [fderiv_reducedEqPair_eq hc, reducedEqPairFDerivCLM, unperturbedJacobianInvCLM,
        inv_mul_cancel₀ hκ]

private lemma inverse_fderiv_reducedEqPair_comp_inr {c : ℝ} (hc : c ≠ 0) :
    (fderiv ℝ (reducedEqPair c) (0, (unperturbedSum c, 0)) ∘L
        ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).inverse = unperturbedJacobianInvCLM c := by
  have hκ : unperturbedJacobianF1Coeff c ≠ 0 := (unperturbedJacobianF1Coeff_pos c).ne'
  refine ContinuousLinearMap.inverse_eq ?_ ?_
  · ext <;>
      simp [fderiv_reducedEqPair_eq hc, reducedEqPairFDerivCLM, unperturbedJacobianInvCLM,
        mul_inv_cancel₀ hκ]
  · ext <;>
      simp [fderiv_reducedEqPair_eq hc, reducedEqPairFDerivCLM, unperturbedJacobianInvCLM,
        inv_mul_cancel₀ hκ]

/-- Smooth local continuation $s(A)$ of the circular-orbit sum coordinate near $A = 0$, obtained
via the implicit function theorem for $c \neq 0$ and defaulting to `unperturbedSum c` at $c = 0$. -/
noncomputable def perturbedCircularSum (c A : ℝ) : ℝ :=
  if hc : c ≠ 0 then
    ((contDiffAt_reducedEqPair hc).implicitFunction (by simp)
      (isInvertible_fderiv_reducedEqPair_comp_inr hc) A).1
  else
    unperturbedSum c

theorem perturbedCircularSum_def (c A : ℝ) :
    perturbedCircularSum c A =
      if hc : c ≠ 0 then
        ((contDiffAt_reducedEqPair hc).implicitFunction (by simp)
          (isInvertible_fderiv_reducedEqPair_comp_inr hc) A).1
      else
        unperturbedSum c := by
  rfl

/-- Smooth local continuation $d(A)$ of the circular-orbit difference coordinate near $A = 0$,
obtained via the implicit function theorem for $c \neq 0$ and defaulting to $0$ at $c = 0$. -/
noncomputable def perturbedCircularDiff (c A : ℝ) : ℝ :=
  if hc : c ≠ 0 then
    ((contDiffAt_reducedEqPair hc).implicitFunction (by simp)
      (isInvertible_fderiv_reducedEqPair_comp_inr hc) A).2
  else
    0

theorem perturbedCircularDiff_def (c A : ℝ) :
    perturbedCircularDiff c A =
      if hc : c ≠ 0 then
        ((contDiffAt_reducedEqPair hc).implicitFunction (by simp)
          (isInvertible_fderiv_reducedEqPair_comp_inr hc) A).2
      else
        0 := by
  rfl

private lemma perturbedCircularPair_eq_implicitFunction {c : ℝ} (hc : c ≠ 0) (A : ℝ) :
    (perturbedCircularSum c A, perturbedCircularDiff c A) =
      (contDiffAt_reducedEqPair hc).implicitFunction (by simp)
        (isInvertible_fderiv_reducedEqPair_comp_inr hc) A := by
  simp [perturbedCircularSum_def, perturbedCircularDiff_def, hc]

@[simp]
theorem perturbedCircularSum_zero (c : ℝ) : perturbedCircularSum c 0 = unperturbedSum c := by
  by_cases hc : c ≠ 0
  · have h := (contDiffAt_reducedEqPair hc).implicitFunction_apply_self (by simp)
      (isInvertible_fderiv_reducedEqPair_comp_inr hc)
    simpa [perturbedCircularSum_def, hc] using congr_arg Prod.fst h
  · simp [perturbedCircularSum_def, hc]

@[simp]
theorem perturbedCircularDiff_zero (c : ℝ) : perturbedCircularDiff c 0 = 0 := by
  by_cases hc : c ≠ 0
  · have h := (contDiffAt_reducedEqPair hc).implicitFunction_apply_self (by simp)
      (isInvertible_fderiv_reducedEqPair_comp_inr hc)
    simpa [perturbedCircularDiff_def, hc] using congr_arg Prod.snd h
  · simp [perturbedCircularDiff_def, hc]

/-- For $c \neq 0$, the implicit sum branch $A \mapsto s(A)$ is $C^\infty$ at $A = 0$. -/
theorem contDiffAt_perturbedCircularSum {c : ℝ} (hc : c ≠ 0) :
    ContDiffAt ℝ ∞ (perturbedCircularSum c) 0 := by
  have heq : perturbedCircularSum c = fun A ↦
      ((contDiffAt_reducedEqPair hc).implicitFunction (by simp)
        (isInvertible_fderiv_reducedEqPair_comp_inr hc) A).1 := by
    ext A
    simp [perturbedCircularSum_def, hc]
  rw [heq]
  exact ((contDiffAt_reducedEqPair hc).contDiffAt_implicitFunction (by simp)
    (isInvertible_fderiv_reducedEqPair_comp_inr hc)).fst

/-- For $c \neq 0$, the implicit difference branch $A \mapsto d(A)$ is $C^\infty$ at $A = 0$. -/
theorem contDiffAt_perturbedCircularDiff {c : ℝ} (hc : c ≠ 0) :
    ContDiffAt ℝ ∞ (perturbedCircularDiff c) 0 := by
  have heq : perturbedCircularDiff c = fun A ↦
      ((contDiffAt_reducedEqPair hc).implicitFunction (by simp)
        (isInvertible_fderiv_reducedEqPair_comp_inr hc) A).2 := by
    ext A
    simp [perturbedCircularDiff_def, hc]
  rw [heq]
  exact ((contDiffAt_reducedEqPair hc).contDiffAt_implicitFunction (by simp)
    (isInvertible_fderiv_reducedEqPair_comp_inr hc)).snd

/-- For $c \neq 0$ and all $A$ in a neighborhood of $0$, $(s(A), d(A))$ solves both reduced
equilibrium equations $F_1 = 0$ and $F_2 = 0$. -/
theorem eventually_reducedEq_perturbedCircular {c : ℝ} (hc : c ≠ 0) :
    ∀ᶠ A in 𝓝 0,
      reducedEqF1 A c (perturbedCircularSum c A) (perturbedCircularDiff c A) = 0 ∧
        reducedEqF2 A (perturbedCircularSum c A) (perturbedCircularDiff c A) = 0 := by
  filter_upwards [(contDiffAt_reducedEqPair hc).eventually_apply_implicitFunction (by simp)
    (isInvertible_fderiv_reducedEqPair_comp_inr hc)] with A hA
  rw [← perturbedCircularPair_eq_implicitFunction hc A, reducedEqPair_unperturbed] at hA
  simpa [Prod.ext_iff] using hA

/-- Local uniqueness of the circular-orbit equilibrium branch near $(0, (s_0(c), 0))$ for
$c \neq 0$: nearby points $(A, (s, d))$ satisfy $F_1 = 0$ and $F_2 = 0$ if and only if
$(s, d) = (s(A), d(A))$. -/
theorem eventually_reducedEq_iff_perturbedCircular {c : ℝ} (hc : c ≠ 0) :
    ∀ᶠ p : ℝ × (ℝ × ℝ) in 𝓝 (0, (unperturbedSum c, 0)),
      (reducedEqF1 p.1 c p.2.1 p.2.2 = 0 ∧ reducedEqF2 p.1 p.2.1 p.2.2 = 0) ↔
        p.2 = (perturbedCircularSum c p.1, perturbedCircularDiff c p.1) := by
  filter_upwards [(contDiffAt_reducedEqPair hc).eventually_apply_eq_iff_implicitFunction (by simp)
    (isInvertible_fderiv_reducedEqPair_comp_inr hc)] with p hp
  rw [← perturbedCircularPair_eq_implicitFunction hc p.1, reducedEqPair_unperturbed] at hp
  simpa [Prod.ext_iff, eq_comm] using hp

private lemma hasDerivAt_perturbedCircularPair_zero {c : ℝ} (hc : c ≠ 0) :
    HasDerivAt (perturbedCircularSum c) 0 0 ∧
      HasDerivAt (perturbedCircularDiff c) (circularShiftSlope (√(c ^ 4 + 16) + c ^ 2)) 0 := by
  have hstrict := (contDiffAt_reducedEqPair hc).hasStrictFDerivAt_implicitFunction (by simp)
    (isInvertible_fderiv_reducedEqPair_comp_inr hc)
  have hfderiv : HasFDerivAt
      (fun A ↦ (perturbedCircularSum c A, perturbedCircularDiff c A))
      (-(fderiv ℝ (reducedEqPair c) (0, (unperturbedSum c, 0)) ∘L
          ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).inverse ∘L
        (fderiv ℝ (reducedEqPair c) (0, (unperturbedSum c, 0)) ∘L
          ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))) 0 := by
    simpa [funext (perturbedCircularPair_eq_implicitFunction hc)] using hstrict.hasFDerivAt
  have hval :
      (-(fderiv ℝ (reducedEqPair c) (0, (unperturbedSum c, 0)) ∘L
          ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).inverse ∘L
        (fderiv ℝ (reducedEqPair c) (0, (unperturbedSum c, 0)) ∘L
          ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))) 1 =
        (0, circularShiftSlope (√(c ^ 4 + 16) + c ^ 2)) := by
    rw [inverse_fderiv_reducedEqPair_comp_inr hc, fderiv_reducedEqPair_eq hc]
    ext <;> simp [reducedEqPairFDerivCLM, unperturbedJacobianInvCLM]
  have hderiv := hfderiv.hasDerivAt
  rw [hval] at hderiv
  exact ⟨hderiv.fst, hderiv.snd⟩

/-- For $c \neq 0$, the linear Taylor coefficient $s'(0)$ of the perturbed sum coordinate vanishes,
confirming $s(A) = s_0(c) + \mathcal{O}(A^2)$. -/
theorem deriv_perturbedCircularSum_zero {c : ℝ} (hc : c ≠ 0) :
    deriv (perturbedCircularSum c) 0 = 0 :=
  (hasDerivAt_perturbedCircularPair_zero hc).1.deriv

/-- Second-order Taylor remainder bound for any $C^\infty$ real function at $0$. -/
private lemma isBigO_sub_deriv_of_contDiffAt_zero {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0) :
    (fun A ↦ g A - g 0 - deriv g 0 * A) =O[𝓝 0] (fun A ↦ A ^ 2) := by
  have hg2 : ContDiffAt ℝ (2 : ℕ) g 0 := hg.of_le (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hg2.eventually (by simp))
  set B := Metric.ball (0 : ℝ) r
  have h0B : (0 : ℝ) ∈ B := Metric.mem_ball_self hr
  have hB_nhds : B ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr
  have hcd : ContDiffOn ℝ 2 g B := fun y hy ↦ (hball y hy).contDiffWithinAt
  have ho := (taylor_isLittleO (convex_ball (0 : ℝ) r) h0B hcd).isBigO
  rw [nhdsWithin_eq_nhds.mpr hB_nhds] at ho
  have ho' : (fun A ↦ g A - taylorWithinEval g 2 B 0 A) =O[𝓝 0] (fun A ↦ A ^ 2) := by
    simpa [sub_zero] using ho
  have hiter1 : iteratedDerivWithin 1 g B 0 = deriv g 0 := by
    rw [iteratedDerivWithin_one, derivWithin_of_mem_nhds hB_nhds]
  let c2 : ℝ := (1 / 2) * iteratedDerivWithin 2 g B 0
  have hquad : (fun A ↦ c2 * A ^ 2) =O[𝓝 0] (fun A ↦ A ^ 2) :=
    Asymptotics.isBigO_const_mul_self c2 (fun A ↦ A ^ 2) (𝓝 0)
  refine (ho'.add hquad).congr_left fun A ↦ ?_
  simp only [taylorWithinEval_succ, taylor_within_zero_eval, sub_zero, smul_eq_mul,
    Nat.factorial, Nat.cast_one, hiter1, c2]
  ring

/-- For $c \neq 0$, the perturbed sum coordinate satisfies
$s(A) - s_0(c) = \mathcal{O}(A^2)$ as $A \to 0$. -/
theorem isBigO_perturbedCircularSum_sub {c : ℝ} (hc : c ≠ 0) :
    (fun A ↦ perturbedCircularSum c A - unperturbedSum c) =O[𝓝 0] (fun A ↦ A ^ 2) := by
  have h := isBigO_sub_deriv_of_contDiffAt_zero (contDiffAt_perturbedCircularSum hc)
  simpa [perturbedCircularSum_zero, deriv_perturbedCircularSum_zero hc] using h

/-- For $c \neq 0$, the perturbed difference coordinate satisfies
$d(A) - d'(0) A = \mathcal{O}(A^2)$ as $A \to 0$. -/
theorem isBigO_perturbedCircularDiff_sub {c : ℝ} (hc : c ≠ 0) :
    (fun A ↦ perturbedCircularDiff c A - deriv (perturbedCircularDiff c) 0 * A) =O[𝓝 0]
      (fun A ↦ A ^ 2) := by
  have h := isBigO_sub_deriv_of_contDiffAt_zero (contDiffAt_perturbedCircularDiff hc)
  simpa [perturbedCircularDiff_zero] using h

/-- For $c \neq 0$ and all $A$ sufficiently close to $0$, the perturbed circular branch remains in
the physically admissible non-collision domain $s(A) > 2$ and $d(A) \in (-2, 2)$. -/
theorem eventually_perturbedCircular_admissible {c : ℝ} (hc : c ≠ 0) :
    ∀ᶠ A in 𝓝 0,
      2 < perturbedCircularSum c A ∧ perturbedCircularDiff c A ∈ Ioo (-2) 2 := by
  have hs_cont : ContinuousAt (perturbedCircularSum c) 0 :=
    (contDiffAt_perturbedCircularSum hc).continuousAt
  have hd_cont : ContinuousAt (perturbedCircularDiff c) 0 :=
    (contDiffAt_perturbedCircularDiff hc).continuousAt
  have hs_ev : ∀ᶠ A in 𝓝 0, 2 < perturbedCircularSum c A :=
    hs_cont.eventually (isOpen_Ioi.mem_nhds (by simpa using two_lt_unperturbedSum hc))
  have hd_ev : ∀ᶠ A in 𝓝 0, perturbedCircularDiff c A ∈ Ioo (-2) 2 :=
    hd_cont.eventually (isOpen_Ioo.mem_nhds (by simp))
  exact hs_ev.and hd_ev

/-! ### Integral representations and logarithmic bounds on $(2, +\infty)$ -/

private lemma intervalIntegrable_two_sq_div {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun w : ℝ ↦ 2 * w ^ 2 / (1 - u ^ 2 * w ^ 2)) MeasureTheory.volume 0 1 := by
  refine (ContinuousOn.div (by fun_prop) (by fun_prop) ?_).intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  intro w ⟨hw0, hw1⟩
  have hw_sq : w ^ 2 ≤ 1 := by nlinarith
  nlinarith [hu.1, hu.2]

private lemma log_one_add_div_one_sub_eq_integral {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Real.log ((1 + u) / (1 - u)) = ∫ w in (0 : ℝ)..1, 2 * u / (1 - u ^ 2 * w ^ 2) := by
  rcases hu with ⟨hu0, hu1⟩
  let G : ℝ → ℝ := fun w ↦ Real.log (1 + u * w) - Real.log (1 - u * w)
  have hderiv : ∀ w ∈ uIcc (0 : ℝ) 1, HasDerivAt G (2 * u / (1 - u ^ 2 * w ^ 2)) w := by
    intro w hw
    rw [uIcc_of_le zero_le_one] at hw
    rcases hw with ⟨hw0, hw1⟩
    have hpos1 : 0 < 1 + u * w := by nlinarith
    have hpos2 : 0 < 1 - u * w := by nlinarith
    have h1 : HasDerivAt (fun z : ℝ ↦ 1 + u * z) u w := by
      simpa using ((hasDerivAt_id w).const_mul u).const_add 1
    have h2 : HasDerivAt (fun z : ℝ ↦ 1 - u * z) (-u) w := by
      simpa using ((hasDerivAt_id w).const_mul u).const_sub 1
    refine ((h1.log hpos1.ne').sub (h2.log hpos2.ne')).congr_deriv ?_
    rw [div_sub_div _ _ hpos1.ne' hpos2.ne', div_eq_div_iff (mul_ne_zero hpos1.ne' hpos2.ne')]
    · ring
    · have : 1 - u ^ 2 * w ^ 2 = (1 + u * w) * (1 - u * w) := by ring
      nlinarith
  have hcont : ContinuousOn (fun w : ℝ ↦ 2 * u / (1 - u ^ 2 * w ^ 2)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine continuousOn_const.div (by fun_prop) fun w ⟨hw0, hw1⟩ ↦ ?_
    have hw_sq : w ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hG0 : G 0 = 0 := by simp [G]
  have hG1 : G 1 = Real.log ((1 + u) / (1 - u)) := by
    simp only [G, mul_one]
    rw [← Real.log_div (by linarith) (by linarith)]
  linarith

private lemma log_one_add_div_one_sub_sub_two_mul {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Real.log ((1 + u) / (1 - u)) - 2 * u =
      u ^ 3 * ∫ w in (0 : ℝ)..1, 2 * w ^ 2 / (1 - u ^ 2 * w ^ 2) := by
  rcases hu with ⟨hu0, hu1⟩
  have hden : ∀ w ∈ Icc (0 : ℝ) 1, 1 - u ^ 2 * w ^ 2 ≠ 0 := by
    intro w ⟨hw0, hw1⟩
    have hw_sq : w ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hint1 : IntervalIntegrable (fun w : ℝ ↦ 2 * u / (1 - u ^ 2 * w ^ 2)) MeasureTheory.volume
      0 1 := by
    refine (ContinuousOn.div continuousOn_const (by fun_prop) ?_).intervalIntegrable
    rwa [uIcc_of_le zero_le_one]
  have h2u : ∫ _ in (0 : ℝ)..1, (2 * u : ℝ) = 2 * u := by simp
  rw [log_one_add_div_one_sub_eq_integral ⟨hu0, hu1⟩]
  nth_rw 2 [← h2u]
  rw [← intervalIntegral.integral_sub hint1 intervalIntegrable_const,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w hw ↦ ?_
  rw [uIcc_of_le zero_le_one] at hw
  have hne := hden w hw
  apply mul_right_cancel₀ hne
  rw [sub_mul, div_mul_cancel₀ _ hne, mul_assoc (u ^ 3), div_mul_cancel₀ _ hne]
  ring

private lemma integral_two_sq_div_bounds {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    2 / 3 ≤ (∫ w in (0 : ℝ)..1, 2 * w ^ 2 / (1 - u ^ 2 * w ^ 2)) ∧
      (∫ w in (0 : ℝ)..1, 2 * w ^ 2 / (1 - u ^ 2 * w ^ 2)) ≤ 2 / (3 * (1 - u ^ 2)) := by
  rcases hu with ⟨hu0, hu1⟩
  have hu_sq : 0 < 1 - u ^ 2 := by nlinarith
  have hint_mid := intervalIntegrable_two_sq_div ⟨hu0, hu1⟩
  have hint_lo : IntervalIntegrable (fun w : ℝ ↦ 2 * w ^ 2) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun w : ℝ ↦ 2 * w ^ 2)).intervalIntegrable 0 1
  have hint_hi : IntervalIntegrable (fun w : ℝ ↦ 2 * w ^ 2 / (1 - u ^ 2))
      MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun w : ℝ ↦ 2 * w ^ 2 / (1 - u ^ 2))).intervalIntegrable 0 1
  have hpow : ∫ w in (0 : ℝ)..1, w ^ 2 = 1 / 3 := by
    rw [integral_pow]
    norm_num
  constructor
  · have hle := intervalIntegral.integral_mono_on zero_le_one hint_lo hint_mid fun w ⟨hw0, hw1⟩ ↦ by
      have hw_sq : w ^ 2 ≤ 1 := by nlinarith
      have hden_pos : 0 < 1 - u ^ 2 * w ^ 2 := by nlinarith
      have hden_le : 1 - u ^ 2 * w ^ 2 ≤ 1 := by linarith [show 0 ≤ u ^ 2 * w ^ 2 by positivity]
      rw [le_div_iff₀ hden_pos]
      exact (mul_le_mul_of_nonneg_left hden_le (by positivity)).trans_eq (mul_one _)
    have hval : ∫ w in (0 : ℝ)..1, 2 * w ^ 2 = 2 / 3 := by
      rw [intervalIntegral.integral_const_mul, hpow]
      norm_num
    linarith
  · have hle := intervalIntegral.integral_mono_on zero_le_one hint_mid hint_hi fun w ⟨hw0, hw1⟩ ↦ by
      have hw_sq : w ^ 2 ≤ 1 := by nlinarith
      have hden_ge : 1 - u ^ 2 ≤ 1 - u ^ 2 * w ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left (by positivity) hu_sq hden_ge
    have hval : ∫ w in (0 : ℝ)..1, 2 * w ^ 2 / (1 - u ^ 2) = 2 / (3 * (1 - u ^ 2)) := by
      have hcongr : ∀ w ∈ uIcc (0 : ℝ) 1,
          2 * w ^ 2 / (1 - u ^ 2) = (2 / (1 - u ^ 2)) * w ^ 2 := fun w _ ↦ by ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hpow,
        div_mul_div_comm]
      ring
    linarith

private lemma log_add_two_div_sub_two_pos {s : ℝ} (hs : 2 < s) :
    0 < Real.log ((s + 2) / (s - 2)) := by
  apply Real.log_pos
  rw [one_lt_div (by linarith)]
  linarith

private lemma mul_log_sub_four_bounds {s : ℝ} (hs : 2 < s) :
    16 / (3 * s ^ 2) ≤ s * Real.log ((s + 2) / (s - 2)) - 4 ∧
      s * Real.log ((s + 2) / (s - 2)) - 4 ≤ 16 / (3 * (s ^ 2 - 4)) := by
  set u := 2 / s
  have hs0 : s ≠ 0 := by linarith
  have hu_s : u * s = 2 := div_mul_cancel₀ 2 hs0
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hquot : (s + 2) / (s - 2) = (1 + u) / (1 - u) := by
    rw [div_eq_div_iff (by linarith) (by linarith [hu.2])]
    linear_combination -2 * hu_s
  have hid : s * Real.log ((s + 2) / (s - 2)) - 4 =
      (8 / s ^ 2) * ∫ w in (0 : ℝ)..1, 2 * w ^ 2 / (1 - u ^ 2 * w ^ 2) := by
    have hlog := log_one_add_div_one_sub_sub_two_mul hu
    have h1 : Real.log ((1 + u) / (1 - u)) =
        2 * u + u ^ 3 * ∫ w in (0 : ℝ)..1, 2 * w ^ 2 / (1 - u ^ 2 * w ^ 2) := by linarith
    rw [hquot, h1]
    set I := ∫ w in (0 : ℝ)..1, 2 * w ^ 2 / (1 - u ^ 2 * w ^ 2)
    have hu3 : s * u ^ 3 = 8 / s ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hs0)]
      linear_combination ((u * s) ^ 2 + 2 * (u * s) + 4) * hu_s
    linear_combination 2 * hu_s + I * hu3
  rcases integral_two_sq_div_bounds hu with ⟨hlo, hhi⟩
  rw [hid]
  have hpos : 0 ≤ 8 / s ^ 2 := by positivity
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlo hpos
    have hsimpl : (8 / s ^ 2) * (2 / 3) = 16 / (3 * s ^ 2) := by ring
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hhi hpos
    have hsimpl : (8 / s ^ 2) * (2 / (3 * (1 - u ^ 2))) = 16 / (3 * (s ^ 2 - 4)) := by
      have hs4 : 3 * (s ^ 2 - 4) ≠ 0 := by nlinarith
      have hu4 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
      rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (by norm_num) hu4) hs4]
      have hsq : s ^ 2 * (1 - u ^ 2) = s ^ 2 - 4 := by
        linear_combination -(u * s + 2) * hu_s
      apply mul_right_cancel₀ (pow_ne_zero 2 hs0)
      rw [mul_right_comm, mul_right_comm (8 / s ^ 2), div_mul_cancel₀ _ (pow_ne_zero 2 hs0)]
      linear_combination -48 * hsq
    linarith

private lemma four_lt_mul_log {s : ℝ} (hs : 2 < s) :
    4 < s * Real.log ((s + 2) / (s - 2)) := by
  have h := (mul_log_sub_four_bounds hs).1
  have hpos : 0 < 16 / (3 * s ^ 2) := by positivity
  linarith

private lemma four_mul_sub_sq_sub_four_mul_log_bounds {s : ℝ} (hs : 2 < s) :
    0 < 4 * s - (s ^ 2 - 4) * Real.log ((s + 2) / (s - 2)) ∧
      4 * s - (s ^ 2 - 4) * Real.log ((s + 2) / (s - 2)) < 8 := by
  set u := 2 / s
  have hs0 : s ≠ 0 := by linarith
  have hu_s : u * s = 2 := div_mul_cancel₀ 2 hs0
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  have hquot : (s + 2) / (s - 2) = (1 + u) / (1 - u) := by
    rw [div_eq_div_iff (by linarith) (by linarith [hu.2])]
    linear_combination -2 * hu_s
  have hint_log : IntervalIntegrable (fun w : ℝ ↦ 2 * u / (1 - u ^ 2 * w ^ 2))
      MeasureTheory.volume 0 1 := by
    refine (ContinuousOn.div continuousOn_const (by fun_prop) ?_).intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro w ⟨hw0, hw1⟩
    have hw_sq : w ^ 2 ≤ 1 := by nlinarith
    nlinarith [hu.1, hu.2]
  have hid : 4 * s - (s ^ 2 - 4) * Real.log ((s + 2) / (s - 2)) =
      (16 / s) * ∫ w in (0 : ℝ)..1, (1 - w ^ 2) / (1 - u ^ 2 * w ^ 2) := by
    rw [hquot, log_one_add_div_one_sub_eq_integral hu]
    have h4s : (4 * s : ℝ) = ∫ _ in (0 : ℝ)..1, 4 * s := by simp
    rw [← intervalIntegral.integral_const_mul, h4s,
      ← intervalIntegral.integral_sub intervalIntegrable_const (hint_log.const_mul _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [uIcc_of_le zero_le_one] at hw
    rcases hw with ⟨hw0, hw1⟩
    have hw_sq : w ^ 2 ≤ 1 := by nlinarith
    have hden_ne : 1 - u ^ 2 * w ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    apply mul_right_cancel₀ hden_ne
    apply mul_right_cancel₀ hs0
    rw [sub_mul, mul_assoc (s ^ 2 - 4), div_mul_cancel₀ _ hden_ne,
      mul_assoc (16 / s), div_mul_cancel₀ _ hden_ne, mul_right_comm (16 / s),
      div_mul_cancel₀ _ hs0]
    linear_combination (-4 * w ^ 2 * (u * s + 2) - 2 * s ^ 2 + 8) * hu_s
  have hint_mid : IntervalIntegrable (fun w : ℝ ↦ (1 - w ^ 2) / (1 - u ^ 2 * w ^ 2))
      MeasureTheory.volume 0 1 := by
    refine (ContinuousOn.div (by fun_prop) (by fun_prop) ?_).intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro w ⟨hw0, hw1⟩
    have hw_sq : w ^ 2 ≤ 1 := by nlinarith
    nlinarith [hu.1, hu.2]
  have hint_lo : IntervalIntegrable (fun w : ℝ ↦ 1 - w ^ 2) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun w : ℝ ↦ 1 - w ^ 2)).intervalIntegrable 0 1
  have hlo := intervalIntegral.integral_mono_on zero_le_one hint_lo hint_mid fun w ⟨hw0, hw1⟩ ↦ by
    have hw_sq : w ^ 2 ≤ 1 := by nlinarith
    have hden_pos : 0 < 1 - u ^ 2 * w ^ 2 := by nlinarith [hu.1, hu.2]
    rw [le_div_iff₀ hden_pos]
    have huw_nonneg : 0 ≤ u ^ 2 * w ^ 2 := by positivity
    nlinarith
  have hhi := intervalIntegral.integral_mono_on zero_le_one hint_mid intervalIntegrable_const
    (g := fun _ ↦ (1 : ℝ)) fun w ⟨hw0, hw1⟩ ↦ by
      have hw_sq : w ^ 2 ≤ 1 := by nlinarith
      have hden_pos : 0 < 1 - u ^ 2 * w ^ 2 := by nlinarith [hu.1, hu.2]
      rw [div_le_one hden_pos]
      have hu_sq_le : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      have hmul_le : u ^ 2 * w ^ 2 ≤ 1 * w ^ 2 :=
        mul_le_mul_of_nonneg_right hu_sq_le (sq_nonneg w)
      linarith
  have hval_lo : ∫ w in (0 : ℝ)..1, (1 - w ^ 2) = 2 / 3 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun w : ℝ ↦ w ^ 2)).intervalIntegrable 0 1), integral_pow]
    norm_num
  have hval_hi : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
  rw [hid]
  have h16_pos : 0 < 16 / s := by positivity
  have h16_lt : 16 / s < 8 := by rw [div_lt_iff₀ (by linarith)]; linarith
  constructor
  · have := mul_le_mul_of_nonneg_left (hval_lo ▸ hlo) h16_pos.le
    nlinarith
  · have := mul_le_mul_of_nonneg_left (hval_hi ▸ hhi) h16_pos.le
    linarith

/-! ### Part 3: Quadratic roots $d_\pm(s; A)$, asymptotic limits, and strict analytic bounds -/

/-- Discriminant radicand
$(3 A s \ln\left(\frac{s + 2}{s - 2}\right) - 6 A)^2 + 4 - 36 A^2$ of the quadratic equation
$F_2(A, s, d) = 0$ in $d$. -/
noncomputable def circularDiffRadicand (A s : ℝ) : ℝ :=
  (3 * A * s * Real.log ((s + 2) / (s - 2)) - 6 * A) ^ 2 + 4 - 36 * A ^ 2

theorem circularDiffRadicand_def (A s : ℝ) :
    circularDiffRadicand A s =
      (3 * A * s * Real.log ((s + 2) / (s - 2)) - 6 * A) ^ 2 + 4 - 36 * A ^ 2 := by
  rfl

/-- Upper quadratic root branch
$d_+(s; A) = \frac{-2 + \sqrt{\Delta(A, s)}}{3 A \ln((s + 2) / (s - 2))}$ of $F_2(A, s, d) = 0$. -/
noncomputable def circularDiffPlus (A s : ℝ) : ℝ :=
  (-2 + √(circularDiffRadicand A s)) / (3 * A * Real.log ((s + 2) / (s - 2)))

theorem circularDiffPlus_def (A s : ℝ) :
    circularDiffPlus A s =
      (-2 + √(circularDiffRadicand A s)) / (3 * A * Real.log ((s + 2) / (s - 2))) := by
  rfl

/-- Lower quadratic root branch
$d_-(s; A) = \frac{-2 - \sqrt{\Delta(A, s)}}{3 A \ln((s + 2) / (s - 2))}$ of $F_2(A, s, d) = 0$. -/
noncomputable def circularDiffMinus (A s : ℝ) : ℝ :=
  (-2 - √(circularDiffRadicand A s)) / (3 * A * Real.log ((s + 2) / (s - 2)))

theorem circularDiffMinus_def (A s : ℝ) :
    circularDiffMinus A s =
      (-2 - √(circularDiffRadicand A s)) / (3 * A * Real.log ((s + 2) / (s - 2))) := by
  rfl

private lemma circularDiffRadicand_eq_four_add (A s : ℝ) :
    circularDiffRadicand A s =
      4 + 9 * A ^ 2 * (s * Real.log ((s + 2) / (s - 2))) *
        (s * Real.log ((s + 2) / (s - 2)) - 4) := by
  rw [circularDiffRadicand_def]
  ring

/-- Whenever $|A| < 1/3$, the quadratic radicand `circularDiffRadicand A s` is strictly positive
for every $s \in \mathbb{R}$. -/
theorem circularDiffRadicand_pos {A : ℝ} (hA : |A| < 1 / 3) (s : ℝ) :
    0 < circularDiffRadicand A s := by
  rw [circularDiffRadicand_def]
  rw [abs_lt] at hA
  have hA2 : A ^ 2 < 1 / 9 := by nlinarith [hA.1, hA.2]
  have hsq : 0 ≤ (3 * A * s * Real.log ((s + 2) / (s - 2)) - 6 * A) ^ 2 := sq_nonneg _
  linarith

/-- For every $s > 2$ and every $A \in \mathbb{R}$, the quadratic radicand satisfies
$4 \le \mathrm{circularDiffRadicand}(A, s)$. -/
theorem four_le_circularDiffRadicand (A : ℝ) {s : ℝ} (hs : 2 < s) :
    4 ≤ circularDiffRadicand A s := by
  rw [circularDiffRadicand_eq_four_add]
  have h4 := four_lt_mul_log hs
  have h1 : 0 ≤ s * Real.log ((s + 2) / (s - 2)) := by linarith
  have h2 : 0 ≤ s * Real.log ((s + 2) / (s - 2)) - 4 := by linarith
  have h3 : 0 ≤ 9 * A ^ 2 := by positivity
  have hprod : 0 ≤ 9 * A ^ 2 * (s * Real.log ((s + 2) / (s - 2))) *
      (s * Real.log ((s + 2) / (s - 2)) - 4) :=
    mul_nonneg (mul_nonneg h3 h1) h2
  linarith

private lemma reducedEqF2_factorization {A s : ℝ} (hs : 2 < s) (hA : A ≠ 0) (d : ℝ) :
    4 * reducedEqF2 A s d =
      3 * A * Real.log ((s + 2) / (s - 2)) *
        (d - circularDiffPlus A s) * (d - circularDiffMinus A s) := by
  set L := Real.log ((s + 2) / (s - 2))
  have hL : 0 < L := log_add_two_div_sub_two_pos hs
  have ha : 3 * A * L ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hA) hL.ne'
  have hR0 : 0 ≤ circularDiffRadicand A s :=
    (by norm_num : (0 : ℝ) ≤ 4).trans (four_le_circularDiffRadicand A hs)
  have hRsq : √(circularDiffRadicand A s) ^ 2 = circularDiffRadicand A s := Real.sq_sqrt hR0
  rw [reducedEqF2_def, circularDiffPlus_def, circularDiffMinus_def]
  change 4 * (3 * A * s + d + 3 / 4 * A * (d ^ 2 - s ^ 2) * L) =
    3 * A * L * (d - (-2 + √(circularDiffRadicand A s)) / (3 * A * L)) *
      (d - (-2 - √(circularDiffRadicand A s)) / (3 * A * L))
  apply mul_left_cancel₀ ha
  have hprod :
      3 * A * L * (3 * A * L * (d - (-2 + √(circularDiffRadicand A s)) / (3 * A * L)) *
        (d - (-2 - √(circularDiffRadicand A s)) / (3 * A * L))) =
      (3 * A * L * d + 2) ^ 2 - √(circularDiffRadicand A s) ^ 2 := by
    field_simp [ha]
    ring
  rw [hprod, hRsq, circularDiffRadicand_def]
  change 3 * A * L * (4 * (3 * A * s + d + 3 / 4 * A * (d ^ 2 - s ^ 2) * L)) =
    (3 * A * L * d + 2) ^ 2 - ((3 * A * s * L - 6 * A) ^ 2 + 4 - 36 * A ^ 2)
  ring

/-- For $s > 2$ and $A \neq 0$, the axial equilibrium equation $F_2(A, s, d) = 0$ holds if and only
if $d$ equals one of the two quadratic roots $d_+(s; A)$ or $d_-(s; A)$. -/
theorem reducedEqF2_eq_zero_iff {A s d : ℝ} (hs : 2 < s) (hA : A ≠ 0) :
    reducedEqF2 A s d = 0 ↔ d = circularDiffPlus A s ∨ d = circularDiffMinus A s := by
  have hL : 0 < Real.log ((s + 2) / (s - 2)) := log_add_two_div_sub_two_pos hs
  have ha : 3 * A * Real.log ((s + 2) / (s - 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hA) hL.ne'
  have hfac := reducedEqF2_factorization hs hA d
  constructor
  · intro h0
    rw [h0, mul_zero, eq_comm, mul_assoc, mul_eq_zero, or_iff_right ha, mul_eq_zero] at hfac
    rcases hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  · rintro (rfl | rfl) <;> linarith [hfac]

private lemma tendsto_log_add_two_div_sub_two_nhdsGT_two :
    Tendsto (fun s : ℝ ↦ Real.log ((s + 2) / (s - 2))) (𝓝[>] 2) atTop := by
  have hsub : Tendsto (fun s : ℝ ↦ s - 2) (𝓝[>] 2) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun s (hs : 2 < s) ↦ ?_⟩
    · have h : Tendsto (fun s : ℝ ↦ s - 2) (𝓝 2) (𝓝 (2 - 2)) :=
        (continuous_id.tendsto 2).sub_const 2
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · exact sub_pos.mpr hs
  have hlog : Tendsto (fun s : ℝ ↦ Real.log 4 - Real.log (s - 2)) (𝓝[>] 2) atTop := by
    have hneg : Tendsto (fun s : ℝ ↦ -Real.log (s - 2)) (𝓝[>] 2) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atTop hneg
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [self_mem_nhdsWithin] with s (hs : 2 < s)
  rw [Real.log_div (by linarith) (by linarith)]
  have hle : Real.log 4 ≤ Real.log (s + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  linarith

private lemma tendsto_radicand_div_nhdsGT_two {A : ℝ} (hA : 0 < A) :
    Tendsto (fun s : ℝ ↦ √(circularDiffRadicand A s) / (3 * A * Real.log ((s + 2) / (s - 2))))
      (𝓝[>] 2) (𝓝 2) := by
  set L : ℝ → ℝ := fun s ↦ Real.log ((s + 2) / (s - 2))
  have hL_top : Tendsto L (𝓝[>] 2) atTop := tendsto_log_add_two_div_sub_two_nhdsGT_two
  have hL_inv : Tendsto (fun s ↦ (L s)⁻¹) (𝓝[>] 2) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hL_top
  have h3AL_inv : Tendsto (fun s ↦ (3 * A * L s)⁻¹) (𝓝[>] 2) (𝓝 0) := by
    have h := hL_inv.const_mul (3 * A)⁻¹
    rw [mul_zero] at h
    exact h.congr fun s ↦ by rw [← mul_inv]
  have hinner : Tendsto (fun s ↦ (s - 2 * (L s)⁻¹) ^ 2 + (4 - 36 * A ^ 2) * ((3 * A * L s)⁻¹) ^ 2)
      (𝓝[>] 2) (𝓝 4) := by
    have hs : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 2) (𝓝 2) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun s ↦ (s - 2 * (L s)⁻¹) ^ 2) (𝓝[>] 2) (𝓝 4) := by
      have hp := (hs.sub (hL_inv.const_mul 2)).pow 2
      rwa [show (2 - 2 * (0 : ℝ)) ^ 2 = 4 by norm_num] at hp
    have h2 : Tendsto (fun s ↦ (4 - 36 * A ^ 2) * ((3 * A * L s)⁻¹) ^ 2) (𝓝[>] 2) (𝓝 0) := by
      simpa using (h3AL_inv.pow 2).const_mul (4 - 36 * A ^ 2)
    have hsum := h1.add h2
    rwa [add_zero] at hsum
  have hsqrt : Tendsto
      (fun s ↦ √((s - 2 * (L s)⁻¹) ^ 2 + (4 - 36 * A ^ 2) * ((3 * A * L s)⁻¹) ^ 2))
      (𝓝[>] 2) (𝓝 2) := by
    have hc := (Real.continuous_sqrt.tendsto 4).comp hinner
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4] at hc
    exact hc
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 2 < s)
  have hL_pos : 0 < L s := log_add_two_div_sub_two_pos hs
  have hden_pos : 0 < 3 * A * L s := by positivity
  have hrad_nonneg : 0 ≤ circularDiffRadicand A s :=
    by linarith [four_le_circularDiffRadicand A hs]
  have hquot_eq :
      (s - 2 * (L s)⁻¹) ^ 2 + (4 - 36 * A ^ 2) * ((3 * A * L s)⁻¹) ^ 2 =
        circularDiffRadicand A s / (3 * A * L s) ^ 2 := by
    rw [circularDiffRadicand_def]
    change (s - 2 * (L s)⁻¹) ^ 2 + (4 - 36 * A ^ 2) * ((3 * A * L s)⁻¹) ^ 2 =
      ((3 * A * s * L s - 6 * A) ^ 2 + 4 - 36 * A ^ 2) / (3 * A * L s) ^ 2
    rw [eq_div_iff (pow_ne_zero 2 hden_pos.ne')]
    have h1 : L s * (L s)⁻¹ = 1 := mul_inv_cancel₀ hL_pos.ne'
    have h2 : (3 * A * L s) * (3 * A * L s)⁻¹ = 1 := mul_inv_cancel₀ hden_pos.ne'
    have ht1 : (s - 2 * (L s)⁻¹) ^ 2 * (3 * A * L s) ^ 2 = (3 * A * s * L s - 6 * A) ^ 2 := by
      rw [← mul_pow]
      congr 1
      linear_combination -6 * A * h1
    have ht2 : ((3 * A * L s)⁻¹) ^ 2 * (3 * A * L s) ^ 2 = 1 := by
      rw [← mul_pow, mul_comm, h2, one_pow]
    rw [add_mul, ht1, mul_assoc (4 - 36 * A ^ 2), ht2, mul_one]
    ring
  rw [hquot_eq, Real.sqrt_div hrad_nonneg, Real.sqrt_sq hden_pos.le]

/-- For $A > 0$, the lower root branch $d_-(s; A)$ converges to $-2$ as $s \to 2^+$. -/
theorem tendsto_circularDiffMinus_nhdsGT_two {A : ℝ} (hA : 0 < A) :
    Tendsto (circularDiffMinus A) (𝓝[>] 2) (𝓝 (-2)) := by
  have h1 : Tendsto (fun s : ℝ ↦ -2 / (3 * A * Real.log ((s + 2) / (s - 2)))) (𝓝[>] 2) (𝓝 0) := by
    have hinv := (tendsto_inv_atTop_zero.comp tendsto_log_add_two_div_sub_two_nhdsGT_two).const_mul
      (-2 / (3 * A))
    rw [mul_zero] at hinv
    exact hinv.congr fun s ↦ by dsimp only [Function.comp_def]; ring
  have h := h1.sub (tendsto_radicand_div_nhdsGT_two hA)
  rw [zero_sub] at h
  exact h.congr fun s ↦ by rw [circularDiffMinus_def, sub_div]

/-- For $A > 0$, the upper root branch $d_+(s; A)$ converges to $2$ as $s \to 2^+$. -/
theorem tendsto_circularDiffPlus_nhdsGT_two {A : ℝ} (hA : 0 < A) :
    Tendsto (circularDiffPlus A) (𝓝[>] 2) (𝓝 2) := by
  have h1 : Tendsto (fun s : ℝ ↦ -2 / (3 * A * Real.log ((s + 2) / (s - 2)))) (𝓝[>] 2) (𝓝 0) := by
    have hinv := (tendsto_inv_atTop_zero.comp tendsto_log_add_two_div_sub_two_nhdsGT_two).const_mul
      (-2 / (3 * A))
    rw [mul_zero] at hinv
    exact hinv.congr fun s ↦ by dsimp only [Function.comp_def]; ring
  have h := h1.add (tendsto_radicand_div_nhdsGT_two hA)
  rw [zero_add] at h
  exact h.congr fun s ↦ by rw [circularDiffPlus_def, add_div (-2)]

/-- For $A > 0$, the lower root branch $d_-(s; A)$ diverges to $-\infty$ as $s \to +\infty$. -/
theorem tendsto_circularDiffMinus_atTop {A : ℝ} (hA : 0 < A) :
    Tendsto (circularDiffMinus A) atTop atBot := by
  have hlin : Tendsto (fun s : ℝ ↦ -(1 / (5 * A)) * s) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity))
  refine tendsto_atBot_mono' _ ?_ hlin
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs4
  have hs2 : 2 < s := by linarith
  have hL_pos : 0 < Real.log ((s + 2) / (s - 2)) := log_add_two_div_sub_two_pos hs2
  have hL_ub : s * Real.log ((s + 2) / (s - 2)) ≤ 20 / 3 := by
    have hub := (mul_log_sub_four_bounds hs2).2
    have h12 : (12 : ℝ) ≤ s ^ 2 - 4 := by nlinarith
    have hfrac : 16 / (3 * (s ^ 2 - 4)) ≤ 16 / 36 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hden_pos : 0 < 3 * A * Real.log ((s + 2) / (s - 2)) := by positivity
  have hden_ub : 3 * A * Real.log ((s + 2) / (s - 2)) ≤ 20 * A / s := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hR_lb : 2 ≤ √(circularDiffRadicand A s) := by
    rw [show (2 : ℝ) = √4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (four_le_circularDiffRadicand A hs2)
  rw [circularDiffMinus_def, div_le_iff₀ hden_pos]
  have hmul : (-(1 / (5 * A)) * s) * (20 * A / s) = -4 := by
    have hs_ne : s ≠ 0 := by linarith
    have hA_ne : A ≠ 0 := hA.ne'
    field_simp [hs_ne, hA_ne]
    ring
  have hneg : -(1 / (5 * A)) * s ≤ 0 := by
    have : 0 ≤ (1 / (5 * A)) * s := by positivity
    linarith
  have hprod_ge : (-(1 / (5 * A)) * s) * (20 * A / s) ≤
      (-(1 / (5 * A)) * s) * (3 * A * Real.log ((s + 2) / (s - 2))) :=
    mul_le_mul_of_nonpos_left hden_ub hneg
  linarith

/-- For $A > 0$, the upper root branch $d_+(s; A)$ satisfies $0 < d_+(s; A) < 2$ for all
$s > 2$. -/
theorem circularDiffPlus_mem_Ioo {A s : ℝ} (hA : 0 < A) (hs : 2 < s) :
    circularDiffPlus A s ∈ Ioo 0 2 := by
  have hL : 0 < Real.log ((s + 2) / (s - 2)) := log_add_two_div_sub_two_pos hs
  have ha : 0 < 3 * A * Real.log ((s + 2) / (s - 2)) := by positivity
  have hR_gt : 2 < √(circularDiffRadicand A s) := by
    rw [show (2 : ℝ) = √4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_lt_sqrt (by norm_num)
    rw [circularDiffRadicand_eq_four_add]
    have h4 := four_lt_mul_log hs
    have h1 : 0 < s * Real.log ((s + 2) / (s - 2)) := by linarith
    have h2 : 0 < s * Real.log ((s + 2) / (s - 2)) - 4 := by linarith
    have h3 : 0 < 9 * A ^ 2 := by positivity
    have hprod : 0 < 9 * A ^ 2 * (s * Real.log ((s + 2) / (s - 2))) *
        (s * Real.log ((s + 2) / (s - 2)) - 4) :=
      mul_pos (mul_pos h3 h1) h2
    linarith
  have hd_pos : 0 < circularDiffPlus A s := by
    rw [circularDiffPlus_def]
    exact div_pos (by linarith) ha
  have hd_minus_neg : circularDiffMinus A s < 0 := by
    rw [circularDiffMinus_def]
    exact div_neg_of_neg_of_pos (by linarith) ha
  have hF2_two : 0 < 4 * reducedEqF2 A s 2 := by
    rw [reducedEqF2_def]
    have hphi := (four_mul_sub_sq_sub_four_mul_log_bounds hs).1
    have hid : 4 * (3 * A * s + 2 + 3 / 4 * A * (2 ^ 2 - s ^ 2) * Real.log ((s + 2) / (s - 2))) =
        8 + 3 * A * (4 * s - (s ^ 2 - 4) * Real.log ((s + 2) / (s - 2))) := by ring
    rw [hid]
    nlinarith
  rw [reducedEqF2_factorization hs hA.ne' 2] at hF2_two
  have h2_minus : 0 < 2 - circularDiffMinus A s := by linarith
  have h2_plus : 0 < 2 - circularDiffPlus A s := by
    by_contra hle
    have hnonpos : 2 - circularDiffPlus A s ≤ 0 := not_lt.mp hle
    have hprod_nonpos :
        3 * A * Real.log ((s + 2) / (s - 2)) * (2 - circularDiffPlus A s) *
          (2 - circularDiffMinus A s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha.le hnonpos) h2_minus.le
    linarith
  exact ⟨hd_pos, by linarith⟩

/-- For $A > 0$, the upper root branch $d_+(s; A)$ converges to $0$ as $s \to +\infty$. -/
theorem tendsto_circularDiffPlus_atTop {A : ℝ} (hA : 0 < A) :
    Tendsto (circularDiffPlus A) atTop (𝓝 0) := by
  have hub_tendsto : Tendsto (fun s : ℝ ↦ 4 * A / (s - 2)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun s : ℝ ↦ s - 2) atTop atTop :=
      tendsto_atTop_add_const_right _ (-2) tendsto_id
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsub).const_mul (4 * A)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tendsto ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with s hs
    exact (circularDiffPlus_mem_Ioo hA hs).1.le
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with s hs
    set L := Real.log ((s + 2) / (s - 2))
    set R := √(circularDiffRadicand A s)
    have hL : 0 < L := log_add_two_div_sub_two_pos hs
    have hR_ge : 2 ≤ R := by
      rw [show (2 : ℝ) = √4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (four_le_circularDiffRadicand A hs)
    have hRsq : R ^ 2 - 4 = 9 * A ^ 2 * (s * L) * (s * L - 4) := by
      have hsq : R ^ 2 = circularDiffRadicand A s :=
        Real.sq_sqrt (by linarith [four_le_circularDiffRadicand A hs])
      rw [hsq, circularDiffRadicand_eq_four_add]
      ring
    have hrat : circularDiffPlus A s = 3 * A * s * (s * L - 4) / (R + 2) := by
      rw [circularDiffPlus_def]
      change (-2 + R) / (3 * A * L) = 3 * A * s * (s * L - 4) / (R + 2)
      have ha : 3 * A * L ≠ 0 := by positivity
      have hR2 : R + 2 ≠ 0 := by linarith
      rw [div_eq_div_iff ha hR2]
      linear_combination hRsq
    rw [hrat]
    have hlog_ub : s * L - 4 ≤ 16 / (3 * (s ^ 2 - 4)) := (mul_log_sub_four_bounds hs).2
    have hnum_ub : 3 * A * s * (s * L - 4) ≤ 3 * A * s * (16 / (3 * (s ^ 2 - 4))) :=
      mul_le_mul_of_nonneg_left hlog_ub (by positivity)
    have hR_pos : 0 < R + 2 := by linarith
    calc
      3 * A * s * (s * L - 4) / (R + 2)
          ≤ 3 * A * s * (16 / (3 * (s ^ 2 - 4))) / 4 := by
            have hnum_nonneg : 0 ≤ 3 * A * s * (16 / (3 * (s ^ 2 - 4))) := by
              have : 0 < s ^ 2 - 4 := by nlinarith
              positivity
            calc
              3 * A * s * (s * L - 4) / (R + 2)
                  ≤ 3 * A * s * (16 / (3 * (s ^ 2 - 4))) / (R + 2) :=
                    div_le_div_of_nonneg_right hnum_ub hR_pos.le
              _ ≤ 3 * A * s * (16 / (3 * (s ^ 2 - 4))) / 4 :=
                    div_le_div_of_nonneg_left hnum_nonneg (by norm_num) (by linarith)
      _ = 4 * A * s / (s ^ 2 - 4) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
            ring
      _ ≤ 4 * A / (s - 2) := by
            have hs_sub : 0 < s - 2 := by linarith
            have hs_sq : 0 < s ^ 2 - 4 := by nlinarith
            rw [div_le_div_iff₀ hs_sq hs_sub]
            nlinarith

/-- For all $A \in (0, 1/3]$ and $s > 2$, the lower root branch satisfies $d_-(s; A) < -2$. -/
theorem circularDiffMinus_lt_neg_two {A s : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1 / 3) (hs : 2 < s) :
    circularDiffMinus A s < -2 := by
  have hL : 0 < Real.log ((s + 2) / (s - 2)) := log_add_two_div_sub_two_pos hs
  have ha : 0 < 3 * A * Real.log ((s + 2) / (s - 2)) := by positivity
  have hphi := four_mul_sub_sq_sub_four_mul_log_bounds hs
  have hF2_neg2 : 4 * reducedEqF2 A s (-2) < 0 := by
    rw [reducedEqF2_def]
    have hid : 4 * (3 * A * s + (-2) +
        3 / 4 * A * ((-2) ^ 2 - s ^ 2) * Real.log ((s + 2) / (s - 2))) =
        3 * A * (4 * s - (s ^ 2 - 4) * Real.log ((s + 2) / (s - 2))) - 8 := by ring
    rw [hid]
    nlinarith
  rw [reducedEqF2_factorization hs hA0.ne' (-2)] at hF2_neg2
  have hd_plus_pos : 0 < circularDiffPlus A s := (circularDiffPlus_mem_Ioo hA0 hs).1
  have hfactor1_neg : -2 - circularDiffPlus A s < 0 := by linarith
  by_contra hge
  have hfactor2_nonpos : -2 - circularDiffMinus A s ≤ 0 := by linarith [not_lt.mp hge]
  have hprod_nonneg :
      0 ≤ 3 * A * Real.log ((s + 2) / (s - 2)) * (-2 - circularDiffPlus A s) *
        (-2 - circularDiffMinus A s) := by
    have h12 : 0 ≤ (-2 - circularDiffPlus A s) * (-2 - circularDiffMinus A s) :=
      mul_nonneg_of_nonpos_of_nonpos hfactor1_neg.le hfactor2_nonpos
    nlinarith
  linarith

/-- For all $A \in (0, 1/3]$ and $s > 2$, there exists a unique root $d \in [-2, 2]$ of
$F_2(A, s, d) = 0$, namely $d_+(s; A) \in (0, 2)$. -/
theorem existsUnique_mem_Icc_reducedEqF2_eq_zero {A s : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1 / 3)
    (hs : 2 < s) : ∃! d ∈ Icc (-2) 2, reducedEqF2 A s d = 0 := by
  have hd_Ioo := circularDiffPlus_mem_Ioo hA0 hs
  refine ⟨circularDiffPlus A s, ?_, ?_⟩
  · exact ⟨⟨by linarith [hd_Ioo.1], hd_Ioo.2.le⟩,
      (reducedEqF2_eq_zero_iff hs hA0.ne').mpr (Or.inl rfl)⟩
  · rintro d ⟨hd_mem, hd_eq⟩
    rcases (reducedEqF2_eq_zero_iff hs hA0.ne').mp hd_eq with rfl | rfl
    · rfl
    · exfalso
      linarith [hd_mem.1, circularDiffMinus_lt_neg_two hA0 hA1 hs]

/-! ### Part 4: Repaired angular momentum magnitude and factor-1/2 counterexample -/

/-- Repaired polar angular momentum magnitude
$|c| = \frac{4 - d^2}{4} \sqrt{\frac{(s^2 - 4)(3 A d + s)}{s^2 - d^2}}$ solving
$F_1(A, c, s, d) = 0$ on $s > 2, d \in (-2, 2), A \in [-1/3, 1/3]$. -/
noncomputable def circularAngMomMag (A s d : ℝ) : ℝ :=
  ((4 - d ^ 2) / 4) * √(((s ^ 2 - 4) * (3 * A * d + s)) / (s ^ 2 - d ^ 2))

theorem circularAngMomMag_def (A s d : ℝ) :
    circularAngMomMag A s d =
      ((4 - d ^ 2) / 4) * √(((s ^ 2 - 4) * (3 * A * d + s)) / (s ^ 2 - d ^ 2)) := by
  rfl

private lemma three_mul_add_pos_of_mem_Icc {A s d : ℝ} (hA : A ∈ Icc (-(1 / 3)) (1 / 3))
    (hs : 2 < s) (hd : d ∈ Ioo (-2) 2) : 0 < 3 * A * d + s := by
  rcases hA with ⟨hA_lo, hA_hi⟩
  rcases hd with ⟨hd_lo, hd_hi⟩
  rcases le_or_gt 0 d with hd0 | hd0
  · nlinarith
  · nlinarith

/-- On the admissible domain $A \in [-1/3, 1/3], s > 2, d \in (-2, 2)$, the circular angular
momentum magnitude `circularAngMomMag A s d` is strictly positive. -/
theorem circularAngMomMag_pos {A s d : ℝ} (hA : A ∈ Icc (-(1 / 3)) (1 / 3)) (hs : 2 < s)
    (hd : d ∈ Ioo (-2) 2) : 0 < circularAngMomMag A s d := by
  rcases hd with ⟨hd_lo, hd_hi⟩
  have hd_sq : d ^ 2 < 4 := by nlinarith
  have hs_sq : 4 < s ^ 2 := by nlinarith
  have hlin : 0 < 3 * A * d + s := three_mul_add_pos_of_mem_Icc hA hs ⟨hd_lo, hd_hi⟩
  have hrad : 0 < ((s ^ 2 - 4) * (3 * A * d + s)) / (s ^ 2 - d ^ 2) :=
    div_pos (mul_pos (by linarith) hlin) (by linarith)
  rw [circularAngMomMag_def]
  exact mul_pos (by linarith) (Real.sqrt_pos_of_pos hrad)

private lemma reducedEqF1_eq_sixteen_mul_sq_sub {A c s d : ℝ}
    (hA : A ∈ Icc (-(1 / 3)) (1 / 3)) (hs : 2 < s) (hd : d ∈ Ioo (-2) 2) :
    reducedEqF1 A c s d =
      16 * (s ^ 2 - d ^ 2) * (circularAngMomMag A s d ^ 2 - c ^ 2) := by
  have hd_sq : d ^ 2 < 4 := by nlinarith [hd.1, hd.2]
  have hs_sq : 4 < s ^ 2 := by nlinarith
  have hlin : 0 < 3 * A * d + s := three_mul_add_pos_of_mem_Icc hA hs hd
  have hrad_nonneg : 0 ≤ ((s ^ 2 - 4) * (3 * A * d + s)) / (s ^ 2 - d ^ 2) :=
    div_nonneg (mul_nonneg (by linarith) hlin.le) (by linarith)
  have hsd_ne : s ^ 2 - d ^ 2 ≠ 0 := by linarith
  rw [reducedEqF1_def, circularAngMomMag_def, mul_pow, Real.sq_sqrt hrad_nonneg]
  field_simp [hsd_ne]
  ring

/-- On the admissible domain $A \in [-1/3, 1/3], s > 2, d \in (-2, 2)$, the radial equilibrium
equation $F_1(A, c, s, d) = 0$ holds if and only if $|c|$ equals `circularAngMomMag A s d`. -/
theorem reducedEqF1_eq_zero_iff_abs_eq {A c s d : ℝ} (hA : A ∈ Icc (-(1 / 3)) (1 / 3))
    (hs : 2 < s) (hd : d ∈ Ioo (-2) 2) :
    reducedEqF1 A c s d = 0 ↔ |c| = circularAngMomMag A s d := by
  have hpos := circularAngMomMag_pos hA hs hd
  have hd_sq : d ^ 2 < 4 := by nlinarith [hd.1, hd.2]
  have hs_sq : 4 < s ^ 2 := by nlinarith
  have h16_ne : 16 * (s ^ 2 - d ^ 2) ≠ 0 := by linarith
  rw [reducedEqF1_eq_sixteen_mul_sq_sub hA hs hd, mul_eq_zero, or_iff_right h16_ne, sub_eq_zero,
    eq_comm, sq_eq_sq_iff_abs_eq_abs, abs_of_pos hpos]

/-- Evaluating $F_1$ at $c = \mathrm{circularAngMomMag}(A, s, d)$ yields $0$ on the admissible
domain. -/
theorem reducedEqF1_circularAngMomMag {A s d : ℝ} (hA : A ∈ Icc (-(1 / 3)) (1 / 3)) (hs : 2 < s)
    (hd : d ∈ Ioo (-2) 2) : reducedEqF1 A (circularAngMomMag A s d) s d = 0 := by
  rw [reducedEqF1_eq_zero_iff_abs_eq hA hs hd, abs_of_pos (circularAngMomMag_pos hA hs hd)]

/-- At the genuine parameter values $A = 1/4, s = 10, d = d_+(10; 1/4)$, the factor-$1/2$ angular
momentum formula yields strictly negative $F_1 < 0$. -/
theorem reducedEqF1_paperAngMom_lt_zero :
    let A : ℝ := 1 / 4
    let s : ℝ := 10
    let d : ℝ := circularDiffPlus A s
    let cPaper : ℝ := ((4 - d ^ 2) / 2) * √(((s ^ 2 - 4) * (3 * A * d + s)) / (s ^ 2 - d ^ 2))
    reducedEqF1 A cPaper s d < 0 := by
  dsimp only
  set A : ℝ := 1 / 4
  set s : ℝ := 10
  set d : ℝ := circularDiffPlus A s
  set cPaper : ℝ := ((4 - d ^ 2) / 2) * √(((s ^ 2 - 4) * (3 * A * d + s)) / (s ^ 2 - d ^ 2))
  have hA_mem : A ∈ Icc (-(1 / 3)) (1 / 3) := by constructor <;> norm_num [A]
  have hs2 : 2 < s := by norm_num [s]
  have hd_pos_Ioo : d ∈ Ioo 0 2 := circularDiffPlus_mem_Ioo (by norm_num [A]) hs2
  have hd_Ioo : d ∈ Ioo (-2) 2 := ⟨by linarith [hd_pos_Ioo.1], hd_pos_Ioo.2⟩
  have hm_pos : 0 < circularAngMomMag A s d := circularAngMomMag_pos hA_mem hs2 hd_Ioo
  have hc_eq : cPaper = 2 * circularAngMomMag A s d := by
    simp only [cPaper, circularAngMomMag_def]
    ring
  rw [reducedEqF1_eq_sixteen_mul_sq_sub hA_mem hs2 hd_Ioo, hc_eq]
  have hsd : 0 < 16 * (s ^ 2 - d ^ 2) := by
    have hd_sq : d ^ 2 < 4 := by nlinarith [hd_Ioo.1, hd_Ioo.2]
    have hs_sq : 4 < s ^ 2 := by norm_num [s]
    linarith
  have hm_neg : circularAngMomMag A s d ^ 2 - (2 * circularAngMomMag A s d) ^ 2 < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg hsd hm_neg

/-- Counterexample showing that at $A = 1/4, s = 10, d = d_+(10; 1/4)$, the factor-$1/2$ angular
momentum expression does not satisfy $F_1 = 0$, whereas `circularAngMomMag` does. -/
theorem reducedEqF1_paperAngMom_ne_zero :
    let A : ℝ := 1 / 4
    let s : ℝ := 10
    let d : ℝ := circularDiffPlus A s
    let cPaper : ℝ := ((4 - d ^ 2) / 2) * √(((s ^ 2 - 4) * (3 * A * d + s)) / (s ^ 2 - d ^ 2))
    reducedEqF1 A cPaper s d ≠ 0 :=
  reducedEqF1_paperAngMom_lt_zero.ne

/-! ### Part 5: Orbital shift Taylor slope $d'(0)$ and monotonicity -/

/-- For $c \neq 0$, the first derivative $d'(0)$ of the implicit difference branch equals
`circularShiftSlope (√(c ^ 4 + 16) + c ^ 2)`. -/
theorem deriv_perturbedCircularDiff_zero {c : ℝ} (hc : c ≠ 0) :
    deriv (perturbedCircularDiff c) 0 = circularShiftSlope (√(c ^ 4 + 16) + c ^ 2) :=
  (hasDerivAt_perturbedCircularPair_zero hc).2.deriv

/-- The reparametrization $u \mapsto \sqrt{u^2 + 16} + u$ maps $(0, +\infty)$ bijectively onto
$(4, +\infty)$ (with explicit inverse $x \mapsto (x^2 - 16) / (2 x)$). -/
theorem bijective_circularShiftParam :
    BijOn (fun u : ℝ ↦ √(u ^ 2 + 16) + u) (Ioi 0) (Ioi 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u (hu : 0 < u)
    have h4 : (4 : ℝ) ≤ √(u ^ 2 + 16) := by
      rw [show (4 : ℝ) = √16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
    change 4 < √(u ^ 2 + 16) + u
    linarith
  · intro u1 (hu1 : 0 < u1) u2 (hu2 : 0 < u2) heq
    dsimp only at heq
    have h1 : (√(u1 ^ 2 + 16) + u1) ^ 2 - 16 = 2 * u1 * (√(u1 ^ 2 + 16) + u1) := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ u1 ^ 2 + 16)
      linear_combination hsq
    have h2 : (√(u2 ^ 2 + 16) + u2) ^ 2 - 16 = 2 * u2 * (√(u2 ^ 2 + 16) + u2) := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ u2 ^ 2 + 16)
      linear_combination hsq
    have hpos : 0 < √(u2 ^ 2 + 16) + u2 := by positivity
    rw [heq] at h1
    nlinarith
  · intro x (hx : 4 < x)
    refine ⟨(x ^ 2 - 16) / (2 * x), ?_, ?_⟩
    · exact div_pos (by nlinarith) (by linarith)
    · have hx0 : x ≠ 0 := by linarith
      have hrad : ((x ^ 2 - 16) / (2 * x)) ^ 2 + 16 = ((x ^ 2 + 16) / (2 * x)) ^ 2 := by
        field_simp [hx0]
        ring
      have hpos : 0 ≤ (x ^ 2 + 16) / (2 * x) := div_nonneg (by positivity) (by linarith)
      dsimp only
      rw [hrad, Real.sqrt_sq hpos]
      field_simp [hx0]
      ring

private lemma circularShiftSlope_four_div {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    circularShiftSlope (4 / u) =
      3 * u * ∫ w in (0 : ℝ)..1, 2 * w ^ 2 / (1 - u ^ 2 * w ^ 2) := by
  rcases hu with ⟨hu0, hu1⟩
  have hu_ne : u ≠ 0 := hu0.ne'
  have hu1_ne : 1 - u ≠ 0 := by linarith
  have hx4_ne : 4 / u - 4 ≠ 0 := by
    have : 4 < 4 / u := by rw [lt_div_iff₀ hu0]; linarith
    linarith
  have hquot : (4 / u + 4) / (4 / u - 4) = (1 + u) / (1 - u) := by
    rw [div_eq_div_iff hx4_ne hu1_ne]
    have h4 : 4 / u * u = 4 := div_mul_cancel₀ 4 hu_ne
    linear_combination -2 * h4
  have hlog := log_one_add_div_one_sub_sub_two_mul ⟨hu0, hu1⟩
  have hlog' : Real.log ((1 + u) / (1 - u)) =
      2 * u + u ^ 3 * ∫ w in (0 : ℝ)..1, 2 * w ^ 2 / (1 - u ^ 2 * w ^ 2) := by linarith
  rw [circularShiftSlope_def, hquot, hlog']
  field_simp [hu_ne]
  ring

/-- For all $x > 4$, the orbital shift slope `circularShiftSlope x` is strictly positive. -/
theorem circularShiftSlope_pos {x : ℝ} (hx : 4 < x) : 0 < circularShiftSlope x := by
  set u := 4 / x
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [div_lt_one (by linarith)]; exact hx⟩
  have hx_eq : x = 4 / u := by
    simp only [u]
    field_simp [show x ≠ 0 by linarith]
  rw [hx_eq, circularShiftSlope_four_div hu]
  have hlo := (integral_two_sq_div_bounds hu).1
  nlinarith [hu.1]

/-- For every nonzero polar angular momentum $c \neq 0$, the first-order orbital shift $d'(0)$ at
$A = 0$ is strictly positive. -/
theorem deriv_perturbedCircularDiff_zero_pos {c : ℝ} (hc : c ≠ 0) :
    0 < deriv (perturbedCircularDiff c) 0 := by
  rw [deriv_perturbedCircularDiff_zero hc]
  have hc2 : (c ^ 2 : ℝ) ∈ Ioi 0 := sq_pos_of_ne_zero hc
  have hx : √((c ^ 2) ^ 2 + 16) + c ^ 2 ∈ Ioi 4 := bijective_circularShiftParam.mapsTo hc2
  have hx' : 4 < √(c ^ 4 + 16) + c ^ 2 := by
    rwa [show (c ^ 2) ^ 2 = c ^ 4 by ring] at hx
  exact circularShiftSlope_pos hx'

/-- As $x \to +\infty$, the orbital shift slope `circularShiftSlope x` converges to $0$. -/
theorem tendsto_circularShiftSlope_atTop :
    Tendsto circularShiftSlope atTop (𝓝 0) := by
  have hub_tendsto : Tendsto (fun x : ℝ ↦ 8 * x / (x ^ 2 - 16)) atTop (𝓝 0) := by
    have hle : Tendsto (fun x : ℝ ↦ 16 / x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (16 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hle ?_ ?_
    · filter_upwards [eventually_gt_atTop (4 : ℝ)] with x hx
      have : 0 < x ^ 2 - 16 := by nlinarith
      positivity
    · filter_upwards [eventually_ge_atTop (6 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hx_sq : 0 < x ^ 2 - 16 := by nlinarith
      rw [div_le_div_iff₀ hx_sq hx_pos]
      nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tendsto ?_ ?_
  · filter_upwards [eventually_gt_atTop (4 : ℝ)] with x hx
    exact (circularShiftSlope_pos hx).le
  · filter_upwards [eventually_gt_atTop (4 : ℝ)] with x hx
    set u := 4 / x
    have hx0 : x ≠ 0 := by linarith
    have hu_x : u * x = 4 := div_mul_cancel₀ 4 hx0
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [div_lt_one (by linarith)]; exact hx⟩
    have hx_eq : x = 4 / u := by
      simp only [u]
      field_simp [hx0]
    have hhi := (integral_two_sq_div_bounds hu).2
    have h1 : circularShiftSlope x ≤ 3 * u * (2 / (3 * (1 - u ^ 2))) := by
      rw [hx_eq, circularShiftSlope_four_div hu]
      exact mul_le_mul_of_nonneg_left hhi (by linarith [hu.1])
    have h2 : 3 * u * (2 / (3 * (1 - u ^ 2))) = 8 * x / (x ^ 2 - 16) := by
      have hx16 : x ^ 2 - 16 ≠ 0 := by nlinarith
      have hu2 : 3 * (1 - u ^ 2) ≠ 0 := by nlinarith [hu.1, hu.2]
      rw [mul_div_assoc', div_eq_div_iff hu2 hx16]
      linear_combination (6 * x + 24 * u) * hu_x
    linarith

/-- The orbital shift slope `circularShiftSlope` is strictly decreasing on $(4, +\infty)$. -/
theorem strictAntiOn_circularShiftSlope : StrictAntiOn circularShiftSlope (Ioi 4) := by
  intro x1 (hx1 : 4 < x1) x2 (hx2 : 4 < x2) hlt
  set u1 := 4 / x1
  set u2 := 4 / x2
  have hu1 : u1 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one (by linarith)]; exact hx1⟩
  have hu2 : u2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one (by linarith)]; exact hx2⟩
  have hu_lt : u2 < u1 := div_lt_div_of_pos_left (by norm_num) (by linarith) hlt
  have hx1_eq : x1 = 4 / u1 := by simp only [u1]; field_simp [show x1 ≠ 0 by linarith]
  have hx2_eq : x2 = 4 / u2 := by simp only [u2]; field_simp [show x2 ≠ 0 by linarith]
  rw [hx1_eq, hx2_eq, circularShiftSlope_four_div hu1, circularShiftSlope_four_div hu2]
  have hint1 := intervalIntegrable_two_sq_div hu1
  have hint2 := intervalIntegrable_two_sq_div hu2
  have hint_le : (∫ w in (0 : ℝ)..1, 2 * w ^ 2 / (1 - u2 ^ 2 * w ^ 2)) ≤
      ∫ w in (0 : ℝ)..1, 2 * w ^ 2 / (1 - u1 ^ 2 * w ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint2 hint1 fun w ⟨hw0, hw1⟩ ↦ ?_
    have hw_sq : w ^ 2 ≤ 1 := by nlinarith
    have hden1_pos : 0 < 1 - u1 ^ 2 * w ^ 2 := by nlinarith [hu1.1, hu1.2]
    have hu_sq : u2 ^ 2 ≤ u1 ^ 2 := by nlinarith [hu2.1, hu_lt]
    have hmul_le : u2 ^ 2 * w ^ 2 ≤ u1 ^ 2 * w ^ 2 :=
      mul_le_mul_of_nonneg_right hu_sq (sq_nonneg w)
    exact div_le_div_of_nonneg_left (by positivity) hden1_pos (by linarith)
  have hint2_pos : 0 < ∫ w in (0 : ℝ)..1, 2 * w ^ 2 / (1 - u2 ^ 2 * w ^ 2) := by
    linarith [(integral_two_sq_div_bounds hu2).1]
  nlinarith [hu2.1]

end Papers.arxiv_2411_14240

end
