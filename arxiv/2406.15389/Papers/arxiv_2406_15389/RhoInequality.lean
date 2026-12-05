module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Lu, Y. Liu, Y. Jin, Q. Liu, "The
   stability of a biadditive functional equation via a new direct method", arXiv:2406.15389
   (v1), https://arxiv.org/abs/2406.15389. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15389.DirectMethod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Biadditive `ρ`-Functional Inequality and Hyers-Ulam Stability

This module formalizes the four-variable `ρ`-perturbed biadditive functional inequality in real
normed and Banach spaces, establishing exactness (biadditivity) in the homogeneous case,
Hyers-Ulam stability via the two-term direct method in the inhomogeneous case, comparison
between the sharp geometric-series bound and the source paper's error constant, counterexamples
demonstrating the necessity of the repaired scalar hypotheses, and an infinite-dimensional
non-vacuity witness on `ℕ →ᵇ ℝ`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_15389.rhoBiadditiveDefect`: four-variable `ρ`-perturbed biadditive defect
  `f (x + y, z - w) + a • f (a⁻¹ • (x - y), z + w) - 2 • f (x, z) + 2 • f (y, w)`.
* `Papers.arxiv_2406_15389.rhoMap₁`, `Papers.arxiv_2406_15389.rhoMap₂`: dyadic substitution
  maps `p ↦ (2⁻¹ • p.1, 2⁻¹ • p.2)` and `p ↦ (2⁻¹ • p.1, -(2⁻¹) • p.2)`.
* `Papers.arxiv_2406_15389.rhoSharpBound`, `Papers.arxiv_2406_15389.rhoPaperBound`: sharp
  geometric-series Hyers-Ulam stability bound and the paper's dominating constant when `5 ≤ 2 ^ r`.
* `Papers.arxiv_2406_15389.isBiadditive_of_norm_rhoBiadditiveDefect_le`,
  `Papers.arxiv_2406_15389.isBiadditive_of_norm_rhoBiadditiveDefect_le_of_eq_one`: exactness
  (biadditivity) of solutions to the homogeneous `ρ`-biadditive inequality.
* `Papers.arxiv_2406_15389.existsUnique_isBiadditive_norm_sub_le_rhoSharp`,
  `Papers.arxiv_2406_15389.existsUnique_isBiadditive_norm_sub_le_rhoPaper`: existence and
  uniqueness of the approximating biadditive mapping for the inhomogeneous inequality.
* `Papers.arxiv_2406_15389.not_isBiadditive_counterexample_prop3_2`,
  `Papers.arxiv_2406_15389.counterexample_thm3_3_missing_abs_rho`,
  `Papers.arxiv_2406_15389.counterexample_thm3_3_non_strict_2rho`: counterexamples on `ℝ`
  showing why `|ρ| < 1` and `2 * |ρ| < |1 + a|` are necessary.
* `Papers.arxiv_2406_15389.bcfSmallCubicPerturb`,
  `Papers.arxiv_2406_15389.bcfCubicPerturb_rho_witness`: infinite-dimensional non-vacuity
  witness on `(ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)`.

## Source correspondence

* `main.tex` (`arXiv:2406.15389v1`), Section 3.2, lines 348–354:
  `rhoBiadditiveDefect`.
* `main.tex` (`arXiv:2406.15389v1`), Section 3.2, Proposition 3.2
  (`\label{eqn3.3}`, lines 356–388): `isBiadditive_of_norm_rhoBiadditiveDefect_le` and
  `isBiadditive_of_norm_rhoBiadditiveDefect_le_of_eq_one`.
* `main.tex` (`arXiv:2406.15389v1`), Section 3.2, Theorem 3.3
  (`\label{thm3.2}`, lines 390–523): `rhoMap₁`, `rhoMap₂`, `rhoSharpBound`, `rhoPaperBound`,
  `existsUnique_isBiadditive_norm_sub_le_rhoSharp`, and
  `existsUnique_isBiadditive_norm_sub_le_rhoPaper`.

## Formalization Notes

* In `arXiv:2406.15389v1`, Section 3.2: (1) Proposition 3.2 assumes `ρ < 2/5` instead of
  `|ρ| < 1` and omits `2 * |ρ| < |1 + a|` (in particular `a ≠ -1`), allowing negative `ρ ≤ -1` or
  `a = -1` (where constant maps satisfy the inequality); (2) Theorem 3.3 assumes `2ρ ≤ |1 + a|`
  instead of `|ρ| < 1` and `2 * |ρ| < |1 + a|`; (3) Theorem 3.3 evaluates
  `\sum_{n=0}^\infty (4 / 2^r)^n` as `4 / (1 - 1 / 2^r) = 2^{2+r} / (2^r - 1)` rather than
  `1 / (1 - 4 / 2^r) = 2^r / (2^r - 4)`, yielding `rhoPaperBound` instead of `rhoSharpBound`
  (though `rhoPaperBound` remains valid whenever `5 ≤ 2^r`); and (4) lines 494–498 contain a
  copy-paste fragment `\label{eqn29}` from a single-variable functional equation.
-/

public section

namespace Papers.arxiv_2406_15389

open scoped BoundedContinuousFunction

/-! ### Part 1: Definitions and Bounds -/

section Defs

/-- Four-variable `ρ`-perturbed biadditive defect
`f (x + y, z - w) + a • f (a⁻¹ • (x - y), z + w) - 2 • f (x, z) + 2 • f (y, w)`. -/
noncomputable def rhoBiadditiveDefect {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (a : ℝ) (f : X × X → Y) (x y z w : X) : Y :=
  f (x + y, z - w) + a • f (a⁻¹ • (x - y), z + w) - 2 • f (x, z) + 2 • f (y, w)

theorem rhoBiadditiveDefect_def {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (a : ℝ) (f : X × X → Y) :
    rhoBiadditiveDefect a f =
      fun x y z w ↦
        f (x + y, z - w) + a • f (a⁻¹ • (x - y), z + w) - 2 • f (x, z) + 2 • f (y, w) := by rfl

@[simp, grind =]
theorem rhoBiadditiveDefect_apply {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (a : ℝ) (f : X × X → Y) (x y z w : X) :
    rhoBiadditiveDefect a f x y z w =
      f (x + y, z - w) + a • f (a⁻¹ • (x - y), z + w) - 2 • f (x, z) + 2 • f (y, w) := by rfl

private noncomputable def rhoMap₁ (X : Type*) [AddCommGroup X] [Module ℝ X] (p : X × X) : X × X :=
  ((2⁻¹ : ℝ) • p.1, (2⁻¹ : ℝ) • p.2)

@[simp]
private lemma rhoMap₁_apply (X : Type*) [AddCommGroup X] [Module ℝ X] (p : X × X) :
    rhoMap₁ X p = ((2⁻¹ : ℝ) • p.1, (2⁻¹ : ℝ) • p.2) := by rfl

private noncomputable def rhoMap₂ (X : Type*) [AddCommGroup X] [Module ℝ X] (p : X × X) : X × X :=
  ((2⁻¹ : ℝ) • p.1, -(2⁻¹ : ℝ) • p.2)

@[simp]
private lemma rhoMap₂_apply (X : Type*) [AddCommGroup X] [Module ℝ X] (p : X × X) :
    rhoMap₂ X p = ((2⁻¹ : ℝ) • p.1, -(2⁻¹ : ℝ) • p.2) := by rfl

/-- Sharp geometric-series error bound
`(2 ^ (r + 1) / (2 ^ r - 4)) * ((‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • z‖ ^ r) / (1 - |ρ|))`
obtained from summing `(4 / 2 ^ r) ^ n * (2 * (‖2⁻¹ • x‖ ^ r + ‖2⁻¹ • z‖ ^ r) / (1 - |ρ|))`. -/
noncomputable def rhoSharpBound {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (ρ r : ℝ) (x z : X) : ℝ :=
  ((2 : ℝ) ^ (r + 1) / ((2 : ℝ) ^ r - 4)) *
    ((‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • z‖ ^ r) / (1 - |ρ|))

theorem rhoSharpBound_def {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X] (ρ r : ℝ) :
    rhoSharpBound (X := X) ρ r =
      fun x z ↦ ((2 : ℝ) ^ (r + 1) / ((2 : ℝ) ^ r - 4)) *
        ((‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • z‖ ^ r) / (1 - |ρ|)) := by rfl

@[simp, grind =]
theorem rhoSharpBound_apply {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (ρ r : ℝ) (x z : X) :
    rhoSharpBound ρ r x z =
      ((2 : ℝ) ^ (r + 1) / ((2 : ℝ) ^ r - 4)) *
        ((‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • z‖ ^ r) / (1 - |ρ|)) := by rfl

/-- Source paper error bound
`(2 ^ (3 + r) / (2 ^ r - 1)) * ((‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • z‖ ^ r) / (1 - |ρ|))`,
which dominates `rhoSharpBound ρ r x z` whenever `5 ≤ 2 ^ r`. -/
noncomputable def rhoPaperBound {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (ρ r : ℝ) (x z : X) : ℝ :=
  ((2 : ℝ) ^ (3 + r) / ((2 : ℝ) ^ r - 1)) *
    ((‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • z‖ ^ r) / (1 - |ρ|))

theorem rhoPaperBound_def {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X] (ρ r : ℝ) :
    rhoPaperBound (X := X) ρ r =
      fun x z ↦ ((2 : ℝ) ^ (3 + r) / ((2 : ℝ) ^ r - 1)) *
        ((‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • z‖ ^ r) / (1 - |ρ|)) := by rfl

@[simp, grind =]
theorem rhoPaperBound_apply {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    (ρ r : ℝ) (x z : X) :
    rhoPaperBound ρ r x z =
      ((2 : ℝ) ^ (3 + r) / ((2 : ℝ) ^ r - 1)) *
        ((‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • z‖ ^ r) / (1 - |ρ|)) := by rfl

private lemma four_lt_two_rpow {r : ℝ} (hr : 2 < r) : (4 : ℝ) < (2 : ℝ) ^ r := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h4]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hr

/-- Nonnegativity of `rhoSharpBound` when `|ρ| < 1` and `2 < r`. -/
theorem rhoSharpBound_nonneg {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    {ρ r : ℝ} (hρ : |ρ| < 1) (hr : 2 < r) (x z : X) :
    0 ≤ rhoSharpBound ρ r x z := by
  have h2r : (4 : ℝ) < (2 : ℝ) ^ r := four_lt_two_rpow hr
  rw [rhoSharpBound_apply]
  refine mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)) ?_
  refine div_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _)) (by linarith)

/-- Comparison between the sharp geometric-series bound `rhoSharpBound` and the paper's constant
`rhoPaperBound` whenever `|ρ| < 1`, `2 < r`, and `5 ≤ 2 ^ r`. -/
theorem rhoSharpBound_le_rhoPaperBound {X : Type*} [SeminormedAddCommGroup X] [Module ℝ X]
    {ρ r : ℝ} (hρ : |ρ| < 1) (hr : 2 < r) (h5 : (5 : ℝ) ≤ (2 : ℝ) ^ r) (x z : X) :
    rhoSharpBound ρ r x z ≤ rhoPaperBound ρ r x z := by
  have h2r : (4 : ℝ) < (2 : ℝ) ^ r := four_lt_two_rpow hr
  have h_coeff : (2 : ℝ) ^ (r + 1) / ((2 : ℝ) ^ r - 4) ≤ (2 : ℝ) ^ (3 + r) / ((2 : ℝ) ^ r - 1) := by
    have hpow1 : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have hpow3 : (2 : ℝ) ^ (3 + r) = 8 * (2 : ℝ) ^ r := by
      rw [Real.rpow_add (by norm_num), (by norm_num : (2 : ℝ) ^ (3 : ℝ) = 8)]
    rw [hpow1, hpow3, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h_rhs_nonneg : 0 ≤ (‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • z‖ ^ r) / (1 - |ρ|) :=
    div_nonneg (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (by linarith)
  rw [rhoSharpBound_apply, rhoPaperBound_apply]
  exact mul_le_mul_of_nonneg_right h_coeff h_rhs_nonneg

end Defs

/-! ### Part 2: Algebraic and Norm Helpers -/

section Helpers

private lemma half_smul_add_half_smul {X : Type*} [AddCommGroup X] [Module ℝ X] (u : X) :
    (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • u = u := by
  rw [← add_smul]; norm_num

private lemma norm_half_smul_rpow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℝ) (x : X) :
    ‖(2⁻¹ : ℝ) • x‖ ^ r = (1 / (2 : ℝ) ^ r) * ‖x‖ ^ r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
    Real.mul_rpow (by norm_num) (norm_nonneg _), Real.inv_rpow (by norm_num), one_div]

private lemma norm_neg_half_smul_rpow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℝ) (x : X) :
    ‖-(2⁻¹ : ℝ) • x‖ ^ r = (1 / (2 : ℝ) ^ r) * ‖x‖ ^ r := by
  rw [neg_smul, norm_neg, norm_half_smul_rpow]

private lemma norm_add_rpow_le {X : Type*} [SeminormedAddCommGroup X]
    {r : ℝ} (hr : 0 < r) (x y : X) :
    ‖x + y‖ ^ r ≤ (2 : ℝ) ^ r * (‖x‖ ^ r + ‖y‖ ^ r) := by
  have h1 : ‖x + y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    calc
      ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
      _ ≤ max ‖x‖ ‖y‖ + max ‖x‖ ‖y‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max ‖x‖ ‖y‖ := (two_mul _).symm
  have hmax_nonneg : 0 ≤ max ‖x‖ ‖y‖ := le_max_of_le_left (norm_nonneg _)
  have h2 : ‖x + y‖ ^ r ≤ (2 * max ‖x‖ ‖y‖) ^ r :=
    Real.rpow_le_rpow (norm_nonneg _) h1 hr.le
  have h3 : (max ‖x‖ ‖y‖) ^ r ≤ ‖x‖ ^ r + ‖y‖ ^ r := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · rw [max_eq_right hxy]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [max_eq_left hyx]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  calc
    ‖x + y‖ ^ r ≤ (2 * max ‖x‖ ‖y‖) ^ r := h2
    _ = (2 : ℝ) ^ r * (max ‖x‖ ‖y‖) ^ r := Real.mul_rpow (by norm_num) hmax_nonneg
    _ ≤ (2 : ℝ) ^ r * (‖x‖ ^ r + ‖y‖ ^ r) :=
      mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) _)

private lemma norm_sub_rpow_le {X : Type*} [SeminormedAddCommGroup X]
    {r : ℝ} (hr : 0 < r) (x y : X) :
    ‖x - y‖ ^ r ≤ (2 : ℝ) ^ r * (‖x‖ ^ r + ‖y‖ ^ r) := by
  rw [sub_eq_add_neg]
  simpa [norm_neg] using norm_add_rpow_le hr x (-y)

private lemma eq_zero_of_norm_le_mul {Y : Type*} [NormedAddCommGroup Y]
    {ρ : ℝ} (hρ : |ρ| < 1) {v : Y} (hv : ‖v‖ ≤ |ρ| * ‖v‖) : v = 0 := by
  have h0 : (1 - |ρ|) * ‖v‖ ≤ 0 := by linarith
  have hle : ‖v‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 (by linarith)
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg v))

private lemma rhoBiadditiveDefect_eq_biadditiveDefect_of_one {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (f : X × X → Y) (x y z w : X) :
    rhoBiadditiveDefect 1 f x y z w = biadditiveDefect f x y z w := by
  simp [rhoBiadditiveDefect_apply, biadditiveDefect_apply]

end Helpers

/-! ### Part 3: Exact Rigidity for the Homogeneous `ρ`-Biadditive Inequality -/

section Homogeneous

/-- Exactness (biadditivity) of solutions to the homogeneous four-variable `ρ`-biadditive
functional inequality when `a ≠ 0`, `a ≠ 1`, `|ρ| < 1`, and `2 * |ρ| < |1 + a|`. -/
theorem isBiadditive_of_norm_rhoBiadditiveDefect_le {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a ρ : ℝ} (ha₀ : a ≠ 0) (ha₁ : a ≠ 1) (hρ : |ρ| < 1) (h2ρ : 2 * |ρ| < |1 + a|)
    {f : X × X → Y}
    (hf : ∀ x y z w,
      ‖rhoBiadditiveDefect a f x y z w‖ ≤ ‖ρ • biadditiveDefect f x y z w‖) :
    IsBiadditive f := by
  let _ := ha₀
  have hf' : ∀ x y z w,
      ‖rhoBiadditiveDefect a f x y z w‖ ≤ |ρ| * ‖biadditiveDefect f x y z w‖ := by
    intro x y z w
    have h := hf x y z w
    rwa [norm_smul, Real.norm_eq_abs] at h
  have h00 : f (0, 0) = 0 := by
    have h0 := hf' 0 0 0 0
    have hlhs : rhoBiadditiveDefect a f 0 0 0 0 = (1 + a) • f (0, 0) := by
      simp only [rhoBiadditiveDefect_apply, add_zero, sub_self, smul_zero, add_smul, one_smul]
      abel
    have hrhs : biadditiveDefect f 0 0 0 0 = (2 : ℝ) • f (0, 0) := by
      simp only [biadditiveDefect_apply, add_zero, sub_self, two_smul]
      abel
    rw [hlhs, hrhs, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      (by norm_num : |(2 : ℝ)| = 2)] at h0
    have hle : ‖f (0, 0)‖ ≤ 0 :=
      nonpos_of_mul_nonpos_right
        (show (|1 + a| - 2 * |ρ|) * ‖f (0, 0)‖ ≤ 0 by linarith) (by linarith)
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have h0r : ∀ z : X, f (0, z) = 0 := by
    intro z
    have h0 := hf' 0 0 z 0
    have hlhs : rhoBiadditiveDefect a f 0 0 z 0 = (a - 1) • f (0, z) := by
      simp only [rhoBiadditiveDefect_apply, add_zero, sub_zero, smul_zero, h00, sub_smul,
        one_smul]
      abel
    have hrhs : biadditiveDefect f 0 0 z 0 = 0 := by
      simp only [biadditiveDefect_apply, add_zero, sub_zero, h00, smul_zero]
      abel
    rw [hlhs, hrhs, norm_zero, mul_zero, norm_smul, Real.norm_eq_abs] at h0
    have ha1_pos : 0 < |a - 1| := abs_pos.mpr (sub_ne_zero.mpr ha₁)
    have hle : ‖f (0, z)‖ ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) ha1_pos
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hdouble0 : ∀ x : X, f (x + x, 0) = 0 := by
    intro x
    have h0 := hf' x x 0 0
    have hlhs : rhoBiadditiveDefect a f x x 0 0 = f (x + x, 0) := by
      simp only [rhoBiadditiveDefect_apply, sub_self, smul_zero, h00, add_zero, sub_add_cancel]
    have hrhs : biadditiveDefect f x x 0 0 = f (x + x, 0) := by
      simp only [biadditiveDefect_apply, sub_self, h00, add_zero, sub_add_cancel]
    rw [hlhs, hrhs] at h0
    exact eq_zero_of_norm_le_mul hρ h0
  have hl0 : ∀ x : X, f (x, 0) = 0 := by
    intro x
    simpa [half_smul_add_half_smul x] using hdouble0 ((2⁻¹ : ℝ) • x)
  have hdouble : ∀ x z : X, f (x + x, z) = 2 • f (x, z) := by
    intro x z
    have h0 := hf' x x z 0
    have hlhs : rhoBiadditiveDefect a f x x z 0 = f (x + x, z) - 2 • f (x, z) := by
      simp only [rhoBiadditiveDefect_apply, sub_zero, sub_self, smul_zero, h0r z, hl0 x, add_zero]
    have hrhs : biadditiveDefect f x x z 0 = f (x + x, z) - 2 • f (x, z) := by
      simp only [biadditiveDefect_apply, sub_zero, sub_self, smul_zero, h0r z, hl0 x, add_zero]
    rw [hlhs, hrhs] at h0
    exact sub_eq_zero.mp (eq_zero_of_norm_le_mul hρ h0)
  have hascale_double : ∀ x z : X, a • f (a⁻¹ • (x + x), z) = f (x + x, z) := by
    intro x z
    have h0 := hf' x (-x) z 0
    have hx_sub : x - -x = x + x := sub_neg_eq_add x x
    have hlhs : rhoBiadditiveDefect a f x (-x) z 0 =
        a • f (a⁻¹ • (x + x), z) - 2 • f (x, z) := by
      simp only [rhoBiadditiveDefect_apply, add_neg_cancel, sub_zero, hx_sub, h0r z, hl0 (-x),
        smul_zero, zero_add, add_zero]
    have hrhs : biadditiveDefect f x (-x) z 0 = 0 := by
      simp only [biadditiveDefect_apply, add_neg_cancel, sub_zero, hx_sub, h0r z, hl0 (-x),
        smul_zero, zero_add, add_zero, hdouble x z, sub_self]
    rw [hlhs, hrhs, norm_zero, mul_zero] at h0
    have heq : a • f (a⁻¹ • (x + x), z) = 2 • f (x, z) :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
    rw [heq, hdouble x z]
  have hascale : ∀ u z : X, a • f (a⁻¹ • u, z) = f (u, z) := by
    intro u z
    simpa [half_smul_add_half_smul u] using hascale_double ((2⁻¹ : ℝ) • u) z
  have h_defect_zero : ∀ x y z w : X, biadditiveDefect f x y z w = 0 := by
    intro x y z w
    have h0 := hf' x y z w
    have h_eq : rhoBiadditiveDefect a f x y z w = biadditiveDefect f x y z w := by
      simp only [rhoBiadditiveDefect_apply, biadditiveDefect_apply, hascale]
    rw [h_eq] at h0
    exact eq_zero_of_norm_le_mul hρ h0
  exact isBiadditive_of_biadditiveDefect_eq_zero h_defect_zero

/-- Exactness (biadditivity) of solutions to the homogeneous four-variable `ρ`-biadditive
functional inequality in the degenerate parameter case `a = 1` whenever `|ρ| < 1`. -/
theorem isBiadditive_of_norm_rhoBiadditiveDefect_le_of_eq_one {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ρ : ℝ} (hρ : |ρ| < 1) {f : X × X → Y}
    (hf : ∀ x y z w,
      ‖rhoBiadditiveDefect 1 f x y z w‖ ≤ ‖ρ • biadditiveDefect f x y z w‖) :
    IsBiadditive f := by
  refine isBiadditive_of_biadditiveDefect_eq_zero fun x y z w ↦ ?_
  have h0 := hf x y z w
  rw [rhoBiadditiveDefect_eq_biadditiveDefect_of_one, norm_smul, Real.norm_eq_abs] at h0
  exact eq_zero_of_norm_le_mul hρ h0

/-- Counterexample on `ℝ` (`a = -1`, `ρ = -2 < 2 / 5`, `f (x, z) = 1`) showing that the original
hypothesis `ρ < 2 / 5` without `|ρ| < 1` and `2 * |ρ| < |1 + a|` does not force biadditivity. -/
theorem not_isBiadditive_counterexample_prop3_2 :
    let a : ℝ := -1
    let ρ : ℝ := -2
    let f : ℝ × ℝ → ℝ := fun _ ↦ 1
    a ≠ 1 ∧ a ≠ 0 ∧ ρ < 2 / 5 ∧
      (∀ x y z w : ℝ,
        ‖rhoBiadditiveDefect a f x y z w‖ ≤ ‖ρ • biadditiveDefect f x y z w‖) ∧
      ¬ IsBiadditive f := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun x y z w ↦ ?_, fun hbi ↦ ?_⟩
  · simp [rhoBiadditiveDefect_apply, biadditiveDefect_apply]
  · have h0 := hbi.map_zero_left 0
    simp at h0

end Homogeneous

/-! ### Part 4: Hyers-Ulam Stability for the Inhomogeneous `ρ`-Biadditive Inequality -/

section Inhomogeneous

private lemma map_zero_zero_of_rho_ineq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a ρ r : ℝ} (h2ρ : 2 * |ρ| < |1 + a|) (hr : 2 < r) {f : X × X → Y}
    (hf : ∀ x y z w,
      ‖rhoBiadditiveDefect a f x y z w‖ ≤
        ‖ρ • biadditiveDefect f x y z w‖ + (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r)) :
    f (0, 0) = 0 := by
  have h0 := hf 0 0 0 0
  have hlhs : rhoBiadditiveDefect a f 0 0 0 0 = (1 + a) • f (0, 0) := by
    simp only [rhoBiadditiveDefect_apply, add_zero, sub_self, smul_zero, add_smul, one_smul]
    abel
  have hrhs : biadditiveDefect f 0 0 0 0 = (2 : ℝ) • f (0, 0) := by
    simp only [biadditiveDefect_apply, add_zero, sub_self, two_smul]
    abel
  have hr_pos : 0 < r := by linarith
  have h2_norm : ‖(2 : ℝ) • f (0, 0)‖ = 2 * ‖f (0, 0)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [hlhs, hrhs, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, h2_norm, norm_zero,
    Real.zero_rpow hr_pos.ne'] at h0
  have hmul : (|1 + a| - 2 * |ρ|) * ‖f (0, 0)‖ ≤ 0 := by linarith
  have hle : ‖f (0, 0)‖ ≤ 0 := nonpos_of_mul_nonpos_right hmul (by linarith)
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

private lemma norm_sub_directOp_rho_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a ρ r : ℝ} (hρ : |ρ| < 1) (h2ρ : 2 * |ρ| < |1 + a|) (hr : 2 < r) {f : X × X → Y}
    (hf : ∀ x y z w,
      ‖rhoBiadditiveDefect a f x y z w‖ ≤
        ‖ρ • biadditiveDefect f x y z w‖ + (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r))
    (x z : X) :
    ‖f (x, z) - (2 : ℝ) • f (rhoMap₁ X (x, z)) - (-2 : ℝ) • f (rhoMap₂ X (x, z))‖ ≤
      (2 * ‖(2⁻¹ : ℝ) • x‖ ^ r + 2 * ‖(2⁻¹ : ℝ) • z‖ ^ r) / (1 - |ρ|) := by
  have h00 : f (0, 0) = 0 := map_zero_zero_of_rho_ineq h2ρ hr hf
  let u : X := (2⁻¹ : ℝ) • x
  let v : X := (2⁻¹ : ℝ) • z
  have hu2 : u + u = x := half_smul_add_half_smul x
  have hv2 : v - -v = z := by rw [sub_neg_eq_add]; exact half_smul_add_half_smul z
  have hstep := hf u u v (-v)
  set D : Y := f (x, z) - (2 : ℝ) • f (u, v) + (2 : ℝ) • f (u, -v)
  have hlhs : rhoBiadditiveDefect a f u u v (-v) = D := by
    simp only [rhoBiadditiveDefect_apply, hu2, hv2, sub_self, add_neg_cancel, smul_zero, h00,
      add_zero, two_smul, D]
  have hrhs : biadditiveDefect f u u v (-v) = D := by
    simp only [biadditiveDefect_apply, hu2, hv2, sub_self, add_neg_cancel, h00, add_zero,
      two_smul, D]
  rw [hlhs, hrhs, norm_smul, Real.norm_eq_abs, norm_neg] at hstep
  have hD_le : ‖D‖ ≤ (2 * ‖u‖ ^ r + 2 * ‖v‖ ^ r) / (1 - |ρ|) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h_eq : f (x, z) - (2 : ℝ) • f (rhoMap₁ X (x, z)) - (-2 : ℝ) • f (rhoMap₂ X (x, z)) = D := by
    rw [rhoMap₁_apply, rhoMap₂_apply]
    dsimp only [D, u, v]
    rw [neg_smul, sub_neg_eq_add, neg_smul]
  rw [h_eq]
  exact hD_le

private lemma boundingOp_rho_scale {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ρ r : ℝ) (p : X × X) :
    let μ : X × X → ℝ := fun q ↦ (2 * ‖(2⁻¹ : ℝ) • q.1‖ ^ r + 2 * ‖(2⁻¹ : ℝ) • q.2‖ ^ r) / (1 - |ρ|)
    boundingOp 2 (-2) (rhoMap₁ X) (rhoMap₂ X) μ p = (4 / (2 : ℝ) ^ r) * μ p := by
  intro μ
  rcases p with ⟨x, z⟩
  have h1 : ‖(2⁻¹ : ℝ) • ((2⁻¹ : ℝ) • x)‖ ^ r = (1 / (2 : ℝ) ^ r) * ‖(2⁻¹ : ℝ) • x‖ ^ r :=
    norm_half_smul_rpow r ((2⁻¹ : ℝ) • x)
  have h2 : ‖(2⁻¹ : ℝ) • ((2⁻¹ : ℝ) • z)‖ ^ r = (1 / (2 : ℝ) ^ r) * ‖(2⁻¹ : ℝ) • z‖ ^ r :=
    norm_half_smul_rpow r ((2⁻¹ : ℝ) • z)
  have h3 : ‖(2⁻¹ : ℝ) • (-(2⁻¹ : ℝ) • z)‖ ^ r = (1 / (2 : ℝ) ^ r) * ‖(2⁻¹ : ℝ) • z‖ ^ r := by
    rw [neg_smul, smul_neg, norm_neg, h2]
  simp only [boundingOp_apply, rhoMap₁_apply, rhoMap₂_apply, μ, h1, h2, h3, abs_neg]
  norm_num
  ring

private lemma seriesBound_rho_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ρ r : ℝ} (hr : 2 < r) :
    let μ : X × X → ℝ := fun q ↦ (2 * ‖(2⁻¹ : ℝ) • q.1‖ ^ r + 2 * ‖(2⁻¹ : ℝ) • q.2‖ ^ r) / (1 - |ρ|)
    (∀ p, Summable (fun n ↦ (boundingOp 2 (-2) (rhoMap₁ X) (rhoMap₂ X))^[n] μ p)) ∧
      ∀ x z, seriesBound 2 (-2) (rhoMap₁ X) (rhoMap₂ X) μ (x, z) = rhoSharpBound ρ r x z := by
  intro μ
  have h2r : (4 : ℝ) < (2 : ℝ) ^ r := four_lt_two_rpow hr
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by linarith
  have hq₀ : (0 : ℝ) ≤ 4 / (2 : ℝ) ^ r := div_nonneg (by norm_num) h2r_pos.le
  have hq₁ : (4 : ℝ) / (2 : ℝ) ^ r < 1 := (div_lt_one h2r_pos).mpr h2r
  obtain ⟨hsum, hser⟩ :=
    seriesBound_eq_of_boundingOp_eq_mul hq₀ hq₁ (boundingOp_rho_scale (X := X) ρ r)
  refine ⟨hsum, fun x z ↦ ?_⟩
  rw [hser (x, z), rhoSharpBound_apply]
  dsimp only [μ]
  have hpow1 : (2 : ℝ) ^ (r + 1) = 2 * (2 : ℝ) ^ r := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have h_inv : (1 - (4 : ℝ) / (2 : ℝ) ^ r)⁻¹ = (2 : ℝ) ^ r / ((2 : ℝ) ^ r - 4) := by
    have h_sub : 1 - (4 : ℝ) / (2 : ℝ) ^ r = ((2 : ℝ) ^ r - 4) / (2 : ℝ) ^ r := by
      field_simp [h2r_pos.ne']
    rw [h_sub, inv_div]
  rw [h_inv, hpow1]
  field_simp [h2r_pos.ne', (show (2 : ℝ) ^ r - 4 ≠ 0 by linarith)]

private lemma biadditiveDefect_directOp_rho {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (g : X × X → Y) (x y z w : X) :
    biadditiveDefect (directOp 2 (-2) (rhoMap₁ X) (rhoMap₂ X) g) x y z w =
      (2 : ℝ) •
        biadditiveDefect g ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • y) ((2⁻¹ : ℝ) • z) ((2⁻¹ : ℝ) • w) +
      (-2 : ℝ) •
        biadditiveDefect g ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • y) (-(2⁻¹ : ℝ) • z) (-(2⁻¹ : ℝ) • w) := by
  simp only [biadditiveDefect_apply, directOp_apply, rhoMap₁_apply, rhoMap₂_apply,
    smul_add, smul_sub, two_nsmul]
  abel

private lemma norm_biadditiveDefect_iterate_directOp_rho_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {r C : ℝ} (hC : 0 ≤ C) {f : X × X → Y}
    (hf : ∀ x y z w,
      ‖biadditiveDefect f x y z w‖ ≤ C * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r)) :
    ∀ (n : ℕ) (x y z w : X),
      ‖biadditiveDefect ((directOp 2 (-2) (rhoMap₁ X) (rhoMap₂ X))^[n] f) x y z w‖ ≤
        (4 / (2 : ℝ) ^ r) ^ n * C * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r)
  | 0, x, y, z, w => by simpa using hf x y z w
  | n + 1, x, y, z, w => by
    rw [Function.iterate_succ_apply', biadditiveDefect_directOp_rho]
    have h_step1 := norm_biadditiveDefect_iterate_directOp_rho_le hC hf n
      ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • y) ((2⁻¹ : ℝ) • z) ((2⁻¹ : ℝ) • w)
    have h_step2 := norm_biadditiveDefect_iterate_directOp_rho_le hC hf n
      ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • y) (-(2⁻¹ : ℝ) • z) (-(2⁻¹ : ℝ) • w)
    have h_scale :
        ‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • y‖ ^ r + ‖(2⁻¹ : ℝ) • z‖ ^ r + ‖(2⁻¹ : ℝ) • w‖ ^ r =
          (1 / (2 : ℝ) ^ r) * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r) := by
      simp only [norm_half_smul_rpow]; ring
    have h_scale_neg :
        ‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • y‖ ^ r +
          ‖-(2⁻¹ : ℝ) • z‖ ^ r + ‖-(2⁻¹ : ℝ) • w‖ ^ r =
          (1 / (2 : ℝ) ^ r) * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r) := by
      simp only [norm_half_smul_rpow, norm_neg_half_smul_rpow]; ring
    have h_b1 :
        ‖(2 : ℝ) • biadditiveDefect ((directOp 2 (-2) (rhoMap₁ X) (rhoMap₂ X))^[n] f)
          ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • y) ((2⁻¹ : ℝ) • z) ((2⁻¹ : ℝ) • w)‖ ≤
        2 * ((4 / (2 : ℝ) ^ r) ^ n * C *
          (‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • y‖ ^ r +
            ‖(2⁻¹ : ℝ) • z‖ ^ r + ‖(2⁻¹ : ℝ) • w‖ ^ r)) := by
      rw [norm_smul, Real.norm_eq_abs, (by norm_num : |(2 : ℝ)| = 2)]
      exact mul_le_mul_of_nonneg_left h_step1 (by norm_num)
    have h_b2 :
        ‖(-2 : ℝ) • biadditiveDefect ((directOp 2 (-2) (rhoMap₁ X) (rhoMap₂ X))^[n] f)
          ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • y) (-(2⁻¹ : ℝ) • z) (-(2⁻¹ : ℝ) • w)‖ ≤
        2 * ((4 / (2 : ℝ) ^ r) ^ n * C *
          (‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • y‖ ^ r +
            ‖-(2⁻¹ : ℝ) • z‖ ^ r + ‖-(2⁻¹ : ℝ) • w‖ ^ r)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, (by norm_num : |(2 : ℝ)| = 2)]
      exact mul_le_mul_of_nonneg_left h_step2 (by norm_num)
    calc
      ‖(2 : ℝ) • biadditiveDefect ((directOp 2 (-2) (rhoMap₁ X) (rhoMap₂ X))^[n] f)
          ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • y) ((2⁻¹ : ℝ) • z) ((2⁻¹ : ℝ) • w) +
        (-2 : ℝ) • biadditiveDefect ((directOp 2 (-2) (rhoMap₁ X) (rhoMap₂ X))^[n] f)
          ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • y) (-(2⁻¹ : ℝ) • z) (-(2⁻¹ : ℝ) • w)‖
        ≤ ‖(2 : ℝ) • biadditiveDefect ((directOp 2 (-2) (rhoMap₁ X) (rhoMap₂ X))^[n] f)
            ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • y) ((2⁻¹ : ℝ) • z) ((2⁻¹ : ℝ) • w)‖ +
          ‖(-2 : ℝ) • biadditiveDefect ((directOp 2 (-2) (rhoMap₁ X) (rhoMap₂ X))^[n] f)
            ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • y) (-(2⁻¹ : ℝ) • z) (-(2⁻¹ : ℝ) • w)‖ :=
          norm_add_le _ _
      _ ≤ 2 * ((4 / (2 : ℝ) ^ r) ^ n * C *
            (‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • y‖ ^ r +
              ‖(2⁻¹ : ℝ) • z‖ ^ r + ‖(2⁻¹ : ℝ) • w‖ ^ r)) +
          2 * ((4 / (2 : ℝ) ^ r) ^ n * C *
            (‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • y‖ ^ r +
              ‖-(2⁻¹ : ℝ) • z‖ ^ r + ‖-(2⁻¹ : ℝ) • w‖ ^ r)) :=
          add_le_add h_b1 h_b2
      _ = (4 / (2 : ℝ) ^ r) ^ (n + 1) * C * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r) := by
          rw [h_scale, h_scale_neg, pow_succ']
          ring

private lemma exists_const_norm_biadditiveDefect_le_of_rho_ineq {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a ρ r : ℝ} (hρ : |ρ| < 1) (h2ρ : 2 * |ρ| < |1 + a|) (hr : 2 < r) {f : X × X → Y}
    (hf : ∀ x y z w,
      ‖rhoBiadditiveDefect a f x y z w‖ ≤
        ‖ρ • biadditiveDefect f x y z w‖ + (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y z w,
      ‖biadditiveDefect f x y z w‖ ≤ C * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r) := by
  have hr_pos : 0 < r := by linarith
  have h1ρ : 0 < 1 - |ρ| := by linarith
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
  by_cases ha₁ : a = 1
  · subst ha₁
    refine ⟨(1 - |ρ|)⁻¹, inv_nonneg.mpr h1ρ.le, fun x y z w ↦ ?_⟩
    have h0 := hf x y z w
    rw [rhoBiadditiveDefect_eq_biadditiveDefect_of_one, norm_smul, Real.norm_eq_abs] at h0
    rw [inv_mul_eq_div, le_div_iff₀ h1ρ]
    linarith
  · have h00 : f (0, 0) = 0 := map_zero_zero_of_rho_ineq h2ρ hr hf
    have ha1_pos : 0 < |a - 1| := abs_pos.mpr (sub_ne_zero.mpr ha₁)
    let C₁ : ℝ := 2 / ((1 - |ρ|) * (2 : ℝ) ^ r)
    have hC₁_nonneg : 0 ≤ C₁ := div_nonneg (by norm_num) (mul_nonneg h1ρ.le h2r_pos.le)
    have hl0 : ∀ u : X, ‖f (u, 0)‖ ≤ C₁ * ‖u‖ ^ r := by
      intro u
      let t : X := (2⁻¹ : ℝ) • u
      have ht2 : t + t = u := half_smul_add_half_smul u
      have h0 := hf t t 0 0
      have hlhs : rhoBiadditiveDefect a f t t 0 0 = f (u, 0) := by
        simp only [rhoBiadditiveDefect_apply, ht2, sub_self, smul_zero, h00, add_zero,
          sub_add_cancel]
      have hrhs : biadditiveDefect f t t 0 0 = f (u, 0) := by
        simp only [biadditiveDefect_apply, ht2, sub_self, h00, add_zero, sub_add_cancel]
      rw [hlhs, hrhs, norm_smul, Real.norm_eq_abs, norm_zero, Real.zero_rpow hr_pos.ne'] at h0
      have ht_pow : ‖t‖ ^ r = (1 / (2 : ℝ) ^ r) * ‖u‖ ^ r := norm_half_smul_rpow r u
      rw [ht_pow] at h0
      have h_mul : ((1 - |ρ|) * (2 : ℝ) ^ r) * ‖f (u, 0)‖ ≤ 2 * ‖u‖ ^ r := by
        have h_pos : (0 : ℝ) < (2 : ℝ) ^ r := h2r_pos
        have h_step : (1 - |ρ|) * ‖f (u, 0)‖ ≤ 2 * ((1 / (2 : ℝ) ^ r) * ‖u‖ ^ r) := by linarith
        have h_mul2 := mul_le_mul_of_nonneg_left h_step h_pos.le
        calc
          ((1 - |ρ|) * (2 : ℝ) ^ r) * ‖f (u, 0)‖ = (2 : ℝ) ^ r * ((1 - |ρ|) * ‖f (u, 0)‖) := by ring
          _ ≤ (2 : ℝ) ^ r * (2 * ((1 / (2 : ℝ) ^ r) * ‖u‖ ^ r)) := h_mul2
          _ = 2 * ‖u‖ ^ r := by field_simp [h_pos.ne']
      dsimp only [C₁]
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos h1ρ h2r_pos)]
      linarith
    let C₂ : ℝ := |a - 1|⁻¹
    have hC₂_nonneg : 0 ≤ C₂ := inv_nonneg.mpr ha1_pos.le
    have h0r : ∀ v : X, ‖f (0, v)‖ ≤ C₂ * ‖v‖ ^ r := by
      intro v
      have h0 := hf 0 0 v 0
      have hlhs : rhoBiadditiveDefect a f 0 0 v 0 = (a - 1) • f (0, v) := by
        simp only [rhoBiadditiveDefect_apply, add_zero, sub_zero, smul_zero, h00, sub_smul,
          one_smul]
        abel
      have hrhs : biadditiveDefect f 0 0 v 0 = 0 := by
        simp only [biadditiveDefect_apply, add_zero, sub_zero, h00, smul_zero]
        abel
      rw [hlhs, hrhs, smul_zero, norm_smul, Real.norm_eq_abs] at h0
      simp only [norm_zero, Real.zero_rpow hr_pos.ne'] at h0
      dsimp only [C₂]
      rw [inv_mul_eq_div, le_div_iff₀ ha1_pos]
      linarith
    let CA : ℝ :=
      (((|ρ| + |a|) * C₂ + 1) +
        (2 * (1 + |ρ|) * C₁ * (1 / (2 : ℝ) ^ r) + 2 * (1 / (2 : ℝ) ^ r))) / (1 - |ρ|)
    have hCA_nonneg : 0 ≤ CA := by
      dsimp only [CA]
      refine div_nonneg (add_nonneg ?_ ?_) h1ρ.le
      · have h_abs : 0 ≤ |ρ| + |a| := add_nonneg (abs_nonneg _) (abs_nonneg _)
        positivity
      · have h_one_ρ : 0 ≤ 1 + |ρ| := by linarith [abs_nonneg ρ]
        positivity
    have hA_bound : ∀ u v : X, ‖f (u, v) - (2 : ℝ) • f ((2⁻¹ : ℝ) • u, v)‖ ≤
        CA * (‖u‖ ^ r + ‖v‖ ^ r) := by
      intro u v
      let t : X := (2⁻¹ : ℝ) • u
      have ht2 : t + t = u := half_smul_add_half_smul u
      have h0 := hf t t v 0
      set A : Y := f (u, v) - (2 : ℝ) • f (t, v)
      have hlhs : rhoBiadditiveDefect a f t t v 0 = A + a • f (0, v) + (2 : ℝ) • f (t, 0) := by
        simp only [rhoBiadditiveDefect_apply, ht2, sub_zero, sub_self, smul_zero, two_smul, A]
        abel_nf
      have hrhs : biadditiveDefect f t t v 0 = A + f (0, v) + (2 : ℝ) • f (t, 0) := by
        simp only [biadditiveDefect_apply, ht2, sub_zero, sub_self, two_smul, A]
        abel_nf
      rw [hlhs, hrhs, norm_smul, Real.norm_eq_abs, norm_zero, Real.zero_rpow hr_pos.ne'] at h0
      have hA_le_lhs : ‖A‖ ≤ ‖A + a • f (0, v) + (2 : ℝ) • f (t, 0)‖ +
          |a| * ‖f (0, v)‖ + 2 * ‖f (t, 0)‖ := by
        have h_tri1 := norm_sub_le (A + a • f (0, v) + (2 : ℝ) • f (t, 0) - a • f (0, v))
          ((2 : ℝ) • f (t, 0))
        have h_tri2 := norm_sub_le (A + a • f (0, v) + (2 : ℝ) • f (t, 0)) (a • f (0, v))
        have h_eq : (A + a • f (0, v) + (2 : ℝ) • f (t, 0)) -
            a • f (0, v) - (2 : ℝ) • f (t, 0) = A := by abel
        rw [h_eq] at h_tri1
        rw [norm_smul, Real.norm_eq_abs] at h_tri2
        rw [norm_smul, Real.norm_eq_abs, (by norm_num : |(2 : ℝ)| = 2)] at h_tri1
        linarith
      have hrhs_le : ‖A + f (0, v) + (2 : ℝ) • f (t, 0)‖ ≤
          ‖A‖ + ‖f (0, v)‖ + 2 * ‖f (t, 0)‖ := by
        calc
          ‖A + f (0, v) + (2 : ℝ) • f (t, 0)‖ ≤ ‖A + f (0, v)‖ + ‖(2 : ℝ) • f (t, 0)‖ :=
            norm_add_le _ _
          _ ≤ ‖A‖ + ‖f (0, v)‖ + 2 * ‖f (t, 0)‖ := by
            rw [norm_smul, Real.norm_eq_abs, (by norm_num : |(2 : ℝ)| = 2)]
            linarith [norm_add_le A (f (0, v))]
      have ht_pow : ‖t‖ ^ r = (1 / (2 : ℝ) ^ r) * ‖u‖ ^ r := norm_half_smul_rpow r u
      have hft0 : ‖f (t, 0)‖ ≤ C₁ * ((1 / (2 : ℝ) ^ r) * ‖u‖ ^ r) := by
        rw [← ht_pow]; exact hl0 t
      have hf0v : ‖f (0, v)‖ ≤ C₂ * ‖v‖ ^ r := h0r v
      have h_comb : (1 - |ρ|) * ‖A‖ ≤
          (((|ρ| + |a|) * C₂ + 1) +
            (2 * (1 + |ρ|) * C₁ * (1 / (2 : ℝ) ^ r) + 2 * (1 / (2 : ℝ) ^ r))) *
            (‖u‖ ^ r + ‖v‖ ^ r) := by
        have h_step1 : (1 - |ρ|) * ‖A‖ ≤
            (|ρ| + |a|) * ‖f (0, v)‖ + 2 * (1 + |ρ|) * ‖f (t, 0)‖ + 2 * ‖t‖ ^ r + ‖v‖ ^ r := by
          nlinarith [abs_nonneg ρ]
        have h_step2 : (|ρ| + |a|) * ‖f (0, v)‖ ≤ ((|ρ| + |a|) * C₂) * ‖v‖ ^ r := by
          nlinarith [abs_nonneg ρ, abs_nonneg a]
        have h_step3 : 2 * (1 + |ρ|) * ‖f (t, 0)‖ ≤
            (2 * (1 + |ρ|) * C₁ * (1 / (2 : ℝ) ^ r)) * ‖u‖ ^ r := by
          nlinarith [abs_nonneg ρ]
        have hu_nonneg : 0 ≤ ‖u‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
        have hv_nonneg : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
        have h_c1 : 0 ≤ (|ρ| + |a|) * C₂ + 1 := by
          have : 0 ≤ |ρ| + |a| := add_nonneg (abs_nonneg _) (abs_nonneg _)
          positivity
        have h_c2 : 0 ≤ 2 * (1 + |ρ|) * C₁ * (1 / (2 : ℝ) ^ r) + 2 * (1 / (2 : ℝ) ^ r) := by
          have : 0 ≤ 1 + |ρ| := by linarith [abs_nonneg ρ]
          positivity
        nlinarith
      dsimp only [CA]
      rw [div_mul_eq_mul_div, le_div_iff₀ h1ρ]
      linarith
    let CB : ℝ :=
      |ρ| * CA + ((1 + |ρ|) * C₂ + 1) +
        (2 * (1 + |ρ|) * C₁ * (1 / (2 : ℝ) ^ r) + 2 * (1 / (2 : ℝ) ^ r))
    have hCB_nonneg : 0 ≤ CB := by
      dsimp only [CB]
      have h_one_ρ : 0 ≤ 1 + |ρ| := by linarith [abs_nonneg ρ]
      positivity
    have hB_bound : ∀ u v : X, ‖a • f (a⁻¹ • u, v) - (2 : ℝ) • f ((2⁻¹ : ℝ) • u, v)‖ ≤
        CB * (‖u‖ ^ r + ‖v‖ ^ r) := by
      intro u v
      let t : X := (2⁻¹ : ℝ) • u
      have ht_sub : t - -t = u := by rw [sub_neg_eq_add]; exact half_smul_add_half_smul u
      have h0 := hf t (-t) v 0
      set A : Y := f (u, v) - (2 : ℝ) • f (t, v)
      set B : Y := a • f (a⁻¹ • u, v) - (2 : ℝ) • f (t, v)
      have hlhs : rhoBiadditiveDefect a f t (-t) v 0 = B + f (0, v) + (2 : ℝ) • f (-t, 0) := by
        simp only [rhoBiadditiveDefect_apply, add_neg_cancel, sub_zero, ht_sub, two_smul, B]
        abel_nf
      have hrhs : biadditiveDefect f t (-t) v 0 = A + f (0, v) + (2 : ℝ) • f (-t, 0) := by
        simp only [biadditiveDefect_apply, add_neg_cancel, sub_zero, ht_sub, two_smul, A]
        abel_nf
      rw [hlhs, hrhs, norm_smul, Real.norm_eq_abs, norm_neg, norm_zero,
        Real.zero_rpow hr_pos.ne'] at h0
      have hB_le_lhs : ‖B‖ ≤ ‖B + f (0, v) + (2 : ℝ) • f (-t, 0)‖ +
          ‖f (0, v)‖ + 2 * ‖f (-t, 0)‖ := by
        have h_tri1 := norm_sub_le (B + f (0, v) + (2 : ℝ) • f (-t, 0) - f (0, v))
          ((2 : ℝ) • f (-t, 0))
        have h_tri2 := norm_sub_le (B + f (0, v) + (2 : ℝ) • f (-t, 0)) (f (0, v))
        have h_eq : (B + f (0, v) + (2 : ℝ) • f (-t, 0)) -
            f (0, v) - (2 : ℝ) • f (-t, 0) = B := by abel
        rw [h_eq] at h_tri1
        rw [norm_smul, Real.norm_eq_abs, (by norm_num : |(2 : ℝ)| = 2)] at h_tri1
        linarith
      have hrhs_le : ‖A + f (0, v) + (2 : ℝ) • f (-t, 0)‖ ≤
          ‖A‖ + ‖f (0, v)‖ + 2 * ‖f (-t, 0)‖ := by
        calc
          ‖A + f (0, v) + (2 : ℝ) • f (-t, 0)‖ ≤ ‖A + f (0, v)‖ + ‖(2 : ℝ) • f (-t, 0)‖ :=
            norm_add_le _ _
          _ ≤ ‖A‖ + ‖f (0, v)‖ + 2 * ‖f (-t, 0)‖ := by
            rw [norm_smul, Real.norm_eq_abs, (by norm_num : |(2 : ℝ)| = 2)]
            linarith [norm_add_le A (f (0, v))]
      have ht_pow : ‖t‖ ^ r = (1 / (2 : ℝ) ^ r) * ‖u‖ ^ r := norm_half_smul_rpow r u
      have hft0 : ‖f (-t, 0)‖ ≤ C₁ * ((1 / (2 : ℝ) ^ r) * ‖u‖ ^ r) := by
        calc
          ‖f (-t, 0)‖ ≤ C₁ * ‖-t‖ ^ r := hl0 (-t)
          _ = C₁ * ((1 / (2 : ℝ) ^ r) * ‖u‖ ^ r) := by rw [norm_neg, ht_pow]
      have hf0v : ‖f (0, v)‖ ≤ C₂ * ‖v‖ ^ r := h0r v
      have hA_uv : ‖A‖ ≤ CA * (‖u‖ ^ r + ‖v‖ ^ r) := hA_bound u v
      have hu_nonneg : 0 ≤ ‖u‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
      have hv_nonneg : 0 ≤ ‖v‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
      have h_c1 : 0 ≤ (1 + |ρ|) * C₂ + 1 := by
        have : 0 ≤ 1 + |ρ| := by linarith [abs_nonneg ρ]
        positivity
      have h_c2 : 0 ≤ 2 * (1 + |ρ|) * C₁ * (1 / (2 : ℝ) ^ r) + 2 * (1 / (2 : ℝ) ^ r) := by
        have : 0 ≤ 1 + |ρ| := by linarith [abs_nonneg ρ]
        positivity
      dsimp only [CB]
      nlinarith [abs_nonneg ρ]
    let Cdiff : ℝ := CA + CB
    have hCdiff_nonneg : 0 ≤ Cdiff := add_nonneg hCA_nonneg hCB_nonneg
    have hdiff_bound : ∀ u v : X,
        ‖f (u, v) - a • f (a⁻¹ • u, v)‖ ≤ Cdiff * (‖u‖ ^ r + ‖v‖ ^ r) := by
      intro u v
      have h_eq : f (u, v) - a • f (a⁻¹ • u, v) =
          (f (u, v) - (2 : ℝ) • f ((2⁻¹ : ℝ) • u, v)) -
            (a • f (a⁻¹ • u, v) - (2 : ℝ) • f ((2⁻¹ : ℝ) • u, v)) := by abel
      rw [h_eq]
      calc
        ‖(f (u, v) - (2 : ℝ) • f ((2⁻¹ : ℝ) • u, v)) -
            (a • f (a⁻¹ • u, v) - (2 : ℝ) • f ((2⁻¹ : ℝ) • u, v))‖
          ≤ ‖f (u, v) - (2 : ℝ) • f ((2⁻¹ : ℝ) • u, v)‖ +
              ‖a • f (a⁻¹ • u, v) - (2 : ℝ) • f ((2⁻¹ : ℝ) • u, v)‖ := norm_sub_le _ _
        _ ≤ CA * (‖u‖ ^ r + ‖v‖ ^ r) + CB * (‖u‖ ^ r + ‖v‖ ^ r) :=
            add_le_add (hA_bound u v) (hB_bound u v)
        _ = Cdiff * (‖u‖ ^ r + ‖v‖ ^ r) := by dsimp only [Cdiff]; ring
    let C₃ : ℝ := (1 + Cdiff * (2 : ℝ) ^ r) / (1 - |ρ|)
    refine ⟨C₃, div_nonneg (by positivity) h1ρ.le, fun x y z w ↦ ?_⟩
    have h_split : biadditiveDefect f x y z w =
        rhoBiadditiveDefect a f x y z w +
          (f (x - y, z + w) - a • f (a⁻¹ • (x - y), z + w)) := by
      simp only [biadditiveDefect_apply, rhoBiadditiveDefect_apply]
      abel
    have h0 := hf x y z w
    rw [norm_smul, Real.norm_eq_abs] at h0
    have h_tri : ‖biadditiveDefect f x y z w‖ ≤
        ‖rhoBiadditiveDefect a f x y z w‖ + ‖f (x - y, z + w) - a • f (a⁻¹ • (x - y), z + w)‖ := by
      rw [h_split]
      exact norm_add_le _ _
    have h_diff := hdiff_bound (x - y) (z + w)
    have hxy_r := norm_sub_rpow_le hr_pos x y
    have hzw_r := norm_add_rpow_le hr_pos z w
    have h_mul : (1 - |ρ|) * ‖biadditiveDefect f x y z w‖ ≤
        (1 + Cdiff * (2 : ℝ) ^ r) * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r) := by
      nlinarith
    dsimp only [C₃]
    rw [div_mul_eq_mul_div, le_div_iff₀ h1ρ]
    linarith

private lemma isBiadditive_fixedPoint_rho {X Y : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {K : X × X → Y} (hK : IsBiadditive K) (x z : X) :
    K (x, z) = (2 : ℝ) • K (rhoMap₁ X (x, z)) + (-2 : ℝ) • K (rhoMap₂ X (x, z)) := by
  let u : X := (2⁻¹ : ℝ) • x
  let v : X := (2⁻¹ : ℝ) • z
  have hu2 : u + u = x := half_smul_add_half_smul x
  have hv2 : v + v = z := half_smul_add_half_smul z
  have h_lhs : K (x, z) = (4 : ℝ) • K (u, v) := by
    calc
      K (x, z) = K (u + u, v + v) := by rw [hu2, hv2]
      _ = K (u, v + v) + K (u, v + v) := hK.map_add_left u u (v + v)
      _ = (K (u, v) + K (u, v)) + (K (u, v) + K (u, v)) := by rw [hK.map_add_right u v v]
      _ = (4 : ℝ) • K (u, v) := by
        rw [(by norm_num : (4 : ℝ) = 2 + 2), add_smul, two_smul]
  have h_neg : K (u, -v) = -K (u, v) := hK.map_neg_right u v
  rw [rhoMap₁_apply, rhoMap₂_apply, neg_smul, neg_smul]
  dsimp only
  change K (x, z) = (2 : ℝ) • K (u, v) + -((2 : ℝ) • K (u, -v))
  rw [h_lhs, h_neg, smul_neg, neg_neg, (by norm_num : (4 : ℝ) = 2 + 2), add_smul]

/-- Hyers-Ulam stability for the inhomogeneous four-variable `ρ`-biadditive functional
inequality in a real Banach space with the sharp geometric-series bound `rhoSharpBound`: under
`a ≠ 0`, `|ρ| < 1`, `2 * |ρ| < |1 + a|`, and `2 < r`, there exists a unique biadditive mapping
`K : X × X → Y` satisfying `‖f (x, z) - K (x, z)‖ ≤ rhoSharpBound ρ r x z`. -/
theorem existsUnique_isBiadditive_norm_sub_le_rhoSharp {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a ρ r : ℝ} (ha₀ : a ≠ 0) (hρ : |ρ| < 1) (h2ρ : 2 * |ρ| < |1 + a|) (hr : 2 < r)
    {f : X × X → Y}
    (hf : ∀ x y z w,
      ‖rhoBiadditiveDefect a f x y z w‖ ≤
        ‖ρ • biadditiveDefect f x y z w‖ + (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r)) :
    ∃! K : X × X → Y, IsBiadditive K ∧ ∀ x z, ‖f (x, z) - K (x, z)‖ ≤ rhoSharpBound ρ r x z := by
  let _ := ha₀
  let μ : X × X → ℝ :=
    fun q ↦ (2 * ‖(2⁻¹ : ℝ) • q.1‖ ^ r + 2 * ‖(2⁻¹ : ℝ) • q.2‖ ^ r) / (1 - |ρ|)
  have hμ_nonneg : ∀ x z : X, 0 ≤ μ (x, z) := fun x z ↦
    div_nonneg (add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _))
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _))) (by linarith)
  have hf_step : ∀ x z : X,
      ‖f (x, z) - (2 : ℝ) • f (rhoMap₁ X (x, z)) - (-2 : ℝ) • f (rhoMap₂ X (x, z))‖ ≤ μ (x, z) :=
    norm_sub_directOp_rho_le hρ h2ρ hr hf
  obtain ⟨hμ_sum_p, hμ_ser⟩ := seriesBound_rho_eq (X := X) (ρ := ρ) hr
  have hμ_sum : ∀ x z : X,
      Summable (fun n ↦ (boundingOp 2 (-2) (rhoMap₁ X) (rhoMap₂ X))^[n] μ (x, z)) :=
    fun x z ↦ hμ_sum_p (x, z)
  obtain ⟨K, hK_lim, hK_fix, hK_bound⟩ :=
    exists_tendsto_fixedPoint_norm_sub_le hμ_nonneg hf_step hμ_sum
  obtain ⟨_, _, hK_uniq⟩ :=
    existsUnique_fixedPoint_norm_sub_le hμ_nonneg hf_step hμ_sum
  obtain ⟨C, hC_nonneg, hC_def⟩ := exists_const_norm_biadditiveDefect_le_of_rho_ineq hρ h2ρ hr hf
  have h2r : (4 : ℝ) < (2 : ℝ) ^ r := four_lt_two_rpow hr
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by linarith
  have hq₀ : (0 : ℝ) ≤ 4 / (2 : ℝ) ^ r := div_nonneg (by norm_num) h2r_pos.le
  have hq₁ : (4 : ℝ) / (2 : ℝ) ^ r < 1 := (div_lt_one h2r_pos).mpr h2r
  have hK_biadd : IsBiadditive K := by
    refine isBiadditive_of_biadditiveDefect_eq_zero fun x y z w ↦ ?_
    have h_lim_norm :
        Filter.Tendsto
          (fun n ↦ ‖biadditiveDefect ((directOp 2 (-2) (rhoMap₁ X) (rhoMap₂ X))^[n] f) x y z w‖)
          Filter.atTop (nhds ‖biadditiveDefect K x y z w‖) :=
      (tendsto_biadditiveDefect_of_tendsto (fun ⟨u, v⟩ ↦ hK_lim u v) x y z w).norm
    have h_rhs_lim :
        Filter.Tendsto
          (fun n : ℕ ↦ (4 / (2 : ℝ) ^ r) ^ n * C * (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r))
          Filter.atTop (nhds 0) := by
      simpa using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const C).mul_const
          (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r)
    have h_le_zero : ‖biadditiveDefect K x y z w‖ ≤ 0 :=
      le_of_tendsto_of_tendsto h_lim_norm h_rhs_lim
        (Filter.Eventually.of_forall fun n ↦
          norm_biadditiveDefect_iterate_directOp_rho_le hC_nonneg hC_def n x y z w)
    exact norm_eq_zero.mp (le_antisymm h_le_zero (norm_nonneg _))
  have hK_sharp : ∀ x z : X, ‖f (x, z) - K (x, z)‖ ≤ rhoSharpBound ρ r x z := fun x z ↦ by
    rw [← hμ_ser x z]
    exact hK_bound x z
  refine ⟨K, ⟨hK_biadd, hK_sharp⟩, ?_⟩
  rintro K' ⟨hK'_biadd, hK'_sharp⟩
  have hK'_eq :=
    hK_uniq K' ⟨fun x z ↦ isBiadditive_fixedPoint_rho hK'_biadd x z, fun x z ↦ by
      rw [hμ_ser x z]; exact hK'_sharp x z⟩
  have hK_eq := hK_uniq K ⟨hK_fix, hK_bound⟩
  exact hK'_eq.trans hK_eq.symm

/-- Hyers-Ulam stability for the inhomogeneous four-variable `ρ`-biadditive functional
inequality with the source paper's constant `rhoPaperBound`, which holds whenever `5 ≤ 2 ^ r` in
addition to `a ≠ 0`, `|ρ| < 1`, `2 * |ρ| < |1 + a|`, and `2 < r`. -/
theorem existsUnique_isBiadditive_norm_sub_le_rhoPaper {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a ρ r : ℝ} (ha₀ : a ≠ 0) (hρ : |ρ| < 1) (h2ρ : 2 * |ρ| < |1 + a|)
    (hr : 2 < r) (h5 : (5 : ℝ) ≤ (2 : ℝ) ^ r)
    {f : X × X → Y}
    (hf : ∀ x y z w,
      ‖rhoBiadditiveDefect a f x y z w‖ ≤
        ‖ρ • biadditiveDefect f x y z w‖ + (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r)) :
    ∃! K : X × X → Y, IsBiadditive K ∧ ∀ x z, ‖f (x, z) - K (x, z)‖ ≤ rhoPaperBound ρ r x z := by
  obtain ⟨K, ⟨hK_biadd, hK_sharp⟩, hK_uniq⟩ :=
    existsUnique_isBiadditive_norm_sub_le_rhoSharp ha₀ hρ h2ρ hr hf
  refine ⟨K, ⟨hK_biadd, fun x z ↦
    (hK_sharp x z).trans (rhoSharpBound_le_rhoPaperBound hρ hr h5 x z)⟩, ?_⟩
  rintro K' ⟨hK'_biadd, hK'_paper⟩
  have hK'_fix : ∀ x z : X,
      K' (x, z) = (2 : ℝ) • K' (rhoMap₁ X (x, z)) + (-2 : ℝ) • K' (rhoMap₂ X (x, z)) :=
    fun x z ↦ isBiadditive_fixedPoint_rho hK'_biadd x z
  have hK_fix : ∀ x z : X,
      K (x, z) = (2 : ℝ) • K (rhoMap₁ X (x, z)) + (-2 : ℝ) • K (rhoMap₂ X (x, z)) :=
    fun x z ↦ isBiadditive_fixedPoint_rho hK_biadd x z
  funext p
  rcases p with ⟨x, z⟩
  have h_diff_n : ∀ n : ℕ, ‖K' (x, z) - K (x, z)‖ ≤
      (4 / (2 : ℝ) ^ r) ^ n * (rhoPaperBound ρ r x z + rhoSharpBound ρ r x z) := by
    intro n
    induction n generalizing x z with
    | zero =>
      simp only [pow_zero, one_mul]
      calc
        ‖K' (x, z) - K (x, z)‖ = ‖(f (x, z) - K (x, z)) - (f (x, z) - K' (x, z))‖ := by abel_nf
        _ ≤ ‖f (x, z) - K (x, z)‖ + ‖f (x, z) - K' (x, z)‖ := norm_sub_le _ _
        _ ≤ rhoSharpBound ρ r x z + rhoPaperBound ρ r x z :=
          add_le_add (hK_sharp x z) (hK'_paper x z)
        _ = rhoPaperBound ρ r x z + rhoSharpBound ρ r x z := add_comm _ _
    | succ n ih =>
      rw [hK'_fix x z, hK_fix x z]
      have h_eq : ((2 : ℝ) • K' (rhoMap₁ X (x, z)) + (-2 : ℝ) • K' (rhoMap₂ X (x, z))) -
          ((2 : ℝ) • K (rhoMap₁ X (x, z)) + (-2 : ℝ) • K (rhoMap₂ X (x, z))) =
          (2 : ℝ) • (K' (rhoMap₁ X (x, z)) - K (rhoMap₁ X (x, z))) +
            (-2 : ℝ) • (K' (rhoMap₂ X (x, z)) - K (rhoMap₂ X (x, z))) := by
        simp only [smul_sub]; abel
      rw [h_eq]
      have h_b1 : rhoPaperBound ρ r ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • z) =
          (1 / (2 : ℝ) ^ r) * rhoPaperBound ρ r x z := by
        rw [rhoPaperBound_apply, rhoPaperBound_apply,
          norm_half_smul_rpow r ((2⁻¹ : ℝ) • x), norm_half_smul_rpow r ((2⁻¹ : ℝ) • z)]
        ring
      have h_b2 : rhoSharpBound ρ r ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • z) =
          (1 / (2 : ℝ) ^ r) * rhoSharpBound ρ r x z := by
        rw [rhoSharpBound_apply, rhoSharpBound_apply,
          norm_half_smul_rpow r ((2⁻¹ : ℝ) • x), norm_half_smul_rpow r ((2⁻¹ : ℝ) • z)]
        ring
      have h_neg_z :
          ‖(2⁻¹ : ℝ) • (-(2⁻¹ : ℝ) • z)‖ ^ r = (1 / (2 : ℝ) ^ r) * ‖(2⁻¹ : ℝ) • z‖ ^ r := by
        rw [neg_smul, smul_neg, norm_neg, norm_half_smul_rpow]
      have h_b3 : rhoPaperBound ρ r ((2⁻¹ : ℝ) • x) (-(2⁻¹ : ℝ) • z) =
          (1 / (2 : ℝ) ^ r) * rhoPaperBound ρ r x z := by
        rw [rhoPaperBound_apply, rhoPaperBound_apply,
          norm_half_smul_rpow r ((2⁻¹ : ℝ) • x), h_neg_z]
        ring
      have h_b4 : rhoSharpBound ρ r ((2⁻¹ : ℝ) • x) (-(2⁻¹ : ℝ) • z) =
          (1 / (2 : ℝ) ^ r) * rhoSharpBound ρ r x z := by
        rw [rhoSharpBound_apply, rhoSharpBound_apply,
          norm_half_smul_rpow r ((2⁻¹ : ℝ) • x), h_neg_z]
        ring
      calc
        ‖(2 : ℝ) • (K' (rhoMap₁ X (x, z)) - K (rhoMap₁ X (x, z))) +
            (-2 : ℝ) • (K' (rhoMap₂ X (x, z)) - K (rhoMap₂ X (x, z)))‖
          ≤ 2 * ‖K' (rhoMap₁ X (x, z)) - K (rhoMap₁ X (x, z))‖ +
              2 * ‖K' (rhoMap₂ X (x, z)) - K (rhoMap₂ X (x, z))‖ := by
            have h_tri := norm_add_le
              ((2 : ℝ) • (K' (rhoMap₁ X (x, z)) - K (rhoMap₁ X (x, z))))
              ((-2 : ℝ) • (K' (rhoMap₂ X (x, z)) - K (rhoMap₂ X (x, z))))
            simp only [norm_smul, Real.norm_eq_abs, abs_neg,
              (by norm_num : |(2 : ℝ)| = 2)] at h_tri
            exact h_tri
        _ ≤ 2 * ((4 / (2 : ℝ) ^ r) ^ n *
              (rhoPaperBound ρ r ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • z) +
                rhoSharpBound ρ r ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • z))) +
            2 * ((4 / (2 : ℝ) ^ r) ^ n *
              (rhoPaperBound ρ r ((2⁻¹ : ℝ) • x) (-(2⁻¹ : ℝ) • z) +
                rhoSharpBound ρ r ((2⁻¹ : ℝ) • x) (-(2⁻¹ : ℝ) • z))) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih _ _) (by norm_num))
              (mul_le_mul_of_nonneg_left (ih _ _) (by norm_num))
        _ = (4 / (2 : ℝ) ^ r) ^ (n + 1) * (rhoPaperBound ρ r x z + rhoSharpBound ρ r x z) := by
            rw [h_b1, h_b2, h_b3, h_b4, pow_succ']
            ring
  have h2r : (4 : ℝ) < (2 : ℝ) ^ r := four_lt_two_rpow hr
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by linarith
  have hq₀ : (0 : ℝ) ≤ 4 / (2 : ℝ) ^ r := div_nonneg (by norm_num) h2r_pos.le
  have hq₁ : (4 : ℝ) / (2 : ℝ) ^ r < 1 := (div_lt_one h2r_pos).mpr h2r
  have h_lim : Filter.Tendsto
      (fun n : ℕ ↦ (4 / (2 : ℝ) ^ r) ^ n * (rhoPaperBound ρ r x z + rhoSharpBound ρ r x z))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const
      (rhoPaperBound ρ r x z + rhoSharpBound ρ r x z)
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (ge_of_tendsto' h_lim h_diff_n) (norm_nonneg _)))

/-- Counterexample on `ℝ` (`a = 1`, `ρ = -2`, `r = 3`, `f (x, z) = 1`) showing that omitting
`|ρ| < 1` in the inhomogeneous `ρ`-biadditive inequality breaks existence of a biadditive
approximation. -/
theorem counterexample_thm3_3_missing_abs_rho :
    let a : ℝ := 1
    let ρ : ℝ := -2
    let r : ℝ := 3
    let f : ℝ × ℝ → ℝ := fun _ ↦ 1
    a ≠ 0 ∧ 2 * ρ ≤ |1 + a| ∧ 2 < r ∧
      (∀ x y z w : ℝ,
        ‖rhoBiadditiveDefect a f x y z w‖ ≤
          ‖ρ • biadditiveDefect f x y z w‖ + (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r)) ∧
      ¬ ∃ K : ℝ × ℝ → ℝ, IsBiadditive K ∧ ∀ x z, ‖f (x, z) - K (x, z)‖ ≤ rhoPaperBound ρ r x z := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun x y z w ↦ ?_, ?_⟩
  · simp only [rhoBiadditiveDefect_apply, biadditiveDefect_apply, Real.norm_eq_abs, smul_eq_mul]
    have h_pos : 0 ≤ |x| ^ (3 : ℝ) + |y| ^ (3 : ℝ) + |z| ^ (3 : ℝ) + |w| ^ (3 : ℝ) := by
      positivity
    calc
      |(1 : ℝ) + 1 * 1 - 2 • 1 + 2 • 1| ≤ |(-2 : ℝ) * (1 + 1 - 2 • 1 + 2 • 1)| := by
        norm_num
      _ ≤ |(-2 : ℝ) * (1 + 1 - 2 • 1 + 2 • 1)| +
            (|x| ^ (3 : ℝ) + |y| ^ (3 : ℝ) + |z| ^ (3 : ℝ) + |w| ^ (3 : ℝ)) :=
        le_add_of_nonneg_right h_pos
  · rintro ⟨K, hK_biadd, hK_bound⟩
    have h0 := hK_bound 0 0
    simp [rhoPaperBound_apply, hK_biadd.map_zero_left 0] at h0
    linarith

/-- Counterexample on `ℝ` (`a = -1`, `ρ = 0`, `r = 3`, `f (x, z) = 1`) showing that relaxing
`2 * |ρ| < |1 + a|` to non-strict `2 * ρ ≤ |1 + a|` allows `f (0, 0) ≠ 0` and breaks existence
of a biadditive approximation. -/
theorem counterexample_thm3_3_non_strict_2rho :
    let a : ℝ := -1
    let ρ : ℝ := 0
    let r : ℝ := 3
    let f : ℝ × ℝ → ℝ := fun _ ↦ 1
    a ≠ 0 ∧ |ρ| < 1 ∧ 2 * ρ ≤ |1 + a| ∧ 2 < r ∧
      (∀ x y z w : ℝ,
        ‖rhoBiadditiveDefect a f x y z w‖ ≤
          ‖ρ • biadditiveDefect f x y z w‖ + (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r)) ∧
      f (0, 0) ≠ 0 ∧
      ¬ ∃ K : ℝ × ℝ → ℝ, IsBiadditive K ∧ ∀ x z, ‖f (x, z) - K (x, z)‖ ≤ rhoSharpBound ρ r x z := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun x y z w ↦ ?_, by norm_num, ?_⟩
  · simp only [rhoBiadditiveDefect_apply, biadditiveDefect_apply, Real.norm_eq_abs, smul_eq_mul]
    have h_pos : 0 ≤ |x| ^ (3 : ℝ) + |y| ^ (3 : ℝ) + |z| ^ (3 : ℝ) + |w| ^ (3 : ℝ) := by
      positivity
    calc
      |(1 : ℝ) + (-1 : ℝ) * 1 - 2 • 1 + 2 • 1| ≤ |(0 : ℝ) * (1 + 1 - 2 • 1 + 2 • 1)| := by
        norm_num
      _ ≤ |(0 : ℝ) * (1 + 1 - 2 • 1 + 2 • 1)| +
            (|x| ^ (3 : ℝ) + |y| ^ (3 : ℝ) + |z| ^ (3 : ℝ) + |w| ^ (3 : ℝ)) :=
        le_add_of_nonneg_right h_pos
  · rintro ⟨K, hK_biadd, hK_bound⟩
    have h0 := hK_bound 0 0
    simp [rhoSharpBound_apply, hK_biadd.map_zero_left 0] at h0
    linarith

end Inhomogeneous

/-! ### Part 5: Infinite-Dimensional Non-Vacuity Witness on `ℕ →ᵇ ℝ` -/

section NonVacuity

/-- Concrete non-biadditive map `(x, z) ↦ x * z + (1 / 10 : ℝ) • z ^ 3` on `ℕ →ᵇ ℝ` used as an
infinite-dimensional non-vacuity witness for the `ρ`-biadditive stability theorems. -/
noncomputable def bcfSmallCubicPerturb (p : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) : ℕ →ᵇ ℝ :=
  p.1 * p.2 + (1 / 10 : ℝ) • p.2 ^ 3

theorem bcfSmallCubicPerturb_def :
    bcfSmallCubicPerturb =
      fun p : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) ↦ p.1 * p.2 + (1 / 10 : ℝ) • p.2 ^ 3 := by rfl

@[simp, grind =]
theorem bcfSmallCubicPerturb_apply (p : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ)) :
    bcfSmallCubicPerturb p = p.1 * p.2 + (1 / 10 : ℝ) • p.2 ^ 3 := by rfl

private lemma rhoBiadditiveDefect_bcfSmallCubicPerturb (x y z w : ℕ →ᵇ ℝ) :
    rhoBiadditiveDefect 2 bcfSmallCubicPerturb x y z w =
      (1 / 10 : ℝ) • (z ^ 3 + (3 : ℝ) • (z ^ 2 * w) + (9 : ℝ) • (z * w ^ 2) + (3 : ℝ) • w ^ 3) := by
  ext n
  simp only [rhoBiadditiveDefect_apply, bcfSmallCubicPerturb_apply, FunLike.coe_add,
    FunLike.coe_sub, FunLike.coe_mul, FunLike.coe_smul, FunLike.coe_pow,
    Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul,
    two_nsmul]
  ring

/-- Concrete non-vacuity witness on the infinite-dimensional Banach space `ℕ →ᵇ ℝ`: with
`a = 2`, `ρ = 1 / 4`, and `r = 3`, the non-biadditive map `bcfSmallCubicPerturb` jointly
satisfies all hypotheses of `existsUnique_isBiadditive_norm_sub_le_rhoPaper` (and
`existsUnique_isBiadditive_norm_sub_le_rhoSharp`), and its unique biadditive approximation is the
non-zero pointwise multiplication map `(x, z) ↦ x * z`. -/
theorem bcfCubicPerturb_rho_witness :
    let a : ℝ := 2
    let ρ : ℝ := 1 / 4
    let r : ℝ := 3
    ¬ FiniteDimensional ℝ (ℕ →ᵇ ℝ) ∧
      ¬ IsBiadditive bcfSmallCubicPerturb ∧
      a ≠ 0 ∧ |ρ| < 1 ∧ 2 * |ρ| < |1 + a| ∧ 2 < r ∧ (5 : ℝ) ≤ (2 : ℝ) ^ r ∧
      (∀ x y z w : ℕ →ᵇ ℝ,
        ‖rhoBiadditiveDefect a bcfSmallCubicPerturb x y z w‖ ≤
          ‖ρ • biadditiveDefect bcfSmallCubicPerturb x y z w‖ +
            (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r)) ∧
      IsBiadditive (fun p : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) ↦ p.1 * p.2) ∧
      (fun p : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) ↦ p.1 * p.2) ≠ 0 ∧
      ∃! K : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ),
        (IsBiadditive K ∧
          ∀ x z, ‖bcfSmallCubicPerturb (x, z) - K (x, z)‖ ≤ rhoPaperBound ρ r x z) ∧
        K = fun p ↦ p.1 * p.2 := by
  intro a ρ r
  have h_not_fd : ¬ FiniteDimensional ℝ (ℕ →ᵇ ℝ) := not_finiteDimensional_bcf_nat_real
  have h_not_biadd : ¬ IsBiadditive bcfSmallCubicPerturb := by
    intro hbi
    have hval := DFunLike.congr_fun (hbi.map_zero_left 1) 0
    simp [bcfSmallCubicPerturb_apply] at hval
  have h5 : (5 : ℝ) ≤ (2 : ℝ) ^ r := by
    dsimp only [r]
    norm_num
  have hf_ineq : ∀ x y z w : ℕ →ᵇ ℝ,
      ‖rhoBiadditiveDefect a bcfSmallCubicPerturb x y z w‖ ≤
        ‖ρ • biadditiveDefect bcfSmallCubicPerturb x y z w‖ +
          (‖x‖ ^ r + ‖y‖ ^ r + ‖z‖ ^ r + ‖w‖ ^ r) := by
    intro x y z w
    dsimp only [a, ρ, r]
    rw [rhoBiadditiveDefect_bcfSmallCubicPerturb, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num)]
    have h_tri :
        ‖z ^ 3 + (3 : ℝ) • (z ^ 2 * w) + (9 : ℝ) • (z * w ^ 2) + (3 : ℝ) • w ^ 3‖ ≤
          ‖z‖ ^ 3 + 3 * ‖z‖ ^ 2 * ‖w‖ + 9 * ‖z‖ * ‖w‖ ^ 2 + 3 * ‖w‖ ^ 3 := by
      have h1 : ‖z ^ 3 + (3 : ℝ) • (z ^ 2 * w) + (9 : ℝ) • (z * w ^ 2) + (3 : ℝ) • w ^ 3‖ ≤
          ‖z ^ 3‖ + ‖(3 : ℝ) • (z ^ 2 * w)‖ + ‖(9 : ℝ) • (z * w ^ 2)‖ + ‖(3 : ℝ) • w ^ 3‖ := by
        linarith [norm_add_le (z ^ 3 + (3 : ℝ) • (z ^ 2 * w) + (9 : ℝ) • (z * w ^ 2))
          ((3 : ℝ) • w ^ 3),
          norm_add_le (z ^ 3 + (3 : ℝ) • (z ^ 2 * w)) ((9 : ℝ) • (z * w ^ 2)),
          norm_add_le (z ^ 3) ((3 : ℝ) • (z ^ 2 * w))]
      have hz3 : ‖z ^ 3‖ ≤ ‖z‖ ^ 3 := norm_pow_le' z (by omega)
      have hw3 : ‖w ^ 3‖ ≤ ‖w‖ ^ 3 := norm_pow_le' w (by omega)
      have hz2w : ‖z ^ 2 * w‖ ≤ ‖z‖ ^ 2 * ‖w‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le' z (by omega))
          (norm_nonneg _))
      have hzw2 : ‖z * w ^ 2‖ ≤ ‖z‖ * ‖w‖ ^ 2 :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_pow_le' w (by omega))
          (norm_nonneg _))
      simp only [norm_smul, Real.norm_eq_abs, (by norm_num : |(3 : ℝ)| = 3),
        (by norm_num : |(9 : ℝ)| = 9)] at h1
      linarith
    have hu : 0 ≤ ‖z‖ := norm_nonneg z
    have hv : 0 ≤ ‖w‖ := norm_nonneg w
    have h_amgm1 : 3 * ‖z‖ ^ 2 * ‖w‖ ≤ 2 * ‖z‖ ^ 3 + ‖w‖ ^ 3 := by
      nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
    have h_amgm2 : 9 * ‖z‖ * ‖w‖ ^ 2 ≤ 3 * ‖z‖ ^ 3 + 6 * ‖w‖ ^ 3 := by
      nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
    have h_zw_bound :
        (1 / 10 : ℝ) * ‖z ^ 3 + (3 : ℝ) • (z ^ 2 * w) + (9 : ℝ) • (z * w ^ 2) + (3 : ℝ) • w ^ 3‖ ≤
          ‖z‖ ^ (3 : ℝ) + ‖w‖ ^ (3 : ℝ) := by
      have hz_rpow : ‖z‖ ^ (3 : ℝ) = ‖z‖ ^ (3 : ℕ) := by norm_cast
      have hw_rpow : ‖w‖ ^ (3 : ℝ) = ‖w‖ ^ (3 : ℕ) := by norm_cast
      rw [hz_rpow, hw_rpow]
      linarith [pow_nonneg hu 3]
    have h_extra_nonneg :
        0 ≤ ‖(1 / 4 : ℝ) • biadditiveDefect bcfSmallCubicPerturb x y z w‖ +
          (‖x‖ ^ (3 : ℝ) + ‖y‖ ^ (3 : ℝ)) := by
      positivity
    linarith
  let K₀ : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ) := fun p ↦ p.1 * p.2
  have hK₀_biadd : IsBiadditive K₀ := by
    rw [isBiadditive_iff]
    exact ⟨fun x y w ↦ add_mul x y w, fun x z w ↦ mul_add x z w⟩
  have hK₀_ne : K₀ ≠ 0 := by
    intro hzero
    have h1 := DFunLike.congr_fun (congr_fun hzero (1, 1)) 0
    simp [K₀] at h1
  have hK₀_err : ∀ x z : ℕ →ᵇ ℝ,
      ‖bcfSmallCubicPerturb (x, z) - K₀ (x, z)‖ ≤ rhoPaperBound ρ r x z := by
    intro x z
    have h_sharp : ‖bcfSmallCubicPerturb (x, z) - K₀ (x, z)‖ ≤ rhoSharpBound ρ r x z := by
      have h_diff : bcfSmallCubicPerturb (x, z) - K₀ (x, z) = (1 / 10 : ℝ) • z ^ 3 := by
        simp [bcfSmallCubicPerturb_apply, K₀]
      rw [h_diff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), rhoSharpBound_apply]
      have h_bound_val :
          ((2 : ℝ) ^ (r + 1) / ((2 : ℝ) ^ r - 4)) *
            ((‖(2⁻¹ : ℝ) • x‖ ^ r + ‖(2⁻¹ : ℝ) • z‖ ^ r) / (1 - |ρ|)) =
            (2 / 3 : ℝ) * (‖x‖ ^ 3 + ‖z‖ ^ 3) := by
        dsimp only [ρ, r]
        rw [norm_half_smul_rpow 3 x, norm_half_smul_rpow 3 z]
        norm_num
        ring
      rw [h_bound_val]
      have hz3 : ‖z ^ 3‖ ≤ ‖z‖ ^ 3 := norm_pow_le' z (by omega)
      have hx3 : 0 ≤ ‖x‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
      calc
        (1 / 10 : ℝ) * ‖z ^ 3‖ ≤ (1 / 10 : ℝ) * ‖z‖ ^ 3 := by linarith
        _ ≤ (2 / 3 : ℝ) * (‖x‖ ^ 3 + ‖z‖ ^ 3) := by linarith [pow_nonneg (norm_nonneg z) 3]
    exact h_sharp.trans (rhoSharpBound_le_rhoPaperBound (by dsimp only [ρ]; norm_num)
      (by dsimp only [r]; norm_num) h5 x z)
  obtain ⟨K, hK_spec, hK_uniq⟩ :=
    existsUnique_isBiadditive_norm_sub_le_rhoPaper (by dsimp only [a]; norm_num)
      (by dsimp only [ρ]; norm_num) (by dsimp only [a, ρ]; norm_num)
      (by dsimp only [r]; norm_num) h5 hf_ineq
  have hK_eq_K₀ : K = K₀ := (hK_uniq K₀ ⟨hK₀_biadd, hK₀_err⟩).symm
  refine ⟨h_not_fd, h_not_biadd, by dsimp only [a]; norm_num, by dsimp only [ρ]; norm_num,
    by dsimp only [a, ρ]; norm_num, by dsimp only [r]; norm_num, h5, hf_ineq,
    hK₀_biadd, hK₀_ne, ?_⟩
  refine ⟨K, ⟨hK_spec, hK_eq_K₀⟩, ?_⟩
  rintro K' ⟨hK'_spec, _⟩
  exact hK_uniq K' hK'_spec

end NonVacuity

end Papers.arxiv_2406_15389
