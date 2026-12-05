module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaranjan Pradhan, Madan Mohan Soren,
   "Weighted Approximation By Max-Product Generalized Exponential Sampling Series",
   arXiv:2409.14884, https://arxiv.org/abs/2409.14884. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Papers.arxiv_2409_14884.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weighted Function Spaces and Weighted Logarithmic Modulus of Continuity

This module formalizes the logarithmic weight functions, weighted function spaces on `(0, ∞)`,
weighted supremum norm, normed linear space structure on `WeightedLogUC`, and the weighted
logarithmic modulus of continuity with all five of its fundamental properties under standard
Lean axioms:

1. **Logarithmic weight functions**:
   `omegaBar x = 1 / (1 + (Real.log x) ^ 2)` and `psiWeight x = 1 + (Real.log x) ^ 2`, together
   with positivity, reciprocal identities, `2 * |log x| * omegaBar x ≤ 1`, multiplicative
   growth `psiWeight (x * y) ≤ 2 * psiWeight x * psiWeight y`, and log-uniform continuity of
   `omegaBar`.
2. **Weighted function spaces and weighted norm**:
   `IsWeightedBounded` (`𝓑^{ω̄}(ℝ₊)`), `IsWeightedLogUC` (`𝓤𝓑^{ω̄}(ℝ₊)`), and
   `IsWeightedLogUCNonneg` (`𝓤𝓑₊^{ω̄}(ℝ₊)`), their closure and pointwise continuity properties,
   `weightedNorm f = ‖f‖_{ω̄}`, and the genuine normed real vector space `WeightedLogUC` with
   concrete norm-1 nontriviality witness `psiWeightMem`.
3. **Weighted logarithmic modulus of continuity**:
   `weightedLogModulus f δ = Ω(f, δ)`, its nonnegativity, upper bound `3 * weightedNorm f`, and
   all five fundamental properties: monotonicity in `δ`, finiteness for `IsWeightedBounded f`,
   both the sharp linear scaling bound `2 * (1 + l) * (1 + δ ^ 2) * Ω(f, δ)` and the cubic bound
   `2 * (1 + l) ^ 3 * (1 + δ ^ 2) * Ω(f, δ)`, the fifth-power pointwise oscillation bound
   `|f h - f x| ≤ 16 * (1 + δ ^ 2) ^ 2 * (1 + (Real.log x) ^ 2) *
     (1 + |Real.log h - Real.log x| ^ 5 / δ ^ 5) * Ω(f, δ)`,
   and `Ω(f, δ) → 0` as `δ → 0⁺` for `IsWeightedLogUC f`.

## Main declarations

- `omegaBar`, `psiWeight`, `omegaBar_def`, `omegaBar_apply`, `psiWeight_def`, `psiWeight_apply`,
  `omegaBar_pos`, `omegaBar_le_one`, `psiWeight_pos`, `one_le_psiWeight`,
  `omegaBar_mul_psiWeight`, `one_div_omegaBar_eq_psiWeight`, `two_mul_abs_log_mul_omegaBar_le_one`,
  `psiWeight_mul_le`, `isLogUniformContinuous_omegaBar`: weight function calculus.
- `IsWeightedBounded`, `IsWeightedLogUC`, `IsWeightedLogUCNonneg`, closure lemmas,
  `IsWeightedLogUC.isLogUniformContinuousAt`, `IsWeightedLogUC.continuousAt`,
  `isWeightedLogUC_psiWeight`, `isWeightedLogUCNonneg_psiWeight`: weighted spaces on `(0, ∞)`.
- `weightedNorm`, `weightedNorm_def`, `weightedNorm_nonneg`,
  `IsWeightedBounded.bddAbove_weighted`, `IsWeightedBounded.omegaBar_mul_abs_le_weightedNorm`,
  `IsWeightedBounded.abs_le_psiWeight_mul_weightedNorm`, `weightedNorm_le_iff`,
  `weightedNorm_zero`, `weightedNorm_neg`, `weightedNorm_const_mul`, `weightedNorm_add_le`,
  `weightedNorm_sub_le`, `weightedNorm_eq_zero_iff_eq_zero_on`: weighted supremum norm API.
- `WeightedLogUC`, `WeightedLogUC.extend`, `psiWeightMem`, `norm_psiWeightMem`: normed vector
  space realization of `𝓤𝓑^{ω̄}(ℝ₊)`.
- `weightedLogModulus`, `weightedLogModulus_def`, `weightedLogModulus_nonneg`,
  `weightedLogModulus_of_neg`, `weightedLogModulus_bddAbove`, `div_le_weightedLogModulus`,
  `weightedLogModulus_le_iff`, `weightedLogModulus_mono`,
  `weightedLogModulus_le_three_mul_weightedNorm`, `weightedLogModulus_mul_le_linear`,
  `weightedLogModulus_mul_le`, `abs_sub_le_weightedLogModulus`,
  `tendsto_weightedLogModulus_nhdsGT_zero`: weighted logarithmic modulus of continuity and all
  five fundamental properties.

## Source correspondence

Corresponds to Section 2 (weighted function spaces, Definition 2.4, and Lemma 2.5) of
Satyaranjan Pradhan and Madan Mohan Soren, "Weighted Approximation By Max-Product Generalized
Exponential Sampling Series" (`arXiv:2409.14884`, `main.tex`):
- Weight `ω̄(x) = (1 + log² x)⁻¹` and spaces `𝓑^{ω̄}(ℝ₊)`, `𝓤𝓑^{ω̄}(ℝ₊)`, `𝓤𝓑₊^{ω̄}(ℝ₊)` with
  norm `‖f‖_{ω̄}`: `omegaBar`, `psiWeight`, `IsWeightedBounded`, `IsWeightedLogUC`,
  `IsWeightedLogUCNonneg`, `weightedNorm`, and `WeightedLogUC`.
- Definition 2.4 (`Ω(f, δ)`): `weightedLogModulus`. In the source paper, `𝒞₂(ℝ⁺)` and `𝒞₂*(ℝ⁺)`
  denote the weighted bounded and weighted log-uniformly continuous spaces on `(0, ∞)`.
- Lemma 2.5(1)–(5): `weightedLogModulus_mono`, `weightedLogModulus_le_three_mul_weightedNorm`,
  `weightedLogModulus_mul_le_linear` / `weightedLogModulus_mul_le` (normalizing the paper's
  typographical `μ(f, δ)` to `Ω(f, δ)`), `abs_sub_le_weightedLogModulus` (making the tacit
  `δ > 0` explicit), and `tendsto_weightedLogModulus_nhdsGT_zero` (with right-hand limit
  `δ → 0⁺`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14884

open Set Real Filter
open scoped Topology Pointwise

/-! ### Logarithmic weight functions -/

/-- The logarithmic weight `ω̄(x) = 1 / (1 + (log x) ^ 2)`. -/
noncomputable def omegaBar (x : ℝ) : ℝ :=
  1 / (1 + (Real.log x) ^ 2)

/-- Definitional unfolding of `omegaBar`. -/
theorem omegaBar_def (x : ℝ) : omegaBar x = 1 / (1 + (Real.log x) ^ 2) :=
  rfl

/-- Pointwise evaluation of `omegaBar`. -/
@[simp, grind =]
theorem omegaBar_apply (x : ℝ) : omegaBar x = 1 / (1 + (Real.log x) ^ 2) :=
  rfl

/-- The reciprocal logarithmic growth weight `ψ(x) = 1 + (log x) ^ 2`. -/
noncomputable def psiWeight (x : ℝ) : ℝ :=
  1 + (Real.log x) ^ 2

/-- Definitional unfolding of `psiWeight`. -/
theorem psiWeight_def (x : ℝ) : psiWeight x = 1 + (Real.log x) ^ 2 :=
  rfl

/-- Pointwise evaluation of `psiWeight`. -/
@[simp, grind =]
theorem psiWeight_apply (x : ℝ) : psiWeight x = 1 + (Real.log x) ^ 2 :=
  rfl

/-- `omegaBar 1 = 1`. -/
theorem omegaBar_one : omegaBar 1 = 1 := by
  simp

/-- `psiWeight 1 = 1`. -/
theorem psiWeight_one : psiWeight 1 = 1 := by
  simp

/-- Positivity of `psiWeight x` for all `x : ℝ`. -/
theorem psiWeight_pos (x : ℝ) : 0 < psiWeight x := by
  rw [psiWeight_def]
  positivity

/-- Lower bound `1 ≤ psiWeight x` for all `x : ℝ`. -/
theorem one_le_psiWeight (x : ℝ) : 1 ≤ psiWeight x := by
  rw [psiWeight_def]
  linarith [sq_nonneg (Real.log x)]

/-- Positivity of `omegaBar x` for all `x : ℝ`. -/
theorem omegaBar_pos (x : ℝ) : 0 < omegaBar x := by
  rw [omegaBar_def]
  positivity

/-- Upper bound `omegaBar x ≤ 1` for all `x : ℝ`. -/
theorem omegaBar_le_one (x : ℝ) : omegaBar x ≤ 1 := by
  rw [omegaBar_def]
  exact div_le_one_of_le₀ (by simpa [psiWeight_def] using one_le_psiWeight x)
    (psiWeight_pos x).le

/-- Reciprocal identity `omegaBar x * psiWeight x = 1`. -/
theorem omegaBar_mul_psiWeight (x : ℝ) : omegaBar x * psiWeight x = 1 := by
  rw [omegaBar_def, psiWeight_def, one_div_mul_cancel (by positivity)]

/-- Reciprocal identity `psiWeight x * omegaBar x = 1`. -/
theorem psiWeight_mul_omegaBar (x : ℝ) : psiWeight x * omegaBar x = 1 := by
  rw [mul_comm, omegaBar_mul_psiWeight]

/-- Reciprocal representation `1 / omegaBar x = psiWeight x`. -/
theorem one_div_omegaBar_eq_psiWeight (x : ℝ) : 1 / omegaBar x = psiWeight x := by
  rw [omegaBar_def, psiWeight_def, one_div_one_div]

/-- Elementary inequality `2 * |log x| * omegaBar x ≤ 1`. -/
theorem two_mul_abs_log_mul_omegaBar_le_one (x : ℝ) :
    2 * |Real.log x| * omegaBar x ≤ 1 := by
  rw [omegaBar_def, mul_one_div, div_le_one (by positivity)]
  nlinarith [sq_nonneg (|Real.log x| - 1), sq_abs (Real.log x)]

/-- Multiplicative growth bound `psiWeight (x * y) ≤ 2 * psiWeight x * psiWeight y` for
`x, y > 0`. -/
theorem psiWeight_mul_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    psiWeight (x * y) ≤ 2 * psiWeight x * psiWeight y := by
  rw [psiWeight_def, psiWeight_def, psiWeight_def, Real.log_mul hx.ne' hy.ne']
  nlinarith [sq_nonneg (Real.log x - Real.log y), sq_nonneg (Real.log x * Real.log y)]

/-- `omegaBar` is 1-Lipschitz with respect to `Real.log`. -/
theorem abs_omegaBar_sub_le (x y : ℝ) : |omegaBar x - omegaBar y| ≤ |Real.log x - Real.log y| := by
  have hpx : 0 < psiWeight x := psiWeight_pos x
  have hpy : 0 < psiWeight y := psiWeight_pos y
  have hdiff : omegaBar x - omegaBar y =
      (Real.log y - Real.log x) * (Real.log y + Real.log x) / (psiWeight x * psiWeight y) := by
    rw [omegaBar_def, omegaBar_def, psiWeight_def, psiWeight_def]
    field_simp [hpx.ne', hpy.ne']
    ring
  rw [hdiff, abs_div, abs_mul, abs_sub_comm (Real.log y) (Real.log x),
    abs_of_pos (mul_pos hpx hpy), mul_div_assoc]
  have hsum : |Real.log y + Real.log x| / (psiWeight x * psiWeight y) ≤ 1 := by
    rw [div_le_one (mul_pos hpx hpy)]
    have h2y : 2 * |Real.log y| ≤ psiWeight y := by
      rw [psiWeight_def]; nlinarith [sq_nonneg (|Real.log y| - 1), sq_abs (Real.log y)]
    have h2x : 2 * |Real.log x| ≤ psiWeight x := by
      rw [psiWeight_def]; nlinarith [sq_nonneg (|Real.log x| - 1), sq_abs (Real.log x)]
    linarith [abs_add_le (Real.log y) (Real.log x),
      h2y.trans (le_mul_of_one_le_left hpy.le (one_le_psiWeight x)),
      h2x.trans (le_mul_of_one_le_right hpx.le (one_le_psiWeight y))]
  exact mul_le_of_le_one_right (abs_nonneg _) hsum

/-- `omegaBar` is log-uniformly continuous on `(0, ∞)`. -/
theorem isLogUniformContinuous_omegaBar : IsLogUniformContinuous omegaBar := by
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun x _ y _ hxy ↦ ?_⟩
  exact (abs_omegaBar_sub_le x y).trans_lt (hxy.trans_lt (half_lt_self hε))

/-- `omegaBar` is bounded on `(0, ∞)`. -/
theorem isBoundedOnIoi_omegaBar : IsBoundedOnIoi omegaBar :=
  ⟨1, fun x _ ↦ by rw [abs_of_pos (omegaBar_pos x)]; exact omegaBar_le_one x⟩

/-- Continuity of `psiWeight` at every `x > 0`. -/
theorem continuousAt_psiWeight {x : ℝ} (hx : 0 < x) : ContinuousAt psiWeight x := by
  change ContinuousAt (fun t ↦ 1 + (Real.log t) ^ 2) x
  exact continuousAt_const.add ((Real.continuousAt_log hx.ne').pow 2)

/-- Continuity of `omegaBar` at every `x > 0`. -/
theorem continuousAt_omegaBar {x : ℝ} (hx : 0 < x) : ContinuousAt omegaBar x := by
  change ContinuousAt (fun t ↦ 1 / psiWeight t) x
  exact continuousAt_const.div (continuousAt_psiWeight hx) (psiWeight_pos x).ne'

/-! ### Weighted function spaces on `(0, ∞)` -/

/-- A function `f : ℝ → ℝ` belongs to `𝓑^{ω̄}(ℝ₊)` if there exists `M > 0` such that
`omegaBar x * |f x| ≤ M` for all `x > 0`. -/
def IsWeightedBounded (f : ℝ → ℝ) : Prop :=
  ∃ M > 0, ∀ x > 0, omegaBar x * |f x| ≤ M

/-- Definitional unfolding of `IsWeightedBounded`. -/
theorem isWeightedBounded_def (f : ℝ → ℝ) :
    IsWeightedBounded f ↔ ∃ M > 0, ∀ x > 0, omegaBar x * |f x| ≤ M :=
  Iff.rfl

/-- `IsWeightedBounded f` is equivalent to `IsBoundedOnIoi (fun x ↦ omegaBar x * f x)`. -/
theorem isWeightedBounded_iff_isBoundedOnIoi (f : ℝ → ℝ) :
    IsWeightedBounded f ↔ IsBoundedOnIoi (fun x ↦ omegaBar x * f x) := by
  constructor
  · rintro ⟨M, _, hM⟩
    refine ⟨M, fun x hx ↦ ?_⟩
    rw [abs_mul, abs_of_pos (omegaBar_pos x)]
    exact hM x hx
  · rintro ⟨M, hM⟩
    refine ⟨max M 1, by positivity, fun x hx ↦ ?_⟩
    have h := hM x hx
    rw [abs_mul, abs_of_pos (omegaBar_pos x)] at h
    exact h.trans (le_max_left _ _)

/-- Congruence on `(0, ∞)` for `IsWeightedBounded`. -/
theorem IsWeightedBounded.congr_Ioi {f g : ℝ → ℝ} (hf : IsWeightedBounded f)
    (hfg : ∀ x > 0, f x = g x) : IsWeightedBounded g := by
  rcases hf with ⟨M, hM_pos, hM⟩
  exact ⟨M, hM_pos, fun x hx ↦ by rw [← hfg x hx]; exact hM x hx⟩

/-- A function `f : ℝ → ℝ` belongs to `𝓤𝓑^{ω̄}(ℝ₊)` if `x ↦ omegaBar x * f x` is log-uniformly
continuous and bounded on `(0, ∞)`. -/
def IsWeightedLogUC (f : ℝ → ℝ) : Prop :=
  IsLogUniformContinuous (fun x ↦ omegaBar x * f x) ∧
    IsBoundedOnIoi (fun x ↦ omegaBar x * f x)

/-- Definitional unfolding of `IsWeightedLogUC`. -/
theorem isWeightedLogUC_def (f : ℝ → ℝ) :
    IsWeightedLogUC f ↔
      IsLogUniformContinuous (fun x ↦ omegaBar x * f x) ∧
        IsBoundedOnIoi (fun x ↦ omegaBar x * f x) :=
  Iff.rfl

/-- Congruence on `(0, ∞)` for `IsWeightedLogUC`. -/
theorem IsWeightedLogUC.congr_Ioi {f g : ℝ → ℝ} (hf : IsWeightedLogUC f)
    (hfg : ∀ x > 0, f x = g x) : IsWeightedLogUC g := by
  refine ⟨?_, ?_⟩
  · intro ε hε
    rcases hf.1 ε hε with ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x hx y hy hxy ↦ by
      simpa only [hfg x hx, hfg y hy] using h x hx y hy hxy⟩
  · rcases hf.2 with ⟨M, hM⟩
    exact ⟨M, fun x hx ↦ by simpa only [← hfg x hx] using hM x hx⟩

/-- A function `f : ℝ → ℝ` belongs to `𝓤𝓑₊^{ω̄}(ℝ₊)` if it belongs to `𝓤𝓑^{ω̄}(ℝ₊)` and is
nonnegative on `(0, ∞)`. -/
def IsWeightedLogUCNonneg (f : ℝ → ℝ) : Prop :=
  IsWeightedLogUC f ∧ ∀ x > 0, 0 ≤ f x

/-- Definitional unfolding of `IsWeightedLogUCNonneg`. -/
theorem isWeightedLogUCNonneg_def (f : ℝ → ℝ) :
    IsWeightedLogUCNonneg f ↔ IsWeightedLogUC f ∧ ∀ x > 0, 0 ≤ f x :=
  Iff.rfl

/-- Bounded functions on `(0, ∞)` are weighted-bounded. -/
theorem IsBoundedOnIoi.isWeightedBounded {f : ℝ → ℝ} (hf : IsBoundedOnIoi f) :
    IsWeightedBounded f := by
  rcases hf with ⟨M, hM⟩
  refine ⟨max M 1, by positivity, fun x hx ↦ ?_⟩
  calc
    omegaBar x * |f x| ≤ 1 * |f x| :=
      mul_le_mul_of_nonneg_right (omegaBar_le_one x) (abs_nonneg _)
    _ = |f x| := one_mul _
    _ ≤ max M 1 := (hM x hx).trans (le_max_left _ _)

/-- Constant functions are weighted-bounded. -/
theorem IsWeightedBounded.const (c : ℝ) : IsWeightedBounded (fun _ ↦ c) :=
  (isBoundedOnIoi_const c).isWeightedBounded

/-- The zero function is weighted-bounded. -/
theorem IsWeightedBounded.zero : IsWeightedBounded (0 : ℝ → ℝ) :=
  IsWeightedBounded.const 0

/-- Negation preserves `IsWeightedBounded`. -/
theorem IsWeightedBounded.neg {f : ℝ → ℝ} (hf : IsWeightedBounded f) :
    IsWeightedBounded (fun x ↦ -f x) := by
  rcases hf with ⟨M, hM_pos, hM⟩
  exact ⟨M, hM_pos, fun x hx ↦ by simpa [abs_neg] using hM x hx⟩

/-- Addition preserves `IsWeightedBounded`. -/
theorem IsWeightedBounded.add {f g : ℝ → ℝ} (hf : IsWeightedBounded f)
    (hg : IsWeightedBounded g) : IsWeightedBounded (fun x ↦ f x + g x) := by
  rw [isWeightedBounded_iff_isBoundedOnIoi] at hf hg ⊢
  simpa only [mul_add] using hf.add hg

/-- Subtraction preserves `IsWeightedBounded`. -/
theorem IsWeightedBounded.sub {f g : ℝ → ℝ} (hf : IsWeightedBounded f)
    (hg : IsWeightedBounded g) : IsWeightedBounded (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Constant multiplication preserves `IsWeightedBounded`. -/
theorem IsWeightedBounded.const_mul {f : ℝ → ℝ} (hf : IsWeightedBounded f) (c : ℝ) :
    IsWeightedBounded (fun x ↦ c * f x) := by
  rw [isWeightedBounded_iff_isBoundedOnIoi] at hf ⊢
  have hfun : (fun x ↦ omegaBar x * (c * f x)) = (fun x ↦ c * (omegaBar x * f x)) := by
    ext x
    ring
  rw [hfun]
  exact hf.const_mul c

/-- Every function in `IsWeightedLogUC` is weighted-bounded. -/
theorem IsWeightedLogUC.isWeightedBounded {f : ℝ → ℝ} (hf : IsWeightedLogUC f) :
    IsWeightedBounded f :=
  (isWeightedBounded_iff_isBoundedOnIoi f).2 hf.2

/-- Every bounded log-uniformly continuous function belongs to `IsWeightedLogUC`. -/
theorem IsLogUniformContinuous.isWeightedLogUC {f : ℝ → ℝ} (hf : IsLogUniformContinuous f)
    (hf_bdd : IsBoundedOnIoi f) : IsWeightedLogUC f :=
  ⟨isLogUniformContinuous_omegaBar.mul hf isBoundedOnIoi_omegaBar hf_bdd,
    isBoundedOnIoi_omegaBar.mul hf_bdd⟩

/-- Constant functions belong to `IsWeightedLogUC`. -/
theorem isWeightedLogUC_const (c : ℝ) : IsWeightedLogUC (fun _ ↦ c) :=
  (isLogUniformContinuous_const c).isWeightedLogUC (isBoundedOnIoi_const c)

/-- The zero function belongs to `IsWeightedLogUC`. -/
theorem IsWeightedLogUC.zero : IsWeightedLogUC (0 : ℝ → ℝ) :=
  isWeightedLogUC_const 0

/-- Negation preserves `IsWeightedLogUC`. -/
theorem IsWeightedLogUC.neg {f : ℝ → ℝ} (hf : IsWeightedLogUC f) :
    IsWeightedLogUC (fun x ↦ -f x) := by
  refine ⟨?_, ?_⟩
  · simpa only [mul_neg] using hf.1.neg
  · have hfun : (fun x ↦ omegaBar x * (-f x)) = (fun x ↦ (-1) * (omegaBar x * f x)) := by
      ext x
      ring
    rw [hfun]
    exact hf.2.const_mul (-1)

/-- Addition preserves `IsWeightedLogUC`. -/
theorem IsWeightedLogUC.add {f g : ℝ → ℝ} (hf : IsWeightedLogUC f) (hg : IsWeightedLogUC g) :
    IsWeightedLogUC (fun x ↦ f x + g x) := by
  refine ⟨?_, ?_⟩ <;> simpa only [mul_add] using
    (by first | exact hf.1.add hg.1 | exact hf.2.add hg.2)

/-- Subtraction preserves `IsWeightedLogUC`. -/
theorem IsWeightedLogUC.sub {f g : ℝ → ℝ} (hf : IsWeightedLogUC f) (hg : IsWeightedLogUC g) :
    IsWeightedLogUC (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Constant multiplication preserves `IsWeightedLogUC`. -/
theorem IsWeightedLogUC.const_mul {f : ℝ → ℝ} (hf : IsWeightedLogUC f) (c : ℝ) :
    IsWeightedLogUC (fun x ↦ c * f x) := by
  have hfun : (fun x ↦ omegaBar x * (c * f x)) = (fun x ↦ c * (omegaBar x * f x)) := by
    ext x
    ring
  rw [isWeightedLogUC_def, hfun]
  exact ⟨hf.1.const_mul c, hf.2.const_mul c⟩

/-- Every function in `IsWeightedLogUC` is continuous at every `x > 0`. -/
theorem IsWeightedLogUC.continuousAt {f : ℝ → ℝ} (hf : IsWeightedLogUC f)
    {x : ℝ} (hx : 0 < x) : ContinuousAt f x := by
  have hcont : ContinuousAt (fun t ↦ psiWeight t * (omegaBar t * f t)) x :=
    (continuousAt_psiWeight hx).mul (hf.1.continuousAt hx)
  have hEq : (fun t ↦ psiWeight t * (omegaBar t * f t)) = f := by
    ext t
    rw [← mul_assoc, psiWeight_mul_omegaBar, one_mul]
  rwa [hEq] at hcont

/-- Every function in `IsWeightedLogUC` is log-continuous at every `x > 0`. -/
theorem IsWeightedLogUC.isLogUniformContinuousAt {f : ℝ → ℝ} (hf : IsWeightedLogUC f)
    {x : ℝ} (hx : 0 < x) : IsLogUniformContinuousAt f x :=
  (isLogUniformContinuousAt_iff_continuousAt hx).2 (hf.continuousAt hx)

/-- The reciprocal growth weight `psiWeight` belongs to `IsWeightedLogUC`. -/
theorem isWeightedLogUC_psiWeight : IsWeightedLogUC psiWeight := by
  have hfun : (fun x ↦ omegaBar x * psiWeight x) = fun _ ↦ 1 := by
    ext x
    exact omegaBar_mul_psiWeight x
  rw [isWeightedLogUC_def, hfun]
  exact ⟨isLogUniformContinuous_const 1, isBoundedOnIoi_const 1⟩

/-- The reciprocal growth weight `psiWeight` belongs to `IsWeightedLogUCNonneg`. -/
theorem isWeightedLogUCNonneg_psiWeight : IsWeightedLogUCNonneg psiWeight :=
  ⟨isWeightedLogUC_psiWeight, fun x _ ↦ (psiWeight_pos x).le⟩

/-- Nonnegative constant functions belong to `IsWeightedLogUCNonneg`. -/
theorem isWeightedLogUCNonneg_const {c : ℝ} (hc : 0 ≤ c) :
    IsWeightedLogUCNonneg (fun _ ↦ c) :=
  ⟨isWeightedLogUC_const c, fun _ _ ↦ hc⟩

/-- The zero function belongs to `IsWeightedLogUCNonneg`. -/
theorem IsWeightedLogUCNonneg.zero : IsWeightedLogUCNonneg (0 : ℝ → ℝ) :=
  isWeightedLogUCNonneg_const le_rfl

/-- Addition preserves `IsWeightedLogUCNonneg`. -/
theorem IsWeightedLogUCNonneg.add {f g : ℝ → ℝ} (hf : IsWeightedLogUCNonneg f)
    (hg : IsWeightedLogUCNonneg g) : IsWeightedLogUCNonneg (fun x ↦ f x + g x) :=
  ⟨hf.1.add hg.1, fun x hx ↦ add_nonneg (hf.2 x hx) (hg.2 x hx)⟩

/-- Nonnegative scalar multiplication preserves `IsWeightedLogUCNonneg`. -/
theorem IsWeightedLogUCNonneg.const_mul {f : ℝ → ℝ} (hf : IsWeightedLogUCNonneg f)
    {c : ℝ} (hc : 0 ≤ c) : IsWeightedLogUCNonneg (fun x ↦ c * f x) :=
  ⟨hf.1.const_mul c, fun x hx ↦ mul_nonneg hc (hf.2 x hx)⟩

/-! ### Weighted supremum norm -/

/-- Weighted supremum norm `‖f‖_{ω̄} = sup_{x > 0} ω̄(x) * |f(x)|`. -/
noncomputable def weightedNorm (f : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun x : Set.Ioi (0 : ℝ) ↦ omegaBar (x : ℝ) * |f (x : ℝ)|)

/-- Definitional unfolding of `weightedNorm`. -/
theorem weightedNorm_def (f : ℝ → ℝ) :
    weightedNorm f =
      sSup (Set.range fun x : Set.Ioi (0 : ℝ) ↦ omegaBar (x : ℝ) * |f (x : ℝ)|) :=
  rfl

/-- Nonnegativity of `weightedNorm f` for every `f : ℝ → ℝ`. -/
theorem weightedNorm_nonneg (f : ℝ → ℝ) : 0 ≤ weightedNorm f := by
  by_cases hB :
      BddAbove (Set.range fun x : Set.Ioi (0 : ℝ) ↦ omegaBar (x : ℝ) * |f (x : ℝ)|)
  · have h0 : 0 ≤ omegaBar (1 : ℝ) * |f (1 : ℝ)| :=
      mul_nonneg (omegaBar_pos 1).le (abs_nonneg _)
    exact h0.trans (le_csSup hB ⟨⟨1, one_pos⟩, rfl⟩)
  · rw [weightedNorm_def, Real.sSup_of_not_bddAbove hB]

/-- Weighted-bounded functions have bounded-above weighted value ranges on `(0, ∞)`. -/
theorem IsWeightedBounded.bddAbove_weighted {f : ℝ → ℝ} (hf : IsWeightedBounded f) :
    BddAbove (Set.range fun x : Set.Ioi (0 : ℝ) ↦ omegaBar (x : ℝ) * |f (x : ℝ)|) := by
  rcases hf with ⟨M, _, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hM (x : ℝ) x.2

/-- Pointwise weighted bound `omegaBar x * |f x| ≤ weightedNorm f` for `x > 0`. -/
theorem IsWeightedBounded.omegaBar_mul_abs_le_weightedNorm {f : ℝ → ℝ}
    (hf : IsWeightedBounded f) {x : ℝ} (hx : 0 < x) :
    omegaBar x * |f x| ≤ weightedNorm f :=
  le_csSup hf.bddAbove_weighted ⟨⟨x, hx⟩, rfl⟩

/-- Pointwise unweighted bound `|f x| ≤ psiWeight x * weightedNorm f` for `x > 0`. -/
theorem IsWeightedBounded.abs_le_psiWeight_mul_weightedNorm {f : ℝ → ℝ}
    (hf : IsWeightedBounded f) {x : ℝ} (hx : 0 < x) :
    |f x| ≤ psiWeight x * weightedNorm f := by
  have h := mul_le_mul_of_nonneg_left
    (hf.omegaBar_mul_abs_le_weightedNorm hx) (psiWeight_pos x).le
  rwa [← mul_assoc, psiWeight_mul_omegaBar, one_mul] at h

/-- Upper-bound introduction for `weightedNorm f`. -/
theorem weightedNorm_le {f : ℝ → ℝ} {C : ℝ} (hC : ∀ x > 0, omegaBar x * |f x| ≤ C) :
    weightedNorm f ≤ C := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  exact hC (x : ℝ) x.2

/-- Characterization of `weightedNorm f ≤ C` for weighted-bounded `f`. -/
theorem weightedNorm_le_iff {f : ℝ → ℝ} (hf : IsWeightedBounded f) (C : ℝ) :
    weightedNorm f ≤ C ↔ ∀ x > 0, omegaBar x * |f x| ≤ C :=
  ⟨fun h _ hx ↦ (hf.omegaBar_mul_abs_le_weightedNorm hx).trans h, weightedNorm_le⟩

/-- `weightedNorm` of the zero function is `0`. -/
@[simp]
theorem weightedNorm_zero : weightedNorm (0 : ℝ → ℝ) = 0 :=
  le_antisymm (weightedNorm_le fun _ _ ↦ by simp) (weightedNorm_nonneg _)

/-- Negation preserves `weightedNorm`. -/
@[simp]
theorem weightedNorm_neg (f : ℝ → ℝ) : weightedNorm (fun x ↦ -f x) = weightedNorm f := by
  simp only [weightedNorm_def, abs_neg]

/-- Positive homogeneity of `weightedNorm` under scalar multiplication. -/
theorem weightedNorm_const_mul (c : ℝ) (f : ℝ → ℝ) :
    weightedNorm (fun x ↦ c * f x) = |c| * weightedNorm f := by
  have hrange :
      (Set.range fun x : Set.Ioi (0 : ℝ) ↦ omegaBar (x : ℝ) * |c * f (x : ℝ)|) =
        |c| • Set.range fun x : Set.Ioi (0 : ℝ) ↦ omegaBar (x : ℝ) * |f (x : ℝ)| := by
    ext z
    simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨omegaBar (x : ℝ) * |f (x : ℝ)|, ⟨x, rfl⟩, ?_⟩
      rw [abs_mul]
      ring
    · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      rw [abs_mul]
      ring
  rw [weightedNorm_def, weightedNorm_def, hrange, Real.sSup_smul_of_nonneg (abs_nonneg c),
    smul_eq_mul]

/-- Triangle inequality for `weightedNorm`. -/
theorem weightedNorm_add_le {f g : ℝ → ℝ} (hf : IsWeightedBounded f)
    (hg : IsWeightedBounded g) :
    weightedNorm (fun x ↦ f x + g x) ≤ weightedNorm f + weightedNorm g := by
  refine weightedNorm_le fun x hx ↦ ?_
  calc
    omegaBar x * |f x + g x|
      ≤ omegaBar x * (|f x| + |g x|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (omegaBar_pos x).le
    _ = omegaBar x * |f x| + omegaBar x * |g x| := mul_add _ _ _
    _ ≤ weightedNorm f + weightedNorm g :=
        add_le_add (hf.omegaBar_mul_abs_le_weightedNorm hx)
          (hg.omegaBar_mul_abs_le_weightedNorm hx)

/-- Subtraction triangle inequality for `weightedNorm`. -/
theorem weightedNorm_sub_le {f g : ℝ → ℝ} (hf : IsWeightedBounded f)
    (hg : IsWeightedBounded g) :
    weightedNorm (fun x ↦ f x - g x) ≤ weightedNorm f + weightedNorm g := by
  simpa only [sub_eq_add_neg, ← weightedNorm_neg g] using weightedNorm_add_le hf hg.neg

/-- Definiteness of `weightedNorm` on `(0, ∞)` for weighted-bounded functions. -/
theorem weightedNorm_eq_zero_iff_eq_zero_on {f : ℝ → ℝ} (hf : IsWeightedBounded f) :
    weightedNorm f = 0 ↔ ∀ x > 0, f x = 0 := by
  rw [← (weightedNorm_nonneg f).ge_iff_eq', weightedNorm_le_iff hf 0]
  constructor
  · intro h x hx
    have hle : omegaBar x * |f x| ≤ 0 := h x hx
    have hnn : 0 ≤ omegaBar x * |f x| := mul_nonneg (omegaBar_pos x).le (abs_nonneg _)
    have heq : omegaBar x * |f x| = 0 := le_antisymm hle hnn
    rcases mul_eq_zero.1 heq with hω | habs
    · exact absurd hω (omegaBar_pos x).ne'
    · exact abs_eq_zero.1 habs
  · intro h x hx
    simp [h x hx]

/-- `weightedNorm psiWeight = 1`. -/
@[simp]
theorem weightedNorm_psiWeight : weightedNorm psiWeight = 1 := by
  refine le_antisymm (weightedNorm_le fun x _ ↦ ?_) ?_
  · rw [abs_of_pos (psiWeight_pos x), omegaBar_mul_psiWeight]
  · have h := isWeightedLogUC_psiWeight.isWeightedBounded.omegaBar_mul_abs_le_weightedNorm one_pos
    simpa using h

/-! ### Normed space `WeightedLogUC` -/

/-- The normed real vector space `𝓤𝓑^{ω̄}(ℝ₊)` of functions on `(0, ∞)` whose zero-extension to
`ℝ` satisfies `IsWeightedLogUC`. -/
def WeightedLogUC : Type :=
  {f : Set.Ioi (0 : ℝ) → ℝ // IsWeightedLogUC (fun x ↦ if hx : 0 < x then f ⟨x, hx⟩ else 0)}

/-- Canonical zero-extension of `f : WeightedLogUC` from `(0, ∞)` to `ℝ`. -/
noncomputable def WeightedLogUC.extend (f : WeightedLogUC) (x : ℝ) : ℝ :=
  if hx : 0 < x then f.1 ⟨x, hx⟩ else 0

/-- Definitional unfolding of `WeightedLogUC.extend`. -/
theorem WeightedLogUC.extend_def (f : WeightedLogUC) (x : ℝ) :
    f.extend x = if hx : 0 < x then f.1 ⟨x, hx⟩ else 0 :=
  rfl

instance : CoeFun WeightedLogUC (fun _ ↦ Set.Ioi (0 : ℝ) → ℝ) :=
  ⟨Subtype.val⟩

/-- Extensionality for `WeightedLogUC` on `(0, ∞)`. -/
@[ext]
theorem WeightedLogUC.ext {f g : WeightedLogUC}
    (h : ∀ x : Set.Ioi (0 : ℝ), f x = g x) : f = g :=
  Subtype.ext (funext h)

/-- Evaluation of `WeightedLogUC.extend` at `x > 0`. -/
@[simp]
theorem WeightedLogUC.extend_of_pos (f : WeightedLogUC) {x : ℝ} (hx : 0 < x) :
    f.extend x = f ⟨x, hx⟩ :=
  dite_eq_left hx

/-- Evaluation of `WeightedLogUC.extend` at `x ≤ 0`. -/
@[simp]
theorem WeightedLogUC.extend_of_nonpos (f : WeightedLogUC) {x : ℝ} (hx : x ≤ 0) :
    f.extend x = 0 :=
  dite_eq_right hx.not_gt

/-- Every `f : WeightedLogUC` has `IsWeightedLogUC f.extend`. -/
theorem WeightedLogUC.isWeightedLogUC (f : WeightedLogUC) : IsWeightedLogUC f.extend :=
  f.2

/-- Every `f : WeightedLogUC` has `IsWeightedBounded f.extend`. -/
theorem WeightedLogUC.isWeightedBounded (f : WeightedLogUC) : IsWeightedBounded f.extend :=
  f.2.isWeightedBounded

instance : Zero WeightedLogUC :=
  ⟨0, IsWeightedLogUC.zero.congr_Ioi fun _ hx ↦ by rw [dite_eq_left hx]; rfl⟩

instance : Add WeightedLogUC :=
  ⟨fun f g ↦ ⟨f.1 + g.1, (f.2.add g.2).congr_Ioi fun _ hx ↦ by
    rw [dite_eq_left hx]; simp [hx]⟩⟩

instance : Neg WeightedLogUC :=
  ⟨fun f ↦ ⟨-f.1, f.2.neg.congr_Ioi fun _ hx ↦ by
    rw [dite_eq_left hx]; simp [hx]⟩⟩

instance : Sub WeightedLogUC :=
  ⟨fun f g ↦ ⟨f.1 - g.1, (f.2.sub g.2).congr_Ioi fun _ hx ↦ by
    rw [dite_eq_left hx]; simp [hx]⟩⟩

instance : SMul ℝ WeightedLogUC :=
  ⟨fun c f ↦ ⟨c • f.1, (f.2.const_mul c).congr_Ioi fun _ hx ↦ by
    rw [dite_eq_left hx]; simp [hx, smul_eq_mul]⟩⟩

instance : SMul ℕ WeightedLogUC :=
  ⟨fun n f ↦ ⟨n • f.1, (f.2.const_mul (n : ℝ)).congr_Ioi fun _ hx ↦ by
    rw [dite_eq_left hx]; simp [hx, nsmul_eq_mul]⟩⟩

instance : SMul ℤ WeightedLogUC :=
  ⟨fun z f ↦ ⟨z • f.1, (f.2.const_mul (z : ℝ)).congr_Ioi fun _ hx ↦ by
    rw [dite_eq_left hx]; simp [hx, zsmul_eq_mul]⟩⟩

@[simp]
theorem WeightedLogUC.zero_apply (x : Set.Ioi (0 : ℝ)) : (0 : WeightedLogUC) x = 0 :=
  rfl

@[simp]
theorem WeightedLogUC.add_apply (f g : WeightedLogUC) (x : Set.Ioi (0 : ℝ)) :
    (f + g) x = f x + g x :=
  rfl

@[simp]
theorem WeightedLogUC.neg_apply (f : WeightedLogUC) (x : Set.Ioi (0 : ℝ)) : (-f) x = -f x :=
  rfl

@[simp]
theorem WeightedLogUC.sub_apply (f g : WeightedLogUC) (x : Set.Ioi (0 : ℝ)) :
    (f - g) x = f x - g x :=
  rfl

@[simp]
theorem WeightedLogUC.smul_apply (c : ℝ) (f : WeightedLogUC) (x : Set.Ioi (0 : ℝ)) :
    (c • f) x = c * f x :=
  rfl

private theorem WeightedLogUC.nsmul_apply (n : ℕ) (f : WeightedLogUC) (x : Set.Ioi (0 : ℝ)) :
    (n • f) x = (n : ℝ) * f x := by
  change (n • f.1) x = (n : ℝ) * f.1 x
  simp [nsmul_eq_mul]

private theorem WeightedLogUC.zsmul_apply (z : ℤ) (f : WeightedLogUC) (x : Set.Ioi (0 : ℝ)) :
    (z • f) x = (z : ℝ) * f x := by
  change (z • f.1) x = (z : ℝ) * f.1 x
  simp [zsmul_eq_mul]

instance : AddCommGroup WeightedLogUC where
  add_assoc f g h := by ext x; simp [add_assoc]
  zero_add f := by ext x; simp
  add_zero f := by ext x; simp
  nsmul := (· • ·)
  nsmul_zero f := by ext x; simp [WeightedLogUC.nsmul_apply]
  nsmul_succ n f := by ext x; simp [WeightedLogUC.nsmul_apply, add_mul]
  neg_add_cancel f := by ext x; simp
  add_comm f g := by ext x; simp [add_comm]
  sub_eq_add_neg f g := by ext x; simp [sub_eq_add_neg]
  zsmul := (· • ·)
  zsmul_zero' f := by ext x; simp [WeightedLogUC.zsmul_apply]
  zsmul_succ' n f := by ext x; simp [WeightedLogUC.zsmul_apply, add_mul]
  zsmul_neg' n f := by ext x; simp [WeightedLogUC.zsmul_apply, Int.negSucc_eq]; ring

instance : Module ℝ WeightedLogUC where
  one_smul f := by ext x; simp
  mul_smul a b f := by ext x; simp [mul_assoc]
  smul_zero a := by ext x; simp
  smul_add a f g := by ext x; simp [mul_add]
  add_smul a b f := by ext x; simp [add_mul]
  zero_smul f := by ext x; simp

noncomputable instance : Norm WeightedLogUC :=
  ⟨fun f ↦ weightedNorm f.extend⟩

/-- Norm unfolding for `WeightedLogUC`. -/
theorem WeightedLogUC.norm_def (f : WeightedLogUC) : ‖f‖ = weightedNorm f.extend :=
  rfl

/-- Norm axioms verifying `NormedSpace.Core ℝ WeightedLogUC`. -/
theorem weightedLogUC_normCore : NormedSpace.Core ℝ WeightedLogUC where
  norm_nonneg f := weightedNorm_nonneg f.extend
  norm_smul c f := by
    rw [WeightedLogUC.norm_def, WeightedLogUC.norm_def, Real.norm_eq_abs,
      ← weightedNorm_const_mul c f.extend, weightedNorm_def, weightedNorm_def]
    congr 2
    ext y
    simp only [WeightedLogUC.extend_of_pos _ y.2, WeightedLogUC.smul_apply]
  norm_triangle f g := by
    rw [WeightedLogUC.norm_def, WeightedLogUC.norm_def, WeightedLogUC.norm_def]
    refine (le_of_eq ?_).trans (weightedNorm_add_le f.isWeightedBounded g.isWeightedBounded)
    simp only [weightedNorm_def]
    congr 2
    ext y
    simp only [WeightedLogUC.extend_of_pos _ y.2, WeightedLogUC.add_apply]
  norm_eq_zero_iff f := by
    rw [WeightedLogUC.norm_def, weightedNorm_eq_zero_iff_eq_zero_on f.isWeightedBounded]
    constructor
    · intro h
      ext x
      simpa [WeightedLogUC.extend_of_pos f x.2] using h (x : ℝ) x.2
    · rintro rfl x hx
      simp [WeightedLogUC.extend_of_pos _ hx]

noncomputable instance : NormedAddCommGroup WeightedLogUC :=
  NormedAddCommGroup.ofCore weightedLogUC_normCore

noncomputable instance : NormedSpace ℝ WeightedLogUC :=
  NormedSpace.ofCore weightedLogUC_normCore

/-- Canonical element of `WeightedLogUC` given by the unbounded weight `psiWeight`. -/
noncomputable def psiWeightMem : WeightedLogUC :=
  ⟨fun x ↦ psiWeight (x : ℝ),
    isWeightedLogUC_psiWeight.congr_Ioi fun _ hx ↦ by rw [dite_eq_left hx]⟩

/-- Pointwise evaluation of `psiWeightMem`. -/
theorem psiWeightMem_apply (x : Set.Ioi (0 : ℝ)) : psiWeightMem x = psiWeight (x : ℝ) :=
  rfl

/-- `psiWeightMem` has weighted norm `1`. -/
@[simp]
theorem norm_psiWeightMem : ‖psiWeightMem‖ = 1 := by
  rw [WeightedLogUC.norm_def]
  have h : (fun x : Set.Ioi (0 : ℝ) ↦ omegaBar (x : ℝ) * |psiWeightMem.extend (x : ℝ)|) =
      fun x : Set.Ioi (0 : ℝ) ↦ omegaBar (x : ℝ) * |psiWeight (x : ℝ)| := by
    ext x
    rw [WeightedLogUC.extend_of_pos _ x.2, psiWeightMem_apply]
  rw [weightedNorm_def, h, ← weightedNorm_def, weightedNorm_psiWeight]

instance : Nontrivial WeightedLogUC :=
  ⟨⟨psiWeightMem, 0, fun h ↦ by
    have hnorm := congrArg norm h
    simp only [norm_psiWeightMem, norm_zero] at hnorm
    linarith⟩⟩

/-! ### Weighted logarithmic modulus of continuity -/

/-- Weighted logarithmic modulus of continuity `Ω(f, δ)`:
`sup_{|log t| ≤ δ, t > 0, x > 0} |f (t * x) - f x| / ((1 + (log x) ^ 2) * (1 + (log t) ^ 2))`. -/
noncomputable def weightedLogModulus (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦
    |f (p.1 * p.2) - f p.2| / ((1 + (Real.log p.2) ^ 2) * (1 + (Real.log p.1) ^ 2))) ''
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ |Real.log p.1| ≤ δ})

/-- Definitional unfolding of `weightedLogModulus`. -/
theorem weightedLogModulus_def (f : ℝ → ℝ) (δ : ℝ) :
    weightedLogModulus f δ =
      sSup ((fun p : ℝ × ℝ ↦
        |f (p.1 * p.2) - f p.2| / ((1 + (Real.log p.2) ^ 2) * (1 + (Real.log p.1) ^ 2))) ''
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ |Real.log p.1| ≤ δ}) :=
  rfl

/-- For `δ < 0`, the constraint set is empty, so `weightedLogModulus f δ = 0`. -/
theorem weightedLogModulus_of_neg {f : ℝ → ℝ} {δ : ℝ} (hδ : δ < 0) :
    weightedLogModulus f δ = 0 := by
  have hempty : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ |Real.log p.1| ≤ δ} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, hle⟩
    exact hδ.not_ge ((abs_nonneg _).trans hle)
  rw [weightedLogModulus_def, hempty, Set.image_empty, Real.sSup_empty]

/-- Nonnegativity of `weightedLogModulus f δ` for all `f` and `δ`. -/
theorem weightedLogModulus_nonneg (f : ℝ → ℝ) (δ : ℝ) : 0 ≤ weightedLogModulus f δ := by
  rcases lt_or_ge δ 0 with hδ | hδ
  · rw [weightedLogModulus_of_neg hδ]
  · by_cases hB :
        BddAbove ((fun p : ℝ × ℝ ↦
          |f (p.1 * p.2) - f p.2| / ((1 + (Real.log p.2) ^ 2) * (1 + (Real.log p.1) ^ 2))) ''
          {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ |Real.log p.1| ≤ δ})
    · have hmem : (1, 1) ∈ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ |Real.log p.1| ≤ δ} :=
        ⟨one_pos, one_pos, by simpa using hδ⟩
      have h0 : 0 ≤ |f ((1 : ℝ) * 1) - f 1| /
          ((1 + (Real.log 1) ^ 2) * (1 + (Real.log 1) ^ 2)) := by
        simp
      exact h0.trans (le_csSup hB ⟨(1, 1), hmem, rfl⟩)
    · rw [weightedLogModulus_def, Real.sSup_of_not_bddAbove hB]

private lemma weightedLogModulus_term_le_three_mul_weightedNorm {f : ℝ → ℝ}
    (hf : IsWeightedBounded f) {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    |f (t * x) - f x| / ((1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2)) ≤
      3 * weightedNorm f := by
  have htx : 0 < t * x := mul_pos ht hx
  have h1 : |f (t * x)| ≤ psiWeight (t * x) * weightedNorm f :=
    hf.abs_le_psiWeight_mul_weightedNorm htx
  have h2 : |f x| ≤ psiWeight x * weightedNorm f :=
    hf.abs_le_psiWeight_mul_weightedNorm hx
  have hψ : psiWeight (t * x) + psiWeight x ≤ 3 * (psiWeight x * psiWeight t) := by
    have hmul : psiWeight (t * x) ≤ 2 * psiWeight t * psiWeight x := psiWeight_mul_le ht hx
    have hxt : psiWeight x ≤ psiWeight t * psiWeight x :=
      le_mul_of_one_le_left (psiWeight_pos x).le (one_le_psiWeight t)
    linarith
  have hden : 0 < (1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2) := by positivity
  rw [div_le_iff₀ hden]
  calc
    |f (t * x) - f x|
      ≤ |f (t * x)| + |f x| := abs_sub _ _
    _ ≤ psiWeight (t * x) * weightedNorm f + psiWeight x * weightedNorm f := add_le_add h1 h2
    _ = (psiWeight (t * x) + psiWeight x) * weightedNorm f := (add_mul _ _ _).symm
    _ ≤ 3 * (psiWeight x * psiWeight t) * weightedNorm f :=
        mul_le_mul_of_nonneg_right hψ (weightedNorm_nonneg f)
    _ = 3 * weightedNorm f * ((1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2)) := by
        rw [psiWeight_def, psiWeight_def]
        ring

/-- For `IsWeightedBounded f`, the set defining `weightedLogModulus f δ` is bounded above by
`3 * weightedNorm f`. -/
theorem weightedLogModulus_bddAbove {f : ℝ → ℝ} (hf : IsWeightedBounded f) (δ : ℝ) :
    BddAbove ((fun p : ℝ × ℝ ↦
      |f (p.1 * p.2) - f p.2| / ((1 + (Real.log p.2) ^ 2) * (1 + (Real.log p.1) ^ 2))) ''
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ |Real.log p.1| ≤ δ}) := by
  refine ⟨3 * weightedNorm f, ?_⟩
  rintro _ ⟨⟨t, x⟩, ⟨ht, hx, _⟩, rfl⟩
  exact weightedLogModulus_term_le_three_mul_weightedNorm hf ht hx

alias bddAbove_weightedLogModulus := weightedLogModulus_bddAbove

/-- Any admissible difference quotient is at most `weightedLogModulus f δ` when
`IsWeightedBounded f`. -/
theorem div_le_weightedLogModulus {f : ℝ → ℝ} (hf : IsWeightedBounded f) {δ t x : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hlog : |Real.log t| ≤ δ) :
    |f (t * x) - f x| / ((1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2)) ≤
      weightedLogModulus f δ :=
  le_csSup (weightedLogModulus_bddAbove hf δ) ⟨(t, x), ⟨ht, hx, hlog⟩, rfl⟩

/-- Multiplicative form of `div_le_weightedLogModulus`. -/
theorem abs_mul_sub_le_weightedLogModulus {f : ℝ → ℝ} (hf : IsWeightedBounded f) {δ t x : ℝ}
    (ht : 0 < t) (hx : 0 < x) (hlog : |Real.log t| ≤ δ) :
    |f (t * x) - f x| ≤
      (1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2) * weightedLogModulus f δ := by
  have hden : 0 < (1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2) := by positivity
  rw [mul_comm _ (weightedLogModulus f δ), ← div_le_iff₀ hden]
  exact div_le_weightedLogModulus hf ht hx hlog

/-- Upper-bound introduction for `weightedLogModulus f δ` when `0 ≤ C`. -/
theorem weightedLogModulus_le {f : ℝ → ℝ} {δ C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t x : ℝ, 0 < t → 0 < x → |Real.log t| ≤ δ →
      |f (t * x) - f x| / ((1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2)) ≤ C) :
    weightedLogModulus f δ ≤ C := by
  rcases lt_or_ge δ 0 with hδ | hδ
  · simpa [weightedLogModulus_of_neg hδ] using hC0
  · refine csSup_le ?_ ?_
    · exact ⟨_, ⟨(1, 1), ⟨one_pos, one_pos, by simpa using hδ⟩, rfl⟩⟩
    · rintro _ ⟨⟨t, x⟩, ⟨ht, hx, hlog⟩, rfl⟩
      exact hC t x ht hx hlog

/-- Characterization of `weightedLogModulus f δ ≤ C` for `IsWeightedBounded f` and `0 ≤ C`. -/
theorem weightedLogModulus_le_iff {f : ℝ → ℝ} (hf : IsWeightedBounded f) {δ C : ℝ}
    (hC0 : 0 ≤ C) :
    weightedLogModulus f δ ≤ C ↔
      ∀ t x : ℝ, 0 < t → 0 < x → |Real.log t| ≤ δ →
        |f (t * x) - f x| / ((1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2)) ≤ C :=
  ⟨fun h _ _ ht hx hlog ↦ (div_le_weightedLogModulus hf ht hx hlog).trans h,
    weightedLogModulus_le hC0⟩

/-! ### Fundamental properties of `weightedLogModulus` -/

/-- **Monotonicity**: `weightedLogModulus f` is monotonically increasing in `δ`. -/
theorem weightedLogModulus_mono {f : ℝ → ℝ} (hf : IsWeightedBounded f) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : weightedLogModulus f δ₁ ≤ weightedLogModulus f δ₂ :=
  weightedLogModulus_le (weightedLogModulus_nonneg f δ₂) fun _ _ ht hx hlog ↦
    div_le_weightedLogModulus hf ht hx (hlog.trans hδ)

/-- **Finiteness / explicit upper bound**: for `IsWeightedBounded f`,
`weightedLogModulus f δ ≤ 3 * weightedNorm f`. -/
theorem weightedLogModulus_le_three_mul_weightedNorm {f : ℝ → ℝ} (hf : IsWeightedBounded f)
    (δ : ℝ) : weightedLogModulus f δ ≤ 3 * weightedNorm f :=
  weightedLogModulus_le (by positivity [weightedNorm_nonneg f]) fun _ _ ht hx _ ↦
    weightedLogModulus_term_le_three_mul_weightedNorm hf ht hx

/-- **Linear scaling bound**: for `IsWeightedBounded f`, `0 < l`, and `0 < δ`,
`weightedLogModulus f (l * δ) ≤ 2 * (1 + l) * (1 + δ ^ 2) * weightedLogModulus f δ`. -/
theorem weightedLogModulus_mul_le_linear {f : ℝ → ℝ} (hf : IsWeightedBounded f) {l δ : ℝ}
    (hl : 0 < l) (hδ : 0 < δ) :
    weightedLogModulus f (l * δ) ≤ 2 * (1 + l) * (1 + δ ^ 2) * weightedLogModulus f δ := by
  have hΩ_nn : 0 ≤ weightedLogModulus f δ := weightedLogModulus_nonneg f δ
  refine weightedLogModulus_le (by positivity) fun t x ht hx hlog ↦ ?_
  have hden : 0 < (1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2) := by positivity
  rw [div_le_iff₀ hden]
  let n : ℕ := Nat.floor l + 1
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hl_lt_n : l < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one l
  have hn_le : (n : ℝ) ≤ 1 + l := by
    have hfl : (Nat.floor l : ℝ) ≤ l := Nat.floor_le hl.le
    have hnc : (n : ℝ) = (Nat.floor l : ℝ) + 1 := by simp [n]
    linarith
  let s : ℝ := Real.exp (Real.log t / (n : ℝ))
  have hs : 0 < s := Real.exp_pos _
  have hlog_s : Real.log s = Real.log t / (n : ℝ) := Real.log_exp _
  have habs_log_s : |Real.log s| ≤ δ := by
    rw [hlog_s, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos, mul_comm δ (n : ℝ)]
    exact hlog.trans (mul_le_mul_of_nonneg_right hl_lt_n.le hδ.le)
  have hlog_s_sq : (Real.log s) ^ 2 ≤ δ ^ 2 :=
    sq_le_sq.2 (by rw [abs_of_pos hδ]; exact habs_log_s)
  have hs_pow_n : s ^ n = t := by
    dsimp only [s]
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne', Real.exp_log ht]
  have htelescope :
      f (t * x) - f x = ∑ j ∈ Finset.range n, (f (s * (s ^ j * x)) - f (s ^ j * x)) := by
    have hsub := Finset.sum_range_sub (fun j ↦ f (s ^ j * x)) n
    have hsum :
        ∑ j ∈ Finset.range n, (f (s * (s ^ j * x)) - f (s ^ j * x)) =
          ∑ j ∈ Finset.range n, (f (s ^ (j + 1) * x) - f (s ^ j * x)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_assoc]
    rw [hsum, hsub, hs_pow_n, pow_zero, one_mul]
  have hstep : ∀ j ∈ Finset.range n,
      |f (s * (s ^ j * x)) - f (s ^ j * x)| ≤
        2 * (1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2) * (1 + δ ^ 2) *
          weightedLogModulus f δ := by
    intro j hj
    have hj_lt : j < n := Finset.mem_range.1 hj
    have hxj : 0 < s ^ j * x := mul_pos (pow_pos hs j) hx
    have hmod := abs_mul_sub_le_weightedLogModulus hf hs hxj habs_log_s
    have hj_log : Real.log (s ^ j * x) = (j : ℝ) * Real.log s + Real.log x := by
      rw [Real.log_mul (pow_pos hs j).ne' hx.ne', Real.log_pow]
    have hj_abs : |(j : ℝ) * Real.log s| ≤ |Real.log t| := by
      rw [hlog_s, abs_mul, abs_div, Nat.abs_cast, abs_of_pos hn_pos,
        show (j : ℝ) * (|Real.log t| / (n : ℝ)) = ((j : ℝ) / (n : ℝ)) * |Real.log t| by ring]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (div_le_one_of_le₀ (Nat.cast_le.2 hj_lt.le) hn_pos.le)
    have hj_sq : ((j : ℝ) * Real.log s) ^ 2 ≤ (Real.log t) ^ 2 := by
      simpa [sq_abs] using sq_le_sq.2 hj_abs
    have hquad : 1 + (Real.log (s ^ j * x)) ^ 2 ≤
        2 * (1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2) := by
      rw [hj_log]
      nlinarith [sq_nonneg ((j : ℝ) * Real.log s - Real.log x),
        sq_nonneg (Real.log x), sq_nonneg (Real.log t)]
    have hmul_bound :
        (1 + (Real.log (s ^ j * x)) ^ 2) * (1 + (Real.log s) ^ 2) ≤
          (2 * (1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2)) * (1 + δ ^ 2) :=
      mul_le_mul hquad (by linarith) (by positivity) (by positivity)
    exact hmod.trans (mul_le_mul_of_nonneg_right hmul_bound hΩ_nn)
  calc
    |f (t * x) - f x|
      = |∑ j ∈ Finset.range n, (f (s * (s ^ j * x)) - f (s ^ j * x))| := by rw [htelescope]
    _ ≤ ∑ j ∈ Finset.range n, |f (s * (s ^ j * x)) - f (s ^ j * x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range n,
          2 * (1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2) * (1 + δ ^ 2) *
            weightedLogModulus f δ :=
        Finset.sum_le_sum hstep
    _ = (n : ℝ) * (2 * (1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2) * (1 + δ ^ 2) *
          weightedLogModulus f δ) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (1 + l) * (2 * (1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2) * (1 + δ ^ 2) *
          weightedLogModulus f δ) :=
        mul_le_mul_of_nonneg_right hn_le (by positivity)
    _ = 2 * (1 + l) * (1 + δ ^ 2) * weightedLogModulus f δ *
          ((1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2)) := by
        ring

/-- **Cubic scaling bound**: for `IsWeightedBounded f`, `0 < l`, and `0 < δ`,
`weightedLogModulus f (l * δ) ≤ 2 * (1 + l) ^ 3 * (1 + δ ^ 2) * weightedLogModulus f δ`. -/
theorem weightedLogModulus_mul_le {f : ℝ → ℝ} (hf : IsWeightedBounded f) {l δ : ℝ}
    (hl : 0 < l) (hδ : 0 < δ) :
    weightedLogModulus f (l * δ) ≤ 2 * (1 + l) ^ 3 * (1 + δ ^ 2) * weightedLogModulus f δ := by
  have hΩ_nn : 0 ≤ weightedLogModulus f δ := weightedLogModulus_nonneg f δ
  have hsq : 1 ≤ (1 + l) ^ 2 := by nlinarith
  have hcub : 1 + l ≤ (1 + l) ^ 3 := by nlinarith
  have hlin := weightedLogModulus_mul_le_linear hf hl hδ
  calc
    weightedLogModulus f (l * δ)
      ≤ 2 * (1 + l) * (1 + δ ^ 2) * weightedLogModulus f δ := hlin
    _ ≤ 2 * (1 + l) ^ 3 * (1 + δ ^ 2) * weightedLogModulus f δ := by
        have hstep : 2 * (1 + l) ≤ 2 * (1 + l) ^ 3 := by linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hstep (by positivity)) hΩ_nn

/-- **Pointwise oscillation bound**: for `IsWeightedBounded f`, `0 < δ`, `0 < h`, and `0 < x`,
`|f h - f x| ≤ 16 * (1 + δ ^ 2) ^ 2 * (1 + (Real.log x) ^ 2) *
  (1 + |Real.log h - Real.log x| ^ 5 / δ ^ 5) * weightedLogModulus f δ`. -/
theorem abs_sub_le_weightedLogModulus {f : ℝ → ℝ} (hf : IsWeightedBounded f) {δ h x : ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hx : 0 < x) :
    |f h - f x| ≤
      16 * (1 + δ ^ 2) ^ 2 * (1 + (Real.log x) ^ 2) *
        (1 + |Real.log h - Real.log x| ^ 5 / δ ^ 5) * weightedLogModulus f δ := by
  have hΩ_nn : 0 ≤ weightedLogModulus f δ := weightedLogModulus_nonneg f δ
  by_cases hhx : h = x
  · subst hhx
    simp only [sub_self, abs_zero]
    positivity
  · let t : ℝ := h / x
    have ht : 0 < t := div_pos hh hx
    have ht_ne : t ≠ 1 := by
      intro h1
      apply hhx
      exact (div_eq_one_iff_eq hx.ne').1 h1
    have hlog_t : Real.log t = Real.log h - Real.log x := Real.log_div hh.ne' hx.ne'
    have hlog_ne : Real.log t ≠ 0 := by
      intro h0
      rcases Real.log_eq_zero.1 h0 with h1 | h1 | h1
      · exact ht.ne' h1
      · exact ht_ne h1
      · linarith
    let l : ℝ := |Real.log t| / δ
    have hl : 0 < l := div_pos (abs_pos.2 hlog_ne) hδ
    have hlδ : |Real.log t| = l * δ := by
      dsimp only [l]
      rw [div_mul_cancel₀ _ hδ.ne']
    have htx : t * x = h := div_mul_cancel₀ h hx.ne'
    have hmod := abs_mul_sub_le_weightedLogModulus hf ht hx hlδ.le
    rw [htx] at hmod
    have hscale := weightedLogModulus_mul_le_linear hf hl hδ
    have hlog_sq : 1 + (Real.log t) ^ 2 ≤ (1 + l) ^ 2 * (1 + δ ^ 2) := by
      have hsq : (Real.log t) ^ 2 = (l * δ) ^ 2 := by
        rw [← sq_abs (Real.log t), hlδ]
      rw [hsq]
      nlinarith [sq_nonneg δ, sq_nonneg l]
    have hpoly : 2 * (1 + l) ^ 3 ≤ 16 * (1 + l ^ 5) := by
      by_cases hl1 : l ≤ 1
      · have h3 : (1 + l) ^ 3 ≤ 8 := by
          have h2 : (1 + l) ^ 2 ≤ 4 := by nlinarith
          nlinarith
        have h5 : 0 ≤ l ^ 5 := pow_nonneg hl.le 5
        linarith
      · have h1l : 1 ≤ l := le_of_not_ge hl1
        have h3 : (1 + l) ^ 3 ≤ 8 * l ^ 3 := by
          have h2 : (1 + l) ^ 2 ≤ 4 * l ^ 2 := by nlinarith
          nlinarith
        have h35 : l ^ 3 ≤ l ^ 5 := by
          have h2 : 1 ≤ l ^ 2 := by nlinarith
          nlinarith [pow_pos hl 3]
        linarith
    have hl5 : l ^ 5 = |Real.log h - Real.log x| ^ 5 / δ ^ 5 := by
      dsimp only [l]
      rw [div_pow, hlog_t]
    calc
      |f h - f x|
        ≤ (1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2) * weightedLogModulus f (l * δ) := hmod
      _ ≤ (1 + (Real.log x) ^ 2) * ((1 + l) ^ 2 * (1 + δ ^ 2)) *
            (2 * (1 + l) * (1 + δ ^ 2) * weightedLogModulus f δ) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hlog_sq (by positivity))
            hscale
            (weightedLogModulus_nonneg f (l * δ))
            (by positivity)
      _ = 2 * (1 + l) ^ 3 * (1 + δ ^ 2) ^ 2 * (1 + (Real.log x) ^ 2) *
            weightedLogModulus f δ := by ring
      _ ≤ 16 * (1 + l ^ 5) * (1 + δ ^ 2) ^ 2 * (1 + (Real.log x) ^ 2) *
            weightedLogModulus f δ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpoly (by positivity)) (by positivity))
            hΩ_nn
      _ = 16 * (1 + δ ^ 2) ^ 2 * (1 + (Real.log x) ^ 2) *
            (1 + |Real.log h - Real.log x| ^ 5 / δ ^ 5) * weightedLogModulus f δ := by
          rw [hl5]
          ring

/-- **Vanishing as `δ → 0⁺`**: for `IsWeightedLogUC f`,
`Filter.Tendsto (weightedLogModulus f) (𝓝[>] 0) (𝓝 0)`. -/
theorem tendsto_weightedLogModulus_nhdsGT_zero {f : ℝ → ℝ} (hf : IsWeightedLogUC f) :
    Filter.Tendsto (weightedLogModulus f) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases hf.1 (ε / 3) (by positivity) with ⟨δ₁, hδ₁, huc⟩
  let M : ℝ := weightedNorm f + 1
  have hM : 0 < M := by positivity [weightedNorm_nonneg f]
  let δ₀ : ℝ := min δ₁ (min 1 (ε / (6 * M)))
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ (lt_min one_pos (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hδ_lt : δ < δ₀ := hδ.2
  have hδ_lt_δ₁ : δ < δ₁ := hδ_lt.trans_le (min_le_left _ _)
  have hδ_le_one : δ ≤ 1 := (hδ_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  have hδ_lt_eps : δ < ε / (6 * M) :=
    hδ_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hbound : weightedLogModulus f δ ≤ (2 / 3 : ℝ) * ε := by
    refine weightedLogModulus_le (by positivity) fun t x ht hx hlog ↦ ?_
    have htx : 0 < t * x := mul_pos ht hx
    have hlog_tx : Real.log (t * x) = Real.log t + Real.log x := Real.log_mul ht.ne' hx.ne'
    have hden_eq :
        1 / ((1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2)) = omegaBar x * omegaBar t := by
      rw [omegaBar_def, omegaBar_def, one_div_mul_one_div]
    have hdecomp :
        f (t * x) - f x =
          (omegaBar (t * x) * f (t * x)) * (psiWeight (t * x) - psiWeight x) +
            psiWeight x * (omegaBar (t * x) * f (t * x) - omegaBar x * f x) := by
      have h1 : psiWeight (t * x) * (omegaBar (t * x) * f (t * x)) = f (t * x) := by
        rw [← mul_assoc, psiWeight_mul_omegaBar, one_mul]
      have h2 : psiWeight x * (omegaBar x * f x) = f x := by
        rw [← mul_assoc, psiWeight_mul_omegaBar, one_mul]
      linarith
    have hψ_diff :
        psiWeight (t * x) - psiWeight x = (Real.log t) ^ 2 + 2 * Real.log x * Real.log t := by
      rw [psiWeight_def, psiWeight_def, hlog_tx]
      ring
    have hψ_abs :
        |psiWeight (t * x) - psiWeight x| ≤ (Real.log t) ^ 2 + 2 * |Real.log x| * |Real.log t| := by
      rw [hψ_diff]
      calc
        |(Real.log t) ^ 2 + 2 * Real.log x * Real.log t|
          ≤ |(Real.log t) ^ 2| + |2 * Real.log x * Real.log t| := abs_add_le _ _
        _ = (Real.log t) ^ 2 + 2 * |Real.log x| * |Real.log t| := by
          rw [abs_sq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hterm1 :
        omegaBar x * omegaBar t * |omegaBar (t * x) * f (t * x)| *
            |psiWeight (t * x) - psiWeight x| ≤ ε / 3 := by
      have hwf : omegaBar (t * x) * |f (t * x)| ≤ weightedNorm f :=
        hf.isWeightedBounded.omegaBar_mul_abs_le_weightedNorm htx
      have hwf' : |omegaBar (t * x) * f (t * x)| ≤ M := by
        rw [abs_mul, abs_of_pos (omegaBar_pos (t * x))]
        exact hwf.trans (le_add_of_nonneg_right zero_le_one)
      have hlog_t_sq : (Real.log t) ^ 2 ≤ δ ^ 2 := by
        simpa [sq_abs] using sq_le_sq.2 (by rw [abs_of_pos hδ_pos]; exact hlog)
      have hδ_sq_le : δ ^ 2 ≤ δ := by nlinarith
      have hωψ :
          omegaBar x * omegaBar t * |psiWeight (t * x) - psiWeight x| ≤ 2 * δ := by
        have h1 : omegaBar x * omegaBar t * (Real.log t) ^ 2 ≤ δ := by
          calc
            omegaBar x * omegaBar t * (Real.log t) ^ 2
              ≤ 1 * 1 * δ ^ 2 :=
                mul_le_mul (mul_le_mul (omegaBar_le_one x) (omegaBar_le_one t)
                  (omegaBar_pos t).le zero_le_one) hlog_t_sq (sq_nonneg _) (by positivity)
            _ = δ ^ 2 := by ring
            _ ≤ δ := hδ_sq_le
        have h2 : omegaBar x * omegaBar t * (2 * |Real.log x| * |Real.log t|) ≤ δ := by
          calc
            omegaBar x * omegaBar t * (2 * |Real.log x| * |Real.log t|)
              = (2 * |Real.log x| * omegaBar x) * (omegaBar t * |Real.log t|) := by ring
            _ ≤ 1 * (1 * δ) :=
                mul_le_mul (two_mul_abs_log_mul_omegaBar_le_one x)
                  (mul_le_mul (omegaBar_le_one t) hlog (abs_nonneg _) zero_le_one)
                  (mul_nonneg (omegaBar_pos t).le (abs_nonneg _)) zero_le_one
            _ = δ := by ring
        calc
          omegaBar x * omegaBar t * |psiWeight (t * x) - psiWeight x|
            ≤ omegaBar x * omegaBar t * ((Real.log t) ^ 2 + 2 * |Real.log x| * |Real.log t|) :=
              mul_le_mul_of_nonneg_left hψ_abs (mul_nonneg (omegaBar_pos x).le (omegaBar_pos t).le)
          _ = omegaBar x * omegaBar t * (Real.log t) ^ 2 +
                omegaBar x * omegaBar t * (2 * |Real.log x| * |Real.log t|) := mul_add _ _ _
          _ ≤ δ + δ := add_le_add h1 h2
          _ = 2 * δ := by ring
      have hlt1 :
          |omegaBar (t * x) * f (t * x)| *
              (omegaBar x * omegaBar t * |psiWeight (t * x) - psiWeight x|) < ε / 3 := by
        calc
          |omegaBar (t * x) * f (t * x)| *
              (omegaBar x * omegaBar t * |psiWeight (t * x) - psiWeight x|)
            ≤ M * (2 * δ) :=
              mul_le_mul hwf' hωψ
                (mul_nonneg (mul_nonneg (omegaBar_pos x).le (omegaBar_pos t).le) (abs_nonneg _))
                hM.le
          _ < M * (2 * (ε / (6 * M))) := mul_lt_mul_of_pos_left (by linarith) hM
          _ = ε / 3 := by field_simp [hM.ne']; ring
      linarith
    have hterm2 :
        omegaBar t * |omegaBar (t * x) * f (t * x) - omegaBar x * f x| ≤ ε / 3 := by
      have hlog_diff : |Real.log (t * x) - Real.log x| ≤ δ₁ := by
        rw [hlog_tx, add_sub_cancel_right]
        exact hlog.trans hδ_lt_δ₁.le
      have hlt := huc (t * x) htx x hx hlog_diff
      calc
        omegaBar t * |omegaBar (t * x) * f (t * x) - omegaBar x * f x|
          ≤ 1 * (ε / 3) :=
            mul_le_mul (omegaBar_le_one t) hlt.le (abs_nonneg _) zero_le_one
        _ = ε / 3 := one_mul _
    have hcancel : omegaBar x * omegaBar t * psiWeight x = omegaBar t := by
      rw [mul_right_comm, omegaBar_mul_psiWeight, one_mul]
    have hsplit : |f (t * x) - f x| ≤
        |omegaBar (t * x) * f (t * x)| * |psiWeight (t * x) - psiWeight x| +
          psiWeight x * |omegaBar (t * x) * f (t * x) - omegaBar x * f x| := by
      rw [hdecomp]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul _ (psiWeight (t * x) - psiWeight x),
        abs_mul (psiWeight x), abs_of_pos (psiWeight_pos x)]
    calc
      |f (t * x) - f x| / ((1 + (Real.log x) ^ 2) * (1 + (Real.log t) ^ 2))
        = (omegaBar x * omegaBar t) * |f (t * x) - f x| := by
          rw [div_eq_mul_one_div, hden_eq, mul_comm]
      _ ≤ (omegaBar x * omegaBar t) *
            (|omegaBar (t * x) * f (t * x)| * |psiWeight (t * x) - psiWeight x| +
              psiWeight x * |omegaBar (t * x) * f (t * x) - omegaBar x * f x|) :=
          mul_le_mul_of_nonneg_left hsplit (mul_nonneg (omegaBar_pos x).le (omegaBar_pos t).le)
      _ = omegaBar x * omegaBar t * |omegaBar (t * x) * f (t * x)| *
              |psiWeight (t * x) - psiWeight x| +
            omegaBar t * |omegaBar (t * x) * f (t * x) - omegaBar x * f x| := by
          linear_combination (|omegaBar (t * x) * f (t * x) - omegaBar x * f x|) * hcancel
      _ ≤ ε / 3 + ε / 3 := add_le_add hterm1 hterm2
      _ = (2 / 3 : ℝ) * ε := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedLogModulus_nonneg f δ)]
  linarith

end Papers.arxiv_2409_14884
