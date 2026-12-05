module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah K. Wayment-Steele, "A translation of
   "On the positive representation of polynomials" by Ernst Meissner", arXiv:2401.11693 (v1),
   https://arxiv.org/abs/2401.11693v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2401_11693.Defs

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Papers.arxiv_2401_11693.BivariateCounterexample

/-!
# Uniform Annular-Sector Root Containment for Bivariate Polynomials

This module formalizes the uniform root containment argument in Section 1.4 of Ernst Meissner's
1911 paper *Über positive Darstellungen von Polynomen* (English translation in
`arXiv:2401.11693v1`):

* `HasBivariateInfinityPositivity`: Meissner's four positivity conditions (13) requiring
  $f(x, y) > 0$ for $x, y \ge 0$, $f(\infty, y) > 0$ for $y \ge 0$, $f(x, \infty) > 0$ for
  $x \ge 0$, and $f(\infty, \infty) > 0$.
* `bivarYSlice`: the specialized univariate polynomial $y \mapsto f(x, y)$ in $\mathbb{R}[Y]$
  for fixed $x \in \mathbb{R}$, together with degree and leading-coefficient positivity for
  $x \ge 0$.
* `bivarHomogCoeff` and `bivarCompactFamily`: projective compactification in $x$ via
  $t = x / (1 + x) \in [0, 1]$, interpolating continuously between $f(0, y)$ at $t = 0$,
  $(1 - t)^{\deg_x f} f(t / (1 - t), y)$ for $t \in [0, 1)$, and $f(\infty, y)$ at $t = 1$.
* `exists_annularSector_containing_compactFamily_roots` and
  `exists_annularSector_containing_ySlice_and_evalXInfty_roots`: existence of a single open
  annular sector $G(r_1, r_2, \psi)$ with $0 < r_1 < r_2$ and $0 < \psi < \pi / 2$ containing
  all complex roots of $f(x, y) = 0$ for every $x \ge 0$ and all complex roots of
  $f(\infty, y) = 0$.

## Main declarations

* `Papers.arxiv_2401_11693.HasBivariateInfinityPositivity`
* `Papers.arxiv_2401_11693.bivarYSlice`
* `Papers.arxiv_2401_11693.bivarHomogCoeff`
* `Papers.arxiv_2401_11693.bivarCompactFamily`
* `Papers.arxiv_2401_11693.exists_annularSector_containing_compactFamily_roots`
* `Papers.arxiv_2401_11693.exists_annularSector_containing_ySlice_and_evalXInfty_roots`

## Source correspondence

In `Positive_Rational_Polynomials.tex`:

* Section 1.4 (`eq. (13)`, lines 402–412): `HasBivariateInfinityPositivity`,
  `bivarHomogCoeff`, `bivarCompactFamily`.
* Section 1.4 (`eq. (14)`, lines 421–444): `bivarYSlice`,
  `exists_annularSector_containing_compactFamily_roots`,
  `exists_annularSector_containing_ySlice_and_evalXInfty_roots`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_11693

open Polynomial

section BivariateInfinityPositivity

/-- Meissner's strict positivity conditions at finite points and at infinity for a bivariate real
polynomial `f : MvPolynomial (Fin 2) ℝ`: `f(x, y) > 0` for `x, y ≥ 0`, `f(∞, y) > 0` for `y ≥ 0`,
`f(x, ∞) > 0` for `x ≥ 0`, and `f(∞, ∞) > 0`. -/
@[expose] def HasBivariateInfinityPositivity (f : MvPolynomial (Fin 2) ℝ) : Prop :=
  (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < MvPolynomial.eval ![x, y] f) ∧
    (∀ y : ℝ, 0 ≤ y → 0 < (evalXInfty f).eval y) ∧
    (∀ x : ℝ, 0 ≤ x → 0 < (evalYInfty f).eval x) ∧
    0 < evalInftyInfty f

/-- Unapplied unfolding equation for `HasBivariateInfinityPositivity`. -/
theorem hasBivariateInfinityPositivity_def :
    HasBivariateInfinityPositivity =
      fun f : MvPolynomial (Fin 2) ℝ ↦
        (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < MvPolynomial.eval ![x, y] f) ∧
          (∀ y : ℝ, 0 ≤ y → 0 < (evalXInfty f).eval y) ∧
          (∀ x : ℝ, 0 ≤ x → 0 < (evalYInfty f).eval x) ∧
          0 < evalInftyInfty f :=
  rfl

/-- Characterization of `HasBivariateInfinityPositivity`. -/
@[simp, grind =]
theorem hasBivariateInfinityPositivity_iff {f : MvPolynomial (Fin 2) ℝ} :
    HasBivariateInfinityPositivity f ↔
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < MvPolynomial.eval ![x, y] f) ∧
        (∀ y : ℝ, 0 ≤ y → 0 < (evalXInfty f).eval y) ∧
        (∀ x : ℝ, 0 ≤ x → 0 < (evalYInfty f).eval x) ∧
        0 < evalInftyInfty f :=
  Iff.rfl

/-- Any bivariate polynomial satisfying `HasBivariateInfinityPositivity` is nonzero. -/
theorem HasBivariateInfinityPositivity.ne_zero {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariateInfinityPositivity f) : f ≠ 0 := by
  intro hzero
  have hpos := hf.1 0 0 le_rfl le_rfl
  rw [hzero, map_zero] at hpos
  exact lt_irrefl (0 : ℝ) hpos

/-- Positivity of `f(x, y)` for `x ≥ 0` and `y ≥ 0` from `HasBivariateInfinityPositivity`. -/
theorem HasBivariateInfinityPositivity.eval_pos {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariateInfinityPositivity f) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 < MvPolynomial.eval ![x, y] f :=
  hf.1 x y hx hy

/-- Positivity of `f(∞, y)` for `y ≥ 0` from `HasBivariateInfinityPositivity`. -/
theorem HasBivariateInfinityPositivity.evalXInfty_pos {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariateInfinityPositivity f) {y : ℝ} (hy : 0 ≤ y) :
    0 < (evalXInfty f).eval y :=
  hf.2.1 y hy

/-- Positivity of `f(x, ∞)` for `x ≥ 0` from `HasBivariateInfinityPositivity`. -/
theorem HasBivariateInfinityPositivity.evalYInfty_pos {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariateInfinityPositivity f) {x : ℝ} (hx : 0 ≤ x) :
    0 < (evalYInfty f).eval x :=
  hf.2.2.1 x hx

/-- Positivity of `f(∞, ∞)` from `HasBivariateInfinityPositivity`. -/
theorem HasBivariateInfinityPositivity.evalInftyInfty_pos {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariateInfinityPositivity f) :
    0 < evalInftyInfty f :=
  hf.2.2.2

end BivariateInfinityPositivity

section BivariateYSlice

/-- The univariate slice polynomial $y \mapsto f(x, y) \in \mathbb{R}[Y]$ obtained by fixing the
first variable of `f : MvPolynomial (Fin 2) ℝ` to `x : ℝ`. -/
@[expose] noncomputable def bivarYSlice (f : MvPolynomial (Fin 2) ℝ) (x : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (degY f + 1),
    C (∑ i ∈ Finset.range (degX f + 1), bivarCoeff f i j * x ^ i) * X ^ j

/-- Unfolding equation for `bivarYSlice`. -/
theorem bivarYSlice_def (f : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    bivarYSlice f x =
      ∑ j ∈ Finset.range (degY f + 1),
        C (∑ i ∈ Finset.range (degX f + 1), bivarCoeff f i j * x ^ i) * X ^ j :=
  rfl

/-- The `j`-th coefficient of `bivarYSlice f x` is
`∑ i ∈ range (degX f + 1), bivarCoeff f i j * x ^ i`. -/
@[simp]
theorem coeff_bivarYSlice (f : MvPolynomial (Fin 2) ℝ) (x : ℝ) (j : ℕ) :
    (bivarYSlice f x).coeff j =
      ∑ i ∈ Finset.range (degX f + 1), bivarCoeff f i j * x ^ i := by
  rw [bivarYSlice_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j ≤ degY f
  · have hmem : j ∈ Finset.range (degY f + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [Ne.symm hbj]
    · intro hnotmem
      exact False.elim (hnotmem hmem)
  · push Not at hj
    have hzero :
        ∑ i ∈ Finset.range (degX f + 1), bivarCoeff f i j * x ^ i = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [bivarCoeff_eq_zero_of_degY_lt hj i, zero_mul]
    rw [hzero]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbj : j ≠ b := by
      have hb' := Finset.mem_range.mp hb
      omega
    simp [hbj]

/-- Evaluating `bivarYSlice f x` at `y` equals `MvPolynomial.eval ![x, y] f`. -/
@[simp]
theorem eval_bivarYSlice (f : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    (bivarYSlice f x).eval y = MvPolynomial.eval ![x, y] f := by
  rw [bivarYSlice_def, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_product']
  let S : Finset (ℕ × ℕ) := f.support.image (fun m : Fin 2 →₀ ℕ ↦ (m 0, m 1))
  have hsub : S ⊆ Finset.range (degX f + 1) ×ˢ Finset.range (degY f + 1) := by
    intro ij hij
    rcases Finset.mem_image.mp hij with ⟨m, hm, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le ?_, Nat.lt_succ_of_le ?_⟩
    · rw [degX_def, MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun m' : Fin 2 →₀ ℕ ↦ m' 0) hm
    · rw [degY_def, MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun m' : Fin 2 →₀ ℕ ↦ m' 1) hm
  have hzero :
      ∀ ij ∈ Finset.range (degX f + 1) ×ˢ Finset.range (degY f + 1),
        ij ∉ S → bivarCoeff f ij.1 ij.2 * x ^ ij.1 * y ^ ij.2 = 0 := by
    intro ij _ hij
    let m : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) ij.1 + Finsupp.single (1 : Fin 2) ij.2
    have hnot : m ∉ f.support := by
      intro hm
      apply hij
      refine Finset.mem_image.mpr ⟨m, hm, ?_⟩
      ext <;> simp [m]
    have hc0 : bivarCoeff f ij.1 ij.2 = 0 := by
      rw [bivarCoeff_def]
      exact MvPolynomial.notMem_support_iff.mp hnot
    rw [hc0, zero_mul, zero_mul]
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image]
  · rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [bivarCoeff_def, ← finTwo_finsupp_eq m]
    dsimp only [MvPolynomial.coeffAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    ring
  · intro m₁ _ m₂ _ heq
    simp only [Prod.mk.injEq] at heq
    ext k
    fin_cases k
    · exact heq.1
    · exact heq.2

/-- The `(degY f)`-th coefficient of `bivarYSlice f x` equals `(evalYInfty f).eval x`. -/
theorem coeff_degY_bivarYSlice (f : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    (bivarYSlice f x).coeff (degY f) = (evalYInfty f).eval x := by
  rw [coeff_bivarYSlice, evalYInfty_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Under `HasBivariateInfinityPositivity f`, `bivarYSlice f x` has degree `degY f` for `x ≥ 0`. -/
theorem natDegree_bivarYSlice_of_pos {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariateInfinityPositivity f) {x : ℝ} (hx : 0 ≤ x) :
    (bivarYSlice f x).natDegree = degY f := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_bivarYSlice]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [bivarCoeff_eq_zero_of_degY_lt hN i, zero_mul]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_degY_bivarYSlice]
    exact (hf.evalYInfty_pos hx).ne'

/-- Under `HasBivariateInfinityPositivity f`, the leading coefficient of `bivarYSlice f x` is
strictly positive for every `x ≥ 0`. -/
theorem leadingCoeff_bivarYSlice_pos {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariateInfinityPositivity f) {x : ℝ} (hx : 0 ≤ x) :
    0 < (bivarYSlice f x).leadingCoeff := by
  rw [leadingCoeff, natDegree_bivarYSlice_of_pos hf hx, coeff_degY_bivarYSlice]
  exact hf.evalYInfty_pos hx

end BivariateYSlice

section CompactificationFamily

/-- Projectively homogenized `j`-th coefficient
$\sum_{i=0}^{\deg_x f} c_{i,j} t^i (1 - t)^{\deg_x f - i}$ for $t \in [0, 1]$. -/
@[expose] noncomputable def bivarHomogCoeff (f : MvPolynomial (Fin 2) ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (degX f + 1), bivarCoeff f i j * t ^ i * (1 - t) ^ (degX f - i)

/-- Unfolding equation for `bivarHomogCoeff`. -/
theorem bivarHomogCoeff_def (f : MvPolynomial (Fin 2) ℝ) (j : ℕ) (t : ℝ) :
    bivarHomogCoeff f j t =
      ∑ i ∈ Finset.range (degX f + 1), bivarCoeff f i j * t ^ i * (1 - t) ^ (degX f - i) :=
  rfl

/-- Compactified polynomial family in `ℝ[Y]` indexed by `t ∈ [0, 1]`, equal to
`(1 - t) ^ degX f * bivarYSlice f (t / (1 - t))` for `t ≠ 1` and `evalXInfty f` at `t = 1`. -/
@[expose] noncomputable def bivarCompactFamily (f : MvPolynomial (Fin 2) ℝ) (t : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (degY f + 1), C (bivarHomogCoeff f j t) * X ^ j

/-- Unfolding equation for `bivarCompactFamily`. -/
theorem bivarCompactFamily_def (f : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    bivarCompactFamily f t =
      ∑ j ∈ Finset.range (degY f + 1), C (bivarHomogCoeff f j t) * X ^ j :=
  rfl

/-- For `j > degY f`, `bivarHomogCoeff f j t = 0`. -/
theorem bivarHomogCoeff_eq_zero_of_degY_lt {f : MvPolynomial (Fin 2) ℝ} {j : ℕ}
    (hj : degY f < j) (t : ℝ) : bivarHomogCoeff f j t = 0 := by
  rw [bivarHomogCoeff_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [bivarCoeff_eq_zero_of_degY_lt hj i, zero_mul, zero_mul]

/-- The `j`-th coefficient of `bivarCompactFamily f t` is `bivarHomogCoeff f j t`. -/
@[simp]
theorem coeff_bivarCompactFamily (f : MvPolynomial (Fin 2) ℝ) (t : ℝ) (j : ℕ) :
    (bivarCompactFamily f t).coeff j = bivarHomogCoeff f j t := by
  rw [bivarCompactFamily_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j ≤ degY f
  · have hmem : j ∈ Finset.range (degY f + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [Ne.symm hbj]
    · intro hnotmem
      exact False.elim (hnotmem hmem)
  · push Not at hj
    rw [bivarHomogCoeff_eq_zero_of_degY_lt hj]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbj : j ≠ b := by
      have hb' := Finset.mem_range.mp hb
      omega
    simp [hbj]

/-- Evaluation of `bivarCompactFamily f t` at `y`. -/
@[simp]
theorem eval_bivarCompactFamily (f : MvPolynomial (Fin 2) ℝ) (t y : ℝ) :
    (bivarCompactFamily f t).eval y =
      ∑ j ∈ Finset.range (degY f + 1), bivarHomogCoeff f j t * y ^ j := by
  rw [bivarCompactFamily_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- For `t ≠ 1`, `bivarCompactFamily f t` equals
`C ((1 - t) ^ degX f) * bivarYSlice f (t / (1 - t))`. -/
theorem bivarCompactFamily_of_ne_one (f : MvPolynomial (Fin 2) ℝ) {t : ℝ} (ht : t ≠ 1) :
    bivarCompactFamily f t = C ((1 - t) ^ degX f) * bivarYSlice f (t / (1 - t)) := by
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  ext j
  rw [coeff_bivarCompactFamily, coeff_C_mul, coeff_bivarYSlice, bivarHomogCoeff_def,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ degX f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit : (1 - t) ^ degX f = (1 - t) ^ i * (1 - t) ^ (degX f - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi_le]
  calc
    bivarCoeff f i j * t ^ i * (1 - t) ^ (degX f - i)
      = bivarCoeff f i j * ((1 - t) * (t / (1 - t))) ^ i * (1 - t) ^ (degX f - i) := by
        rw [mul_div_cancel₀ t h1t]
    _ = bivarCoeff f i j * ((1 - t) ^ i * (t / (1 - t)) ^ i) * (1 - t) ^ (degX f - i) := by
        rw [mul_pow]
    _ = ((1 - t) ^ i * (1 - t) ^ (degX f - i)) * (bivarCoeff f i j * (t / (1 - t)) ^ i) := by
        ring
    _ = (1 - t) ^ degX f * (bivarCoeff f i j * (t / (1 - t)) ^ i) := by
        rw [← hsplit]

/-- At `t = 1`, `bivarCompactFamily f 1` coincides with `evalXInfty f`. -/
theorem bivarCompactFamily_one (f : MvPolynomial (Fin 2) ℝ) :
    bivarCompactFamily f 1 = evalXInfty f := by
  ext j
  rw [coeff_bivarCompactFamily, coeff_evalXInfty, bivarHomogCoeff_def]
  simp only [one_pow, mul_one, sub_self]
  rw [Finset.sum_eq_single (degX f)]
  · simp
  · intro i hi hne
    have hi_le : i ≤ degX f := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpos : 0 < degX f - i := Nat.sub_pos_of_lt (lt_of_le_of_ne hi_le hne)
    rw [zero_pow hpos.ne', mul_zero]
  · intro hnotmem
    exact False.elim (hnotmem (Finset.mem_range.mpr (Nat.lt_succ_self _)))

/-- Under `HasBivariateInfinityPositivity f`, the `(degY f)`-th coefficient of
`bivarCompactFamily f t` is strictly positive on `[0, 1]`. -/
theorem bivarHomogCoeff_degY_pos {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariateInfinityPositivity f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < bivarHomogCoeff f (degY f) t := by
  rcases eq_or_ne t 1 with rfl | ht1
  · have hc : bivarHomogCoeff f (degY f) 1 = evalInftyInfty f := by
      rw [← coeff_bivarCompactFamily, bivarCompactFamily_one, coeff_evalXInfty, evalInftyInfty_def]
    rw [hc]
    exact hf.evalInftyInfty_pos
  · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
    have hx_nonneg : 0 ≤ t / (1 - t) := div_nonneg ht.1 h1t_pos.le
    have hc :
        bivarHomogCoeff f (degY f) t =
          (1 - t) ^ degX f * (evalYInfty f).eval (t / (1 - t)) := by
      rw [← coeff_bivarCompactFamily, bivarCompactFamily_of_ne_one f ht1, coeff_C_mul,
        coeff_degY_bivarYSlice]
    rw [hc]
    exact mul_pos (pow_pos h1t_pos _) (hf.evalYInfty_pos hx_nonneg)

/-- Under `HasBivariateInfinityPositivity f`, the constant coefficient `bivarHomogCoeff f 0 t` is
strictly positive on `[0, 1]`. -/
theorem bivarHomogCoeff_zero_pos {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariateInfinityPositivity f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < bivarHomogCoeff f 0 t := by
  rcases eq_or_ne t 1 with rfl | ht1
  · have hc : bivarHomogCoeff f 0 1 = (evalXInfty f).eval 0 := by
      rw [← coeff_bivarCompactFamily, bivarCompactFamily_one, eval_eq_sum_range,
        Finset.sum_range_succ']
      simp
    rw [hc]
    exact hf.evalXInfty_pos le_rfl
  · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
    have hx_nonneg : 0 ≤ t / (1 - t) := div_nonneg ht.1 h1t_pos.le
    have hc :
        bivarHomogCoeff f 0 t =
          (1 - t) ^ degX f * MvPolynomial.eval ![t / (1 - t), 0] f := by
      rw [← coeff_bivarCompactFamily, bivarCompactFamily_of_ne_one f ht1, coeff_C_mul,
        ← eval_bivarYSlice, eval_eq_sum_range, Finset.sum_range_succ']
      simp
    rw [hc]
    exact mul_pos (pow_pos h1t_pos _) (hf.eval_pos hx_nonneg le_rfl)

/-- Under `HasBivariateInfinityPositivity f`, `bivarCompactFamily f t` has degree `degY f` for
every `t ∈ [0, 1]`. -/
theorem natDegree_bivarCompactFamily_of_pos {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariateInfinityPositivity f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (bivarCompactFamily f t).natDegree = degY f := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_bivarCompactFamily]
    exact bivarHomogCoeff_eq_zero_of_degY_lt hN t
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_bivarCompactFamily]
    exact (bivarHomogCoeff_degY_pos hf ht).ne'

/-- Under `HasBivariateInfinityPositivity f`, `(bivarCompactFamily f t).eval r > 0` for all
`t ∈ [0, 1]` and all `r ≥ 0`. -/
theorem eval_bivarCompactFamily_pos {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariateInfinityPositivity f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {r : ℝ} (hr : 0 ≤ r) :
    0 < (bivarCompactFamily f t).eval r := by
  rcases eq_or_ne t 1 with rfl | ht1
  · rw [bivarCompactFamily_one]
    exact hf.evalXInfty_pos hr
  · have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
    have hx_nonneg : 0 ≤ t / (1 - t) := div_nonneg ht.1 h1t_pos.le
    rw [bivarCompactFamily_of_ne_one f ht1, eval_mul, eval_C, eval_bivarYSlice]
    exact mul_pos (pow_pos h1t_pos _) (hf.eval_pos hx_nonneg hr)

end CompactificationFamily

section UniformRootContainment

private lemma norm_algebraMap_real_complex (r : ℝ) :
    ‖(algebraMap ℝ ℂ) r‖ = |r| := by
  change ‖(r : ℂ)‖ = |r|
  rw [Complex.norm_real, Real.norm_eq_abs]

private lemma continuous_bivarHomogCoeff (f : MvPolynomial (Fin 2) ℝ) (j : ℕ) :
    Continuous (bivarHomogCoeff f j) := by
  unfold bivarHomogCoeff
  fun_prop

private lemma continuous_eval_bivarCompactFamily (f : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ (bivarCompactFamily f p.1).eval p.2) := by
  simp only [eval_bivarCompactFamily]
  have hterm : ∀ j : ℕ, Continuous (fun p : ℝ × ℝ ↦ bivarHomogCoeff f j p.1 * p.2 ^ j) :=
    fun j ↦ ((continuous_bivarHomogCoeff f j).comp continuous_fst).mul (continuous_snd.pow j)
  fun_prop

private lemma exists_uniform_bounds_bivarCompactFamily {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariateInfinityPositivity f) :
    ∃ δ_lc δ₀ M : ℝ,
      0 < δ_lc ∧ 0 < δ₀ ∧ 1 ≤ M ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, δ_lc ≤ bivarHomogCoeff f (degY f) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, δ₀ ≤ bivarHomogCoeff f 0 t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j : ℕ, |bivarHomogCoeff f j t| ≤ M) := by
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
  obtain ⟨t_lc, ht_lc_mem, ht_lc_min⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuous_bivarHomogCoeff f (degY f)).continuousOn
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuous_bivarHomogCoeff f 0).continuousOn
  let M : ℝ :=
    1 + ∑ j ∈ Finset.range (degY f + 1), ∑ i ∈ Finset.range (degX f + 1), |bivarCoeff f i j|
  have hM_ge_one : 1 ≤ M := by
    have hsum_nonneg :
        0 ≤ ∑ j ∈ Finset.range (degY f + 1), ∑ i ∈ Finset.range (degX f + 1),
          |bivarCoeff f i j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine ⟨bivarHomogCoeff f (degY f) t_lc, bivarHomogCoeff f 0 t₀, M,
    bivarHomogCoeff_degY_pos hf ht_lc_mem, bivarHomogCoeff_zero_pos hf ht₀_mem, hM_ge_one,
    fun t ht ↦ ht_lc_min ht, fun t ht ↦ ht₀_min ht, ?_⟩
  intro t ht j
  by_cases hj : j ≤ degY f
  · have hj_mem : j ∈ Finset.range (degY f + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1t_le_one : 1 - t ≤ 1 := sub_le_self 1 ht.1
    have hrow :
        |bivarHomogCoeff f j t| ≤ ∑ i ∈ Finset.range (degX f + 1), |bivarCoeff f i j| := by
      rw [bivarHomogCoeff_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht.1 i),
        abs_of_nonneg (pow_nonneg h1t_nonneg _)]
      calc
        |bivarCoeff f i j| * t ^ i * (1 - t) ^ (degX f - i)
          ≤ |bivarCoeff f i j| * 1 * 1 := by
            gcongr
            · exact pow_le_one₀ ht.1 ht.2
            · exact pow_le_one₀ h1t_nonneg h1t_le_one
        _ = |bivarCoeff f i j| := by ring
    have hcol :
        ∑ i ∈ Finset.range (degX f + 1), |bivarCoeff f i j| ≤
          ∑ j' ∈ Finset.range (degY f + 1),
            ∑ i ∈ Finset.range (degX f + 1), |bivarCoeff f i j'| :=
      Finset.single_le_sum
        (f := fun j' ↦ ∑ i ∈ Finset.range (degX f + 1), |bivarCoeff f i j'|)
        (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hj_mem
    linarith
  · push Not at hj
    rw [bivarHomogCoeff_eq_zero_of_degY_lt hj t, abs_zero]
    linarith

private lemma norm_pow_sub_pow_le {z w : ℂ} {R : ℝ} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R)
    (j : ℕ) :
    ‖z ^ j - w ^ j‖ ≤ (j : ℝ) * R ^ j * ‖z - w‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsplit : z ^ (j + 1) - w ^ (j + 1) = (z - w) * z ^ j + w * (z ^ j - w ^ j) := by ring
    have hpow_le : R ^ j ≤ R ^ (j + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hR) j) hR
    calc
      ‖z ^ (j + 1) - w ^ (j + 1)‖
        ≤ ‖(z - w) * z ^ j‖ + ‖w * (z ^ j - w ^ j)‖ := by
          rw [hsplit]
          exact norm_add_le _ _
      _ = ‖z - w‖ * ‖z‖ ^ j + ‖w‖ * ‖z ^ j - w ^ j‖ := by
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ‖z - w‖ * R ^ j + R * ((j : ℝ) * R ^ j * ‖z - w‖) := by
          gcongr
      _ ≤ ‖z - w‖ * R ^ (j + 1) + (j : ℝ) * R ^ (j + 1) * ‖z - w‖ := by
          have h1 : ‖z - w‖ * R ^ j ≤ ‖z - w‖ * R ^ (j + 1) :=
            mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
          have h2 : R * ((j : ℝ) * R ^ j * ‖z - w‖) = (j : ℝ) * R ^ (j + 1) * ‖z - w‖ := by
            rw [pow_succ]
            ring
          linarith
      _ = ((j + 1 : ℕ) : ℝ) * R ^ (j + 1) * ‖z - w‖ := by
          push_cast
          ring

private lemma norm_sub_norm_ofReal_le (z : ℂ) :
    ‖z - (‖z‖ : ℂ)‖ ≤ ‖z‖ * |Complex.arg z| := by
  calc
    ‖z - (‖z‖ : ℂ)‖
      = ‖(‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) - (‖z‖ : ℂ) * 1‖ := by
        rw [Complex.norm_mul_exp_arg_mul_I, mul_one]
    _ = ‖(‖z‖ : ℂ) * (Complex.exp (Complex.I * (Complex.arg z : ℂ)) - 1)‖ := by ring_nf
    _ = ‖z‖ * ‖Complex.exp (Complex.I * (Complex.arg z : ℂ)) - 1‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    _ ≤ ‖z‖ * |Complex.arg z| := by
        gcongr
        simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := Complex.arg z)

/-- Uniform annular-sector root containment for the compactified family `bivarCompactFamily f t`
over `t ∈ [0, 1]`. -/
theorem exists_annularSector_containing_compactFamily_roots {f : MvPolynomial (Fin 2) ℝ}
    (hf : HasBivariateInfinityPositivity f) :
    ∃ r₁ r₂ ψ : ℝ,
      0 < r₁ ∧ r₁ < r₂ ∧ 0 < ψ ∧ ψ < Real.pi / 2 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ,
        ((bivarCompactFamily f t).map (algebraMap ℝ ℂ)).IsRoot z →
        z ∈ annularSector r₁ r₂ ψ := by
  obtain ⟨δ_lc, δ₀, M, hδ_lc, hδ₀, hM_ge_one, hlc_bound, h0_bound, hcoeff_bound⟩ :=
    exists_uniform_bounds_bivarCompactFamily hf
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  let n₂ : ℕ := degY f
  let r₂ : ℝ := 2 + M / δ_lc
  have hr₂_gt_two : 2 < r₂ := by
    have hdiv_pos : 0 < M / δ_lc := div_pos hM_pos hδ_lc
    dsimp [r₂]
    linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hr₂_ge_one : 1 ≤ r₂ := by linarith
  let r₁ : ℝ := (1 / 2) * min 1 (δ₀ / (((n₂ : ℝ) + 1) * M))
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) + 1 := by positivity
  have hr₁_pos : 0 < r₁ := by
    have hdiv_pos : 0 < δ₀ / (((n₂ : ℝ) + 1) * M) := div_pos hδ₀ (mul_pos hn₂_pos hM_pos)
    have hmin_pos : 0 < min 1 (δ₀ / (((n₂ : ℝ) + 1) * M)) := lt_min zero_lt_one hdiv_pos
    dsimp [r₁]
    linarith
  have hr₁_le_half : r₁ ≤ 1 / 2 := by
    have hmin_le : min 1 (δ₀ / (((n₂ : ℝ) + 1) * M)) ≤ 1 := min_le_left _ _
    dsimp [r₁]
    linarith
  have hr₁_lt_r₂ : r₁ < r₂ := by linarith
  have hnorm_bounds :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ,
        ((bivarCompactFamily f t).map (algebraMap ℝ ℂ)).IsRoot z →
        r₁ < ‖z‖ ∧ ‖z‖ < r₂ := by
    intro t ht z hz
    let Q : ℂ[X] := (bivarCompactFamily f t).map (algebraMap ℝ ℂ)
    have hQ_deg : Q.natDegree = n₂ := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        simp [Q, Polynomial.coeff_map, coeff_bivarCompactFamily,
          bivarHomogCoeff_eq_zero_of_degY_lt hN]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        simp only [Q, Polynomial.coeff_map, coeff_bivarCompactFamily, map_ne_zero]
        exact (bivarHomogCoeff_degY_pos hf ht).ne'
    have hQ_ne : Q ≠ 0 := by
      intro hzero
      have hlc0 : bivarHomogCoeff f n₂ t = 0 := by
        have h := congrArg (fun p : ℂ[X] ↦ p.coeff n₂) hzero
        simpa [Q, Polynomial.coeff_map, coeff_bivarCompactFamily] using h
      linarith [hlc_bound t ht]
    have hQ_lc : ‖Q.leadingCoeff‖ = bivarHomogCoeff f n₂ t := by
      rw [Polynomial.leadingCoeff, hQ_deg]
      simp only [Q, Polynomial.coeff_map, coeff_bivarCompactFamily]
      rw [norm_algebraMap_real_complex, abs_of_pos (bivarHomogCoeff_degY_pos hf ht)]
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hz_le_one : ‖z‖ ≤ 1 := by linarith
      have heval0 : Q.eval z = 0 := hz
      rw [Polynomial.eval_eq_sum_range, hQ_deg, Finset.sum_range_succ'] at heval0
      simp only [pow_zero, mul_one] at heval0
      have hconst_eq :
          (algebraMap ℝ ℂ) (bivarHomogCoeff f 0 t) =
            - ∑ j ∈ Finset.range n₂, Q.coeff (j + 1) * z ^ (j + 1) := by
        have h0 : Q.coeff 0 = algebraMap ℝ ℂ (bivarHomogCoeff f 0 t) := by
          simp [Q, Polynomial.coeff_map, coeff_bivarCompactFamily]
        rw [← h0]
        exact eq_neg_of_add_eq_zero_right heval0
      have h_lhs : δ₀ ≤ ‖(algebraMap ℝ ℂ) (bivarHomogCoeff f 0 t)‖ := by
        rw [norm_algebraMap_real_complex, abs_of_pos (bivarHomogCoeff_zero_pos hf ht)]
        exact h0_bound t ht
      have h_rhs :
          ‖- ∑ j ∈ Finset.range n₂, Q.coeff (j + 1) * z ^ (j + 1)‖ ≤
            ((n₂ : ℝ) + 1) * M * r₁ := by
        rw [norm_neg]
        calc
          ‖∑ j ∈ Finset.range n₂, Q.coeff (j + 1) * z ^ (j + 1)‖
            ≤ ∑ j ∈ Finset.range n₂, ‖Q.coeff (j + 1) * z ^ (j + 1)‖ := norm_sum_le _ _
          _ = ∑ j ∈ Finset.range n₂, |bivarHomogCoeff f (j + 1) t| * ‖z‖ ^ (j + 1) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [Q, Polynomial.coeff_map, coeff_bivarCompactFamily, norm_pow]
          _ ≤ ∑ j ∈ Finset.range n₂, M * r₁ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hz_pow : ‖z‖ ^ (j + 1) ≤ r₁ := by
                calc
                  ‖z‖ ^ (j + 1) = ‖z‖ ^ j * ‖z‖ := pow_succ _ _
                  _ ≤ 1 * r₁ := mul_le_mul (pow_le_one₀ (norm_nonneg z) hz_le_one) hle
                    (norm_nonneg z) zero_le_one
                  _ = r₁ := one_mul _
              exact mul_le_mul (hcoeff_bound t ht (j + 1)) hz_pow (pow_nonneg (norm_nonneg z) _)
                hM_pos.le
          _ = (n₂ : ℝ) * (M * r₁) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((n₂ : ℝ) + 1) * M * r₁ := by
              have hnonneg : 0 ≤ M * r₁ := mul_nonneg hM_pos.le hr₁_pos.le
              nlinarith
      have hr₁_bound : ((n₂ : ℝ) + 1) * M * r₁ ≤ δ₀ / 2 := by
        have hmin_le :
            min 1 (δ₀ / (((n₂ : ℝ) + 1) * M)) ≤ δ₀ / (((n₂ : ℝ) + 1) * M) := min_le_right _ _
        dsimp [r₁]
        calc
          ((n₂ : ℝ) + 1) * M * ((1 / 2) * min 1 (δ₀ / (((n₂ : ℝ) + 1) * M)))
            ≤ ((n₂ : ℝ) + 1) * M * ((1 / 2) * (δ₀ / (((n₂ : ℝ) + 1) * M))) := by
              gcongr
          _ = δ₀ / 2 := by
              have hne_zero : ((n₂ : ℝ) + 1) * M ≠ 0 := (mul_pos hn₂_pos hM_pos).ne'
              field_simp
      rw [hconst_eq] at h_lhs
      linarith
    · have hcauchy : (‖z‖₊ : ℝ) < (Q.cauchyBound : ℝ) :=
        NNReal.coe_lt_coe.mpr (Polynomial.IsRoot.norm_lt_cauchyBound hQ_ne hz)
      have hsup_le :
          (((Finset.range Q.natDegree).sup (fun j ↦ ‖Q.coeff j‖₊) : NNReal) : ℝ) ≤ M := by
        rw [← Real.coe_toNNReal M hM_pos.le]
        refine NNReal.coe_le_coe.mpr (Finset.sup_le fun j _ ↦ ?_)
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal M hM_pos.le]
        simpa [Q, Polynomial.coeff_map, coeff_bivarCompactFamily] using hcoeff_bound t ht j
      have hcauchy_le : (Q.cauchyBound : ℝ) ≤ M / δ_lc + 1 := by
        rw [Polynomial.cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
          coe_nnNorm, hQ_lc]
        have hdiv_le :
            (((Finset.range Q.natDegree).sup (fun j ↦ ‖Q.coeff j‖₊) : NNReal) : ℝ) /
              bivarHomogCoeff f n₂ t ≤ M / δ_lc :=
          div_le_div₀ hM_pos.le hsup_le hδ_lc (hlc_bound t ht)
        linarith
      rw [coe_nnNorm] at hcauchy
      dsimp [r₂]
      linarith
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc r₁ r₂
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hS_nonempty : S.Nonempty :=
    (Set.nonempty_Icc.mpr zero_le_one).prod (Set.nonempty_Icc.mpr hr₁_lt_r₂.le)
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    hS_compact.exists_isMinOn hS_nonempty (continuous_eval_bivarCompactFamily f).continuousOn
  let c₀ : ℝ := (bivarCompactFamily f p₀.1).eval p₀.2
  have hc₀_pos : 0 < c₀ :=
    eval_bivarCompactFamily_pos hf hp₀_mem.1 (hr₁_pos.trans_le hp₀_mem.2.1).le
  let L : ℝ := 1 + ∑ j ∈ Finset.range (n₂ + 1), M * (j : ℝ) * r₂ ^ j
  have hL_ge_one : 1 ≤ L := by
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (n₂ + 1), M * (j : ℝ) * r₂ ^ j :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    dsimp [L]
    linarith
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  let ψ : ℝ := (1 / 2) * min (Real.pi / 2) (c₀ / (L * r₂))
  have hψ_pos : 0 < ψ := by
    have hdiv_pos : 0 < c₀ / (L * r₂) := div_pos hc₀_pos (mul_pos hL_pos hr₂_pos)
    have hmin_pos : 0 < min (Real.pi / 2) (c₀ / (L * r₂)) :=
      lt_min Real.pi_div_two_pos hdiv_pos
    dsimp [ψ]
    linarith
  have hψ_lt_pi_div_two : ψ < Real.pi / 2 := by
    have hmin_le : min (Real.pi / 2) (c₀ / (L * r₂)) ≤ Real.pi / 2 := min_le_left _ _
    have hpi_pos : 0 < Real.pi / 2 := Real.pi_div_two_pos
    dsimp [ψ]
    linarith
  refine ⟨r₁, r₂, ψ, hr₁_pos, hr₁_lt_r₂, hψ_pos, hψ_lt_pi_div_two, ?_⟩
  intro t ht z hz
  obtain ⟨hz_gt, hz_lt⟩ := hnorm_bounds t ht z hz
  rw [mem_annularSector_iff]
  refine ⟨hz_gt, hz_lt, ?_⟩
  have hp_mem : (t, ‖z‖) ∈ S := ⟨ht, ⟨hz_gt.le, hz_lt.le⟩⟩
  have hc₀_le : c₀ ≤ (bivarCompactFamily f t).eval ‖z‖ := hp₀_min hp_mem
  let Q : ℂ[X] := (bivarCompactFamily f t).map (algebraMap ℝ ℂ)
  have hQ_deg : Q.natDegree = n₂ := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      simp [Q, Polynomial.coeff_map, coeff_bivarCompactFamily,
        bivarHomogCoeff_eq_zero_of_degY_lt hN]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp only [Q, Polynomial.coeff_map, coeff_bivarCompactFamily, map_ne_zero]
      exact (bivarHomogCoeff_degY_pos hf ht).ne'
  have hQ_norm_at_norm : ‖Q.eval (‖z‖ : ℂ)‖ = (bivarCompactFamily f t).eval ‖z‖ := by
    have hev : Q.eval (‖z‖ : ℂ) = algebraMap ℝ ℂ ((bivarCompactFamily f t).eval ‖z‖) := by
      rw [Polynomial.eval_eq_sum_range, hQ_deg, Polynomial.eval_eq_sum_range,
        natDegree_bivarCompactFamily_of_pos hf ht, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Q, Polynomial.coeff_map, coeff_bivarCompactFamily]
    rw [hev, norm_algebraMap_real_complex,
      abs_of_pos (eval_bivarCompactFamily_pos hf ht (norm_nonneg z))]
  have hQ_lip : ‖Q.eval z - Q.eval (‖z‖ : ℂ)‖ ≤ L * ‖z - (‖z‖ : ℂ)‖ := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, hQ_deg,
      ← Finset.sum_sub_distrib]
    calc
      ‖∑ j ∈ Finset.range (n₂ + 1), (Q.coeff j * z ^ j - Q.coeff j * (‖z‖ : ℂ) ^ j)‖
        ≤ ∑ j ∈ Finset.range (n₂ + 1), ‖Q.coeff j * (z ^ j - (‖z‖ : ℂ) ^ j)‖ := by
          refine (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← mul_sub]
      _ = ∑ j ∈ Finset.range (n₂ + 1),
            |bivarHomogCoeff f j t| * ‖z ^ j - (‖z‖ : ℂ) ^ j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Q, Polynomial.coeff_map, coeff_bivarCompactFamily]
      _ ≤ ∑ j ∈ Finset.range (n₂ + 1), M * ((j : ℝ) * r₂ ^ j * ‖z - (‖z‖ : ℂ)‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hnorm_ofReal : ‖(‖z‖ : ℂ)‖ ≤ r₂ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
            exact hz_lt.le
          exact mul_le_mul (hcoeff_bound t ht j)
            (norm_pow_sub_pow_le hr₂_ge_one hz_lt.le hnorm_ofReal j) (norm_nonneg _) hM_pos.le
      _ = (∑ j ∈ Finset.range (n₂ + 1), M * (j : ℝ) * r₂ ^ j) * ‖z - (‖z‖ : ℂ)‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ L * ‖z - (‖z‖ : ℂ)‖ := by
          have hsum_le : ∑ j ∈ Finset.range (n₂ + 1), M * (j : ℝ) * r₂ ^ j ≤ L := by
            dsimp [L]
            linarith
          exact mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
  have hc₀_upper : c₀ ≤ L * r₂ * |Complex.arg z| := by
    have hQe0 : Q.eval z = 0 := hz
    calc
      c₀ ≤ ‖Q.eval (‖z‖ : ℂ)‖ := by
        rw [hQ_norm_at_norm]
        exact hc₀_le
      _ = ‖Q.eval z - Q.eval (‖z‖ : ℂ)‖ := by
        rw [hQe0, zero_sub, norm_neg]
      _ ≤ L * ‖z - (‖z‖ : ℂ)‖ := hQ_lip
      _ ≤ L * (‖z‖ * |Complex.arg z|) :=
        mul_le_mul_of_nonneg_left (norm_sub_norm_ofReal_le z) hL_pos.le
      _ = (L * |Complex.arg z|) * ‖z‖ := by ring
      _ ≤ (L * |Complex.arg z|) * r₂ :=
        mul_le_mul_of_nonneg_left hz_lt.le (mul_nonneg hL_pos.le (abs_nonneg _))
      _ = L * r₂ * |Complex.arg z| := by ring
  have hLr₂_pos : 0 < L * r₂ := mul_pos hL_pos hr₂_pos
  have hdiv_le_arg : c₀ / (L * r₂) ≤ |Complex.arg z| :=
    (div_le_iff₀' hLr₂_pos).mpr hc₀_upper
  have hψ_lt_div : ψ < c₀ / (L * r₂) := by
    have hmin_le : min (Real.pi / 2) (c₀ / (L * r₂)) ≤ c₀ / (L * r₂) := min_le_right _ _
    have hdiv_pos : 0 < c₀ / (L * r₂) := div_pos hc₀_pos hLr₂_pos
    dsimp [ψ]
    linarith
  exact lt_of_lt_of_le hψ_lt_div hdiv_le_arg

/-- Uniform annular-sector root containment for all slices `bivarYSlice f x` (`x ≥ 0`) and the
leading polynomial at infinity `evalXInfty f` under `HasBivariateInfinityPositivity f`. -/
theorem exists_annularSector_containing_ySlice_and_evalXInfty_roots
    {f : MvPolynomial (Fin 2) ℝ} (hf : HasBivariateInfinityPositivity f) :
    ∃ r₁ r₂ ψ : ℝ,
      0 < r₁ ∧ r₁ < r₂ ∧ 0 < ψ ∧ ψ < Real.pi / 2 ∧
      (∀ x : ℝ, 0 ≤ x → ∀ z : ℂ,
        ((bivarYSlice f x).map (algebraMap ℝ ℂ)).IsRoot z →
        z ∈ annularSector r₁ r₂ ψ) ∧
      (∀ z : ℂ,
        ((evalXInfty f).map (algebraMap ℝ ℂ)).IsRoot z →
        z ∈ annularSector r₁ r₂ ψ) := by
  obtain ⟨r₁, r₂, ψ, hr₁, hr₁r₂, hψ, hψ_pi, hcompact⟩ :=
    exists_annularSector_containing_compactFamily_roots hf
  refine ⟨r₁, r₂, ψ, hr₁, hr₁r₂, hψ, hψ_pi, ?_, ?_⟩
  · intro x hx z hz
    let t : ℝ := x / (1 + x)
    have h1x_pos : 0 < 1 + x := by linarith
    have ht_nonneg : 0 ≤ t := div_nonneg hx h1x_pos.le
    have ht_lt_one : t < 1 := (div_lt_one h1x_pos).mpr (by linarith)
    have ht_ne_one : t ≠ 1 := ht_lt_one.ne
    have h1t_eq : 1 - t = 1 / (1 + x) := by
      dsimp [t]
      field_simp
      ring
    have hdiv_eq : t / (1 - t) = x := by
      rw [h1t_eq]
      dsimp [t]
      field_simp
    have hroot : ((bivarCompactFamily f t).map (algebraMap ℝ ℂ)).IsRoot z := by
      rw [Polynomial.IsRoot.def, bivarCompactFamily_of_ne_one f ht_ne_one, hdiv_eq,
        Polynomial.map_mul, Polynomial.eval_mul]
      have hz0 : ((bivarYSlice f x).map (algebraMap ℝ ℂ)).eval z = 0 := hz
      rw [hz0, mul_zero]
    exact hcompact t ⟨ht_nonneg, ht_lt_one.le⟩ z hroot
  · intro z hz
    have hroot : ((bivarCompactFamily f 1).map (algebraMap ℝ ℂ)).IsRoot z := by
      rwa [bivarCompactFamily_one]
    exact hcompact 1 ⟨zero_le_one, le_rfl⟩ z hroot

end UniformRootContainment

end Papers.arxiv_2401_11693
