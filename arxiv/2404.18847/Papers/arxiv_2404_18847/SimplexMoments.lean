module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gonzalez Avella, Jakub Czartowski,
   Dardo Goyeneche, Karol Życzkowski, "Cyclic measurements and simplified quantum state
   tomography", arXiv:2404.18847 (v1), https://arxiv.org/abs/2404.18847, DOI:
   https://doi.org/10.22331/q-2025-06-04-1763. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplex Lebesgue Monomial Integrals and Fourth-Moment Matrix Rank

This module formalizes the normalized flat Lebesgue monomial integral over the geometric
probability simplex (bridged to Mathlib's `Convexity.StdSimplex` and
`ProbabilityTheory.IsProbDist`) and proves that the simplex fourth-moment matrix has rank
`Nat.choose (d + 1) 2` for every dimension `2 ≤ d`, ruling out `d`-point simplex 4-designs and
hence cyclic 4-designs.

## Main declarations

In `Papers.arxiv_2404_18847`:
- **Geometric simplex domain, canonical bridge, and monomial integrals**:
  - `GeomSimplexDomain` (and `geomSimplexDomain_def`, `mem_geomSimplexDomain_iff`,
    `geomSimplexDomainEquivStdSimplex`, `snoc_mem_isProbDist_of_mem_geomSimplexDomain`,
    `isCompact_geomSimplexDomain`, `measurableSet_geomSimplexDomain`,
    `volume_geomSimplexDomain_lt_top`): the `m`-dimensional geometric simplex in `Fin m → ℝ` and
    its canonical bijection with `Convexity.StdSimplex ℝ (Fin (m + 1))`.
  - `intervalIntegral_pow_mul_one_sub_pow`: Beta-factorial evaluation of
    `∫ t in 0..1, t ^ a * (1 - t) ^ b`.
  - `setIntegral_geomSimplexDomain_monomial`, `volume_real_geomSimplexDomain`, and
    `normalizedSimplexIntegral_monomial`: unnormalized and normalized flat Lebesgue monomial
    integrals over `GeomSimplexDomain m`.
- **Fourth-moment matrix and rank bound**:
  - `simplexFourthMomentEntry` and `normalizedSimplexIntegral_fourth_moment`: fourth-moment
    tensor entries `M^{αβ}_{μν}` and their realization as degree-4 simplex integrals.
  - `simplexFourthMomentOp`, `simplexFourthMomentOp_injective_on_symm`,
    `simplexFourthMomentOp_const_off_diag`, and `printed_eqD5_coeff_ne_true_dim_two`: the induced
    linear operator on `d × d` real matrices, injectivity on symmetric matrices for `2 ≤ d`, and
    the Appendix D symmetry reduction with its Eq. (D5) discrepancy check.
  - `finrank_range_simplexFourthMomentOp` and `lt_finrank_range_simplexFourthMomentOp`: proof
    that the rank equals `Nat.choose (d + 1) 2` and strictly exceeds `d` for `2 ≤ d`.
  - `empiricalFourthMomentOp`, `finrank_range_empiricalFourthMomentOp_le`,
    `not_exists_empiricalFourthMoment_eq_of_card_le`, and
    `not_forall_fourth_moment_eq_of_card_le`: rank upper bound for `N`-point empirical
    fourth-moment operators and nonexistence of `d`-point simplex 4-designs.

## Source correspondence

- `Paper.tex` (`arXiv:2404.18847v1`), Section 2 (Definition 4 and
  Eq. `\label{eq:general_simplex_av}`), Section 3 (Theorem 15), and
  Appendix D.

## Formalization Notes

- In Appendix D, Eq. (D5) writes
  `A_1 + \frac{(d-1)(d+2)}{3(d+3)} A_2 = 0` for the first reduced symmetry equation, whereas
  evaluating Eq. (D3) using Eq. `\label{eq:general_simplex_av}` gives
  `(24 + 4(d - 1)) A_1 + (d - 1)(12 + 2(d - 2)) A_2 = 0`, i.e.,
  `A_1 + \frac{(d-1)(d+4)}{2(d+5)} A_2 = 0` (equivalently `2(d+5) S_1 + (d+4) S_2 = 0` in the
  summed variables `S_1 = d A_1`, `S_2 = d(d-1) A_2`). The second equation
  `A_1 + \frac{d^2+3d-2}{2(d+4)} A_2 = 0` is exact, and the system has determinant
  `2(d+2)(d+3) > 0`, so the rank conclusion `\mathrm{rank}(M) = \binom{d+1}{2}` holds as stated.
-/

public section

open MeasureTheory Set
open scoped Topology Interval Pointwise Matrix

namespace Papers.arxiv_2404_18847

/-! ### Geometric Simplex Domain and Monomial Integrals -/

/-- The `m`-dimensional geometric simplex `{x : Fin m → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}`. -/
def GeomSimplexDomain (m : ℕ) : Set (Fin m → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem geomSimplexDomain_def (m : ℕ) :
    GeomSimplexDomain m = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := by
  rfl

@[simp, grind =]
theorem mem_geomSimplexDomain_iff {m : ℕ} {x : Fin m → ℝ} :
    x ∈ GeomSimplexDomain m ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := by
  rfl

/-- Appending `1 - ∑ i, x i` to `x ∈ GeomSimplexDomain m` yields a canonical probability
distribution `ProbabilityTheory.IsProbDist` on `Fin (m + 1)`. -/
theorem snoc_mem_isProbDist_of_mem_geomSimplexDomain {m : ℕ} {x : Fin m → ℝ}
    (hx : x ∈ GeomSimplexDomain m) :
    ProbabilityTheory.IsProbDist (Fin.snoc (α := fun _ ↦ ℝ) x (1 - ∑ i : Fin m, x i)) := by
  rw [mem_geomSimplexDomain_iff] at hx
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [Fin.snoc_last] using sub_nonneg.mpr hx.2
    · simpa [Fin.snoc_castSucc] using hx.1 j
  · rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring

/-- Canonical equivalence between the geometric simplex `GeomSimplexDomain m` in `Fin m → ℝ` and
Mathlib's standard simplex `Convexity.StdSimplex ℝ (Fin (m + 1))`. -/
noncomputable def geomSimplexDomainEquivStdSimplex (m : ℕ) :
    GeomSimplexDomain m ≃ Convexity.StdSimplex ℝ (Fin (m + 1)) where
  toFun x :=
    { weights :=
        Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ ↦ ℝ) x.1 (1 - ∑ i : Fin m, x.1 i))
      nonneg := fun i ↦ by
        change 0 ≤ Fin.snoc (α := fun _ ↦ ℝ) x.1 (1 - ∑ j : Fin m, x.1 j) i
        exact (snoc_mem_isProbDist_of_mem_geomSimplexDomain x.2).1 i
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        change (∑ i : Fin (m + 1), Fin.snoc (α := fun _ ↦ ℝ) x.1 (1 - ∑ j : Fin m, x.1 j) i) = 1
        exact (snoc_mem_isProbDist_of_mem_geomSimplexDomain x.2).2 }
  invFun w :=
    ⟨Fin.init w.weights, (mem_geomSimplexDomain_iff).mpr
      ⟨fun i ↦ w.weights_nonneg i.castSucc, by
        have htot : ∑ i : Fin (m + 1), w.weights i = 1 := w.total_of_fintype
        rw [Fin.sum_univ_castSucc] at htot
        have hw : 0 ≤ w.weights (Fin.last m) := w.weights_nonneg (Fin.last m)
        change ∑ i : Fin m, w.weights i.castSucc ≤ 1
        linarith⟩⟩
  left_inv x := Subtype.ext (by ext i; simp [Fin.init])
  right_inv w := by
    apply Convexity.StdSimplex.ext
    ext i
    change Fin.snoc (α := fun _ ↦ ℝ) (Fin.init w.weights)
        (1 - ∑ j : Fin m, Fin.init w.weights j) i = w.weights i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have htot : ∑ k : Fin (m + 1), w.weights k = 1 := w.total_of_fintype
      rw [Fin.sum_univ_castSucc] at htot
      simp only [Fin.snoc_last, Fin.init]
      linarith
    · simp [Fin.init]

@[simp, grind =]
theorem geomSimplexDomainEquivStdSimplex_weights_castSucc {m : ℕ} (x : GeomSimplexDomain m)
    (i : Fin m) :
    (geomSimplexDomainEquivStdSimplex m x).weights i.castSucc = x.1 i := by
  change Fin.snoc (α := fun _ ↦ ℝ) x.1 (1 - ∑ j : Fin m, x.1 j) i.castSucc = x.1 i
  simp [Fin.snoc_castSucc]

@[simp, grind =]
theorem geomSimplexDomainEquivStdSimplex_weights_last {m : ℕ} (x : GeomSimplexDomain m) :
    (geomSimplexDomainEquivStdSimplex m x).weights (Fin.last m) = 1 - ∑ j : Fin m, x.1 j := by
  change Fin.snoc (α := fun _ ↦ ℝ) x.1 (1 - ∑ j : Fin m, x.1 j) (Fin.last m) = _
  simp [Fin.snoc_last]

@[simp, grind =]
theorem geomSimplexDomainEquivStdSimplex_symm_apply {m : ℕ}
    (w : Convexity.StdSimplex ℝ (Fin (m + 1))) (i : Fin m) :
    ((geomSimplexDomainEquivStdSimplex m).symm w).1 i = w.weights i.castSucc := by
  rfl

private theorem isClosed_geomSimplexDomain (m : ℕ) : IsClosed (GeomSimplexDomain m) := by
  have h1 : IsClosed (⋂ i : Fin m, {x : Fin m → ℝ | 0 ≤ x i}) :=
    isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {x : Fin m → ℝ | ∑ i : Fin m, x i ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have heq : GeomSimplexDomain m =
      (⋂ i : Fin m, {x : Fin m → ℝ | 0 ≤ x i}) ∩ {x : Fin m → ℝ | ∑ i : Fin m, x i ≤ 1} := by
    ext x
    simp [GeomSimplexDomain]
  rw [heq]
  exact h1.inter h2

/-- The geometric simplex `GeomSimplexDomain m` is compact in `Fin m → ℝ`. -/
theorem isCompact_geomSimplexDomain (m : ℕ) : IsCompact (GeomSimplexDomain m) := by
  have hsub : GeomSimplexDomain m ⊆ Metric.closedBall (0 : Fin m → ℝ) 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hx.1 i)]
    exact (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_geomSimplexDomain m)
    (Metric.isBounded_closedBall.subset hsub)

/-- The geometric simplex `GeomSimplexDomain m` is Borel measurable. -/
theorem measurableSet_geomSimplexDomain (m : ℕ) : MeasurableSet (GeomSimplexDomain m) :=
  (isCompact_geomSimplexDomain m).measurableSet

/-- The geometric simplex `GeomSimplexDomain m` has finite Lebesgue measure. -/
theorem volume_geomSimplexDomain_lt_top (m : ℕ) : volume (GeomSimplexDomain m) < ⊤ :=
  (isCompact_geomSimplexDomain m).measure_lt_top

/-- Evaluation of the Beta-type polynomial integral `∫ t in 0..1, t ^ a * (1 - t) ^ b`
as `a! * b! / (a + b + 1)!`. -/
theorem intervalIntegral_pow_mul_one_sub_pow (a b : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b) =
      ((Nat.factorial a * Nat.factorial b : ℝ) / (Nat.factorial (a + b + 1) : ℝ)) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero, Nat.factorial_succ]
    push_cast
    have ha : (a : ℝ) + 1 ≠ 0 := by positivity
    have hfac : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    field_simp
  | succ b ih =>
    let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (b + 1)
    let u' : ℝ → ℝ := fun t ↦ -(((b : ℝ) + 1) * (1 - t) ^ b)
    let v : ℝ → ℝ := fun t ↦ t ^ (a + 1) / ((a : ℝ) + 1)
    let v' : ℝ → ℝ := fun t ↦ t ^ a
    have ha : (a : ℝ) + 1 ≠ 0 := by positivity
    have hu : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt u (u' t) t := by
      intro t _
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      convert hsub.pow (b + 1) using 1
      dsimp only [u']
      push_cast
      ring
    have hv : ∀ t ∈ [[(0 : ℝ), 1]], HasDerivAt v (v' t) t := by
      intro t _
      convert (hasDerivAt_pow (a + 1) t).div_const ((a : ℝ) + 1) using 1
      dsimp only [v']
      push_cast
      field_simp
    have hu'_int : IntervalIntegrable u' volume 0 1 := by
      dsimp only [u']
      exact Continuous.intervalIntegrable (by fun_prop) 0 1
    have hv'_int : IntervalIntegrable v' volume 0 1 := by
      dsimp only [v']
      exact Continuous.intervalIntegrable (by fun_prop) 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hcomm : (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1)) =
        ∫ t in (0 : ℝ)..1, u t * v' t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [u, v']
      ring
    have hbnd : u 1 * v 1 - u 0 * v 0 = 0 := by
      dsimp only [u, v]
      rw [sub_self, zero_pow (Nat.succ_ne_zero b), zero_mul, zero_sub,
        zero_pow (Nat.succ_ne_zero a), zero_div, mul_zero, neg_zero]
    have hrhs : (∫ t in (0 : ℝ)..1, u' t * v t) =
        -((((b : ℝ) + 1) / ((a : ℝ) + 1)) * ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b) := by
      have hcongr : (∫ t in (0 : ℝ)..1, u' t * v t) =
          ∫ t in (0 : ℝ)..1, (-(((b : ℝ) + 1) / ((a : ℝ) + 1))) * (t ^ (a + 1) * (1 - t) ^ b) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [u', v]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul, neg_mul]
    rw [hcomm, hibp, hbnd, hrhs, zero_sub, neg_neg, ih (a + 1)]
    have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hidx, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have hfac_tot : (Nat.factorial (a + (b + 1) + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp

private theorem piFinSuccAbove_symm_zero_apply {m : ℕ} (t : ℝ) (z : Fin m → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (t, z) = Fin.cons t z := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

private theorem mem_piFinSuccAbove_preimage_geomSimplexDomain_iff {m : ℕ} (t : ℝ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (z : Fin m → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (t, z) ∈
      GeomSimplexDomain (m + 1) ↔ z ∈ (1 - t) • GeomSimplexDomain m := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [piFinSuccAbove_symm_zero_apply]
  simp only [mem_geomSimplexDomain_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ]
  constructor
  · rintro ⟨⟨_, hz0⟩, hsum⟩
    refine ⟨(1 - t)⁻¹ • z, ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr h1t.le) (hz0 j), ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact (inv_mul_le_iff₀ h1t).mpr (by linarith)
    · dsimp only
      rw [smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
  · rintro ⟨y, ⟨hy0, hysum⟩, rfl⟩
    dsimp only
    refine ⟨⟨ht.1.le, fun j ↦ mul_nonneg h1t.le (hy0 j)⟩, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hmul : (1 - t) * ∑ j : Fin m, y j ≤ (1 - t) * 1 :=
      mul_le_mul_of_nonneg_left hysum h1t.le
    linarith

private theorem piFinSuccAbove_not_mem_of_not_mem_Icc {m : ℕ} {t : ℝ}
    (ht : t ∉ Icc (0 : ℝ) 1) (z : Fin m → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (t, z) ∉
      GeomSimplexDomain (m + 1) := by
  rw [piFinSuccAbove_symm_zero_apply]
  simp only [mem_geomSimplexDomain_iff, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, not_and, not_le]
  rintro ⟨ht0, hz0⟩
  have hzsum : 0 ≤ ∑ j : Fin m, z j := Finset.sum_nonneg fun j _ ↦ hz0 j
  by_contra! hle
  exact ht ⟨ht0, by linarith⟩

private theorem monomial_piFinSuccAbove_smul {m : ℕ} (κ : Fin (m + 2) → ℕ) (t : ℝ)
    (y : Fin m → ℝ) :
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    let x := e (t, (1 - t) • y)
    (∏ i : Fin (m + 1), x i ^ (κ i.castSucc)) *
      (1 - ∑ i : Fin (m + 1), x i) ^ (κ (Fin.last (m + 1))) =
      (t ^ (κ 0) * (1 - t) ^ (∑ α : Fin (m + 1), κ α.succ)) *
        ((∏ j : Fin m, y j ^ (κ j.succ.castSucc)) *
          (1 - ∑ j : Fin m, y j) ^ (κ (Fin.last (m + 1)))) := by
  dsimp only
  rw [piFinSuccAbove_symm_zero_apply]
  conv_lhs => rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, Pi.smul_apply, smul_eq_mul,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  have h1 : 1 - (t + (1 - t) * ∑ j : Fin m, y j) = (1 - t) * (1 - ∑ j : Fin m, y j) := by ring
  have hsum : (∑ α : Fin (m + 1), κ α.succ) =
      (∑ j : Fin m, κ j.succ.castSucc) + κ (Fin.last (m + 1)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last]
  rw [h1, mul_pow, hsum, pow_add]
  ring

/-- The unnormalized flat Lebesgue integral of a monomial over `GeomSimplexDomain m`
equals `(∏ α, (κ α)!) / (m + ∑ α, κ α)!`. -/
theorem setIntegral_geomSimplexDomain_monomial (m : ℕ) (κ : Fin (m + 1) → ℕ) :
    (∫ x in GeomSimplexDomain m,
      (∏ i : Fin m, x i ^ (κ i.castSucc)) * (1 - ∑ i : Fin m, x i) ^ (κ (Fin.last m))) =
    (∏ α : Fin (m + 1), (Nat.factorial (κ α) : ℝ)) /
      (Nat.factorial (m + ∑ α : Fin (m + 1), κ α) : ℝ) := by
  induction m with
  | zero =>
    have hdom : GeomSimplexDomain 0 = Set.univ := by
      ext x
      simp [GeomSimplexDomain]
    have hfun : (fun x : Fin 0 → ℝ ↦
        (∏ i : Fin 0, x i ^ (κ i.castSucc)) * (1 - ∑ i : Fin 0, x i) ^ (κ (Fin.last 0))) =
        fun _ ↦ (1 : ℝ) := by
      ext x
      simp
    have huniv : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [volume_pi, Measure.pi_univ]
      simp
    rw [hdom, hfun, setIntegral_const, Measure.real, huniv, ENNReal.toReal_one,
      one_smul, Fin.prod_univ_one, Fin.sum_univ_one, zero_add]
    have hfac : (Nat.factorial (κ 0) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (div_self hfac).symm
  | succ m ih =>
    let f : (Fin (m + 1) → ℝ) → ℝ := fun x ↦
      (∏ i : Fin (m + 1), x i ^ (κ i.castSucc)) *
        (1 - ∑ i : Fin (m + 1), x i) ^ (κ (Fin.last (m + 1)))
    let e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    let D : Set (ℝ × (Fin m → ℝ)) := e ⁻¹' GeomSimplexDomain (m + 1)
    let κ' : Fin (m + 1) → ℕ := fun α ↦ κ α.succ
    have hem : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm _
    have hD : MeasurableSet D := e.measurable (measurableSet_geomSimplexDomain (m + 1))
    have hf_cont : Continuous f := by dsimp only [f]; fun_prop
    have hf_int : IntegrableOn f (GeomSimplexDomain (m + 1)) volume :=
      hf_cont.locallyIntegrable.integrableOn_isCompact (isCompact_geomSimplexDomain (m + 1))
    have hind_int : Integrable (D.indicator (f ∘ e)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (integrable_indicator_iff hD).mpr
        ((hem.integrableOn_comp_preimage e.measurableEmbedding).mpr hf_int)
    have hsplit : (∫ x in GeomSimplexDomain (m + 1), f x) =
        ∫ t : ℝ, ∫ z : Fin m → ℝ, D.indicator (f ∘ e) (t, z) := by
      calc (∫ x in GeomSimplexDomain (m + 1), f x)
        _ = ∫ x in GeomSimplexDomain (m + 1), f x ∂(Measure.map e volume) := by rw [hem.map_eq]
        _ = ∫ p in D, f (e p) := setIntegral_map_equiv e f (GeomSimplexDomain (m + 1))
        _ = ∫ p, D.indicator (f ∘ e) p ∂(volume.prod volume) := by
            rw [← Measure.volume_eq_prod, ← integral_indicator hD]
            rfl
        _ = ∫ t : ℝ, ∫ z : Fin m → ℝ, D.indicator (f ∘ e) (t, z) :=
            MeasureTheory.integral_prod _ hind_int
    have hcompl : ∀ t ∉ Icc (0 : ℝ) 1, (∫ z : Fin m → ℝ, D.indicator (f ∘ e) (t, z)) = 0 := by
      intro t ht
      have hzero : (fun z : Fin m → ℝ ↦ D.indicator (f ∘ e) (t, z)) = 0 := by
        ext z
        exact indicator_of_notMem (piFinSuccAbove_not_mem_of_not_mem_Icc ht z) _
      rw [hzero]
      simp
    let J : ℝ := ∫ y in GeomSimplexDomain m,
      (∏ j : Fin m, y j ^ (κ' j.castSucc)) * (1 - ∑ j : Fin m, y j) ^ (κ' (Fin.last m))
    have hinner : ∀ t ∈ Ioo (0 : ℝ) 1,
        (∫ z : Fin m → ℝ, D.indicator (f ∘ e) (t, z)) =
          (t ^ (κ 0) * (1 - t) ^ (m + ∑ α : Fin (m + 1), κ' α)) * J := by
      intro t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hsmul_meas : MeasurableSet ((1 - t) • GeomSimplexDomain m) := by
        have heq : (1 - t) • GeomSimplexDomain m = (fun z : Fin m → ℝ ↦ (1 - t)⁻¹ • z) ⁻¹'
            GeomSimplexDomain m := by
          ext z
          simp only [Set.mem_smul_set, Set.mem_preimage]
          refine ⟨?_, fun hz ↦ ⟨(1 - t)⁻¹ • z, hz, ?_⟩⟩
          · rintro ⟨y, hy, rfl⟩
            rwa [smul_smul, inv_mul_cancel₀ h1t.ne', one_smul]
          · rw [smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
        rw [heq]
        exact (measurableSet_geomSimplexDomain m).preimage (measurable_const_smul (1 - t)⁻¹)
      have hind_eq : (fun z : Fin m → ℝ ↦ D.indicator (f ∘ e) (t, z)) =
          ((1 - t) • GeomSimplexDomain m).indicator (fun z ↦ f (e (t, z))) := by
        ext z
        by_cases hz : z ∈ (1 - t) • GeomSimplexDomain m
        · have hzD : (t, z) ∈ D :=
            (mem_piFinSuccAbove_preimage_geomSimplexDomain_iff t ht z).mpr hz
          rw [indicator_of_mem hzD, indicator_of_mem hz]
          rfl
        · have hzD : (t, z) ∉ D := fun h ↦
            hz ((mem_piFinSuccAbove_preimage_geomSimplexDomain_iff t ht z).mp h)
          rw [indicator_of_notMem hzD, indicator_of_notMem hz]
      rw [hind_eq, integral_indicator hsmul_meas]
      have hscale := Measure.setIntegral_comp_smul_of_pos (F := ℝ) volume
        (fun z : Fin m → ℝ ↦ f (e (t, z))) (GeomSimplexDomain m) h1t
      rw [Module.finrank_fin_fun ℝ] at hscale
      have hpow_ne : (1 - t) ^ m ≠ 0 := pow_ne_zero m h1t.ne'
      have hscale' : (∫ z in (1 - t) • GeomSimplexDomain m, f (e (t, z))) =
          (1 - t) ^ m * ∫ y in GeomSimplexDomain m, f (e (t, (1 - t) • y)) := by
        rw [hscale, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
      rw [hscale']
      have hmon : (fun y : Fin m → ℝ ↦ f (e (t, (1 - t) • y))) =
          fun y ↦ (t ^ (κ 0) * (1 - t) ^ (∑ α : Fin (m + 1), κ' α)) *
            ((∏ j : Fin m, y j ^ (κ' j.castSucc)) *
              (1 - ∑ j : Fin m, y j) ^ (κ' (Fin.last m))) := by
        ext y
        exact monomial_piFinSuccAbove_smul κ t y
      rw [hmon, MeasureTheory.integral_const_mul]
      dsimp only [J]
      rw [pow_add]
      ring
    have hIcc : (∫ t : ℝ, ∫ z : Fin m → ℝ, D.indicator (f ∘ e) (t, z)) =
        ∫ t in (0 : ℝ)..1, (t ^ (κ 0) * (1 - t) ^ (m + ∑ α : Fin (m + 1), κ' α)) * J := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
        ← setIntegral_congr_set Ioo_ae_eq_Icc,
        setIntegral_congr_fun measurableSet_Ioo hinner,
        setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
    have hJ : J = (∏ α : Fin (m + 1), (Nat.factorial (κ' α) : ℝ)) /
        (Nat.factorial (m + ∑ α : Fin (m + 1), κ' α) : ℝ) := ih κ'
    change (∫ x in GeomSimplexDomain (m + 1), f x) = _
    rw [hsplit, hIcc, intervalIntegral.integral_mul_const,
      intervalIntegral_pow_mul_one_sub_pow (κ 0) (m + ∑ α : Fin (m + 1), κ' α), hJ]
    have hfac_ne : (Nat.factorial (m + ∑ α : Fin (m + 1), κ' α) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsum_β : (∑ β : Fin (m + 2), κ β) = κ 0 + ∑ α : Fin (m + 1), κ' α :=
      Fin.sum_univ_succ κ
    have hsum_idx : κ 0 + (m + ∑ α : Fin (m + 1), κ' α) + 1 =
        (m + 1) + ∑ β : Fin (m + 2), κ β := by
      rw [hsum_β]
      omega
    have hprod_β : (∏ β : Fin (m + 2), (Nat.factorial (κ β) : ℝ)) =
        (Nat.factorial (κ 0) : ℝ) * ∏ α : Fin (m + 1), (Nat.factorial (κ' α) : ℝ) :=
      Fin.prod_univ_succ fun β ↦ (Nat.factorial (κ β) : ℝ)
    rw [hsum_idx, hprod_β]
    field_simp

/-- The flat Lebesgue volume of the `m`-dimensional geometric simplex is `1 / m!`. -/
theorem volume_real_geomSimplexDomain (m : ℕ) :
    volume.real (GeomSimplexDomain m) = 1 / (Nat.factorial m : ℝ) := by
  have h := setIntegral_geomSimplexDomain_monomial m 0
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one,
    setIntegral_const, smul_eq_mul, Nat.factorial_zero, Nat.cast_one,
    Finset.sum_const_zero, add_zero] at h
  exact h

/-- The normalized flat Lebesgue expectation of a monomial over `GeomSimplexDomain m`
equals `m! * (∏ α, (κ α)!) / (m + ∑ α, κ α)!`. -/
theorem normalizedSimplexIntegral_monomial (m : ℕ) (κ : Fin (m + 1) → ℕ) :
    (volume.real (GeomSimplexDomain m))⁻¹ *
      (∫ x in GeomSimplexDomain m,
        (∏ i : Fin m, x i ^ (κ i.castSucc)) * (1 - ∑ i : Fin m, x i) ^ (κ (Fin.last m))) =
    ((Nat.factorial m : ℝ) * ∏ α : Fin (m + 1), (Nat.factorial (κ α) : ℝ)) /
      (Nat.factorial (m + ∑ α : Fin (m + 1), κ α) : ℝ) := by
  rw [volume_real_geomSimplexDomain, one_div, inv_inv,
    setIntegral_geomSimplexDomain_monomial, mul_div_assoc]

/-! ### Fourth-Moment Tensor and Matrix Rank -/

/-- The fourth-moment tensor entry `M^{αβ}_{μν} = ⟨p_α p_β p_μ p_ν⟩_{Δ_d}` over the
`(d - 1)`-dimensional probability simplex. -/
noncomputable def simplexFourthMomentEntry (d : ℕ) (α β μ ν : Fin d) : ℝ :=
  ((Nat.factorial (d - 1) : ℝ) *
    ∏ γ : Fin d, (Nat.factorial
      ((if γ = α then 1 else 0) + (if γ = β then 1 else 0) +
        (if γ = μ then 1 else 0) + (if γ = ν then 1 else 0)) : ℝ)) /
    (Nat.factorial (d + 3) : ℝ)

theorem simplexFourthMomentEntry_def (d : ℕ) (α β μ ν : Fin d) :
    simplexFourthMomentEntry d α β μ ν =
      ((Nat.factorial (d - 1) : ℝ) *
        ∏ γ : Fin d, (Nat.factorial
          ((if γ = α then 1 else 0) + (if γ = β then 1 else 0) +
            (if γ = μ then 1 else 0) + (if γ = ν then 1 else 0)) : ℝ)) /
        (Nat.factorial (d + 3) : ℝ) := by
  rfl

theorem simplexFourthMomentEntry_comm_left (d : ℕ) (α β μ ν : Fin d) :
    simplexFourthMomentEntry d β α μ ν = simplexFourthMomentEntry d α β μ ν := by
  simp only [simplexFourthMomentEntry]
  congr 2
  refine Finset.prod_congr rfl fun γ _ ↦ ?_
  ring_nf

theorem simplexFourthMomentEntry_comm_right (d : ℕ) (α β μ ν : Fin d) :
    simplexFourthMomentEntry d α β ν μ = simplexFourthMomentEntry d α β μ ν := by
  simp only [simplexFourthMomentEntry]
  congr 2
  refine Finset.prod_congr rfl fun γ _ ↦ ?_
  ring_nf

theorem simplexFourthMomentEntry_swap_pairs (d : ℕ) (α β μ ν : Fin d) :
    simplexFourthMomentEntry d μ ν α β = simplexFourthMomentEntry d α β μ ν := by
  simp only [simplexFourthMomentEntry]
  congr 2
  refine Finset.prod_congr rfl fun γ _ ↦ ?_
  ring_nf

/-- For `d = m + 1`, `simplexFourthMomentEntry (m + 1) α β μ ν` equals the normalized flat
Lebesgue simplex integral of the degree-4 monomial `p_α p_β p_μ p_ν`. -/
theorem normalizedSimplexIntegral_fourth_moment (m : ℕ) (α β μ ν : Fin (m + 1)) :
    (volume.real (GeomSimplexDomain m))⁻¹ *
      (∫ x in GeomSimplexDomain m,
        Fin.snoc (α := fun _ ↦ ℝ) x (1 - ∑ i : Fin m, x i) α *
          Fin.snoc (α := fun _ ↦ ℝ) x (1 - ∑ i : Fin m, x i) β *
          Fin.snoc (α := fun _ ↦ ℝ) x (1 - ∑ i : Fin m, x i) μ *
          Fin.snoc (α := fun _ ↦ ℝ) x (1 - ∑ i : Fin m, x i) ν) =
    simplexFourthMomentEntry (m + 1) α β μ ν := by
  let κ : Fin (m + 1) → ℕ := fun γ ↦
    (if γ = α then 1 else 0) + (if γ = β then 1 else 0) +
      (if γ = μ then 1 else 0) + (if γ = ν then 1 else 0)
  have hprod_p : ∀ p : Fin (m + 1) → ℝ,
      (∏ γ : Fin (m + 1), p γ ^ (κ γ)) = p α * p β * p μ * p ν := by
    intro p
    have hpow : ∀ γ : Fin (m + 1), p γ ^ (κ γ) =
        p γ ^ (if γ = α then 1 else 0) * p γ ^ (if γ = β then 1 else 0) *
          p γ ^ (if γ = μ then 1 else 0) * p γ ^ (if γ = ν then 1 else 0) := by
      intro γ
      dsimp only [κ]
      simp only [pow_add]
    have hsingle : ∀ δ : Fin (m + 1),
        (∏ γ : Fin (m + 1), p γ ^ (if γ = δ then 1 else 0)) = p δ := by
      intro δ
      have hterm : ∀ γ : Fin (m + 1),
          p γ ^ (if γ = δ then 1 else 0) = if γ = δ then p γ else 1 := by
        intro γ
        split_ifs <;> simp
      simp_rw [hterm, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hpow, Finset.prod_mul_distrib, hsingle]
  have hint_eq : (∫ x in GeomSimplexDomain m,
      Fin.snoc (α := fun _ ↦ ℝ) x (1 - ∑ i : Fin m, x i) α *
        Fin.snoc (α := fun _ ↦ ℝ) x (1 - ∑ i : Fin m, x i) β *
        Fin.snoc (α := fun _ ↦ ℝ) x (1 - ∑ i : Fin m, x i) μ *
        Fin.snoc (α := fun _ ↦ ℝ) x (1 - ∑ i : Fin m, x i) ν) =
      ∫ x in GeomSimplexDomain m,
        (∏ i : Fin m, x i ^ (κ i.castSucc)) * (1 - ∑ i : Fin m, x i) ^ (κ (Fin.last m)) := by
    refine setIntegral_congr_fun (measurableSet_geomSimplexDomain m) fun x _ ↦ ?_
    rw [← hprod_p (Fin.snoc (α := fun _ ↦ ℝ) x (1 - ∑ i : Fin m, x i)), Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsum_κ : ∑ γ : Fin (m + 1), κ γ = 4 := by
    dsimp only [κ]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hint_eq, normalizedSimplexIntegral_monomial m κ, hsum_κ]
  simp only [simplexFourthMomentEntry, Nat.add_sub_cancel]
  have hidx : m + 4 = m + 1 + 3 := by omega
  rw [hidx]

/-- The linear operator on `d × d` real matrices induced by the simplex fourth-moment tensor. -/
noncomputable def simplexFourthMomentOp (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun X := Matrix.of fun α β ↦ ∑ μ, ∑ ν, simplexFourthMomentEntry d α β μ ν * X μ ν
  map_add' X Y := by
    ext α β
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext α β
    simp [Finset.mul_sum, mul_left_comm]

theorem simplexFourthMomentOp_def (d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    simplexFourthMomentOp d X =
      Matrix.of fun α β ↦ ∑ μ, ∑ ν, simplexFourthMomentEntry d α β μ ν * X μ ν := by
  rfl

@[simp, grind =]
theorem simplexFourthMomentOp_apply (d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) (α β : Fin d) :
    simplexFourthMomentOp d X α β =
      ∑ μ, ∑ ν, simplexFourthMomentEntry d α β μ ν * X μ ν := by
  rfl

theorem simplexFourthMomentOp_transpose (d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    simplexFourthMomentOp d Xᵀ = simplexFourthMomentOp d X := by
  ext α β
  simp only [simplexFourthMomentOp_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [simplexFourthMomentEntry_comm_right]

theorem isSymm_simplexFourthMomentOp (d : ℕ) (X : Matrix (Fin d) (Fin d) ℝ) :
    (simplexFourthMomentOp d X).IsSymm := by
  refine Matrix.IsSymm.ext fun α β ↦ ?_
  simp only [simplexFourthMomentOp_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [simplexFourthMomentEntry_comm_left]

/-! ### Explicit Moment Weights and Kernel on Symmetric Matrices -/

private noncomputable def fourthMomentWeight {d : ℕ} (α β μ ν : Fin d) : ℝ :=
  ∏ γ : Fin d, (Nat.factorial
    ((if γ = α then 1 else 0) + (if γ = β then 1 else 0) +
      (if γ = μ then 1 else 0) + (if γ = ν then 1 else 0)) : ℝ)

private theorem fourthMomentWeight_comm_left {d : ℕ} (α β μ ν : Fin d) :
    fourthMomentWeight β α μ ν = fourthMomentWeight α β μ ν := by
  refine Finset.prod_congr rfl fun γ _ ↦ ?_
  ring_nf

private theorem fourthMomentWeight_comm_right {d : ℕ} (α β μ ν : Fin d) :
    fourthMomentWeight α β ν μ = fourthMomentWeight α β μ ν := by
  refine Finset.prod_congr rfl fun γ _ ↦ ?_
  ring_nf

private theorem fourthMomentWeight_eq_prod_subset {d : ℕ} (α β μ ν : Fin d)
    (S : Finset (Fin d)) (hα : α ∈ S) (hβ : β ∈ S) (hμ : μ ∈ S) (hν : ν ∈ S) :
    fourthMomentWeight α β μ ν =
      ∏ γ ∈ S, (Nat.factorial
        ((if γ = α then 1 else 0) + (if γ = β then 1 else 0) +
          (if γ = μ then 1 else 0) + (if γ = ν then 1 else 0)) : ℝ) := by
  symm
  refine Finset.prod_subset (Finset.subset_univ S) fun γ _ hγS ↦ ?_
  have h1 : γ ≠ α := fun h ↦ hγS (h ▸ hα)
  have h2 : γ ≠ β := fun h ↦ hγS (h ▸ hβ)
  have h3 : γ ≠ μ := fun h ↦ hγS (h ▸ hμ)
  have h4 : γ ≠ ν := fun h ↦ hγS (h ▸ hν)
  simp [h1, h2, h3, h4]

private theorem fourthMomentWeight_diag_diag {d : ℕ} (α μ : Fin d) :
    fourthMomentWeight α α μ μ = 20 * (if μ = α then (1 : ℝ) else 0) + 4 := by
  by_cases hμα : μ = α
  · subst μ
    rw [fourthMomentWeight_eq_prod_subset α α α α {α} (by simp) (by simp) (by simp) (by simp)]
    simp
    norm_num
  · rw [fourthMomentWeight_eq_prod_subset α α μ μ {α, μ}
      (by simp) (by simp) (by simp) (by simp), Finset.prod_pair (Ne.symm hμα)]
    simp [hμα, Ne.symm hμα]
    norm_num

private theorem fourthMomentWeight_diag_off {d : ℕ} (α μ ν : Fin d) (hμν : μ ≠ ν) :
    fourthMomentWeight α α μ ν =
      4 * (if μ = α then (1 : ℝ) else 0) + 4 * (if ν = α then (1 : ℝ) else 0) + 2 := by
  by_cases hμα : μ = α
  · subst μ
    rw [fourthMomentWeight_eq_prod_subset α α α ν {α, ν}
      (by simp) (by simp) (by simp) (by simp), Finset.prod_pair hμν]
    simp [hμν, Ne.symm hμν]
    norm_num
  · by_cases hνα : ν = α
    · subst ν
      rw [fourthMomentWeight_eq_prod_subset α α μ α {α, μ}
        (by simp) (by simp) (by simp) (by simp), Finset.prod_pair (Ne.symm hμν)]
      simp [hμν, Ne.symm hμν]
      norm_num
    · rw [fourthMomentWeight_eq_prod_subset α α μ ν (insert α {μ, ν})
        (by simp) (by simp) (by simp) (by simp)]
      have hα_notMem : α ∉ ({μ, ν} : Finset (Fin d)) := by simp [Ne.symm hμα, Ne.symm hνα]
      rw [Finset.prod_insert hα_notMem, Finset.prod_pair hμν]
      simp [hμα, hνα, hμν, Ne.symm hμα, Ne.symm hνα, Ne.symm hμν]

private theorem fourthMomentWeight_off_diag {d : ℕ} (α β μ : Fin d) (hαβ : α ≠ β) :
    fourthMomentWeight α β μ μ =
      4 * (if μ = α then (1 : ℝ) else 0) + 4 * (if μ = β then (1 : ℝ) else 0) + 2 := by
  by_cases hμα : μ = α
  · subst μ
    rw [fourthMomentWeight_eq_prod_subset α β α α {α, β}
      (by simp) (by simp) (by simp) (by simp), Finset.prod_pair hαβ]
    simp [hαβ, Ne.symm hαβ]
    norm_num
  · by_cases hμβ : μ = β
    · subst μ
      rw [fourthMomentWeight_eq_prod_subset α β β β {α, β}
        (by simp) (by simp) (by simp) (by simp), Finset.prod_pair hαβ]
      simp [hαβ, Ne.symm hαβ]
      norm_num
    · rw [fourthMomentWeight_eq_prod_subset α β μ μ (insert μ {α, β})
        (by simp) (by simp) (by simp) (by simp)]
      have hμ_notMem : μ ∉ ({α, β} : Finset (Fin d)) := by simp [hμα, hμβ]
      rw [Finset.prod_insert hμ_notMem, Finset.prod_pair hαβ]
      simp [hαβ, hμα, hμβ, Ne.symm hαβ, Ne.symm hμα, Ne.symm hμβ]

private theorem fourthMomentWeight_off_off_case_pair {d : ℕ} {α β : Fin d} (hαβ : α ≠ β) :
    fourthMomentWeight α β α β = 4 := by
  rw [fourthMomentWeight_eq_prod_subset α β α β {α, β} (by simp) (by simp) (by simp) (by simp),
    Finset.prod_pair hαβ]
  simp [hαβ, Ne.symm hαβ]
  norm_num

private theorem fourthMomentWeight_off_off_case_one {d : ℕ} {α β ν : Fin d}
    (hαβ : α ≠ β) (hαν : α ≠ ν) (hνβ : ν ≠ β) :
    fourthMomentWeight α β α ν = 2 := by
  rw [fourthMomentWeight_eq_prod_subset α β α ν (insert ν {α, β})
    (by simp) (by simp) (by simp) (by simp)]
  have hν_notMem : ν ∉ ({α, β} : Finset (Fin d)) := by simp [Ne.symm hαν, hνβ]
  rw [Finset.prod_insert hν_notMem, Finset.prod_pair hαβ]
  simp [hαβ, hαν, hνβ, Ne.symm hαβ, Ne.symm hαν, Ne.symm hνβ]

private theorem fourthMomentWeight_off_off {d : ℕ} (α β μ ν : Fin d)
    (hαβ : α ≠ β) (hμν : μ ≠ ν) :
    fourthMomentWeight α β μ ν =
      (if μ = α ∧ ν = β then (1 : ℝ) else 0) +
        (if μ = β ∧ ν = α then (1 : ℝ) else 0) +
        (if μ = α then (1 : ℝ) else 0) + (if ν = α then (1 : ℝ) else 0) +
        (if μ = β then (1 : ℝ) else 0) + (if ν = β then (1 : ℝ) else 0) + 1 := by
  by_cases hμα : μ = α
  · subst μ
    by_cases hνβ : ν = β
    · subst ν
      rw [fourthMomentWeight_off_off_case_pair hαβ]
      simp [hαβ, Ne.symm hαβ]
      norm_num
    · rw [fourthMomentWeight_off_off_case_one hαβ hμν hνβ]
      simp [hαβ, Ne.symm hμν, hνβ]
      norm_num
  · by_cases hμβ : μ = β
    · subst μ
      by_cases hνα : ν = α
      · subst ν
        rw [fourthMomentWeight_comm_right, fourthMomentWeight_off_off_case_pair hαβ]
        simp [hαβ, Ne.symm hαβ]
        norm_num
      · rw [fourthMomentWeight_comm_left,
          fourthMomentWeight_off_off_case_one (Ne.symm hαβ) hμν hνα]
        simp [Ne.symm hμν, hνα, Ne.symm hαβ]
        norm_num
    · by_cases hνα : ν = α
      · subst ν
        rw [fourthMomentWeight_comm_right,
          fourthMomentWeight_off_off_case_one hαβ (Ne.symm hμν) hμβ]
        simp [hαβ, hμν, hμβ]
        norm_num
      · by_cases hνβ : ν = β
        · subst ν
          rw [fourthMomentWeight_comm_left, fourthMomentWeight_comm_right,
            fourthMomentWeight_off_off_case_one (Ne.symm hαβ) (Ne.symm hμν) hμα]
          simp [hμν, hμα, Ne.symm hαβ]
          norm_num
        · rw [fourthMomentWeight_eq_prod_subset α β μ ν (insert α (insert β {μ, ν}))
            (by simp) (by simp) (by simp) (by simp)]
          have hβ_notMem : β ∉ ({μ, ν} : Finset (Fin d)) := by simp [Ne.symm hμβ, Ne.symm hνβ]
          have hα_notMem : α ∉ insert β ({μ, ν} : Finset (Fin d)) := by
            simp [hαβ, Ne.symm hμα, Ne.symm hνα]
          rw [Finset.prod_insert hα_notMem, Finset.prod_insert hβ_notMem, Finset.prod_pair hμν]
          simp [hαβ, hμν, hμα, hμβ, hνα, hνβ, Ne.symm hαβ, Ne.symm hμν,
            Ne.symm hμα, Ne.symm hμβ, Ne.symm hνα, Ne.symm hνβ]

private theorem sum_diag_offDiag {d : ℕ} (g : Fin d → Fin d → ℝ) :
    (∑ μ : Fin d, ∑ ν : Fin d, g μ ν) =
      (∑ μ : Fin d, g μ μ) + (∑ μ : Fin d, ∑ ν : Fin d, if μ ≠ ν then g μ ν else 0) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hrow : (∑ ν : Fin d, g μ ν) =
      (∑ ν : Fin d, if ν = μ then g μ ν else 0) + (∑ ν : Fin d, if μ ≠ ν then g μ ν else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases h : ν = μ
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hrow]
  simp

private theorem sum_sum_ite_left {d : ℕ} (α : Fin d) (g : Fin d → ℝ) :
    (∑ μ : Fin d, ∑ ν : Fin d, if μ = α then g ν else 0) = ∑ ν : Fin d, g ν := by
  have h : ∀ μ : Fin d, (∑ ν : Fin d, if μ = α then g ν else 0) = if μ = α then ∑ ν, g ν else 0 :=
    fun μ ↦ by by_cases hμ : μ = α <;> simp [hμ]
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem sum_sum_ite_right {d : ℕ} (α : Fin d) (g : Fin d → ℝ) :
    (∑ μ : Fin d, ∑ ν : Fin d, if ν = α then g μ else 0) = ∑ μ : Fin d, g μ := by
  rw [Finset.sum_comm]
  exact sum_sum_ite_left α g

private theorem factorial_add_three_eq {d : ℕ} (hd : 1 ≤ d) :
    (Nat.factorial (d + 3) : ℝ) =
      (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3) * (Nat.factorial (d - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h1 : m + 1 + 3 = m + 4 := by omega
  rw [h1, Nat.add_sub_cancel, Nat.factorial_succ (m + 3), Nat.factorial_succ (m + 2),
    Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  push_cast
  ring

private theorem ite_eq_left_mul {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (δ μ ν : Fin d) (hμν : μ ≠ ν) (c : ℝ) :
    (if μ = δ then (if ν ≠ δ then c * X δ ν else 0) else 0) =
      c * (if μ = δ then (1 : ℝ) else 0) * X μ ν := by
  by_cases h : μ = δ
  · subst μ; simp [Ne.symm hμν]
  · simp [h]

private theorem ite_eq_right_mul {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.IsSymm) (δ μ ν : Fin d) (hμν : μ ≠ ν) (c : ℝ) :
    (if ν = δ then (if μ ≠ δ then c * X δ μ else 0) else 0) =
      c * (if ν = δ then (1 : ℝ) else 0) * X μ ν := by
  by_cases h : ν = δ
  · subst ν; simp [hμν, hX.apply]
  · simp [h]

private theorem sum_fourthMomentWeight_diag {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.IsSymm) (α : Fin d) :
    (∑ μ : Fin d, ∑ ν : Fin d, fourthMomentWeight α α μ ν * X μ ν) =
      20 * X α α + 4 * (∑ μ : Fin d, X μ μ) +
        8 * (∑ γ : Fin d, if γ ≠ α then X α γ else 0) +
        2 * (∑ μ : Fin d, ∑ ν : Fin d, if μ ≠ ν then X μ ν else 0) := by
  rw [sum_diag_offDiag]
  have hdiag : (∑ μ : Fin d, fourthMomentWeight α α μ μ * X μ μ) =
      20 * X α α + 4 * (∑ μ : Fin d, X μ μ) := by
    have hterm : ∀ μ : Fin d, fourthMomentWeight α α μ μ * X μ μ =
        (if μ = α then 20 * X μ μ else 0) + 4 * X μ μ := by
      intro μ
      rw [fourthMomentWeight_diag_diag]
      by_cases h : μ = α <;> simp [h, add_mul]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
  have hoff : (∑ μ : Fin d, ∑ ν : Fin d, if μ ≠ ν then fourthMomentWeight α α μ ν * X μ ν else 0) =
      8 * (∑ γ : Fin d, if γ ≠ α then X α γ else 0) +
        2 * (∑ μ : Fin d, ∑ ν : Fin d, if μ ≠ ν then X μ ν else 0) := by
    have hterm : ∀ μ ν : Fin d,
        (if μ ≠ ν then fourthMomentWeight α α μ ν * X μ ν else 0) =
          (if μ = α then (if ν ≠ α then 4 * X α ν else 0) else 0) +
            (if ν = α then (if μ ≠ α then 4 * X α μ else 0) else 0) +
            (if μ ≠ ν then 2 * X μ ν else 0) := by
      intro μ ν
      by_cases hμν : μ = ν
      · subst ν
        by_cases hμα : μ = α <;> simp [hμα]
      · simp only [ne_eq, hμν, not_false_eq_true, ↓reduceIte]
        rw [fourthMomentWeight_diag_off α μ ν hμν,
          ite_eq_left_mul α μ ν hμν 4, ite_eq_right_mul hX α μ ν hμν 4]
        ring
    simp_rw [hterm, Finset.sum_add_distrib,
      sum_sum_ite_left α (fun γ ↦ if γ ≠ α then 4 * X α γ else 0),
      sum_sum_ite_right α (fun γ ↦ if γ ≠ α then 4 * X α γ else 0)]
    have hmul4 : (∑ γ : Fin d, if γ ≠ α then 4 * X α γ else 0) =
        4 * (∑ γ : Fin d, if γ ≠ α then X α γ else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      split_ifs <;> ring
    have hmul2 : (∑ μ : Fin d, ∑ ν : Fin d, if μ ≠ ν then 2 * X μ ν else 0) =
        2 * (∑ μ : Fin d, ∑ ν : Fin d, if μ ≠ ν then X μ ν else 0) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      split_ifs <;> ring
    rw [hmul4, hmul2]
    ring
  rw [hdiag, hoff]
  ring

private theorem sum_fourthMomentWeight_off {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.IsSymm) {α β : Fin d} (hαβ : α ≠ β) :
    (∑ μ : Fin d, ∑ ν : Fin d, fourthMomentWeight α β μ ν * X μ ν) =
      4 * (X α α + X β β) + 2 * (∑ μ : Fin d, X μ μ) + 2 * X α β +
        2 * (∑ γ : Fin d, if γ ≠ α then X α γ else 0) +
        2 * (∑ γ : Fin d, if γ ≠ β then X β γ else 0) +
        (∑ μ : Fin d, ∑ ν : Fin d, if μ ≠ ν then X μ ν else 0) := by
  rw [sum_diag_offDiag]
  have hdiag : (∑ μ : Fin d, fourthMomentWeight α β μ μ * X μ μ) =
      4 * (X α α + X β β) + 2 * (∑ μ : Fin d, X μ μ) := by
    have hterm : ∀ μ : Fin d, fourthMomentWeight α β μ μ * X μ μ =
        (if μ = α then 4 * X μ μ else 0) + (if μ = β then 4 * X μ μ else 0) + 2 * X μ μ := by
      intro μ
      rw [fourthMomentWeight_off_diag α β μ hαβ]
      by_cases h1 : μ = α <;> by_cases h2 : μ = β <;> simp [h1, h2, add_mul]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    ring
  have hoff : (∑ μ : Fin d, ∑ ν : Fin d, if μ ≠ ν then fourthMomentWeight α β μ ν * X μ ν else 0) =
      2 * X α β +
        2 * (∑ γ : Fin d, if γ ≠ α then X α γ else 0) +
        2 * (∑ γ : Fin d, if γ ≠ β then X β γ else 0) +
        (∑ μ : Fin d, ∑ ν : Fin d, if μ ≠ ν then X μ ν else 0) := by
    have hterm : ∀ μ ν : Fin d,
        (if μ ≠ ν then fourthMomentWeight α β μ ν * X μ ν else 0) =
          (if μ = α ∧ ν = β then X μ ν else 0) +
            (if μ = β ∧ ν = α then X μ ν else 0) +
            (if μ = α then (if ν ≠ α then 1 * X α ν else 0) else 0) +
            (if ν = α then (if μ ≠ α then 1 * X α μ else 0) else 0) +
            (if μ = β then (if ν ≠ β then 1 * X β ν else 0) else 0) +
            (if ν = β then (if μ ≠ β then 1 * X β μ else 0) else 0) +
            (if μ ≠ ν then X μ ν else 0) := by
      intro μ ν
      by_cases hμν : μ = ν
      · subst ν
        by_cases hμα : μ = α <;> by_cases hμβ : μ = β <;> simp [hμα, hμβ, hαβ, Ne.symm hαβ]
      · simp only [ne_eq, hμν, not_false_eq_true, ↓reduceIte]
        rw [fourthMomentWeight_off_off α β μ ν hαβ hμν,
          ite_eq_left_mul α μ ν hμν 1, ite_eq_right_mul hX α μ ν hμν 1,
          ite_eq_left_mul β μ ν hμν 1, ite_eq_right_mul hX β μ ν hμν 1]
        have hp1 : (if μ = α ∧ ν = β then X μ ν else 0) =
            (if μ = α ∧ ν = β then (1 : ℝ) else 0) * X μ ν := by split_ifs <;> simp
        have hp2 : (if μ = β ∧ ν = α then X μ ν else 0) =
            (if μ = β ∧ ν = α then (1 : ℝ) else 0) * X μ ν := by split_ifs <;> simp
        rw [hp1, hp2]
        ring
    simp_rw [hterm, Finset.sum_add_distrib,
      sum_sum_ite_left α (fun γ ↦ if γ ≠ α then 1 * X α γ else 0),
      sum_sum_ite_right α (fun γ ↦ if γ ≠ α then 1 * X α γ else 0),
      sum_sum_ite_left β (fun γ ↦ if γ ≠ β then 1 * X β γ else 0),
      sum_sum_ite_right β (fun γ ↦ if γ ≠ β then 1 * X β γ else 0)]
    have hpair1 : (∑ μ : Fin d, ∑ ν : Fin d, if μ = α ∧ ν = β then X μ ν else 0) = X α β := by
      have h1 : ∀ μ : Fin d, (∑ ν : Fin d, if μ = α ∧ ν = β then X μ ν else 0) =
          if μ = α then X α β else 0 := fun μ ↦ by
        by_cases h : μ = α
        · subst μ; simp
        · simp [h]
      simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hpair2 : (∑ μ : Fin d, ∑ ν : Fin d, if μ = β ∧ ν = α then X μ ν else 0) = X α β := by
      have h2 : ∀ μ : Fin d, (∑ ν : Fin d, if μ = β ∧ ν = α then X μ ν else 0) =
          if μ = β then X β α else 0 := fun μ ↦ by
        by_cases h : μ = β
        · subst μ; simp
        · simp [h]
      simp_rw [h2, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hX.apply α β]
    simp only [one_mul]
    rw [hpair1, hpair2]
    ring
  rw [hdiag, hoff]
  ring

private theorem sum_erase_diag {d : ℕ} (α : Fin d) (f : Fin d → ℝ) :
    (∑ β : Fin d, if β ≠ α then f β else 0) = (∑ β : Fin d, f β) - f α := by
  have hsplit : (∑ β : Fin d, if β ≠ α then f β else 0) + f α = ∑ β : Fin d, f β := by
    have hsingle : (∑ β : Fin d, if β = α then f β else 0) = f α := by simp
    rw [← hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases h : β = α
    · simp [h]
    · simp [h]
  linarith

private theorem sum_offDiag_const {d : ℕ} (f : Fin d → ℝ) :
    (∑ α : Fin d, ∑ β : Fin d, if α ≠ β then f α else 0) = ((d : ℝ) - 1) * ∑ α : Fin d, f α := by
  have hrow : ∀ α : Fin d, (∑ β : Fin d, if α ≠ β then f α else 0) = ((d : ℝ) - 1) * f α := by
    intro α
    have hswap : (∑ β : Fin d, if α ≠ β then f α else 0) =
        ∑ β : Fin d, if β ≠ α then f α else 0 := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      by_cases h : β = α
      · simp [h]
      · simp [h, Ne.symm h]
    have h := sum_erase_diag α (fun _ : Fin d ↦ f α)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [hswap]
    linarith
  simp_rw [hrow, ← Finset.mul_sum]

private theorem sum_offDiag_const_right {d : ℕ} (f : Fin d → ℝ) :
    (∑ α : Fin d, ∑ β : Fin d, if α ≠ β then f β else 0) = ((d : ℝ) - 1) * ∑ β : Fin d, f β := by
  rw [Finset.sum_comm]
  have hswap : (∑ β : Fin d, ∑ α : Fin d, if α ≠ β then f β else 0) =
      ∑ β : Fin d, ∑ α : Fin d, if β ≠ α then f β else 0 := by
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    by_cases h : α = β
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hswap, sum_offDiag_const f]

private theorem fourthMomentWeight_sum_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {X : Matrix (Fin d) (Fin d) ℝ} (h0 : simplexFourthMomentOp d X = 0) (α β : Fin d) :
    (∑ μ : Fin d, ∑ ν : Fin d, fourthMomentWeight α β μ ν * X μ ν) = 0 := by
  have hfac_ne : (Nat.factorial (d - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hαβ : simplexFourthMomentOp d X α β = 0 := by rw [h0]; rfl
  simp only [simplexFourthMomentOp_apply, simplexFourthMomentEntry,
    factorial_add_three_eq hd] at hαβ
  change (∑ μ : Fin d, ∑ ν : Fin d,
      ((Nat.factorial (d - 1) : ℝ) * fourthMomentWeight α β μ ν) /
        ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3) *
          (Nat.factorial (d - 1) : ℝ)) * X μ ν) = 0 at hαβ
  have hrewrite : (∑ μ : Fin d, ∑ ν : Fin d,
      ((Nat.factorial (d - 1) : ℝ) * fourthMomentWeight α β μ ν) /
        ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3) *
          (Nat.factorial (d - 1) : ℝ)) * X μ ν) =
      ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3))⁻¹ *
        (∑ μ : Fin d, ∑ ν : Fin d, fourthMomentWeight α β μ ν * X μ ν) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    dsimp only [fourthMomentWeight]
    field_simp
  rw [hrewrite, mul_eq_zero] at hαβ
  rcases hαβ with hinv | hsum
  · exfalso
    have hpos : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3) := by
      positivity
    exact (inv_pos.mpr hpos).ne' hinv
  · exact hsum

private theorem sum_diag_and_offDiag_eq_zero_of_fourthMoment_zero {d : ℕ} (hd : 2 ≤ d)
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.IsSymm)
    (h0 : simplexFourthMomentOp d X = 0) :
    (∑ μ : Fin d, X μ μ) = 0 ∧ (∑ μ : Fin d, ∑ ν : Fin d, if μ ≠ ν then X μ ν else 0) = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hweight_zero := fourthMomentWeight_sum_eq_zero hd1 h0
  let S₁ : ℝ := ∑ μ : Fin d, X μ μ
  let S₂ : ℝ := ∑ μ : Fin d, ∑ ν : Fin d, if μ ≠ ν then X μ ν else 0
  let R : Fin d → ℝ := fun α ↦ ∑ γ : Fin d, if γ ≠ α then X α γ else 0
  have hsum_R : (∑ α : Fin d, R α) = S₂ := by
    dsimp only [R, S₂]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases h : γ = α
    · simp [h]
    · simp [h, Ne.symm h]
  have hsys1 : 2 * ((d : ℝ) + 5) * S₁ + ((d : ℝ) + 4) * S₂ = 0 := by
    have hsum : (∑ α : Fin d, (20 * X α α + 4 * S₁ + 8 * R α + 2 * S₂)) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by
        have h := hweight_zero α α
        rwa [sum_fourthMomentWeight_diag hX α] at h
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_R] at hsum
    change 20 * S₁ + 4 * ((d : ℝ) * S₁) + 8 * S₂ + 2 * ((d : ℝ) * S₂) = 0 at hsum
    linear_combination (1 / 2 : ℝ) * hsum
  have hsys2 : 2 * ((d : ℝ) + 4) * ((d : ℝ) - 1) * S₁ +
      ((d : ℝ) ^ 2 + 3 * (d : ℝ) - 2) * S₂ = 0 := by
    have hsum : (∑ α : Fin d, ∑ β : Fin d,
        if α ≠ β then
          4 * (X α α + X β β) + 2 * S₁ + 2 * X α β + 2 * R α + 2 * R β + S₂
        else 0) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ by
        split_ifs with h
        · have hw := hweight_zero α β
          rwa [sum_fourthMomentWeight_off hX h] at hw
        · rfl
    have hsplit : (∑ α : Fin d, ∑ β : Fin d,
        if α ≠ β then
          4 * (X α α + X β β) + 2 * S₁ + 2 * X α β + 2 * R α + 2 * R β + S₂
        else 0) =
        4 * (∑ α : Fin d, ∑ β : Fin d, if α ≠ β then X α α else 0) +
          4 * (∑ α : Fin d, ∑ β : Fin d, if α ≠ β then X β β else 0) +
          2 * S₁ * (∑ α : Fin d, ∑ β : Fin d, if α ≠ β then (1 : ℝ) else 0) +
          2 * (∑ α : Fin d, ∑ β : Fin d, if α ≠ β then X α β else 0) +
          2 * (∑ α : Fin d, ∑ β : Fin d, if α ≠ β then R α else 0) +
          2 * (∑ α : Fin d, ∑ β : Fin d, if α ≠ β then R β else 0) +
          S₂ * (∑ α : Fin d, ∑ β : Fin d, if α ≠ β then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit] at hsum
    have h1 := sum_offDiag_const (fun α : Fin d ↦ X α α)
    have h2 := sum_offDiag_const_right (fun β : Fin d ↦ X β β)
    have h3 : (∑ α : Fin d, ∑ β : Fin d, if α ≠ β then (1 : ℝ) else 0) =
        ((d : ℝ) - 1) * (d : ℝ) := by
      simpa using sum_offDiag_const (fun _ : Fin d ↦ (1 : ℝ))
    have h4 := sum_offDiag_const R
    have h5 := sum_offDiag_const_right R
    rw [h1, h2, h3, h4, h5, hsum_R] at hsum
    change 4 * (((d : ℝ) - 1) * S₁) + 4 * (((d : ℝ) - 1) * S₁) +
      2 * S₁ * (((d : ℝ) - 1) * (d : ℝ)) + 2 * S₂ +
      2 * (((d : ℝ) - 1) * S₂) + 2 * (((d : ℝ) - 1) * S₂) +
      S₂ * (((d : ℝ) - 1) * (d : ℝ)) = 0 at hsum
    linear_combination hsum
  have hdet_pos : (0 : ℝ) < 2 * ((d : ℝ) + 2) * ((d : ℝ) + 3) := by positivity
  refine ⟨?_, ?_⟩
  · have hmul : (2 * ((d : ℝ) + 2) * ((d : ℝ) + 3)) * S₁ = 0 := by
      linear_combination ((d : ℝ) ^ 2 + 3 * (d : ℝ) - 2) * hsys1 - ((d : ℝ) + 4) * hsys2
    exact (mul_eq_zero.mp hmul).resolve_left hdet_pos.ne'
  · have hmul : (2 * ((d : ℝ) + 2) * ((d : ℝ) + 3)) * S₂ = 0 := by
      linear_combination 2 * ((d : ℝ) + 5) * hsys2 - 2 * ((d : ℝ) + 4) * ((d : ℝ) - 1) * hsys1
    exact (mul_eq_zero.mp hmul).resolve_left hdet_pos.ne'

/-- On symmetric `d × d` real matrices (`2 ≤ d`), the simplex fourth-moment operator has
trivial kernel. -/
theorem simplexFourthMomentOp_injective_on_symm {d : ℕ} (hd : 2 ≤ d)
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.IsSymm)
    (h0 : simplexFourthMomentOp d X = 0) : X = 0 := by
  have hd1 : 1 ≤ d := by omega
  have hweight_zero := fourthMomentWeight_sum_eq_zero hd1 h0
  obtain ⟨hS₁_raw, hS₂_raw⟩ := sum_diag_and_offDiag_eq_zero_of_fourthMoment_zero hd hX h0
  let S₁ : ℝ := ∑ μ : Fin d, X μ μ
  let S₂ : ℝ := ∑ μ : Fin d, ∑ ν : Fin d, if μ ≠ ν then X μ ν else 0
  let R : Fin d → ℝ := fun α ↦ ∑ γ : Fin d, if γ ≠ α then X α γ else 0
  have hS₁ : S₁ = 0 := hS₁_raw
  have hS₂ : S₂ = 0 := hS₂_raw
  have hR_eq : ∀ α : Fin d, 2 * R α = -5 * X α α := by
    intro α
    have h := hweight_zero α α
    rw [sum_fourthMomentWeight_diag hX α] at h
    change 20 * X α α + 4 * S₁ + 8 * R α + 2 * S₂ = 0 at h
    rw [hS₁, hS₂] at h
    linarith
  have hoff_simp : ∀ {α β : Fin d}, α ≠ β → 2 * X α β = X α α + X β β := by
    intro α β hαβ
    have h := hweight_zero α β
    rw [sum_fourthMomentWeight_off hX hαβ] at h
    change 4 * (X α α + X β β) + 2 * S₁ + 2 * X α β + 2 * R α + 2 * R β + S₂ = 0 at h
    rw [hS₁, hS₂] at h
    have hRα := hR_eq α
    have hRβ := hR_eq β
    linarith
  have hdiag_zero : ∀ α : Fin d, X α α = 0 := by
    intro α
    have hsum : (∑ β : Fin d, if β ≠ α then 2 * X α β else 0) =
        ∑ β : Fin d, if β ≠ α then (X α α + X β β) else 0 := by
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      split_ifs with h
      · exact hoff_simp (Ne.symm h)
      · rfl
    have hlhs : (∑ β : Fin d, if β ≠ α then 2 * X α β else 0) = 2 * R α := by
      dsimp only [R]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      split_ifs <;> ring
    have hrhs : (∑ β : Fin d, if β ≠ α then (X α α + X β β) else 0) = ((d : ℝ) - 2) * X α α := by
      have hadd : (∑ β : Fin d, if β ≠ α then (X α α + X β β) else 0) =
          (∑ β : Fin d, if β ≠ α then X α α else 0) +
            (∑ β : Fin d, if β ≠ α then X β β else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs <;> ring
      rw [hadd, sum_erase_diag α (fun _ : Fin d ↦ X α α), sum_erase_diag α (fun β : Fin d ↦ X β β)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change (d : ℝ) * X α α - X α α + (S₁ - X α α) = ((d : ℝ) - 2) * X α α
      rw [hS₁]
      ring
    rw [hlhs, hrhs, hR_eq α] at hsum
    have hd3 : (d : ℝ) + 3 ≠ 0 := by positivity
    have hmul : ((d : ℝ) + 3) * X α α = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hd3
  ext α β
  rw [Matrix.zero_apply]
  by_cases h : α = β
  · subst h
    exact hdiag_zero α
  · have h2 := hoff_simp h
    rw [hdiag_zero α, hdiag_zero β] at h2
    linarith

/-- **Appendix D symmetry reduction**: evaluating
`simplexFourthMomentOp d` on a matrix `X` that equals `A₁` on the diagonal and `A₂` off the
diagonal yields `(4(d+5) A₁ + 2(d-1)(d+4) A₂) / (d(d+1)(d+2)(d+3))` on the diagonal (`α = β`)
and `(2(d+4) A₁ + (d² + 3d - 2) A₂) / (d(d+1)(d+2)(d+3))` off the diagonal (`α ≠ β`). -/
theorem simplexFourthMomentOp_const_off_diag {d : ℕ} (hd : 1 ≤ d) (A₁ A₂ : ℝ) :
    let X : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun μ ν ↦ if μ = ν then A₁ else A₂
    (∀ α : Fin d, simplexFourthMomentOp d X α α =
      (4 * ((d : ℝ) + 5) * A₁ + 2 * ((d : ℝ) - 1) * ((d : ℝ) + 4) * A₂) /
        ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3))) ∧
    (∀ ⦃α β : Fin d⦄, α ≠ β → simplexFourthMomentOp d X α β =
      (2 * ((d : ℝ) + 4) * A₁ + ((d : ℝ) ^ 2 + 3 * (d : ℝ) - 2) * A₂) /
        ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3))) := by
  intro X
  have hX : X.IsSymm := Matrix.IsSymm.ext fun μ ν ↦ by simp [X, eq_comm]
  have hdiag_sum : (∑ μ : Fin d, X μ μ) = (d : ℝ) * A₁ := by
    simp [X, Finset.sum_const, nsmul_eq_mul]
  have hoff_row : ∀ α : Fin d, (∑ γ : Fin d, if γ ≠ α then X α γ else 0) = ((d : ℝ) - 1) * A₂ := by
    intro α
    have hcongr : ∀ γ ∈ Finset.univ,
        (if γ ≠ α then X α γ else 0) = (if γ ≠ α then A₂ else 0) := fun γ _ ↦ by
      by_cases h : γ = α
      · simp [X, h]
      · simp [X, h, Ne.symm h]
    rw [Finset.sum_congr rfl hcongr, sum_erase_diag α (fun _ : Fin d ↦ A₂)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hoff_tot : (∑ μ : Fin d, ∑ ν : Fin d, if μ ≠ ν then X μ ν else 0) =
      ((d : ℝ) - 1) * (d : ℝ) * A₂ := by
    have hcongr : ∀ μ ν : Fin d, (if μ ≠ ν then X μ ν else 0) = (if μ ≠ ν then A₂ else 0) := by
      intro μ ν
      by_cases h : μ = ν <;> simp [X, h]
    simp_rw [hcongr, sum_offDiag_const (fun _ : Fin d ↦ A₂), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hfactor : ∀ α β : Fin d, simplexFourthMomentOp d X α β =
      (∑ μ : Fin d, ∑ ν : Fin d, fourthMomentWeight α β μ ν * X μ ν) /
        ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3)) := by
    intro α β
    rw [simplexFourthMomentOp_apply]
    have hfac_ne : (Nat.factorial (d - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden_ne : (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3) ≠ 0 := by
      have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
      positivity
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [simplexFourthMomentEntry, factorial_add_three_eq hd]
    change ((Nat.factorial (d - 1) : ℝ) * fourthMomentWeight α β μ ν) /
        ((d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) + 2) * ((d : ℝ) + 3) *
          (Nat.factorial (d - 1) : ℝ)) * X μ ν = _
    field_simp
  refine ⟨fun α ↦ ?_, fun α β hαβ ↦ ?_⟩
  · rw [hfactor α α, sum_fourthMomentWeight_diag hX α, hdiag_sum, hoff_row α, hoff_tot]
    have hXα : X α α = A₁ := by simp [X]
    rw [hXα]
    congr 1
    ring
  · rw [hfactor α β, sum_fourthMomentWeight_off hX hαβ, hdiag_sum, hoff_row α, hoff_row β,
      hoff_tot]
    have hXα : X α α = A₁ := by simp [X]
    have hXβ : X β β = A₁ := by simp [X]
    have hXαβ : X α β = A₂ := by simp [X, hαβ]
    rw [hXα, hXβ, hXαβ]
    congr 1
    ring

/-- Counterexample to the printed Appendix D Eq. (D5) at `d = 2`: `(A₁, A₂) = (-4/15, 1)`
satisfies the printed equation `A₁ + ((d - 1)(d + 2) / (3(d + 3))) A₂ = 0`, yet fails the true
diagonal fourth-moment equation `simplexFourthMomentOp 2 X 0 0 = 0` because the true ratio
`(d - 1)(d + 4) / (2(d + 5))` equals `3/7 ≠ 4/15`. -/
theorem printed_eqD5_coeff_ne_true_dim_two :
    let d : ℕ := 2
    let A₁ : ℝ := -(4 / 15 : ℝ)
    let A₂ : ℝ := 1
    let X : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun μ ν ↦ if μ = ν then A₁ else A₂
    (A₁ + (((d : ℝ) - 1) * ((d : ℝ) + 2)) / (3 * ((d : ℝ) + 3)) * A₂ = 0) ∧
      (((((d : ℝ) - 1) * ((d : ℝ) + 2)) / (3 * ((d : ℝ) + 3)) : ℝ) ≠
        (((d : ℝ) - 1) * ((d : ℝ) + 4)) / (2 * ((d : ℝ) + 5))) ∧
      simplexFourthMomentOp d X 0 0 ≠ 0 := by
  dsimp only
  have hdiag := (simplexFourthMomentOp_const_off_diag (d := 2) (by omega)
    (-(4 / 15 : ℝ)) 1).1 0
  norm_num at hdiag ⊢
  exact hdiag.symm ▸ (by norm_num)

private def symmMatrixSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {X | X.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' hX hY := hX.add hY
  smul_mem' c _ hX := hX.smul c

private def symmMatrixLinearEquiv (d : ℕ) :
    symmMatrixSubmodule d ≃ₗ[ℝ] (Sym2 (Fin d) → ℝ) where
  toFun X := Sym2.lift ⟨fun i j ↦ X.1 i j, fun i j ↦ X.2.apply j i⟩
  invFun g := ⟨Matrix.of fun i j ↦ g s(i, j),
    Matrix.IsSymm.ext fun i j ↦ by simp [Sym2.eq_swap]⟩
  map_add' X Y := by
    funext z
    induction z using Sym2.ind
    rfl
  map_smul' c X := by
    funext z
    induction z using Sym2.ind
    rfl
  left_inv X := Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
  right_inv g := by
    funext z
    induction z using Sym2.ind
    rfl

/-- For `2 ≤ d`, the range of the simplex fourth-moment operator has dimension
`Nat.choose (d + 1) 2`. -/
theorem finrank_range_simplexFourthMomentOp (d : ℕ) (hd : 2 ≤ d) :
    Module.finrank ℝ (LinearMap.range (simplexFourthMomentOp d)) = Nat.choose (d + 1) 2 := by
  let T : symmMatrixSubmodule d →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (simplexFourthMomentOp d).domRestrict (symmMatrixSubmodule d)
  have hrange : LinearMap.range T = LinearMap.range (simplexFourthMomentOp d) := by
    apply le_antisymm
    · rintro _ ⟨⟨X, _⟩, rfl⟩
      exact ⟨X, rfl⟩
    · rintro _ ⟨X, rfl⟩
      refine ⟨⟨(1 / 2 : ℝ) • (X + Xᵀ), (Matrix.isSymm_add_transpose_self X).smul (1 / 2 : ℝ)⟩, ?_⟩
      simp only [T, LinearMap.domRestrict_apply, map_smul, map_add,
        simplexFourthMomentOp_transpose]
      rw [← two_smul ℝ (simplexFourthMomentOp d X), smul_smul]
      norm_num
  have hinj : Function.Injective T := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ hXY
    have hdiff : simplexFourthMomentOp d (X - Y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr hXY
    have hsub : X - Y = 0 :=
      simplexFourthMomentOp_injective_on_symm hd (hX.sub hY) hdiff
    exact Subtype.ext (sub_eq_zero.mp hsub)
  rw [← hrange, ← (LinearEquiv.ofInjective T hinj).finrank_eq,
    (symmMatrixLinearEquiv d).finrank_eq, Module.finrank_pi, Sym2.card, Fintype.card_fin]

/-- For `2 ≤ d`, the rank of the simplex fourth-moment operator strictly exceeds `d`. -/
theorem lt_finrank_range_simplexFourthMomentOp (d : ℕ) (hd : 2 ≤ d) :
    d < Module.finrank ℝ (LinearMap.range (simplexFourthMomentOp d)) := by
  rw [finrank_range_simplexFourthMomentOp d hd, Nat.choose_two_right, Nat.add_sub_cancel]
  have hmul : (d + 1) * 2 ≤ (d + 1) * d := Nat.mul_le_mul_left (d + 1) hd
  have hdiv : d + 1 ≤ (d + 1) * d / 2 := by
    simpa [Nat.mul_div_cancel _ (by norm_num : 0 < 2)] using Nat.div_le_div_right (c := 2) hmul
  omega

/-! ### Empirical Fourth-Moment Operator and Nonexistence of `d`-Point Simplex 4-Designs -/

/-- The empirical fourth-moment operator on `d × d` real matrices associated with a finite
point configuration `p : ι → Fin d → ℝ` indexed by `s : Finset ι`. -/
noncomputable def empiricalFourthMomentOp {d : ℕ} {ι : Type*} (s : Finset ι) (p : ι → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun X := (1 / (s.card : ℝ)) • ∑ i ∈ s,
    (∑ μ : Fin d, ∑ ν : Fin d, p i μ * p i ν * X μ ν) •
      (Matrix.of (fun α β ↦ p i α * p i β) : Matrix (Fin d) (Fin d) ℝ)
  map_add' X Y := by
    ext α β
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  map_smul' c X := by
    ext α β
    simp only [RingHom.id_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦
      Finset.sum_congr rfl fun ν _ ↦ ?_
    ring

theorem empiricalFourthMomentOp_def {d : ℕ} {ι : Type*} (s : Finset ι) (p : ι → Fin d → ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    empiricalFourthMomentOp s p X = (1 / (s.card : ℝ)) • ∑ i ∈ s,
      (∑ μ, ∑ ν, p i μ * p i ν * X μ ν) • Matrix.of fun α β ↦ p i α * p i β := by
  rfl

@[simp, grind =]
theorem empiricalFourthMomentOp_apply {d : ℕ} {ι : Type*} (s : Finset ι) (p : ι → Fin d → ℝ)
    (X : Matrix (Fin d) (Fin d) ℝ) (α β : Fin d) :
    empiricalFourthMomentOp s p X α β =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, (∑ μ, ∑ ν, p i μ * p i ν * X μ ν) * (p i α * p i β) := by
  simp [empiricalFourthMomentOp, Matrix.sum_apply]

/-- The range of the empirical fourth-moment operator for `s.card` points has dimension at most
`s.card`. -/
theorem finrank_range_empiricalFourthMomentOp_le {d : ℕ} {ι : Type*}
    (s : Finset ι) (p : ι → Fin d → ℝ) :
    Module.finrank ℝ (LinearMap.range (empiricalFourthMomentOp s p)) ≤ s.card := by
  classical
  let A : ι → Matrix (Fin d) (Fin d) ℝ := fun i ↦ Matrix.of fun α β ↦ p i α * p i β
  have hle : LinearMap.range (empiricalFourthMomentOp s p) ≤
      Submodule.span ℝ (s.image A : Set (Matrix (Fin d) (Fin d) ℝ)) := by
    rintro _ ⟨X, rfl⟩
    rw [empiricalFourthMomentOp_def, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    rw [smul_smul]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem A hi)))
  exact (Submodule.finrank_mono hle).trans
    ((finrank_span_finset_le_card (s.image A)).trans Finset.card_image_le)

/-- For `2 ≤ d`, no configuration of at most `d` points can have empirical fourth-moment operator
equal to the simplex fourth-moment operator. -/
theorem not_exists_empiricalFourthMoment_eq_of_card_le {d : ℕ} {ι : Type*}
    (s : Finset ι) (p : ι → Fin d → ℝ) (hd : 2 ≤ d) (hs : s.card ≤ d) :
    empiricalFourthMomentOp s p ≠ simplexFourthMomentOp d := by
  intro heq
  have hlt := lt_finrank_range_simplexFourthMomentOp d hd
  rw [← heq] at hlt
  exact not_le_of_gt hlt ((finrank_range_empiricalFourthMomentOp_le s p).trans hs)

/-- If the empirical fourth moments of a finite point configuration `p` on `s` equal the simplex
fourth-moment entries, then `empiricalFourthMomentOp s p = simplexFourthMomentOp d`. -/
theorem empiricalFourthMomentOp_eq_of_fourth_moment_eq {d : ℕ} {ι : Type*}
    (s : Finset ι) (p : ι → Fin d → ℝ)
    (h4 : ∀ α β μ ν : Fin d,
      (1 / (s.card : ℝ)) * ∑ i ∈ s, p i α * p i β * p i μ * p i ν =
        simplexFourthMomentEntry d α β μ ν) :
    empiricalFourthMomentOp s p = simplexFourthMomentOp d := by
  ext X α β
  rw [empiricalFourthMomentOp_apply, simplexFourthMomentOp_apply, ← one_div]
  simp_rw [← h4 α β]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For `2 ≤ d`, no configuration of at most `d` points can match all degree-4 simplex moments. -/
theorem not_forall_fourth_moment_eq_of_card_le {d : ℕ} {ι : Type*}
    (s : Finset ι) (p : ι → Fin d → ℝ) (hd : 2 ≤ d) (hs : s.card ≤ d) :
    ¬ ∀ α β μ ν : Fin d,
      (1 / (s.card : ℝ)) * ∑ i ∈ s, p i α * p i β * p i μ * p i ν =
        simplexFourthMomentEntry d α β μ ν :=
  fun h4 ↦ not_exists_empiricalFourthMoment_eq_of_card_le s p hd hs
    (empiricalFourthMomentOp_eq_of_fourth_moment_eq s p h4)

end Papers.arxiv_2404_18847
