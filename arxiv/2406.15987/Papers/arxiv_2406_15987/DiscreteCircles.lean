module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Francis C. Motta, Kevin McGoff, Breschine
Cummins, and Steven B. Haase, "Generalized Measures of Population Synchrony", arXiv:2406.15987
(v1), https://arxiv.org/abs/2406.15987v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2406_15987.Defs
public import Papers.arxiv_2406_15987.Examples
public import Papers.arxiv_2406_15987.FiniteLP

import Mathlib.Data.Fin.VecNotation
import Papers.arxiv_2406_15987.Properties

/-!
# Generalized Measures of Population Synchrony: Discrete Circles

Formalization of Section 4 Examples 4–5 and Appendix E of
Francis C. Motta, Kevin McGoff, Breschine Cummins, and Steven B. Haase, *Generalized Measures of
Population Synchrony* (`arXiv:2406.15987v1`).

## Main declarations

- `Papers.arxiv_2406_15987.DiscreteCircleSet`, `Papers.arxiv_2406_15987.discreteCircleEquiv`,
  `Papers.arxiv_2406_15987.dist_discreteCircleSet`, and
  `Papers.arxiv_2406_15987.discreteCircleUniform`: the `p`-point uniform discrete circle
  $S_p^1 \subset S^1$ embedded via `ZMod.toAddCircle`, its arc-length metric, and its uniform
  probability measure.
- `Papers.arxiv_2406_15987.one_dotProduct_rowCirculant_mulVec` and
  `Papers.arxiv_2406_15987.exists_lt_of_sum_eq_mul_of_exists_ne`: circulant column-sum and
  pigeonhole lemmas.
- `Papers.arxiv_2406_15987.frechetVariance_discreteCircleSet_le`,
  `Papers.arxiv_2406_15987.syncNormConst_discreteCircleSet_sq_eq_sum`, and
  `Papers.arxiv_2406_15987.syncNormConst_discreteCircleSet_sq_closed`: maximality of the
  uniform distribution on $S_p^1$ and exact closed form for $\nu_{(S_p^1, d_p)}^2$
  (Proposition 6).
- `Papers.arxiv_2406_15987.quantizeToDiscreteCircle` and
  `Papers.arxiv_2406_15987.abs_populationSynchrony_sub_discreteCircle_lt`: measurable
  nearest-grid quantization and strict approximation bound
  $|F_{(S^1, d)}(\pi) - F_{(S_p^1, d_p)}(g_* \pi)| < 3\sqrt{3}/p$.
- `Papers.arxiv_2406_15987.circulant_four_nonunique_maximizer` and
  `Papers.arxiv_2406_15987.eq_uniform_of_isUnit_rowCirculant`: non-uniqueness for a singular
  $4 \times 4$ circulant cost matrix and uniqueness when `Matrix.rowCirculant a` is invertible
  (Appendix E Remark).
- `Papers.arxiv_2406_15987.GeneralDiscreteCircleSet`,
  `Papers.arxiv_2406_15987.dist_generalDiscreteCircle_eq`, and the 3-state non-uniform
  counterexample `generalCircleThreePartition` with `Var(π_unif) = 13/192`,
  `Var(π_star) = ν^2 = 81/1024`, and `F(π_unif) = 1 - 4 * Real.sqrt 39 / 27`
  (Example 5).

## Source correspondence

- Example 4 (`\label{exp:discrete_circle_uniform}`,
  Proposition 6 `\label{prop:finite_cyclic_var_max}`): `DiscreteCircleSet`,
  `discreteCircleEquiv`, `dist_discreteCircleSet`, `discreteCircleUniform`,
  `frechetVariance_discreteCircleSet_le`, `syncNormConst_discreteCircleSet_sq_eq_sum`,
  `syncNormConst_discreteCircleSet_sq_closed`, `quantizeToDiscreteCircle`,
  `abs_populationSynchrony_sub_discreteCircle_lt`.
- Appendix E (`\label{app:finite_cyclic_var_max}`, Remark): `one_dotProduct_rowCirculant_mulVec`,
  `sum_rowCirculant_mulVec_of_sum_eq_one`, `exists_lt_of_sum_eq_mul_of_exists_ne`,
  `frechetVariance_discreteCircleSet_le`, `circulant_four_nonunique_maximizer`,
  `eq_uniform_of_isUnit_rowCirculant`.
- Example 5:
  `GeneralDiscreteCircleSet`, `dist_generalDiscreteCircle_eq`,
  `frechetVariance_generalCircleThree_unif`, `frechetVariance_generalCircleThree_star`,
  `frechetVariance_generalCircleThree_le`, `syncNormConst_generalCircleThree_sq`,
  `populationSynchrony_generalCircleThree_unif`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2406_15987

section DiscreteUniformCircle

/-- The `p`-point uniform discrete circle `S_p^1 ⊂ UnitAddCircle` given by the images of
`i / p` for `i : Fin p` (and equal to `Set.range (ZMod.toAddCircle : ZMod p → UnitAddCircle)`
when `[NeZero p]`). -/
def DiscreteCircleSet (p : ℕ) : Set UnitAddCircle :=
  Set.range (fun i : Fin p ↦ (((i : ℕ) : ℝ) / (p : ℝ) : UnitAddCircle))

/-- Definitional unfolding of `DiscreteCircleSet`. -/
theorem discreteCircleSet_def (p : ℕ) :
    DiscreteCircleSet p =
      Set.range (fun i : Fin p ↦ (((i : ℕ) : ℝ) / (p : ℝ) : UnitAddCircle)) := by
  rfl

/-- Every `DiscreteCircleSet p` is finite. -/
theorem finite_discreteCircleSet (p : ℕ) : (DiscreteCircleSet p).Finite := by
  rw [discreteCircleSet_def]
  exact Set.finite_range _

/-- Every `DiscreteCircleSet p` is compact as a subset of `UnitAddCircle`. -/
theorem isCompact_discreteCircleSet (p : ℕ) : IsCompact (DiscreteCircleSet p) :=
  (finite_discreteCircleSet p).isCompact

/-- When `[NeZero p]`, `DiscreteCircleSet p` equals `Set.range (ZMod.toAddCircle)`. -/
theorem discreteCircleSet_eq_range_toAddCircle (p : ℕ) [NeZero p] :
    DiscreteCircleSet p = Set.range (ZMod.toAddCircle : ZMod p → UnitAddCircle) := by
  rw [discreteCircleSet_def]
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(i : ZMod p), ZMod.toAddCircle_natCast (N := p) (i : ℕ)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨z.val, ZMod.val_lt z⟩, (ZMod.toAddCircle_apply z).symm⟩

private lemma discreteCirclePoint_injective (p : ℕ) :
    Function.Injective (fun i : Fin p ↦ (((i : ℕ) : ℝ) / (p : ℝ) : UnitAddCircle)) := by
  intro i j hij
  cases p with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hp : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hi : ((i : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      ⟨by positivity, by rw [zero_add, div_lt_one hp]; exact Nat.cast_lt.mpr i.isLt⟩
    have hj : ((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      ⟨by positivity, by rw [zero_add, div_lt_one hp]; exact Nat.cast_lt.mpr j.isLt⟩
    have heq : ((i : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = ((j : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) :=
      (AddCircle.coe_eq_coe_iff_of_mem_Ico hi hj).1 hij
    rw [div_left_inj₀ hp.ne', Nat.cast_inj] at heq
    exact Fin.ext heq

/-- Canonical equivalence `Fin p ≃ DiscreteCircleSet p`. -/
def discreteCircleEquivFin (p : ℕ) : Fin p ≃ DiscreteCircleSet p :=
  Equiv.ofInjective _ (discreteCirclePoint_injective p)

/-- Underlying `UnitAddCircle` point of `discreteCircleEquivFin p i`. -/
@[simp, grind =]
theorem coe_discreteCircleEquivFin (p : ℕ) (i : Fin p) :
    (discreteCircleEquivFin p i : UnitAddCircle) = (((i : ℕ) : ℝ) / (p : ℝ) : UnitAddCircle) := by
  rfl

/-- Canonical equivalence `ZMod p ≃ DiscreteCircleSet p` when `[NeZero p]`. -/
def discreteCircleEquiv (p : ℕ) [NeZero p] : ZMod p ≃ DiscreteCircleSet p where
  toFun z := discreteCircleEquivFin p ⟨z.val, ZMod.val_lt z⟩
  invFun x := (((discreteCircleEquivFin p).symm x : Fin p) : ZMod p)
  left_inv z := by
    simp only [Equiv.symm_apply_apply]
    exact ZMod.natCast_zmod_val z
  right_inv x := by
    set k := (discreteCircleEquivFin p).symm x
    have hk : (((k : ℕ) : ZMod p)).val = (k : ℕ) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
    have hfin : (⟨(((k : ℕ) : ZMod p)).val, ZMod.val_lt _⟩ : Fin p) = k := Fin.ext hk
    change discreteCircleEquivFin p ⟨(((k : ℕ) : ZMod p)).val, ZMod.val_lt _⟩ = x
    rw [hfin]
    exact (discreteCircleEquivFin p).apply_symm_apply x

/-- Underlying `UnitAddCircle` point of `discreteCircleEquiv p z` is `ZMod.toAddCircle z`. -/
@[simp, grind =]
theorem coe_discreteCircleEquiv (p : ℕ) [NeZero p] (z : ZMod p) :
    (discreteCircleEquiv p z : UnitAddCircle) = ZMod.toAddCircle z := by
  change (discreteCircleEquivFin p ⟨z.val, ZMod.val_lt z⟩ : UnitAddCircle) = _
  rw [coe_discreteCircleEquivFin, ZMod.toAddCircle_apply]

/-- Compatibility between `discreteCircleEquiv` and `discreteCircleEquivFin`. -/
@[simp]
theorem discreteCircleEquiv_natCast_fin (p : ℕ) [NeZero p] (i : Fin p) :
    discreteCircleEquiv p ((i : ℕ) : ZMod p) = discreteCircleEquivFin p i := by
  ext
  rw [coe_discreteCircleEquiv, coe_discreteCircleEquivFin, ZMod.toAddCircle_natCast]

/-- Distance between states `i, j : ZMod p` on `DiscreteCircleSet p`
(`min (|i.val - j.val| / p) (1 - |i.val - j.val| / p)`). -/
theorem dist_discreteCircleSet {p : ℕ} [NeZero p] (i j : ZMod p) :
    dist (discreteCircleEquiv p i) (discreteCircleEquiv p j) =
      min (|(i.val : ℝ) - j.val| / p) (1 - |(i.val : ℝ) - j.val| / p) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hi : (i.val : ℝ) / p ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one hp]; exact Nat.cast_lt.mpr (ZMod.val_lt i)⟩
  have hj : (j.val : ℝ) / p ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one hp]; exact Nat.cast_lt.mpr (ZMod.val_lt j)⟩
  rw [Subtype.dist_eq, coe_discreteCircleEquiv, coe_discreteCircleEquiv,
    ZMod.toAddCircle_apply, ZMod.toAddCircle_apply, dist_unitAddCircle_coe hi hj,
    ← sub_div, abs_div, abs_of_pos hp]

/-- Distance between states `i, j : Fin p` on `DiscreteCircleSet p`. -/
theorem dist_discreteCircleSet_fin {p : ℕ} [NeZero p] (i j : Fin p) :
    dist (discreteCircleEquivFin p i) (discreteCircleEquivFin p j) =
      min (|((i : ℕ) : ℝ) - (j : ℕ)| / p) (1 - |((i : ℕ) : ℝ) - (j : ℕ)| / p) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hi : ((i : ℕ) : ℝ) / p ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one hp]; exact Nat.cast_lt.mpr i.isLt⟩
  have hj : ((j : ℕ) : ℝ) / p ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one hp]; exact Nat.cast_lt.mpr j.isLt⟩
  rw [Subtype.dist_eq, coe_discreteCircleEquivFin, coe_discreteCircleEquivFin,
    dist_unitAddCircle_coe hi hj, ← sub_div, abs_div, abs_of_pos hp]

private lemma coe_add_one_unitAddCircle (x : ℝ) :
    ((x + 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- Circulant difference formula for the distance on `DiscreteCircleSet p`. -/
theorem dist_discreteCircleSet_fin_sub {p : ℕ} [NeZero p] (i j : Fin p) :
    dist (discreteCircleEquivFin p i) (discreteCircleEquivFin p j) =
      min ((((j - i : Fin p) : ℕ) : ℝ) / p) (1 - (((j - i : Fin p) : ℕ) : ℝ) / p) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hdiff :
      (((((j - i : Fin p) : ℕ) : ℝ) / (p : ℝ)) : UnitAddCircle) =
        ((((j : ℕ) : ℝ) / (p : ℝ)) : UnitAddCircle) -
          ((((i : ℕ) : ℝ) / (p : ℝ)) : UnitAddCircle) := by
    rcases le_or_gt i j with hij | hij
    · have hval : ((j - i : Fin p) : ℕ) = (j : ℕ) - (i : ℕ) := Fin.coe_sub_iff_le.mpr hij
      rw [hval, Nat.cast_sub (Fin.le_iff_val_le_val.mp hij), sub_div, AddCircle.coe_sub]
    · have hval : ((j - i : Fin p) : ℕ) = p + (j : ℕ) - (i : ℕ) :=
        Fin.coe_sub_iff_lt.mpr hij
      have hle : (i : ℕ) ≤ p + (j : ℕ) := le_trans i.isLt.le (Nat.le_add_right p _)
      have hreal : ((p + (j : ℕ) - (i : ℕ) : ℕ) : ℝ) / (p : ℝ) =
          ((j : ℕ) : ℝ) / (p : ℝ) - ((i : ℕ) : ℝ) / (p : ℝ) + 1 := by
        rw [Nat.cast_sub hle, Nat.cast_add]
        field_simp [hp.ne']
        ring
      rw [hval, hreal, coe_add_one_unitAddCircle, AddCircle.coe_sub]
  have hk : (((j - i : Fin p) : ℕ) : ℝ) / p ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one hp]; exact Nat.cast_lt.mpr (j - i).isLt⟩
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hnorm0 :
      ‖(((((j - i : Fin p) : ℕ) : ℝ) / (p : ℝ)) : UnitAddCircle)‖ =
        dist (((((j - i : Fin p) : ℕ) : ℝ) / (p : ℝ)) : UnitAddCircle)
          ((0 : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_zero, dist_zero_right]
  rw [dist_comm, Subtype.dist_eq, coe_discreteCircleEquivFin, coe_discreteCircleEquivFin,
    dist_eq_norm, ← hdiff, hnorm0, dist_unitAddCircle_coe hk h0]
  simp only [sub_zero, abs_of_nonneg hk.1]

/-- The squared-distance matrix of `DiscreteCircleSet p` along `(discreteCircleEquivFin p).symm`
is the row-circulant matrix generated by `min (k / p) (1 - k / p) ^ 2`. -/
theorem sqDistMatrixFin_discreteCircleSet (p : ℕ) [NeZero p] :
    sqDistMatrixFin (DiscreteCircleSet p) (discreteCircleEquivFin p).symm =
      Matrix.rowCirculant (fun k : Fin p ↦
        (min (((k : ℕ) : ℝ) / p) (1 - ((k : ℕ) : ℝ) / p)) ^ 2) := by
  ext i j
  rw [sqDistMatrixFin_apply, Equiv.symm_symm, Matrix.rowCirculant_apply,
    dist_discreteCircleSet_fin_sub]

/-- Uniform PMF on `ZMod p` for `[NeZero p]`. -/
def discreteCircleUniformPMF (p : ℕ) [NeZero p] : PMF (ZMod p) :=
  PMF.ofFintype (fun _ : ZMod p ↦ ((p : ℝ≥0∞))⁻¹) (by
    have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
    have hptop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      ENNReal.mul_inv_cancel hp0 hptop])

/-- Value of `discreteCircleUniformPMF p` at every point `z : ZMod p`. -/
@[simp]
theorem discreteCircleUniformPMF_apply (p : ℕ) [NeZero p] (z : ZMod p) :
    discreteCircleUniformPMF p z = ((p : ℝ≥0∞))⁻¹ := by
  rfl

/-- Uniform probability measure on `DiscreteCircleSet p` pushed forward from
`discreteCircleUniformPMF p` along `discreteCircleEquiv p`. -/
def discreteCircleUniform (p : ℕ) [NeZero p] : ProbabilityMeasure (DiscreteCircleSet p) :=
  ⟨((discreteCircleUniformPMF p).map (discreteCircleEquiv p)).toMeasure,
    PMF.toMeasure.isProbabilityMeasure _⟩

/-- Definitional unfolding of `discreteCircleUniform`. -/
theorem discreteCircleUniform_def (p : ℕ) [NeZero p] :
    (discreteCircleUniform p : Measure (DiscreteCircleSet p)) =
      ((discreteCircleUniformPMF p).map (discreteCircleEquiv p)).toMeasure := by
  rfl

/-- Every point of `DiscreteCircleSet p` has mass `(p : ℝ≥0∞)⁻¹` under
`discreteCircleUniform p`. -/
@[simp]
theorem discreteCircleUniform_singleton (p : ℕ) [NeZero p] (x : DiscreteCircleSet p) :
    (discreteCircleUniform p : Measure (DiscreteCircleSet p)) {x} = ((p : ℝ≥0∞))⁻¹ := by
  rw [discreteCircleUniform_def, PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x)]
  classical
  rw [PMF.map_apply]
  rw [tsum_eq_single ((discreteCircleEquiv p).symm x)]
  · simp
  · intro z hz
    have hne : x ≠ discreteCircleEquiv p z := fun h ↦
      hz ((discreteCircleEquiv p).symm_apply_eq.mpr h).symm
    simp [hne]

/-- The probability vector of `discreteCircleUniform p` along `(discreteCircleEquivFin p).symm`
is the constant vector `fun _ ↦ 1 / p`. -/
@[simp]
theorem probVecOfMeasure_discreteCircleUniform (p : ℕ) [NeZero p] :
    probVecOfMeasure (discreteCircleEquivFin p).symm (discreteCircleUniform p) =
      fun _ : Fin p ↦ 1 / (p : ℝ) := by
  ext i
  rw [probVecOfMeasure_apply, Equiv.symm_symm, measureReal_def,
    discreteCircleUniform_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

end DiscreteUniformCircle

section AppendixECirculant

/-- **Lemma E.1**: for any `p × p` row-circulant matrix
`C = Matrix.rowCirculant a` over a commutative semiring `R` and any vector `v : Fin p → R`,
`1 ⬝ᵥ (C *ᵥ v) = (∑ j, a j) * (1 ⬝ᵥ v)`. -/
theorem one_dotProduct_rowCirculant_mulVec {R : Type*} [CommSemiring R] {p : ℕ}
    (a v : Fin p → R) :
    (fun _ : Fin p ↦ (1 : R)) ⬝ᵥ (Matrix.rowCirculant a *ᵥ v) =
      (∑ j : Fin p, a j) * ((fun _ : Fin p ↦ (1 : R)) ⬝ᵥ v) := by
  cases p with
  | zero => simp [dotProduct]
  | succ m =>
    simp only [dotProduct, one_mul, Matrix.mulVec, Matrix.rowCirculant_apply]
    rw [Finset.sum_comm]
    calc ∑ j : Fin (m + 1), ∑ i : Fin (m + 1), a (j - i) * v j
        = ∑ j : Fin (m + 1), (∑ i : Fin (m + 1), a (j - i)) * v j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul]
      _ = ∑ j : Fin (m + 1), (∑ k : Fin (m + 1), a k) * v j := by
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * v j) ?_
          exact Fintype.sum_equiv (Equiv.subLeft j) (fun i ↦ a (j - i)) a fun _ ↦ rfl
      _ = (∑ k : Fin (m + 1), a k) * ∑ j : Fin (m + 1), v j := by rw [← Finset.mul_sum]

/-- Sum form of Lemma E.1. -/
theorem sum_rowCirculant_mulVec {R : Type*} [CommSemiring R] {p : ℕ} (a v : Fin p → R) :
    ∑ i : Fin p, (Matrix.rowCirculant a *ᵥ v) i =
      (∑ j : Fin p, a j) * ∑ i : Fin p, v i := by
  simpa [dotProduct] using one_dotProduct_rowCirculant_mulVec a v

/-- Specialization of Lemma E.1 to probability vectors
(`∑ i, v i = 1`). -/
theorem sum_rowCirculant_mulVec_of_sum_eq_one {R : Type*} [CommSemiring R] {p : ℕ}
    (a v : Fin p → R) (hv : ∑ i : Fin p, v i = 1) :
    ∑ i : Fin p, (Matrix.rowCirculant a *ᵥ v) i = ∑ j : Fin p, a j := by
  rw [sum_rowCirculant_mulVec, hv, mul_one]

/-- **Lemma E.2**: if `∑ i : Fin p, a i = (p : ℝ) * lam` and some
coordinate differs from `lam`, then some coordinate is strictly less than `lam`. -/
theorem exists_lt_of_sum_eq_mul_of_exists_ne {p : ℕ} {a : Fin p → ℝ} {lam : ℝ}
    (hsum : ∑ i : Fin p, a i = (p : ℝ) * lam) (hne : ∃ j : Fin p, a j ≠ lam) :
    ∃ k : Fin p, a k < lam := by
  by_contra hnot
  push Not at hnot
  rcases hne with ⟨j, hj⟩
  have hlt : lam < a j := lt_of_le_of_ne (hnot j) (Ne.symm hj)
  have hsum_lt : ∑ _i : Fin p, lam < ∑ i : Fin p, a i :=
    Finset.sum_lt_sum (fun i _ ↦ hnot i) ⟨j, Finset.mem_univ j, hlt⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
  linarith

private lemma rowCirculant_mulVec_uniform {p : ℕ} [NeZero p] (a : Fin p → ℝ) :
    Matrix.rowCirculant a *ᵥ (fun _ : Fin p ↦ 1 / (p : ℝ)) =
      fun _ : Fin p ↦ (∑ j : Fin p, a j) / (p : ℝ) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  calc ∑ j : Fin p, Matrix.rowCirculant a i j * (1 / (p : ℝ))
      = (∑ j : Fin p, a (j - i)) * (1 / (p : ℝ)) := by
        simp_rw [Matrix.rowCirculant_apply, Finset.sum_mul]
    _ = (∑ k : Fin p, a k) * (1 / (p : ℝ)) := by
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight i) (fun j ↦ a (j - i)) a fun _ ↦ rfl
    _ = (∑ j : Fin p, a j) / (p : ℝ) := by ring

/-- Exact Fréchet variance of `discreteCircleUniform p` as the average squared distance from
`0`. -/
theorem frechetVariance_discreteCircleUniform (p : ℕ) [NeZero p] :
    frechetVariance (discreteCircleUniform p : Measure (DiscreteCircleSet p)) =
      (1 / (p : ℝ)) * ∑ i ∈ Finset.range p, (min ((i : ℝ) / p) (1 - (i : ℝ) / p)) ^ 2 := by
  let e := (discreteCircleEquivFin p).symm
  rw [frechetVariance_eq_iInf_sqDistMatrixFin_mulVec e (discreteCircleUniform p),
    probVecOfMeasure_discreteCircleUniform, sqDistMatrixFin_discreteCircleSet,
    rowCirculant_mulVec_uniform]
  simp only [ciInf_const]
  rw [div_eq_inv_mul, one_div, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    (min ((i : ℝ) / p) (1 - (i : ℝ) / p)) ^ 2) p]

/-- **Proposition 6**: on `DiscreteCircleSet p`, every
probability measure `π` satisfies
`frechetVariance π ≤ frechetVariance (discreteCircleUniform p)`. -/
theorem frechetVariance_discreteCircleSet_le {p : ℕ} [NeZero p]
    (π : ProbabilityMeasure (DiscreteCircleSet p)) :
    frechetVariance (π : Measure (DiscreteCircleSet p)) ≤
      frechetVariance (discreteCircleUniform p : Measure (DiscreteCircleSet p)) := by
  let e := (discreteCircleEquivFin p).symm
  let c : Fin p → ℝ := fun k ↦ (min (((k : ℕ) : ℝ) / p) (1 - ((k : ℕ) : ℝ) / p)) ^ 2
  let v := probVecOfMeasure e π
  let Csum := ∑ k : Fin p, c k
  have hsum_v : ∑ i : Fin p, v i = 1 := sum_probVecOfMeasure e π
  have hsum_Cv : ∑ i : Fin p, (Matrix.rowCirculant c *ᵥ v) i = (p : ℝ) * (Csum / (p : ℝ)) := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
    rw [sum_rowCirculant_mulVec_of_sum_eq_one c v hsum_v]
    change Csum = (p : ℝ) * (Csum / (p : ℝ))
    field_simp [hp]
  have hunif :
      frechetVariance (discreteCircleUniform p : Measure (DiscreteCircleSet p)) =
        Csum / (p : ℝ) := by
    rw [frechetVariance_discreteCircleUniform, one_div, ← div_eq_inv_mul]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
      (min ((i : ℝ) / p) (1 - (i : ℝ) / p)) ^ 2) p).symm
  rw [frechetVariance_eq_iInf_sqDistMatrixFin_mulVec e π,
    sqDistMatrixFin_discreteCircleSet, hunif]
  change ⨅ i : Fin p, (Matrix.rowCirculant c *ᵥ v) i ≤ Csum / (p : ℝ)
  by_cases hconst : ∃ j : Fin p, (Matrix.rowCirculant c *ᵥ v) j ≠ Csum / (p : ℝ)
  · obtain ⟨k, hk⟩ := exists_lt_of_sum_eq_mul_of_exists_ne hsum_Cv hconst
    exact (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) k).trans hk.le
  · push Not at hconst
    simp_rw [hconst]
    exact ciInf_const.le

/-- Exact sum formula for `syncNormConst (DiscreteCircleSet p) ^ 2`. -/
theorem syncNormConst_discreteCircleSet_sq_eq_sum (p : ℕ) [NeZero p] :
    syncNormConst (DiscreteCircleSet p) ^ 2 =
      (1 / (p : ℝ)) * ∑ i ∈ Finset.range p, (min ((i : ℝ) / p) (1 - (i : ℝ) / p)) ^ 2 := by
  have : CompactSpace (DiscreteCircleSet p) :=
    isCompact_iff_compactSpace.mp (isCompact_discreteCircleSet p)
  have : Nonempty (DiscreteCircleSet p) := ⟨discreteCircleEquiv p 0⟩
  have : Nonempty (ProbabilityMeasure (DiscreteCircleSet p)) := ⟨discreteCircleUniform p⟩
  rw [syncNormConst_sq_eq_iSup_frechetVariance, ← frechetVariance_discreteCircleUniform]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun π ↦ frechetVariance_discreteCircleSet_le π
  · exact le_ciSup ⟨frechetVariance (discreteCircleUniform p : Measure (DiscreteCircleSet p)),
      Set.forall_mem_range.2 fun π ↦ frechetVariance_discreteCircleSet_le π⟩
      (discreteCircleUniform p)

private lemma six_mul_sum_range_sq (k : ℕ) :
    6 * ∑ i ∈ Finset.range k, (i : ℝ) ^ 2 = (k : ℝ) * ((k : ℝ) - 1) * (2 * (k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_Ico_one_eq_sum_range {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    ∑ j ∈ Finset.Ico 1 n, f j = ∑ j ∈ Finset.range n, f j := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn, hf0, zero_add]

private lemma sum_min_sq_even (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (2 * k),
        (min ((i : ℝ) / (2 * k : ℕ)) (1 - (i : ℝ) / (2 * k : ℕ))) ^ 2 =
      ((2 * (k : ℝ) ^ 2 + 1) * (k : ℝ)) / (12 * (k : ℝ) ^ 2) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  let f : ℕ → ℝ := fun i ↦ (min ((i : ℝ) / (2 * k : ℕ)) (1 - (i : ℝ) / (2 * k : ℕ))) ^ 2
  have hf_le : ∀ i ≤ k, f i = (i : ℝ) ^ 2 / (4 * (k : ℝ) ^ 2) := fun i hi ↦ by
    have hir : (i : ℝ) ≤ k := Nat.cast_le.2 hi
    have hmin : (i : ℝ) / (2 * k : ℕ) ≤ 1 - (i : ℝ) / (2 * k : ℕ) := by
      push_cast
      rw [le_sub_iff_add_le, ← two_mul, mul_div_assoc', div_le_one (by positivity)]
      linarith
    simp only [f, min_eq_left hmin]
    push_cast
    field_simp [hkpos.ne']
    ring
  have hf_sym : ∀ i ∈ Finset.Ico (k + 1) (2 * k), f i = f (2 * k - i) := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    have hid : ((2 * k - i : ℕ) : ℝ) / (2 * k : ℕ) = 1 - (i : ℝ) / (2 * k : ℕ) := by
      rw [Nat.cast_sub hi.2.le]
      push_cast
      field_simp [hkpos.ne']
    simp only [f, hid, sub_sub_cancel, min_comm]
  have hsplit1 : Finset.range (2 * k) = Finset.range (k + 1) ∪ Finset.Ico (k + 1) (2 * k) := by
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj1 : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (2 * k)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
  have hpart1 : ∑ i ∈ Finset.range (k + 1), f i =
      (∑ i ∈ Finset.range k, (i : ℝ) ^ 2 / (4 * (k : ℝ) ^ 2)) +
        (k : ℝ) ^ 2 / (4 * (k : ℝ) ^ 2) := by
    rw [Finset.sum_range_succ, hf_le k le_rfl]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ hf_le i (Finset.mem_range.1 hi).le
  have hpart2 : ∑ i ∈ Finset.Ico (k + 1) (2 * k), f i =
      ∑ i ∈ Finset.range k, (i : ℝ) ^ 2 / (4 * (k : ℝ) ^ 2) := by
    have hbij : ∑ i ∈ Finset.Ico (k + 1) (2 * k), f (2 * k - i) =
        ∑ j ∈ Finset.Ico 1 k, f j := by
      refine Finset.sum_bij (fun i _ ↦ 2 * k - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_Ico] at hi ⊢; omega
      · simp only [Finset.mem_Ico] at hi₁ hi₂; omega
      · simp only [Finset.mem_Ico] at hj; refine ⟨2 * k - j, ?_, by omega⟩
        simp only [Finset.mem_Ico]; omega
    rw [Finset.sum_congr rfl hf_sym, hbij, sum_Ico_one_eq_sum_range hk f (by simp [f])]
    exact Finset.sum_congr rfl fun j hj ↦ hf_le j (Finset.mem_range.1 hj).le
  change ∑ i ∈ Finset.range (2 * k), f i = _
  rw [hsplit1, Finset.sum_union hdisj1, hpart1, hpart2, ← Finset.sum_div]
  have hsumsq := six_mul_sum_range_sq k
  field_simp [hkpos.ne']
  linarith

private lemma sum_min_sq_odd (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k + 1),
        (min ((i : ℝ) / (2 * k + 1 : ℕ)) (1 - (i : ℝ) / (2 * k + 1 : ℕ))) ^ 2 =
      ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) / (3 * (2 * (k : ℝ) + 1) ^ 2) := by
  have hppos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  let f : ℕ → ℝ := fun i ↦
    (min ((i : ℝ) / (2 * k + 1 : ℕ)) (1 - (i : ℝ) / (2 * k + 1 : ℕ))) ^ 2
  have hf_le : ∀ i ≤ k, f i = (i : ℝ) ^ 2 / (2 * (k : ℝ) + 1) ^ 2 := fun i hi ↦ by
    have hir : (i : ℝ) ≤ k := Nat.cast_le.2 hi
    have hmin : (i : ℝ) / (2 * k + 1 : ℕ) ≤ 1 - (i : ℝ) / (2 * k + 1 : ℕ) := by
      push_cast
      rw [le_sub_iff_add_le, ← two_mul, mul_div_assoc', div_le_one (by positivity)]
      linarith
    simp only [f, min_eq_left hmin]
    push_cast
    rw [div_pow]
  have hf_sym : ∀ i ∈ Finset.Ico (k + 1) (2 * k + 1), f i = f (2 * k + 1 - i) := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    have hid : ((2 * k + 1 - i : ℕ) : ℝ) / (2 * k + 1 : ℕ) =
        1 - (i : ℝ) / (2 * k + 1 : ℕ) := by
      rw [Nat.cast_sub hi.2.le]
      push_cast
      field_simp [hppos.ne']
    simp only [f, hid, sub_sub_cancel, min_comm]
  have hsplit : Finset.range (2 * k + 1) =
      Finset.range (k + 1) ∪ Finset.Ico (k + 1) (2 * k + 1) := by
    ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (2 * k + 1)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
  have hpart1 : ∑ i ∈ Finset.range (k + 1), f i =
      ∑ i ∈ Finset.range (k + 1), (i : ℝ) ^ 2 / (2 * (k : ℝ) + 1) ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ hf_le i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hpart2 : ∑ i ∈ Finset.Ico (k + 1) (2 * k + 1), f i =
      ∑ i ∈ Finset.range (k + 1), (i : ℝ) ^ 2 / (2 * (k : ℝ) + 1) ^ 2 := by
    have hbij : ∑ i ∈ Finset.Ico (k + 1) (2 * k + 1), f (2 * k + 1 - i) =
        ∑ j ∈ Finset.Ico 1 (k + 1), f j := by
      refine Finset.sum_bij (fun i _ ↦ 2 * k + 1 - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
        (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_Ico] at hi ⊢; omega
      · simp only [Finset.mem_Ico] at hi₁ hi₂; omega
      · simp only [Finset.mem_Ico] at hj; refine ⟨2 * k + 1 - j, ?_, by omega⟩
        simp only [Finset.mem_Ico]; omega
    rw [Finset.sum_congr rfl hf_sym, hbij,
      sum_Ico_one_eq_sum_range (Nat.succ_pos k) f (by simp [f])]
    exact hpart1
  change ∑ i ∈ Finset.range (2 * k + 1), f i = _
  rw [hsplit, Finset.sum_union hdisj, hpart1, hpart2, ← Finset.sum_div]
  have hsumsq := six_mul_sum_range_sq (k + 1)
  push_cast at hsumsq
  field_simp [hppos.ne']
  linarith

/-- Even-`p` closed form: for `p = 2 * k` (`k ≥ 1`), `syncNormConst ^ 2 = 1/12 + 1/(6 * p^2)`. -/
theorem syncNormConst_discreteCircleSet_sq_even {k : ℕ} (hk : 1 ≤ k) :
    syncNormConst (DiscreteCircleSet (2 * k)) ^ 2 =
      1 / 12 + 1 / (6 * ((2 * k : ℕ) : ℝ) ^ 2) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [syncNormConst_discreteCircleSet_sq_eq_sum, sum_min_sq_even k hk]
  push_cast
  field_simp [hkpos.ne']
  ring

/-- Odd-`p` closed form: for `p = 2 * k + 1`, `syncNormConst ^ 2 = 1/12 - 1/(12 * p^2)`. -/
theorem syncNormConst_discreteCircleSet_sq_odd (k : ℕ) :
    syncNormConst (DiscreteCircleSet (2 * k + 1)) ^ 2 =
      1 / 12 - 1 / (12 * ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
  have : NeZero (2 * k + 1) := ⟨Nat.succ_ne_zero _⟩
  have hppos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  rw [syncNormConst_discreteCircleSet_sq_eq_sum, sum_min_sq_odd k]
  push_cast
  field_simp [hppos.ne']
  ring

/-- Closed-form normalization constant for `DiscreteCircleSet p`:
$$\nu_{(S_p^1, d_p)}^2 =
\frac{6\lceil p/2\rceil^2 - 6p\lceil p/2\rceil - 6\lceil p/2\rceil + 2p^2 + 3p + 1}{6p^2}.$$ -/
theorem syncNormConst_discreteCircleSet_sq_closed (p : ℕ) [NeZero p] :
    syncNormConst (DiscreteCircleSet p) ^ 2 =
      (6 * (Nat.ceil ((p : ℝ) / 2) : ℝ) ^ 2 - 6 * (p : ℝ) * (Nat.ceil ((p : ℝ) / 2) : ℝ) -
        6 * (Nat.ceil ((p : ℝ) / 2) : ℝ) + 2 * (p : ℝ) ^ 2 + 3 * (p : ℝ) + 1) /
        (6 * (p : ℝ) ^ 2) := by
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by
      have hp0 : 2 * k ≠ 0 := NeZero.ne (2 * k)
      omega
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hceil : Nat.ceil (((2 * k : ℕ) : ℝ) / 2) = k := by
      have hdiv : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
      rw [hdiv, Nat.ceil_natCast]
    rw [syncNormConst_discreteCircleSet_sq_even hk, hceil]
    push_cast
    field_simp [hkpos.ne']
    ring
  · have hppos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    have hceil : Nat.ceil (((2 * k + 1 : ℕ) : ℝ) / 2) = k + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
      push_cast
      constructor <;> linarith
    rw [syncNormConst_discreteCircleSet_sq_odd k, hceil]
    push_cast
    field_simp [hppos.ne']
    ring

end AppendixECirculant

section QuantizationAndApproximation

/-- Measurable nearest-grid quantization `UnitAddCircle → DiscreteCircleSet p`. -/
def quantizeToDiscreteCircle (p : ℕ) [NeZero p] (x : UnitAddCircle) : DiscreteCircleSet p :=
  discreteCircleEquiv p
    ((Nat.floor ((p : ℝ) *
      ((AddCircle.measurableEquivIco (1 : ℝ) 0 x : Set.Ico (0 : ℝ) (0 + 1)) : ℝ) +
      1 / 2) : ℕ) : ZMod p)

/-- Definitional unfolding of `quantizeToDiscreteCircle`. -/
theorem quantizeToDiscreteCircle_def (p : ℕ) [NeZero p] (x : UnitAddCircle) :
    quantizeToDiscreteCircle p x =
      discreteCircleEquiv p
        ((Nat.floor ((p : ℝ) *
          ((AddCircle.measurableEquivIco (1 : ℝ) 0 x : Set.Ico (0 : ℝ) (0 + 1)) : ℝ) +
          1 / 2) : ℕ) : ZMod p) := by
  rfl

/-- `quantizeToDiscreteCircle p` is measurable. -/
theorem measurable_quantizeToDiscreteCircle (p : ℕ) [NeZero p] :
    Measurable (quantizeToDiscreteCircle p) := by
  have h1 : Measurable (fun n : ℕ ↦ discreteCircleEquiv p (n : ZMod p)) := measurable_from_top
  have hfloor : Measurable (Nat.floor : ℝ → ℕ) :=
    Monotone.measurable fun _ _ h ↦ Nat.floor_mono h
  have h2 : Measurable (fun t : ℝ ↦ Nat.floor ((p : ℝ) * t + 1 / 2)) :=
    hfloor.comp ((continuous_const.mul continuous_id).add continuous_const).measurable
  have h3 : Measurable (fun x : UnitAddCircle ↦
      ((AddCircle.measurableEquivIco (1 : ℝ) 0 x : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  exact h1.comp (h2.comp h3)

/-- Every point `x : UnitAddCircle` lies within `1 / (2 * p)` of its quantization
`quantizeToDiscreteCircle p x`. -/
theorem dist_quantizeToDiscreteCircle_le (p : ℕ) [NeZero p] (x : UnitAddCircle) :
    dist x (quantizeToDiscreteCircle p x : UnitAddCircle) ≤ 1 / (2 * (p : ℝ)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  let t : ℝ := ((AddCircle.measurableEquivIco (1 : ℝ) 0 x : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)
  have ht0 : 0 ≤ t := (AddCircle.measurableEquivIco (1 : ℝ) 0 x).2.1
  have htx : (t : UnitAddCircle) = x := by
    change ((AddCircle.equivIco (1 : ℝ) (0 : ℝ) x : Set.Ico (0 : ℝ) (0 + 1)) : UnitAddCircle) = x
    exact AddCircle.coe_equivIco
  let m : ℕ := Nat.floor ((p : ℝ) * t + 1 / 2)
  have hquant :
      (quantizeToDiscreteCircle p x : UnitAddCircle) = (((m : ℝ) / (p : ℝ)) : UnitAddCircle) := by
    dsimp [m, t]
    rw [quantizeToDiscreteCircle_def, coe_discreteCircleEquiv, ZMod.toAddCircle_natCast]
  have hnorm : dist x (quantizeToDiscreteCircle p x : UnitAddCircle) ≤ |t - (m : ℝ) / p| := by
    conv_lhs => arg 1; rw [← htx]
    rw [hquant, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
    simpa using round_le (t - (m : ℝ) / p) 0
  have hm_nonneg : 0 ≤ (p : ℝ) * t + 1 / 2 := by positivity
  have hm_lo : (m : ℝ) ≤ (p : ℝ) * t + 1 / 2 := Nat.floor_le hm_nonneg
  have hm_hi : (p : ℝ) * t + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have habs_pt : |(p : ℝ) * t - m| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have habs_t : |t - (m : ℝ) / p| ≤ 1 / (2 * (p : ℝ)) := by
    calc |t - (m : ℝ) / p|
        = |(p : ℝ) * t - m| / p := by
          rw [show t - (m : ℝ) / p = ((p : ℝ) * t - m) / p by field_simp [hp.ne'],
            abs_div, abs_of_pos hp]
      _ ≤ (1 / 2) / p := div_le_div_of_nonneg_right habs_pt hp.le
      _ = 1 / (2 * (p : ℝ)) := by ring
  exact hnorm.trans habs_t

/-- Strict bound `|ν_{S^1} - ν_{S_p^1}| < 1 / (2 * p)` for all `p ≥ 1`. -/
theorem abs_syncNormConst_sub_discreteCircle_lt (p : ℕ) [NeZero p] :
    |syncNormConst UnitAddCircle - syncNormConst (DiscreteCircleSet p)| < 1 / (2 * (p : ℝ)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (NeZero.pos p)
  have hsqrt3_gt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnu : syncNormConst UnitAddCircle = Real.sqrt 3 / 6 := syncNormConst_unitAddCircle
  have hnu_pos : 0 < syncNormConst UnitAddCircle := by rw [hnu]; positivity
  have hnu_sq : syncNormConst UnitAddCircle ^ 2 = 1 / 12 := syncNormConst_unitAddCircle_sq
  have hkey : 1 / (2 * Real.sqrt 3 * (p : ℝ) ^ 2) < 1 / (2 * (p : ℝ)) := by
    refine div_lt_div_of_pos_left zero_lt_one (by positivity) ?_
    nlinarith [sq_nonneg ((p : ℝ) - 1)]
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by
      have hp0 : 2 * k ≠ 0 := NeZero.ne (2 * k)
      omega
    have hnu_p_sq : syncNormConst (DiscreteCircleSet (2 * k)) ^ 2 =
        1 / 12 + 1 / (6 * ((2 * k : ℕ) : ℝ) ^ 2) :=
      syncNormConst_discreteCircleSet_sq_even hk
    have hnu_p_nn : 0 ≤ syncNormConst (DiscreteCircleSet (2 * k)) := syncNormConst_nonneg
    have hlt_sq : syncNormConst UnitAddCircle ^ 2 <
        syncNormConst (DiscreteCircleSet (2 * k)) ^ 2 := by
      rw [hnu_sq, hnu_p_sq]
      have : 0 < 1 / (6 * ((2 * k : ℕ) : ℝ) ^ 2) := by positivity
      linarith
    have hlt : syncNormConst UnitAddCircle < syncNormConst (DiscreteCircleSet (2 * k)) :=
      lt_of_pow_lt_pow_left₀ 2 hnu_p_nn hlt_sq
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)]
    have hsum_gt : Real.sqrt 3 / 3 <
        syncNormConst (DiscreteCircleSet (2 * k)) + syncNormConst UnitAddCircle := by
      have h2nu : 2 * syncNormConst UnitAddCircle = Real.sqrt 3 / 3 := by rw [hnu]; ring
      linarith
    have hdiff_eq : syncNormConst (DiscreteCircleSet (2 * k)) - syncNormConst UnitAddCircle =
        (1 / (6 * ((2 * k : ℕ) : ℝ) ^ 2)) /
          (syncNormConst (DiscreteCircleSet (2 * k)) + syncNormConst UnitAddCircle) := by
      have hden : syncNormConst (DiscreteCircleSet (2 * k)) + syncNormConst UnitAddCircle ≠ 0 :=
        by positivity
      have hsq_diff : syncNormConst (DiscreteCircleSet (2 * k)) ^ 2 -
          syncNormConst UnitAddCircle ^ 2 = 1 / (6 * ((2 * k : ℕ) : ℝ) ^ 2) := by
        rw [hnu_p_sq, hnu_sq]; ring
      rw [eq_div_iff hden, ← hsq_diff, sq_sub_sq, mul_comm]
    rw [hdiff_eq]
    have hlt1 : (1 / (6 * ((2 * k : ℕ) : ℝ) ^ 2)) /
        (syncNormConst (DiscreteCircleSet (2 * k)) + syncNormConst UnitAddCircle) <
        (1 / (6 * ((2 * k : ℕ) : ℝ) ^ 2)) / (Real.sqrt 3 / 3) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) hsum_gt
    have heq1 : (1 / (6 * ((2 * k : ℕ) : ℝ) ^ 2)) / (Real.sqrt 3 / 3) =
        1 / (2 * Real.sqrt 3 * ((2 * k : ℕ) : ℝ) ^ 2) := by
      have hs3 : Real.sqrt 3 ≠ 0 := by positivity
      have hk2 : ((2 * k : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hs3, hk2]
      ring
    exact hlt1.trans (heq1.symm ▸ hkey)
  · cases k with
    | zero =>
      have hsub : Subsingleton (DiscreteCircleSet (2 * 0 + 1)) := by
        refine ⟨fun a b ↦ ?_⟩
        obtain ⟨ia, ha⟩ := a.2
        obtain ⟨ib, hb⟩ := b.2
        have hia : ia = 0 := Fin.ext (by omega)
        have hib : ib = 0 := Fin.ext (by omega)
        exact Subtype.ext (ha.symm.trans (hia ▸ hib ▸ hb))
      rw [syncNormConst_eq_zero_of_subsingleton (M := DiscreteCircleSet (2 * 0 + 1)), sub_zero,
        abs_of_pos hnu_pos, hnu]
      norm_num
      linarith
    | succ m =>
      have hp2 : 2 ≤ 2 * (m + 1) + 1 := by omega
      have hnt : Nontrivial (DiscreteCircleSet (2 * (m + 1) + 1)) := by
        refine ⟨⟨discreteCircleEquivFin _ ⟨0, by omega⟩,
          discreteCircleEquivFin _ ⟨1, by omega⟩, fun h ↦ ?_⟩⟩
        have hinj := (discreteCircleEquivFin (2 * (m + 1) + 1)).injective h
        simp at hinj
      have : CompactSpace (DiscreteCircleSet (2 * (m + 1) + 1)) :=
        isCompact_iff_compactSpace.mp (isCompact_discreteCircleSet _)
      have hnu_p_pos : 0 < syncNormConst (DiscreteCircleSet (2 * (m + 1) + 1)) :=
        syncNormConst_pos_of_nontrivial
      have hnu_p_sq : syncNormConst (DiscreteCircleSet (2 * (m + 1) + 1)) ^ 2 =
          1 / 12 - 1 / (12 * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2) :=
        syncNormConst_discreteCircleSet_sq_odd (m + 1)
      have hlt_sq : syncNormConst (DiscreteCircleSet (2 * (m + 1) + 1)) ^ 2 <
          syncNormConst UnitAddCircle ^ 2 := by
        rw [hnu_sq, hnu_p_sq]
        have : 0 < 1 / (12 * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2) := by positivity
        linarith
      have hlt : syncNormConst (DiscreteCircleSet (2 * (m + 1) + 1)) <
          syncNormConst UnitAddCircle :=
        lt_of_pow_lt_pow_left₀ 2 hnu_pos.le hlt_sq
      rw [abs_of_pos (sub_pos.2 hlt)]
      have hsum_gt : Real.sqrt 3 / 6 <
          syncNormConst UnitAddCircle + syncNormConst (DiscreteCircleSet (2 * (m + 1) + 1)) := by
        rw [← hnu]
        linarith
      have hdiff_eq : syncNormConst UnitAddCircle -
          syncNormConst (DiscreteCircleSet (2 * (m + 1) + 1)) =
          (1 / (12 * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2)) /
            (syncNormConst UnitAddCircle +
              syncNormConst (DiscreteCircleSet (2 * (m + 1) + 1))) := by
        have hden : syncNormConst UnitAddCircle +
            syncNormConst (DiscreteCircleSet (2 * (m + 1) + 1)) ≠ 0 := by positivity
        have hsq_diff : syncNormConst UnitAddCircle ^ 2 -
            syncNormConst (DiscreteCircleSet (2 * (m + 1) + 1)) ^ 2 =
            1 / (12 * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2) := by
          rw [hnu_sq, hnu_p_sq]; ring
        rw [eq_div_iff hden, ← hsq_diff, sq_sub_sq, mul_comm]
      rw [hdiff_eq]
      have hlt1 : (1 / (12 * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2)) /
          (syncNormConst UnitAddCircle + syncNormConst (DiscreteCircleSet (2 * (m + 1) + 1))) <
          (1 / (12 * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2)) / (Real.sqrt 3 / 6) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) hsum_gt
      have heq1 : (1 / (12 * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2)) / (Real.sqrt 3 / 6) =
          1 / (2 * Real.sqrt 3 * ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2) := by
        have hs3 : Real.sqrt 3 ≠ 0 := by positivity
        have hk2 : ((2 * (m + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hs3, hk2]
        ring
      exact hlt1.trans (heq1.symm ▸ hkey)

/-- **Strict quantization error bound (Example 4, Eq. L494)**: for every `p ≥ 1` and every
probability measure `π` on `UnitAddCircle`,
$$|F_{(S^1, d)}(\pi) - F_{(S_p^1, d_p)}(g_* \pi)| < \frac{3\sqrt{3}}{p}.$$ -/
theorem abs_populationSynchrony_sub_discreteCircle_lt (p : ℕ) [NeZero p]
    (π : ProbabilityMeasure UnitAddCircle) :
    |populationSynchrony (π : Measure UnitAddCircle) -
        populationSynchrony ((π : Measure UnitAddCircle).map (quantizeToDiscreteCircle p))| <
      3 * Real.sqrt 3 / p := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hcomp : CompactSpace (DiscreteCircleSet p) :=
    isCompact_iff_compactSpace.mp (isCompact_discreteCircleSet p)
  let g := quantizeToDiscreteCircle p
  let μp : Measure (DiscreteCircleSet p) := (π : Measure UnitAddCircle).map g
  have hprobp : IsProbabilityMeasure μp :=
    ⟨by rw [Measure.map_apply (measurable_quantizeToDiscreteCircle p) MeasurableSet.univ]; simp⟩
  let πp : ProbabilityMeasure (DiscreteCircleSet p) := ⟨μp, hprobp⟩
  by_cases hp1 : p = 1
  · subst hp1
    have hsub : Subsingleton (DiscreteCircleSet 1) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨ia, ha⟩ := a.2
      obtain ⟨ib, hb⟩ := b.2
      have hia : ia = 0 := Fin.ext (by omega)
      have hib : ib = 0 := Fin.ext (by omega)
      exact Subtype.ext (ha.symm.trans (hia ▸ hib ▸ hb))
    have hF1 : populationSynchrony μp = 1 := populationSynchrony_eq_one_of_subsingleton μp
    have hmem := populationSynchrony_mem_Icc π
    have hle1 :
        |populationSynchrony (π : Measure UnitAddCircle) - populationSynchrony μp| ≤ 1 := by
      rw [hF1, abs_le]
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hsqrt3_gt : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    simp only [Nat.cast_one, div_one]
    linarith
  · have hp2 : 2 ≤ p := by have := NeZero.ne p; omega
    have hnt : Nontrivial (DiscreteCircleSet p) := by
      refine ⟨⟨discreteCircleEquivFin p ⟨0, by omega⟩,
        discreteCircleEquivFin p ⟨1, by omega⟩, fun h ↦ ?_⟩⟩
      have hinj := (discreteCircleEquivFin p).injective h
      simp at hinj
    have hnu : 0 < syncNormConst UnitAddCircle := by
      rw [syncNormConst_unitAddCircle]
      positivity
    have hnup : 0 < syncNormConst (DiscreteCircleSet p) :=
      syncNormConst_pos_of_nontrivial (N := DiscreteCircleSet p)
    let V := Real.sqrt (frechetVariance (π : Measure UnitAddCircle))
    let Vp := Real.sqrt (frechetVariance μp)
    have hVp_nn : 0 ≤ Vp := Real.sqrt_nonneg _
    have hVp_le : Vp ≤ syncNormConst (DiscreteCircleSet p) :=
      sqrt_frechetVariance_le_syncNormConst πp
    let eps : ℝ := 1 / (2 * (p : ℝ))
    have heps : 0 ≤ eps := by positivity
    have h1 : |V - Vp| ≤ 2 * eps :=
      abs_sqrt_frechetVariance_sub_le (isCompact_discreteCircleSet p)
        (measurable_quantizeToDiscreteCircle p) heps (dist_quantizeToDiscreteCircle_le p) π
    have h2 : |syncNormConst UnitAddCircle - syncNormConst (DiscreteCircleSet p)| < eps :=
      abs_syncNormConst_sub_discreteCircle_lt p
    have hF : populationSynchrony (π : Measure UnitAddCircle) - populationSynchrony μp =
        (Vp * syncNormConst UnitAddCircle - V * syncNormConst (DiscreteCircleSet p)) /
          (syncNormConst UnitAddCircle * syncNormConst (DiscreteCircleSet p)) := by
      rw [populationSynchrony_eq_one_sub, populationSynchrony_eq_one_sub]
      change (1 - V / syncNormConst UnitAddCircle) -
          (1 - Vp / syncNormConst (DiscreteCircleSet p)) = _
      field_simp [hnu.ne', hnup.ne']
      ring
    have hnum :
        |Vp * syncNormConst UnitAddCircle - V * syncNormConst (DiscreteCircleSet p)| <
          3 * eps * syncNormConst (DiscreteCircleSet p) := by
      have hid : Vp * syncNormConst UnitAddCircle - V * syncNormConst (DiscreteCircleSet p) =
          Vp * (syncNormConst UnitAddCircle - syncNormConst (DiscreteCircleSet p)) +
            (Vp - V) * syncNormConst (DiscreteCircleSet p) := by ring
      rw [hid]
      have htri := abs_add_le
        (Vp * (syncNormConst UnitAddCircle - syncNormConst (DiscreteCircleSet p)))
        ((Vp - V) * syncNormConst (DiscreteCircleSet p))
      rw [abs_mul, abs_mul, abs_of_nonneg hVp_nn, abs_of_pos hnup, abs_sub_comm Vp V] at htri
      have ht1 : Vp * |syncNormConst UnitAddCircle - syncNormConst (DiscreteCircleSet p)| ≤
          syncNormConst (DiscreteCircleSet p) *
            |syncNormConst UnitAddCircle - syncNormConst (DiscreteCircleSet p)| :=
        mul_le_mul_of_nonneg_right hVp_le (abs_nonneg _)
      have ht2 : syncNormConst (DiscreteCircleSet p) *
            |syncNormConst UnitAddCircle - syncNormConst (DiscreteCircleSet p)| <
          syncNormConst (DiscreteCircleSet p) * eps :=
        mul_lt_mul_of_pos_left h2 hnup
      have ht3 : |V - Vp| * syncNormConst (DiscreteCircleSet p) ≤
          2 * eps * syncNormConst (DiscreteCircleSet p) :=
        mul_le_mul_of_nonneg_right h1 hnup.le
      linarith
    have hbound :
        |populationSynchrony (π : Measure UnitAddCircle) - populationSynchrony μp| <
          3 * eps / syncNormConst UnitAddCircle := by
      rw [hF, abs_div, abs_of_pos (mul_pos hnu hnup)]
      calc |Vp * syncNormConst UnitAddCircle - V * syncNormConst (DiscreteCircleSet p)| /
            (syncNormConst UnitAddCircle * syncNormConst (DiscreteCircleSet p))
          < (3 * eps * syncNormConst (DiscreteCircleSet p)) /
              (syncNormConst UnitAddCircle * syncNormConst (DiscreteCircleSet p)) :=
            div_lt_div_of_pos_right hnum (mul_pos hnu hnup)
        _ = 3 * eps / syncNormConst UnitAddCircle := by
            field_simp [hnu.ne', hnup.ne']
    have hrhs : 3 * eps / syncNormConst UnitAddCircle = 3 * Real.sqrt 3 / p := by
      rw [syncNormConst_unitAddCircle]
      have hs3 : Real.sqrt 3 ≠ 0 := by positivity
      have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      dsimp [eps]
      field_simp [hp.ne', hs3]
      nlinarith
    exact hbound.trans_eq hrhs

end QuantizationAndApproximation

section AppendixERemark

/-- **Appendix E Remark (Non-uniqueness)**: for the `4 × 4` symmetric circulant cost matrix
`C = Matrix.rowCirculant ![0, 1, 2, 1]`, both `πUnif = ![1/4, 1/4, 1/4, 1/4]` and
`πAlt = ![1/2, 0, 1/2, 0]` are probability vectors achieving `C *ᵥ π = ![1, 1, 1, 1]`, and every
probability vector `π` satisfies `⨅ i, (C *ᵥ π) i ≤ 1`. -/
theorem circulant_four_nonunique_maximizer :
    let a : Fin 4 → ℝ := ![0, 1, 2, 1]
    let C : Matrix (Fin 4) (Fin 4) ℝ := Matrix.rowCirculant a
    let πUnif : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    let πAlt : Fin 4 → ℝ := ![1 / 2, 0, 1 / 2, 0]
    (∀ i, 0 ≤ πUnif i) ∧ ∑ i, πUnif i = 1 ∧
      (∀ i, 0 ≤ πAlt i) ∧ ∑ i, πAlt i = 1 ∧
      πUnif ≠ πAlt ∧
      C *ᵥ πUnif = ![1, 1, 1, 1] ∧
      C *ᵥ πAlt = ![1, 1, 1, 1] ∧
      ∀ π : Fin 4 → ℝ, (∀ i, 0 ≤ π i) → ∑ i, π i = 1 → ⨅ i : Fin 4, (C *ᵥ π) i ≤ 1 := by
  intro a C πUnif πAlt
  have hUnif_nn : ∀ i, 0 ≤ πUnif i := fun i ↦ by fin_cases i <;> norm_num [πUnif]
  have hUnif_sum : ∑ i, πUnif i = 1 := by norm_num [πUnif, Fin.sum_univ_four]
  have hAlt_nn : ∀ i, 0 ≤ πAlt i := fun i ↦ by fin_cases i <;> norm_num [πAlt]
  have hAlt_sum : ∑ i, πAlt i = 1 := by norm_num [πAlt, Fin.sum_univ_four]
  have hne : πUnif ≠ πAlt := by
    intro h
    have h0 := congrFun h 0
    norm_num [πUnif, πAlt] at h0
  have hC_unif : C *ᵥ πUnif = ![1, 1, 1, 1] := by
    ext i
    fin_cases i <;>
      simp [C, πUnif, a, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  have hC_alt : C *ᵥ πAlt = ![1, 1, 1, 1] := by
    ext i
    fin_cases i <;>
      simp [C, πAlt, a, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num
  have hbound : ∀ π : Fin 4 → ℝ, (∀ i, 0 ≤ π i) → ∑ i, π i = 1 →
      ⨅ i : Fin 4, (C *ᵥ π) i ≤ 1 := by
    intro π _ hsum
    have hrow : ∑ j : Fin 4, a j = 4 := by norm_num [a, Fin.sum_univ_four]
    have hsumC : ∑ i : Fin 4, (C *ᵥ π) i = (4 : ℕ) * (1 : ℝ) := by
      rw [sum_rowCirculant_mulVec_of_sum_eq_one a π hsum, hrow]
      norm_num
    by_cases hconst : ∃ j : Fin 4, (C *ᵥ π) j ≠ 1
    · obtain ⟨k, hk⟩ := exists_lt_of_sum_eq_mul_of_exists_ne hsumC hconst
      exact (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) k).trans hk.le
    · push Not at hconst
      simp_rw [hconst]
      exact ciInf_const.le
  exact ⟨hUnif_nn, hUnif_sum, hAlt_nn, hAlt_sum, hne, hC_unif, hC_alt, hbound⟩

/-- **Appendix E Remark (Constant product)**: if `C = Matrix.rowCirculant a` and `π` satisfies
`∑ i, π i = 1` and `⨅ i, (C *ᵥ π) i = (∑ j, a j) / p`, then `C *ᵥ π` is the constant vector
`fun _ ↦ (∑ j, a j) / p`. -/
theorem mulVec_eq_const_of_iInf_rowCirculant_eq {p : ℕ} [NeZero p] (a π : Fin p → ℝ)
    (hsum : ∑ i : Fin p, π i = 1)
    (hmin : ⨅ i : Fin p, (Matrix.rowCirculant a *ᵥ π) i = (∑ j : Fin p, a j) / (p : ℝ)) :
    Matrix.rowCirculant a *ᵥ π = fun _ : Fin p ↦ (∑ j : Fin p, a j) / (p : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have hsumC : ∑ i : Fin p, (Matrix.rowCirculant a *ᵥ π) i =
      (p : ℝ) * ((∑ j : Fin p, a j) / (p : ℝ)) := by
    rw [sum_rowCirculant_mulVec_of_sum_eq_one a π hsum]
    field_simp [hp]
  ext i
  by_contra hne
  obtain ⟨k, hk⟩ := exists_lt_of_sum_eq_mul_of_exists_ne hsumC ⟨i, hne⟩
  have hle : ⨅ j : Fin p, (Matrix.rowCirculant a *ᵥ π) j ≤ (Matrix.rowCirculant a *ᵥ π) k :=
    ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) k
  linarith

/-- **Appendix E Remark (Invertibility implies uniqueness)**: if `C = Matrix.rowCirculant a` is
invertible (`IsUnit C`), `∑ i, π i = 1`, and `⨅ i, (C *ᵥ π) i = (∑ j, a j) / p`, then `π` is
the uniform vector `fun _ ↦ 1 / p`. -/
theorem eq_uniform_of_isUnit_rowCirculant {p : ℕ} [NeZero p] (a π : Fin p → ℝ)
    (hunit : IsUnit (Matrix.rowCirculant a)) (hsum : ∑ i : Fin p, π i = 1)
    (hmin : ⨅ i : Fin p, (Matrix.rowCirculant a *ᵥ π) i = (∑ j : Fin p, a j) / (p : ℝ)) :
    π = fun _ : Fin p ↦ 1 / (p : ℝ) := by
  have hconst := mulVec_eq_const_of_iInf_rowCirculant_eq a π hsum hmin
  have heq : Matrix.rowCirculant a *ᵥ π =
      Matrix.rowCirculant a *ᵥ (fun _ : Fin p ↦ 1 / (p : ℝ)) :=
    hconst.trans (rowCirculant_mulVec_uniform a).symm
  rcases hunit with ⟨u, hu⟩
  calc π = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ π := by simp
    _ = ((u⁻¹ : Units _) : Matrix (Fin p) (Fin p) ℝ) *ᵥ (Matrix.rowCirculant a *ᵥ π) := by
        rw [← hu, Matrix.mulVec_mulVec]
        simp
    _ = ((u⁻¹ : Units _) : Matrix (Fin p) (Fin p) ℝ) *ᵥ
          (Matrix.rowCirculant a *ᵥ (fun _ : Fin p ↦ 1 / (p : ℝ))) := by rw [heq]
    _ = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ (fun _ : Fin p ↦ 1 / (p : ℝ)) := by
        rw [← hu, Matrix.mulVec_mulVec]
        simp
    _ = fun _ : Fin p ↦ 1 / (p : ℝ) := by simp

end AppendixERemark

section GeneralDiscreteCircle

/-- Midpoint `(a_i + a_{i+1}) / 2` in `UnitAddCircle` associated to a partition
`a : Fin (p + 1) → ℝ`. -/
def generalDiscreteCircleMidpoint {p : ℕ} (a : Fin (p + 1) → ℝ) (i : Fin p) : UnitAddCircle :=
  (((a i.castSucc + a i.succ) / 2 : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `generalDiscreteCircleMidpoint`. -/
theorem generalDiscreteCircleMidpoint_def {p : ℕ} (a : Fin (p + 1) → ℝ) (i : Fin p) :
    generalDiscreteCircleMidpoint a i =
      (((a i.castSucc + a i.succ) / 2 : ℝ) : UnitAddCircle) := by
  rfl

/-- General discrete circle state space `GeneralDiscreteCircleSet a ⊂ UnitAddCircle` generated
by the midpoints of the partition `a : Fin (p + 1) → ℝ` (Example 5). -/
def GeneralDiscreteCircleSet {p : ℕ} (a : Fin (p + 1) → ℝ) : Set UnitAddCircle :=
  Set.range (generalDiscreteCircleMidpoint a)

/-- Definitional unfolding of `GeneralDiscreteCircleSet`. -/
theorem generalDiscreteCircleSet_def {p : ℕ} (a : Fin (p + 1) → ℝ) :
    GeneralDiscreteCircleSet a = Set.range (generalDiscreteCircleMidpoint a) := by
  rfl

/-- Every `GeneralDiscreteCircleSet a` is finite and hence compact. -/
theorem isCompact_generalDiscreteCircleSet {p : ℕ} (a : Fin (p + 1) → ℝ) :
    IsCompact (GeneralDiscreteCircleSet a) := by
  rw [generalDiscreteCircleSet_def]
  exact (Set.finite_range _).isCompact

private lemma generalDiscreteCircleMidpoint_mem_Ico {p : ℕ} {a : Fin (p + 1) → ℝ}
    (ha : StrictMono a) (ha0 : a 0 = 0) (hap : a (Fin.last p) = 1) (i : Fin p) :
    (a i.castSucc + a i.succ) / 2 ∈ Set.Ico (0 : ℝ) (0 + 1) := by
  have h0_le : 0 ≤ a i.castSucc := by
    rw [← ha0]
    exact ha.monotone (Fin.zero_le _)
  have hi_lt : a i.castSucc < a i.succ := ha Fin.castSucc_lt_succ
  have hsucc_le : a i.succ ≤ 1 := by
    rw [← hap]
    exact ha.monotone (Fin.le_last _)
  rw [zero_add]
  exact ⟨by linarith, by linarith⟩

private lemma generalDiscreteCircleMidpoint_injective {p : ℕ} {a : Fin (p + 1) → ℝ}
    (ha : StrictMono a) (ha0 : a 0 = 0) (hap : a (Fin.last p) = 1) :
    Function.Injective (generalDiscreteCircleMidpoint a) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hi := generalDiscreteCircleMidpoint_mem_Ico ha ha0 hap i
    have hj := generalDiscreteCircleMidpoint_mem_Ico ha ha0 hap j
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hi hj).1 hij
    have hle : i.succ ≤ j.castSucc := by
      change (i : ℕ) + 1 ≤ (j : ℕ)
      exact hlt
    have hlt1 : a i.castSucc < a i.succ := ha Fin.castSucc_lt_succ
    have hle2 : a i.succ ≤ a j.castSucc := ha.monotone hle
    have hlt3 : a j.castSucc < a j.succ := ha Fin.castSucc_lt_succ
    linarith
  · rfl
  · have hi := generalDiscreteCircleMidpoint_mem_Ico ha ha0 hap i
    have hj := generalDiscreteCircleMidpoint_mem_Ico ha ha0 hap j
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hi hj).1 hij
    have hle : j.succ ≤ i.castSucc := by
      change (j : ℕ) + 1 ≤ (i : ℕ)
      exact hgt
    have hlt1 : a j.castSucc < a j.succ := ha Fin.castSucc_lt_succ
    have hle2 : a j.succ ≤ a i.castSucc := ha.monotone hle
    have hlt3 : a i.castSucc < a i.succ := ha Fin.castSucc_lt_succ
    linarith

/-- Equivalence `Fin p ≃ GeneralDiscreteCircleSet a` for a strictly monotone partition `a` of
`[0, 1]`. -/
def generalDiscreteCircleEquivFin {p : ℕ} {a : Fin (p + 1) → ℝ} (ha : StrictMono a)
    (ha0 : a 0 = 0) (hap : a (Fin.last p) = 1) : Fin p ≃ GeneralDiscreteCircleSet a :=
  Equiv.ofInjective _ (generalDiscreteCircleMidpoint_injective ha ha0 hap)

/-- Underlying `UnitAddCircle` point of `generalDiscreteCircleEquivFin`. -/
@[simp]
theorem coe_generalDiscreteCircleEquivFin {p : ℕ} {a : Fin (p + 1) → ℝ} (ha : StrictMono a)
    (ha0 : a 0 = 0) (hap : a (Fin.last p) = 1) (i : Fin p) :
    (generalDiscreteCircleEquivFin ha ha0 hap i : UnitAddCircle) =
      generalDiscreteCircleMidpoint a i := by
  rfl

/-- **Eq. (`\ref{eq:discrete_circle_general}`)**: distance formula between midpoint states of a
strictly monotone partition `a` of `[0, 1]`. -/
theorem dist_generalDiscreteCircle_eq {p : ℕ} {a : Fin (p + 1) → ℝ} (ha : StrictMono a)
    (ha0 : a 0 = 0) (hap : a (Fin.last p) = 1) (x y : Fin p) :
    dist (generalDiscreteCircleEquivFin ha ha0 hap x)
        (generalDiscreteCircleEquivFin ha ha0 hap y) =
      min |a x.castSucc - a y.castSucc + a x.succ - a y.succ|
        (2 - |a x.castSucc - a y.castSucc + a x.succ - a y.succ|) / 2 := by
  have hx := generalDiscreteCircleMidpoint_mem_Ico ha ha0 hap x
  have hy := generalDiscreteCircleMidpoint_mem_Ico ha ha0 hap y
  rw [zero_add] at hx hy
  rw [Subtype.dist_eq, coe_generalDiscreteCircleEquivFin, coe_generalDiscreteCircleEquivFin,
    generalDiscreteCircleMidpoint_def, generalDiscreteCircleMidpoint_def,
    dist_unitAddCircle_coe hx hy]
  set D : ℝ := |a x.castSucc - a y.castSucc + a x.succ - a y.succ|
  have hsub : |(a x.castSucc + a x.succ) / 2 - (a y.castSucc + a y.succ) / 2| = D / 2 := by
    rw [show (a x.castSucc + a x.succ) / 2 - (a y.castSucc + a y.succ) / 2 =
        (a x.castSucc - a y.castSucc + a x.succ - a y.succ) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hsub]
  have h1sub : 1 - D / 2 = (2 - D) / 2 := by ring
  rw [h1sub, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]

/-- Three-state partition `a = [0, 1/2, 3/4, 1]` from Example 5. -/
def generalCircleThreePartition : Fin 4 → ℝ :=
  ![0, 1 / 2, 3 / 4, 1]

private lemma generalCircleThreePartition_strictMono :
    StrictMono generalCircleThreePartition := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [generalCircleThreePartition] <;> norm_num

private lemma generalCircleThreePartition_zero : generalCircleThreePartition 0 = 0 := by
  norm_num [generalCircleThreePartition]

private lemma generalCircleThreePartition_last :
    generalCircleThreePartition (Fin.last 3) = 1 := by
  norm_num [generalCircleThreePartition]

/-- Enumeration `GeneralDiscreteCircleSet generalCircleThreePartition ≃ Fin 3`. -/
def generalCircleThreeEquiv :
    GeneralDiscreteCircleSet generalCircleThreePartition ≃ Fin 3 :=
  (generalDiscreteCircleEquivFin generalCircleThreePartition_strictMono
    generalCircleThreePartition_zero generalCircleThreePartition_last).symm

private lemma sqDistMatrixFin_generalCircleThree (i j : Fin 3) :
    sqDistMatrixFin (GeneralDiscreteCircleSet generalCircleThreePartition)
        generalCircleThreeEquiv i j =
      ![![(0 : ℝ), 9 / 64, 9 / 64], ![9 / 64, 0, 1 / 16], ![9 / 64, 1 / 16, 0]] i j := by
  rw [sqDistMatrixFin_apply]
  change dist (generalDiscreteCircleEquivFin generalCircleThreePartition_strictMono
      generalCircleThreePartition_zero generalCircleThreePartition_last i)
    (generalDiscreteCircleEquivFin generalCircleThreePartition_strictMono
      generalCircleThreePartition_zero generalCircleThreePartition_last j) ^ 2 = _
  rw [dist_generalDiscreteCircle_eq]
  fin_cases i <;> fin_cases j <;>
    simp [generalCircleThreePartition, Fin.castSucc, Fin.succ] <;>
    norm_num

/-- Uniform distribution `[1/3, 1/3, 1/3]` on the 3-state non-uniform discrete circle. -/
def generalCircleThreeUnif :
    ProbabilityMeasure (GeneralDiscreteCircleSet generalCircleThreePartition) :=
  measureOfProbVec generalCircleThreeEquiv (π := ![1 / 3, 1 / 3, 1 / 3])
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three])

/-- Maximizing distribution `[7/16, 9/32, 9/32]` on the 3-state non-uniform discrete circle. -/
def generalCircleThreeStar :
    ProbabilityMeasure (GeneralDiscreteCircleSet generalCircleThreePartition) :=
  measureOfProbVec generalCircleThreeEquiv (π := ![7 / 16, 9 / 32, 9 / 32])
    (fun i ↦ by fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_three])

/-- **Example 5**: on the 3-state space with `a = [0, 1/2, 3/4, 1]`, the uniform distribution has
Fréchet variance `13 / 192 = (1 / 3) * ((3 / 8)^2 + (1 / 4)^2)`. -/
theorem frechetVariance_generalCircleThree_unif :
    frechetVariance (generalCircleThreeUnif :
        Measure (GeneralDiscreteCircleSet generalCircleThreePartition)) =
      13 / 192 := by
  rw [generalCircleThreeUnif, frechetVariance_measureOfProbVec]
  have hv :
      (sqDistMatrixFin (GeneralDiscreteCircleSet generalCircleThreePartition)
          generalCircleThreeEquiv *ᵥ ![1 / 3, 1 / 3, 1 / 3]) =
        ![3 / 32, 13 / 192, 13 / 192] := by
    ext i
    simp_rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sqDistMatrixFin_generalCircleThree]
    fin_cases i <;> norm_num
  rw [hv]
  refine le_antisymm ?_ ?_
  · exact (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) 1).trans (by norm_num)
  · refine le_ciInf fun i ↦ ?_
    fin_cases i <;> norm_num

/-- **Example 5**: on the 3-state space with `a = [0, 1/2, 3/4, 1]`, the distribution
`π_star = [7/16, 9/32, 9/32]` has Fréchet variance `81 / 1024`. -/
theorem frechetVariance_generalCircleThree_star :
    frechetVariance (generalCircleThreeStar :
        Measure (GeneralDiscreteCircleSet generalCircleThreePartition)) =
      81 / 1024 := by
  rw [generalCircleThreeStar, frechetVariance_measureOfProbVec]
  have hv :
      (sqDistMatrixFin (GeneralDiscreteCircleSet generalCircleThreePartition)
          generalCircleThreeEquiv *ᵥ ![7 / 16, 9 / 32, 9 / 32]) =
        fun _ ↦ 81 / 1024 := by
    ext i
    simp_rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sqDistMatrixFin_generalCircleThree]
    fin_cases i <;> norm_num
  rw [hv]
  exact ciInf_const

/-- **Example 5**: every probability measure on the 3-state space `a = [0, 1/2, 3/4, 1]` has
Fréchet variance at most `81 / 1024`. -/
theorem frechetVariance_generalCircleThree_le
    (π : ProbabilityMeasure (GeneralDiscreteCircleSet generalCircleThreePartition)) :
    frechetVariance (π : Measure (GeneralDiscreteCircleSet generalCircleThreePartition)) ≤
      81 / 1024 := by
  let v := probVecOfMeasure generalCircleThreeEquiv π
  let w : Fin 3 → ℝ := ![7 / 16, 9 / 32, 9 / 32]
  have hv_sum : ∑ j : Fin 3, v j = 1 := sum_probVecOfMeasure generalCircleThreeEquiv π
  have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i : Fin 3, w i = 1 := by norm_num [w, Fin.sum_univ_three]
  have hCw :
      (sqDistMatrixFin (GeneralDiscreteCircleSet generalCircleThreePartition)
          generalCircleThreeEquiv *ᵥ w) =
        fun _ : Fin 3 ↦ 81 / 1024 := by
    ext i
    simp_rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sqDistMatrixFin_generalCircleThree]
    fin_cases i <;> norm_num [w]
  have hsymm :
      (sqDistMatrixFin (GeneralDiscreteCircleSet generalCircleThreePartition)
          generalCircleThreeEquiv).IsSymm :=
    isSymm_sqDistMatrixFin _ _
  have hdot :
      w ⬝ᵥ (sqDistMatrixFin (GeneralDiscreteCircleSet generalCircleThreePartition)
          generalCircleThreeEquiv *ᵥ v) =
        81 / 1024 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm.eq, hCw]
    simp only [dotProduct]
    rw [← Finset.mul_sum, hv_sum, mul_one]
  rw [frechetVariance_eq_iInf_sqDistMatrixFin_mulVec generalCircleThreeEquiv π]
  set t := ⨅ i : Fin 3, (sqDistMatrixFin (GeneralDiscreteCircleSet generalCircleThreePartition)
    generalCircleThreeEquiv *ᵥ v) i
  have ht_le : t ≤ ∑ i : Fin 3, w i *
      (sqDistMatrixFin (GeneralDiscreteCircleSet generalCircleThreePartition)
        generalCircleThreeEquiv *ᵥ v) i := by
    calc t = ∑ i : Fin 3, w i * t := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ i : Fin 3, w i *
          (sqDistMatrixFin (GeneralDiscreteCircleSet generalCircleThreePartition)
            generalCircleThreeEquiv *ᵥ v) i := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn i)
          exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) i
  exact ht_le.trans_eq hdot

/-- **Example 5**: the squared synchrony normalization constant of the 3-state space
`a = [0, 1/2, 3/4, 1]` is `81 / 1024`. -/
theorem syncNormConst_generalCircleThree_sq :
    syncNormConst (GeneralDiscreteCircleSet generalCircleThreePartition) ^ 2 = 81 / 1024 := by
  have : CompactSpace (GeneralDiscreteCircleSet generalCircleThreePartition) :=
    isCompact_iff_compactSpace.mp (isCompact_generalDiscreteCircleSet _)
  have : Nonempty (GeneralDiscreteCircleSet generalCircleThreePartition) :=
    ⟨generalCircleThreeEquiv.symm 0⟩
  have : Nonempty (ProbabilityMeasure (GeneralDiscreteCircleSet generalCircleThreePartition)) :=
    ⟨generalCircleThreeStar⟩
  rw [syncNormConst_sq_eq_iSup_frechetVariance]
  refine le_antisymm (ciSup_le fun π ↦ frechetVariance_generalCircleThree_le π) ?_
  rw [← frechetVariance_generalCircleThree_star]
  exact le_ciSup ⟨81 / 1024, Set.forall_mem_range.2 fun π ↦
    frechetVariance_generalCircleThree_le π⟩ generalCircleThreeStar

/-- **Example 5**: the synchrony normalization constant of the 3-state space
`a = [0, 1/2, 3/4, 1]` is `9 / 32`. -/
theorem syncNormConst_generalCircleThree :
    syncNormConst (GeneralDiscreteCircleSet generalCircleThreePartition) = 9 / 32 := by
  have hsq : syncNormConst (GeneralDiscreteCircleSet generalCircleThreePartition) ^ 2 =
      (9 / 32 : ℝ) ^ 2 := by
    rw [syncNormConst_generalCircleThree_sq]
    norm_num
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq syncNormConst_nonneg, Real.sqrt_sq (by norm_num)] at h

/-- **Example 5**: on the 3-state space `a = [0, 1/2, 3/4, 1]`, the uniform distribution has
population synchrony `1 - 4 * Real.sqrt 39 / 27`. -/
theorem populationSynchrony_generalCircleThree_unif :
    populationSynchrony (generalCircleThreeUnif :
        Measure (GeneralDiscreteCircleSet generalCircleThreePartition)) =
      1 - 4 * Real.sqrt 39 / 27 := by
  rw [populationSynchrony_eq_one_sub, frechetVariance_generalCircleThree_unif,
    syncNormConst_generalCircleThree]
  have hsqrt : Real.sqrt (13 / 192 : ℝ) = Real.sqrt 39 / 24 := by
    have hsq : (Real.sqrt 39 / 24 : ℝ) ^ 2 = 13 / 192 := by
      have h39 : Real.sqrt 39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
      rw [div_pow, h39]
      norm_num
    rw [← hsq, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  ring

/-- **Example 5**: on the 3-state space `a = [0, 1/2, 3/4, 1]`, `π_star = [7/16, 9/32, 9/32]` is
maximally asynchronous (`F(π_star) = 0`), strictly below the uniform distribution's synchrony
(`F(π_star) < F(π_unif)`). -/
theorem populationSynchrony_generalCircleThree_star :
    populationSynchrony (generalCircleThreeStar :
        Measure (GeneralDiscreteCircleSet generalCircleThreePartition)) = 0 := by
  rw [populationSynchrony_eq_one_sub, frechetVariance_generalCircleThree_star,
    syncNormConst_generalCircleThree]
  have hsqrt : Real.sqrt (81 / 1024 : ℝ) = 9 / 32 := by
    rw [show (81 / 1024 : ℝ) = (9 / 32) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-- **Example 5**: on the 3-state space `a = [0, 1/2, 3/4, 1]`, `π_star` has strictly lower
synchrony (strictly higher asynchrony) than `π_unif`. -/
theorem populationSynchrony_generalCircleThree_star_lt_unif :
    populationSynchrony (generalCircleThreeStar :
        Measure (GeneralDiscreteCircleSet generalCircleThreePartition)) <
      populationSynchrony (generalCircleThreeUnif :
        Measure (GeneralDiscreteCircleSet generalCircleThreePartition)) := by
  rw [populationSynchrony_generalCircleThree_star, populationSynchrony_generalCircleThree_unif]
  have hlt : 4 * Real.sqrt 39 < 27 := by
    have hsq : (4 * Real.sqrt 39 : ℝ) ^ 2 < 27 ^ 2 := by
      have h39 : Real.sqrt 39 ^ 2 = 39 := Real.sq_sqrt (by norm_num)
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  linarith

end GeneralDiscreteCircle

end Papers.arxiv_2406_15987

end
