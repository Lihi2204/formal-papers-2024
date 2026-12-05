module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skórski, "Modern Analysis of
   Sparse Random Projections", arXiv:2407.14518 (v1), https://arxiv.org/abs/2407.14518v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Sparse Johnson-Lindenstrauss Matrix Model and Row-Surrogate Space

Formalizes the finite probability space for the sparse Johnson-Lindenstrauss transform
(`SparseJLTOutcome`, `sparseJLTMeasure`), the random projection matrix `A(ω)` and linear map
`Φ_{A(ω)} : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)`, the exact decomposition of
`‖A(ω) x‖² - ‖x‖²` into row-wise off-diagonal Rademacher quadratic forms `rowOffDiagQuad`, and
the i.i.d. Bernoulli-Rademacher row-surrogate product space (`RowSurrogateOutcome`,
`rowSurrogateMeasure`, `iidRowSurrogateMeasure`) together with the moment-generating function
factorization for the normalized row sum.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

namespace Papers.arxiv_2407_14518

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory

/-! ### Sparse JLT Sample Space and Uniform Measure -/

/-- A column support of exact cardinality `s` inside row indices `Fin m`. -/
abbrev SparseColumnSupport (m s : ℕ) :=
  {S : Finset (Fin m) // S.card = s}

/-- Sample space of the sparse Johnson-Lindenstrauss construction: for each column `j : Fin n`,
a subset `support j` of `s` row indices in `Fin m`, and for each entry `(k, j)`, a Boolean
Rademacher sign `sign k j`. -/
structure SparseJLTOutcome (m n s : ℕ) where
  /-- Selected row indices of cardinality `s` in each column `j : Fin n`. -/
  support : Fin n → SparseColumnSupport m s
  /-- Rademacher sign bits for each matrix entry `(k, j)`. -/
  sign : Fin m → Fin n → Bool
  deriving DecidableEq

/-- Equivalence between `SparseJLTOutcome m n s` and the product of column-support tuples and
entrywise sign tables. -/
def sparseJLTOutcomeEquiv (m n s : ℕ) :
    SparseJLTOutcome m n s ≃ (Fin n → SparseColumnSupport m s) × (Fin m → Fin n → Bool) where
  toFun ω := (ω.support, ω.sign)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem sparseJLTOutcomeEquiv_apply (m n s : ℕ) (ω : SparseJLTOutcome m n s) :
    sparseJLTOutcomeEquiv m n s ω = (ω.support, ω.sign) :=
  rfl

@[simp]
theorem sparseJLTOutcomeEquiv_symm_apply (m n s : ℕ)
    (p : (Fin n → SparseColumnSupport m s) × (Fin m → Fin n → Bool)) :
    (sparseJLTOutcomeEquiv m n s).symm p = ⟨p.1, p.2⟩ :=
  rfl

instance instFintypeSparseJLTOutcome (m n s : ℕ) : Fintype (SparseJLTOutcome m n s) :=
  Fintype.ofEquiv _ (sparseJLTOutcomeEquiv m n s).symm

instance instMeasurableSpaceSparseJLTOutcome (m n s : ℕ) :
    MeasurableSpace (SparseJLTOutcome m n s) :=
  ⊤

instance instDiscreteMeasurableSpaceSparseJLTOutcome (m n s : ℕ) :
    DiscreteMeasurableSpace (SparseJLTOutcome m n s) :=
  ⟨fun _ ↦ trivial⟩

/-- Cardinality of the sparse column support type `{S : Finset (Fin m) // S.card = s}`. -/
theorem card_sparseColumnSupport (m s : ℕ) :
    Fintype.card (SparseColumnSupport m s) = m.choose s := by
  have h1 : (Finset.powersetCard s (Finset.univ : Finset (Fin m))).card = m.choose s := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← h1, ← Finset.card_univ]
  refine Finset.card_bij (fun S _ ↦ S.1) (fun S _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun S hS ↦ ⟨⟨S, (Finset.mem_powersetCard.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
  simp [Finset.mem_powersetCard, S.2]

/-- Cardinality of `SparseJLTOutcome m n s` is `(m.choose s) ^ n * 2 ^ (m * n)`. -/
theorem card_sparseJLTOutcome (m n s : ℕ) :
    Fintype.card (SparseJLTOutcome m n s) = m.choose s ^ n * 2 ^ (m * n) := by
  rw [Fintype.card_congr (sparseJLTOutcomeEquiv m n s), Fintype.card_prod, Fintype.card_fun,
    card_sparseColumnSupport, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm n m]

/-- Whenever `s ≤ m`, the sample space `SparseJLTOutcome m n s` is nonempty. -/
theorem nonempty_sparseJLTOutcome_of_le {m s : ℕ} (n : ℕ) (hs : s ≤ m) :
    Nonempty (SparseJLTOutcome m n s) := by
  obtain ⟨S, -, hS⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m))) (by simpa using hs)
  exact ⟨⟨fun _ ↦ ⟨S, hS⟩, fun _ _ ↦ true⟩⟩

/-- Uniform probability measure on `SparseJLTOutcome m n s` (and the zero measure when the
sample space is empty, i.e. `m < s`). -/
noncomputable def sparseJLTMeasure (m n s : ℕ) : Measure (SparseJLTOutcome m n s) :=
  Measure.uniformOfFinset Finset.univ

/-- Definitional unfolding of `sparseJLTMeasure`. -/
theorem sparseJLTMeasure_def (m n s : ℕ) :
    sparseJLTMeasure m n s = Measure.uniformOfFinset Finset.univ :=
  rfl

@[simp]
theorem sparseJLTMeasure_apply_singleton {m n s : ℕ} (ω : SparseJLTOutcome m n s) :
    sparseJLTMeasure m n s {ω} = (Fintype.card (SparseJLTOutcome m n s) : ℝ≥0∞)⁻¹ := by
  simp [sparseJLTMeasure]

instance instIsProbabilityMeasureSparseJLTMeasure (m n s : ℕ)
    [Nonempty (SparseJLTOutcome m n s)] :
    IsProbabilityMeasure (sparseJLTMeasure m n s) where
  measure_univ := by
    rw [sparseJLTMeasure, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

/-- Whenever `s ≤ m`, `sparseJLTMeasure m n s` is a probability measure. -/
theorem isProbabilityMeasure_sparseJLTMeasure_of_le {m n s : ℕ} (hs : s ≤ m) :
    IsProbabilityMeasure (sparseJLTMeasure m n s) := by
  have : Nonempty (SparseJLTOutcome m n s) := nonempty_sparseJLTOutcome_of_le n hs
  infer_instance

/-- Expectation of a real-valued function under `sparseJLTMeasure m n s` equals its uniform
average over `SparseJLTOutcome m n s`. -/
theorem integral_sparseJLTMeasure (m n s : ℕ) (f : SparseJLTOutcome m n s → ℝ) :
    (∫ ω, f ω ∂sparseJLTMeasure m n s) =
      (∑ ω, f ω) / (Fintype.card (SparseJLTOutcome m n s) : ℝ) := by
  by_cases hne : Nonempty (SparseJLTOutcome m n s)
  · have : IsProbabilityMeasure (sparseJLTMeasure m n s) := inferInstance
    rw [integral_fintype .of_finite]
    have hterm :
        ∀ ω : SparseJLTOutcome m n s,
          (sparseJLTMeasure m n s).real {ω} • f ω =
            (Fintype.card (SparseJLTOutcome m n s) : ℝ)⁻¹ * f ω := by
      intro ω
      rw [measureReal_def, sparseJLTMeasure_apply_singleton, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, smul_eq_mul]
    simp_rw [hterm, ← Finset.mul_sum, div_eq_inv_mul]
  · have hemp : IsEmpty (SparseJLTOutcome m n s) := not_nonempty_iff.mp hne
    simp [sparseJLTMeasure, Measure.uniformOfFinset]

/-! ### Rademacher Signs, Row-Selection Indicators, Matrix `A(ω)`, and Quadratic Form -/

/-- Rademacher sign value in `{-1, 1} ⊂ ℝ` corresponding to a Boolean outcome. -/
def rademacherVal (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Definitional unfolding of `rademacherVal`. -/
theorem rademacherVal_def (b : Bool) : rademacherVal b = if b then 1 else -1 :=
  rfl

@[simp]
theorem rademacherVal_true : rademacherVal true = 1 :=
  rfl

@[simp]
theorem rademacherVal_false : rademacherVal false = -1 :=
  rfl

@[simp]
theorem rademacherVal_sq (b : Bool) : rademacherVal b ^ 2 = 1 := by
  cases b <;> norm_num

@[simp]
theorem abs_rademacherVal (b : Bool) : |rademacherVal b| = 1 := by
  cases b <;> norm_num

@[simp]
theorem rademacherVal_not (b : Bool) : rademacherVal (!b) = -rademacherVal b := by
  cases b <;> norm_num

/-- Row-selection indicator `η_{k,j}(ω) ∈ {0, 1}` recording whether row `k` belongs to the
support of column `j`. -/
def rowSelected {m n s : ℕ} (ω : SparseJLTOutcome m n s) (k : Fin m) (j : Fin n) : ℝ :=
  if k ∈ (ω.support j).1 then 1 else 0

/-- Definitional unfolding of `rowSelected`. -/
theorem rowSelected_def {m n s : ℕ} (ω : SparseJLTOutcome m n s) (k : Fin m) (j : Fin n) :
    rowSelected ω k j = if k ∈ (ω.support j).1 then 1 else 0 :=
  rfl

@[simp]
theorem rowSelected_of_mem {m n s : ℕ} {ω : SparseJLTOutcome m n s} {k : Fin m} {j : Fin n}
    (hk : k ∈ (ω.support j).1) :
    rowSelected ω k j = 1 := by
  simp [rowSelected_def, hk]

@[simp]
theorem rowSelected_of_notMem {m n s : ℕ} {ω : SparseJLTOutcome m n s} {k : Fin m} {j : Fin n}
    (hk : k ∉ (ω.support j).1) :
    rowSelected ω k j = 0 := by
  simp [rowSelected_def, hk]

/-- Dichotomy `rowSelected ω k j = 0 ∨ rowSelected ω k j = 1`. -/
theorem rowSelected_eq_zero_or_one {m n s : ℕ} (ω : SparseJLTOutcome m n s)
    (k : Fin m) (j : Fin n) :
    rowSelected ω k j = 0 ∨ rowSelected ω k j = 1 := by
  by_cases hk : k ∈ (ω.support j).1
  · exact Or.inr (rowSelected_of_mem hk)
  · exact Or.inl (rowSelected_of_notMem hk)

@[simp]
theorem rowSelected_sq {m n s : ℕ} (ω : SparseJLTOutcome m n s) (k : Fin m) (j : Fin n) :
    rowSelected ω k j ^ 2 = rowSelected ω k j := by
  unfold rowSelected
  split_ifs <;> norm_num

/-- Nonnegativity of the row-selection indicator `rowSelected ω k j`. -/
theorem rowSelected_nonneg {m n s : ℕ} (ω : SparseJLTOutcome m n s) (k : Fin m) (j : Fin n) :
    0 ≤ rowSelected ω k j := by
  unfold rowSelected
  split_ifs <;> norm_num

/-- Upper bound `rowSelected ω k j ≤ 1`. -/
theorem rowSelected_le_one {m n s : ℕ} (ω : SparseJLTOutcome m n s) (k : Fin m) (j : Fin n) :
    rowSelected ω k j ≤ 1 := by
  unfold rowSelected
  split_ifs <;> norm_num

/-- Each column `j` has exactly `s` selected rows: `∑ k, η_{k,j}(ω) = s`. -/
theorem sum_rowSelected_col {m n s : ℕ} (ω : SparseJLTOutcome m n s) (j : Fin n) :
    ∑ k : Fin m, rowSelected ω k j = (s : ℝ) := by
  simp only [rowSelected, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Nat.cast_inj.mpr (ω.support j).2

/-- The `m × n` sparse Johnson-Lindenstrauss projection matrix `A(ω)` with entries
`(1 / √s) * η_{k,j}(ω) * r_{k,j}(ω)`. -/
noncomputable def sparseJLTMatrix {m n : ℕ} (s : ℕ) (ω : SparseJLTOutcome m n s) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun k j ↦ (1 / Real.sqrt (s : ℝ)) * rowSelected ω k j * rademacherVal (ω.sign k j)

@[simp]
theorem sparseJLTMatrix_apply {m n : ℕ} (s : ℕ) (ω : SparseJLTOutcome m n s)
    (k : Fin m) (j : Fin n) :
    sparseJLTMatrix s ω k j =
      (1 / Real.sqrt (s : ℝ)) * rowSelected ω k j * rademacherVal (ω.sign k j) :=
  rfl

/-- Squared entry identity `A(ω)_{k,j}² = (1 / s) * η_{k,j}(ω)`. -/
theorem sparseJLTMatrix_sq {m n : ℕ} (s : ℕ) (ω : SparseJLTOutcome m n s)
    (k : Fin m) (j : Fin n) :
    sparseJLTMatrix s ω k j ^ 2 = (1 / (s : ℝ)) * rowSelected ω k j := by
  rw [sparseJLTMatrix_apply]
  calc
    ((1 / Real.sqrt (s : ℝ)) * rowSelected ω k j * rademacherVal (ω.sign k j)) ^ 2
        = (1 / (Real.sqrt (s : ℝ)) ^ 2) * rowSelected ω k j ^ 2 *
            rademacherVal (ω.sign k j) ^ 2 := by ring
    _ = (1 / (s : ℝ)) * rowSelected ω k j * 1 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg s), rowSelected_sq, rademacherVal_sq]
    _ = (1 / (s : ℝ)) * rowSelected ω k j := mul_one _

/-- Every column of `A(ω)` is unit-normalized in `ℓ²` whenever `1 ≤ s`. -/
theorem sum_sq_sparseJLTMatrix_col {m n s : ℕ} (hs : 1 ≤ s) (ω : SparseJLTOutcome m n s)
    (j : Fin n) :
    ∑ k : Fin m, sparseJLTMatrix s ω k j ^ 2 = 1 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  simp_rw [sparseJLTMatrix_sq, ← Finset.mul_sum, sum_rowSelected_col]
  exact one_div_mul_cancel hs_pos.ne'

/-- The sparse Johnson-Lindenstrauss linear map
`Φ_{A(ω)} : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)`. -/
noncomputable def sparseJLTLinearMap {m n : ℕ} (s : ℕ) (ω : SparseJLTOutcome m n s) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun x := WithLp.toLp 2 fun k : Fin m ↦ ∑ j : Fin n, sparseJLTMatrix s ω k j * x j
  map_add' x y := by
    ext k
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext k
    simp [Finset.mul_sum, mul_left_comm]

@[simp]
theorem sparseJLTLinearMap_apply {m n : ℕ} (s : ℕ) (ω : SparseJLTOutcome m n s)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin m) :
    sparseJLTLinearMap s ω x k = ∑ j : Fin n, sparseJLTMatrix s ω k j * x j :=
  rfl

/-- Row-wise off-diagonal quadratic form
`xᵀ B_k(ω) x = (1 / s) ∑_{i ≠ j} x_i x_j η_{k,i}(ω) η_{k,j}(ω) r_{k,i}(ω) r_{k,j}(ω)`. -/
noncomputable def rowOffDiagQuad {m n : ℕ} (s : ℕ) (ω : SparseJLTOutcome m n s)
    (k : Fin m) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (s : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
    if i ≠ j then
      x i * x j * rowSelected ω k i * rowSelected ω k j *
        rademacherVal (ω.sign k i) * rademacherVal (ω.sign k j)
    else 0

/-- Definitional unfolding of `rowOffDiagQuad`. -/
theorem rowOffDiagQuad_def {m n : ℕ} (s : ℕ) (ω : SparseJLTOutcome m n s)
    (k : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    rowOffDiagQuad s ω k x =
      (1 / (s : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then
          x i * x j * rowSelected ω k i * rowSelected ω k j *
            rademacherVal (ω.sign k i) * rademacherVal (ω.sign k j)
        else 0 :=
  rfl

private lemma row_sq_decomp {m n : ℕ} (s : ℕ) (ω : SparseJLTOutcome m n s)
    (k : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin n, sparseJLTMatrix s ω k j * x j) ^ 2 =
      (∑ i : Fin n, sparseJLTMatrix s ω k i ^ 2 * x i ^ 2) + rowOffDiagQuad s ω k x := by
  have hsplit :
      ∀ i j : Fin n,
        (sparseJLTMatrix s ω k i * x i) * (sparseJLTMatrix s ω k j * x j) =
          (if i = j then sparseJLTMatrix s ω k i ^ 2 * x i ^ 2 else 0) +
            (if i ≠ j then
              (1 / (s : ℝ)) *
                (x i * x j * rowSelected ω k i * rowSelected ω k j *
                  rademacherVal (ω.sign k i) * rademacherVal (ω.sign k j))
            else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ne_eq, not_true_eq_false, add_zero]
      ring
    · simp only [hij, ↓reduceIte, ne_eq, not_false_eq_true, zero_add, sparseJLTMatrix_apply]
      have hsq : (1 / Real.sqrt (s : ℝ)) * (1 / Real.sqrt (s : ℝ)) = 1 / (s : ℝ) := by
        rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (Nat.cast_nonneg s)]
      calc
        ((1 / Real.sqrt (s : ℝ)) * rowSelected ω k i * rademacherVal (ω.sign k i) * x i) *
            ((1 / Real.sqrt (s : ℝ)) * rowSelected ω k j * rademacherVal (ω.sign k j) * x j)
            = ((1 / Real.sqrt (s : ℝ)) * (1 / Real.sqrt (s : ℝ))) *
                (x i * x j * rowSelected ω k i * rowSelected ω k j *
                  rademacherVal (ω.sign k i) * rademacherVal (ω.sign k j)) := by ring
        _ = (1 / (s : ℝ)) *
              (x i * x j * rowSelected ω k i * rowSelected ω k j *
                rademacherVal (ω.sign k i) * rademacherVal (ω.sign k j)) := by rw [hsq]
  rw [sq, Fintype.sum_mul_sum]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · simp
  · simp_rw [rowOffDiagQuad, Finset.mul_sum, mul_ite, mul_zero]

/-- Exact distortion decomposition `‖Φ_{A(ω)} x‖² - ‖x‖² = ∑_k xᵀ B_k(ω) x` for `1 ≤ s`. -/
theorem norm_sq_sparseJLTLinearMap_sub {m n s : ℕ} (hs : 1 ≤ s) (ω : SparseJLTOutcome m n s)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖sparseJLTLinearMap s ω x‖ ^ 2 - ‖x‖ ^ 2 = ∑ k : Fin m, rowOffDiagQuad s ω k x := by
  have hnorm_y :
      ‖sparseJLTLinearMap s ω x‖ ^ 2 =
        ∑ k : Fin m, (∑ j : Fin n, sparseJLTMatrix s ω k j * x j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sparseJLTLinearMap_apply]
  have hnorm_x : ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hdiag :
      (∑ k : Fin m, ∑ i : Fin n, sparseJLTMatrix s ω k i ^ 2 * x i ^ 2) = ‖x‖ ^ 2 := by
    rw [Finset.sum_comm, hnorm_x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, sum_sq_sparseJLTMatrix_col hs ω i, one_mul]
  rw [hnorm_y]
  simp_rw [row_sq_decomp s ω _ x, Finset.sum_add_distrib]
  rw [hdiag, add_sub_cancel_left]

/-! ### I.i.d. Bernoulli-Rademacher Row Surrogate Model -/

/-- Sample space `{0, 1}^n × {-1, 1}^n` for a single row of the independent Bernoulli-Rademacher
surrogate matrix. -/
structure RowSurrogateOutcome (n : ℕ) where
  /-- Independent `Bernoulli(p)` activation indicators for coordinates `i : Fin n`. -/
  active : Fin n → Bool
  /-- Independent uniform Rademacher sign bits for coordinates `i : Fin n`. -/
  sign : Fin n → Bool
  deriving DecidableEq

/-- Equivalence between `RowSurrogateOutcome n` and `(Fin n → Bool) × (Fin n → Bool)`. -/
def rowSurrogateOutcomeEquiv (n : ℕ) :
    RowSurrogateOutcome n ≃ (Fin n → Bool) × (Fin n → Bool) where
  toFun ω := (ω.active, ω.sign)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem rowSurrogateOutcomeEquiv_apply (n : ℕ) (ω : RowSurrogateOutcome n) :
    rowSurrogateOutcomeEquiv n ω = (ω.active, ω.sign) :=
  rfl

@[simp]
theorem rowSurrogateOutcomeEquiv_symm_apply (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    (rowSurrogateOutcomeEquiv n).symm p = ⟨p.1, p.2⟩ :=
  rfl

instance instFintypeRowSurrogateOutcome (n : ℕ) : Fintype (RowSurrogateOutcome n) :=
  Fintype.ofEquiv _ (rowSurrogateOutcomeEquiv n).symm

instance instNonemptyRowSurrogateOutcome (n : ℕ) : Nonempty (RowSurrogateOutcome n) :=
  ⟨⟨fun _ ↦ false, fun _ ↦ true⟩⟩

instance instMeasurableSpaceRowSurrogateOutcome (n : ℕ) :
    MeasurableSpace (RowSurrogateOutcome n) :=
  ⊤

instance instDiscreteMeasurableSpaceRowSurrogateOutcome (n : ℕ) :
    DiscreteMeasurableSpace (RowSurrogateOutcome n) :=
  ⟨fun _ ↦ trivial⟩

private lemma sum_rowSurrogateWeight (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    ∑ ω : RowSurrogateOutcome n,
        (∏ i : Fin n, if ω.active i then p else 1 - p) * ((1 / 2 : ℝ≥0) ^ n) =
      1 := by
  refine (Fintype.sum_equiv (rowSurrogateOutcomeEquiv n) _
    (fun q : (Fin n → Bool) × (Fin n → Bool) ↦
      (∏ i : Fin n, if q.1 i then p else 1 - p) * ((1 / 2 : ℝ≥0) ^ n))
    (fun _ ↦ rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  have hinner :
      ∀ a : Fin n → Bool,
        (∑ _b : Fin n → Bool,
            (∏ i : Fin n, if a i then p else 1 - p) * ((1 / 2 : ℝ≥0) ^ n)) =
          (∏ i : Fin n, if a i then p else 1 - p) *
            (∑ _b : Fin n → Bool, ((1 / 2 : ℝ≥0) ^ n)) := fun a ↦ by
    rw [← Finset.mul_sum]
  simp_rw [hinner, ← Finset.sum_mul]
  have hbern : ∑ a : Fin n → Bool, ∏ i : Fin n, (if a i then p else 1 - p) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ if b then p else 1 - p)]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    split_ifs <;> simp_all [add_tsub_cancel_of_le hp]
  have hrad : ∑ _s : Fin n → Bool, ((1 / 2 : ℝ≥0) ^ n) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow]
    norm_num
  rw [hbern, hrad, mul_one]

/-- Product probability mass function on `RowSurrogateOutcome n` with independent
`Bernoulli(p)` activations and independent uniform Rademacher signs. -/
noncomputable def rowSurrogatePMF (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    PMF (RowSurrogateOutcome n) :=
  PMF.ofFintype
    (fun ω ↦
      (((∏ i : Fin n, if ω.active i then p else 1 - p) * ((1 / 2 : ℝ≥0) ^ n) : ℝ≥0) : ℝ≥0∞))
    (by exact_mod_cast sum_rowSurrogateWeight n p hp)

@[simp]
theorem rowSurrogatePMF_apply (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) (ω : RowSurrogateOutcome n) :
    rowSurrogatePMF n p hp ω =
      (((∏ i : Fin n, if ω.active i then p else 1 - p) * ((1 / 2 : ℝ≥0) ^ n) : ℝ≥0) : ℝ≥0∞) :=
  rfl

/-- Probability measure on `RowSurrogateOutcome n` induced by `rowSurrogatePMF n p hp`. -/
noncomputable def rowSurrogateMeasure (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    Measure (RowSurrogateOutcome n) :=
  (rowSurrogatePMF n p hp).toMeasure

/-- Definitional unfolding of `rowSurrogateMeasure`. -/
theorem rowSurrogateMeasure_def (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    rowSurrogateMeasure n p hp = (rowSurrogatePMF n p hp).toMeasure :=
  rfl

@[simp]
theorem rowSurrogateMeasure_apply_singleton (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (ω : RowSurrogateOutcome n) :
    rowSurrogateMeasure n p hp {ω} = rowSurrogatePMF n p hp ω := by
  rw [rowSurrogateMeasure_def, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton ω)]

instance instIsProbabilityMeasureRowSurrogateMeasure (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    IsProbabilityMeasure (rowSurrogateMeasure n p hp) :=
  PMF.toMeasure.isProbabilityMeasure (rowSurrogatePMF n p hp)

/-- Expectation formula under `rowSurrogateMeasure n p hp` as an explicit weighted finite sum. -/
theorem integral_rowSurrogateMeasure (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (f : RowSurrogateOutcome n → ℝ) :
    (∫ ω, f ω ∂rowSurrogateMeasure n p hp) =
      ∑ ω : RowSurrogateOutcome n,
        ((∏ i : Fin n, if ω.active i then (p : ℝ) else 1 - (p : ℝ)) * (1 / 2 : ℝ) ^ n) *
          f ω := by
  rw [rowSurrogateMeasure, PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [rowSurrogatePMF_apply, ENNReal.coe_toReal, smul_eq_mul]
  congr 1
  push_cast
  congr 1
  congr 1
  ext i
  split_ifs <;> simp [NNReal.coe_sub hp]

/-- Product probability measure of `m` i.i.d. surrogate rows in `Fin m → RowSurrogateOutcome n`. -/
noncomputable def iidRowSurrogateMeasure (m n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    Measure (Fin m → RowSurrogateOutcome n) :=
  Measure.pi fun _ : Fin m ↦ rowSurrogateMeasure n p hp

/-- Definitional unfolding of `iidRowSurrogateMeasure`. -/
theorem iidRowSurrogateMeasure_def (m n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    iidRowSurrogateMeasure m n p hp = Measure.pi fun _ : Fin m ↦ rowSurrogateMeasure n p hp :=
  rfl

instance instIsProbabilityMeasureIidRowSurrogateMeasure (m n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    IsProbabilityMeasure (iidRowSurrogateMeasure m n p hp) := by
  unfold iidRowSurrogateMeasure
  infer_instance

/-- Single-row quadratic form `Z(ω) = ∑_{i ≠ j} x_i x_j η_i η_j r_i r_j` for the surrogate
row model. -/
def singleRowZ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ω : RowSurrogateOutcome n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i ≠ j then
      x i * x j * (if ω.active i then (1 : ℝ) else 0) *
        (if ω.active j then (1 : ℝ) else 0) *
        rademacherVal (ω.sign i) * rademacherVal (ω.sign j)
    else 0

/-- Definitional unfolding of `singleRowZ`. -/
theorem singleRowZ_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (ω : RowSurrogateOutcome n) :
    singleRowZ x ω =
      ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j then
          x i * x j * (if ω.active i then (1 : ℝ) else 0) *
            (if ω.active j then (1 : ℝ) else 0) *
            rademacherVal (ω.sign i) * rademacherVal (ω.sign j)
        else 0 :=
  rfl

/-- The row quadratic forms `ω ↦ singleRowZ x (ω k)` for `k : Fin m` are mutually independent
under `iidRowSurrogateMeasure m n p hp`. -/
theorem iIndepFun_singleRowZ (m n : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ProbabilityTheory.iIndepFun
      (fun (k : Fin m) (ω : Fin m → RowSurrogateOutcome n) ↦ singleRowZ x (ω k))
      (iidRowSurrogateMeasure m n p hp) :=
  ProbabilityTheory.iIndepFun_pi fun _ ↦ (Measurable.of_discrete (f := singleRowZ x)).aemeasurable

/-- Moment-generating function factorization for the scaled sum of `m` i.i.d. row quadratic
forms: `𝔼[exp(t · (Z₁ + ⋯ + Z_m) / s)] = (𝔼[exp((t / s) · Z)])^m`. -/
theorem mgf_sum_singleRowZ_div (m n s : ℕ) (p : ℝ≥0) (hp : p ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ProbabilityTheory.mgf
        (fun ω : Fin m → RowSurrogateOutcome n ↦ (∑ k : Fin m, singleRowZ x (ω k)) / (s : ℝ))
        (iidRowSurrogateMeasure m n p hp) t =
      (ProbabilityTheory.mgf (singleRowZ x) (rowSurrogateMeasure n p hp) (t / (s : ℝ))) ^ m := by
  have hdiv :
      (fun ω : Fin m → RowSurrogateOutcome n ↦ (∑ k : Fin m, singleRowZ x (ω k)) / (s : ℝ)) =
        fun ω ↦ (s : ℝ)⁻¹ * ∑ k : Fin m, singleRowZ x (ω k) := by
    ext ω
    rw [div_eq_inv_mul]
  have hsum_fn :
      (fun ω : Fin m → RowSurrogateOutcome n ↦ ∑ k : Fin m, singleRowZ x (ω k)) =
        ∑ k : Fin m, fun ω ↦ singleRowZ x (ω k) := by
    ext ω
    simp
  have hmeas :
      ∀ k : Fin m,
        Measurable (fun ω : Fin m → RowSurrogateOutcome n ↦ singleRowZ x (ω k)) := fun k ↦
    (Measurable.of_discrete (f := singleRowZ x)).comp (measurable_pi_apply k)
  rw [hdiv, ProbabilityTheory.mgf_const_mul, inv_mul_eq_div, hsum_fn,
    (iIndepFun_singleRowZ m n p hp x).mgf_sum hmeas Finset.univ]
  have hmarg :
      ∀ k : Fin m,
        ProbabilityTheory.mgf (fun ω : Fin m → RowSurrogateOutcome n ↦ singleRowZ x (ω k))
            (iidRowSurrogateMeasure m n p hp) (t / (s : ℝ)) =
          ProbabilityTheory.mgf (singleRowZ x) (rowSurrogateMeasure n p hp) (t / (s : ℝ)) := by
    intro k
    have hmap :
        (iidRowSurrogateMeasure m n p hp).map (Function.eval k) = rowSurrogateMeasure n p hp :=
      (MeasureTheory.measurePreserving_eval
        (μ := fun _ : Fin m ↦ rowSurrogateMeasure n p hp) k).map_eq
    rw [← hmap]
    exact (ProbabilityTheory.mgf_map
      (Y := fun ω : Fin m → RowSurrogateOutcome n ↦ ω k) (X := singleRowZ x)
      (measurable_pi_apply k).aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
  simp_rw [hmarg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Papers.arxiv_2407_14518
