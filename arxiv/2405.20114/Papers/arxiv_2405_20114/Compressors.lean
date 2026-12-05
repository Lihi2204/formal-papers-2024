module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yuan Gao, Sebastian U.
   Stich, "Towards Faster Decentralized Stochastic Optimization with Communication Compression",
   arXiv:2405.20114 (v1), https://arxiv.org/abs/2405.20114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20114.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Contractive Communication Compressors, Top-1, and Rand-1

Formalization in Lean with standard Lean axioms of contractive compression operators from
`arXiv:2405.20114v1`: column-wise matrix compression, single-step and trajectory-adapted `L^2(μ)`
contractive compressors, deterministic Top-1 sparsification, and randomized Rand-1 sparsification.

## Main declarations

* `Papers.arxiv_2405_20114.compressMatrix`: column-wise application of client compressors to
  a matrix `X ∈ ℝ^{d × n}`.
* `IsSingleContractiveCompressor`: Definition 1 for a single compressor `C : Ω → ℝ^d → ℝ^d`.
* `Papers.arxiv_2405_20114.IsAdaptedContractiveCompressor`,
  `Papers.arxiv_2405_20114.IsContractiveCompressor`: adapted and unconditional trajectory-level
  `α`-contractive compressors on `L^2(μ)`.
* `Papers.arxiv_2405_20114.topOneCompressor`,
  `Papers.arxiv_2405_20114.isContractiveCompressor_topOneCompressor`: deterministic Top-1
  coordinate compressor satisfying `IsContractiveCompressor` with `α = 1 / d`.
* `Papers.arxiv_2405_20114.randOneCompressor`,
  `Papers.arxiv_2405_20114.isAdaptedContractiveCompressor_randOneCompressor`: randomized Rand-1
  coordinate compressor satisfying `IsAdaptedContractiveCompressor` with `α = 1 / d`.

## Source correspondence

* Section 2, Definition 1:
  `IsSingleContractiveCompressor`, `IsAdaptedContractiveCompressor`, `IsContractiveCompressor`,
  `topOneCompressor`, `randOneCompressor`.
* Section 3.1 (Notation): `compressMatrix`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2405_20114

section MatrixCompression

variable {d n : ℕ} {Ω : Type*}

/-- Column-wise application of client compression operators `C i ω` to `X ∈ ℝ^{d × n}`. -/
def compressMatrix (C : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  ofCols (fun i ↦ C i ω (colVec X i))

/-- Defining formula for `compressMatrix`. -/
theorem compressMatrix_def
    (C : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (X : Matrix (Fin d) (Fin n) ℝ) :
    compressMatrix C ω X = ofCols (fun i ↦ C i ω (colVec X i)) := by rfl

/-- The `i`-th column of `compressMatrix C ω X` is `C i ω (colVec X i)`. -/
@[simp, grind =] theorem colVec_compressMatrix
    (C : Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : Ω) (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    colVec (compressMatrix C ω X) i = C i ω (colVec X i) := by simp [compressMatrix_def]

end MatrixCompression

section ContractiveCompressors

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

private lemma euclidean_norm_sq_eq {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

private lemma memLp_two_integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf

/-- A single (possibly randomized) compression operator `C : Ω → ℝ^d → ℝ^d` is `α`-contractive
(`0 < α ≤ 1`) with respect to `μ` if `∫ ω, ‖C ω x - x‖ ^ 2 ∂μ ≤ (1 - α) * ‖x‖ ^ 2` for all `x`. -/
def IsSingleContractiveCompressor
    (C : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧
    (∀ x : EuclideanSpace ℝ (Fin d), Integrable (fun ω ↦ ‖C ω x - x‖ ^ 2) μ) ∧
    ∀ x : EuclideanSpace ℝ (Fin d), (∫ ω, ‖C ω x - x‖ ^ 2 ∂μ) ≤ (1 - α) * ‖x‖ ^ 2

/-- Defining formula for `IsSingleContractiveCompressor`. -/
theorem isSingleContractiveCompressor_def
    (C : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (α : ℝ) :
    IsSingleContractiveCompressor C μ α =
      (0 < α ∧ α ≤ 1 ∧
        (∀ x : EuclideanSpace ℝ (Fin d), Integrable (fun ω ↦ ‖C ω x - x‖ ^ 2) μ) ∧
        ∀ x : EuclideanSpace ℝ (Fin d), (∫ ω, ‖C ω x - x‖ ^ 2 ∂μ) ≤ (1 - α) * ‖x‖ ^ 2) := by
  rfl

/-- Unfolding equivalence for `IsSingleContractiveCompressor`. -/
@[simp, grind =] theorem isSingleContractiveCompressor_iff
    {C : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ω} {α : ℝ} :
    IsSingleContractiveCompressor C μ α ↔
      0 < α ∧ α ≤ 1 ∧
        (∀ x : EuclideanSpace ℝ (Fin d), Integrable (fun ω ↦ ‖C ω x - x‖ ^ 2) μ) ∧
        ∀ x : EuclideanSpace ℝ (Fin d), (∫ ω, ‖C ω x - x‖ ^ 2 ∂μ) ≤ (1 - α) * ‖x‖ ^ 2 := by
  rfl

/-- An adapted trajectory family of `α`-contractive compression operators
`C : ℕ → Fin n → Ω → ℝ^d → ℝ^d` contracting `L^2(μ)` inputs satisfying `Adapted t`. -/
def IsAdaptedContractiveCompressor
    (C : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (Adapted : ℕ → (Ω → EuclideanSpace ℝ (Fin d)) → Prop) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧
    ∀ (t : ℕ) (i : Fin n) (Y : Ω → EuclideanSpace ℝ (Fin d)),
      MemLp Y 2 μ → Adapted t Y →
        MemLp (fun ω ↦ C t i ω (Y ω)) 2 μ ∧
          (∫ ω, ‖C t i ω (Y ω) - Y ω‖ ^ 2 ∂μ) ≤ (1 - α) * ∫ ω, ‖Y ω‖ ^ 2 ∂μ

/-- Defining formula for `IsAdaptedContractiveCompressor`. -/
theorem isAdaptedContractiveCompressor_def
    (C : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (Adapted : ℕ → (Ω → EuclideanSpace ℝ (Fin d)) → Prop) (α : ℝ) :
    IsAdaptedContractiveCompressor C μ Adapted α =
      (0 < α ∧ α ≤ 1 ∧
        ∀ (t : ℕ) (i : Fin n) (Y : Ω → EuclideanSpace ℝ (Fin d)),
          MemLp Y 2 μ → Adapted t Y →
            MemLp (fun ω ↦ C t i ω (Y ω)) 2 μ ∧
              (∫ ω, ‖C t i ω (Y ω) - Y ω‖ ^ 2 ∂μ) ≤ (1 - α) * ∫ ω, ‖Y ω‖ ^ 2 ∂μ) := by
  rfl

/-- Unfolding equivalence for `IsAdaptedContractiveCompressor`. -/
@[simp, grind =] theorem isAdaptedContractiveCompressor_iff
    {C : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ω} {Adapted : ℕ → (Ω → EuclideanSpace ℝ (Fin d)) → Prop} {α : ℝ} :
    IsAdaptedContractiveCompressor C μ Adapted α ↔
      0 < α ∧ α ≤ 1 ∧
        ∀ (t : ℕ) (i : Fin n) (Y : Ω → EuclideanSpace ℝ (Fin d)),
          MemLp Y 2 μ → Adapted t Y →
            MemLp (fun ω ↦ C t i ω (Y ω)) 2 μ ∧
              (∫ ω, ‖C t i ω (Y ω) - Y ω‖ ^ 2 ∂μ) ≤ (1 - α) * ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  rfl

/-- An unconditional `L^2(μ)`-lifted trajectory family of `α`-contractive compression operators
`C : ℕ → Fin n → Ω → ℝ^d → ℝ^d`. -/
def IsContractiveCompressor
    (C : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧
    ∀ (t : ℕ) (i : Fin n) (Y : Ω → EuclideanSpace ℝ (Fin d)),
      MemLp Y 2 μ →
        MemLp (fun ω ↦ C t i ω (Y ω)) 2 μ ∧
          (∫ ω, ‖C t i ω (Y ω) - Y ω‖ ^ 2 ∂μ) ≤ (1 - α) * ∫ ω, ‖Y ω‖ ^ 2 ∂μ

/-- Defining formula for `IsContractiveCompressor`. -/
theorem isContractiveCompressor_def
    (C : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : Measure Ω) (α : ℝ) :
    IsContractiveCompressor C μ α =
      (0 < α ∧ α ≤ 1 ∧
        ∀ (t : ℕ) (i : Fin n) (Y : Ω → EuclideanSpace ℝ (Fin d)),
          MemLp Y 2 μ →
            MemLp (fun ω ↦ C t i ω (Y ω)) 2 μ ∧
              (∫ ω, ‖C t i ω (Y ω) - Y ω‖ ^ 2 ∂μ) ≤ (1 - α) * ∫ ω, ‖Y ω‖ ^ 2 ∂μ) := by
  rfl

/-- Unfolding equivalence for `IsContractiveCompressor`. -/
@[simp, grind =] theorem isContractiveCompressor_iff
    {C : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ω} {α : ℝ} :
    IsContractiveCompressor C μ α ↔
      0 < α ∧ α ≤ 1 ∧
        ∀ (t : ℕ) (i : Fin n) (Y : Ω → EuclideanSpace ℝ (Fin d)),
          MemLp Y 2 μ →
            MemLp (fun ω ↦ C t i ω (Y ω)) 2 μ ∧
              (∫ ω, ‖C t i ω (Y ω) - Y ω‖ ^ 2 ∂μ) ≤ (1 - α) * ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  rfl

namespace IsAdaptedContractiveCompressor

variable {C : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {μ : Measure Ω} {Adapted : ℕ → (Ω → EuclideanSpace ℝ (Fin d)) → Prop} {α : ℝ}

/-- The compression parameter `α` is strictly positive. -/
theorem alpha_pos (hC : IsAdaptedContractiveCompressor C μ Adapted α) : 0 < α :=
  (isAdaptedContractiveCompressor_iff.1 hC).1

/-- The compression parameter `α` is at most `1`. -/
theorem alpha_le_one (hC : IsAdaptedContractiveCompressor C μ Adapted α) : α ≤ 1 :=
  (isAdaptedContractiveCompressor_iff.1 hC).2.1

/-- The contraction factor `1 - α` is nonnegative. -/
theorem one_sub_alpha_nonneg (hC : IsAdaptedContractiveCompressor C μ Adapted α) : 0 ≤ 1 - α :=
  sub_nonneg.2 hC.alpha_le_one

/-- `C t i` preserves `MemLp · 2 μ` on adapted `L^2(μ)` inputs. -/
theorem memLp (hC : IsAdaptedContractiveCompressor C μ Adapted α) (t : ℕ) (i : Fin n)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : MemLp Y 2 μ) (haY : Adapted t Y) :
    MemLp (fun ω ↦ C t i ω (Y ω)) 2 μ :=
  ((isAdaptedContractiveCompressor_iff.1 hC).2.2 t i Y hY haY).1

/-- Expected squared error contraction for `C t i` on adapted `Y ∈ L^2(μ)`. -/
theorem integral_norm_sub_sq_le (hC : IsAdaptedContractiveCompressor C μ Adapted α)
    (t : ℕ) (i : Fin n) {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : MemLp Y 2 μ)
    (haY : Adapted t Y) :
    (∫ ω, ‖C t i ω (Y ω) - Y ω‖ ^ 2 ∂μ) ≤ (1 - α) * ∫ ω, ‖Y ω‖ ^ 2 ∂μ :=
  ((isAdaptedContractiveCompressor_iff.1 hC).2.2 t i Y hY haY).2

/-- On a probability space, if deterministic constants satisfy `Adapted t`, every component
`C t i` is an `IsSingleContractiveCompressor`. -/
theorem isSingleContractiveCompressor [IsProbabilityMeasure μ]
    (hC : IsAdaptedContractiveCompressor C μ Adapted α)
    (hconst : ∀ (t : ℕ) (x : EuclideanSpace ℝ (Fin d)), Adapted t (fun _ : Ω ↦ x))
    (t : ℕ) (i : Fin n) :
    IsSingleContractiveCompressor (C t i) μ α := by
  refine isSingleContractiveCompressor_iff.2 ⟨hC.alpha_pos, hC.alpha_le_one, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hY : MemLp (fun _ : Ω ↦ x) 2 μ := memLp_const x
    exact memLp_two_integrable_norm_sq ((hC.memLp t i hY (hconst t x)).sub hY)
  · have hY : MemLp (fun _ : Ω ↦ x) 2 μ := memLp_const x
    simpa [integral_const] using hC.integral_norm_sub_sq_le t i hY (hconst t x)

/-- Column-wise matrix compression preserves column `MemLp · 2 μ` on adapted matrices. -/
theorem memLp_colVec_compressMatrix (hC : IsAdaptedContractiveCompressor C μ Adapted α) (t : ℕ)
    {Y : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hY : ∀ i : Fin n, MemLp (fun ω ↦ colVec (Y ω) i) 2 μ)
    (haY : ∀ i : Fin n, Adapted t (fun ω ↦ colVec (Y ω) i)) (i : Fin n) :
    MemLp (fun ω ↦ colVec (compressMatrix (C t) ω (Y ω)) i) 2 μ := by
  simpa only [colVec_compressMatrix] using hC.memLp t i (hY i) (haY i)

/-- Expected Frobenius squared contraction for `compressMatrix` on adapted random matrices. -/
theorem integral_frobenius_norm_compressMatrix_sub_sq_le
    (hC : IsAdaptedContractiveCompressor C μ Adapted α) (t : ℕ)
    {Y : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hY : ∀ i : Fin n, MemLp (fun ω ↦ colVec (Y ω) i) 2 μ)
    (haY : ∀ i : Fin n, Adapted t (fun ω ↦ colVec (Y ω) i)) :
    (∫ ω, ‖compressMatrix (C t) ω (Y ω) - Y ω‖ ^ 2 ∂μ) ≤ (1 - α) * ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  have hint_lhs : ∀ i : Fin n,
      Integrable (fun ω ↦ ‖C t i ω (colVec (Y ω) i) - colVec (Y ω) i‖ ^ 2) μ :=
    fun i ↦ memLp_two_integrable_norm_sq ((hC.memLp t i (hY i) (haY i)).sub (hY i))
  have hint_rhs : ∀ i : Fin n, Integrable (fun ω ↦ ‖colVec (Y ω) i‖ ^ 2) μ :=
    fun i ↦ memLp_two_integrable_norm_sq (hY i)
  have hlhs : (∫ ω, ‖compressMatrix (C t) ω (Y ω) - Y ω‖ ^ 2 ∂μ) =
      ∑ i : Fin n, ∫ ω, ‖C t i ω (colVec (Y ω) i) - colVec (Y ω) i‖ ^ 2 ∂μ := by
    simp_rw [frobenius_norm_sq_eq_sum_colVec, colVec_sub, colVec_compressMatrix]
    exact integral_finsetSum Finset.univ fun i _ ↦ hint_lhs i
  have hrhs : (∫ ω, ‖Y ω‖ ^ 2 ∂μ) = ∑ i : Fin n, ∫ ω, ‖colVec (Y ω) i‖ ^ 2 ∂μ := by
    simp_rw [frobenius_norm_sq_eq_sum_colVec]
    exact integral_finsetSum Finset.univ fun i _ ↦ hint_rhs i
  rw [hlhs, hrhs, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hC.integral_norm_sub_sq_le t i (hY i) (haY i)

end IsAdaptedContractiveCompressor

namespace IsContractiveCompressor

variable {C : ℕ → Fin n → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {μ : Measure Ω} {α : ℝ}

/-- Every unconditional `IsContractiveCompressor` satisfies `IsAdaptedContractiveCompressor`
for any adaptedness predicate `Adapted`. -/
theorem isAdaptedContractiveCompressor (hC : IsContractiveCompressor C μ α)
    (Adapted : ℕ → (Ω → EuclideanSpace ℝ (Fin d)) → Prop) :
    IsAdaptedContractiveCompressor C μ Adapted α := by
  have h := isContractiveCompressor_iff.1 hC
  exact isAdaptedContractiveCompressor_iff.2
    ⟨h.1, h.2.1, fun t i Y hY _ ↦ h.2.2 t i Y hY⟩

/-- The compression parameter `α` is strictly positive. -/
theorem alpha_pos (hC : IsContractiveCompressor C μ α) : 0 < α :=
  (isContractiveCompressor_iff.1 hC).1

/-- The compression parameter `α` is at most `1`. -/
theorem alpha_le_one (hC : IsContractiveCompressor C μ α) : α ≤ 1 :=
  (isContractiveCompressor_iff.1 hC).2.1

/-- The contraction factor `1 - α` is nonnegative. -/
theorem one_sub_alpha_nonneg (hC : IsContractiveCompressor C μ α) : 0 ≤ 1 - α :=
  sub_nonneg.2 hC.alpha_le_one

/-- `C t i` preserves `MemLp · 2 μ`. -/
theorem memLp (hC : IsContractiveCompressor C μ α) (t : ℕ) (i : Fin n)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : MemLp Y 2 μ) :
    MemLp (fun ω ↦ C t i ω (Y ω)) 2 μ :=
  ((isContractiveCompressor_iff.1 hC).2.2 t i Y hY).1

/-- Expected squared error contraction for `C t i` on `Y ∈ L^2(μ)`. -/
theorem integral_norm_sub_sq_le (hC : IsContractiveCompressor C μ α) (t : ℕ) (i : Fin n)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY : MemLp Y 2 μ) :
    (∫ ω, ‖C t i ω (Y ω) - Y ω‖ ^ 2 ∂μ) ≤ (1 - α) * ∫ ω, ‖Y ω‖ ^ 2 ∂μ :=
  ((isContractiveCompressor_iff.1 hC).2.2 t i Y hY).2

/-- On a probability space, every component `C t i` of an `IsContractiveCompressor` is an
`IsSingleContractiveCompressor`. -/
theorem isSingleContractiveCompressor [IsProbabilityMeasure μ]
    (hC : IsContractiveCompressor C μ α) (t : ℕ) (i : Fin n) :
    IsSingleContractiveCompressor (C t i) μ α :=
  (hC.isAdaptedContractiveCompressor (fun _ _ ↦ True)).isSingleContractiveCompressor
    (fun _ _ ↦ trivial) t i

/-- Column-wise matrix compression preserves column `MemLp · 2 μ`. -/
theorem memLp_colVec_compressMatrix (hC : IsContractiveCompressor C μ α) (t : ℕ)
    {Y : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hY : ∀ i : Fin n, MemLp (fun ω ↦ colVec (Y ω) i) 2 μ) (i : Fin n) :
    MemLp (fun ω ↦ colVec (compressMatrix (C t) ω (Y ω)) i) 2 μ :=
  (hC.isAdaptedContractiveCompressor (fun _ _ ↦ True)).memLp_colVec_compressMatrix t hY
    (fun _ ↦ trivial) i

/-- Expected Frobenius squared contraction for `compressMatrix`. -/
theorem integral_frobenius_norm_compressMatrix_sub_sq_le
    (hC : IsContractiveCompressor C μ α) (t : ℕ) {Y : Ω → Matrix (Fin d) (Fin n) ℝ}
    (hY : ∀ i : Fin n, MemLp (fun ω ↦ colVec (Y ω) i) 2 μ) :
    (∫ ω, ‖compressMatrix (C t) ω (Y ω) - Y ω‖ ^ 2 ∂μ) ≤ (1 - α) * ∫ ω, ‖Y ω‖ ^ 2 ∂μ :=
  (hC.isAdaptedContractiveCompressor
    (fun _ _ ↦ True)).integral_frobenius_norm_compressMatrix_sub_sq_le t hY (fun _ ↦ trivial)

end IsContractiveCompressor

end ContractiveCompressors

/-! ### Top-1 deterministic sparsification compressor -/

section TopOneCompressor

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Predicate that coordinate `i : Fin d` has maximal squared magnitude in `x`. -/
def isMaxCoord (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin d, (x j) ^ 2 ≤ (x i) ^ 2

/-- Defining formula for `isMaxCoord`. -/
theorem isMaxCoord_def (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    isMaxCoord i x = (∀ j : Fin d, (x j) ^ 2 ≤ (x i) ^ 2) := by rfl

/-- Unfolding equivalence for `isMaxCoord`. -/
@[simp, grind =] theorem isMaxCoord_iff {i : Fin d} {x : EuclideanSpace ℝ (Fin d)} :
    isMaxCoord i x ↔ ∀ j : Fin d, (x j) ^ 2 ≤ (x i) ^ 2 := by rfl

/-- Every vector in `EuclideanSpace ℝ (Fin d)` (`d ≠ 0`) has a coordinate of maximal squared
magnitude. -/
theorem exists_isMaxCoord [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ∃ i : Fin d, isMaxCoord i x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d ↦ (x j) ^ 2)
    Finset.univ_nonempty
  exact ⟨i, isMaxCoord_iff.2 fun j ↦ hi j (Finset.mem_univ j)⟩

/-- First coordinate index `i : Fin d` maximizing `(x i) ^ 2`. -/
def topOneIdx [NeZero d] (x : EuclideanSpace ℝ (Fin d)) : Fin d := by
  classical
  exact (Finset.univ.filter fun i : Fin d ↦ isMaxCoord i x).min'
    (let ⟨i, hi⟩ := exists_isMaxCoord x; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)

/-- The selected index `topOneIdx x` maximizes `(x j) ^ 2` over all `j : Fin d`. -/
theorem sq_le_sq_topOneIdx [NeZero d] (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (x j) ^ 2 ≤ (x (topOneIdx x)) ^ 2 := by
  classical
  have hmem := Finset.min'_mem (Finset.univ.filter fun i : Fin d ↦ isMaxCoord i x)
    (let ⟨i, hi⟩ := exists_isMaxCoord x; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)
  exact isMaxCoord_iff.1 (Finset.mem_filter.1 hmem).2 j

private def isFirstMaxCoord (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  isMaxCoord i x ∧ ∀ k : Fin d, k < i → ¬ isMaxCoord k x

private lemma topOneIdx_eq_iff [NeZero d] (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    topOneIdx x = i ↔ isFirstMaxCoord i x := by
  classical
  constructor
  · rintro rfl
    refine ⟨isMaxCoord_iff.2 (sq_le_sq_topOneIdx x), fun k hk hk_max ↦ ?_⟩
    have hle : topOneIdx x ≤ k :=
      Finset.min'_le _ k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk_max⟩)
    exact not_le_of_gt hk hle
  · rintro ⟨hi_max, hfirst⟩
    have hle : topOneIdx x ≤ i :=
      Finset.min'_le _ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi_max⟩)
    rcases hle.lt_or_eq with hlt | heq
    · exact False.elim (hfirst (topOneIdx x) hlt (isMaxCoord_iff.2 (sq_le_sq_topOneIdx x)))
    · exact heq

/-- The deterministic Top-1 coordinate compressor on `EuclideanSpace ℝ (Fin d)`, preserving the
first largest-magnitude coordinate of `x` and setting all other coordinates to `0`. -/
def topOneCompressor [NeZero d] (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ if j = topOneIdx x then x j else 0)

/-- Defining formula for `topOneCompressor`. -/
theorem topOneCompressor_def [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    topOneCompressor x =
      WithLp.toLp 2 (fun j : Fin d ↦ if j = topOneIdx x then x j else 0) := by rfl

/-- Coordinate evaluation of `topOneCompressor x`. -/
@[simp, grind =] theorem topOneCompressor_apply [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : topOneCompressor x j = if j = topOneIdx x then x j else 0 := by rfl

/-- Pythagorean identity `‖topOneCompressor x - x‖ ^ 2 + (x (topOneIdx x)) ^ 2 = ‖x‖ ^ 2`. -/
theorem norm_topOneCompressor_sub_sq_add [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ‖topOneCompressor x - x‖ ^ 2 + (x (topOneIdx x)) ^ 2 = ‖x‖ ^ 2 := by
  rw [euclidean_norm_sq_eq, euclidean_norm_sq_eq, ← Finset.sum_add_sum_compl {topOneIdx x}]
  have h1 : ∑ j ∈ ({topOneIdx x} : Finset (Fin d)), ((topOneCompressor x - x) j) ^ 2 = 0 := by
    simp
  have h2 : ∑ j ∈ ({topOneIdx x} : Finset (Fin d))ᶜ, ((topOneCompressor x - x) j) ^ 2 =
      ∑ j ∈ ({topOneIdx x} : Finset (Fin d))ᶜ, (x j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : j ≠ topOneIdx x := by simpa using hj
    simp [hj_ne]
  have h3 := (Finset.sum_add_sum_compl ({topOneIdx x} : Finset (Fin d))
    (fun j : Fin d ↦ (x j) ^ 2)).symm
  rw [Finset.sum_singleton] at h3
  linarith

/-- Squared norm of `topOneCompressor x` is `(x (topOneIdx x)) ^ 2`. -/
theorem norm_topOneCompressor_sq [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ‖topOneCompressor x‖ ^ 2 = (x (topOneIdx x)) ^ 2 := by
  rw [euclidean_norm_sq_eq, Finset.sum_eq_single (topOneIdx x)]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- `topOneCompressor` is norm-nonexpansive: `‖topOneCompressor x‖ ≤ ‖x‖`. -/
theorem norm_topOneCompressor_le [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ‖topOneCompressor x‖ ≤ ‖x‖ := by
  have hsq : ‖topOneCompressor x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_topOneCompressor_sq, ← norm_topOneCompressor_sub_sq_add x]
    linarith [sq_nonneg ‖topOneCompressor x - x‖]
  nlinarith [hsq, norm_nonneg (topOneCompressor x), norm_nonneg x]

/-- Pointwise contraction bound `‖topOneCompressor x - x‖ ^ 2 ≤ (1 - 1 / d) * ‖x‖ ^ 2`. -/
theorem norm_topOneCompressor_sub_sq_le [NeZero d] (x : EuclideanSpace ℝ (Fin d)) :
    ‖topOneCompressor x - x‖ ^ 2 ≤ (1 - 1 / (d : ℝ)) * ‖x‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hnorm_x : ‖x‖ ^ 2 ≤ (d : ℝ) * (x (topOneIdx x)) ^ 2 := by
    rw [euclidean_norm_sq_eq]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j : Fin d ↦ (x j) ^ 2)
      ((x (topOneIdx x)) ^ 2) (fun j _ ↦ sq_le_sq_topOneIdx x j)
  have hdiv : (1 / (d : ℝ)) * ‖x‖ ^ 2 ≤ (x (topOneIdx x)) ^ 2 := by
    rwa [one_div_mul_eq_div, div_le_iff₀' hd_pos]
  linarith [norm_topOneCompressor_sub_sq_add x]

/-- `topOneCompressor` is Borel measurable on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_topOneCompressor [NeZero d] : Measurable (topOneCompressor (d := d)) := by
  classical
  have h_isMax (i : Fin d) : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | isMaxCoord i x} := by
    have h_eq : {x : EuclideanSpace ℝ (Fin d) | isMaxCoord i x} =
        ⋂ j : Fin d, {x : EuclideanSpace ℝ (Fin d) | (x j) ^ 2 ≤ (x i) ^ 2} := by
      ext x; simp [isMaxCoord_iff]
    rw [h_eq]
    refine MeasurableSet.iInter fun j ↦ IsClosed.measurableSet ?_
    exact isClosed_le ((PiLp.continuous_apply 2 _ j).pow 2) ((PiLp.continuous_apply 2 _ i).pow 2)
  have h_first (i : Fin d) :
      MeasurableSet {x : EuclideanSpace ℝ (Fin d) | isFirstMaxCoord i x} := by
    have h_eq : {x : EuclideanSpace ℝ (Fin d) | isFirstMaxCoord i x} =
        {x | isMaxCoord i x} ∩
          ⋂ k : Fin d, (if k < i then {x : EuclideanSpace ℝ (Fin d) | isMaxCoord k x}ᶜ
            else Set.univ) := by
      ext x
      simp only [isFirstMaxCoord, mem_inter_iff, Set.mem_ofPred_eq, mem_iInter]
      refine and_congr_right' (forall_congr' fun k ↦ ?_)
      split_ifs with hk <;> simp [hk]
    rw [h_eq]
    refine (h_isMax i).inter (MeasurableSet.iInter fun k ↦ ?_)
    split_ifs
    · exact (h_isMax k).compl
    · exact MeasurableSet.univ
  have h_sum : topOneCompressor (d := d) = fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, if isFirstMaxCoord i x then
        WithLp.toLp 2 (fun j : Fin d ↦ if j = i then x j else 0)
      else 0 := by
    ext x j
    simp only [topOneCompressor_apply]
    change (if j = topOneIdx x then x j else 0) =
      (∑ i : Fin d, if isFirstMaxCoord i x then
        WithLp.toLp 2 (fun j : Fin d ↦ if j = i then x j else 0) else 0) j
    rw [Finset.sum_eq_single (topOneIdx x)]
    · have htrue : isFirstMaxCoord (topOneIdx x) x := (topOneIdx_eq_iff x (topOneIdx x)).1 rfl
      simp [htrue]
    · intro i _ hi
      have hfalse : ¬ isFirstMaxCoord i x := by rw [← topOneIdx_eq_iff x i]; exact hi.symm
      simp [hfalse]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [h_sum]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  refine Measurable.ite (h_first i) (Continuous.measurable ?_) measurable_const
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  by_cases hj : j = i
  · simpa [hj] using PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  · simpa [hj] using continuous_const

/-- The deterministic `topOneCompressor` satisfies `IsContractiveCompressor` with parameter
`α = 1 / d` on any measure space `(Ω, μ)`. -/
theorem isContractiveCompressor_topOneCompressor [NeZero d] (μ : Measure Ω) :
    IsContractiveCompressor (n := n) (fun _ _ _ ↦ topOneCompressor (d := d)) μ (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hd_ge_one : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d)
  refine isContractiveCompressor_iff.2
    ⟨by positivity, div_le_one_of_le₀ hd_ge_one hd_pos.le, fun t i Y hY ↦ ?_⟩
  have hCY : MemLp (fun ω ↦ topOneCompressor (Y ω)) 2 μ := by
    refine MemLp.mono hY
      (measurable_topOneCompressor.comp_aemeasurable hY.aestronglyMeasurable.aemeasurable
        |>.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun ω ↦ norm_topOneCompressor_le (Y ω)
  refine ⟨hCY, ?_⟩
  have hint_lhs := memLp_two_integrable_norm_sq (hCY.sub hY)
  have hint_rhs := (memLp_two_integrable_norm_sq hY).const_mul (1 - 1 / (d : ℝ))
  exact (integral_mono hint_lhs hint_rhs
    fun ω ↦ norm_topOneCompressor_sub_sq_le (Y ω)).trans_eq (integral_const_mul _ _)

/-- On a probability space, `topOneCompressor` satisfies `IsSingleContractiveCompressor` with
parameter `α = 1 / d`. -/
theorem isSingleContractiveCompressor_topOneCompressor [NeZero d]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsSingleContractiveCompressor (fun _ : Ω ↦ topOneCompressor (d := d)) μ (1 / (d : ℝ)) :=
  (isContractiveCompressor_topOneCompressor (d := d) (n := 1) μ).isSingleContractiveCompressor 0 0

end TopOneCompressor

/-! ### Rand-1 randomized sparsification compressor -/

section RandOneCompressor

variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The single-coordinate mask `randOneCompressor k x` preserving coordinate `k : Fin d` of `x`
and zeroing all remaining coordinates. -/
def randOneCompressor (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ if j = k then x j else 0)

/-- Defining formula for `randOneCompressor`. -/
theorem randOneCompressor_def (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    randOneCompressor k x = WithLp.toLp 2 (fun j : Fin d ↦ if j = k then x j else 0) := by rfl

/-- Coordinate evaluation of `randOneCompressor k x`. -/
@[simp, grind =] theorem randOneCompressor_apply (k : Fin d) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin d) : randOneCompressor k x j = if j = k then x j else 0 := by rfl

/-- Pythagorean identity `‖randOneCompressor k x - x‖ ^ 2 + (x k) ^ 2 = ‖x‖ ^ 2`. -/
theorem norm_randOneCompressor_sub_sq_add (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖randOneCompressor k x - x‖ ^ 2 + (x k) ^ 2 = ‖x‖ ^ 2 := by
  classical
  rw [euclidean_norm_sq_eq, euclidean_norm_sq_eq, ← Finset.sum_add_sum_compl {k}]
  have h1 : ∑ j ∈ ({k} : Finset (Fin d)), ((randOneCompressor k x - x) j) ^ 2 = 0 := by simp
  have h2 : ∑ j ∈ ({k} : Finset (Fin d))ᶜ, ((randOneCompressor k x - x) j) ^ 2 =
      ∑ j ∈ ({k} : Finset (Fin d))ᶜ, (x j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : j ≠ k := by simpa using hj
    simp [hj_ne]
  have h3 := (Finset.sum_add_sum_compl ({k} : Finset (Fin d)) (fun j : Fin d ↦ (x j) ^ 2)).symm
  rw [Finset.sum_singleton] at h3
  linarith

/-- Squared norm of `randOneCompressor k x` is `(x k) ^ 2`. -/
theorem norm_randOneCompressor_sq (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖randOneCompressor k x‖ ^ 2 = (x k) ^ 2 := by
  rw [euclidean_norm_sq_eq, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- `randOneCompressor k` is norm-nonexpansive: `‖randOneCompressor k x‖ ≤ ‖x‖`. -/
theorem norm_randOneCompressor_le (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖randOneCompressor k x‖ ≤ ‖x‖ := by
  have hsq : ‖randOneCompressor k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_randOneCompressor_sq, ← norm_randOneCompressor_sub_sq_add k x]
    linarith [sq_nonneg ‖randOneCompressor k x - x‖]
  nlinarith [hsq, norm_nonneg (randOneCompressor k x), norm_nonneg x]

/-- Exact sum over all coordinate choices `k : Fin d` of the squared compression error. -/
theorem sum_norm_randOneCompressor_sub_sq (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin d, ‖randOneCompressor k x - x‖ ^ 2 = ((d : ℝ) - 1) * ‖x‖ ^ 2 := by
  have hsum : ∑ k : Fin d, (‖randOneCompressor k x - x‖ ^ 2 + (x k) ^ 2) =
      ∑ _k : Fin d, ‖x‖ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ norm_randOneCompressor_sub_sq_add k x
  rw [Finset.sum_add_distrib, ← euclidean_norm_sq_eq] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- Joint measurability of `(k, x) ↦ randOneCompressor k x`. -/
theorem measurable_randOneCompressor :
    Measurable (fun p : Fin d × EuclideanSpace ℝ (Fin d) ↦ randOneCompressor p.1 p.2) := by
  have h_sum : (fun p : Fin d × EuclideanSpace ℝ (Fin d) ↦ randOneCompressor p.1 p.2) =
      fun p ↦ ∑ k : Fin d, if p.1 = k then randOneCompressor k p.2 else 0 := by
    funext p
    exact (Finset.sum_eq_single p.1 (fun k _ hk ↦ by simp [hk.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans (by simp) |>.symm
  rw [h_sum]
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurable_fst : Measurable (Prod.fst : Fin d × EuclideanSpace ℝ (Fin d) → Fin d))
      (MeasurableSet.singleton k)
  · refine Continuous.measurable ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    by_cases hj : j = k
    · simp only [hj, ↓reduceIte]
      exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp continuous_snd
    · simp only [hj, ↓reduceIte]
      exact continuous_const

private lemma integral_ite_eq_real {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] (K : Ω → α) (a : α) {μ : Measure Ω} (hK : Measurable K) :
    (∫ ω, (if K ω = a then (1 : ℝ) else 0) ∂μ) = μ.real {ω | K ω = a} := by
  have h_eq : (fun ω ↦ if K ω = a then (1 : ℝ) else 0) =
      Set.indicator (K ⁻¹' {a}) (1 : Ω → ℝ) := by
    ext ω; simp [Set.indicator]
  rw [h_eq, integral_indicator_one (hK (MeasurableSet.singleton a))]; rfl

/-- On a probability space, a uniformly distributed coordinate selector `K : Ω → Fin d` makes
`randOneCompressor (K ·)` satisfy `IsSingleContractiveCompressor` with `α = 1 / d`. -/
theorem isSingleContractiveCompressor_randOneCompressor [NeZero d]
    (K : Ω → Fin d) {μ : Measure Ω} [IsProbabilityMeasure μ] (hK_meas : Measurable K)
    (hK_unif : ∀ k : Fin d, μ.real {ω | K ω = k} = (d : ℝ)⁻¹) :
    IsSingleContractiveCompressor (fun ω x ↦ randOneCompressor (K ω) x) μ (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hd_ge_one : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d)
  refine isSingleContractiveCompressor_iff.2
    ⟨by positivity, div_le_one_of_le₀ hd_ge_one hd_pos.le, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hmeas : Measurable (fun ω ↦ ‖randOneCompressor (K ω) x - x‖ ^ 2) :=
      ((measurable_randOneCompressor.comp (hK_meas.prodMk measurable_const)).sub
        measurable_const).norm.pow_const 2
    refine Integrable.mono' (integrable_const (‖x‖ ^ 2)) hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [norm_randOneCompressor_sub_sq_add (K ω) x, sq_nonneg (x (K ω))]
  · have hpoint (ω : Ω) : ‖randOneCompressor (K ω) x - x‖ ^ 2 =
        ∑ k : Fin d, (if K ω = k then (1 : ℝ) else 0) * ‖randOneCompressor k x - x‖ ^ 2 := by
      rw [Finset.sum_eq_single (K ω)]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hint_k (k : Fin d) :
        Integrable (fun ω ↦ (if K ω = k then (1 : ℝ) else 0) * ‖randOneCompressor k x - x‖ ^ 2)
          μ := by
      have hm : Measurable (fun ω ↦ (fun u : Fin d ↦ if u = k then (1 : ℝ) else 0) (K ω)) :=
        (Measurable.of_discrete (f := fun u : Fin d ↦ if u = k then (1 : ℝ) else 0)).comp hK_meas
      exact (Integrable.mono' (integrable_const 1) hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by dsimp only; split_ifs <;> simp)).mul_const _
    simp_rw [hpoint]
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    have hterm (k : Fin d) :
        (∫ ω, (if K ω = k then (1 : ℝ) else 0) * ‖randOneCompressor k x - x‖ ^ 2 ∂μ) =
          (d : ℝ)⁻¹ * ‖randOneCompressor k x - x‖ ^ 2 := by
      rw [integral_mul_const, integral_ite_eq_real K k hK_meas, hK_unif k]
    simp_rw [hterm, ← Finset.mul_sum, sum_norm_randOneCompressor_sub_sq]
    have hcoef : (d : ℝ)⁻¹ * (((d : ℝ) - 1) * ‖x‖ ^ 2) = (1 - 1 / (d : ℝ)) * ‖x‖ ^ 2 := by
      field_simp [hd_pos.ne']
    exact hcoef.le

/-- Any family of uniformly distributed coordinate selectors `K : ℕ → Fin n → Ω → Fin d` that is
independent of every `L^2(μ)` random vector satisfying `Adapted t` induces an
`IsAdaptedContractiveCompressor` with parameter `α = 1 / d`. -/
theorem isAdaptedContractiveCompressor_randOneCompressor [NeZero d]
    (K : ℕ → Fin n → Ω → Fin d) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Adapted : ℕ → (Ω → EuclideanSpace ℝ (Fin d)) → Prop}
    (hK_meas : ∀ t i, Measurable (K t i))
    (hK_unif : ∀ t i k, μ.real {ω | K t i ω = k} = (d : ℝ)⁻¹)
    (hK_indep : ∀ (t : ℕ) (i : Fin n) (Y : Ω → EuclideanSpace ℝ (Fin d)),
      MemLp Y 2 μ → Adapted t Y → (K t i) ⟂ᵢ[μ] Y) :
    IsAdaptedContractiveCompressor (fun t i ω x ↦ randOneCompressor (K t i ω) x) μ Adapted
      (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hd_ge_one : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d)
  refine isAdaptedContractiveCompressor_iff.2
    ⟨by positivity, div_le_one_of_le₀ hd_ge_one hd_pos.le, fun t i Y hY haY ↦ ?_⟩
  have hCY : MemLp (fun ω ↦ randOneCompressor (K t i ω) (Y ω)) 2 μ := by
    refine MemLp.mono hY
      ((measurable_randOneCompressor.comp_aemeasurable ((hK_meas t i).aemeasurable.prodMk
        hY.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun ω ↦ norm_randOneCompressor_le (K t i ω) (Y ω)
  refine ⟨hCY, ?_⟩
  have hpoint (ω : Ω) : ‖randOneCompressor (K t i ω) (Y ω) - Y ω‖ ^ 2 =
      ∑ k : Fin d,
        (if K t i ω = k then (1 : ℝ) else 0) * ‖randOneCompressor k (Y ω) - Y ω‖ ^ 2 := by
    rw [Finset.sum_eq_single (K t i ω)]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hcont_k (k : Fin d) :
      Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖randOneCompressor k y - y‖ ^ 2) := by
    have hlin : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ randOneCompressor k y) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ by
        by_cases hj : j = k
        · simp only [hj, ↓reduceIte]
          exact PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k
        · simp only [hj, ↓reduceIte]
          exact continuous_const)
    exact (hlin.sub continuous_id).norm.pow 2
  have hind_k (k : Fin d) :
      ((fun u : Fin d ↦ if u = k then (1 : ℝ) else 0) ∘ K t i) ⟂ᵢ[μ]
        ((fun y : EuclideanSpace ℝ (Fin d) ↦ ‖randOneCompressor k y - y‖ ^ 2) ∘ Y) :=
    (hK_indep t i Y hY haY).comp
      (Measurable.of_discrete (f := fun u : Fin d ↦ if u = k then (1 : ℝ) else 0))
      (hcont_k k).measurable
  have hint_ind (k : Fin d) : Integrable (fun ω ↦ if K t i ω = k then (1 : ℝ) else 0) μ :=
    Integrable.mono' (integrable_const 1)
      ((Measurable.of_discrete (f := fun u : Fin d ↦ if u = k then (1 : ℝ) else 0)).comp
        (hK_meas t i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> simp)
  have hint_sq (k : Fin d) : Integrable (fun ω ↦ ‖randOneCompressor k (Y ω) - Y ω‖ ^ 2) μ := by
    refine Integrable.mono' (memLp_two_integrable_norm_sq hY)
      ((hcont_k k).comp_aestronglyMeasurable hY.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith [norm_randOneCompressor_sub_sq_add k (Y ω), sq_nonneg (Y ω k)]
  have hint_prod (k : Fin d) :
      Integrable (fun ω ↦
        (if K t i ω = k then (1 : ℝ) else 0) * ‖randOneCompressor k (Y ω) - Y ω‖ ^ 2) μ :=
    (hind_k k).integrable_mul (hint_ind k) (hint_sq k)
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint_prod k]
  have hterm (k : Fin d) :
      (∫ ω, (if K t i ω = k then (1 : ℝ) else 0) * ‖randOneCompressor k (Y ω) - Y ω‖ ^ 2 ∂μ) =
        (d : ℝ)⁻¹ * ∫ ω, ‖randOneCompressor k (Y ω) - Y ω‖ ^ 2 ∂μ := by
    have heq := (hind_k k).integral_fun_mul_eq_mul_integral (hint_ind k).aestronglyMeasurable
      (hint_sq k).aestronglyMeasurable
    dsimp only [Function.comp_def] at heq
    rw [heq, integral_ite_eq_real (K t i) k (hK_meas t i), hK_unif t i k]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← integral_finsetSum Finset.univ fun k _ ↦ hint_sq k]
  simp_rw [sum_norm_randOneCompressor_sub_sq]
  rw [integral_const_mul]
  have hcoef : (d : ℝ)⁻¹ * (((d : ℝ) - 1) * ∫ ω, ‖Y ω‖ ^ 2 ∂μ) =
      (1 - 1 / (d : ℝ)) * ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
    field_simp [hd_pos.ne']
  exact hcoef.le

end RandOneCompressor

end Papers.arxiv_2405_20114
