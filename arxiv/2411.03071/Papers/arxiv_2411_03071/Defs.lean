module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingyu Wang, "Multi-dimensional Approximate
   Counting", arXiv:2411.03071, https://arxiv.org/abs/2411.03071. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Core Definitions for Multi-dimensional Approximate Counting

This module defines the problem of Euclidean `d`-dimensional approximate counting
(Definition 1, `def:counter`) and `σ`-multiplicative space coverings (Definition 2, `def:cover`)
from Dingyu Wang, *Multi-dimensional Approximate Counting* (`arXiv:2411.03071`).

## Main definitions

* `Papers.arxiv_2411_03071.countVec`: the count vector `x = ∑ j, e_{w_j}` in `ℝ^d` induced by a
  stream `w : List (Fin d)`.
* `Papers.arxiv_2411_03071.EuclideanCounter`: a randomized streaming data structure over a state
  space `Ω` with randomized transitions and randomized query distributions in `ℝ^d`.
* `Papers.arxiv_2411_03071.EuclideanCounter.IsCounter`: the `(n, d, σ)`-counter guarantee
  `E ‖x̂ - x‖² < σ² ‖x‖²` for every nonempty input stream of length at most `n` (Definition 1).
* `Papers.arxiv_2411_03071.IsMultiplicativeCovering`: `σ`-multiplicative space covering
  (Definition 2).
* `Papers.arxiv_2411_03071.posOrthant`, `posSphere`, `posShell`: the positive orthant `ℝ₊^d`,
  positive sphere `r S₊^{d-1}`, and positive spherical shell `[α, β] S₊^{d-1}`.
-/

public section

namespace Papers.arxiv_2411_03071

open MeasureTheory
open scoped ENNReal

/-- The count vector `x = ∑_{j=1}^k e_{w_j} ∈ ℝ^d` determined by a stream `w : List (Fin d)`. -/
noncomputable def countVec {d : ℕ} (w : List (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (w.map fun j ↦ EuclideanSpace.single j (1 : ℝ)).sum

/-- `countVec` of the empty stream is `0`. -/
@[simp]
theorem countVec_nil {d : ℕ} : countVec ([] : List (Fin d)) = 0 := by
  simp [countVec]

/-- `countVec` on a cons stream adds the corresponding standard basis vector. -/
@[simp]
theorem countVec_cons {d : ℕ} (j : Fin d) (w : List (Fin d)) :
    countVec (j :: w) = EuclideanSpace.single j (1 : ℝ) + countVec w := by
  simp [countVec]

/-- `countVec` on a singleton stream is the corresponding standard basis vector. -/
theorem countVec_singleton {d : ℕ} (j : Fin d) :
    countVec [j] = EuclideanSpace.single j (1 : ℝ) := by
  simp [countVec]

/-- `countVec` is additive under stream concatenation. -/
@[simp]
theorem countVec_append {d : ℕ} (w₁ w₂ : List (Fin d)) :
    countVec (w₁ ++ w₂) = countVec w₁ + countVec w₂ := by
  simp [countVec]

/-- Coordinate `j` of `countVec w` equals the multiplicity of `j` in `w`. -/
theorem countVec_apply {d : ℕ} (w : List (Fin d)) (j : Fin d) :
    countVec w j = (w.count j : ℝ) := by
  induction w with
  | nil => simp
  | cons a t ih =>
    rw [countVec_cons, PiLp.add_apply, ih, EuclideanSpace.single, PiLp.single_apply,
      List.count_cons]
    by_cases h : a = j
    · subst h; simp [add_comm]
    · have h' : (a == j) = false := beq_false_of_ne h
      have hne : j ≠ a := Ne.symm h
      simp [hne, h']

/-- Every coordinate of `countVec w` is nonnegative. -/
theorem countVec_nonneg {d : ℕ} (w : List (Fin d)) (j : Fin d) :
    0 ≤ countVec w j := by
  rw [countVec_apply]
  exact Nat.cast_nonneg _

/-- The sum of all coordinates of `countVec w` equals the stream length. -/
theorem sum_countVec {d : ℕ} (w : List (Fin d)) :
    ∑ j : Fin d, countVec w j = (w.length : ℝ) := by
  induction w with
  | nil => simp
  | cons a t ih =>
    simp only [countVec_cons, PiLp.add_apply, Finset.sum_add_distrib, ih, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    have hsingle : ∑ j : Fin d, EuclideanSpace.single a (1 : ℝ) j = 1 := by
      simp [EuclideanSpace.single, PiLp.single_apply]
    rw [hsingle, add_comm]

/-- Squared Euclidean norm of `countVec w` expressed as the sum of squared coordinates. -/
theorem norm_sq_countVec {d : ℕ} (w : List (Fin d)) :
    ‖countVec w‖ ^ 2 = ∑ j : Fin d, (countVec w j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- For an integer count vector, `‖countVec w‖² ≥ w.length`. -/
theorem length_le_norm_sq_countVec {d : ℕ} (w : List (Fin d)) :
    (w.length : ℝ) ≤ ‖countVec w‖ ^ 2 := by
  rw [← sum_countVec, norm_sq_countVec]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [countVec_apply, sq]
  exact_mod_cast Nat.le_mul_self (w.count j)

/-- Cauchy–Schwarz inequality for `countVec w`: `w.length² ≤ d * ‖countVec w‖²`. -/
theorem length_sq_le_dim_mul_norm_sq_countVec {d : ℕ} (w : List (Fin d)) :
    (w.length : ℝ) ^ 2 ≤ (d : ℝ) * ‖countVec w‖ ^ 2 := by
  rw [← sum_countVec, norm_sq_countVec]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun j ↦ countVec w j)
  simpa using hcs

/-- Any nonempty stream produces a count vector of strictly positive squared norm. -/
theorem norm_sq_countVec_pos {d : ℕ} {w : List (Fin d)} (hw : 1 ≤ w.length) :
    0 < ‖countVec w‖ ^ 2 := by
  have h1 : (1 : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast hw
  linarith [length_le_norm_sq_countVec w]

/-- Every integer vector `x : Fin d → ℕ` is realized by a stream of length `∑ j, x j`. -/
theorem exists_stream_of_natVec {d : ℕ} (x : Fin d → ℕ) :
    ∃ w : List (Fin d), w.length = ∑ j : Fin d, x j ∧
      ∀ j : Fin d, countVec w j = (x j : ℝ) := by
  let w : List (Fin d) := (List.finRange d).flatMap fun j ↦ List.replicate (x j) j
  refine ⟨w, ?_, ?_⟩
  · have hlen : w.length = ((List.finRange d).map x).sum := by
      simp [w, List.length_flatMap]
    rw [hlen, ← Fin.sum_univ_def]
  · intro j
    rw [countVec_apply]
    congr 1
    have hcount : ∀ l : List (Fin d),
        (l.flatMap fun i ↦ List.replicate (x i) i).count j =
          (l.map fun i ↦ if i = j then x i else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.count_append, List.count_replicate, ih, List.map_cons,
          List.sum_cons]
        by_cases h : a = j
        · subst h; simp
        · have h' : (a == j) = false := beq_false_of_ne h
          simp [h, h']
    rw [hcount (List.finRange d), ← Fin.sum_univ_def]
    simp

/-- A randomized streaming data structure for `d`-dimensional counting over state space `Ω`
(Definition 1, `def:counter`). Upon receiving a stream of coordinates in `Fin d`, the data
structure updates its state via `step` from initial distribution `init`, and answers queries via
the randomized query kernel `query : Ω → Measure (ℝ^d)`. -/
structure EuclideanCounter (d : ℕ) (Ω : Type*) where
  /-- Initial probability distribution over states. -/
  init : PMF Ω
  /-- Randomized state transition upon receiving coordinate `j : Fin d`. -/
  step : Ω → Fin d → PMF Ω
  /-- Randomized query distribution returning an estimate in `ℝ^d`. -/
  query : Ω → Measure (EuclideanSpace ℝ (Fin d))
  /-- Every state's query distribution is a probability measure. -/
  query_isProbabilityMeasure : ∀ s, IsProbabilityMeasure (query s)

namespace EuclideanCounter

variable {d : ℕ} {Ω : Type*}

/-- The probability distribution over states `Ω` after processing stream `w : List (Fin d)`. -/
noncomputable def runState (C : EuclideanCounter d Ω) (w : List (Fin d)) : PMF Ω :=
  w.foldl (fun μ j ↦ μ.bind fun s ↦ C.step s j) C.init

/-- Processing the empty stream leaves the counter in its initial state distribution. -/
@[simp]
theorem runState_nil (C : EuclideanCounter d Ω) : C.runState [] = C.init := by
  rw [show C.runState [] = List.foldl (fun μ j ↦ μ.bind fun s ↦ C.step s j) C.init [] from rfl,
    List.foldl_nil]

/-- Appending a single coordinate `j` binds one transition step onto `runState w`. -/
theorem runState_append_singleton (C : EuclideanCounter d Ω) (w : List (Fin d)) (j : Fin d) :
    C.runState (w ++ [j]) = (C.runState w).bind fun s ↦ C.step s j := by
  rw [show C.runState (w ++ [j]) =
      (w ++ [j]).foldl (fun μ k ↦ μ.bind fun s ↦ C.step s k) C.init from rfl,
    List.foldl_append]
  rfl

/-- The output estimate distribution on `ℝ^d` after processing stream `w`, for finite `Ω`. -/
noncomputable def outputMeasure [Fintype Ω] (C : EuclideanCounter d Ω) (w : List (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ s : Ω, (C.runState w s) • C.query s

/-- Lebesgue integral against `outputMeasure w` expands as the finite expectation over `Ω`. -/
theorem lintegral_outputMeasure [Fintype Ω] (C : EuclideanCounter d Ω) (w : List (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ y, f y ∂(C.outputMeasure w) = ∑ s : Ω, C.runState w s * ∫⁻ y, f y ∂(C.query s) := by
  rw [show C.outputMeasure w = ∑ s : Ω, (C.runState w s) • C.query s from rfl,
    lintegral_finsetSum_measure]
  simp [lintegral_smul_measure]

/-- `outputMeasure w` is a probability measure on `ℝ^d`. -/
theorem outputMeasure_isProbabilityMeasure [Fintype Ω] (C : EuclideanCounter d Ω)
    (w : List (Fin d)) : IsProbabilityMeasure (C.outputMeasure w) := by
  constructor
  have h1 := C.lintegral_outputMeasure w (fun _ ↦ 1)
  simp only [lintegral_const, one_mul] at h1
  rw [h1]
  have hq : ∀ s : Ω, C.runState w s * C.query s Set.univ = C.runState w s := by
    intro s
    have := C.query_isProbabilityMeasure s
    simp
  simp_rw [hq]
  have hsum := (C.runState w).tsum_coe
  rwa [tsum_fintype] at hsum

/-- An `(n, d, σ)`-counter (Definition 1, `def:counter`): for every nonempty input stream
`w` of length `1 ≤ k ≤ n`, the Euclidean mean squared error satisfies
`E ‖x̂ - x‖² < σ² ‖x‖²`. (For `k = 0`, `‖x‖ = 0`, so strict `< 0` is vacuous.) -/
@[expose]
def IsCounter [Fintype Ω] (C : EuclideanCounter d Ω) (n : ℕ) (σ : ℝ) : Prop :=
  ∀ w : List (Fin d), 1 ≤ w.length → w.length ≤ n →
    ∫⁻ y, ENNReal.ofReal (‖y - countVec w‖ ^ 2) ∂(C.outputMeasure w) <
      ENNReal.ofReal (σ ^ 2 * ‖countVec w‖ ^ 2)

/-- Specialization of `lintegral_outputMeasure` for a deterministic query `s ↦ Measure.dirac (f s)`.
-/
theorem lintegral_outputMeasure_dirac [Fintype Ω] (C : EuclideanCounter d Ω)
    (est : Ω → EuclideanSpace ℝ (Fin d)) (hq : ∀ s, C.query s = Measure.dirac (est s))
    (w : List (Fin d)) {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(C.outputMeasure w) = ∑ s : Ω, C.runState w s * g (est s) := by
  rw [C.lintegral_outputMeasure]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hq s, lintegral_dirac' _ hg]

end EuclideanCounter

/-- `R ⊂ ℝ^d` is a `σ`-multiplicative covering of `A ⊂ ℝ^d` (Definition 2, `def:cover`) if for
every `x ∈ A` there exists `y ∈ R` such that `‖x - y‖ < σ ‖x‖`. -/
@[expose]
def IsMultiplicativeCovering {d : ℕ} (σ : ℝ) (A R : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ A, ∃ y ∈ R, ‖x - y‖ < σ * ‖x‖

/-- The positive orthant `ℝ₊^d = {x ∈ ℝ^d | ∀ j, 0 ≤ x j}`. -/
@[expose]
def posOrthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, 0 ≤ x j}

/-- The positive sphere `r S₊^{d-1} = {x ∈ ℝ₊^d | ‖x‖ = r}`. -/
@[expose]
def posSphere (d : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ posOrthant d | ‖x‖ = r}

/-- The positive spherical shell `[α, β] S₊^{d-1} = {x ∈ ℝ₊^d | α ≤ ‖x‖ ≤ β}`. -/
@[expose]
def posShell (d : ℕ) (α β : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ posOrthant d | α ≤ ‖x‖ ∧ ‖x‖ ≤ β}

/-- Scaling a `σ`-multiplicative covering by a positive factor `c > 0` preserves the covering
property. -/
theorem IsMultiplicativeCovering.smul {d : ℕ} {σ c : ℝ} (hc : 0 < c)
    {A R : Set (EuclideanSpace ℝ (Fin d))} (h : IsMultiplicativeCovering σ A R) :
    IsMultiplicativeCovering σ ((c • ·) '' A) ((c • ·) '' R) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := h x hx
  refine ⟨c • y, ⟨y, hy, rfl⟩, ?_⟩
  rw [← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hc.le]
  calc
    c * ‖x - y‖ < c * (σ * ‖x‖) := mul_lt_mul_of_pos_left hxy hc
    _ = σ * (c * ‖x‖) := by ring

end Papers.arxiv_2411_03071
