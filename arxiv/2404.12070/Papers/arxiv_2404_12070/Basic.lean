module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Anyszka, "Towards an Approximation
   Theory of Observable Operator Models", arXiv:2404.12070, https://arxiv.org/abs/2404.12070.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Stationary Discrete-Time Processes and Abstract Observable Operator Models

This module formalizes Section 2 ("Stochastic Processes") and Section 3 ("Abstract OOMs") of
Wojciech Anyszka's *Towards an Approximation Theory of Observable Operator Models*
(`arXiv:2404.12070`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_12070.IsStationaryProcess`: discrete-time measurable stochastic process
  `(X_t)_{t ∈ ℤ}` with time-translation-invariant finite-dimensional distributions.
* `Papers.arxiv_2404_12070.pathPrefix`, `Papers.arxiv_2404_12070.finFunEquivWordOfLength`,
  `Papers.arxiv_2404_12070.wordOfLengthSuccEquiv`,
  `Papers.arxiv_2404_12070.wordOfLengthSnocEquiv`,
  `Papers.arxiv_2404_12070.wordOfLengthAppendEquiv`: finite word combinatorics for `O^*` and
  `O^k`, and finite prefixes of infinite paths `ℕ → O`.
* `Papers.arxiv_2404_12070.wordEvent`, `Papers.arxiv_2404_12070.wordProb`,
  `Papers.arxiv_2404_12070.condWordProb`: cylinder word events, stationary word probabilities
  `P(ā)`, marginalization sums over `O^k`, conditional word probabilities `P(ā | b̄)`, and
  chain-rule identities.
* `Papers.arxiv_2404_12070.futureDist`, `Papers.arxiv_2404_12070.FutureDistSpace`: future
  distribution functions `g_{ā} : O^* → ℝ` and their linear span `G ≤ (O^* → ℝ)`, together with
  existence of a word-indexed Hamel basis `Λ ⊆ O^*`.
* `Papers.arxiv_2404_12070.obsOp`, `Papers.arxiv_2404_12070.obsOpWord`,
  `Papers.arxiv_2404_12070.evalEmpty`, `Papers.arxiv_2404_12070.AbstractOOM`,
  `Papers.arxiv_2404_12070.canonicalOOM`, `Papers.arxiv_2404_12070.processDim`: canonical
  observable operators `t_a`, basis-independence of the Hamel-basis construction, evaluation
  functional `σ`, abstract OOM bundle, and process dimension.
* `Papers.arxiv_2404_12070.fundamental_theorem_oom`: fundamental theorem of OOMs expressing
  `P(a₁ ... a_n) = σ(t_{a_n} ... t_{a₁} g_ε)`.

## Source correspondence

* `body.tex`, Section 2 ("Stochastic Processes"):
  `IsStationaryProcess`, `wordEvent`, `wordProb`, `tsum_wordProb_length`, `condWordProb`,
  `wordProb_append_eq_condWordProb_mul`, `pathPrefix`.
* `body.tex`, Section 3 ("Abstract OOMs"):
  `futureDist`, `FutureDistSpace`, `exists_word_basis`, `obsOp`, `obsOp_eq_constr`,
  `obsOp_basis_independent`, `evalEmpty`, `AbstractOOM`, `canonicalOOM`, `processDim`,
  `fundamental_theorem_oom`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Cardinal ENNReal ProbabilityTheory

namespace Papers.arxiv_2404_12070

/-! ### Section 2: Stationary Discrete-Time Stochastic Processes -/

section StationaryProcess

variable {Ω O : Type*} [MeasurableSpace Ω] [MeasurableSpace O]

/-- A discrete-time stochastic process `(X_t)_{t ∈ ℤ}` valued in `O` is stationary if each
coordinate `X_t` is measurable and all finite-dimensional joint distributions are invariant under
integer time shifts `t ↦ t + l`. -/
structure IsStationaryProcess (P : Measure Ω) (X : ℤ → Ω → O) : Prop where
  measurable_coord : ∀ t : ℤ, Measurable (X t)
  shift_invariant : ∀ (k : ℕ) (t : Fin k → ℤ) (a : Fin k → O) (l : ℤ),
    P {ω | ∀ i : Fin k, X (t i) ω = a i} = P {ω | ∀ i : Fin k, X (t i + l) ω = a i}

theorem isStationaryProcess_iff (P : Measure Ω) (X : ℤ → Ω → O) :
    IsStationaryProcess P X ↔
      (∀ t : ℤ, Measurable (X t)) ∧
      (∀ (k : ℕ) (t : Fin k → ℤ) (a : Fin k → O) (l : ℤ),
        P {ω | ∀ i : Fin k, X (t i) ω = a i} = P {ω | ∀ i : Fin k, X (t i + l) ω = a i}) :=
  ⟨fun h ↦ ⟨h.measurable_coord, h.shift_invariant⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Shift-invariance of the full path law on `ℤ → O` implies `IsStationaryProcess`. -/
theorem isStationaryProcess_of_map_shift {P : Measure Ω} {X : ℤ → Ω → O}
    (hX : ∀ t : ℤ, Measurable (X t))
    (hmap : ∀ l : ℤ, Measure.map (fun ω t ↦ X (t + l) ω) P =
      Measure.map (fun ω t ↦ X t ω) P)
    [MeasurableSingletonClass O] :
    IsStationaryProcess P X where
  measurable_coord := hX
  shift_invariant k t a l := by
    let S : Set (ℤ → O) := {f | ∀ i : Fin k, f (t i) = a i}
    have hS : MeasurableSet S := by
      have hEq : S = ⋂ i : Fin k, (fun f : ℤ → O ↦ f (t i)) ⁻¹' {a i} := by
        ext f; simp [S]
      rw [hEq]
      exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply (t i)) (measurableSet_singleton _)
    have hm₀ : Measurable (fun ω (s : ℤ) ↦ X s ω) := measurable_pi_iff.mpr hX
    have hm₁ : Measurable (fun ω (s : ℤ) ↦ X (s + l) ω) :=
      measurable_pi_iff.mpr fun s ↦ hX (s + l)
    have h := congrArg (fun μ ↦ μ S) (hmap l)
    rw [Measure.map_apply hm₁ hS, Measure.map_apply hm₀ hS] at h
    exact h.symm

end StationaryProcess

/-! ### Finite Words, Length Slices, and Path Prefixes -/

section Words

/-- Finite prefix `x 0, ..., x (k - 1)` of an infinite observation sequence `x : ℕ → O`. -/
def pathPrefix {O : Type*} (x : ℕ → O) (k : ℕ) : List O :=
  List.ofFn (fun i : Fin k ↦ x i)

theorem pathPrefix_def {O : Type*} (x : ℕ → O) (k : ℕ) :
    pathPrefix x k = List.ofFn (fun i : Fin k ↦ x i) :=
  rfl

@[simp]
theorem length_pathPrefix {O : Type*} (x : ℕ → O) (k : ℕ) :
    (pathPrefix x k).length = k := by
  simp [pathPrefix]

@[simp]
theorem pathPrefix_zero {O : Type*} (x : ℕ → O) :
    pathPrefix x 0 = [] := by
  simp [pathPrefix]

@[simp]
theorem pathPrefix_getElem {O : Type*} (x : ℕ → O) (k : ℕ) {i : ℕ} (hi : i < k) :
    (pathPrefix x k)[i]'(by simpa using hi) = x i := by
  simp [pathPrefix]

/-- Extending the prefix length by one appends the next symbol `x k`. -/
theorem pathPrefix_succ {O : Type*} (x : ℕ → O) (k : ℕ) :
    pathPrefix x (k + 1) = pathPrefix x k ++ [x k] := by
  apply List.ext_getElem (by simp [pathPrefix])
  intro i h₁ h₂
  have hlen : i < k + 1 := by simpa [length_pathPrefix] using h₁
  have hlhs : (pathPrefix x (k + 1))[i] = x i := pathPrefix_getElem x (k + 1) hlen
  rw [hlhs]
  by_cases hi : i < k
  · have hlt : i < (pathPrefix x k).length := by simpa [length_pathPrefix] using hi
    rw [List.getElem_append_left hlt, pathPrefix_getElem x k hi]
  · have hik : i = k := by omega
    have hge : (pathPrefix x k).length ≤ i := by simp [length_pathPrefix, hik]
    rw [List.getElem_append_right hge]
    simp [length_pathPrefix, hik]

/-- Indexing `pathPrefix x k` via `List.get` recovers `x i`. -/
theorem pathPrefix_get {O : Type*} (x : ℕ → O) (k : ℕ) (i : Fin (pathPrefix x k).length) :
    (pathPrefix x k).get i = x i := by
  rw [List.get_eq_getElem]
  simp [pathPrefix]

/-- Equivalence between functions `Fin k → O` and words of exact length `k`. -/
def finFunEquivWordOfLength (O : Type*) (k : ℕ) :
    (Fin k → O) ≃ {w : List O // w.length = k} where
  toFun f := ⟨List.ofFn f, List.length_ofFn⟩
  invFun w i := w.1.get (i.cast w.2.symm)
  left_inv f := by
    ext i
    simp
  right_inv w := by
    ext : 1
    apply List.ext_get (by simp [w.2])
    intro i h₁ h₂
    simp

@[simp]
theorem finFunEquivWordOfLength_apply {O : Type*} (k : ℕ) (f : Fin k → O) :
    ((finFunEquivWordOfLength O k f : {w : List O // w.length = k}) : List O) = List.ofFn f :=
  rfl

/-- Splitting a word of length `k + 1` into its head symbol and length-`k` tail. -/
def wordOfLengthSuccEquiv (O : Type*) (k : ℕ) :
    {w : List O // w.length = k + 1} ≃ O × {w : List O // w.length = k} where
  toFun w := match w with
    | ⟨[], hw⟩ => False.elim (by simp at hw)
    | ⟨a :: t, hw⟩ => (a, ⟨t, by simpa using hw⟩)
  invFun p := ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
  left_inv w := by
    rcases w with ⟨_ | ⟨a, t⟩, hw⟩
    · simp at hw
    · rfl
  right_inv p := by
    rcases p with ⟨a, ⟨t, ht⟩⟩
    rfl

@[simp]
theorem wordOfLengthSuccEquiv_symm_apply {O : Type*} (k : ℕ)
    (p : O × {w : List O // w.length = k}) :
    ((wordOfLengthSuccEquiv O k).symm p : List O) = p.1 :: p.2.1 :=
  rfl

/-- Splitting a word of length `k + 1` into its length-`k` prefix and last symbol. -/
def wordOfLengthSnocEquiv (O : Type*) (k : ℕ) :
    {w : List O // w.length = k + 1} ≃ {w : List O // w.length = k} × O where
  toFun w := ⟨⟨w.1.take k, by simp [w.2]⟩, w.1.get ⟨k, by simp [w.2]⟩⟩
  invFun p := ⟨p.1.1 ++ [p.2], by simp [p.1.2]⟩
  left_inv w := by
    rcases w with ⟨w, hw⟩
    ext : 1
    apply List.ext_getElem (by simp [hw])
    intro i h₁ h₂
    have htake : (w.take k).length = k := by simp [hw]
    have hik : i < k + 1 := by simpa [hw] using h₂
    by_cases hi : i < k
    · have hlt : i < (w.take k).length := by simp [htake, hi]
      rw [List.getElem_append_left hlt]
      simp
    · have heq : i = k := by omega
      have hge : (w.take k).length ≤ i := by simp [htake, heq]
      rw [List.getElem_append_right hge]
      simp [htake, heq, List.get_eq_getElem]
  right_inv p := by
    rcases p with ⟨⟨u, hu⟩, a⟩
    ext : 1
    · simp [hu]
    · simp [hu]

@[simp]
theorem wordOfLengthSnocEquiv_symm_apply {O : Type*} (k : ℕ)
    (p : {w : List O // w.length = k} × O) :
    ((wordOfLengthSnocEquiv O k).symm p : List O) = p.1.1 ++ [p.2] :=
  rfl

/-- Splitting a word of length `m + n` into prefix of length `m` and suffix of length `n`. -/
def wordOfLengthAppendEquiv (O : Type*) (m n : ℕ) :
    {w : List O // w.length = m + n} ≃
      {u : List O // u.length = m} × {v : List O // v.length = n} where
  toFun w := (⟨w.1.take m, by simp [w.2]⟩, ⟨w.1.drop m, by simp [w.2]⟩)
  invFun p := ⟨p.1.1 ++ p.2.1, by simp [p.1.2, p.2.2]⟩
  left_inv w := by
    rcases w with ⟨w, hw⟩
    ext : 1
    simp
  right_inv p := by
    rcases p with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    ext : 1 <;> simp [hu]

@[simp]
theorem wordOfLengthAppendEquiv_symm_apply {O : Type*} (m n : ℕ)
    (p : {u : List O // u.length = m} × {v : List O // v.length = n}) :
    ((wordOfLengthAppendEquiv O m n).symm p : List O) = p.1.1 ++ p.2.1 :=
  rfl

end Words

/-! ### Word Events, Word Probabilities, and Conditional Probabilities -/

section WordProb

variable {Ω O : Type*}

/-- Cylinder event that the consecutive observations `X_{t₀}, ..., X_{t₀ + |w| - 1}` match `w`. -/
def wordEvent (X : ℤ → Ω → O) (t₀ : ℤ) (w : List O) : Set Ω :=
  {ω | ∀ i : Fin w.length, X (t₀ + (i : ℕ)) ω = w.get i}

theorem wordEvent_def (X : ℤ → Ω → O) (t₀ : ℤ) (w : List O) :
    wordEvent X t₀ w = {ω | ∀ i : Fin w.length, X (t₀ + (i : ℕ)) ω = w.get i} :=
  rfl

@[simp]
theorem mem_wordEvent_iff (X : ℤ → Ω → O) (t₀ : ℤ) (w : List O) (ω : Ω) :
    ω ∈ wordEvent X t₀ w ↔ ∀ i : Fin w.length, X (t₀ + (i : ℕ)) ω = w.get i :=
  Iff.rfl

@[simp]
theorem wordEvent_nil (X : ℤ → Ω → O) (t₀ : ℤ) :
    wordEvent X t₀ [] = Set.univ := by
  ext ω
  simp

/-- Single-letter word event at time `t₀`. -/
theorem wordEvent_singleton (X : ℤ → Ω → O) (t₀ : ℤ) (a : O) :
    wordEvent X t₀ [a] = {ω | X t₀ ω = a} := by
  ext ω
  simp

/-- Word event of a concatenated word `u ++ v` splits into an intersection at `t₀` and
`t₀ + u.length`. -/
theorem wordEvent_append (X : ℤ → Ω → O) (t₀ : ℤ) (u v : List O) :
    wordEvent X t₀ (u ++ v) =
      wordEvent X t₀ u ∩ wordEvent X (t₀ + (u.length : ℤ)) v := by
  ext ω
  simp only [mem_wordEvent_iff, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := h ⟨i.1, Nat.lt_of_lt_of_le i.2 (by simp)⟩
      simpa [List.get_eq_getElem, List.getElem_append_left i.2] using hi
    · have hj := h ⟨u.length + j.1, by simp⟩
      have hget : (u ++ v).get ⟨u.length + j.1, by simp⟩ = v.get j := by
        simp [List.get_eq_getElem, List.getElem_append_right]
      have hidx : t₀ + ((u.length + j.1 : ℕ) : ℤ) = t₀ + (u.length : ℤ) + (j.1 : ℤ) := by
        push_cast; ring
      rw [hget, hidx] at hj
      exact hj
  · rintro ⟨hu, hv⟩ ⟨i, hi⟩
    by_cases hlt : i < u.length
    · have hget : (u ++ v).get ⟨i, hi⟩ = u.get ⟨i, hlt⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_left hlt]
      rw [hget]
      exact hu ⟨i, hlt⟩
    · have hge : u.length ≤ i := Nat.le_of_not_lt hlt
      have hsub : i - u.length < v.length := by
        simp only [List.length_append] at hi
        omega
      have hget : (u ++ v).get ⟨i, hi⟩ = v.get ⟨i - u.length, hsub⟩ := by
        simp [List.get_eq_getElem, List.getElem_append_right hge]
      have hidx : t₀ + (i : ℤ) = t₀ + (u.length : ℤ) + ((i - u.length : ℕ) : ℤ) := by
        omega
      rw [hget, hidx]
      exact hv ⟨i - u.length, hsub⟩

/-- Word event of `a :: w` splits into observing `a` at `t₀` and `w` starting at `t₀ + 1`. -/
theorem wordEvent_cons (X : ℤ → Ω → O) (t₀ : ℤ) (a : O) (w : List O) :
    wordEvent X t₀ (a :: w) = {ω | X t₀ ω = a} ∩ wordEvent X (t₀ + 1) w := by
  simpa [wordEvent_singleton] using wordEvent_append X t₀ [a] w

/-- Word event of `b ++ a` starting at `-b.length` splits into `b` before `0` and `a` from `0`. -/
theorem wordEvent_append_neg (X : ℤ → Ω → O) (b a : List O) :
    wordEvent X (-(b.length : ℤ)) (b ++ a) =
      wordEvent X (-(b.length : ℤ)) b ∩ wordEvent X 0 a := by
  rw [wordEvent_append, neg_add_cancel]

/-- Every finite-word cylinder event is measurable when the process coordinates are measurable. -/
theorem measurableSet_wordEvent [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSingletonClass O]
    {X : ℤ → Ω → O} (hX : ∀ t : ℤ, Measurable (X t)) (t₀ : ℤ) (w : List O) :
    MeasurableSet (wordEvent X t₀ w) := by
  have hEq : wordEvent X t₀ w = ⋂ i : Fin w.length, X (t₀ + (i : ℕ)) ⁻¹' {w.get i} := by
    ext ω; simp
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦ (hX _) (measurableSet_singleton _)

/-- Stationarity implies time-translation invariance of finite-word event measures. -/
theorem IsStationaryProcess.measure_wordEvent_eq [MeasurableSpace Ω] [MeasurableSpace O]
    {P : Measure Ω} {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (t₁ t₂ : ℤ) (w : List O) :
    P (wordEvent X t₁ w) = P (wordEvent X t₂ w) := by
  have h := hstat.shift_invariant w.length (fun i ↦ t₁ + (i : ℕ)) (fun i ↦ w.get i) (t₂ - t₁)
  have hset₁ : {ω | ∀ i : Fin w.length, X (t₁ + (i : ℕ)) ω = w.get i} = wordEvent X t₁ w := rfl
  have hset₂ : {ω | ∀ i : Fin w.length, X (t₁ + (i : ℕ) + (t₂ - t₁)) ω = w.get i} =
      wordEvent X t₂ w := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_wordEvent_iff]
    refine forall_congr' fun i ↦ ?_
    have hidx : t₁ + (i : ℕ) + (t₂ - t₁) = t₂ + (i : ℕ) := by ring
    rw [hidx]
  rwa [hset₁, hset₂] at h

/-- Stationary word probability `P(w)` defined at start time `0`. -/
noncomputable def wordProb [MeasurableSpace Ω] (P : Measure Ω) (X : ℤ → Ω → O) (w : List O) : ℝ :=
  P.real (wordEvent X 0 w)

theorem wordProb_def [MeasurableSpace Ω] (P : Measure Ω) (X : ℤ → Ω → O) (w : List O) :
    wordProb P X w = P.real (wordEvent X 0 w) :=
  rfl

@[simp]
theorem wordProb_nil [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) :
    wordProb P X [] = 1 := by
  simp [wordProb]

/-- Word probabilities are non-negative. -/
theorem wordProb_nonneg [MeasurableSpace Ω] (P : Measure Ω) (X : ℤ → Ω → O) (w : List O) :
    0 ≤ wordProb P X w :=
  ENNReal.toReal_nonneg

/-- On a probability space, every word probability is at most `1`. -/
theorem wordProb_le_one [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℤ → Ω → O) (w : List O) :
    wordProb P X w ≤ 1 := by
  simp [wordProb]

/-- For a stationary process, the real probability of `wordEvent X t₀ w` is independent of `t₀`. -/
theorem IsStationaryProcess.wordProb_eq_real [MeasurableSpace Ω] [MeasurableSpace O]
    {P : Measure Ω} {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (t₀ : ℤ) (w : List O) :
    P.real (wordEvent X t₀ w) = wordProb P X w := by
  simp [wordProb, Measure.real, hstat.measure_wordEvent_eq t₀ 0 w]

theorem wordProb_eq_zero_iff [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℤ → Ω → O} {w : List O} :
    wordProb P X w = 0 ↔ P (wordEvent X 0 w) = 0 := by
  simp [wordProb, Measure.real, ENNReal.toReal_eq_zero_iff, measure_ne_top]

theorem wordProb_pos_iff [MeasurableSpace Ω] {P : Measure Ω} {X : ℤ → Ω → O} {w : List O} :
    0 < wordProb P X w ↔ wordProb P X w ≠ 0 :=
  ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (wordProb_nonneg P X w) h.symm⟩

/-- Appending a suffix `v` can only decrease the finite-measure word probability `P(u ++ v)`. -/
theorem wordProb_append_le_left [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℤ → Ω → O) (u v : List O) :
    wordProb P X (u ++ v) ≤ wordProb P X u := by
  refine measureReal_mono ?_ (measure_ne_top P _)
  rw [wordEvent_append]
  exact Set.inter_subset_left

/-- For a stationary finite-measure process, prepending a prefix `u` satisfies
`P(u ++ v) ≤ P(v)`. -/
theorem IsStationaryProcess.wordProb_append_le_right [MeasurableSpace Ω] [MeasurableSpace O]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (u v : List O) :
    wordProb P X (u ++ v) ≤ wordProb P X v := by
  rw [← hstat.wordProb_eq_real (0 + (u.length : ℤ)) v]
  refine measureReal_mono ?_ (measure_ne_top P _)
  rw [wordEvent_append]
  exact Set.inter_subset_right

/-- Marginalizing `wordProb P X (u ++ w)` over all words `w` of fixed length `k` sums to
`wordProb P X u`. -/
theorem hasSum_wordProb_append_length [MeasurableSpace Ω] [MeasurableSpace O]
    [Countable O] [MeasurableSingletonClass O] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℤ → Ω → O} (hX : ∀ t : ℤ, Measurable (X t)) (u : List O) (k : ℕ) :
    HasSum (fun w : {w : List O // w.length = k} ↦ wordProb P X (u ++ w.1))
      (wordProb P X u) := by
  have hm : ∀ w : {w : List O // w.length = k}, MeasurableSet (wordEvent X 0 (u ++ w.1)) :=
    fun w ↦ measurableSet_wordEvent hX 0 (u ++ w.1)
  have hdisj : Pairwise (fun w₁ w₂ : {w : List O // w.length = k} ↦
      Disjoint (wordEvent X 0 (u ++ w₁.1)) (wordEvent X 0 (u ++ w₂.1))) := by
    intro w₁ w₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    rw [wordEvent_append] at h₁ h₂
    apply hne
    ext : 1
    apply List.ext_get (w₁.2.trans w₂.2.symm)
    intro i hi₁ hi₂
    have e₁ := h₁.2 ⟨i, hi₁⟩
    have e₂ := h₂.2 ⟨i, hi₂⟩
    exact e₁.symm.trans e₂
  have hunion : (⋃ w : {w : List O // w.length = k}, wordEvent X 0 (u ++ w.1)) =
      wordEvent X 0 u := by
    ext ω
    simp only [Set.mem_iUnion, wordEvent_append, Set.mem_inter_iff]
    constructor
    · rintro ⟨w, hw, _⟩; exact hw
    · intro hu
      refine ⟨⟨List.ofFn (fun i : Fin k ↦ X (0 + (u.length : ℤ) + (i : ℕ)) ω),
        List.length_ofFn⟩, hu, ?_⟩
      intro i
      simp
  have hmeas : P (wordEvent X 0 u) =
      ∑' w : {w : List O // w.length = k}, P (wordEvent X 0 (u ++ w.1)) := by
    rw [← hunion, measure_iUnion hdisj hm]
  have hne : ∑' w : {w : List O // w.length = k}, P (wordEvent X 0 (u ++ w.1)) ≠ ∞ := by
    rw [← hmeas]
    exact measure_ne_top P _
  have hsum := ENNReal.hasSum_toReal hne
  rwa [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hne), ← hmeas] at hsum

/-- `tsum` marginalization identity `∑' w : {w // w.length = k}, P(u ++ w) = P(u)`. -/
theorem tsum_wordProb_append_length [MeasurableSpace Ω] [MeasurableSpace O]
    [Countable O] [MeasurableSingletonClass O] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℤ → Ω → O} (hX : ∀ t : ℤ, Measurable (X t)) (u : List O) (k : ℕ) :
    (∑' w : {w : List O // w.length = k}, wordProb P X (u ++ w.1)) = wordProb P X u :=
  (hasSum_wordProb_append_length hX u k).tsum_eq

/-- Single-symbol right marginalization `HasSum` for `wordProb P X (u ++ [a])`. -/
theorem hasSum_wordProb_append_singleton [MeasurableSpace Ω] [MeasurableSpace O]
    [Countable O] [MeasurableSingletonClass O] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℤ → Ω → O} (hX : ∀ t : ℤ, Measurable (X t)) (u : List O) :
    HasSum (fun a : O ↦ wordProb P X (u ++ [a])) (wordProb P X u) := by
  let e : O ≃ {w : List O // w.length = 1} :=
    { toFun := fun a ↦ ⟨[a], rfl⟩
      invFun := fun w ↦ w.1.get ⟨0, by simp [w.2]⟩
      left_inv := fun a ↦ rfl
      right_inv := fun ⟨w, hw⟩ ↦ by
        rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hw
        rfl }
  have hs := e.hasSum_iff.mpr (hasSum_wordProb_append_length (P := P) hX u 1)
  simpa [Function.comp_def, e] using hs

/-- Single-symbol right marginalization `∑' a : O, P(u ++ [a]) = P(u)`. -/
theorem tsum_wordProb_append_singleton [MeasurableSpace Ω] [MeasurableSpace O]
    [Countable O] [MeasurableSingletonClass O] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℤ → Ω → O} (hX : ∀ t : ℤ, Measurable (X t)) (u : List O) :
    (∑' a : O, wordProb P X (u ++ [a])) = wordProb P X u :=
  (hasSum_wordProb_append_singleton hX u).tsum_eq

/-- Word probabilities over all words of fixed length `k` have sum `1`. -/
theorem hasSum_wordProb_length [MeasurableSpace Ω] [MeasurableSpace O]
    [Countable O] [MeasurableSingletonClass O] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → O} (hX : ∀ t : ℤ, Measurable (X t)) (k : ℕ) :
    HasSum (fun w : {w : List O // w.length = k} ↦ wordProb P X w.1) 1 := by
  simpa using hasSum_wordProb_append_length (P := P) hX [] k

/-- Normalization over words of fixed length `k`: `∑' w : {w // w.length = k}, P(w) = 1`. -/
theorem tsum_wordProb_length [MeasurableSpace Ω] [MeasurableSpace O]
    [Countable O] [MeasurableSingletonClass O] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → O} (hX : ∀ t : ℤ, Measurable (X t)) (k : ℕ) :
    (∑' w : {w : List O // w.length = k}, wordProb P X w.1) = 1 :=
  (hasSum_wordProb_length hX k).tsum_eq

/-- Conditional probability `P(a | b)` of observing `a` immediately after `b`. -/
noncomputable def condWordProb [MeasurableSpace Ω] (P : Measure Ω) (X : ℤ → Ω → O)
    (a b : List O) : ℝ :=
  (P[wordEvent X 0 a | wordEvent X (-(b.length : ℤ)) b]).toReal

theorem condWordProb_def [MeasurableSpace Ω] (P : Measure Ω) (X : ℤ → Ω → O) (a b : List O) :
    condWordProb P X a b = (P[wordEvent X 0 a | wordEvent X (-(b.length : ℤ)) b]).toReal :=
  rfl

/-- Conditional word probabilities are non-negative. -/
theorem condWordProb_nonneg [MeasurableSpace Ω] (P : Measure Ω) (X : ℤ → Ω → O) (a b : List O) :
    0 ≤ condWordProb P X a b :=
  ENNReal.toReal_nonneg

/-- Conditional word probabilities are bounded above by `1`. -/
theorem condWordProb_le_one [MeasurableSpace Ω] (P : Measure Ω) (X : ℤ → Ω → O) (a b : List O) :
    condWordProb P X a b ≤ 1 := by
  have hle : P[wordEvent X 0 a | wordEvent X (-(b.length : ℤ)) b] ≤ 1 :=
    prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)

/-- Ratio formula `P(a | b) = P(b ++ a) / P(b)` for stationary processes. -/
theorem IsStationaryProcess.condWordProb_eq_div [MeasurableSpace Ω] [MeasurableSpace O]
    [MeasurableSingletonClass O] {P : Measure Ω} {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (a b : List O) :
    condWordProb P X a b = wordProb P X (b ++ a) / wordProb P X b := by
  rw [condWordProb_def,
    ProbabilityTheory.cond_apply (measurableSet_wordEvent hstat.measurable_coord _ b),
    ← wordEvent_append_neg]
  rw [hstat.measure_wordEvent_eq (-(b.length : ℤ)) 0 b,
    hstat.measure_wordEvent_eq (-(b.length : ℤ)) 0 (b ++ a)]
  by_cases hb : P (wordEvent X 0 b) = 0
  · have hba : P (wordEvent X 0 (b ++ a)) = 0 :=
      measure_mono_null (by rw [wordEvent_append]; exact Set.inter_subset_left) hb
    simp [wordProb, Measure.real, hb, hba]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
    rfl

/-- When `P(b) = 0`, `condWordProb P X a b = 0`. -/
theorem IsStationaryProcess.condWordProb_eq_zero_of_wordProb_eq_zero
    [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) {a b : List O} (hb : wordProb P X b = 0) :
    condWordProb P X a b = 0 := by
  rw [hstat.condWordProb_eq_div a b, hb, div_zero]

/-- Product rule `P(b ++ a) = P(a | b) * P(b)` for stationary finite-measure processes. -/
theorem IsStationaryProcess.wordProb_append_eq_condWordProb_mul
    [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (b a : List O) :
    wordProb P X (b ++ a) = condWordProb P X a b * wordProb P X b := by
  rw [hstat.condWordProb_eq_div a b]
  by_cases hb : wordProb P X b = 0
  · have hba : wordProb P X (b ++ a) = 0 :=
      le_antisymm ((wordProb_append_le_left P X b a).trans hb.le) (wordProb_nonneg P X _)
    simp [hb, hba]
  · exact (div_mul_cancel₀ _ hb).symm

/-- Conditional probability of the empty word given `b`. -/
theorem IsStationaryProcess.condWordProb_nil_left
    [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (b : List O) :
    condWordProb P X [] b = if wordProb P X b ≠ 0 then 1 else 0 := by
  rw [hstat.condWordProb_eq_div [] b, List.append_nil]
  split_ifs with hb
  · exact div_self hb
  · simp [not_not.mp hb]

/-- Conditioning on the empty word recovers the unconditional word probability `P(a)`. -/
theorem IsStationaryProcess.condWordProb_nil_right
    [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (a : List O) :
    condWordProb P X a [] = wordProb P X a := by
  simp [hstat.condWordProb_eq_div]

/-- Chain rule `P(b ++ w | c) = P(w | c ++ b) * P(b | c)` for conditional word probabilities. -/
theorem IsStationaryProcess.condWordProb_append
    [MeasurableSpace Ω] [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (w b c : List O) :
    condWordProb P X (b ++ w) c = condWordProb P X w (c ++ b) * condWordProb P X b c := by
  rw [hstat.condWordProb_eq_div (b ++ w) c, hstat.condWordProb_eq_div w (c ++ b),
    hstat.condWordProb_eq_div b c]
  by_cases hcb : wordProb P X (c ++ b) = 0
  · have hcbw : wordProb P X (c ++ (b ++ w)) = 0 := by
      rw [← List.append_assoc]
      exact le_antisymm ((wordProb_append_le_left P X (c ++ b) w).trans hcb.le)
        (wordProb_nonneg P X _)
    simp [hcb, hcbw]
  · rw [← List.append_assoc]
    field_simp [hcb]

end WordProb

/-! ### Section 3: Abstract OOMs -/

section AbstractOOM

variable {Ω O : Type*} [MeasurableSpace Ω]

/-- Future distribution function `g_{ā} : O^* → ℝ` associated with a past word `ā`. -/
noncomputable def futureDist (P : Measure Ω) (X : ℤ → Ω → O) (a b : List O) : ℝ :=
  if wordProb P X a ≠ 0 then condWordProb P X b a else 0

theorem futureDist_def (P : Measure Ω) (X : ℤ → Ω → O) (a b : List O) :
    futureDist P X a b = if wordProb P X a ≠ 0 then condWordProb P X b a else 0 :=
  rfl

/-- When `P(a) ≠ 0`, `futureDist P X a b = condWordProb P X b a`. -/
theorem futureDist_of_wordProb_ne_zero (P : Measure Ω) (X : ℤ → Ω → O) {a : List O}
    (ha : wordProb P X a ≠ 0) (b : List O) :
    futureDist P X a b = condWordProb P X b a := by
  simp [futureDist, ha]

/-- When `P(a) = 0`, `futureDist P X a b = 0`. -/
theorem futureDist_of_wordProb_eq_zero (P : Measure Ω) (X : ℤ → Ω → O) {a : List O}
    (ha : wordProb P X a = 0) (b : List O) :
    futureDist P X a b = 0 := by
  simp [futureDist, ha]

/-- When `P(a) = 0`, the future distribution function `futureDist P X a` is identically zero. -/
theorem futureDist_eq_zero_of_wordProb_eq_zero (P : Measure Ω) (X : ℤ → Ω → O) {a : List O}
    (ha : wordProb P X a = 0) :
    futureDist P X a = 0 := by
  ext b
  exact futureDist_of_wordProb_eq_zero P X ha b

/-- Future distributions take values ≥ `0`. -/
theorem futureDist_nonneg (P : Measure Ω) (X : ℤ → Ω → O) (a b : List O) :
    0 ≤ futureDist P X a b := by
  by_cases ha : wordProb P X a = 0
  · simp [futureDist, ha]
  · simp [futureDist, ha, condWordProb_nonneg]

/-- Future distributions are bounded above by `1`. -/
theorem futureDist_le_one (P : Measure Ω) (X : ℤ → Ω → O) (a b : List O) :
    futureDist P X a b ≤ 1 := by
  by_cases ha : wordProb P X a = 0
  · simp [futureDist, ha]
  · simp [futureDist, ha, condWordProb_le_one]

/-- Ratio characterization `g_a(b) = P(a ++ b) / P(a)` for stationary processes. -/
theorem IsStationaryProcess.futureDist_eq_div [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (a b : List O) :
    futureDist P X a b = wordProb P X (a ++ b) / wordProb P X a := by
  by_cases ha : wordProb P X a = 0
  · simp [futureDist, ha]
  · simp [futureDist, ha, hstat.condWordProb_eq_div b a]

@[simp]
theorem IsStationaryProcess.futureDist_nil_left [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (b : List O) :
    futureDist P X [] b = wordProb P X b := by
  simp [hstat.futureDist_eq_div]

/-- Value of `g_a([])` at the empty future word. -/
theorem IsStationaryProcess.futureDist_nil_right [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (a : List O) :
    futureDist P X a [] = if wordProb P X a ≠ 0 then 1 else 0 := by
  rw [hstat.futureDist_eq_div a [], List.append_nil]
  split_ifs with ha
  · exact div_self ha
  · simp [not_not.mp ha]

theorem IsStationaryProcess.futureDist_eq_zero_iff [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (a : List O) :
    futureDist P X a = 0 ↔ wordProb P X a = 0 := by
  constructor
  · intro hzero
    have h := congrFun hzero []
    rw [hstat.futureDist_nil_right] at h
    by_contra hne
    simp [hne] at h
  · intro ha
    exact futureDist_eq_zero_of_wordProb_eq_zero P X ha

/-- Summing `g_a(b)` over all words `b` of fixed length `k` yields `1` if `P(a) ≠ 0` and `0`
otherwise. -/
theorem IsStationaryProcess.hasSum_futureDist_length [MeasurableSpace O]
    [Countable O] [MeasurableSingletonClass O] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℤ → Ω → O} (hstat : IsStationaryProcess P X) (a : List O) (k : ℕ) :
    HasSum (fun b : {w : List O // w.length = k} ↦ futureDist P X a b.1)
      (if wordProb P X a ≠ 0 then 1 else 0) := by
  have heq : (fun b : {w : List O // w.length = k} ↦ futureDist P X a b.1) =
      fun b : {w : List O // w.length = k} ↦ wordProb P X (a ++ b.1) / wordProb P X a := by
    ext b
    exact hstat.futureDist_eq_div a b.1
  rw [heq]
  by_cases ha : wordProb P X a = 0
  · simp [ha, hasSum_zero]
  · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte]
    have hs := (hasSum_wordProb_append_length (P := P) hstat.measurable_coord a k).div_const
      (wordProb P X a)
    simpa [div_self ha] using hs

/-- `tsum` normalization of `g_a` over words of length `k`. -/
theorem IsStationaryProcess.tsum_futureDist_length [MeasurableSpace O]
    [Countable O] [MeasurableSingletonClass O] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℤ → Ω → O} (hstat : IsStationaryProcess P X) (a : List O) (k : ℕ) :
    (∑' b : {w : List O // w.length = k}, futureDist P X a b.1) =
      if wordProb P X a ≠ 0 then 1 else 0 :=
  (hstat.hasSum_futureDist_length a k).tsum_eq

/-- One-step shift relation `g_b(a :: w) = P([a] | b) * g_{b ++ [a]}(w)`. -/
theorem IsStationaryProcess.futureDist_cons_eq [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (b : List O) (a : O) (w : List O) :
    futureDist P X b (a :: w) = condWordProb P X [a] b * futureDist P X (b ++ [a]) w := by
  rw [hstat.futureDist_eq_div b (a :: w), hstat.condWordProb_eq_div [a] b,
    hstat.futureDist_eq_div (b ++ [a]) w]
  by_cases hba : wordProb P X (b ++ [a]) = 0
  · have hbaw : wordProb P X (b ++ a :: w) = 0 := by
      have happ : b ++ a :: w = (b ++ [a]) ++ w := by simp
      rw [happ]
      exact le_antisymm ((wordProb_append_le_left P X (b ++ [a]) w).trans hba.le)
        (wordProb_nonneg P X _)
    simp [hba, hbaw]
  · have happ : b ++ a :: w = (b ++ [a]) ++ w := by simp
    rw [happ]
    field_simp [hba]

/-- Functional form of the one-step shift relation for `futureDist`. -/
theorem IsStationaryProcess.futureDist_cons_eq_smul [MeasurableSpace O] [MeasurableSingletonClass O]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (b : List O) (a : O) :
    (fun w ↦ futureDist P X b (a :: w)) =
      condWordProb P X [a] b • futureDist P X (b ++ [a]) := by
  ext w
  exact hstat.futureDist_cons_eq b a w

/-- The space `G` of future distributions, defined as the real linear span of `{g_{ā} | ā ∈ O^*}`
inside `O^* → ℝ`. -/
noncomputable def FutureDistSpace (P : Measure Ω) (X : ℤ → Ω → O) :
    Submodule ℝ (List O → ℝ) :=
  Submodule.span ℝ (Set.range (futureDist P X))

theorem futureDistSpace_def (P : Measure Ω) (X : ℤ → Ω → O) :
    FutureDistSpace P X = Submodule.span ℝ (Set.range (futureDist P X)) :=
  rfl

/-- Every generator `futureDist P X a` belongs to `FutureDistSpace P X`. -/
theorem futureDist_mem_futureDistSpace (P : Measure Ω) (X : ℤ → Ω → O) (a : List O) :
    futureDist P X a ∈ FutureDistSpace P X :=
  Submodule.subset_span ⟨a, rfl⟩

theorem mem_futureDistSpace_iff (P : Measure Ω) (X : ℤ → Ω → O) (g : List O → ℝ) :
    g ∈ FutureDistSpace P X ↔ g ∈ Submodule.span ℝ (Set.range (futureDist P X)) :=
  Iff.rfl

/-- Canonical vector in `FutureDistSpace P X` corresponding to `g_{ā}`. -/
noncomputable def futureDistVec (P : Measure Ω) (X : ℤ → Ω → O) (a : List O) :
    FutureDistSpace P X :=
  ⟨futureDist P X a, futureDist_mem_futureDistSpace P X a⟩

@[simp]
theorem coe_futureDistVec (P : Measure Ω) (X : ℤ → Ω → O) (a : List O) :
    (futureDistVec P X a : List O → ℝ) = futureDist P X a :=
  rfl

theorem IsStationaryProcess.futureDistVec_eq_zero_iff [MeasurableSpace O]
    [MeasurableSingletonClass O] {P : Measure Ω} {X : ℤ → Ω → O}
    (hstat : IsStationaryProcess P X) (a : List O) :
    futureDistVec P X a = 0 ↔ wordProb P X a = 0 := by
  rw [Subtype.ext_iff, coe_futureDistVec, Submodule.coe_zero, hstat.futureDist_eq_zero_iff]

/-- The vectors `futureDistVec P X a` (`a ∈ O^*`) span `FutureDistSpace P X`. -/
theorem span_range_futureDistVec (P : Measure Ω) (X : ℤ → Ω → O) :
    Submodule.span ℝ (Set.range (futureDistVec P X)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨g, hg⟩ _
  have himg : (FutureDistSpace P X).subtype '' Set.range (futureDistVec P X) =
      Set.range (futureDist P X) := by
    ext f
    simp [futureDistVec]
  have hmap : (Submodule.span ℝ (Set.range (futureDistVec P X))).map
      (FutureDistSpace P X).subtype = FutureDistSpace P X := by
    rw [Submodule.map_span, himg, futureDistSpace_def]
  have hg' : g ∈ (Submodule.span ℝ (Set.range (futureDistVec P X))).map
      (FutureDistSpace P X).subtype := hmap.symm ▸ hg
  rcases hg' with ⟨v, hv, rfl⟩
  exact hv

/-- Existence of a word-indexed Hamel basis `Λ ⊆ O^*` whose basis vectors are `g_{c̄}` for
`c̄ ∈ Λ`. -/
theorem exists_word_basis (P : Measure Ω) (X : ℤ → Ω → O) :
    ∃ (Λ : Set (List O)) (B : Module.Basis Λ ℝ (FutureDistSpace P X)),
      ∀ c : Λ, B c = futureDistVec P X c.1 := by
  classical
  let b0 := Module.Basis.ofSpan (span_range_futureDistVec P X).ge
  have hb0_sub : Set.range b0 ⊆ Set.range (futureDistVec P X) :=
    Module.Basis.ofSpan_subset (span_range_futureDistVec P X).ge
  have hmem : ∀ x, ∃ w : List O, futureDistVec P X w = b0 x := fun x ↦ hb0_sub ⟨x, rfl⟩
  choose word hword using hmem
  let Λ : Set (List O) := Set.range word
  have hinj : Function.Injective word := by
    intro x y hxy
    have h1 : futureDistVec P X (word x) = b0 x := hword x
    have h2 : futureDistVec P X (word y) = b0 y := hword y
    rw [hxy] at h1
    exact b0.injective (h1.symm.trans h2)
  let e := Equiv.ofInjective word hinj
  refine ⟨Λ, b0.reindex e, fun c ↦ ?_⟩
  obtain ⟨x, hx⟩ := e.surjective c
  rw [← hx, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  exact (hword x).symm

/-- Every word `c` indexing a Hamel basis of `FutureDistSpace P X` has nonzero probability. -/
theorem wordProb_ne_zero_of_mem_word_basis {P : Measure Ω} {X : ℤ → Ω → O}
    {Λ : Set (List O)} (B : Module.Basis Λ ℝ (FutureDistSpace P X))
    (hB : ∀ c : Λ, B c = futureDistVec P X c.1) {c : List O} (hc : c ∈ Λ) :
    wordProb P X c ≠ 0 := by
  intro hzero
  have hne : B ⟨c, hc⟩ ≠ 0 := B.ne_zero ⟨c, hc⟩
  apply hne
  rw [hB ⟨c, hc⟩]
  ext w
  simp [futureDist_of_wordProb_eq_zero P X hzero]

/-- Over a countable observation space `O`, `FutureDistSpace P X` has dimension at most `ℵ₀`. -/
theorem futureDistSpace_rank_le_aleph0 [Countable O] (P : Measure Ω) (X : ℤ → Ω → O) :
    Module.rank ℝ (FutureDistSpace P X) ≤ Cardinal.aleph0 := by
  have hspan : Submodule.span ℝ (Set.range (futureDistVec P X)) = ⊤ :=
    span_range_futureDistVec P X
  have hrank : Module.rank ℝ (FutureDistSpace P X) ≤ #(Set.range (futureDistVec P X)) := by
    rw [← rank_top ℝ (FutureDistSpace P X), ← hspan]
    exact rank_span_le (Set.range (futureDistVec P X))
  have hcard : #(Set.range (futureDistVec P X)) ≤ Cardinal.aleph0 :=
    Cardinal.mk_range_le.trans Cardinal.mk_le_aleph0
  exact hrank.trans hcard

/-- Canonical observable operator `t_a : G →ₗ[ℝ] G` for `a ∈ O`. -/
noncomputable def obsOp [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) :
    FutureDistSpace P X →ₗ[ℝ] FutureDistSpace P X where
  toFun g := ⟨fun w ↦ (g : List O → ℝ) (a :: w), by
    let L : (List O → ℝ) →ₗ[ℝ] (List O → ℝ) :=
      { toFun := fun f w ↦ f (a :: w)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hle : FutureDistSpace P X ≤ (FutureDistSpace P X).comap L := by
      rw [futureDistSpace_def, Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      change L (futureDist P X b) ∈ FutureDistSpace P X
      have hshift : L (futureDist P X b) =
          condWordProb P X [a] b • futureDist P X (b ++ [a]) := by
        ext w
        exact hstat.futureDist_cons_eq b a w
      rw [hshift]
      exact Submodule.smul_mem _ _ (futureDist_mem_futureDistSpace P X (b ++ [a]))
    exact hle g.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem obsOp_apply_coe [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) (g : FutureDistSpace P X) (w : List O) :
    (obsOp P X hstat a g : List O → ℝ) w = (g : List O → ℝ) (a :: w) :=
  rfl

@[simp]
theorem obsOp_futureDistVec [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O) (c : List O) :
    obsOp P X hstat a (futureDistVec P X c) =
      condWordProb P X [a] c • futureDistVec P X (c ++ [a]) := by
  ext w
  exact hstat.futureDist_cons_eq c a w

/-- The Hamel-basis construction `B.constr ℝ (fun c ↦ P(a | c) • g_{c ++ [a]})` equals the
canonical observable operator `obsOp P X hstat a` for every word-indexed basis `B` of `G`. -/
theorem obsOp_eq_constr [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O)
    {Λ : Set (List O)} (B : Module.Basis Λ ℝ (FutureDistSpace P X))
    (hB : ∀ c : Λ, B c = futureDistVec P X c.1) :
    B.constr ℝ (fun c : Λ ↦ condWordProb P X [a] c.1 • futureDistVec P X (c.1 ++ [a])) =
      obsOp P X hstat a := by
  apply B.ext
  intro c
  rw [Module.Basis.constr_basis, hB c, obsOp_futureDistVec]

/-- Basis independence of the observable operator `t_a`: any two word-indexed Hamel bases
`(Λ₁, B₁)` and `(Λ₂, B₂)` of `G` define the exact same linear operator on `G`. -/
theorem obsOp_basis_independent [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (a : O)
    {Λ₁ Λ₂ : Set (List O)}
    (B₁ : Module.Basis Λ₁ ℝ (FutureDistSpace P X))
    (B₂ : Module.Basis Λ₂ ℝ (FutureDistSpace P X))
    (hB₁ : ∀ c : Λ₁, B₁ c = futureDistVec P X c.1)
    (hB₂ : ∀ c : Λ₂, B₂ c = futureDistVec P X c.1) :
    B₁.constr ℝ (fun c : Λ₁ ↦ condWordProb P X [a] c.1 • futureDistVec P X (c.1 ++ [a])) =
      B₂.constr ℝ (fun c : Λ₂ ↦ condWordProb P X [a] c.1 • futureDistVec P X (c.1 ++ [a])) := by
  rw [obsOp_eq_constr P X hstat a B₁ hB₁, obsOp_eq_constr P X hstat a B₂ hB₂]

/-- Multi-symbol observable operator `t_{b̄} = t_{b_k} ∘ ... ∘ t_{b₁}` for `b̄ = [b₁, ..., b_k]`. -/
noncomputable def obsOpWord [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) :
    List O → (FutureDistSpace P X →ₗ[ℝ] FutureDistSpace P X)
  | [] => LinearMap.id
  | a :: w => (obsOpWord P X hstat w).comp (obsOp P X hstat a)

@[simp]
theorem obsOpWord_nil [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) :
    obsOpWord P X hstat [] = LinearMap.id :=
  rfl

@[simp]
theorem obsOpWord_cons [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X)
    (a : O) (w : List O) :
    obsOpWord P X hstat (a :: w) = (obsOpWord P X hstat w).comp (obsOp P X hstat a) :=
  rfl

@[simp]
theorem obsOpWord_singleton [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X)
    (a : O) :
    obsOpWord P X hstat [a] = obsOp P X hstat a := by
  simp

/-- Composition law `t_{u ++ v} = t_v ∘ t_u` for multi-symbol observable operators. -/
theorem obsOpWord_append [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X)
    (u v : List O) :
    obsOpWord P X hstat (u ++ v) =
      (obsOpWord P X hstat v).comp (obsOpWord P X hstat u) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, obsOpWord_cons, ih, LinearMap.comp_assoc]

@[simp]
theorem obsOpWord_apply_coe [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X)
    (w : List O) (g : FutureDistSpace P X) (u : List O) :
    (obsOpWord P X hstat w g : List O → ℝ) u = (g : List O → ℝ) (w ++ u) := by
  induction w generalizing g with
  | nil => simp
  | cons a w ih =>
    simp only [obsOpWord_cons, LinearMap.comp_apply, ih, obsOp_apply_coe, List.cons_append]

/-- Action of `obsOpWord` on a future distribution generator `futureDistVec P X c`. -/
theorem obsOpWord_futureDistVec [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X)
    (c w : List O) :
    obsOpWord P X hstat w (futureDistVec P X c) =
      condWordProb P X w c • futureDistVec P X (c ++ w) := by
  induction w generalizing c with
  | nil =>
    simp only [obsOpWord_nil, LinearMap.id_apply, List.append_nil, hstat.condWordProb_nil_left]
    split_ifs with hc
    · simp
    · ext u
      simp [futureDist_of_wordProb_eq_zero P X (not_not.mp hc)]
  | cons a w ih =>
    simp only [obsOpWord_cons, LinearMap.comp_apply, obsOp_futureDistVec, map_smul, ih,
      smul_smul, List.append_assoc]
    have hchain := hstat.condWordProb_append w [a] c
    have hcons : [a] ++ w = a :: w := rfl
    rw [hcons] at hchain
    rw [mul_comm, ← hchain]
    simp

/-- Evaluation functional `σ : G →ₗ[ℝ] ℝ` given by `σ(g) = g(ε)`. -/
noncomputable def evalEmpty (P : Measure Ω) (X : ℤ → Ω → O) :
    FutureDistSpace P X →ₗ[ℝ] ℝ where
  toFun g := (g : List O → ℝ) []
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem evalEmpty_apply (P : Measure Ω) (X : ℤ → Ω → O) (g : FutureDistSpace P X) :
    evalEmpty P X g = (g : List O → ℝ) [] :=
  rfl

/-- Evaluation of `σ` on `futureDistVec P X a` gives `1` if `P(a) ≠ 0` and `0` otherwise. -/
theorem evalEmpty_futureDistVec [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X)
    (a : List O) :
    evalEmpty P X (futureDistVec P X a) = if wordProb P X a ≠ 0 then 1 else 0 := by
  simp [hstat.futureDist_nil_right]

/-- Abstract OOM quadruple `({t_a}_{a ∈ O}, σ, g_ε, G)`. -/
@[ext]
structure AbstractOOM (O : Type*) (G : Type*) [AddCommGroup G] [Module ℝ G] where
  /-- Observable operator `t_a : G →ₗ[ℝ] G` associated with observation `a ∈ O`. -/
  obs : O → (G →ₗ[ℝ] G)
  /-- Linear evaluation functional `σ : G →ₗ[ℝ] ℝ`. -/
  eval : G →ₗ[ℝ] ℝ
  /-- Initial state vector `g_ε ∈ G`. -/
  init : G

/-- Multi-symbol operator `t_{w}` for an abstract OOM. -/
def AbstractOOM.obsWord {O G : Type*} [AddCommGroup G] [Module ℝ G]
    (M : AbstractOOM O G) : List O → (G →ₗ[ℝ] G)
  | [] => LinearMap.id
  | a :: w => (M.obsWord w).comp (M.obs a)

@[simp]
theorem AbstractOOM.obsWord_nil {O G : Type*} [AddCommGroup G] [Module ℝ G]
    (M : AbstractOOM O G) : M.obsWord [] = LinearMap.id := rfl

@[simp]
theorem AbstractOOM.obsWord_cons {O G : Type*} [AddCommGroup G] [Module ℝ G]
    (M : AbstractOOM O G) (a : O) (w : List O) :
    M.obsWord (a :: w) = (M.obsWord w).comp (M.obs a) := rfl

/-- Composition law `M.obsWord (u ++ v) = M.obsWord v ∘ M.obsWord u` for an abstract OOM. -/
theorem AbstractOOM.obsWord_append {O G : Type*} [AddCommGroup G] [Module ℝ G]
    (M : AbstractOOM O G) (u v : List O) :
    M.obsWord (u ++ v) = (M.obsWord v).comp (M.obsWord u) := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, LinearMap.comp_assoc]

/-- Probability assigned to a finite word `w` by an abstract OOM. -/
def AbstractOOM.wordProb {O G : Type*} [AddCommGroup G] [Module ℝ G]
    (M : AbstractOOM O G) (w : List O) : ℝ :=
  M.eval (M.obsWord w M.init)

/-- Canonical abstract OOM `( {t_a}_{a ∈ O}, σ, g_ε, G )` associated with a stationary process. -/
noncomputable def canonicalOOM [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O) (hstat : IsStationaryProcess P X) :
    AbstractOOM O (FutureDistSpace P X) where
  obs := obsOp P X hstat
  eval := evalEmpty P X
  init := futureDistVec P X []

@[simp]
theorem canonicalOOM_obsWord [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsFiniteMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (w : List O) :
    (canonicalOOM P X hstat).obsWord w = obsOpWord P X hstat w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [AbstractOOM.obsWord_cons, obsOpWord_cons, ih]
    rfl

/-- Process dimension defined as the vector space dimension `dim ℝ G` of `FutureDistSpace P X`. -/
noncomputable def processDim (P : Measure Ω) (X : ℤ → Ω → O) : Cardinal :=
  Module.rank ℝ (FutureDistSpace P X)

/-- A process is finite-dimensional when `FutureDistSpace P X` is finite-dimensional over `ℝ`. -/
def IsFiniteDimensionalProcess (P : Measure Ω) (X : ℤ → Ω → O) : Prop :=
  FiniteDimensional ℝ (FutureDistSpace P X)

/-- `IsFiniteDimensionalProcess P X` holds iff `processDim P X < ℵ₀`. -/
theorem isFiniteDimensionalProcess_iff_processDim_lt_aleph0 (P : Measure Ω) (X : ℤ → Ω → O) :
    IsFiniteDimensionalProcess P X ↔ processDim P X < Cardinal.aleph0 := by
  constructor
  · intro h
    have : Module.Finite ℝ (FutureDistSpace P X) := h
    exact Module.rank_lt_aleph0 ℝ (FutureDistSpace P X)
  · intro h
    obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := ℝ) (M := FutureDistSpace P X)
    have hfin : Finite ι := b.finite_index_of_rank_lt_aleph0 h
    exact Module.Finite.of_basis b

/-- Fundamental theorem of OOMs: for any finite word `w`,
`P(w) = σ(t_w g_ε)`. -/
theorem fundamental_theorem_oom [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (w : List O) :
    wordProb P X w = evalEmpty P X (obsOpWord P X hstat w (futureDistVec P X [])) := by
  have hobs := obsOpWord_futureDistVec P X hstat [] w
  rw [List.nil_append, hstat.condWordProb_nil_right] at hobs
  rw [hobs, map_smul, evalEmpty_futureDistVec P X hstat w]
  by_cases hw : wordProb P X w = 0
  · simp [hw]
  · simp [hw]

/-- Fundamental theorem of OOMs indexed by `a : Fin n → O`:
`P(a₁ ... a_n) = σ(t_{a_n} ... t_{a₁} g_ε)`. -/
theorem fundamental_theorem_oom_fin [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) {n : ℕ} (a : Fin n → O) :
    wordProb P X (List.ofFn a) =
      evalEmpty P X (obsOpWord P X hstat (List.ofFn a) (futureDistVec P X [])) :=
  fundamental_theorem_oom P X hstat (List.ofFn a)

/-- The canonical OOM of a stationary probability process reproduces every word probability. -/
theorem canonicalOOM_wordProb_eq [MeasurableSpace O] [MeasurableSingletonClass O]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℤ → Ω → O)
    (hstat : IsStationaryProcess P X) (w : List O) :
    (canonicalOOM P X hstat).wordProb w = wordProb P X w := by
  rw [AbstractOOM.wordProb, canonicalOOM_obsWord]
  exact (fundamental_theorem_oom P X hstat w).symm

end AbstractOOM

/-! ### Non-Vacuity Witness: Fair Alternating Binary Process -/

section Witness

/-- Period-2 alternating binary process on `Ω = Bool` with uniform probability measure. -/
private def altProcess (t : ℤ) (ω : Bool) : Bool :=
  if t % 2 = 0 then ω else !ω

private noncomputable def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private theorem isProbabilityMeasure_fairCoinMeasure :
    IsProbabilityMeasure fairCoinMeasure := by
  constructor
  simp only [fairCoinMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private theorem isStationaryProcess_altProcess :
    IsStationaryProcess fairCoinMeasure altProcess := by
  refine ⟨fun t ↦ measurable_of_countable _, fun k t a l ↦ ?_⟩
  rcases Int.even_or_odd l with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hstep : ∀ s : ℤ, altProcess (s + l) = altProcess s := by
      intro s
      ext ω
      have hmod : (s + l) % 2 = s % 2 := by omega
      simp [altProcess, hmod]
    simp [hstep]
  · have hstep : ∀ s : ℤ, altProcess (s + l) = fun ω ↦ altProcess s (!ω) := by
      intro s
      ext ω
      by_cases hs : s % 2 = 0
      · have hs' : (s + l) % 2 ≠ 0 := by omega
        simp [altProcess, hs, hs']
      · have hs' : (s + l) % 2 = 0 := by omega
        simp [altProcess, hs, hs']
    have hswap : ∀ E : Set Bool, fairCoinMeasure (Bool.not ⁻¹' E) = fairCoinMeasure E := by
      intro E
      classical
      simp only [fairCoinMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply]
      by_cases ht : true ∈ E <;> by_cases hf : false ∈ E <;>
        simp [ht, hf, add_comm]
    have hset : {ω | ∀ i : Fin k, altProcess (t i + l) ω = a i} =
        Bool.not ⁻¹' {ω | ∀ i : Fin k, altProcess (t i) ω = a i} := by
      ext ω
      simp [hstep]
    rw [hset, hswap]

end Witness

end Papers.arxiv_2404_12070
