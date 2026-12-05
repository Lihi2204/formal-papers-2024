module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Barbay, "Fun Maximizing Search,
   (Non) Instance Optimality, and Video Games for Parrots", arXiv:2403.06547,
   https://arxiv.org/abs/2403.06547. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Fun-Maximizing Search Framework (`arXiv:2403.06547`)

Core definitions and framework lemmas for Jérémy Barbay's
*Fun Maximizing Search, (Non) Instance Optimality, and Video Games for Parrots*
(`arXiv:2403.06547`, Sections 1.1.2 and 2).

We model one-dimensional Computerized Adaptive Testing (CAT) algorithms over `Cslib`'s
threshold-probe query monad `Cslib.FreeM Cslib.Query.ProbeQuery ℕ`
(`CslibFrontier.Algorithms.Lean.Query.BinarySearch`).

## Main definitions

* `Papers.arxiv_2403_06547.thresholdPred`, `thresholdOracle`, `difficultyPred`:
  monotone-threshold subjects and their equivalence with monotonically decreasing difficulty
  arrays (Section 1.1.2, `main.tex:314, 462`).
* `Papers.arxiv_2403_06547.IsCorrectCAT`, `IsCorrectAntitoneCAT`:
  correctness of a CAT algorithm on `[lo, hi)`.
* `Papers.arxiv_2403_06547.Frustration`, `negativeTests`, `positiveTests`, `totalTests`,
  `frustration`: the two-dimensional frustration measure `Φ(A, S, t) = (negative, total)`
  (Definition 1, `main.tex:579-586`).
* `Papers.arxiv_2403_06547.MoreFun`, `LessFun`, `FunNonComparable`:
  literal relations from Definition 2 (`main.tex:604-630`), together with the standard Pareto
  strict partial order `ParetoMoreFun` / `ParetoLessFun` / `ParetoNonComparable`.
* `Papers.arxiv_2403_06547.binaryOnes`, `binaryZeroes`:
  binary-digit counts used in the statements of Section 3 (`main.tex:713-754`).
* `Papers.arxiv_2403_06547.IsTotalInstanceOptimal`, `IsFrustrationInstanceOptimal`,
  `IsNegativeInstanceOptimal`: instance-optimality notions for CAT algorithm families
  (`main.tex:644-646, 771-782`).

## Main results

* `difficultyPred_eq_thresholdPred`: every monotonically decreasing difficulty array on `[lo, hi)`
  induces a unique threshold predicate `thresholdPred p` with `lo ≤ p ≤ hi`.
* `isStrictOrder_moreFun`: `MoreFun` is a strict partial order on `Frustration`.
* `not_lessFun_converse_of_moreFun`, `not_trans_lessFun`,
  `exists_moreFun_and_reverse_nonComparable`: counterexamples showing that literal `LessFun` in
  Definition 2 (`main.tex:613-616`) is neither transitive nor the converse of `MoreFun`.
* `isStrictOrder_paretoMoreFun`, `isStrictOrder_paretoLessFun`: the Pareto repair is a strict
  partial order whose converse is `ParetoLessFun` and subsumes both `MoreFun` and `LessFun`.
-/

public section

namespace Papers.arxiv_2403_06547

open Cslib
open Cslib.FreeM
open Cslib.Query

/-! ### Threshold Subjects and Difficulty Arrays (Section 1.1.2) -/

/-- Threshold predicate for a subject with knowledge threshold `p`: the subject succeeds (`true`)
on items with index `i < p` and fails (`false`, a negative test) on items with index `i ≥ p`. -/
@[expose] def thresholdPred (p : ℕ) : ℕ → Bool :=
  fun i ↦ decide (i < p)

/-- Query oracle corresponding to a subject with knowledge threshold `p`. -/
@[expose] def thresholdOracle (p : ℕ) : {ι : Type} → ProbeQuery ι → ι :=
  ProbeQuery.oracleOf (thresholdPred p)

/-- Evaluating `thresholdPred p` at `i` returns `true` iff `i < p`. -/
@[simp] theorem thresholdPred_eq_true_iff (p i : ℕ) :
    thresholdPred p i = true ↔ i < p :=
  decide_eq_true_iff

/-- Evaluating `thresholdPred p` at `i` returns `false` iff `p ≤ i`. -/
@[simp] theorem thresholdPred_eq_false_iff (p i : ℕ) :
    thresholdPred p i = false ↔ p ≤ i := by
  simp [thresholdPred]

/-- Probing `thresholdOracle p` at `m` returns `thresholdPred p m`. -/
@[simp] theorem thresholdOracle_probe (p m : ℕ) :
    thresholdOracle p (.probe m) = thresholdPred p m :=
  rfl

/-- `thresholdPred p` is antitone in the `lowerBound_spec` sense on every interval `[lo, hi)`. -/
theorem thresholdPred_antitone (p lo hi : ℕ) :
    ∀ m m', lo ≤ m → m ≤ m' → m' < hi →
      thresholdPred p m' = true → thresholdPred p m = true := by
  intro m m' _ hmm' _ hm'
  rw [thresholdPred_eq_true_iff] at hm' ⊢
  omega

/-- Boolean test induced by a monotonically decreasing difficulty array `D` and target success
threshold `t` (`main.tex:314, 462, 465`): item `i` is answered positively iff `t < D i`. -/
@[expose] def difficultyPred {α : Type*} [LinearOrder α] (D : ℕ → α) (t : α) : ℕ → Bool :=
  fun i ↦ decide (t < D i)

/-- Evaluating `difficultyPred D t` at `i` returns `true` iff `t < D i`. -/
@[simp] theorem difficultyPred_eq_true_iff {α : Type*} [LinearOrder α]
    (D : ℕ → α) (t : α) (i : ℕ) :
    difficultyPred D t i = true ↔ t < D i :=
  decide_eq_true_iff

/-- Evaluating `difficultyPred D t` at `i` returns `false` iff `D i ≤ t`. -/
@[simp] theorem difficultyPred_eq_false_iff {α : Type*} [LinearOrder α]
    (D : ℕ → α) (t : α) (i : ℕ) :
    difficultyPred D t i = false ↔ D i ≤ t := by
  simp [difficultyPred]

/-- Every monotonically decreasing difficulty array `D` and threshold `t` on `[lo, hi)` coincides on
`[lo, hi)` with `thresholdPred p` for a unique insertion rank `p ∈ [lo, hi]`. -/
theorem exists_unique_threshold_of_antitone {α : Type*} [LinearOrder α]
    (D : ℕ → α) (t : α) {lo hi : ℕ} (hle : lo ≤ hi)
    (hanti : ∀ i j, lo ≤ i → i ≤ j → j < hi → D j ≤ D i) :
    ∃! p, lo ≤ p ∧ p ≤ hi ∧
      ∀ i, lo ≤ i → i < hi → difficultyPred D t i = thresholdPred p i := by
  have hmono : ∀ m m', lo ≤ m → m ≤ m' → m' < hi →
      difficultyPred D t m' = true → difficultyPred D t m = true := by
    intro m m' hlm hmm' hm'h hm'
    simp only [difficultyPred, decide_eq_true_eq] at hm' ⊢
    exact lt_of_lt_of_le hm' (hanti m m' hlm hmm' hm'h)
  have hspec := Cslib.Algorithms.Lean.lowerBound_spec (difficultyPred D t) hmono
  refine ⟨Cslib.Algorithms.Lean.lowerBound (difficultyPred D t) lo hi, ?_, ?_⟩
  · refine ⟨hspec.1, by simpa [Nat.max_eq_right hle] using hspec.2.1, fun i hli hih ↦ ?_⟩
    by_cases hip : i < Cslib.Algorithms.Lean.lowerBound (difficultyPred D t) lo hi
    · rw [hspec.2.2.1 i hli hip, (thresholdPred_eq_true_iff _ _).mpr hip]
    · have hpi : Cslib.Algorithms.Lean.lowerBound (difficultyPred D t) lo hi ≤ i :=
        Nat.le_of_not_lt hip
      rw [hspec.2.2.2 i hpi hih, (thresholdPred_eq_false_iff _ _).mpr hpi]
  · intro q ⟨hlq, hqh, hq⟩
    set p := Cslib.Algorithms.Lean.lowerBound (difficultyPred D t) lo hi
    have hp_le : p ≤ hi := by simpa [Nat.max_eq_right hle] using hspec.2.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hq q hlq (lt_of_lt_of_le hlt hp_le)
      have h2 := hspec.2.2.1 q hlq hlt
      simp only [h2, thresholdPred, lt_irrefl, decide_false, Bool.true_eq_false] at h1
    · have h1 := hq p hspec.1 (lt_of_lt_of_le hgt hqh)
      have h2 := hspec.2.2.2 p le_rfl (lt_of_lt_of_le hgt hqh)
      simp only [h2, thresholdPred, hgt, decide_true, Bool.false_eq_true] at h1

/-! ### Correctness of CAT Algorithms -/

/-- A query algorithm `A : FreeM ProbeQuery ℕ` is a correct one-dimensional CAT algorithm on
`[lo, hi)` if it identifies every subject knowledge threshold `p ∈ [lo, hi]`. -/
def IsCorrectCAT (A : FreeM ProbeQuery ℕ) (lo hi : ℕ) : Prop :=
  ∀ p, lo ≤ p → p ≤ hi → A.eval (thresholdOracle p) = p

/-- Characterization of `IsCorrectCAT`. -/
theorem isCorrectCAT_iff (A : FreeM ProbeQuery ℕ) (lo hi : ℕ) :
    IsCorrectCAT A lo hi ↔ ∀ p, lo ≤ p → p ≤ hi → A.eval (thresholdOracle p) = p := by
  rfl

/-- A query algorithm `A` queries only indices inside `[lo, hi)` if its evaluation and query
counts depend only on the oracle values on `[lo, hi)`. We define this inductively on `FreeM`. -/
def QueriesWithin {α : Type} (lo hi : ℕ) : FreeM ProbeQuery α → Prop
  | .pure _ => True
  | .liftBind (.probe m) cont => lo ≤ m ∧ m < hi ∧ ∀ b, QueriesWithin lo hi (cont b)

/-- `pure a` trivially queries within `[lo, hi)`. -/
@[simp] theorem queriesWithin_pure {α : Type} (lo hi : ℕ) (a : α) :
    QueriesWithin lo hi (pure a : FreeM ProbeQuery α) := by
  trivial

/-- `ProbeQuery.ask m` queries within `[lo, hi)` iff `lo ≤ m ∧ m < hi`. -/
theorem queriesWithin_ask {lo hi m : ℕ} (hlo : lo ≤ m) (hhi : m < hi) :
    QueriesWithin lo hi (ProbeQuery.ask m) := by
  exact ⟨hlo, hhi, fun _ ↦ trivial⟩

/-- `QueriesWithin` is closed under monadic bind. -/
theorem queriesWithin_bind {α β : Type} {lo hi : ℕ} {t : FreeM ProbeQuery α}
    {f : α → FreeM ProbeQuery β}
    (ht : QueriesWithin lo hi t) (hf : ∀ a, QueriesWithin lo hi (f a)) :
    QueriesWithin lo hi (t >>= f) := by
  induction t with
  | pure a => exact hf a
  | lift_bind op cont ih =>
    cases op with
    | probe m =>
      obtain ⟨hlo, hhi, hcont⟩ := ht
      exact ⟨hlo, hhi, fun b ↦ ih b (hcont b)⟩

/-- `QueriesWithin` is monotone in the interval `[lo, hi)`. -/
theorem QueriesWithin.mono {α : Type} {lo₁ hi₁ lo₂ hi₂ : ℕ} {A : FreeM ProbeQuery α}
    (h : QueriesWithin lo₁ hi₁ A) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    QueriesWithin lo₂ hi₂ A := by
  induction A with
  | pure a => trivial
  | lift_bind op cont ih =>
    cases op with
    | probe m =>
      obtain ⟨hm1, hm2, hcont⟩ := h
      exact ⟨le_trans hlo hm1, lt_of_lt_of_le hm2 hhi, fun b ↦ ih b (hcont b)⟩

/-- If `A` queries only inside `[lo, hi)` and two oracles agree on `[lo, hi)`, then `A.eval`
agrees on both oracles. -/
theorem eval_congr_of_queriesWithin {α : Type} {lo hi : ℕ} {A : FreeM ProbeQuery α}
    (hw : QueriesWithin lo hi A)
    {o₁ o₂ : {ι : Type} → ProbeQuery ι → ι}
    (hag : ∀ m, lo ≤ m → m < hi → o₁ (.probe m) = o₂ (.probe m)) :
    A.eval o₁ = A.eval o₂ := by
  induction A with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | probe m =>
      obtain ⟨hlm, hmh, hcont⟩ := hw
      change (cont (o₁ (.probe m))).eval o₁ = (cont (o₂ (.probe m))).eval o₂
      rw [hag m hlm hmh]
      exact ih (o₂ (.probe m)) (hcont (o₂ (.probe m)))

/-- If `A` is a correct CAT algorithm on `[lo, hi)` querying only inside `[lo, hi)`, then on any
monotonically decreasing difficulty array `D` and threshold `t`, `A` returns the unique insertion
rank `p ∈ [lo, hi]`. -/
theorem eval_difficultyPred_of_isCorrectCAT {α : Type*} [LinearOrder α]
    {A : FreeM ProbeQuery ℕ} {lo hi : ℕ} (hle : lo ≤ hi)
    (hcorr : IsCorrectCAT A lo hi) (hw : QueriesWithin lo hi A)
    (D : ℕ → α) (t : α) (hanti : ∀ i j, lo ≤ i → i ≤ j → j < hi → D j ≤ D i) :
    let p := A.eval (ProbeQuery.oracleOf (difficultyPred D t))
    lo ≤ p ∧ p ≤ hi ∧
      ∀ i, lo ≤ i → i < hi → difficultyPred D t i = thresholdPred p i := by
  obtain ⟨p, ⟨hlp, hph, hagree⟩, _⟩ := exists_unique_threshold_of_antitone D t hle hanti
  have heval : A.eval (ProbeQuery.oracleOf (difficultyPred D t)) = p := by
    rw [eval_congr_of_queriesWithin hw (o₂ := thresholdOracle p) (fun m hlm hmh ↦ hagree m hlm hmh)]
    exact hcorr p hlp hph
  simpa only [heval] using ⟨hlp, hph, hagree⟩

/-! ### Measure of Frustration (Definition 1, `main.tex:579-586`) -/

/-- Two-dimensional frustration measure `Φ(A, S, t) = (negative, total)` of a CAT algorithm
(`main.tex:579-586, 605`): `negative` counts tests answered negatively (`false`, too hard) and
`total` counts all tests presented to the subject. -/
@[ext] structure Frustration where
  /-- Number of tests answered negatively (`false`) by the subject. -/
  negative : ℕ
  /-- Total number of tests presented to the subject. -/
  total : ℕ
  deriving DecidableEq, Repr

instance : Inhabited Frustration := ⟨⟨0, 0⟩⟩

/-- Unit weight for negative (`false`) probe responses under a given oracle. -/
@[expose] def negWeight (oracle : {ι : Type} → ProbeQuery ι → ι) :
    {ι : Type} → ProbeQuery ι → ℕ
  | _, .probe m => if oracle (.probe m) then 0 else 1

/-- Unit weight for positive (`true`) probe responses under a given oracle. -/
@[expose] def posWeight (oracle : {ι : Type} → ProbeQuery ι → ι) :
    {ι : Type} → ProbeQuery ι → ℕ
  | _, .probe m => if oracle (.probe m) then 1 else 0

/-- Number of negative (failed / `false`) tests administered by `A` against `oracle`. -/
def negativeTests {α : Type} (A : FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) : ℕ :=
  A.cost oracle (negWeight oracle)

/-- Number of positive (passed / `true`) tests administered by `A` against `oracle`. -/
def positiveTests {α : Type} (A : FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) : ℕ :=
  A.cost oracle (posWeight oracle)

/-- Total number of tests administered by `A` against `oracle`. -/
def totalTests {α : Type} (A : FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) : ℕ :=
  A.countQueries oracle

/-- Two-dimensional frustration measure `Φ(A, oracle) = (negative, total)`
(Definition 1, `main.tex:579-586, 605`). -/
def frustration {α : Type} (A : FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) : Frustration :=
  ⟨negativeTests A oracle, totalTests A oracle⟩

@[simp] theorem frustration_negative {α : Type} (A : FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    (frustration A oracle).negative = negativeTests A oracle := by
  rfl

@[simp] theorem frustration_total {α : Type} (A : FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    (frustration A oracle).total = totalTests A oracle := by
  rfl

@[simp] theorem negativeTests_pure {α : Type} (a : α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    negativeTests (pure a : FreeM ProbeQuery α) oracle = 0 := by
  rfl

@[simp] theorem positiveTests_pure {α : Type} (a : α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    positiveTests (pure a : FreeM ProbeQuery α) oracle = 0 := by
  rfl

@[simp] theorem totalTests_pure {α : Type} (a : α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    totalTests (pure a : FreeM ProbeQuery α) oracle = 0 := by
  rfl

/-- Bridge to `Cslib.FreeM.countQueries`. -/
theorem totalTests_eq_countQueries {α : Type} (A : FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    totalTests A oracle = A.countQueries oracle := by
  rfl

/-- One-step unfolding of `negativeTests` on `FreeM.lift (.probe m) >>= cont`. -/
theorem negativeTests_liftBind {α : Type} (m : ℕ) (cont : Bool → FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    negativeTests (FreeM.lift (ProbeQuery.probe m) >>= cont) oracle =
      (if oracle (.probe m) then 0 else 1) + negativeTests (cont (oracle (.probe m))) oracle := by
  rfl

/-- One-step unfolding of `totalTests` on `FreeM.lift (.probe m) >>= cont`. -/
theorem totalTests_liftBind {α : Type} (m : ℕ) (cont : Bool → FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    totalTests (FreeM.lift (ProbeQuery.probe m) >>= cont) oracle =
      1 + totalTests (cont (oracle (.probe m))) oracle := by
  rfl

@[simp] theorem negativeTests_bind {α β : Type} (t : FreeM ProbeQuery α)
    (f : α → FreeM ProbeQuery β) (oracle : {ι : Type} → ProbeQuery ι → ι) :
    negativeTests (t >>= f) oracle =
      negativeTests t oracle + negativeTests (f (t.eval oracle)) oracle :=
  cost_bind oracle (negWeight oracle) t f

@[simp] theorem positiveTests_bind {α β : Type} (t : FreeM ProbeQuery α)
    (f : α → FreeM ProbeQuery β) (oracle : {ι : Type} → ProbeQuery ι → ι) :
    positiveTests (t >>= f) oracle =
      positiveTests t oracle + positiveTests (f (t.eval oracle)) oracle :=
  cost_bind oracle (posWeight oracle) t f

@[simp] theorem totalTests_bind {α β : Type} (t : FreeM ProbeQuery α)
    (f : α → FreeM ProbeQuery β) (oracle : {ι : Type} → ProbeQuery ι → ι) :
    totalTests (t >>= f) oracle =
      totalTests t oracle + totalTests (f (t.eval oracle)) oracle :=
  countQueries_bind oracle t f

@[simp] theorem negativeTests_ask (m : ℕ) (oracle : {ι : Type} → ProbeQuery ι → ι) :
    negativeTests (ProbeQuery.ask m) oracle = if oracle (.probe m) then 0 else 1 := by
  simp [negativeTests, ProbeQuery.ask, negWeight]

@[simp] theorem positiveTests_ask (m : ℕ) (oracle : {ι : Type} → ProbeQuery ι → ι) :
    positiveTests (ProbeQuery.ask m) oracle = if oracle (.probe m) then 1 else 0 := by
  simp [positiveTests, ProbeQuery.ask, posWeight]

@[simp] theorem totalTests_ask (m : ℕ) (oracle : {ι : Type} → ProbeQuery ι → ι) :
    totalTests (ProbeQuery.ask m) oracle = 1 :=
  countQueries_lift oracle (.probe m)

@[simp] theorem negativeTests_map {α β : Type} (t : FreeM ProbeQuery α) (f : α → β)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    negativeTests (f <$> t) oracle = negativeTests t oracle :=
  cost_map oracle (negWeight oracle) t f

@[simp] theorem positiveTests_map {α β : Type} (t : FreeM ProbeQuery α) (f : α → β)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    positiveTests (f <$> t) oracle = positiveTests t oracle :=
  cost_map oracle (posWeight oracle) t f

@[simp] theorem totalTests_map {α β : Type} (t : FreeM ProbeQuery α) (f : α → β)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    totalTests (f <$> t) oracle = totalTests t oracle :=
  countQueries_map oracle t f

@[simp↓] theorem negativeTests_ite {α : Type} (P : Prop) [Decidable P]
    (p q : FreeM ProbeQuery α) (oracle : {ι : Type} → ProbeQuery ι → ι) :
    negativeTests (if P then p else q) oracle =
      if P then negativeTests p oracle else negativeTests q oracle :=
  apply_ite (fun x ↦ negativeTests x oracle) P p q

@[simp↓] theorem positiveTests_ite {α : Type} (P : Prop) [Decidable P]
    (p q : FreeM ProbeQuery α) (oracle : {ι : Type} → ProbeQuery ι → ι) :
    positiveTests (if P then p else q) oracle =
      if P then positiveTests p oracle else positiveTests q oracle :=
  apply_ite (fun x ↦ positiveTests x oracle) P p q

@[simp↓] theorem totalTests_ite {α : Type} (P : Prop) [Decidable P]
    (p q : FreeM ProbeQuery α) (oracle : {ι : Type} → ProbeQuery ι → ι) :
    totalTests (if P then p else q) oracle =
      if P then totalTests p oracle else totalTests q oracle :=
  apply_ite (fun x ↦ totalTests x oracle) P p q

@[simp↓] theorem negativeTests_dite {α : Type} (P : Prop) [Decidable P]
    (p : P → FreeM ProbeQuery α) (q : ¬P → FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    negativeTests (if h : P then p h else q h) oracle =
      if h : P then negativeTests (p h) oracle else negativeTests (q h) oracle :=
  apply_dite (fun x ↦ negativeTests x oracle) P p q

@[simp↓] theorem positiveTests_dite {α : Type} (P : Prop) [Decidable P]
    (p : P → FreeM ProbeQuery α) (q : ¬P → FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    positiveTests (if h : P then p h else q h) oracle =
      if h : P then positiveTests (p h) oracle else positiveTests (q h) oracle :=
  apply_dite (fun x ↦ positiveTests x oracle) P p q

@[simp↓] theorem totalTests_dite {α : Type} (P : Prop) [Decidable P]
    (p : P → FreeM ProbeQuery α) (q : ¬P → FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    totalTests (if h : P then p h else q h) oracle =
      if h : P then totalTests (p h) oracle else totalTests (q h) oracle :=
  apply_dite (fun x ↦ totalTests x oracle) P p q

/-- Every test is answered either positively or negatively:
`positiveTests + negativeTests = totalTests`. -/
theorem positiveTests_add_negativeTests {α : Type} (A : FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    positiveTests A oracle + negativeTests A oracle = totalTests A oracle := by
  induction A with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | probe m =>
      have hp : positiveTests (FreeM.lift (ProbeQuery.probe m) >>= cont) oracle =
          (if oracle (.probe m) then 1 else 0) +
            positiveTests (cont (oracle (.probe m))) oracle :=
        rfl
      have hn : negativeTests (FreeM.lift (ProbeQuery.probe m) >>= cont) oracle =
          (if oracle (.probe m) then 0 else 1) +
            negativeTests (cont (oracle (.probe m))) oracle :=
        rfl
      have ht : totalTests (FreeM.lift (ProbeQuery.probe m) >>= cont) oracle =
          1 + totalTests (cont (oracle (.probe m))) oracle :=
        rfl
      change positiveTests (FreeM.lift (ProbeQuery.probe m) >>= cont) oracle +
        negativeTests (FreeM.lift (ProbeQuery.probe m) >>= cont) oracle =
        totalTests (FreeM.lift (ProbeQuery.probe m) >>= cont) oracle
      rw [hp, hn, ht]
      have hsub := ih (oracle (.probe m))
      cases hb : oracle (.probe m) <;> rw [hb] at hsub <;> simp_all <;> omega

/-- The number of negative tests never exceeds the total number of tests. -/
theorem negativeTests_le_totalTests {α : Type} (A : FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    negativeTests A oracle ≤ totalTests A oracle := by
  have h := positiveTests_add_negativeTests A oracle
  omega

/-- The number of positive tests never exceeds the total number of tests. -/
theorem positiveTests_le_totalTests {α : Type} (A : FreeM ProbeQuery α)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    positiveTests A oracle ≤ totalTests A oracle := by
  have h := positiveTests_add_negativeTests A oracle
  omega

/-! ### Comparing CAT Algorithms for Fun (Definition 2, `main.tex:604-630`) -/

/-- Literal *More Fun* relation `A ⊃ B` from Definition 2 (`main.tex:609-612`):
`a.negative < b.negative` and `a.total < b.total`. -/
def MoreFun (a b : Frustration) : Prop :=
  a.negative < b.negative ∧ a.total < b.total

/-- Literal *Less Fun* relation `A ⊂ B` from Definition 2 (`main.tex:613-616`):
strictly more negative tests with equal total tests, or strictly more total tests with equal
negative tests. -/
def LessFun (a b : Frustration) : Prop :=
  (a.negative > b.negative ∧ a.total = b.total) ∨
    (a.total > b.total ∧ a.negative = b.negative)

/-- Literal *Fun Non Comparable* relation `A # B` from Definition 2 (`main.tex:617`):
neither `MoreFun` nor `LessFun`. -/
def FunNonComparable (a b : Frustration) : Prop :=
  ¬ MoreFun a b ∧ ¬ LessFun a b

/-- Characterization of `MoreFun`. -/
theorem moreFun_iff (a b : Frustration) :
    MoreFun a b ↔ a.negative < b.negative ∧ a.total < b.total := by
  rfl

/-- Characterization of `LessFun`. -/
theorem lessFun_iff (a b : Frustration) :
    LessFun a b ↔
      (a.negative > b.negative ∧ a.total = b.total) ∨
        (a.total > b.total ∧ a.negative = b.negative) := by
  rfl

/-- Characterization of `FunNonComparable`. -/
theorem funNonComparable_iff (a b : Frustration) :
    FunNonComparable a b ↔ ¬ MoreFun a b ∧ ¬ LessFun a b := by
  rfl

/-- `MoreFun` is irreflexive. -/
theorem moreFun_irrefl (a : Frustration) : ¬ MoreFun a a :=
  fun h ↦ lt_irrefl a.negative h.1

/-- `MoreFun` is asymmetric. -/
theorem moreFun_asymm {a b : Frustration} (h : MoreFun a b) : ¬ MoreFun b a :=
  fun h' ↦ lt_asymm h.1 h'.1

/-- `MoreFun` is transitive. -/
theorem moreFun_trans {a b c : Frustration} (hab : MoreFun a b) (hbc : MoreFun b c) :
    MoreFun a c :=
  ⟨lt_trans hab.1 hbc.1, lt_trans hab.2 hbc.2⟩

/-- `MoreFun` is a strict partial order on `Frustration`. -/
theorem isStrictOrder_moreFun : IsStrictOrder Frustration MoreFun where
  irrefl := moreFun_irrefl
  trans := fun _ _ _ ↦ moreFun_trans

/-- Discrepancy witness for Definition 2 (`main.tex:609-616`): literal `LessFun` is not the
converse of `MoreFun`, since `⟨1, 2⟩` is strictly better than `⟨2, 3⟩` in both coordinates,
so `MoreFun ⟨1, 2⟩ ⟨2, 3⟩` holds while `LessFun ⟨2, 3⟩ ⟨1, 2⟩` fails. -/
theorem not_lessFun_converse_of_moreFun :
    ∃ a b : Frustration, MoreFun a b ∧ ¬ LessFun b a := by
  refine ⟨⟨1, 2⟩, ⟨2, 3⟩, ?_, ?_⟩
  · simp [MoreFun]
  · simp [LessFun]

/-- Discrepancy witness for Definition 2 (`main.tex:613-616`): literal `LessFun` is not
transitive, since `⟨2, 2⟩ ⊂ ⟨2, 1⟩` and `⟨2, 1⟩ ⊂ ⟨1, 1⟩` yet `¬ (⟨2, 2⟩ ⊂ ⟨1, 1⟩)`. -/
theorem not_trans_lessFun :
    ∃ a b c : Frustration, LessFun a b ∧ LessFun b c ∧ ¬ LessFun a c := by
  refine ⟨⟨2, 2⟩, ⟨2, 1⟩, ⟨1, 1⟩, ?_, ?_, ?_⟩
  · simp [LessFun]
  · simp [LessFun]
  · simp [LessFun]

/-- Discrepancy witness for Definition 2 (`main.tex:609-617`): `⟨1, 2⟩` is `MoreFun` than `⟨2, 3⟩`,
yet `⟨2, 3⟩` is classified as `FunNonComparable` with `⟨1, 2⟩`. -/
theorem exists_moreFun_and_reverse_nonComparable :
    ∃ a b : Frustration, MoreFun a b ∧ FunNonComparable b a := by
  refine ⟨⟨1, 2⟩, ⟨2, 3⟩, ?_, ?_, ?_⟩
  · simp [MoreFun]
  · simp [MoreFun]
  · simp [LessFun]

/-- Standard Pareto strict dominance (`ParetoMoreFun a b`): `a` is no worse than `b` in both
coordinates and strictly better in at least one. This repairs the asymmetry and non-transitivity
of Definition 2 (`main.tex:604-618`). -/
def ParetoMoreFun (a b : Frustration) : Prop :=
  a.negative ≤ b.negative ∧ a.total ≤ b.total ∧ a ≠ b

/-- Converse of `ParetoMoreFun`. -/
def ParetoLessFun (a b : Frustration) : Prop :=
  ParetoMoreFun b a

/-- Distinct frustration pairs incomparable in the Pareto partial order. -/
def ParetoNonComparable (a b : Frustration) : Prop :=
  ¬ ParetoMoreFun a b ∧ ¬ ParetoLessFun a b ∧ a ≠ b

/-- Characterization of `ParetoMoreFun`. -/
theorem paretoMoreFun_iff (a b : Frustration) :
    ParetoMoreFun a b ↔ a.negative ≤ b.negative ∧ a.total ≤ b.total ∧ a ≠ b := by
  rfl

/-- Characterization of `ParetoLessFun`. -/
theorem paretoLessFun_iff (a b : Frustration) :
    ParetoLessFun a b ↔ ParetoMoreFun b a := by
  rfl

/-- Characterization of `ParetoNonComparable`. -/
theorem paretoNonComparable_iff (a b : Frustration) :
    ParetoNonComparable a b ↔ ¬ ParetoMoreFun a b ∧ ¬ ParetoLessFun a b ∧ a ≠ b := by
  rfl

/-- `ParetoMoreFun` is irreflexive. -/
theorem paretoMoreFun_irrefl (a : Frustration) : ¬ ParetoMoreFun a a :=
  fun h ↦ h.2.2 rfl

/-- `ParetoMoreFun` is asymmetric. -/
theorem paretoMoreFun_asymm {a b : Frustration} (h : ParetoMoreFun a b) :
    ¬ ParetoMoreFun b a := by
  intro h'
  apply h.2.2
  ext
  · exact le_antisymm h.1 h'.1
  · exact le_antisymm h.2.1 h'.2.1

/-- `ParetoMoreFun` is transitive. -/
theorem paretoMoreFun_trans {a b c : Frustration}
    (hab : ParetoMoreFun a b) (hbc : ParetoMoreFun b c) :
    ParetoMoreFun a c := by
  refine ⟨le_trans hab.1 hbc.1, le_trans hab.2.1 hbc.2.1, ?_⟩
  intro hac
  subst hac
  exact paretoMoreFun_asymm hab hbc

/-- `ParetoMoreFun` is a strict partial order on `Frustration`. -/
theorem isStrictOrder_paretoMoreFun : IsStrictOrder Frustration ParetoMoreFun where
  irrefl := paretoMoreFun_irrefl
  trans := fun _ _ _ ↦ paretoMoreFun_trans

/-- `ParetoLessFun` is a strict partial order on `Frustration`. -/
theorem isStrictOrder_paretoLessFun : IsStrictOrder Frustration ParetoLessFun where
  irrefl := paretoMoreFun_irrefl
  trans := fun _ _ _ hab hbc ↦ paretoMoreFun_trans hbc hab

/-- `ParetoMoreFun` subsumes literal `MoreFun`. -/
theorem moreFun_imp_paretoMoreFun {a b : Frustration} (h : MoreFun a b) :
    ParetoMoreFun a b :=
  ⟨le_of_lt h.1, le_of_lt h.2, fun heq ↦ by rw [heq] at h; exact lt_irrefl _ h.1⟩

/-- `ParetoLessFun` subsumes literal `LessFun`. -/
theorem lessFun_imp_paretoLessFun {a b : Frustration} (h : LessFun a b) :
    ParetoLessFun a b := by
  rcases h with ⟨hneg, htot⟩ | ⟨htot, hneg⟩
  · refine ⟨le_of_lt hneg, le_of_eq htot.symm, fun heq ↦ ?_⟩
    rw [heq] at hneg
    exact lt_irrefl _ hneg
  · refine ⟨le_of_eq hneg.symm, le_of_lt htot, fun heq ↦ ?_⟩
    rw [heq] at htot
    exact lt_irrefl _ htot

/-- `ParetoMoreFun` and `ParetoLessFun` are exact converses. -/
theorem paretoMoreFun_iff_paretoLessFun_swap (a b : Frustration) :
    ParetoMoreFun a b ↔ ParetoLessFun b a :=
  Iff.rfl

/-! ### Binary Representation Statistics (`main.tex:695-696, 715, 748`) -/

/-- Number of `1`-bits in the standard base-2 representation of `p` (`\ones` in `main.tex:696`). -/
@[expose] def binaryOnes (p : ℕ) : ℕ :=
  (Nat.digits 2 p).count 1

/-- Number of `0`-bits in the standard base-2 representation of `p`
(`\zeroes` in `main.tex:695`). -/
@[expose] def binaryZeroes (p : ℕ) : ℕ :=
  (Nat.digits 2 p).count 0

/-- Every base-2 digit is `0` or `1`, so `binaryOnes p + binaryZeroes p` equals the binary
length. -/
theorem binaryOnes_add_binaryZeroes (p : ℕ) :
    binaryOnes p + binaryZeroes p = (Nat.digits 2 p).length := by
  unfold binaryOnes binaryZeroes
  have hmem : ∀ d ∈ Nat.digits 2 p, d = 0 ∨ d = 1 := by
    intro d hd
    have hlt := Nat.digits_lt_base (by decide : 1 < 2) hd
    omega
  generalize Nat.digits 2 p = l at hmem ⊢
  induction l with
  | nil => simp
  | cons d ds ih =>
    have hds : ∀ x ∈ ds, x = 0 ∨ x = 1 := fun x hx ↦ hmem x (List.mem_cons_of_mem d hx)
    have hih := ih hds
    rcases hmem d (List.mem_cons_self ..) with rfl | rfl
    · simp only [List.count_cons, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      omega
    · simp only [List.count_cons, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      omega

/-- For `p ≥ 1`, `binaryOnes p + binaryZeroes p = Nat.log 2 p + 1`. -/
theorem binaryOnes_add_binaryZeroes_of_pos {p : ℕ} (hp : 0 < p) :
    binaryOnes p + binaryZeroes p = Nat.log 2 p + 1 := by
  rw [binaryOnes_add_binaryZeroes, Nat.length_digits 2 p (by decide) hp.ne']

/-- Base-2 digits of `2 ^ k` consist of `k` zeroes followed by a single `1`. -/
theorem digits_two_pow (k : ℕ) :
    Nat.digits 2 (2 ^ k) = List.replicate k 0 ++ [1] := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hne : 2 ^ (k + 1) ≠ 0 := by positivity
    rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hne)]
    have hmod : 2 ^ (k + 1) % 2 = 0 := by
      rw [pow_succ]; omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
    rw [hmod, hdiv, ih]
    simp [List.replicate_succ]

/-- `binaryOnes (2 ^ k) = 1`. -/
@[simp] theorem binaryOnes_two_pow (k : ℕ) : binaryOnes (2 ^ k) = 1 := by
  rw [binaryOnes, digits_two_pow, List.count_append, List.count_replicate]
  simp

/-- `binaryZeroes (2 ^ k) = k`. -/
@[simp] theorem binaryZeroes_two_pow (k : ℕ) : binaryZeroes (2 ^ k) = k := by
  rw [binaryZeroes, digits_two_pow, List.count_append, List.count_replicate]
  simp

/-- Base-2 digits of `2 ^ k - 1` consist of `k` ones. -/
theorem digits_two_pow_sub_one (k : ℕ) :
    Nat.digits 2 (2 ^ k - 1) = List.replicate k 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 0 < 2 ^ (k + 1) - 1 := by
      have : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [Nat.digits_def' (by decide : 1 < 2) hpos]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by
      rw [pow_succ]; omega
    have hdiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
      rw [pow_succ]; omega
    rw [hmod, hdiv, ih, List.replicate_succ]

/-- `binaryOnes (2 ^ k - 1) = k`. -/
@[simp] theorem binaryOnes_two_pow_sub_one (k : ℕ) : binaryOnes (2 ^ k - 1) = k := by
  rw [binaryOnes, digits_two_pow_sub_one]
  simp

/-- `binaryZeroes (2 ^ k - 1) = 0`. -/
@[simp] theorem binaryZeroes_two_pow_sub_one (k : ℕ) : binaryZeroes (2 ^ k - 1) = 0 := by
  rw [binaryZeroes, digits_two_pow_sub_one, List.count_replicate]
  simp

/-- `binaryZeroes (2 ^ k + 1) = k - 1` for `k ≥ 1`. -/
theorem binaryZeroes_two_pow_add_one {k : ℕ} (hk : 1 ≤ k) :
    binaryZeroes (2 ^ k + 1) = k - 1 := by
  have hpos : 0 < 2 ^ k + 1 := by positivity
  unfold binaryZeroes
  rw [Nat.digits_def' (by decide : 1 < 2) hpos]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  have hmod : (2 ^ k + 1) % 2 = 1 := by omega
  have hdiv : (2 ^ k + 1) / 2 = 2 ^ (k - 1) := by omega
  rw [hmod, hdiv, digits_two_pow]
  simp [List.count_append]

/-! ### Instance Optimality Notions (`main.tex:644-646, 771-782`) -/

/-- A family of CAT algorithms `alg n` (for domain `[0, n)`) is instance optimal for total tests
if it is correct for every `n` and there exist universal constants `c, b` such that on every
instance `(n, p)` with `p ≤ n` and every correct CAT algorithm `B` on `[0, n)`,
`totalTests (alg n) (thresholdOracle p) ≤ c * totalTests B (thresholdOracle p) + b`. -/
def IsTotalInstanceOptimal (alg : ℕ → FreeM ProbeQuery ℕ) : Prop :=
  (∀ n, IsCorrectCAT (alg n) 0 n) ∧
    ∃ c b : ℕ, ∀ n p, p ≤ n → ∀ B : FreeM ProbeQuery ℕ, IsCorrectCAT B 0 n →
      totalTests (alg n) (thresholdOracle p) ≤ c * totalTests B (thresholdOracle p) + b

/-- A family of CAT algorithms `alg n` is instance optimal for the two-dimensional frustration
measure if it is correct for every `n` and simultaneously achieves constant optimality ratio in
both negative tests and total tests against every correct CAT algorithm `B` on `[0, n)`. -/
def IsFrustrationInstanceOptimal (alg : ℕ → FreeM ProbeQuery ℕ) : Prop :=
  (∀ n, IsCorrectCAT (alg n) 0 n) ∧
    ∃ c b : ℕ, ∀ n p, p ≤ n → ∀ B : FreeM ProbeQuery ℕ, IsCorrectCAT B 0 n →
      negativeTests (alg n) (thresholdOracle p) ≤ c * negativeTests B (thresholdOracle p) + b ∧
      totalTests (alg n) (thresholdOracle p) ≤ c * totalTests B (thresholdOracle p) + b

/-- A family of CAT algorithms `alg n` is instance optimal for negative tests alone if it is
correct for every `n` and there exist universal constants `c, b` bounding its negative tests
against every correct CAT algorithm `B` on `[0, n)`. -/
def IsNegativeInstanceOptimal (alg : ℕ → FreeM ProbeQuery ℕ) : Prop :=
  (∀ n, IsCorrectCAT (alg n) 0 n) ∧
    ∃ c b : ℕ, ∀ n p, p ≤ n → ∀ B : FreeM ProbeQuery ℕ, IsCorrectCAT B 0 n →
      negativeTests (alg n) (thresholdOracle p) ≤ c * negativeTests B (thresholdOracle p) + b

/-- Characterization of `IsTotalInstanceOptimal`. -/
theorem isTotalInstanceOptimal_iff (alg : ℕ → FreeM ProbeQuery ℕ) :
    IsTotalInstanceOptimal alg ↔
      (∀ n, IsCorrectCAT (alg n) 0 n) ∧
        ∃ c b : ℕ, ∀ n p, p ≤ n → ∀ B : FreeM ProbeQuery ℕ, IsCorrectCAT B 0 n →
          totalTests (alg n) (thresholdOracle p) ≤
            c * totalTests B (thresholdOracle p) + b := by
  rfl

/-- Characterization of `IsFrustrationInstanceOptimal`. -/
theorem isFrustrationInstanceOptimal_iff (alg : ℕ → FreeM ProbeQuery ℕ) :
    IsFrustrationInstanceOptimal alg ↔
      (∀ n, IsCorrectCAT (alg n) 0 n) ∧
        ∃ c b : ℕ, ∀ n p, p ≤ n → ∀ B : FreeM ProbeQuery ℕ, IsCorrectCAT B 0 n →
          negativeTests (alg n) (thresholdOracle p) ≤
            c * negativeTests B (thresholdOracle p) + b ∧
          totalTests (alg n) (thresholdOracle p) ≤
            c * totalTests B (thresholdOracle p) + b := by
  rfl

/-- Characterization of `IsNegativeInstanceOptimal`. -/
theorem isNegativeInstanceOptimal_iff (alg : ℕ → FreeM ProbeQuery ℕ) :
    IsNegativeInstanceOptimal alg ↔
      (∀ n, IsCorrectCAT (alg n) 0 n) ∧
        ∃ c b : ℕ, ∀ n p, p ≤ n → ∀ B : FreeM ProbeQuery ℕ, IsCorrectCAT B 0 n →
          negativeTests (alg n) (thresholdOracle p) ≤
            c * negativeTests B (thresholdOracle p) + b := by
  rfl

/-- Frustration instance optimality implies total-test instance optimality. -/
theorem IsFrustrationInstanceOptimal.toTotal {alg : ℕ → FreeM ProbeQuery ℕ}
    (h : IsFrustrationInstanceOptimal alg) :
    IsTotalInstanceOptimal alg := by
  obtain ⟨hcorr, c, b, hbound⟩ := h
  exact ⟨hcorr, c, b, fun n p hp B hB ↦ (hbound n p hp B hB).2⟩

/-- Frustration instance optimality implies negative-test instance optimality. -/
theorem IsFrustrationInstanceOptimal.toNegative {alg : ℕ → FreeM ProbeQuery ℕ}
    (h : IsFrustrationInstanceOptimal alg) :
    IsNegativeInstanceOptimal alg := by
  obtain ⟨hcorr, c, b, hbound⟩ := h
  exact ⟨hcorr, c, b, fun n p hp B hB ↦ (hbound n p hp B hB).1⟩

end Papers.arxiv_2403_06547
