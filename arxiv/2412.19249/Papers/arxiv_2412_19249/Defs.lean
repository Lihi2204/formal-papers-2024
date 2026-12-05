module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryan Agarwala, Guy Even, "A Space Lower
   Bound for Approximate Membership with Duplicate Insertions or Deletions of Nonelements",
   arXiv:2412.19249, https://arxiv.org/abs/2412.19249. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Approximate Membership Filter Space Lower Bounds

This module formalizes the preliminary definitions of Agarwala and Even,
*"A Space Lower Bound for Approximate Membership with Duplicate Insertions or Deletions of
Nonelements"* (`arXiv:2412.19249`, Section 2):

- Uniform probability and conditional probability over finite shared random bit strings
  `Cslib.BitString L`, reusing `Cslib.Probability.PMF.uniformOfFintype`.
- Syntax, semantics (`IsNStatic`), and space of N-static filters (static filters with
  initialization failure and false-negative errors, but no false positives;
  `def:N-static syntax`, `def:N-static`, and Definition of Space of Static Filter).
- Operation sequences (`Op`), induced datasets (`stepDataset`, `datasetAfter`),
  duplicate-insertions, deletions-of-nonelements, and `(u, n)`-sequences (and the restricted
  classes forbidding duplicate insertions or forbidding deletions of nonelements).
- Syntax, semantics (`IsValidOnSeqClass`, `IsDynamicFilter`), and space of dynamic filters
  with shared randomness and fixed-width binary-string states plus `fail` (`Option (BitString s)`).

## Main definitions

* `Papers.arxiv_2412_19249.unifProb`, `Papers.arxiv_2412_19249.condProb`:
  real-valued uniform and conditional probability over `Cslib.BitString L`.
* `Papers.arxiv_2412_19249.StaticFilter`, `Papers.arxiv_2412_19249.StaticFilter.IsNStatic`:
  syntax and semantics of N-static filters (`main.tex:198-234`).
* `Papers.arxiv_2412_19249.Op`, `Papers.arxiv_2412_19249.datasetAfter`,
  `Papers.arxiv_2412_19249.IsUNSeq`, `Papers.arxiv_2412_19249.IsNoDupUNSeq`,
  `Papers.arxiv_2412_19249.IsNoDelNonelemUNSeq`: operation sequences and dataset evolution
  (`main.tex:241-263`).
* `Papers.arxiv_2412_19249.DynamicFilter`,
  `Papers.arxiv_2412_19249.DynamicFilter.IsDynamicFilter`:
  syntax and semantics of dynamic filters (`main.tex:266-317`).
-/

public section

namespace Papers.arxiv_2412_19249

open Cslib Cslib.Probability.PMF

/-! ### Uniform Probability over Shared Random Bit Strings -/

/-- Real-valued probability of an event `P` under a uniformly random bit string of length `L`. -/
noncomputable def unifProb {L : ℕ} (P : BitString L → Prop) : ℝ :=
  ((uniformOfFintype (BitString L)).toOuterMeasure {r | P r}).toReal

/-- Real-valued conditional probability `Pr[A | B]` over uniformly random bit strings of length `L`,
defined as `Pr[A ∧ B] / Pr[B]`. Callers guard with `0 < unifProb B`. -/
noncomputable def condProb {L : ℕ} (A B : BitString L → Prop) : ℝ :=
  unifProb (fun r ↦ A r ∧ B r) / unifProb B

/-- Explicit counting formula for `unifProb`. -/
theorem unifProb_eq_card_div {L : ℕ} (P : BitString L → Prop) [DecidablePred P] :
    unifProb P = ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ L := by
  unfold unifProb
  have h := toOuterMeasure_uniformOfFintype_toReal (α := BitString L) {r | P r}
  simpa only [Set.mem_ofPred_eq, BitString.card, Nat.cast_pow, Nat.cast_ofNat] using h

/-- `unifProb` is always nonnegative. -/
theorem unifProb_nonneg {L : ℕ} (P : BitString L → Prop) : 0 ≤ unifProb P := by
  unfold unifProb
  exact ENNReal.toReal_nonneg

/-- `unifProb` is always at most `1`. -/
theorem unifProb_le_one {L : ℕ} (P : BitString L → Prop) : unifProb P ≤ 1 := by
  classical
  rw [unifProb_eq_card_div]
  rw [div_le_one (by positivity)]
  have hle : (Finset.univ.filter P).card ≤ Fintype.card (BitString L) :=
    Finset.card_filter_le Finset.univ P
  rw [BitString.card] at hle
  exact_mod_cast hle

/-- `unifProb` of a constant-false event is `0`. -/
@[simp]
theorem unifProb_false {L : ℕ} : unifProb (L := L) (fun _ ↦ False) = 0 := by
  classical
  rw [unifProb_eq_card_div]
  simp

/-- `unifProb` of a constant-true event is `1`. -/
@[simp]
theorem unifProb_true {L : ℕ} : unifProb (L := L) (fun _ ↦ True) = 1 := by
  classical
  rw [unifProb_eq_card_div]
  have hcard : (Finset.univ.filter (fun _ : BitString L ↦ True)).card = 2 ^ L := by
    simpa only [Finset.filter_true, Finset.card_univ] using BitString.card (n := L)
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]

/-- Monotonicity of `unifProb` under pointwise implication. -/
theorem unifProb_mono {L : ℕ} {P Q : BitString L → Prop} (h : ∀ r, P r → Q r) :
    unifProb P ≤ unifProb Q := by
  classical
  rw [unifProb_eq_card_div, unifProb_eq_card_div]
  gcongr
  exact h _

/-- Congruence of `unifProb` under pointwise equivalence. -/
theorem unifProb_congr {L : ℕ} {P Q : BitString L → Prop} (h : ∀ r, P r ↔ Q r) :
    unifProb P = unifProb Q :=
  le_antisymm (unifProb_mono fun r hr ↦ (h r).mp hr) (unifProb_mono fun r hr ↦ (h r).mpr hr)

/-- Complementation law `Pr[P] + Pr[¬P] = 1`. -/
theorem unifProb_add_compl {L : ℕ} (P : BitString L → Prop) :
    unifProb P + unifProb (fun r ↦ ¬P r) = 1 := by
  unfold unifProb
  simpa only [Set.compl_ofPred] using
    toOuterMeasure_toReal_add_compl (uniformOfFintype (BitString L)) {r | P r}

/-- Union bound for two events under `unifProb`. -/
theorem unifProb_or_le {L : ℕ} (P Q : BitString L → Prop) :
    unifProb (fun r ↦ P r ∨ Q r) ≤ unifProb P + unifProb Q := by
  classical
  rw [unifProb_eq_card_div, unifProb_eq_card_div, unifProb_eq_card_div, ← add_div]
  gcongr
  have hsub : Finset.univ.filter (fun r ↦ P r ∨ Q r) ⊆
      Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hr ⊢
    exact hr
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Positive uniform probability is equivalent to existence of a witness bit string. -/
theorem unifProb_pos_iff {L : ℕ} (P : BitString L → Prop) :
    0 < unifProb P ↔ ∃ r : BitString L, P r := by
  classical
  rw [unifProb_eq_card_div, div_pos_iff_of_pos_right (by positivity)]
  simp only [Nat.cast_pos, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- Zero uniform probability is equivalent to universal falsehood. -/
theorem unifProb_eq_zero_iff {L : ℕ} (P : BitString L → Prop) :
    unifProb P = 0 ↔ ∀ r : BitString L, ¬P r := by
  constructor
  · intro h r hr
    have hpos : 0 < unifProb P := (unifProb_pos_iff P).mpr ⟨r, hr⟩
    linarith
  · intro h
    rw [unifProb_congr (Q := fun _ ↦ False) (fun r ↦ ⟨fun hr ↦ h r hr, False.elim⟩),
      unifProb_false]

/-- Unit uniform probability is equivalent to universal truth. -/
theorem unifProb_eq_one_iff {L : ℕ} (P : BitString L → Prop) :
    unifProb P = 1 ↔ ∀ r : BitString L, P r := by
  have h := unifProb_add_compl P
  constructor
  · intro h1 r
    have h0 : unifProb (fun r ↦ ¬P r) = 0 := by linarith
    by_contra hnr
    exact ((unifProb_eq_zero_iff (fun r ↦ ¬P r)).mp h0) r hnr
  · intro hAll
    rw [unifProb_congr (Q := fun _ ↦ True) (fun r ↦ ⟨fun _ ↦ trivial, fun _ ↦ hAll r⟩),
      unifProb_true]

/-- Guarded conditional probability inequality is equivalent to the unguarded product inequality. -/
theorem condProb_le_iff {L : ℕ} (A B : BitString L → Prop) (p : ℝ) :
    (0 < unifProb B → condProb A B ≤ p) ↔
      unifProb (fun r ↦ A r ∧ B r) ≤ p * unifProb B := by
  unfold condProb
  by_cases hB : 0 < unifProb B
  · simp only [hB, true_imp_iff, div_le_iff₀ hB]
  · have hB0 : unifProb B = 0 := le_antisymm (not_lt.mp hB) (unifProb_nonneg B)
    have hAB0 : unifProb (fun r ↦ A r ∧ B r) = 0 :=
      le_antisymm ((unifProb_mono fun _ h ↦ h.2).trans_eq hB0) (unifProb_nonneg _)
    constructor
    · intro _; rw [hB0, hAB0, mul_zero]
    · intro _ hpos; exact absurd hpos hB

/-- Averaging / Yao's Minimax Principle on finite uniform bit strings: if the sum of
`unifProb (good · s)` over `s ∈ S` is at least `c`, then some single bit string `r` satisfies
`good r s` for at least `c` elements `s ∈ S`. -/
theorem exists_card_filter_ge_of_sum_unifProb {α : Type*} {L : ℕ}
    (S : Finset α) (good : BitString L → α → Prop) [∀ r, DecidablePred (good r)]
    {c : ℝ} (h : c ≤ ∑ s ∈ S, unifProb (fun r ↦ good r s)) :
    ∃ r : BitString L, c ≤ ((S.filter (good r)).card : ℝ) := by
  classical
  have hswap :
      (∑ s ∈ S, unifProb (fun r ↦ good r s)) =
        (∑ r : BitString L, ((S.filter (good r)).card : ℝ)) / (2 : ℝ) ^ L := by
    have h1 : ∀ s ∈ S, unifProb (fun r ↦ good r s) =
        (∑ r : BitString L, if good r s then (1 : ℝ) else 0) / (2 : ℝ) ^ L := by
      intro s _
      rw [unifProb_eq_card_div, Finset.card_filter, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp
  rw [hswap] at h
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hsum : (2 : ℝ) ^ L * c ≤ ∑ r : BitString L, ((S.filter (good r)).card : ℝ) := by
    have := (le_div_iff₀ hpow).mp h
    linarith
  by_contra hnone
  push Not at hnone
  have hlt : ∑ r : BitString L, ((S.filter (good r)).card : ℝ) <
      ∑ _r : BitString L, c := by
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ hnone r
  rw [Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] at hlt
  linarith

/-! ### Section 2.4: N-Static Filters (`main.tex:198-234`) -/

/-- Syntax of a static filter over universe `Fin u` (`def:N-static syntax`, `main.tex:198-214`).
A static filter uses `randLen` shared random bits and represents each non-failure state as a
fixed-width binary string of `space` bits (`Option (BitString space)`, where `none` represents
`fail`). Queries are steady (do not modify the state). -/
@[ext]
structure StaticFilter (u : ℕ) where
  /-- Length of the shared random bit string `r`. -/
  randLen : ℕ
  /-- Length (in bits) of each non-fail state `M(r, S)`. -/
  space : ℕ
  /-- Initialization algorithm `A_init(r, S)` returning a state or `none` (`fail`). -/
  init : BitString randLen → Finset (Fin u) → Option (BitString space)
  /-- Query algorithm `A_query(r, M, x)` returning a Boolean answer. -/
  query : BitString randLen → Option (BitString space) → Fin u → Bool

/-- Semantics of an N-static filter in `F_static(u, n, pFail, epsNeg)`
(`def:N-static`, `main.tex:219-228`): for every dataset `S ⊆ [u]` with `#S ≤ n`,
1. Initialization fails with probability at most `pFail`.
2. Soundness: for `x ∈ S`, `Pr[query = false | init ≠ fail] ≤ epsNeg`.
3. Completeness (no false positives): if `x ∉ S` or `init = fail`, `query = false`. -/
structure StaticFilter.IsNStatic {u : ℕ} (F : StaticFilter u) (n : ℕ)
    (pFail epsNeg : ℝ) : Prop where
  /-- Nonnegativity of the failure probability bound. -/
  pFail_nonneg : 0 ≤ pFail
  /-- Nonnegativity of the false-negative probability bound. -/
  epsNeg_nonneg : 0 ≤ epsNeg
  /-- Initialization failure probability is at most `pFail`. -/
  init_fail_le : ∀ (S : Finset (Fin u)), S.card ≤ n →
    unifProb (fun r ↦ F.init r S = none) ≤ pFail
  /-- Bounded false-negative probability conditioned on successful initialization. -/
  soundness : ∀ (S : Finset (Fin u)), S.card ≤ n → ∀ x ∈ S,
    0 < unifProb (fun r ↦ F.init r S ≠ none) →
      condProb (fun r ↦ F.query r (F.init r S) x = false)
        (fun r ↦ F.init r S ≠ none) ≤ epsNeg
  /-- No false positives, and queries on `fail` always return `false`. -/
  completeness : ∀ (S : Finset (Fin u)), S.card ≤ n →
    ∀ (r : BitString F.randLen) (x : Fin u),
      (x ∉ S ∨ F.init r S = none) → F.query r (F.init r S) x = false

/-- Product-form soundness inequality for an N-static filter, avoiding division. -/
theorem StaticFilter.IsNStatic.soundness_mul {u n : ℕ} {pFail epsNeg : ℝ}
    {F : StaticFilter u} (hF : F.IsNStatic n pFail epsNeg)
    {S : Finset (Fin u)} (hS : S.card ≤ n) {x : Fin u} (hx : x ∈ S) :
    unifProb (fun r ↦ F.query r (F.init r S) x = false ∧ F.init r S ≠ none) ≤
      epsNeg * unifProb (fun r ↦ F.init r S ≠ none) :=
  (condProb_le_iff _ _ _).mp (hF.soundness S hS x hx)

/-! ### Section 2.5: Operations, Datasets, and Dynamic Filters (`main.tex:241-317`) -/

/-- Operations on a dynamic filter over universe `Fin u` (`main.tex:241-249`). -/
inductive Op (u : ℕ) : Type
  /-- Initialize (or reinitialize) the filter to represent `∅`. -/
  | init : Op u
  /-- Insert element `x` into the represented dataset. -/
  | insert (x : Fin u) : Op u
  /-- Delete element `x` from the represented dataset. -/
  | delete (x : Fin u) : Op u
  /-- Query whether element `x` is currently in the dataset. -/
  | query (x : Fin u) : Op u
  deriving DecidableEq, Repr

/-- Single-step update of the represented dataset (`main.tex:241-249`). -/
@[expose] def stepDataset {u : ℕ} (S : Finset (Fin u)) : Op u → Finset (Fin u)
  | .init => ∅
  | .insert x => insert x S
  | .delete x => S.erase x
  | .query _ => S

@[simp] theorem stepDataset_init {u : ℕ} (S : Finset (Fin u)) :
    stepDataset S .init = ∅ := rfl

@[simp] theorem stepDataset_insert {u : ℕ} (S : Finset (Fin u)) (x : Fin u) :
    stepDataset S (.insert x) = insert x S := rfl

@[simp] theorem stepDataset_delete {u : ℕ} (S : Finset (Fin u)) (x : Fin u) :
    stepDataset S (.delete x) = S.erase x := rfl

@[simp] theorem stepDataset_query {u : ℕ} (S : Finset (Fin u)) (x : Fin u) :
    stepDataset S (.query x) = S := rfl

/-- Dataset resulting from executing `ops` starting from `S`. -/
@[expose] def datasetAfterFrom {u : ℕ} (S : Finset (Fin u)) (ops : List (Op u)) :
    Finset (Fin u) :=
  ops.foldl stepDataset S

@[simp] theorem datasetAfterFrom_nil {u : ℕ} (S : Finset (Fin u)) :
    datasetAfterFrom S [] = S := rfl

@[simp] theorem datasetAfterFrom_cons {u : ℕ} (S : Finset (Fin u)) (op : Op u)
    (ops : List (Op u)) :
    datasetAfterFrom S (op :: ops) = datasetAfterFrom (stepDataset S op) ops := rfl

theorem datasetAfterFrom_append {u : ℕ} (S : Finset (Fin u)) (ops₁ ops₂ : List (Op u)) :
    datasetAfterFrom S (ops₁ ++ ops₂) = datasetAfterFrom (datasetAfterFrom S ops₁) ops₂ := by
  simp only [datasetAfterFrom, List.foldl_append]

/-- Dataset after executing an operation sequence `ops` starting from `∅`. -/
@[expose] def datasetAfter {u : ℕ} (ops : List (Op u)) : Finset (Fin u) :=
  datasetAfterFrom ∅ ops

theorem datasetAfter_eq_datasetAfterFrom {u : ℕ} (ops : List (Op u)) :
    datasetAfter ops = datasetAfterFrom ∅ ops := rfl

@[simp] theorem datasetAfter_nil {u : ℕ} : datasetAfter ([] : List (Op u)) = ∅ := rfl

theorem datasetAfter_cons_init {u : ℕ} (ops : List (Op u)) :
    datasetAfter (.init :: ops) = datasetAfter ops := rfl

@[simp] theorem datasetAfter_cons {u : ℕ} (op : Op u) (ops : List (Op u)) :
    datasetAfter (op :: ops) = datasetAfterFrom (stepDataset ∅ op) ops := rfl

theorem datasetAfter_append {u : ℕ} (ops₁ ops₂ : List (Op u)) :
    datasetAfter (ops₁ ++ ops₂) = datasetAfterFrom (datasetAfter ops₁) ops₂ :=
  datasetAfterFrom_append ∅ ops₁ ops₂

/-- Dataset immediately before operation index `t` (`S_{t-1}`). -/
@[expose] def datasetBefore {u : ℕ} (ops : List (Op u)) (t : ℕ) : Finset (Fin u) :=
  datasetAfter (ops.take t)

theorem datasetBefore_eq_datasetAfter_take {u : ℕ} (ops : List (Op u)) (t : ℕ) :
    datasetBefore ops t = datasetAfter (ops.take t) := rfl

/-- Dataset immediately after operation index `t` (`S_t`). -/
@[expose] def datasetAt {u : ℕ} (ops : List (Op u)) (t : ℕ) : Finset (Fin u) :=
  datasetAfter (ops.take (t + 1))

theorem datasetAt_eq_datasetAfter_take {u : ℕ} (ops : List (Op u)) (t : ℕ) :
    datasetAt ops t = datasetAfter (ops.take (t + 1)) := rfl

theorem datasetAt_eq_stepDataset {u : ℕ} {ops : List (Op u)} {t : ℕ} {op : Op u}
    (hop : ops[t]? = some op) :
    datasetAt ops t = stepDataset (datasetBefore ops t) op := by
  simp only [datasetAt, datasetBefore, List.take_add_one, hop, Option.toList_some,
    datasetAfter_append, datasetAfterFrom_cons, datasetAfterFrom_nil]

/-- Operation `t` is a duplicate insertion if `op_t = insert x` with `x ∈ S_{t-1}`
(`main.tex:250-253`). -/
def IsDuplicateInsertion {u : ℕ} (ops : List (Op u)) (t : ℕ) : Prop :=
  ∃ x : Fin u, ops[t]? = some (.insert x) ∧ x ∈ datasetBefore ops t

/-- Characterization of `IsDuplicateInsertion`. -/
theorem isDuplicateInsertion_iff {u : ℕ} (ops : List (Op u)) (t : ℕ) :
    IsDuplicateInsertion ops t ↔
      ∃ x : Fin u, ops[t]? = some (.insert x) ∧ x ∈ datasetBefore ops t :=
  Iff.rfl

/-- Operation `t` is a deletion of a nonelement if `op_t = delete x` with `x ∉ S_{t-1}`
(`main.tex:250-253`). -/
def IsDeletionOfNonelement {u : ℕ} (ops : List (Op u)) (t : ℕ) : Prop :=
  ∃ x : Fin u, ops[t]? = some (.delete x) ∧ x ∉ datasetBefore ops t

/-- Characterization of `IsDeletionOfNonelement`. -/
theorem isDeletionOfNonelement_iff {u : ℕ} (ops : List (Op u)) (t : ℕ) :
    IsDeletionOfNonelement ops t ↔
      ∃ x : Fin u, ops[t]? = some (.delete x) ∧ x ∉ datasetBefore ops t :=
  Iff.rfl

/-- A duplicate insertion leaves the dataset unchanged (`main.tex:254`). -/
theorem datasetAt_eq_of_isDuplicateInsertion {u : ℕ} {ops : List (Op u)} {t : ℕ}
    (h : IsDuplicateInsertion ops t) :
    datasetAt ops t = datasetBefore ops t := by
  rcases h with ⟨x, hop, hx⟩
  rw [datasetAt_eq_stepDataset hop, stepDataset_insert, Finset.insert_eq_of_mem hx]

/-- A deletion of a nonelement leaves the dataset unchanged (`main.tex:254`). -/
theorem datasetAt_eq_of_isDeletionOfNonelement {u : ℕ} {ops : List (Op u)} {t : ℕ}
    (h : IsDeletionOfNonelement ops t) :
    datasetAt ops t = datasetBefore ops t := by
  rcases h with ⟨x, hop, hx⟩
  rw [datasetAt_eq_stepDataset hop, stepDataset_delete, Finset.erase_eq_of_notMem hx]

/-- A `(u, n)`-sequence (`main.tex:256-263`): starts with `init` and maintains `#S_t ≤ n`
at every step (permitting both duplicate insertions and deletions of nonelements). -/
structure IsUNSeq (u n : ℕ) (ops : List (Op u)) : Prop where
  /-- The sequence begins with an initialization operation (`op_0 = init`). -/
  head_init : ops.head? = some .init
  /-- Every intermediate dataset has cardinality at most `n`. -/
  card_le : ∀ t : ℕ, (datasetAfter (ops.take t)).card ≤ n

/-- A `(u, n)`-sequence with no duplicate insertions (deletions of nonelements still allowed). -/
structure IsNoDupUNSeq (u n : ℕ) (ops : List (Op u)) : Prop extends IsUNSeq u n ops where
  /-- No operation in the sequence is a duplicate insertion. -/
  no_dup_insert : ∀ t : ℕ, ¬IsDuplicateInsertion ops t

/-- A `(u, n)`-sequence with no deletions of nonelements (duplicate insertions still allowed). -/
structure IsNoDelNonelemUNSeq (u n : ℕ) (ops : List (Op u)) : Prop extends IsUNSeq u n ops where
  /-- No operation in the sequence is a deletion of a nonelement. -/
  no_del_nonelem : ∀ t : ℕ, ¬IsDeletionOfNonelement ops t

theorem IsUNSeq.getElem?_zero {u n : ℕ} {ops : List (Op u)} (h : IsUNSeq u n ops) :
    ops[0]? = some .init := by
  cases ops with
  | nil => exact absurd h.head_init (by simp)
  | cons o rest => simpa using h.head_init

theorem IsUNSeq.datasetAt_card_le {u n : ℕ} {ops : List (Op u)} (h : IsUNSeq u n ops) (t : ℕ) :
    (datasetAt ops t).card ≤ n :=
  h.card_le (t + 1)

theorem IsUNSeq.datasetAfter_card_le {u n : ℕ} {ops : List (Op u)} (h : IsUNSeq u n ops) :
    (datasetAfter ops).card ≤ n := by
  simpa only [List.take_length] using h.card_le ops.length

/-- Syntax of a dynamic filter over universe `Fin u` (`main.tex:266-280`).
The state is `Option (BitString space)` (`none` = `fail`). Queries may update the state. -/
@[ext]
structure DynamicFilter (u : ℕ) where
  /-- Length of the shared random bit string `r`. -/
  randLen : ℕ
  /-- Length (in bits) of each non-fail state `M_t`. -/
  space : ℕ
  /-- Initialization algorithm `A_init(r)`. -/
  init : BitString randLen → Option (BitString space)
  /-- Insertion algorithm `A_insert(r, M, x)`. -/
  ins : BitString randLen → Option (BitString space) → Fin u → Option (BitString space)
  /-- Deletion algorithm `A_delete(r, M, x)`. -/
  del : BitString randLen → Option (BitString space) → Fin u → Option (BitString space)
  /-- Query algorithm `A_query(r, M, x)` returning `(nextState, answerBit)`. -/
  query : BitString randLen → Option (BitString space) → Fin u → Option (BitString space) × Bool

/-- Single-step state transition of a dynamic filter `F` under randomness `r`. -/
@[expose] def DynamicFilter.stepState {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (M : Option (BitString F.space)) :
    Op u → Option (BitString F.space)
  | .init => F.init r
  | .insert x => F.ins r M x
  | .delete x => F.del r M x
  | .query x => (F.query r M x).1

@[simp] theorem DynamicFilter.stepState_init {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (M : Option (BitString F.space)) :
    F.stepState r M .init = F.init r := rfl

@[simp] theorem DynamicFilter.stepState_insert {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (M : Option (BitString F.space)) (x : Fin u) :
    F.stepState r M (.insert x) = F.ins r M x := rfl

@[simp] theorem DynamicFilter.stepState_delete {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (M : Option (BitString F.space)) (x : Fin u) :
    F.stepState r M (.delete x) = F.del r M x := rfl

@[simp] theorem DynamicFilter.stepState_query {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (M : Option (BitString F.space)) (x : Fin u) :
    F.stepState r M (.query x) = (F.query r M x).1 := rfl

/-- State after executing `ops` starting from state `M`. -/
@[expose] def DynamicFilter.stateAfterFrom {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (M : Option (BitString F.space)) (ops : List (Op u)) :
    Option (BitString F.space) :=
  ops.foldl (F.stepState r) M

@[simp] theorem DynamicFilter.stateAfterFrom_nil {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (M : Option (BitString F.space)) :
    F.stateAfterFrom r M [] = M := rfl

@[simp] theorem DynamicFilter.stateAfterFrom_cons {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (M : Option (BitString F.space)) (op : Op u)
    (ops : List (Op u)) :
    F.stateAfterFrom r M (op :: ops) = F.stateAfterFrom r (F.stepState r M op) ops := rfl

theorem DynamicFilter.stateAfterFrom_append {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (M : Option (BitString F.space)) (ops₁ ops₂ : List (Op u)) :
    F.stateAfterFrom r M (ops₁ ++ ops₂) =
      F.stateAfterFrom r (F.stateAfterFrom r M ops₁) ops₂ := by
  simp only [stateAfterFrom, List.foldl_append]

/-- State after executing `ops` (for sequences starting with `.init`, the initial dummy `none` is
immediately replaced by `F.init r`). -/
@[expose] def DynamicFilter.stateAfter {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (ops : List (Op u)) : Option (BitString F.space) :=
  F.stateAfterFrom r none ops

@[simp] theorem DynamicFilter.stateAfter_cons_init {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (ops : List (Op u)) :
    F.stateAfter r (.init :: ops) = F.stateAfterFrom r (F.init r) ops := rfl

theorem DynamicFilter.stateAfter_append {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (ops₁ ops₂ : List (Op u)) :
    F.stateAfter r (ops₁ ++ ops₂) = F.stateAfterFrom r (F.stateAfter r ops₁) ops₂ :=
  F.stateAfterFrom_append r none ops₁ ops₂

/-- State immediately before operation index `t` (`M_{t-1}`). -/
@[expose] def DynamicFilter.stateBefore {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (ops : List (Op u)) (t : ℕ) : Option (BitString F.space) :=
  F.stateAfter r (ops.take t)

theorem DynamicFilter.stateBefore_eq_stateAfter_take {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (ops : List (Op u)) (t : ℕ) :
    F.stateBefore r ops t = F.stateAfter r (ops.take t) := rfl

/-- State immediately after operation index `t` (`M_t`). -/
@[expose] def DynamicFilter.stateAt {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (ops : List (Op u)) (t : ℕ) : Option (BitString F.space) :=
  F.stateAfter r (ops.take (t + 1))

theorem DynamicFilter.stateAt_eq_stateAfter_take {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (ops : List (Op u)) (t : ℕ) :
    F.stateAt r ops t = F.stateAfter r (ops.take (t + 1)) := rfl

theorem DynamicFilter.stateAt_eq_stepState {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) {ops : List (Op u)} {t : ℕ} {op : Op u}
    (hop : ops[t]? = some op) :
    F.stateAt r ops t = F.stepState r (F.stateBefore r ops t) op := by
  simp only [stateAt, stateBefore, List.take_add_one, hop, Option.toList_some,
    stateAfter_append, stateAfterFrom_cons, stateAfterFrom_nil]

/-- Answer bit returned by a query at step `t` (`b_t`). -/
@[expose] def DynamicFilter.queryAnsAt {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (ops : List (Op u)) (t : ℕ) (x : Fin u) : Bool :=
  (F.query r (F.stateBefore r ops t) x).2

/-- Equation lemma for `queryAnsAt`. -/
theorem DynamicFilter.queryAnsAt_eq {u : ℕ} (F : DynamicFilter u)
    (r : BitString F.randLen) (ops : List (Op u)) (t : ℕ) (x : Fin u) :
    F.queryAnsAt r ops t x = (F.query r (F.stateBefore r ops t) x).2 := rfl

/-- Semantics of a dynamic filter with respect to a specified class `SeqClass` of operation
sequences (`main.tex:286-303`), parameterized by per-update failure probability `pFail` and
false-positive probability `epsPos`. -/
structure DynamicFilter.IsValidOnSeqClass {u : ℕ} (F : DynamicFilter u)
    (SeqClass : List (Op u) → Prop) (pFail epsPos : ℝ) : Prop where
  /-- Nonnegativity of the failure probability bound. -/
  pFail_nonneg : 0 ≤ pFail
  /-- Nonnegativity of the false-positive probability bound. -/
  epsPos_nonneg : 0 ≤ epsPos
  /-- 1(a): Initialization never fails. -/
  init_ne_fail : ∀ ops, SeqClass ops → ∀ t, ops[t]? = some .init →
    ∀ r, F.stateAt r ops t ≠ none
  /-- 1(b): `fail` is a sink for all non-init operations. -/
  fail_sink : ∀ ops, SeqClass ops → ∀ t op, ops[t]? = some op → op ≠ .init →
    ∀ r, F.stateBefore r ops t = none → F.stateAt r ops t = none
  /-- 1(c): Insertions fail with probability at most `pFail` conditioned on `M_{t-1} ≠ fail`. -/
  insert_fail_le : ∀ ops, SeqClass ops → ∀ t x, ops[t]? = some (.insert x) →
    0 < unifProb (fun r ↦ F.stateBefore r ops t ≠ none) →
      condProb (fun r ↦ F.stateAt r ops t = none)
        (fun r ↦ F.stateBefore r ops t ≠ none) ≤ pFail
  /-- 1(c): Deletions fail with probability at most `pFail` conditioned on `M_{t-1} ≠ fail`. -/
  delete_fail_le : ∀ ops, SeqClass ops → ∀ t x, ops[t]? = some (.delete x) →
    0 < unifProb (fun r ↦ F.stateBefore r ops t ≠ none) →
      condProb (fun r ↦ F.stateAt r ops t = none)
        (fun r ↦ F.stateBefore r ops t ≠ none) ≤ pFail
  /-- 1(d): Queries never transition from a non-fail state to `fail`. -/
  query_no_fail : ∀ ops, SeqClass ops → ∀ t x, ops[t]? = some (.query x) →
    ∀ r, F.stateBefore r ops t ≠ none → F.stateAt r ops t ≠ none
  /-- 2: Completeness (no false negatives, and `fail` always answers `true`). -/
  completeness : ∀ ops, SeqClass ops → ∀ t x, ops[t]? = some (.query x) →
    ∀ r, (x ∈ datasetAt ops t ∨ F.stateBefore r ops t = none) →
      F.queryAnsAt r ops t x = true
  /-- 3: Soundness (bounded false-positive probability conditioned on `M_{t-1} ≠ fail`). -/
  soundness : ∀ ops, SeqClass ops → ∀ t x, ops[t]? = some (.query x) →
    x ∉ datasetAt ops t →
    0 < unifProb (fun r ↦ F.stateBefore r ops t ≠ none) →
      condProb (fun r ↦ F.queryAnsAt r ops t x = true)
        (fun r ↦ F.stateBefore r ops t ≠ none) ≤ epsPos

/-- Dynamic filter family `F_dynamic(u, n, pFail, epsPos)` (`main.tex:286-303`),
requiring correctness on all `(u, n)`-sequences. -/
def DynamicFilter.IsDynamicFilter {u : ℕ} (F : DynamicFilter u) (n : ℕ)
    (pFail epsPos : ℝ) : Prop :=
  F.IsValidOnSeqClass (IsUNSeq u n) pFail epsPos

/-- Characterization of `DynamicFilter.IsDynamicFilter`. -/
theorem DynamicFilter.isDynamicFilter_iff {u : ℕ} (F : DynamicFilter u) (n : ℕ)
    (pFail epsPos : ℝ) :
    F.IsDynamicFilter n pFail epsPos ↔ F.IsValidOnSeqClass (IsUNSeq u n) pFail epsPos :=
  Iff.rfl

/-- Monotonicity of `IsValidOnSeqClass` in the sequence class. -/
theorem DynamicFilter.IsValidOnSeqClass.mono_seqClass {u : ℕ} {F : DynamicFilter u}
    {C₁ C₂ : List (Op u) → Prop} {pFail epsPos : ℝ}
    (hF : F.IsValidOnSeqClass C₂ pFail epsPos) (hC : ∀ ops, C₁ ops → C₂ ops) :
    F.IsValidOnSeqClass C₁ pFail epsPos where
  pFail_nonneg := hF.pFail_nonneg
  epsPos_nonneg := hF.epsPos_nonneg
  init_ne_fail ops h := hF.init_ne_fail ops (hC ops h)
  fail_sink ops h := hF.fail_sink ops (hC ops h)
  insert_fail_le ops h := hF.insert_fail_le ops (hC ops h)
  delete_fail_le ops h := hF.delete_fail_le ops (hC ops h)
  query_no_fail ops h := hF.query_no_fail ops (hC ops h)
  completeness ops h := hF.completeness ops (hC ops h)
  soundness ops h := hF.soundness ops (hC ops h)

/-- Any filter in `F_dynamic(u, n, pFail, epsPos)` is valid on no-duplicate-insertion
`(u, n)`-sequences. -/
theorem DynamicFilter.IsDynamicFilter.toNoDup {u n : ℕ} {F : DynamicFilter u}
    {pFail epsPos : ℝ} (hF : F.IsDynamicFilter n pFail epsPos) :
    F.IsValidOnSeqClass (IsNoDupUNSeq u n) pFail epsPos :=
  hF.mono_seqClass fun _ h ↦ h.toIsUNSeq

end Papers.arxiv_2412_19249
