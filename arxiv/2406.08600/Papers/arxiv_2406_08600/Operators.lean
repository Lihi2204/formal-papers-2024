module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fox, Chaitanya Karamchedu, "A
   Refinement of the McCreight-Meyer Union Theorem", arXiv:2406.08600,
   https://arxiv.org/abs/2406.08600, DOI: https://doi.org/10.1007/s00153-026-01036-0. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08600.BlumUnion

import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Computability.Primrec.List

/-!
# Complexity Class Operators, Witness Criteria, and Proof of Theorem A

Formalization of Section 3 (Complexity Class Operators for General Blum Language Classes),
Section 4 (Statement of Main Result, Theorem A), and Section 5 (Proof of Main Result) of Matthew
Fox and Chaitanya Karamchedu, *A Refinement of the McCreight-Meyer Union Theorem*
(`arXiv:2406.08600`), under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2406_08600.altQuant`, `sigmaOp`, `piOp`, `sigmaOpFixed`, `piOpFixed`:
  Definition 3.1 (`\label{eq:operatoraction}`, lines 319--326) and the complement operator `Π_k^f`
  (line 365).
- `Papers.arxiv_2406_08600.sigmaBlumClass`, `piBlumClass`, `sigmaBlumClassOnLocus`,
  `piBlumClassOnLocus`: Definition 3.3 (lines 352--361) and its complement `Π_k L_Φ^f(t)`
  (line 365), in both the clarified total/off-locus form supporting Lemmas 5.1, 5.4, and 5.5 and
  the partial on-locus-only form.
- `Papers.arxiv_2406_08600.ComputableRel`, `WitnessCriterion`, `witnessSet`, `witnessOp`,
  `witnessOpFixed`, `witnessBlumClass`, `witnessBlumClassOnLocus`: Definitions 3.4, 3.5, and 3.7
  (lines 371--389, 467--479).
- `Papers.arxiv_2406_08600.idCriterion`, `bpCriterion`, `ppCriterion`, `ppStrictCriterion`,
  `existsCriterion`, `forallCriterion`, `rpCriterion`, `rpTwoThirdsCriterion`, `coRpCriterion`,
  `upCriterion`, `coUpCriterion`, `parityCriterion`, `coParityCriterion`, `modCriterion`,
  `coModCriterion`: all witness criteria from Table 1 (`\label{tab:witnesscriterions}`, lines
  403--445) and line 393.

## Main results

- `Papers.arxiv_2406_08600.sigmaOp_mono`, `piOp_mono`: Observation 3.1.
- `Papers.arxiv_2406_08600.witnessOp_mono`: Observation 3.2.
- `Papers.arxiv_2406_08600.subset_lemma_fixed`, `subset_lemma`, `pi_subset_lemma_fixed`:
  repaired Lemma 5.1 (`\label{lem:subsetlem}`, lines 530--573; counterexamples to the unclarified
  statement appear in `Papers.arxiv_2406_08600.Counterexamples`).
- `Papers.arxiv_2406_08600.operator_iUnion_lemma`, `piOp_iUnion`: Lemma 5.2
  (`\label{lem:unionPass}`, lines 577--595).
- `Papers.arxiv_2406_08600.main_lemma_one`: Lemma 5.4 (`\label{lem:mainlemone}`, lines 609--627).
- `Papers.arxiv_2406_08600.main_lemma_two`: Lemma 5.5 (`\label{lem:mainlemtwo}`, lines 629--656).
- `Papers.arxiv_2406_08600.main_union_theorem`, `main_union_theorem_onLocus`,
  `main_union_theorem_combined`: Theorem A (`\label{thm:uniontheorem}`, lines 487--495), proved
  both via the Section 5 operator chain and simultaneously for the partial on-locus-only classes.
-/

public section

namespace Papers.arxiv_2406_08600

open Filter PaperLib.Computability

/-! ### Finite sets of fixed-length words over a finite alphabet -/

/-- The `Finset` of all words in `List α` of exact length `n`, over a finite alphabet `α`. -/
def wordsFinset (α : Type*) [Fintype α] (n : ℕ) : Finset (List α) :=
  (Finset.univ : Finset (Fin n → α)).map
    ⟨List.ofFn, fun f g h ↦ funext fun i ↦ by
      have hi := congrArg (fun l : List α ↦ l[i.1]?) h
      simpa using hi⟩

@[simp]
theorem mem_wordsFinset_iff {α : Type*} [Fintype α] {n : ℕ} {w : List α} :
    w ∈ wordsFinset α n ↔ w.length = n := by
  rw [wordsFinset, Finset.mem_map]
  refine ⟨fun ⟨f, _, hf⟩ ↦ hf ▸ List.length_ofFn, fun hw ↦ ?_⟩
  exact ⟨fun i ↦ w[i.1]'(hw ▸ i.2), Finset.mem_univ _,
    List.ext_getElem (List.length_ofFn.trans hw.symm) fun _ _ _ ↦ List.getElem_ofFn _⟩

@[simp]
theorem card_wordsFinset (α : Type*) [Fintype α] (n : ℕ) :
    (wordsFinset α n).card = Fintype.card α ^ n := by
  simp [wordsFinset]

/-- The string-count function `S(n) := (#Σ)^n` from Section 3.2 (line 395 and Table 1). -/
def alphabetSizePow (α : Type*) [Fintype α] (n : ℕ) : ℕ := Fintype.card α ^ n

@[simp]
theorem alphabetSizePow_pos (α : Type*) [Fintype α] [Nonempty α] (n : ℕ) :
    0 < alphabetSizePow α n :=
  Nat.pow_pos Fintype.card_pos

/-- `alphabetSizePow α` is total computable for every finite alphabet `α`. -/
theorem computable_alphabetSizePow (α : Type*) [Fintype α] : Computable (alphabetSizePow α) := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp Primrec.snd (Primrec.const (Fintype.card α))).to₂).to_comp.of_eq
    fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    rw [Function.iterate_succ_apply', ih, alphabetSizePow, alphabetSizePow, pow_succ]

/-! ### Section 3.1: Alternating quantifiers, `Σ_k^f`, `Π_k^f`, `Σ_k L_Φ^f`, and `Π_k L_Φ^f` -/

/-- Bounded-length alternating word quantifier: for `q = true`, computes
`(∃ y₁ ∈ Σ^{len 0})(∀ y₂ ∈ Σ^{len 1}) … (Q_k y_k ∈ Σ^{len (k-1)}) P(y₁, …, y_k)`; for `q = false`,
begins with `∀` and alternates with `∃`. -/
def altQuant {α : Type*} : Bool → {k : ℕ} → (Fin k → ℕ) → ((Fin k → List α) → Prop) → Prop
  | _, 0, _, P => P Fin.elim0
  | true, _ + 1, len, P =>
    ∃ y : List α, y.length = len 0 ∧
      altQuant false (fun i ↦ len i.succ) (fun ys ↦ P (Fin.cons y ys))
  | false, _ + 1, len, P =>
    ∀ y : List α, y.length = len 0 →
      altQuant true (fun i ↦ len i.succ) (fun ys ↦ P (Fin.cons y ys))

@[simp]
theorem altQuant_zero {α : Type*} (q : Bool) (len : Fin 0 → ℕ) (P : (Fin 0 → List α) → Prop) :
    altQuant q len P ↔ P Fin.elim0 := by
  cases q <;> rfl

/-- Unfolding of an existential leading block in `altQuant`. -/
theorem altQuant_true_succ {α : Type*} {k : ℕ} (len : Fin (k + 1) → ℕ)
    (P : (Fin (k + 1) → List α) → Prop) :
    altQuant true len P ↔
      ∃ y : List α, y.length = len 0 ∧
        altQuant false (fun i ↦ len i.succ) (fun ys ↦ P (Fin.cons y ys)) :=
  Iff.rfl

/-- Unfolding of a universal leading block in `altQuant`. -/
theorem altQuant_false_succ {α : Type*} {k : ℕ} (len : Fin (k + 1) → ℕ)
    (P : (Fin (k + 1) → List α) → Prop) :
    altQuant false len P ↔
      ∀ y : List α, y.length = len 0 →
        altQuant true (fun i ↦ len i.succ) (fun ys ↦ P (Fin.cons y ys)) :=
  Iff.rfl

/-- Length-guarded monotonicity of `altQuant` in the matrix predicate. -/
theorem altQuant_mono {α : Type*} {q : Bool} {k : ℕ} {len : Fin k → ℕ}
    {P Q : (Fin k → List α) → Prop}
    (h : ∀ y : Fin k → List α, (∀ r, (y r).length = len r) → P y → Q y) :
    altQuant q len P → altQuant q len Q := by
  induction k generalizing q with
  | zero =>
    simpa only [altQuant_zero] using h Fin.elim0 fun r ↦ Fin.elim0 r
  | succ k ih =>
    cases q
    · intro hP y hy
      exact ih (fun ys hys ↦ h (Fin.cons y ys) (Fin.cases hy hys)) (hP y hy)
    · rintro ⟨y, hy, hP⟩
      exact ⟨y, hy, ih (fun ys hys ↦ h (Fin.cons y ys) (Fin.cases hy hys)) hP⟩

/-- Length-guarded congruence of `altQuant` in the matrix predicate. -/
theorem altQuant_congr {α : Type*} {q : Bool} {k : ℕ} {len : Fin k → ℕ}
    {P Q : (Fin k → List α) → Prop}
    (h : ∀ y : Fin k → List α, (∀ r, (y r).length = len r) → (P y ↔ Q y)) :
    altQuant q len P ↔ altQuant q len Q :=
  ⟨altQuant_mono fun y hy ↦ (h y hy).mp, altQuant_mono fun y hy ↦ (h y hy).mpr⟩

/-- De Morgan quantifier duality for `altQuant`: negating swaps `∃` and `∀` and negates the
matrix predicate. -/
theorem not_altQuant {α : Type*} (q : Bool) {k : ℕ} (len : Fin k → ℕ)
    (P : (Fin k → List α) → Prop) :
    ¬ altQuant q len P ↔ altQuant (!q) len (fun y ↦ ¬ P y) := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    cases q
    · simp only [altQuant_false_succ, Bool.not_false, altQuant_true_succ, not_forall,
        exists_prop, ih, Bool.not_true]
    · simp only [altQuant_true_succ, Bool.not_true, altQuant_false_succ, not_exists,
        not_and, ih, Bool.not_false]

/-- Fixed-witness-profile slice `Σ_k^{(f_{j_0}, …, f_{j_{k-1}})} · 𝓛` of Definition 3.1. -/
def sigmaOpFixed {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) {k : ℕ} (j : Fin k → ℕ)
    (𝓛 : Set (Set (List α))) : Set (Set (List α)) :=
  {L | ∃ L' ∈ 𝓛, ∀ x : List α,
    x ∈ L ↔ altQuant true (fun r ↦ F (j r) x.length)
      fun y ↦ charFun L' (P.encodeTuple x y) = [stdSym1 α]}

/-- Fixed-witness-profile slice `Π_k^{(f_{j_0}, …, f_{j_{k-1}})} · 𝓛` of the complement operator. -/
def piOpFixed {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) {k : ℕ} (j : Fin k → ℕ)
    (𝓛 : Set (Set (List α))) : Set (Set (List α)) :=
  {L | ∃ L' ∈ 𝓛, ∀ x : List α,
    x ∈ L ↔ altQuant false (fun r ↦ F (j r) x.length)
      fun y ↦ charFun L' (P.encodeTuple x y) = [stdSym1 α]}

/-- **Definition 3.1** (`\label{eq:operatoraction}`, lines 319--326): the alternating quantifier
complexity class operator `Σ_k^f · 𝓛`. A language `L` lies in `sigmaOp P F k 𝓛` iff there exist
`f₁, …, f_k ∈ F` (indexed by `j : Fin k → ℕ`) and `L' ∈ 𝓛` such that for all `x ∈ Σ*`,
`x ∈ L ↔ (∃ y₁ ∈ Σ^{f₁(|x|)})(∀ y₂ ∈ Σ^{f₂(|x|)}) … (Q_k y_k ∈ Σ^{f_k(|x|)}) χ_{L'}(⟨x, y⟩) = 1`.
-/
def sigmaOp {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) (k : ℕ)
    (𝓛 : Set (Set (List α))) : Set (Set (List α)) :=
  {L | ∃ (j : Fin k → ℕ) (L' : Set (List α)), L' ∈ 𝓛 ∧
    ∀ x : List α,
      x ∈ L ↔ altQuant true (fun r ↦ F (j r) x.length)
        fun y ↦ charFun L' (P.encodeTuple x y) = [stdSym1 α]}

/-- Complement alternating quantifier operator `Π_k^f · 𝓛` (Section 3.1, line 365), starting with a
universal quantifier `∀ y₁ ∈ Σ^{f₁(|x|)}`. -/
def piOp {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) (k : ℕ)
    (𝓛 : Set (Set (List α))) : Set (Set (List α)) :=
  {L | ∃ (j : Fin k → ℕ) (L' : Set (List α)), L' ∈ 𝓛 ∧
    ∀ x : List α,
      x ∈ L ↔ altQuant false (fun r ↦ F (j r) x.length)
        fun y ↦ charFun L' (P.encodeTuple x y) = [stdSym1 α]}

/-- Membership characterization for `sigmaOp P F k 𝓛`. -/
theorem mem_sigmaOp_iff {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {F : ℕ → ℕ → ℕ} {k : ℕ} {𝓛 : Set (Set (List α))} {L : Set (List α)} :
    L ∈ sigmaOp P F k 𝓛 ↔ ∃ (j : Fin k → ℕ) (L' : Set (List α)), L' ∈ 𝓛 ∧ ∀ x : List α,
      x ∈ L ↔ altQuant true (fun r ↦ F (j r) x.length)
        fun y ↦ charFun L' (P.encodeTuple x y) = [stdSym1 α] := by rfl

/-- Membership characterization for `piOp P F k 𝓛`. -/
theorem mem_piOp_iff {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {F : ℕ → ℕ → ℕ} {k : ℕ} {𝓛 : Set (Set (List α))} {L : Set (List α)} :
    L ∈ piOp P F k 𝓛 ↔ ∃ (j : Fin k → ℕ) (L' : Set (List α)), L' ∈ 𝓛 ∧ ∀ x : List α,
      x ∈ L ↔ altQuant false (fun r ↦ F (j r) x.length)
        fun y ↦ charFun L' (P.encodeTuple x y) = [stdSym1 α] := by rfl

/-- `sigmaOp P F k 𝓛` is the union of `sigmaOpFixed P F j 𝓛` over all witness profiles
`j : Fin k → ℕ`. -/
theorem sigmaOp_eq_iUnion_fixed {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) (k : ℕ) (𝓛 : Set (Set (List α))) :
    sigmaOp P F k 𝓛 = ⋃ j : Fin k → ℕ, sigmaOpFixed P F j 𝓛 := by
  ext L; simp [sigmaOp, sigmaOpFixed]

/-- `piOp P F k 𝓛` is the union of `piOpFixed P F j 𝓛` over all witness profiles `j : Fin k → ℕ`. -/
theorem piOp_eq_iUnion_fixed {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) (k : ℕ) (𝓛 : Set (Set (List α))) :
    piOp P F k 𝓛 = ⋃ j : Fin k → ℕ, piOpFixed P F j 𝓛 := by
  ext L; simp [piOp, piOpFixed]

/-- **Observation 3.1** (`\label{obs:monotone}`, lines 330--333): for all collections `F`, all
`k : ℕ`, and all language classes `𝓛₁, 𝓛₂`, `𝓛₁ ⊆ 𝓛₂` implies `Σ_k^f · 𝓛₁ ⊆ Σ_k^f · 𝓛₂`. -/
theorem sigmaOp_mono {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) (k : ℕ) {𝓛₁ 𝓛₂ : Set (Set (List α))}
    (h : 𝓛₁ ⊆ 𝓛₂) : sigmaOp P F k 𝓛₁ ⊆ sigmaOp P F k 𝓛₂ :=
  fun _ ⟨j, L', hL', hiff⟩ ↦ ⟨j, L', h hL', hiff⟩

/-- Monotonicity of the complement operator `Π_k^f` (Section 3.1, line 365). -/
theorem piOp_mono {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) (k : ℕ) {𝓛₁ 𝓛₂ : Set (Set (List α))}
    (h : 𝓛₁ ⊆ 𝓛₂) : piOp P F k 𝓛₁ ⊆ piOp P F k 𝓛₂ :=
  fun _ ⟨j, L', hL', hiff⟩ ↦ ⟨j, L', h hL', hiff⟩

/-- Exact complement duality between `Π_k^f · 𝓛` and `Σ_k^f · co-𝓛`. -/
theorem mem_piOp_iff_compl_mem_sigmaOp {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {F : ℕ → ℕ → ℕ} {k : ℕ} {𝓛 : Set (Set (List α))} {L : Set (List α)} :
    L ∈ piOp P F k 𝓛 ↔ Lᶜ ∈ sigmaOp P F k {M | Mᶜ ∈ 𝓛} := by
  have hne := stdSym0_ne_stdSym1 α
  constructor
  · rintro ⟨j, L', hL', hiff⟩
    refine ⟨j, L'ᶜ, by simpa using hL', fun x ↦ ?_⟩
    rw [Set.mem_compl_iff, hiff x, not_altQuant, Bool.not_false]
    exact altQuant_congr fun y _ ↦ by
      rw [wordCharFun_eq_true_iff hne, wordCharFun_eq_true_iff hne, Set.mem_compl_iff]
  · rintro ⟨j, L', hL', hiff⟩
    refine ⟨j, L'ᶜ, hL', fun x ↦ ?_⟩
    have hx := not_congr (hiff x)
    rw [Set.mem_compl_iff, not_not, not_altQuant, Bool.not_true] at hx
    exact hx.trans (altQuant_congr fun y _ ↦ by
      rw [wordCharFun_eq_true_iff hne, wordCharFun_eq_true_iff hne, Set.mem_compl_iff])

/-- Locus predicate marking words `z ∈ Σ*` of the form `⟨x, y₁, …, y_k⟩` with `|y_r| = F (j r) |x|`
for all `r : Fin k`. -/
def IsValidTuple {α : Type*} [Primcodable α] (P : WordPairing α) (F : ℕ → ℕ → ℕ) {k : ℕ}
    (j : Fin k → ℕ) (z : List α) : Prop :=
  ∃ (x : List α) (y : Fin k → List α),
    (∀ r : Fin k, (y r).length = F (j r) x.length) ∧ P.encodeTuple x y = z

/-- Predicate asserting that `φ_e` is a total `{0, 1}`-valued word program (outputting either
`[stdSym0 α]` or `[stdSym1 α]` on every input `z ∈ Σ*`). -/
def IsTotalBoolProgram {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (φ : AcceptableNumbering α) (e : ℕ) : Prop :=
  ∀ z : List α, [stdSym0 α] ∈ φ.eval e z ∨ [stdSym1 α] ∈ φ.eval e z

/-- Unfolding equivalence for `IsTotalBoolProgram`. -/
theorem isTotalBoolProgram_iff {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {φ : AcceptableNumbering α} {e : ℕ} :
    IsTotalBoolProgram φ e ↔ ∀ z : List α, [stdSym0 α] ∈ φ.eval e z ∨ [stdSym1 α] ∈ φ.eval e z := by
  rfl

/-- Predicate asserting that `φ_e ∈ P(Σ* → {0, 1})` is a partial `{0, 1}`-valued word program
(every convergent output is `[stdSym0 α]` or `[stdSym1 α]`). -/
def IsPartialBoolProgram {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (φ : AcceptableNumbering α) (e : ℕ) : Prop :=
  ∀ (z w : List α), w ∈ φ.eval e z → w = [stdSym0 α] ∨ w = [stdSym1 α]

/-- Every total `{0, 1}`-valued word program is partial `{0, 1}`-valued. -/
theorem isPartialBoolProgram_of_total {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {φ : AcceptableNumbering α} {e : ℕ} (he : IsTotalBoolProgram φ e) :
    IsPartialBoolProgram φ e := by
  intro z w hw
  rcases he z with h0 | h1
  · exact Or.inl (Part.mem_unique hw h0)
  · exact Or.inr (Part.mem_unique hw h1)

private lemma charFun_setOf_mem_of_total {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {φ : AcceptableNumbering α} {e : ℕ} (he : IsTotalBoolProgram φ e) (z : List α) :
    charFun {u : List α | [stdSym1 α] ∈ φ.eval e u} z ∈ φ.eval e z := by
  by_cases hz : [stdSym1 α] ∈ φ.eval e z
  · rwa [charFun_of_mem hz]
  · rcases he z with h0 | h1
    · rwa [charFun_of_notMem hz]
    · exact absurd h1 hz

private lemma finite_encoded_tuples_of_finite {α : Type*} [Finite α] [Primcodable α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) {k : ℕ} (j : Fin k → ℕ) {E : Set (List α)}
    (hE : E.Finite) :
    {z : List α | ∃ x ∈ E, ∃ y : Fin k → List α,
      (∀ r : Fin k, (y r).length = F (j r) x.length) ∧ P.encodeTuple x y = z}.Finite := by
  have hsub : ∀ x : List α,
      ((P.encodeTuple x) '' {y : Fin k → List α |
        ∀ r : Fin k, (y r).length = F (j r) x.length}).Finite := fun x ↦
    (Set.Finite.pi' fun r ↦ finite_setOf_length_eq (F (j r) x.length)).image (P.encodeTuple x)
  refine (hE.biUnion fun x _ ↦ hsub x).subset fun z ⟨x, hx, y, hy, heq⟩ ↦
    Set.mem_iUnion₂.mpr ⟨x, hx, y, hy, heq⟩

private lemma cofinite_cost_of_onLocus_and_offLocus {α : Type*} [Finite α] [Primcodable α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) {k : ℕ} (j : Fin k → ℕ) (e : ℕ) {t : ℕ → ℕ} (ht : Monotone t)
    (hon : ∀ᶠ x : List α in cofinite, ∀ y : Fin k → List α,
      (∀ r : Fin k, (y r).length = F (j r) x.length) →
        ∃ m ∈ Φ.cost e (P.encodeTuple x y), m ≤ t (P.encodeSingle x).length)
    (hoff : ∀ᶠ z : List α in cofinite,
      ¬ IsValidTuple P F j z → ∃ m ∈ Φ.cost e z, m ≤ t z.length) :
    ∀ᶠ z : List α in cofinite, ∃ m ∈ Φ.cost e z, m ≤ t z.length := by
  have hbad_fin := finite_encoded_tuples_of_finite P F j hon
  filter_upwards [hbad_fin.compl_mem_cofinite, hoff] with z hnotbad hnotloc
  by_cases hloc : IsValidTuple P F j z
  · obtain ⟨x, y, hlen, rfl⟩ := hloc
    have hx : ∀ y' : Fin k → List α, (∀ r, (y' r).length = F (j r) x.length) →
        ∃ m ∈ Φ.cost e (P.encodeTuple x y'), m ≤ t (P.encodeSingle x).length := by
      by_contra hxnot
      exact hnotbad ⟨x, hxnot, y, hlen, rfl⟩
    obtain ⟨m, hm, hle⟩ := hx y hlen
    exact ⟨m, hm, hle.trans (ht (P.length_encodeSingle_le_encodeTuple x y))⟩
  · exact hnotloc hloc

private lemma cofinite_onLocus_of_envelope {α : Type*} [Finite α] [Primcodable α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    {F : ℕ → ℕ → ℕ} (hF : IsAcceptableCollection F) {i g k : ℕ} (j : Fin k → ℕ) {C e : ℕ}
    (hC : ∀ (x : List α) (y : Fin k → List α),
      (P.encodeTuple x y).length ≤
        x.length + (∑ r : Fin k, (y r).length) +
          C * (Nat.log 2 x.length +
            (∑ r : Fin k, if r.1 + 1 < k then Nat.log 2 (y r).length else 0) + 1))
    (hg : (fun n ↦ F i (n + (∑ r : Fin k, F (j r) n) +
        C * (Nat.log 2 n +
          (∑ r : Fin k, if r.1 + 1 < k then Nat.log 2 (F (j r) n) else 0) + 1)))
      ≤ᶠ[atTop] F g)
    (he : ∀ᶠ z : List α in cofinite, ∃ m ∈ Φ.cost e z, m ≤ F i z.length) :
    ∀ᶠ x : List α in cofinite, ∀ y : Fin k → List α,
      (∀ r : Fin k, (y r).length = F (j r) x.length) →
        ∃ m ∈ Φ.cost e (P.encodeTuple x y), m ≤ F g (P.encodeSingle x).length := by
  have hlen_ev := eventually_atTop_forall_length_of_cofinite he
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hlen_ev
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hg
  refine Filter.Eventually.mono (finite_setOf_length_lt (α := α) (max N₁ N₂)).compl_mem_cofinite
    fun x hx y hy ↦ ?_
  have hxlen : max N₁ N₂ ≤ x.length := Nat.le_of_not_lt hx
  have htz : N₁ ≤ (P.encodeTuple x y).length :=
    ((le_max_left N₁ N₂).trans hxlen).trans
      ((Nat.le_add_right x.length _).trans (P.length_add_sum_le_encodeTuple x y))
  obtain ⟨m, hm, hmi⟩ := hN₁ (P.encodeTuple x y).length htz (P.encodeTuple x y) rfl
  have henv : (P.encodeTuple x y).length ≤
      x.length + (∑ r : Fin k, F (j r) x.length) +
        C * (Nat.log 2 x.length +
          (∑ r : Fin k, if r.1 + 1 < k then Nat.log 2 (F (j r) x.length) else 0) + 1) := by
    simpa [hy] using hC x y
  refine ⟨m, hm, ?_⟩
  calc
    m ≤ F i (P.encodeTuple x y).length := hmi
    _ ≤ F i (x.length + (∑ r : Fin k, F (j r) x.length) +
          C * (Nat.log 2 x.length +
            (∑ r : Fin k, if r.1 + 1 < k then Nat.log 2 (F (j r) x.length) else 0) + 1)) :=
        hF.monotone i henv
    _ ≤ F g x.length := hN₂ x.length ((le_max_right N₁ N₂).trans hxlen)
    _ ≤ F g (P.encodeSingle x).length := hF.monotone g (P.length_le_encodeSingle x)

/-- Alternating witness-independent Blum language class parameterized by leading quantifier
`q : Bool` (`true` for `Σ_k L_Φ^f(t)`, `false` for `Π_k L_Φ^f(t)`). -/
def altBlumClass {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (q : Bool) (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (k : ℕ) (t : ℕ → ℕ) : Set (Set (List α)) :=
  {L | ∃ (j : Fin k → ℕ) (e : ℕ),
    IsTotalBoolProgram φ e ∧
    (∀ᶠ x : List α in cofinite, ∀ y : Fin k → List α,
      (∀ r : Fin k, (y r).length = F (j r) x.length) →
        ∃ m ∈ Φ.cost e (P.encodeTuple x y), m ≤ t (P.encodeSingle x).length) ∧
    (∀ᶠ z : List α in cofinite,
      ¬ IsValidTuple P F j z → ∃ m ∈ Φ.cost e z, m ≤ t z.length) ∧
    ∀ x : List α,
      x ∈ L ↔ altQuant q (fun r ↦ F (j r) x.length)
        fun y ↦ [stdSym1 α] ∈ φ.eval e (P.encodeTuple x y)}

/-- **Definition 3.3** (lines 352--361): the witness-independent alternating Blum language class
`Σ_k L_Φ^f(t)`, clarified with bounded-witness almost-everywhere on-locus cost
`Φ(e, ⟨x, y⟩) ≤ t(|⟨x⟩|)` (`|y_r| = f_r(|x|)`) and total `{0, 1}`-valued verifier with almost-
everywhere off-locus cost `Φ(e, z) ≤ t(|z|)` (see `README.md` `## Formalization Notes`). -/
@[expose] def sigmaBlumClass {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (k : ℕ) (t : ℕ → ℕ) : Set (Set (List α)) :=
  altBlumClass true P Φ F k t

/-- Complement witness-independent alternating Blum language class `Π_k L_Φ^f(t)` (Section 3.1,
line 365). -/
@[expose] def piBlumClass {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (k : ℕ) (t : ℕ → ℕ) : Set (Set (List α)) :=
  altBlumClass false P Φ F k t

/-- Partial on-locus-only alternating Blum class (`q = true` for `Σ_k`, `q = false` for `Π_k`),
imposing only `φ_e ∈ P(Σ* → {0, 1})` and the bounded-witness almost-everywhere on-locus bound
`Φ(e, ⟨x, y⟩) ≤ t(|⟨x⟩|)`. -/
def altBlumClassOnLocus {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (q : Bool) (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (k : ℕ) (t : ℕ → ℕ) : Set (Set (List α)) :=
  {L | ∃ (j : Fin k → ℕ) (e : ℕ),
    IsPartialBoolProgram φ e ∧
    (∀ᶠ x : List α in cofinite, ∀ y : Fin k → List α,
      (∀ r : Fin k, (y r).length = F (j r) x.length) →
        ∃ m ∈ Φ.cost e (P.encodeTuple x y), m ≤ t (P.encodeSingle x).length) ∧
    ∀ x : List α,
      x ∈ L ↔ altQuant q (fun r ↦ F (j r) x.length)
        fun y ↦ [stdSym1 α] ∈ φ.eval e (P.encodeTuple x y)}

/-- Partial on-locus-only variant of Definition 3.3 (`Σ_k L_Φ^f(t)` without off-locus bounds). -/
@[expose] def sigmaBlumClassOnLocus {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (k : ℕ) (t : ℕ → ℕ) : Set (Set (List α)) :=
  altBlumClassOnLocus true P Φ F k t

/-- Partial on-locus-only variant of `Π_k L_Φ^f(t)` without off-locus bounds. -/
@[expose] def piBlumClassOnLocus {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (k : ℕ) (t : ℕ → ℕ) : Set (Set (List α)) :=
  altBlumClassOnLocus false P Φ F k t

/-- Every language in `sigmaBlumClass` belongs to `sigmaBlumClassOnLocus`. -/
theorem sigmaBlumClass_subset_onLocus {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (k : ℕ) (t : ℕ → ℕ) :
    sigmaBlumClass P Φ F k t ⊆ sigmaBlumClassOnLocus P Φ F k t :=
  fun _ ⟨j, e, htot, hon, _, hiff⟩ ↦ ⟨j, e, isPartialBoolProgram_of_total htot, hon, hiff⟩

/-- Pull an `atTop` pointwise inequality back to cofinite words along `|P.encodeSingle x|`. -/
theorem eventually_cofinite_encodeSingle_of_atTop {α : Type*} [Finite α] [Primcodable α]
    (P : WordPairing α) {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ᶠ[atTop] t₂) :
    ∀ᶠ x : List α in cofinite, t₁ (P.encodeSingle x).length ≤ t₂ (P.encodeSingle x).length := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact Filter.Eventually.mono (finite_setOf_length_lt (α := α) N).compl_mem_cofinite fun x hx ↦
    hN _ ((Nat.le_of_not_lt hx).trans (P.length_le_encodeSingle x))

/-- Membership characterization for `altBlumClass q P Φ F k t`. -/
theorem mem_altBlumClass_iff {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α] {q : Bool}
    {P : WordPairing α} {φ : AcceptableNumbering α} {Φ : WordBlumMeasure φ} {F : ℕ → ℕ → ℕ}
    {k : ℕ} {t : ℕ → ℕ} {L : Set (List α)} :
    L ∈ altBlumClass q P Φ F k t ↔ ∃ (j : Fin k → ℕ) (e : ℕ), IsTotalBoolProgram φ e ∧
      (∀ᶠ x : List α in cofinite, ∀ y : Fin k → List α, (∀ r, (y r).length = F (j r) x.length) →
        ∃ m ∈ Φ.cost e (P.encodeTuple x y), m ≤ t (P.encodeSingle x).length) ∧
      (∀ᶠ z : List α in cofinite, ¬ IsValidTuple P F j z → ∃ m ∈ Φ.cost e z, m ≤ t z.length) ∧
      ∀ x : List α, x ∈ L ↔ altQuant q (fun r ↦ F (j r) x.length)
        fun y ↦ [stdSym1 α] ∈ φ.eval e (P.encodeTuple x y) := by rfl

/-- Membership characterization for `altBlumClassOnLocus q P Φ F k t`. -/
theorem mem_altBlumClassOnLocus_iff {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {q : Bool} {P : WordPairing α} {φ : AcceptableNumbering α} {Φ : WordBlumMeasure φ}
    {F : ℕ → ℕ → ℕ} {k : ℕ} {t : ℕ → ℕ} {L : Set (List α)} :
    L ∈ altBlumClassOnLocus q P Φ F k t ↔ ∃ (j : Fin k → ℕ) (e : ℕ), IsPartialBoolProgram φ e ∧
      (∀ᶠ x : List α in cofinite, ∀ y : Fin k → List α, (∀ r, (y r).length = F (j r) x.length) →
        ∃ m ∈ Φ.cost e (P.encodeTuple x y), m ≤ t (P.encodeSingle x).length) ∧
      ∀ x : List α, x ∈ L ↔ altQuant q (fun r ↦ F (j r) x.length)
        fun y ↦ [stdSym1 α] ∈ φ.eval e (P.encodeTuple x y) := by rfl

/-- Almost-everywhere monotonicity of `altBlumClass` in `t`. -/
theorem altBlumClass_mono {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {q : Bool} {P : WordPairing α} {φ : AcceptableNumbering α} {Φ : WordBlumMeasure φ}
    {F : ℕ → ℕ → ℕ} {k : ℕ} {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ᶠ[atTop] t₂) :
    altBlumClass q P Φ F k t₁ ⊆ altBlumClass q P Φ F k t₂ := by
  rintro L ⟨j, e, htot, hon, hoff, hiff⟩
  refine ⟨j, e, htot, ?_, ?_, hiff⟩
  · filter_upwards [hon, eventually_cofinite_encodeSingle_of_atTop P h] with x hx ht y hy
    obtain ⟨m, hm, hle⟩ := hx y hy
    exact ⟨m, hm, hle.trans ht⟩
  · filter_upwards [hoff, eventually_cofinite_of_eventually_atTop_length (α := α) h]
      with z hz ht hnot
    obtain ⟨m, hm, hle⟩ := hz hnot
    exact ⟨m, hm, hle.trans ht⟩

/-- Almost-everywhere monotonicity of `sigmaBlumClass` in `t`. -/
theorem sigmaBlumClass_mono {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {φ : AcceptableNumbering α} {Φ : WordBlumMeasure φ}
    {F : ℕ → ℕ → ℕ} {k : ℕ} {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ᶠ[atTop] t₂) :
    sigmaBlumClass P Φ F k t₁ ⊆ sigmaBlumClass P Φ F k t₂ :=
  altBlumClass_mono h

/-- Almost-everywhere monotonicity of `piBlumClass` in `t`. -/
theorem piBlumClass_mono {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {φ : AcceptableNumbering α} {Φ : WordBlumMeasure φ}
    {F : ℕ → ℕ → ℕ} {k : ℕ} {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ᶠ[atTop] t₂) :
    piBlumClass P Φ F k t₁ ⊆ piBlumClass P Φ F k t₂ :=
  altBlumClass_mono h

/-- Almost-everywhere monotonicity of `altBlumClassOnLocus` in `t`. -/
theorem altBlumClassOnLocus_mono {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {q : Bool} {P : WordPairing α} {φ : AcceptableNumbering α} {Φ : WordBlumMeasure φ}
    {F : ℕ → ℕ → ℕ} {k : ℕ} {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ᶠ[atTop] t₂) :
    altBlumClassOnLocus q P Φ F k t₁ ⊆ altBlumClassOnLocus q P Φ F k t₂ := by
  rintro L ⟨j, e, hpart, hon, hiff⟩
  refine ⟨j, e, hpart, ?_, hiff⟩
  filter_upwards [hon, eventually_cofinite_encodeSingle_of_atTop P h] with x hx ht y hy
  obtain ⟨m, hm, hle⟩ := hx y hy
  exact ⟨m, hm, hle.trans ht⟩

/-- Almost-everywhere monotonicity of `sigmaBlumClassOnLocus` in `t`. -/
theorem sigmaBlumClassOnLocus_mono {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {φ : AcceptableNumbering α} {Φ : WordBlumMeasure φ}
    {F : ℕ → ℕ → ℕ} {k : ℕ} {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ᶠ[atTop] t₂) :
    sigmaBlumClassOnLocus P Φ F k t₁ ⊆ sigmaBlumClassOnLocus P Φ F k t₂ :=
  altBlumClassOnLocus_mono h

/-- Almost-everywhere monotonicity of `piBlumClassOnLocus` in `t`. -/
theorem piBlumClassOnLocus_mono {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {φ : AcceptableNumbering α} {Φ : WordBlumMeasure φ}
    {F : ℕ → ℕ → ℕ} {k : ℕ} {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ᶠ[atTop] t₂) :
    piBlumClassOnLocus P Φ F k t₁ ⊆ piBlumClassOnLocus P Φ F k t₂ :=
  altBlumClassOnLocus_mono h

/-! ### Section 3.2: Witness criteria, witness sets, `W_ω^f`, `W_ω L_Φ^f`, and Table 1 -/

/-- A binary relation `R ⊆ ℕ × ℕ` is a **total computable relation over `ℕ`** (Definition 3.4,
line 372) if membership `(m, n) ∈ R` is decided by a total computable Boolean function
`b : ℕ → ℕ → Bool`. -/
def ComputableRel (R : Set (ℕ × ℕ)) : Prop :=
  ∃ b : ℕ → ℕ → Bool, Computable₂ b ∧ ∀ m n : ℕ, (m, n) ∈ R ↔ b m n = true

/-- Equality `(=)` on `ℕ` is a total computable relation. -/
theorem computableRel_eq : ComputableRel {p | p.1 = p.2} :=
  ⟨(· == ·), Primrec.beq.to_comp, fun _ _ ↦ beq_iff_eq.symm⟩

/-- Inequality `(≠)` on `ℕ` is a total computable relation. -/
theorem computableRel_ne : ComputableRel {p | p.1 ≠ p.2} :=
  ⟨fun m n ↦ !(m == n), (Primrec.not.comp Primrec.beq).to_comp, fun _ _ ↦ by simp⟩

/-- Strict inequality `(<)` on `ℕ` is a total computable relation. -/
theorem computableRel_lt : ComputableRel {p | p.1 < p.2} :=
  ⟨fun m n ↦ decide (m < n), Primrec.nat_lt.decide.to_comp,
    fun _ _ ↦ Iff.of_eq decide_eq_true_eq.symm⟩

/-- Strict reverse inequality `(>)` on `ℕ` is a total computable relation. -/
theorem computableRel_gt : ComputableRel {p | p.1 > p.2} :=
  ⟨fun m n ↦ decide (n < m), (Primrec.nat_lt.comp Primrec.snd Primrec.fst).decide.to_comp,
    fun _ _ ↦ Iff.of_eq decide_eq_true_eq.symm⟩

/-- Non-strict inequality `(≤)` on `ℕ` is a total computable relation. -/
theorem computableRel_le : ComputableRel {p | p.1 ≤ p.2} :=
  ⟨fun m n ↦ decide (m ≤ n), Primrec.nat_le.decide.to_comp,
    fun _ _ ↦ Iff.of_eq decide_eq_true_eq.symm⟩

/-- Non-strict reverse inequality `(≥)` on `ℕ` is a total computable relation. -/
theorem computableRel_ge : ComputableRel {p | p.1 ≥ p.2} :=
  ⟨fun m n ↦ decide (n ≤ m), (Primrec.nat_le.comp Primrec.snd Primrec.fst).decide.to_comp,
    fun _ _ ↦ Iff.of_eq decide_eq_true_eq.symm⟩

/-- Congruence modulo `k` (`≡_k`, i.e. `m % k = n % k`) is a total computable relation. -/
theorem computableRel_modEq (k : ℕ) : ComputableRel {p | p.1 % k = p.2 % k} :=
  ⟨fun m n ↦ (m % k) == (n % k),
    (Primrec.beq.comp
      (Primrec.nat_mod.comp Primrec.fst (Primrec.const k))
      (Primrec.nat_mod.comp Primrec.snd (Primrec.const k))).to_comp,
    fun _ _ ↦ beq_iff_eq.symm⟩

/-- Non-congruence modulo `k` (`≢_k`, i.e. `m % k ≠ n % k`) is a total computable relation. -/
theorem computableRel_not_modEq (k : ℕ) : ComputableRel {p | p.1 % k ≠ p.2 % k} :=
  ⟨fun m n ↦ !((m % k) == (n % k)),
    (Primrec.not.comp (Primrec.beq.comp
      (Primrec.nat_mod.comp Primrec.fst (Primrec.const k))
      (Primrec.nat_mod.comp Primrec.snd (Primrec.const k)))).to_comp,
    fun _ _ ↦ by simp⟩

/-- **Definition 3.4** (lines 371--373): a **witness criterion** `ω = (R₁, h₁, R₂, h₂)` consisting
of two total computable relations `R₁, R₂ ⊆ ℕ × ℕ` over `ℕ` and two total computable threshold
functions `h₁, h₂ ∈ R(ℕ → ℕ)`. -/
@[ext]
structure WitnessCriterion where
  /-- Acceptance witness-count relation `R₁ ⊆ ℕ × ℕ` applied when `x ∈ L`. -/
  relYes : Set (ℕ × ℕ)
  /-- Acceptance threshold function `h₁ ∈ R(ℕ → ℕ)` evaluated at `f(|x|)`. -/
  boundYes : ℕ → ℕ
  /-- Rejection witness-count relation `R₂ ⊆ ℕ × ℕ` applied when `x ∉ L`. -/
  relNo : Set (ℕ × ℕ)
  /-- Rejection threshold function `h₂ ∈ R(ℕ → ℕ)` evaluated at `f(|x|)`. -/
  boundNo : ℕ → ℕ
  /-- Total computability of `relYes`. -/
  computableRel_relYes : ComputableRel relYes
  /-- Total computability of `boundYes`. -/
  computable_boundYes : Computable boundYes
  /-- Total computability of `relNo`. -/
  computableRel_relNo : ComputableRel relNo
  /-- Total computability of `boundNo`. -/
  computable_boundNo : Computable boundNo

/-- The **witness set** `W(f, L, x) := {y ∈ Σ^{f(|x|)} ∣ χ_L(⟨x, y⟩) = 1}` from Section 3.2
(lines 375--378). -/
noncomputable def witnessSet {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (f : ℕ → ℕ) (L : Set (List α)) (x : List α) : Finset (List α) := by
  classical
  exact (wordsFinset α (f x.length)).filter fun y ↦ charFun L (P.pair x y) = [stdSym1 α]

/-- Membership characterization for `witnessSet P f L x`. -/
theorem mem_witnessSet_iff {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {f : ℕ → ℕ} {L : Set (List α)} {x y : List α} :
    y ∈ witnessSet P f L x ↔ y.length = f x.length ∧ P.pair x y ∈ L := by
  classical
  simp [witnessSet, charFun_eq_true_iff]

/-- Every witness set `W(f, L, x)` has cardinality at most `S(f(|x|)) = (#Σ)^{f(|x|)}`. -/
theorem card_witnessSet_le {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (f : ℕ → ℕ) (L : Set (List α)) (x : List α) :
    (witnessSet P f L x).card ≤ alphabetSizePow α (f x.length) := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (card_wordsFinset α (f x.length))

/-- Partition identity `#W(f, L, x) + #W(f, Lᶜ, x) = (#Σ)^{f(|x|)}`. -/
theorem card_witnessSet_add_compl {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (f : ℕ → ℕ) (L : Set (List α)) (x : List α) :
    (witnessSet P f L x).card + (witnessSet P f Lᶜ x).card = alphabetSizePow α (f x.length) := by
  classical
  have hne := stdSym0_ne_stdSym1 α
  have hcomp : witnessSet P f Lᶜ x =
      (wordsFinset α (f x.length)).filter fun y ↦ ¬ (charFun L (P.pair x y) = [stdSym1 α]) := by
    ext y
    simp [mem_witnessSet_iff, charFun_eq_true_iff]
  rw [hcomp]
  exact (Finset.card_filter_add_card_filter_not _).trans (card_wordsFinset α (f x.length))

/-- Program-level witness count `#{y ∈ Σ^m ∣ φ_e(⟨x, y⟩) = 1}` for Definition 3.7 (lines
474--475). -/
noncomputable def progWitnessCount {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (φ : AcceptableNumbering α) (e m : ℕ) (x : List α) : ℕ := by
  classical
  exact ((wordsFinset α m).filter fun y ↦ [stdSym1 α] ∈ φ.eval e (P.pair x y)).card

/-- `progWitnessCount P φ e m x = 0` iff no word of length `m` makes `φ_e(⟨x, y⟩)` accept. -/
theorem progWitnessCount_eq_zero_iff {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {φ : AcceptableNumbering α} {e m : ℕ} {x : List α} :
    progWitnessCount P φ e m x = 0 ↔
      ∀ y : List α, y.length = m → [stdSym1 α] ∉ φ.eval e (P.pair x y) := by
  classical
  simp [progWitnessCount, Finset.filter_eq_empty_iff, mem_wordsFinset_iff]

/-- `progWitnessCount P φ e m x = (#Σ)^m` iff every word of length `m` makes `φ_e(⟨x, y⟩)` accept.
-/
theorem progWitnessCount_eq_alphabetSizePow_iff
    {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {φ : AcceptableNumbering α} {e m : ℕ} {x : List α} :
    progWitnessCount P φ e m x = alphabetSizePow α m ↔
      ∀ y : List α, y.length = m → [stdSym1 α] ∈ φ.eval e (P.pair x y) := by
  classical
  rw [progWitnessCount, alphabetSizePow, ← card_wordsFinset α m, Finset.card_filter_eq_iff]
  simp [mem_wordsFinset_iff]

private lemma progWitnessCount_eq_card_witnessSet
    {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} {e : ℕ} (f : ℕ → ℕ) {L' : Set (List α)}
    (he : ∀ z, charFun L' z ∈ φ.eval e z) (x : List α) :
    progWitnessCount P φ e (f x.length) x = (witnessSet P f L' x).card := by
  classical
  refine congrArg Finset.card (Finset.filter_congr fun y _ ↦ ?_)
  exact ⟨fun h1 ↦ Part.mem_unique (he (P.pair x y)) h1, fun h1 ↦ h1 ▸ he (P.pair x y)⟩

/-- Fixed-witness-length slice `W_ω^{(f_j)} · 𝓛` of Definition 3.5. -/
def witnessOpFixed {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) (ω : WitnessCriterion) (j : ℕ)
    (𝓛 : Set (Set (List α))) : Set (Set (List α)) :=
  {L | ∃ L' ∈ 𝓛, ∀ x : List α,
    (x ∈ L → ((witnessSet P (F j) L' x).card, ω.boundYes (F j x.length)) ∈ ω.relYes) ∧
    (x ∉ L → ((witnessSet P (F j) L' x).card, ω.boundNo (F j x.length)) ∈ ω.relNo)}

/-- **Definition 3.5** (`\label{eq:Woperator}`, lines 380--389): the witness-counting complexity
class operator `W_ω^f · 𝓛`. A language `L` lies in `witnessOp P F ω 𝓛` iff there exist `f ∈ F` and
`L' ∈ 𝓛` such that for all `x ∈ Σ*`, `x ∈ L → R₁(#W(f, L', x), h₁(f(|x|)))` and
`x ∉ L → R₂(#W(f, L', x), h₂(f(|x|)))`. -/
def witnessOp {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) (ω : WitnessCriterion)
    (𝓛 : Set (Set (List α))) : Set (Set (List α)) :=
  {L | ∃ (j : ℕ) (L' : Set (List α)), L' ∈ 𝓛 ∧
    ∀ x : List α,
      (x ∈ L → ((witnessSet P (F j) L' x).card, ω.boundYes (F j x.length)) ∈ ω.relYes) ∧
      (x ∉ L → ((witnessSet P (F j) L' x).card, ω.boundNo (F j x.length)) ∈ ω.relNo)}

/-- Membership characterization for `witnessOp P F ω 𝓛`. -/
theorem mem_witnessOp_iff {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {F : ℕ → ℕ → ℕ} {ω : WitnessCriterion} {𝓛 : Set (Set (List α))}
    {L : Set (List α)} :
    L ∈ witnessOp P F ω 𝓛 ↔ ∃ (j : ℕ) (L' : Set (List α)), L' ∈ 𝓛 ∧ ∀ x : List α,
      (x ∈ L → ((witnessSet P (F j) L' x).card, ω.boundYes (F j x.length)) ∈ ω.relYes) ∧
      (x ∉ L → ((witnessSet P (F j) L' x).card, ω.boundNo (F j x.length)) ∈ ω.relNo) := by rfl

/-- `witnessOp P F ω 𝓛` is the union of `witnessOpFixed P F ω j 𝓛` over all `j : ℕ`. -/
theorem witnessOp_eq_iUnion_fixed {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) (ω : WitnessCriterion) (𝓛 : Set (Set (List α))) :
    witnessOp P F ω 𝓛 = ⋃ j : ℕ, witnessOpFixed P F ω j 𝓛 := by
  ext L; simp [witnessOp, witnessOpFixed]

/-- **Observation 3.2** (`\label{obs:witnessmonotone}`, lines 398--401): for all collections `F`,
all witness criteria `ω`, and all language classes `𝓛₁, 𝓛₂`, `𝓛₁ ⊆ 𝓛₂` implies
`W_ω^f · 𝓛₁ ⊆ W_ω^f · 𝓛₂`. -/
theorem witnessOp_mono {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) (ω : WitnessCriterion)
    {𝓛₁ 𝓛₂ : Set (Set (List α))} (h : 𝓛₁ ⊆ 𝓛₂) :
    witnessOp P F ω 𝓛₁ ⊆ witnessOp P F ω 𝓛₂ :=
  fun _ ⟨j, L', hL', hspec⟩ ↦ ⟨j, L', h hL', hspec⟩

/-- **Definition 3.7** (lines 467--479): the witness-independent counting Blum language class
`W_ω L_Φ^f(t)`, clarified with bounded-witness almost-everywhere on-locus cost
`Φ(e, ⟨x, w⟩) ≤ t(|⟨x⟩|)` (`|w| = f(|x|)`) and total `{0, 1}`-valued verifier with almost-
everywhere off-locus cost `Φ(e, z) ≤ t(|z|)` (see `README.md` `## Formalization Notes`). -/
def witnessBlumClass {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (ω : WitnessCriterion) (t : ℕ → ℕ) : Set (Set (List α)) :=
  {L | ∃ (j e : ℕ),
    IsTotalBoolProgram φ e ∧
    (∀ᶠ x : List α in cofinite, ∀ w : List α, w.length = F j x.length →
      ∃ m ∈ Φ.cost e (P.pair x w), m ≤ t (P.encodeSingle x).length) ∧
    (∀ᶠ z : List α in cofinite,
      ¬ IsValidTuple P F (fun _ : Fin 1 ↦ j) z → ∃ m ∈ Φ.cost e z, m ≤ t z.length) ∧
    ∀ x : List α,
      (x ∈ L → (progWitnessCount P φ e (F j x.length) x, ω.boundYes (F j x.length)) ∈ ω.relYes) ∧
      (x ∉ L → (progWitnessCount P φ e (F j x.length) x, ω.boundNo (F j x.length)) ∈ ω.relNo)}

/-- Partial on-locus-only variant of Definition 3.7 (`W_ω L_Φ^f(t)` without off-locus bounds). -/
def witnessBlumClassOnLocus {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (ω : WitnessCriterion) (t : ℕ → ℕ) : Set (Set (List α)) :=
  {L | ∃ (j e : ℕ),
    IsPartialBoolProgram φ e ∧
    (∀ᶠ x : List α in cofinite, ∀ w : List α, w.length = F j x.length →
      ∃ m ∈ Φ.cost e (P.pair x w), m ≤ t (P.encodeSingle x).length) ∧
    ∀ x : List α,
      (x ∈ L → (progWitnessCount P φ e (F j x.length) x, ω.boundYes (F j x.length)) ∈ ω.relYes) ∧
      (x ∉ L → (progWitnessCount P φ e (F j x.length) x, ω.boundNo (F j x.length)) ∈ ω.relNo)}

/-- Membership characterization for `witnessBlumClass P Φ F ω t`. -/
theorem mem_witnessBlumClass_iff {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {φ : AcceptableNumbering α} {Φ : WordBlumMeasure φ}
    {F : ℕ → ℕ → ℕ} {ω : WitnessCriterion} {t : ℕ → ℕ} {L : Set (List α)} :
    L ∈ witnessBlumClass P Φ F ω t ↔ ∃ (j e : ℕ), IsTotalBoolProgram φ e ∧
      (∀ᶠ x : List α in cofinite, ∀ w : List α, w.length = F j x.length →
        ∃ m ∈ Φ.cost e (P.pair x w), m ≤ t (P.encodeSingle x).length) ∧
      (∀ᶠ z : List α in cofinite,
        ¬ IsValidTuple P F (fun _ : Fin 1 ↦ j) z → ∃ m ∈ Φ.cost e z, m ≤ t z.length) ∧
      ∀ x : List α,
        (x ∈ L → (progWitnessCount P φ e (F j x.length) x, ω.boundYes (F j x.length)) ∈ ω.relYes) ∧
        (x ∉ L → (progWitnessCount P φ e (F j x.length) x, ω.boundNo (F j x.length)) ∈ ω.relNo) :=
  by rfl

/-- Membership characterization for `witnessBlumClassOnLocus P Φ F ω t`. -/
theorem mem_witnessBlumClassOnLocus_iff {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {φ : AcceptableNumbering α} {Φ : WordBlumMeasure φ}
    {F : ℕ → ℕ → ℕ} {ω : WitnessCriterion} {t : ℕ → ℕ} {L : Set (List α)} :
    L ∈ witnessBlumClassOnLocus P Φ F ω t ↔ ∃ (j e : ℕ), IsPartialBoolProgram φ e ∧
      (∀ᶠ x : List α in cofinite, ∀ w : List α, w.length = F j x.length →
        ∃ m ∈ Φ.cost e (P.pair x w), m ≤ t (P.encodeSingle x).length) ∧
      ∀ x : List α,
        (x ∈ L → (progWitnessCount P φ e (F j x.length) x, ω.boundYes (F j x.length)) ∈ ω.relYes) ∧
        (x ∉ L → (progWitnessCount P φ e (F j x.length) x, ω.boundNo (F j x.length)) ∈ ω.relNo) :=
  by rfl

/-- Every member of `witnessBlumClass` belongs to `witnessBlumClassOnLocus`. -/
theorem witnessBlumClass_subset_onLocus {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (ω : WitnessCriterion) (t : ℕ → ℕ) :
    witnessBlumClass P Φ F ω t ⊆ witnessBlumClassOnLocus P Φ F ω t :=
  fun _ ⟨j, e, htot, hon, _, hspec⟩ ↦ ⟨j, e, isPartialBoolProgram_of_total htot, hon, hspec⟩

/-- Almost-everywhere monotonicity of `witnessBlumClass` in `t`. -/
theorem witnessBlumClass_mono {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {φ : AcceptableNumbering α} {Φ : WordBlumMeasure φ}
    {F : ℕ → ℕ → ℕ} {ω : WitnessCriterion} {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ᶠ[atTop] t₂) :
    witnessBlumClass P Φ F ω t₁ ⊆ witnessBlumClass P Φ F ω t₂ := by
  rintro L ⟨j, e, htot, hon, hoff, hspec⟩
  refine ⟨j, e, htot, ?_, ?_, hspec⟩
  · filter_upwards [hon, eventually_cofinite_encodeSingle_of_atTop P h] with x hx ht w hw
    obtain ⟨m, hm, hle⟩ := hx w hw
    exact ⟨m, hm, hle.trans ht⟩
  · filter_upwards [hoff, eventually_cofinite_of_eventually_atTop_length (α := α) h]
      with z hz ht hnot
    obtain ⟨m, hm, hle⟩ := hz hnot
    exact ⟨m, hm, hle.trans ht⟩

/-- Almost-everywhere monotonicity of `witnessBlumClassOnLocus` in `t`. -/
theorem witnessBlumClassOnLocus_mono {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    {P : WordPairing α} {φ : AcceptableNumbering α} {Φ : WordBlumMeasure φ}
    {F : ℕ → ℕ → ℕ} {ω : WitnessCriterion} {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ᶠ[atTop] t₂) :
    witnessBlumClassOnLocus P Φ F ω t₁ ⊆ witnessBlumClassOnLocus P Φ F ω t₂ := by
  rintro L ⟨j, e, hpart, hon, hspec⟩
  refine ⟨j, e, hpart, ?_, hspec⟩
  filter_upwards [hon, eventually_cofinite_encodeSingle_of_atTop P h] with x hx ht w hw
  obtain ⟨m, hm, hle⟩ := hx w hw
  exact ⟨m, hm, hle.trans ht⟩

/-! ### Concrete witness criteria from Table 1 and line 393 -/

private lemma computable_div_const (d : ℕ) : Computable fun n : ℕ ↦ n / d :=
  (Primrec.nat_div.comp Primrec.id (Primrec.const d)).to_comp

/-- Witness criterion `(=, S, =, 0)` for `DTIME` / `ID` (Table 1, line 410). -/
@[expose] def idCriterion (α : Type*) [Fintype α] : WitnessCriterion where
  relYes := {p | p.1 = p.2}
  boundYes := alphabetSizePow α
  relNo := {p | p.1 = p.2}
  boundNo _ := 0
  computableRel_relYes := computableRel_eq
  computable_boundYes := computable_alphabetSizePow α
  computableRel_relNo := computableRel_eq
  computable_boundNo := Computable.const 0

/-- Witness criterion `(≥, ⌈2S/3⌉, ≤, ⌊S/3⌋)` for `BPTIME` / `BP` (line 393, Table 1 line 412,
and Definition 3.7 lines 456--457), encoding the exact rational thresholds `c ≥ (2/3) S(n)` and
`c ≤ (1/3) S(n)` over `ℕ`. -/
def bpCriterion (α : Type*) [Fintype α] : WitnessCriterion where
  relYes := {p | p.1 ≥ p.2}
  boundYes n := (2 * alphabetSizePow α n + 2) / 3
  relNo := {p | p.1 ≤ p.2}
  boundNo n := alphabetSizePow α n / 3
  computableRel_relYes := computableRel_ge
  computable_boundYes := (computable_div_const 3).comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) (computable_alphabetSizePow α))
      (Computable.const 2))
  computableRel_relNo := computableRel_le
  computable_boundNo := (computable_div_const 3).comp (computable_alphabetSizePow α)

/-- Exact rational-threshold characterization for `bpCriterion α`. -/
theorem bpCriterion_thresholds_iff (α : Type*) [Fintype α] (c n : ℕ) :
    ((c, (bpCriterion α).boundYes n) ∈ (bpCriterion α).relYes ↔ 2 * alphabetSizePow α n ≤ 3 * c) ∧
    ((c, (bpCriterion α).boundNo n) ∈ (bpCriterion α).relNo ↔ 3 * c ≤ alphabetSizePow α n) := by
  simp only [bpCriterion, Set.mem_ofPred_eq]; constructor <;> omega

/-- Witness criterion `(>, ⌊S/2⌋, ≤, ⌊S/2⌋)` for Gill's strict-majority `PP` / `PTIME` (`2 * c > S`
for members and `2 * c ≤ S` for non-members). -/
def ppCriterion (α : Type*) [Fintype α] : WitnessCriterion where
  relYes := {p | p.1 > p.2}
  boundYes n := alphabetSizePow α n / 2
  relNo := {p | p.1 ≤ p.2}
  boundNo n := alphabetSizePow α n / 2
  computableRel_relYes := computableRel_gt
  computable_boundYes := (computable_div_const 2).comp (computable_alphabetSizePow α)
  computableRel_relNo := computableRel_le
  computable_boundNo := (computable_div_const 2).comp (computable_alphabetSizePow α)

/-- Witness criterion `(>, ⌊S/2⌋, <, ⌈S/2⌉)` for tie-free strict majority `(>, S/2, <, S/2)` from
Table 1 (line 414), encoding `2 * c > S(n)` on members and `2 * c < S(n)` on non-members. -/
def ppStrictCriterion (α : Type*) [Fintype α] : WitnessCriterion where
  relYes := {p | p.1 > p.2}
  boundYes n := alphabetSizePow α n / 2
  relNo := {p | p.1 < p.2}
  boundNo n := (alphabetSizePow α n + 1) / 2
  computableRel_relYes := computableRel_gt
  computable_boundYes := (computable_div_const 2).comp (computable_alphabetSizePow α)
  computableRel_relNo := computableRel_lt
  computable_boundNo := (computable_div_const 2).comp
    (Computable.succ.comp (computable_alphabetSizePow α))

/-- Exact half-threshold characterization for `ppCriterion` and `ppStrictCriterion`. -/
theorem ppCriterion_thresholds_iff (α : Type*) [Fintype α] (c n : ℕ) :
    ((c, (ppCriterion α).boundYes n) ∈ (ppCriterion α).relYes ↔ alphabetSizePow α n < 2 * c) ∧
    ((c, (ppCriterion α).boundNo n) ∈ (ppCriterion α).relNo ↔ 2 * c ≤ alphabetSizePow α n) ∧
    ((c, (ppStrictCriterion α).boundNo n) ∈ (ppStrictCriterion α).relNo ↔
      2 * c < alphabetSizePow α n) := by
  simp only [ppCriterion, ppStrictCriterion, Set.mem_ofPred_eq]; refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Witness criterion `(>, 0, =, 0)` for `NTIME` / `∃^p` (Table 1, line 416). -/
@[expose] def existsCriterion : WitnessCriterion where
  relYes := {p | p.1 > p.2}
  boundYes _ := 0
  relNo := {p | p.1 = p.2}
  boundNo _ := 0
  computableRel_relYes := computableRel_gt
  computable_boundYes := Computable.const 0
  computableRel_relNo := computableRel_eq
  computable_boundNo := Computable.const 0

/-- Witness criterion `(=, S, <, S)` for `coNTIME` / `∀^p` (Table 1, line 418). -/
def forallCriterion (α : Type*) [Fintype α] : WitnessCriterion where
  relYes := {p | p.1 = p.2}
  boundYes := alphabetSizePow α
  relNo := {p | p.1 < p.2}
  boundNo := alphabetSizePow α
  computableRel_relYes := computableRel_eq
  computable_boundYes := computable_alphabetSizePow α
  computableRel_relNo := computableRel_lt
  computable_boundNo := computable_alphabetSizePow α

/-- Witness criterion `(≥, ⌈S/2⌉, =, 0)` for `RTIME` / `R` (Table 1, line 424). -/
def rpCriterion (α : Type*) [Fintype α] : WitnessCriterion where
  relYes := {p | p.1 ≥ p.2}
  boundYes n := (alphabetSizePow α n + 1) / 2
  relNo := {p | p.1 = p.2}
  boundNo _ := 0
  computableRel_relYes := computableRel_ge
  computable_boundYes := (computable_div_const 2).comp
    (Computable.succ.comp (computable_alphabetSizePow α))
  computableRel_relNo := computableRel_eq
  computable_boundNo := Computable.const 0

/-- Witness criterion `(≥, ⌈2S/3⌉, =, 0)` for the `2/3`-threshold formulation of `R` (line 393). -/
def rpTwoThirdsCriterion (α : Type*) [Fintype α] : WitnessCriterion where
  relYes := {p | p.1 ≥ p.2}
  boundYes n := (2 * alphabetSizePow α n + 2) / 3
  relNo := {p | p.1 = p.2}
  boundNo _ := 0
  computableRel_relYes := computableRel_ge
  computable_boundYes := (computable_div_const 3).comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) (computable_alphabetSizePow α))
      (Computable.const 2))
  computableRel_relNo := computableRel_eq
  computable_boundNo := Computable.const 0

/-- Witness criterion `(=, S, ≤, ⌊S/2⌋)` for `coRTIME` / `coR` (Table 1, line 426). -/
def coRpCriterion (α : Type*) [Fintype α] : WitnessCriterion where
  relYes := {p | p.1 = p.2}
  boundYes := alphabetSizePow α
  relNo := {p | p.1 ≤ p.2}
  boundNo n := alphabetSizePow α n / 2
  computableRel_relYes := computableRel_eq
  computable_boundYes := computable_alphabetSizePow α
  computableRel_relNo := computableRel_le
  computable_boundNo := (computable_div_const 2).comp (computable_alphabetSizePow α)

/-- Exact threshold characterization for `rpCriterion` and `coRpCriterion`. -/
theorem rpCriterion_thresholds_iff (α : Type*) [Fintype α] (c n : ℕ) :
    ((c, (rpCriterion α).boundYes n) ∈ (rpCriterion α).relYes ↔ alphabetSizePow α n ≤ 2 * c) ∧
    ((c, (coRpCriterion α).boundNo n) ∈ (coRpCriterion α).relNo ↔ 2 * c ≤ alphabetSizePow α n) := by
  simp only [rpCriterion, coRpCriterion, Set.mem_ofPred_eq]; constructor <;> omega

/-- Witness criterion `(=, 1, =, 0)` for `UTIME` / `U` (line 393 and Table 1, line 428). -/
def upCriterion : WitnessCriterion where
  relYes := {p | p.1 = p.2}
  boundYes _ := 1
  relNo := {p | p.1 = p.2}
  boundNo _ := 0
  computableRel_relYes := computableRel_eq
  computable_boundYes := Computable.const 1
  computableRel_relNo := computableRel_eq
  computable_boundNo := Computable.const 0

/-- Witness criterion `(=, S - 1, =, S)` for `coUTIME` / `coU` (Table 1, line 430). -/
def coUpCriterion (α : Type*) [Fintype α] : WitnessCriterion where
  relYes := {p | p.1 = p.2}
  boundYes n := alphabetSizePow α n - 1
  relNo := {p | p.1 = p.2}
  boundNo := alphabetSizePow α
  computableRel_relYes := computableRel_eq
  computable_boundYes := Primrec.pred.to_comp.comp (computable_alphabetSizePow α)
  computableRel_relNo := computableRel_eq
  computable_boundNo := computable_alphabetSizePow α

/-- Witness criterion `(≡₂, 1, ≡₂, 0)` for `⊕TIME` / `⊕` (Table 1, line 432). -/
def parityCriterion : WitnessCriterion where
  relYes := {p | p.1 % 2 = p.2 % 2}
  boundYes _ := 1
  relNo := {p | p.1 % 2 = p.2 % 2}
  boundNo _ := 0
  computableRel_relYes := computableRel_modEq 2
  computable_boundYes := Computable.const 1
  computableRel_relNo := computableRel_modEq 2
  computable_boundNo := Computable.const 0

/-- Witness criterion `(≡₂, 0, ≡₂, 1)` for `co⊕TIME` / `co⊕` (Table 1, line 434). -/
def coParityCriterion : WitnessCriterion where
  relYes := {p | p.1 % 2 = p.2 % 2}
  boundYes _ := 0
  relNo := {p | p.1 % 2 = p.2 % 2}
  boundNo _ := 1
  computableRel_relYes := computableRel_modEq 2
  computable_boundYes := Computable.const 0
  computableRel_relNo := computableRel_modEq 2
  computable_boundNo := Computable.const 1

/-- Witness criterion `(≢_k, 0, ≡_k, 0)` for `Mod_k TIME` / `Mod_k` (Table 1, line 436). -/
def modCriterion (k : ℕ) : WitnessCriterion where
  relYes := {p | p.1 % k ≠ p.2 % k}
  boundYes _ := 0
  relNo := {p | p.1 % k = p.2 % k}
  boundNo _ := 0
  computableRel_relYes := computableRel_not_modEq k
  computable_boundYes := Computable.const 0
  computableRel_relNo := computableRel_modEq k
  computable_boundNo := Computable.const 0

/-- Witness criterion `(≡_k, 0, ≢_k, 0)` for `coMod_k TIME` / `coMod_k` (Table 1, line 438). -/
def coModCriterion (k : ℕ) : WitnessCriterion where
  relYes := {p | p.1 % k = p.2 % k}
  boundYes _ := 0
  relNo := {p | p.1 % k ≠ p.2 % k}
  boundNo _ := 0
  computableRel_relYes := computableRel_modEq k
  computable_boundYes := Computable.const 0
  computableRel_relNo := computableRel_not_modEq k
  computable_boundNo := Computable.const 0

/-- Table 1 equivalence: `W_{existsCriterion}^f · 𝓛 = Σ_1^f · 𝓛`. -/
theorem witnessOp_existsCriterion_eq_sigmaOp_one
    {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) (𝓛 : Set (Set (List α))) :
    witnessOp P F existsCriterion 𝓛 = sigmaOp P F 1 𝓛 := by
  classical
  ext L
  have hne := stdSym0_ne_stdSym1 α
  constructor
  · rintro ⟨j, L', hL', hspec⟩
    refine ⟨fun _ ↦ j, L', hL', fun x ↦ ?_⟩
    rw [altQuant_true_succ]
    simp only [altQuant_zero, WordPairing.encodeTuple_one, Fin.cons_zero, charFun_eq_true_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hlen, hmem⟩ ↦ ?_⟩
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp ((hspec x).1 hx)
      exact ⟨y, (mem_witnessSet_iff.mp hy).1, (mem_witnessSet_iff.mp hy).2⟩
    · by_contra hx
      have h0 := Finset.card_eq_zero.mp ((hspec x).2 hx)
      have hy : y ∈ witnessSet P (F j) L' x := mem_witnessSet_iff.mpr ⟨hlen, hmem⟩
      simp [h0] at hy
  · rintro ⟨j, L', hL', hiff⟩
    refine ⟨j 0, L', hL', fun x ↦ ?_⟩
    have hx : x ∈ L ↔ ∃ y : List α, y.length = F (j 0) x.length ∧ P.pair x y ∈ L' := by
      simpa [altQuant_true_succ, WordPairing.encodeTuple_one, charFun_eq_true_iff] using hiff x
    refine ⟨fun hmem ↦ ?_, fun hnot ↦ ?_⟩
    · obtain ⟨y, hlen, hy⟩ := hx.mp hmem
      exact Finset.card_pos.mpr ⟨y, mem_witnessSet_iff.mpr ⟨hlen, hy⟩⟩
    · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_)
      obtain ⟨hlen, hpy⟩ := mem_witnessSet_iff.mp hy
      exact hnot (hx.mpr ⟨y, hlen, hpy⟩)

/-- Table 1 equivalence: `W_{existsCriterion} L_Φ^f(t) = Σ_1 L_Φ^f(t)`. -/
theorem witnessBlumClass_existsCriterion_eq_sigmaBlumClass_one
    {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (t : ℕ → ℕ) :
    witnessBlumClass P Φ F existsCriterion t = sigmaBlumClass P Φ F 1 t := by
  classical
  ext L
  constructor
  · rintro ⟨j, e, htot, hon, hoff, hspec⟩
    refine ⟨fun _ ↦ j, e, htot,
      hon.mono fun x hx y hy ↦ (P.encodeTuple_one x y).symm ▸ hx (y 0) (hy 0), hoff, fun x ↦ ?_⟩
    rw [altQuant_true_succ]
    simp only [altQuant_zero, WordPairing.encodeTuple_one, Fin.cons_zero]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hlen, hmem⟩ ↦ ?_⟩
    · obtain ⟨y, hy⟩ := Finset.card_pos.mp ((hspec x).1 hx)
      obtain ⟨hyl, hy1⟩ := Finset.mem_filter.mp hy
      exact ⟨y, mem_wordsFinset_iff.mp hyl, hy1⟩
    · by_contra hx
      have h0 : progWitnessCount P φ e (F j x.length) x = 0 := (hspec x).2 hx
      have hpos : 0 < progWitnessCount P φ e (F j x.length) x :=
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨mem_wordsFinset_iff.mpr hlen, hmem⟩⟩
      omega
  · rintro ⟨j, e, htot, hon, hoff, hiff⟩
    have hj : j = fun _ : Fin 1 ↦ j 0 := funext fun r ↦ congrArg j (Fin.eq_zero r)
    refine ⟨j 0, e, htot, ?_, hj ▸ hoff, fun x ↦ ?_⟩
    · refine hon.mono fun x hx w hw ↦ ?_
      simpa only [P.encodeTuple_one] using hx (fun _ ↦ w) fun r ↦ by rw [Fin.eq_zero r]; exact hw
    · have hx : x ∈ L ↔ ∃ y : List α, y.length = F (j 0) x.length ∧
          [stdSym1 α] ∈ φ.eval e (P.pair x y) := by
        simpa [altQuant_true_succ, WordPairing.encodeTuple_one] using hiff x
      refine ⟨fun hmem ↦ ?_, fun hnot ↦ ?_⟩
      · obtain ⟨y, hlen, hy⟩ := hx.mp hmem
        exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨mem_wordsFinset_iff.mpr hlen, hy⟩⟩
      · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_)
        obtain ⟨hlen, hpy⟩ := Finset.mem_filter.mp hy
        exact hnot (hx.mpr ⟨y, mem_wordsFinset_iff.mp hlen, hpy⟩)

/-- Table 1 equivalence: `W_{forallCriterion α}^f · 𝓛 = Π_1^f · 𝓛`. -/
theorem witnessOp_forallCriterion_eq_piOp_one
    {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) (F : ℕ → ℕ → ℕ) (𝓛 : Set (Set (List α))) :
    witnessOp P F (forallCriterion α) 𝓛 = piOp P F 1 𝓛 := by
  classical
  ext L
  have hne := stdSym0_ne_stdSym1 α
  have hcard_eq (j : ℕ) (L' : Set (List α)) (x : List α) :
      (witnessSet P (F j) L' x).card = alphabetSizePow α (F j x.length) ↔
        ∀ y : List α, y.length = F j x.length → P.pair x y ∈ L' := by
    rw [witnessSet, alphabetSizePow, ← card_wordsFinset, Finset.card_filter_eq_iff]
    simp [charFun_eq_true_iff]
  constructor
  · rintro ⟨j, L', hL', hspec⟩
    refine ⟨fun _ ↦ j, L', hL', fun x ↦ ?_⟩
    simp only [altQuant_false_succ, altQuant_zero, WordPairing.encodeTuple_one, Fin.cons_zero,
      charFun_eq_true_iff, ← hcard_eq j L' x]
    exact ⟨fun hx ↦ (hspec x).1 hx, fun hc ↦ by by_contra hx; exact ((hspec x).2 hx).ne hc⟩
  · rintro ⟨j, L', hL', hiff⟩
    refine ⟨j 0, L', hL', fun x ↦ ?_⟩
    have hx : x ∈ L ↔
      (witnessSet P (F (j 0)) L' x).card = alphabetSizePow α (F (j 0) x.length) := by
      rw [hcard_eq]
      simpa [altQuant_false_succ, WordPairing.encodeTuple_one, charFun_eq_true_iff] using hiff x
    exact ⟨hx.mp, fun hnot ↦ lt_of_le_of_ne (card_witnessSet_le P (F (j 0)) L' x) (mt hx.mpr hnot)⟩

/-- Table 1 equivalence: `W_{forallCriterion α} L_Φ^f(t) = Π_1 L_Φ^f(t)`. -/
theorem witnessBlumClass_forallCriterion_eq_piBlumClass_one
    {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (t : ℕ → ℕ) :
    witnessBlumClass P Φ F (forallCriterion α) t = piBlumClass P Φ F 1 t := by
  classical
  ext L
  have hcard_eq (e m : ℕ) (x : List α) :
      progWitnessCount P φ e m x = alphabetSizePow α m ↔
        ∀ y : List α, y.length = m → [stdSym1 α] ∈ φ.eval e (P.pair x y) := by
    rw [progWitnessCount, alphabetSizePow, ← card_wordsFinset, Finset.card_filter_eq_iff]
    simp
  constructor
  · rintro ⟨j, e, htot, hon, hoff, hspec⟩
    refine ⟨fun _ ↦ j, e, htot,
      hon.mono fun x hx y hy ↦ (P.encodeTuple_one x y).symm ▸ hx (y 0) (hy 0), hoff, fun x ↦ ?_⟩
    simp only [altQuant_false_succ, altQuant_zero, WordPairing.encodeTuple_one, Fin.cons_zero,
      ← hcard_eq e (F j x.length) x]
    exact ⟨fun hx ↦ (hspec x).1 hx, fun hc ↦ by by_contra hx; exact ((hspec x).2 hx).ne hc⟩
  · rintro ⟨j, e, htot, hon, hoff, hiff⟩
    have hj : j = fun _ : Fin 1 ↦ j 0 := funext fun r ↦ congrArg j (Fin.eq_zero r)
    refine ⟨j 0, e, htot, ?_, hj ▸ hoff, fun x ↦ ?_⟩
    · refine hon.mono fun x hx w hw ↦ ?_
      simpa only [P.encodeTuple_one] using hx (fun _ ↦ w) fun r ↦ by rw [Fin.eq_zero r]; exact hw
    · have hx : x ∈ L ↔
          progWitnessCount P φ e (F (j 0) x.length) x = alphabetSizePow α (F (j 0) x.length) := by
        rw [hcard_eq]
        simpa [altQuant_false_succ, WordPairing.encodeTuple_one] using hiff x
      have hle : progWitnessCount P φ e (F (j 0) x.length) x ≤
          alphabetSizePow α (F (j 0) x.length) :=
        (Finset.card_filter_le _ _).trans_eq (card_wordsFinset α _)
      exact ⟨hx.mp, fun hnot ↦ lt_of_le_of_ne hle (mt hx.mpr hnot)⟩

/-- Table 1 equivalence: modulus `2` reduces `Mod_k` and `coMod_k` to `⊕` and `co⊕`. -/
theorem witnessBlumClass_modCriterion_two
    {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (t : ℕ → ℕ) :
    witnessBlumClass P Φ F (modCriterion 2) t = witnessBlumClass P Φ F parityCriterion t ∧
    witnessBlumClass P Φ F (coModCriterion 2) t = witnessBlumClass P Φ F coParityCriterion t := by
  have hmod (c : ℕ) : (c % 2 ≠ 0 % 2) ↔ (c % 2 = 1 % 2) := by omega
  constructor <;> (ext L; simp only [witnessBlumClass, modCriterion, parityCriterion,
    coModCriterion, coParityCriterion, Set.mem_ofPred_eq, hmod])

/-! ### Section 5: Proofs of Lemmas 5.1, 5.2, 5.4, and 5.5 -/

/-- Second containment of Lemma 5.1 and Lemma 5.5 for any non-decreasing bound `t`:
`Σ_k L_Φ^f(t) ⊆ Σ_k^f · L_Φ(t)`. -/
theorem sigmaBlumClass_subset_sigmaOp_of_monotone
    {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (k : ℕ) {t : ℕ → ℕ} (ht : Monotone t) :
    sigmaBlumClass P Φ F k t ⊆ sigmaOp P F k (blumLangClass Φ t) := by
  rintro L ⟨j, e, htot, hon, hoff, hiff⟩
  let L' : Set (List α) := {z | [stdSym1 α] ∈ φ.eval e z}
  have hL' : L' ∈ blumLangClass Φ t :=
    Φ.mem_langClass_iff.mpr ⟨e, charFun_setOf_mem_of_total htot,
      cofinite_cost_of_onLocus_and_offLocus P Φ F j e ht hon hoff⟩
  refine ⟨j, L', hL', fun x ↦ (hiff x).trans (altQuant_congr fun y _ ↦ ?_)⟩
  exact (wordCharFun_eq_true_iff (L := L') (x := P.encodeTuple x y) (stdSym0_ne_stdSym1 α)).symm

/-- Complement (`Π_k`) second containment for any non-decreasing bound `t`:
`Π_k L_Φ^f(t) ⊆ Π_k^f · L_Φ(t)`. -/
theorem piBlumClass_subset_piOp_of_monotone
    {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (k : ℕ) {t : ℕ → ℕ} (ht : Monotone t) :
    piBlumClass P Φ F k t ⊆ piOp P F k (blumLangClass Φ t) := by
  rintro L ⟨j, e, htot, hon, hoff, hiff⟩
  let L' : Set (List α) := {z | [stdSym1 α] ∈ φ.eval e z}
  have hL' : L' ∈ blumLangClass Φ t :=
    Φ.mem_langClass_iff.mpr ⟨e, charFun_setOf_mem_of_total htot,
      cofinite_cost_of_onLocus_and_offLocus P Φ F j e ht hon hoff⟩
  refine ⟨j, L', hL', fun x ↦ (hiff x).trans (altQuant_congr fun y _ ↦ ?_)⟩
  exact (wordCharFun_eq_true_iff (L := L') (x := P.encodeTuple x y) (stdSym0_ne_stdSym1 α)).symm

/-- Witness-operator second containment of Lemma 5.1 and Lemma 5.5 for any non-decreasing bound `t`:
`W_ω L_Φ^f(t) ⊆ W_ω^f · L_Φ(t)`. -/
theorem witnessBlumClass_subset_witnessOp_of_monotone
    {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (ω : WitnessCriterion) {t : ℕ → ℕ} (ht : Monotone t) :
    witnessBlumClass P Φ F ω t ⊆ witnessOp P F ω (blumLangClass Φ t) := by
  rintro L ⟨j, e, htot, hon, hoff, hspec⟩
  let L' : Set (List α) := {z | [stdSym1 α] ∈ φ.eval e z}
  have hon' : ∀ᶠ x : List α in cofinite, ∀ y : Fin 1 → List α,
      (∀ r : Fin 1, (y r).length = F ((fun _ : Fin 1 ↦ j) r) x.length) →
        ∃ m ∈ Φ.cost e (P.encodeTuple x y), m ≤ t (P.encodeSingle x).length :=
    hon.mono fun x hx y hy ↦ (P.encodeTuple_one x y).symm ▸ hx (y 0) (hy 0)
  have hL' : L' ∈ blumLangClass Φ t :=
    Φ.mem_langClass_iff.mpr ⟨e, charFun_setOf_mem_of_total htot,
      cofinite_cost_of_onLocus_and_offLocus P Φ F (fun _ : Fin 1 ↦ j) e ht hon' hoff⟩
  refine ⟨j, L', hL', fun x ↦ ?_⟩
  rw [← progWitnessCount_eq_card_witnessSet P (F j) (charFun_setOf_mem_of_total htot) x]
  exact hspec x

/-- **Lemma 5.1 (sharp fixed-profile form)** (`\label{lem:subsetlem}`, lines 530--573): for every
acceptable collection `F`, Blum measure `Φ`, index `i : ℕ`, arity `k : ℕ`, witness-length profile
`j : Fin k → ℕ`, witness-length index `jw : ℕ`, and witness criterion `ω`, there exist indices
`g, h : ℕ` such that
(i) `Σ_k^{(F ∘ j)} · L_Φ(F i) ⊆ Σ_k L_Φ^f(F g) ⊆ Σ_k^f · L_Φ(F g)` and
(ii) `W_ω^{(F jw)} · L_Φ(F i) ⊆ W_ω L_Φ^f(F h) ⊆ W_ω^f · L_Φ(F h)`
(because the pairing-envelope closure index in Definition 2.1(e) depends on the chosen witness
lengths `f₁, …, f_k`; see `Counterexamples.lean` and `README.md` `## Formalization Notes`). -/
theorem subset_lemma_fixed {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    {F : ℕ → ℕ → ℕ} (hF : IsAcceptableCollection F)
    (i k : ℕ) (j : Fin k → ℕ) (jw : ℕ) (ω : WitnessCriterion) :
    ∃ g h : ℕ,
      (sigmaOpFixed P F j (blumLangClass Φ (F i)) ⊆ sigmaBlumClass P Φ F k (F g) ∧
        sigmaBlumClass P Φ F k (F g) ⊆ sigmaOp P F k (blumLangClass Φ (F g))) ∧
      (witnessOpFixed P F ω jw (blumLangClass Φ (F i)) ⊆ witnessBlumClass P Φ F ω (F h) ∧
        witnessBlumClass P Φ F ω (F h) ⊆ witnessOp P F ω (blumLangClass Φ (F h))) := by
  obtain ⟨Ck, hCk⟩ := P.exists_const_length_encodeTuple_le k
  obtain ⟨g, -, hgk, hfig⟩ := hF.eventually_comp_le i j Ck EventuallyLE.rfl i
  obtain ⟨C1, hC1⟩ := P.exists_const_length_encodeTuple_le 1
  obtain ⟨h, -, hh1, hfih⟩ := hF.eventually_comp_le i (fun _ : Fin 1 ↦ jw) C1 EventuallyLE.rfl i
  refine ⟨g, h, ⟨?_, sigmaBlumClass_subset_sigmaOp_of_monotone P Φ F k (hF.monotone g)⟩,
    ⟨?_, witnessBlumClass_subset_witnessOp_of_monotone P Φ F ω (hF.monotone h)⟩⟩
  · rintro L ⟨L', hL', hiff⟩
    obtain ⟨e, he, hcost⟩ := Φ.mem_langClass_iff.mp hL'
    have htot : IsTotalBoolProgram φ e := fun z ↦ by
      rcases wordCharFun_eq_or (stdSym0 α) (stdSym1 α) L' z with h0 | h1
      · exact Or.inl (h0 ▸ he z)
      · exact Or.inr (h1 ▸ he z)
    have hoff : ∀ᶠ z : List α in cofinite,
        ¬ IsValidTuple P F j z → ∃ m ∈ Φ.cost e z, m ≤ F g z.length := by
      filter_upwards [hcost, eventually_cofinite_of_eventually_atTop_length (α := α) hfig]
        with z ⟨m, hm, hle⟩ hfg _
      exact ⟨m, hm, hle.trans hfg⟩
    refine ⟨j, e, htot, cofinite_onLocus_of_envelope P Φ hF j hCk hgk hcost, hoff, fun x ↦ ?_⟩
    refine (hiff x).trans (altQuant_congr fun y _ ↦ ?_)
    exact ⟨fun h1 ↦ h1 ▸ he (P.encodeTuple x y), fun h1 ↦ Part.mem_unique (he _) h1⟩
  · rintro L ⟨L', hL', hspec⟩
    obtain ⟨e, he, hcost⟩ := Φ.mem_langClass_iff.mp hL'
    have htot : IsTotalBoolProgram φ e := fun z ↦ by
      rcases wordCharFun_eq_or (stdSym0 α) (stdSym1 α) L' z with h0 | h1
      · exact Or.inl (h0 ▸ he z)
      · exact Or.inr (h1 ▸ he z)
    have hon1 := cofinite_onLocus_of_envelope P Φ hF (fun _ : Fin 1 ↦ jw) hC1 hh1 hcost
    have hon : ∀ᶠ x : List α in cofinite, ∀ w : List α, w.length = F jw x.length →
        ∃ m ∈ Φ.cost e (P.pair x w), m ≤ F h (P.encodeSingle x).length :=
      hon1.mono fun x hx w hw ↦ by
        simpa only [P.encodeTuple_one] using hx (fun _ ↦ w) fun _ ↦ hw
    have hoff : ∀ᶠ z : List α in cofinite,
        ¬ IsValidTuple P F (fun _ : Fin 1 ↦ jw) z → ∃ m ∈ Φ.cost e z, m ≤ F h z.length := by
      filter_upwards [hcost, eventually_cofinite_of_eventually_atTop_length (α := α) hfih]
        with z ⟨m, hm, hle⟩ hfh _
      exact ⟨m, hm, hle.trans hfh⟩
    refine ⟨jw, e, htot, hon, hoff, fun x ↦ ?_⟩
    rw [progWitnessCount_eq_card_witnessSet P (F jw) he x]
    exact hspec x

/-- Complement (`Π_k`) counterpart of `subset_lemma_fixed`. -/
theorem pi_subset_lemma_fixed {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    {F : ℕ → ℕ → ℕ} (hF : IsAcceptableCollection F) (i k : ℕ) (j : Fin k → ℕ) :
    ∃ g : ℕ,
      piOpFixed P F j (blumLangClass Φ (F i)) ⊆ piBlumClass P Φ F k (F g) ∧
      piBlumClass P Φ F k (F g) ⊆ piOp P F k (blumLangClass Φ (F g)) := by
  obtain ⟨Ck, hCk⟩ := P.exists_const_length_encodeTuple_le k
  obtain ⟨g, -, hgk, hfig⟩ := hF.eventually_comp_le i j Ck EventuallyLE.rfl i
  refine ⟨g, ?_, piBlumClass_subset_piOp_of_monotone P Φ F k (hF.monotone g)⟩
  rintro L ⟨L', hL', hiff⟩
  obtain ⟨e, he, hcost⟩ := Φ.mem_langClass_iff.mp hL'
  have htot : IsTotalBoolProgram φ e := fun z ↦ by
    rcases wordCharFun_eq_or (stdSym0 α) (stdSym1 α) L' z with h0 | h1
    · exact Or.inl (h0 ▸ he z)
    · exact Or.inr (h1 ▸ he z)
  have hoff : ∀ᶠ z : List α in cofinite,
      ¬ IsValidTuple P F j z → ∃ m ∈ Φ.cost e z, m ≤ F g z.length := by
    filter_upwards [hcost, eventually_cofinite_of_eventually_atTop_length (α := α) hfig]
      with z ⟨m, hm, hle⟩ hfg _
    exact ⟨m, hm, hle.trans hfg⟩
  refine ⟨j, e, htot, cofinite_onLocus_of_envelope P Φ hF j hCk hgk hcost, hoff, fun x ↦ ?_⟩
  refine (hiff x).trans (altQuant_congr fun y _ ↦ ?_)
  exact ⟨fun h1 ↦ h1 ▸ he (P.encodeTuple x y), fun h1 ↦ Part.mem_unique (he _) h1⟩

/-- **Lemma 5.1 (per-language sandwich form)** (`\label{lem:subsetlem}`, lines 530--573): for every
`f_i ∈ F`, `k : ℕ`, and witness criterion `ω`, every `L ∈ Σ_k^f · L_Φ(f_i)` belongs to some
`Σ_k L_Φ^f(f_g) ⊆ Σ_k^f · L_Φ(f_g)`, and every `L ∈ W_ω^f · L_Φ(f_i)` belongs to some
`W_ω L_Φ^f(f_h) ⊆ W_ω^f · L_Φ(f_h)`, yielding the exact union identity of Eq. line 624. -/
theorem subset_lemma {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    {F : ℕ → ℕ → ℕ} (hF : IsAcceptableCollection F) (i k : ℕ) (ω : WitnessCriterion) :
    ((∀ L ∈ sigmaOp P F k (blumLangClass Φ (F i)),
        ∃ g : ℕ, L ∈ sigmaBlumClass P Φ F k (F g) ∧
          sigmaBlumClass P Φ F k (F g) ⊆ sigmaOp P F k (blumLangClass Φ (F g))) ∧
      ∀ g : ℕ, sigmaBlumClass P Φ F k (F g) ⊆ sigmaOp P F k (blumLangClass Φ (F g))) ∧
    ((∀ L ∈ witnessOp P F ω (blumLangClass Φ (F i)),
        ∃ h : ℕ, L ∈ witnessBlumClass P Φ F ω (F h) ∧
          witnessBlumClass P Φ F ω (F h) ⊆ witnessOp P F ω (blumLangClass Φ (F h))) ∧
      ∀ h : ℕ, witnessBlumClass P Φ F ω (F h) ⊆ witnessOp P F ω (blumLangClass Φ (F h))) := by
  refine ⟨⟨fun L ⟨j, L', hL', hiff⟩ ↦ ?_,
      fun g ↦ sigmaBlumClass_subset_sigmaOp_of_monotone P Φ F k (hF.monotone g)⟩,
    ⟨fun L ⟨jw, L', hL', hspec⟩ ↦ ?_,
      fun h ↦ witnessBlumClass_subset_witnessOp_of_monotone P Φ F ω (hF.monotone h)⟩⟩
  · obtain ⟨g, -, ⟨h1, h2⟩, -⟩ := subset_lemma_fixed P Φ hF i k j 0 ω
    exact ⟨g, h1 ⟨L', hL', hiff⟩, h2⟩
  · obtain ⟨-, h, -, ⟨h1, h2⟩⟩ := subset_lemma_fixed P Φ hF i 0 Fin.elim0 jw ω
    exact ⟨h, h1 ⟨L', hL', hspec⟩, h2⟩

/-- **Lemma 5.2** (`\label{lem:unionPass}`, lines 577--595): both `Σ_k^f` and `W_ω^f` commute with
countable unions over `f ∈ F`:
(i) `Σ_k^f · ⋃_j L_Φ(F j) = ⋃_j Σ_k^f · L_Φ(F j)`,
(ii) `W_ω^f · ⋃_j L_Φ(F j) = ⋃_j W_ω^f · L_Φ(F j)`. -/
theorem operator_iUnion_lemma {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (k : ℕ) (ω : WitnessCriterion) :
    (sigmaOp P F k (⋃ j : ℕ, blumLangClass Φ (F j)) =
      ⋃ j : ℕ, sigmaOp P F k (blumLangClass Φ (F j))) ∧
    (witnessOp P F ω (⋃ j : ℕ, blumLangClass Φ (F j)) =
      ⋃ j : ℕ, witnessOp P F ω (blumLangClass Φ (F j))) := by
  constructor
  · refine Set.Subset.antisymm ?_
      (Set.iUnion_subset fun j ↦ sigmaOp_mono P F k (Set.subset_iUnion_of_subset j le_rfl))
    rintro L ⟨js, L', hL', hiff⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hL'
    exact Set.mem_iUnion.mpr ⟨j, js, L', hj, hiff⟩
  · refine Set.Subset.antisymm ?_
      (Set.iUnion_subset fun j ↦ witnessOp_mono P F ω (Set.subset_iUnion_of_subset j le_rfl))
    rintro L ⟨jw, L', hL', hspec⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hL'
    exact Set.mem_iUnion.mpr ⟨j, jw, L', hj, hspec⟩

/-- Complement (`Π_k^f`) counterpart of Lemma 5.2. -/
theorem piOp_iUnion {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (k : ℕ) :
    piOp P F k (⋃ j : ℕ, blumLangClass Φ (F j)) =
      ⋃ j : ℕ, piOp P F k (blumLangClass Φ (F j)) := by
  refine Set.Subset.antisymm ?_
    (Set.iUnion_subset fun j ↦ piOp_mono P F k (Set.subset_iUnion_of_subset j le_rfl))
  rintro L ⟨js, L', hL', hiff⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hL'
  exact Set.mem_iUnion.mpr ⟨j, js, L', hj, hiff⟩

/-- **Lemma 5.4** (`\label{lem:mainlemone}`, lines 609--627): for any acceptable collection `F`,
finite collection `{Φ_i ∣ i ∈ [ℓ]}` of Blum measures, and bound `t` satisfying Proposition 5.3,
for all `i : Fin ℓ`, `k : ℕ`, and witness criteria `ω`:
(i) `L_{Φ_i}(t) = ⋃_j L_{Φ_i}(F j)`,
(ii) `Σ_k^f · L_{Φ_i}(t) = ⋃_j Σ_k L_{Φ_i}^f(F j)` (and likewise for `Π_k`),
(iii) `W_ω^f · L_{Φ_i}(t) = ⋃_j W_ω L_{Φ_i}^f(F j)`. -/
theorem main_lemma_one {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α] {ℓ : ℕ}
    (P : WordPairing α) {φs : Fin ℓ → AcceptableNumbering α}
    (Φs : (i : Fin ℓ) → WordBlumMeasure (φs i))
    {F : ℕ → ℕ → ℕ} (hF : IsAcceptableCollection F) {t : ℕ → ℕ}
    (ht_eq : ∀ i : Fin ℓ, blumLangClass (Φs i) t = ⋃ j : ℕ, blumLangClass (Φs i) (F j))
    (i : Fin ℓ) (k : ℕ) (ω : WitnessCriterion) :
    (blumLangClass (Φs i) t = ⋃ j : ℕ, blumLangClass (Φs i) (F j)) ∧
    (sigmaOp P F k (blumLangClass (Φs i) t) = ⋃ j : ℕ, sigmaBlumClass P (Φs i) F k (F j)) ∧
    (piOp P F k (blumLangClass (Φs i) t) = ⋃ j : ℕ, piBlumClass P (Φs i) F k (F j)) ∧
    (witnessOp P F ω (blumLangClass (Φs i) t) = ⋃ j : ℕ, witnessBlumClass P (Φs i) F ω (F j)) := by
  obtain ⟨hsig_u, hwit_u⟩ := operator_iUnion_lemma P (Φs i) F k ω
  refine ⟨ht_eq i, ?_, ?_, ?_⟩
  · rw [ht_eq i, hsig_u]
    refine Set.Subset.antisymm (Set.iUnion_subset fun j L hL ↦ ?_)
      (Set.iUnion_subset fun g ↦
        (sigmaBlumClass_subset_sigmaOp_of_monotone P (Φs i) F k (hF.monotone g)).trans
          (Set.subset_iUnion_of_subset g le_rfl))
    obtain ⟨g, hg, -⟩ := (subset_lemma P (Φs i) hF j k ω).1.1 L hL
    exact Set.mem_iUnion.mpr ⟨g, hg⟩
  · rw [ht_eq i, piOp_iUnion P (Φs i) F k]
    refine Set.Subset.antisymm (Set.iUnion_subset fun j L ⟨js, L', hL', hiff⟩ ↦ ?_)
      (Set.iUnion_subset fun g ↦
        (piBlumClass_subset_piOp_of_monotone P (Φs i) F k (hF.monotone g)).trans
          (Set.subset_iUnion_of_subset g le_rfl))
    obtain ⟨g, h1, -⟩ := pi_subset_lemma_fixed P (Φs i) hF j k js
    exact Set.mem_iUnion.mpr ⟨g, h1 ⟨L', hL', hiff⟩⟩
  · rw [ht_eq i, hwit_u]
    refine Set.Subset.antisymm (Set.iUnion_subset fun j L hL ↦ ?_)
      (Set.iUnion_subset fun h ↦
        (witnessBlumClass_subset_witnessOp_of_monotone P (Φs i) F ω (hF.monotone h)).trans
          (Set.subset_iUnion_of_subset h le_rfl))
    obtain ⟨h, hh, -⟩ := (subset_lemma P (Φs i) hF j k ω).2.1 L hL
    exact Set.mem_iUnion.mpr ⟨h, hh⟩

/-- **Lemma 5.5** (`\label{lem:mainlemtwo}`, lines 629--656): for any acceptable collection `F`,
finite collection `{Φ_i ∣ i ∈ [ℓ]}` of Blum measures, and non-decreasing bound `t` satisfying
Proposition 5.3, for all `i : Fin ℓ`, `k : ℕ`, and witness criteria `ω`:
(i) `L_{Φ_i}(t) = ⋃_j L_{Φ_i}(F j)`,
(ii) `Σ_k^f · L_{Φ_i}(t) = Σ_k L_{Φ_i}^f(t)` (and `Π_k^f · L_{Φ_i}(t) = Π_k L_{Φ_i}^f(t)`),
(iii) `W_ω^f · L_{Φ_i}(t) = W_ω L_{Φ_i}^f(t)`. -/
theorem main_lemma_two {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α] {ℓ : ℕ}
    (P : WordPairing α) {φs : Fin ℓ → AcceptableNumbering α}
    (Φs : (i : Fin ℓ) → WordBlumMeasure (φs i))
    {F : ℕ → ℕ → ℕ} (hF : IsAcceptableCollection F) {t : ℕ → ℕ}
    (ht_mono : Monotone t) (ht_dom : ∀ j : ℕ, F j ≤ᶠ[atTop] t)
    (ht_eq : ∀ i : Fin ℓ, blumLangClass (Φs i) t = ⋃ j : ℕ, blumLangClass (Φs i) (F j))
    (i : Fin ℓ) (k : ℕ) (ω : WitnessCriterion) :
    (blumLangClass (Φs i) t = ⋃ j : ℕ, blumLangClass (Φs i) (F j)) ∧
    (sigmaOp P F k (blumLangClass (Φs i) t) = sigmaBlumClass P (Φs i) F k t) ∧
    (piOp P F k (blumLangClass (Φs i) t) = piBlumClass P (Φs i) F k t) ∧
    (witnessOp P F ω (blumLangClass (Φs i) t) = witnessBlumClass P (Φs i) F ω t) := by
  obtain ⟨h1, hsig, hpi, hwit⟩ := main_lemma_one P Φs hF ht_eq i k ω
  refine ⟨h1, ?_, ?_, ?_⟩
  · refine Set.Subset.antisymm ?_
      (sigmaBlumClass_subset_sigmaOp_of_monotone P (Φs i) F k ht_mono)
    rw [hsig]
    exact Set.iUnion_subset fun j ↦ sigmaBlumClass_mono (ht_dom j)
  · refine Set.Subset.antisymm ?_
      (piBlumClass_subset_piOp_of_monotone P (Φs i) F k ht_mono)
    rw [hpi]
    exact Set.iUnion_subset fun j ↦ piBlumClass_mono (ht_dom j)
  · refine Set.Subset.antisymm ?_
      (witnessBlumClass_subset_witnessOp_of_monotone P (Φs i) F ω ht_mono)
    rw [hwit]
    exact Set.iUnion_subset fun j ↦ witnessBlumClass_mono (ht_dom j)

/-! ### Section 4: Theorem A (`\label{thm:uniontheorem}`, lines 487--495) -/

/-- **Theorem A** (`\label{thm:uniontheorem}`, lines 487--495): for any acceptable collection `F`
and any finite collection `{Φ_i ∣ i ∈ [ℓ]}` of Blum measures over a finite non-unary alphabet `α`,
there exists a total computable, non-decreasing function `t : ℕ → ℕ` such that for all `i : Fin ℓ`,
all `k : ℕ`, and all witness criteria `ω`:
(i) `L_{Φ_i}(t) = ⋃_j L_{Φ_i}(F j)`,
(ii) `Σ_k L_{Φ_i}^f(t) = ⋃_j Σ_k L_{Φ_i}^f(F j)` (and `Π_k L_{Φ_i}^f(t) = ⋃_j Π_k L_{Φ_i}^f(F j)`),
(iii) `W_ω L_{Φ_i}^f(t) = ⋃_j W_ω L_{Φ_i}^f(F j)`.
Derived directly from Proposition 5.3 and Lemmas 5.4 and 5.5 (line 658). -/
theorem main_union_theorem {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α] {ℓ : ℕ}
    (P : WordPairing α) {φs : Fin ℓ → AcceptableNumbering α}
    (Φs : (i : Fin ℓ) → WordBlumMeasure (φs i))
    {F : ℕ → ℕ → ℕ} (hF : IsAcceptableCollection F) :
    ∃ t : ℕ → ℕ,
      Computable t ∧
      Monotone t ∧
      (∀ j : ℕ, F j ≤ᶠ[atTop] t) ∧
      ∀ (i : Fin ℓ) (k : ℕ) (ω : WitnessCriterion),
        (blumLangClass (Φs i) t = ⋃ j : ℕ, blumLangClass (Φs i) (F j)) ∧
        (sigmaBlumClass P (Φs i) F k t = ⋃ j : ℕ, sigmaBlumClass P (Φs i) F k (F j)) ∧
        (piBlumClass P (Φs i) F k t = ⋃ j : ℕ, piBlumClass P (Φs i) F k (F j)) ∧
        (witnessBlumClass P (Φs i) F ω t = ⋃ j : ℕ, witnessBlumClass P (Φs i) F ω (F j)) := by
  obtain ⟨t, ht_comp, ht_mono, ht_dom, ht_eq⟩ := finite_blum_lang_union_theorem Φs hF
  refine ⟨t, ht_comp, ht_mono, ht_dom, fun i k ω ↦ ?_⟩
  obtain ⟨h1, hsig1, hpi1, hwit1⟩ := main_lemma_one P Φs hF ht_eq i k ω
  obtain ⟨-, hsig2, hpi2, hwit2⟩ := main_lemma_two P Φs hF ht_mono ht_dom ht_eq i k ω
  exact ⟨h1, hsig2.symm.trans hsig1, hpi2.symm.trans hpi1, hwit2.symm.trans hwit1⟩

end Papers.arxiv_2406_08600
