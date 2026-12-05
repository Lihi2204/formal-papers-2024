module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Aurojit Panda, Mooly Sagiv,
   Scott Shenker, "A Decidable Case of Query Determinacy: Project-Select Views",
   arXiv:2411.08874v1, https://arxiv.org/abs/2411.08874v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_08874.Determinacy
public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.Satisfiability

/-!
# First-Order Reduction and Quantifier-Free Negation (`arXiv:2411.08874`, Section 3)

This module formalizes the reduction from project-select view determinacy to first-order
validity (`main.tex`, Section 3, lines 239–255):

* Syntactic project-select views `PSViewSpec L`, project-select-join queries `PSJQuerySpec L`,
  and well-formed determinacy problem instances `PSDetProblem L` over an arbitrary first-order
  language `L : FirstOrder.Language`.
* Explicit construction of the first-order sentences `detSentenceFor inst i` (encoding $(\star)$)
  and `detSentence inst` ($\bigwedge_{i=1}^m (\star)_i$) in `L.Sentence`.
* Exact semantic equivalence in any `L`-structure `M` (`determinesInModel_iff_realize_detSentence`),
  across all models of any first-order theory `T : L.Theory`
  (`determinesInTheory_iff_models_detSentence`), and in any model of a complete theory `T`
  (`determinesInModel_iff_models_detSentence_of_isComplete`).
* Explicit construction of the negated existential matrix `negDetMatrix inst i` showing that when
  all selection predicates are quantifier-free (`BoundedFormula.IsQF`), `negDetMatrix inst i` is
  quantifier-free and determinacy reduces to unsatisfiability of quantifier-free formulas
  (`main.tex`, lines 253–254).

## Main definitions

* `Papers.«arxiv-2411.08874».PSViewSpec`, `PSJQuerySpec`, `PSDetSpec`, `PSDetProblem`
* `Papers.«arxiv-2411.08874».PSDetProblem.detSentenceFor`, `PSDetProblem.detSentence`
* `Papers.«arxiv-2411.08874».PSDetProblem.negDetMatrix`, `PSDetProblem.negDetSentence`

## Main results

* `Papers.«arxiv-2411.08874».PSDetProblem.determinesInModel_iff_realize_detSentence`
* `Papers.«arxiv-2411.08874».PSDetProblem.determinesInTheory_iff_models_detSentence`
* `Papers.«arxiv-2411.08874».PSDetProblem.determinesInModel_iff_models_detSentence_of_isComplete`
* `Papers.«arxiv-2411.08874».PSDetProblem.isQF_negDetMatrix`
* `Papers.«arxiv-2411.08874».PSDetProblem.not_realize_detSentenceFor_iff_realize_negDetSentence`
* `Papers.«arxiv-2411.08874».PSDetProblem.determinesInTheory_iff_forall_not_satisfiable_negDet`
-/

public section

namespace Papers.arxiv_2411_08874

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Column flattening and indexing for finite-arity schemas -/

/-- Starting column offset of relation `i` in the flattened tuple of `R₁ × ⋯ × Rₘ`. -/
@[expose]
def colOffset (arities : List ℕ) (i : ℕ) : ℕ :=
  (arities.take i).sum

/-- Sum decomposition splitting a list at index `i`:
`(l.take i).sum + l[i] + (l.drop (i + 1)).sum = l.sum`. -/
theorem sum_take_add_getElem_add_drop (l : List ℕ) (i : Fin l.length) :
    (l.take i.1).sum + l[i] + (l.drop (i.1 + 1)).sum = l.sum := by
  have hsplit : l.take i.1 ++ l[i.1] :: l.drop (i.1 + 1) = l := by
    have h1 := List.take_append_drop i.1 l
    have h2 : l.drop i.1 = l[i.1] :: l.drop (i.1 + 1) := List.drop_eq_getElem_cons i.2
    simpa only [h2] using h1
  have hsum := congrArg List.sum hsplit
  simp only [List.sum_append, List.sum_cons] at hsum
  rw [Nat.add_assoc]
  exact hsum

/-- Strict bound: `colOffset arities i + c < arities.sum` for any valid `(i, c)`. -/
theorem colOffset_add_lt_sum (arities : List ℕ) (i : Fin arities.length) (c : Fin arities[i]) :
    colOffset arities i.1 + c.1 < arities.sum := by
  have hsum := sum_take_add_getElem_add_drop arities i
  have hc : c.1 < arities[i] := c.2
  unfold colOffset
  omega

/-- Flattened column index of column `c` of relation `i`. -/
def colIndex (arities : List ℕ) (i : Fin arities.length) (c : Fin arities[i]) :
    Fin arities.sum :=
  ⟨colOffset arities i.1 + c.1, colOffset_add_lt_sum arities i c⟩

/-- The value of `colIndex` is `colOffset arities i + c`. -/
@[simp]
theorem colIndex_val (arities : List ℕ) (i : Fin arities.length) (c : Fin arities[i]) :
    (colIndex arities i c).1 = colOffset arities i.1 + c.1 := by rfl

/-- Monotonicity of `colOffset`: if `i < j`, relation `i`'s column block ends before relation
`j`'s column block begins. -/
theorem colOffset_add_arity_le {arities : List ℕ} {i j : Fin arities.length} (hij : i < j) :
    colOffset arities i.1 + arities[i] ≤ colOffset arities j.1 := by
  have htake : arities.take (i.1 + 1) = arities.take i.1 ++ [arities[i.1] ] := by
    have h := List.take_add_one (l := arities) (i := i.1)
    simpa only [List.getElem?_eq_getElem i.2, Option.toList_some] using h
  have hsum1 : (arities.take (i.1 + 1)).sum = colOffset arities i.1 + arities[i] := by
    rw [htake, List.sum_append, List.sum_singleton]
    rfl
  have hle : i.1 + 1 ≤ j.1 := hij
  have hprefix : arities.take (i.1 + 1) <+: arities.take j.1 := by
    have hmin : min (i.1 + 1) j.1 = i.1 + 1 := Nat.min_eq_left hle
    have heq : (arities.take j.1).take (i.1 + 1) = arities.take (i.1 + 1) := by
      rw [List.take_take, hmin]
    rw [← heq]
    exact List.take_prefix (i.1 + 1) (arities.take j.1)
  rw [← hsum1]
  obtain ⟨t, ht⟩ := hprefix
  unfold colOffset
  rw [← ht, List.sum_append]
  exact Nat.le_add_right _ _

/-- `colIndex` is injective on relation-qualified columns. -/
theorem colIndex_injective (arities : List ℕ) :
    Function.Injective (fun p : Σ i : Fin arities.length, Fin arities[i] ↦
      colIndex arities p.1 p.2) := by
  rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ h
  have hval : colOffset arities i₁.1 + c₁.1 = colOffset arities i₂.1 + c₂.1 :=
    congrArg Fin.val h
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have hle := colOffset_add_arity_le hlt
    have hc₁ := c₁.2
    omega
  · have hc : c₁ = c₂ := Fin.ext (by omega)
    subst hc
    rfl
  · have hle := colOffset_add_arity_le hgt
    have hc₂ := c₂.2
    omega

/-- Auxiliary decomposition of any index `< l.sum` into a relation index and column index. -/
private theorem exists_colIndex_aux :
    ∀ (l : List ℕ) (k : ℕ), k < l.sum →
      ∃ (i : Fin l.length) (c : Fin l[i]), colOffset l i.1 + c.1 = k
  | [], _, hk => by simp only [List.sum_nil, Nat.not_lt_zero] at hk
  | a :: as, k, hk => by
    by_cases hka : k < a
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨k, hka⟩, by simp [colOffset]⟩
    · have hk' : k - a < as.sum := by
        simp only [List.sum_cons] at hk
        omega
      obtain ⟨i, c, hic⟩ := exists_colIndex_aux as (k - a) hk'
      refine ⟨i.succ, c, ?_⟩
      simp only [colOffset, Fin.val_succ, List.take_succ_cons, List.sum_cons] at hic ⊢
      omega

/-- `colIndex` is surjective onto `Fin arities.sum`. -/
theorem colIndex_surjective (arities : List ℕ) :
    Function.Surjective (fun p : Σ i : Fin arities.length, Fin arities[i] ↦
      colIndex arities p.1 p.2) := by
  intro k
  obtain ⟨i, c, hic⟩ := exists_colIndex_aux arities k.1 k.2
  exact ⟨⟨i, c⟩, Fin.ext hic⟩

/-- Bijection between relation-qualified columns `(i, c)` and `Fin arities.sum`. -/
noncomputable def colEquiv (arities : List ℕ) :
    (Σ i : Fin arities.length, Fin arities[i]) ≃ Fin arities.sum :=
  Equiv.ofBijective _ ⟨colIndex_injective arities, colIndex_surjective arities⟩

/-- Applying `colEquiv` yields `colIndex`. -/
@[simp]
theorem colEquiv_apply (arities : List ℕ) (p : Σ i : Fin arities.length, Fin arities[i]) :
    colEquiv arities p = colIndex arities p.1 p.2 := by rfl

/-- Unflatten a vector `Fin arities.sum → D` into a `JoinedTuple`. -/
def unflattenTuple {D : Type w} (arities : List ℕ) (xs : Fin arities.sum → D) :
    JoinedTuple (fun i : Fin arities.length ↦ Fin arities[i]) D :=
  fun i c ↦ xs (colIndex arities i c)

/-- Applying `unflattenTuple` reads `xs` at `colIndex`. -/
@[simp]
theorem unflattenTuple_apply {D : Type w} (arities : List ℕ) (xs : Fin arities.sum → D)
    (i : Fin arities.length) (c : Fin arities[i]) :
    unflattenTuple arities xs i c = xs (colIndex arities i c) := by rfl

/-- Flatten a `JoinedTuple` into a vector `Fin arities.sum → D`. -/
noncomputable def flattenTuple {D : Type w} (arities : List ℕ)
    (t : JoinedTuple (fun i : Fin arities.length ↦ Fin arities[i]) D) :
    Fin arities.sum → D :=
  fun k ↦ t ((colEquiv arities).symm k).1 ((colEquiv arities).symm k).2

/-- Flattening then unflattening recovers the original joined tuple. -/
@[simp]
theorem unflattenTuple_flattenTuple {D : Type w} (arities : List ℕ)
    (t : JoinedTuple (fun i : Fin arities.length ↦ Fin arities[i]) D) :
    unflattenTuple arities (flattenTuple arities t) = t := by
  funext i c
  change t ((colEquiv arities).symm (colEquiv arities ⟨i, c⟩)).1
    ((colEquiv arities).symm (colEquiv arities ⟨i, c⟩)).2 = t i c
  rw [Equiv.symm_apply_apply]

/-- Unflattening then flattening recovers the original flat vector. -/
@[simp]
theorem flattenTuple_unflattenTuple {D : Type w} (arities : List ℕ) (xs : Fin arities.sum → D) :
    flattenTuple arities (unflattenTuple arities xs) = xs := by
  funext k
  change xs (colEquiv arities ((colEquiv arities).symm k)) = xs k
  rw [Equiv.apply_symm_apply]

/-- Variable remapping representing `t EXCEPT i ↦ t'_i` inside context `total + arities[i]`:
columns belonging to relation `i` are routed to the fresh block `total .. total + arities[i] - 1`,
while all other columns remain in `0 .. total - 1`. -/
@[expose]
def updateColIndex (arities : List ℕ) (i : Fin arities.length) (k : Fin arities.sum) :
    Fin (arities.sum + arities[i]) :=
  if h : colOffset arities i.1 ≤ k.1 ∧ k.1 < colOffset arities i.1 + arities[i] then
    Fin.natAdd arities.sum ⟨k.1 - colOffset arities i.1, by omega⟩
  else
    Fin.castAdd arities[i] k

/-- On relation `i`, `updateColIndex` routes column `c` to the replacement slot `total + c`. -/
@[simp]
theorem updateColIndex_colIndex_self (arities : List ℕ) (i : Fin arities.length)
    (c : Fin arities[i]) :
    updateColIndex arities i (colIndex arities i c) = Fin.natAdd arities.sum c := by
  have h : colOffset arities i.1 ≤ colOffset arities i.1 + c.1 ∧
      colOffset arities i.1 + c.1 < colOffset arities i.1 + arities[i] := ⟨Nat.le_add_right _ _, by
    have := c.2; omega⟩
  simp only [updateColIndex, colIndex_val, h, and_self, ↓reduceDIte]
  apply Fin.ext
  simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]

/-- On relation `r ≠ i`, `updateColIndex` leaves column `c` unchanged in the prefix block. -/
@[simp]
theorem updateColIndex_colIndex_ne (arities : List ℕ) {i r : Fin arities.length} (hri : r ≠ i)
    (c : Fin arities[r]) :
    updateColIndex arities i (colIndex arities r c) =
      Fin.castAdd arities[i] (colIndex arities r c) := by
  have hnot : ¬ (colOffset arities i.1 ≤ colOffset arities r.1 + c.1 ∧
      colOffset arities r.1 + c.1 < colOffset arities i.1 + arities[i]) := by
    intro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hri with hlt | hgt
    · have hle := colOffset_add_arity_le hlt
      have hc := c.2
      omega
    · have hle := colOffset_add_arity_le hgt
      omega
  simp only [updateColIndex, colIndex_val, hnot, ↓reduceDIte]

/-- Semantics of `updateColIndex`: reading `Fin.append xs ys` through `updateColIndex` equals
flattening `Function.update (unflattenTuple arities xs) i ys`. -/
theorem append_comp_updateColIndex {D : Type w} (arities : List ℕ) (i : Fin arities.length)
    (xs : Fin arities.sum → D) (ys : Fin arities[i] → D) :
    (Fin.append xs ys) ∘ updateColIndex arities i =
      flattenTuple arities (Function.update (unflattenTuple arities xs) i ys) := by
  funext k
  obtain ⟨⟨r, c⟩, rfl⟩ := (colEquiv arities).surjective k
  simp only [Function.comp_apply, colEquiv_apply]
  change Fin.append xs ys (updateColIndex arities i (colIndex arities r c)) =
    Function.update (unflattenTuple arities xs) i ys
      ((colEquiv arities).symm (colEquiv arities ⟨r, c⟩)).1
      ((colEquiv arities).symm (colEquiv arities ⟨r, c⟩)).2
  rw [Equiv.symm_apply_apply]
  by_cases hri : r = i
  · subst hri
    simp only [updateColIndex_colIndex_self, Fin.append_right, Function.update_self]
  · simp only [updateColIndex_colIndex_ne arities hri, Fin.append_left,
      Function.update_of_ne hri, unflattenTuple]

/-! ### Bounded free-variable predicates and capture-free relabeling -/

section Relabeling

variable {L : FirstOrder.Language.{u, v}}

/-- Predicate asserting that every free variable `k : ℕ` occurring in term `t` satisfies `k < n`. -/
@[expose]
def TermVarsLt (n : ℕ) {l : ℕ} : L.Term (ℕ ⊕ Fin l) → Prop
  | .var (.inl k) => k < n
  | .var (.inr _) => True
  | .func _ ts => ∀ i, TermVarsLt n (ts i)

/-- Predicate asserting that every free variable `k : ℕ` occurring in `φ` satisfies `k < n`. -/
@[expose]
def FormulaVarsLt (n : ℕ) : ∀ {l : ℕ}, L.BoundedFormula ℕ l → Prop
  | _, .falsum => True
  | _, .equal t₁ t₂ => TermVarsLt n t₁ ∧ TermVarsLt n t₂
  | _, .rel _ ts => ∀ i, TermVarsLt n (ts i)
  | _, .imp φ₁ φ₂ => FormulaVarsLt n φ₁ ∧ FormulaVarsLt n φ₂
  | _, .all φ => FormulaVarsLt n φ

/-- `TermVarsLt n t` holds iff every element of `t.varFinsetLeft` is `< n`. -/
theorem termVarsLt_iff_varFinsetLeft {n l : ℕ} (t : L.Term (ℕ ⊕ Fin l)) :
    TermVarsLt n t ↔ ∀ k ∈ t.varFinsetLeft, k < n := by
  induction t with
  | var v =>
    rcases v with k | j
    · simp [TermVarsLt, Term.varFinsetLeft]
    · simp [TermVarsLt, Term.varFinsetLeft]
  | func f ts ih =>
    simp only [TermVarsLt, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro h k ⟨i, hi⟩
      exact (ih i).1 (h i) k hi
    · intro h i
      exact (ih i).2 fun k hk ↦ h k ⟨i, hk⟩

/-- `FormulaVarsLt n φ` holds iff every free variable in `φ.freeVarFinset` is `< n`. -/
theorem formulaVarsLt_iff_freeVarFinset {n l : ℕ} (φ : L.BoundedFormula ℕ l) :
    FormulaVarsLt n φ ↔ ∀ k ∈ φ.freeVarFinset, k < n := by
  induction φ with
  | falsum => simp [FormulaVarsLt, BoundedFormula.freeVarFinset]
  | equal t₁ t₂ =>
    simp only [FormulaVarsLt, BoundedFormula.freeVarFinset, Finset.mem_union,
      termVarsLt_iff_varFinsetLeft]
    exact ⟨fun ⟨h1, h2⟩ k hk ↦ hk.elim (h1 k) (h2 k),
      fun h ↦ ⟨fun k hk ↦ h k (Or.inl hk), fun k hk ↦ h k (Or.inr hk)⟩⟩
  | rel R ts =>
    simp only [FormulaVarsLt, BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and, termVarsLt_iff_varFinsetLeft]
    exact ⟨fun h k ⟨i, hi⟩ ↦ h i k hi, fun h i k hk ↦ h k ⟨i, hk⟩⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [FormulaVarsLt, BoundedFormula.freeVarFinset, Finset.mem_union, ih₁, ih₂]
    exact ⟨fun ⟨h1, h2⟩ k hk ↦ hk.elim (h1 k) (h2 k),
      fun h ↦ ⟨fun k hk ↦ h k (Or.inl hk), fun k hk ↦ h k (Or.inr hk)⟩⟩
  | all φ ih =>
    simpa only [FormulaVarsLt, BoundedFormula.freeVarFinset] using ih

/-- Decidability of `TermVarsLt n t`. -/
instance instDecidableTermVarsLt (n : ℕ) {l : ℕ} (t : L.Term (ℕ ⊕ Fin l)) :
    Decidable (TermVarsLt n t) :=
  decidable_of_iff _ (termVarsLt_iff_varFinsetLeft t).symm

/-- Decidability of `FormulaVarsLt n φ`. -/
instance instDecidableFormulaVarsLt (n : ℕ) {l : ℕ} (φ : L.BoundedFormula ℕ l) :
    Decidable (FormulaVarsLt n φ) :=
  decidable_of_iff _ (formulaVarsLt_iff_freeVarFinset φ).symm

/-- Substitute free variables `< n` of a term `t` into the first `m` bound variables via `f`,
shifting existing bound variables `Fin l` by `+ m`. -/
@[expose]
def relabelTermToBound {n m l : ℕ} (f : Fin n → Fin m) :
    ∀ (t : L.Term (ℕ ⊕ Fin l)), TermVarsLt n t → L.Term (Empty ⊕ Fin (m + l))
  | .var (.inl k), hk => .var (.inr (Fin.castAdd l (f ⟨k, hk⟩)))
  | .var (.inr j), _ => .var (.inr (Fin.natAdd m j))
  | .func g ts, h => .func g (fun i ↦ relabelTermToBound f (ts i) (h i))

/-- Substitute free variables `< n` of a bounded formula `φ` into the first `m` bound variables
via `f`, shifting existing bound variables `Fin l` by `+ m`. -/
@[expose]
def relabelToBound {n m : ℕ} (f : Fin n → Fin m) :
    ∀ {l : ℕ} (φ : L.BoundedFormula ℕ l), FormulaVarsLt n φ → L.BoundedFormula Empty (m + l)
  | _, .falsum, _ => .falsum
  | _, .equal t₁ t₂, h =>
    .equal (relabelTermToBound f t₁ h.1) (relabelTermToBound f t₂ h.2)
  | _, .rel R ts, h =>
    .rel R (fun i ↦ relabelTermToBound f (ts i) (h i))
  | _, .imp φ₁ φ₂, h =>
    .imp (relabelToBound f φ₁ h.1) (relabelToBound f φ₂ h.2)
  | _, .all φ, h =>
    .all (relabelToBound f φ h)

/-- `relabelToBound` preserves quantifier-free formulas (`BoundedFormula.IsQF`). -/
theorem isQF_relabelToBound {n m l : ℕ} (f : Fin n → Fin m)
    {φ : L.BoundedFormula ℕ l} (h : FormulaVarsLt n φ) (hqf : φ.IsQF) :
    (relabelToBound f φ h).IsQF := by
  induction hqf with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic hat =>
    cases hat with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel R _).isQF
  | imp _ _ ih₁ ih₂ =>
    exact BoundedFormula.IsQF.imp (ih₁ h.1) (ih₂ h.2)

/-- Helper lemma: appending `xs` and `Fin.snoc ys a` equals `Fin.snoc (Fin.append xs ys) a`. -/
theorem fin_snoc_append {α : Type*} {m k : ℕ} (xs : Fin m → α) (ys : Fin k → α) (a : α) :
    Fin.snoc (Fin.append xs ys) a = Fin.append xs (Fin.snoc ys a) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · have hlast : Fin.last (m + k) = Fin.natAdd m (Fin.last k) := Fin.ext (by simp)
    rw [Fin.snoc_last]
    change a = Fin.append xs (Fin.snoc ys a) (Fin.last (m + k))
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · intro j
    rw [Fin.snoc_castSucc]
    refine Fin.addCases ?_ ?_ j
    · intro x
      have h1 : (Fin.castAdd k x).castSucc = Fin.castAdd (k + 1) x := Fin.ext rfl
      rw [Fin.append_left, h1, Fin.append_left]
    · intro y
      have h1 : (Fin.natAdd m y).castSucc = Fin.natAdd m y.castSucc := Fin.ext (by simp)
      rw [Fin.append_right, h1, Fin.append_right, Fin.snoc_castSucc]

/-- Term semantics of `relabelTermToBound`. -/
theorem realize_relabelTermToBound {M : Type w} [L.Structure M] {n m l : ℕ}
    (f : Fin n → Fin m) (t : L.Term (ℕ ⊕ Fin l)) (h : TermVarsLt n t)
    (xs : Fin m → M) (ys : Fin l → M) :
    (relabelTermToBound f t h).realize (Sum.elim Empty.elim (Fin.append xs ys)) =
      (relabelTermToBound id t h).realize (Sum.elim Empty.elim (Fin.append (xs ∘ f) ys)) := by
  induction t with
  | var v =>
    rcases v with k | j
    · simp only [relabelTermToBound, Term.realize_var, Sum.elim_inr, Fin.append_left, id_eq,
        Function.comp_apply]
    · simp only [relabelTermToBound, Term.realize_var, Sum.elim_inr, Fin.append_right]
  | func g ts ih =>
    simp only [relabelTermToBound, Term.realize_func]
    congr 1
    funext i
    exact ih i (h i)

/-- Formula semantics of `relabelToBound`: substituting `f` commutes with evaluating on `xs ∘ f`. -/
theorem realize_relabelToBound {M : Type w} [L.Structure M] {n m l : ℕ}
    (f : Fin n → Fin m) (φ : L.BoundedFormula ℕ l) (h : FormulaVarsLt n φ)
    (xs : Fin m → M) (ys : Fin l → M) :
    (relabelToBound f φ h).Realize Empty.elim (Fin.append xs ys) ↔
      (relabelToBound id φ h).Realize Empty.elim (Fin.append (xs ∘ f) ys) := by
  induction φ with
  | falsum => simp only [relabelToBound, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [relabelToBound, BoundedFormula.Realize,
      realize_relabelTermToBound f t₁ h.1 xs ys, realize_relabelTermToBound f t₂ h.2 xs ys]
  | rel R ts =>
    simp only [relabelToBound, BoundedFormula.Realize]
    have hfun : (fun i ↦ (relabelTermToBound f (ts i) (h i)).realize
        (Sum.elim Empty.elim (Fin.append xs ys))) =
        (fun i ↦ (relabelTermToBound id (ts i) (h i)).realize
        (Sum.elim Empty.elim (Fin.append (xs ∘ f) ys))) := by
      funext i
      exact realize_relabelTermToBound f (ts i) (h i) xs ys
    rw [hfun]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [relabelToBound, BoundedFormula.realize_imp, ih₁ h.1 ys, ih₂ h.2 ys]
  | all φ ih =>
    simp only [relabelToBound, BoundedFormula.realize_all]
    constructor
    · intro hall a
      rw [fin_snoc_append]
      exact (ih h (Fin.snoc ys a)).1 (by rw [← fin_snoc_append]; exact hall a)
    · intro hall a
      rw [fin_snoc_append]
      exact (ih h (Fin.snoc ys a)).2 (by rw [← fin_snoc_append]; exact hall a)

/-- Evaluate a formula `φ : L.Formula ℕ` with free variables `< n` on `t : Fin n → M`.
Works uniformly for any structure `M`, without requiring `[Nonempty M]`. -/
def realizeOnTuple {M : Type w} [L.Structure M] {n : ℕ}
    (φ : L.Formula ℕ) (h : FormulaVarsLt n φ) (t : Fin n → M) : Prop :=
  (relabelToBound id φ h).Realize Empty.elim t

/-- Evaluating `⊤` on any tuple always holds. -/
@[simp]
theorem realizeOnTuple_top {M : Type w} [L.Structure M] {n : ℕ}
    (h : FormulaVarsLt n (⊤ : L.Formula ℕ)) (t : Fin n → M) :
    realizeOnTuple (⊤ : L.Formula ℕ) h t := by
  rw [realizeOnTuple]
  exact BoundedFormula.realize_top.2 trivial

/-- Evaluating `relabelToBound f φ h` (for `φ : L.Formula ℕ`) on `xs : Fin m → M` is equivalent to
`realizeOnTuple φ h (xs ∘ f)`. -/
theorem realize_relabelToBound_formula {M : Type w} [L.Structure M] {n m : ℕ}
    (f : Fin n → Fin m) (φ : L.Formula ℕ) (h : FormulaVarsLt n φ) (xs : Fin m → M) :
    (relabelToBound f φ h).Realize Empty.elim xs ↔ realizeOnTuple φ h (xs ∘ f) := by
  have h1 : Fin.append xs (Fin.elim0 : Fin 0 → M) = xs := by
    funext i
    exact Fin.append_left xs Fin.elim0 i
  have h2 : Fin.append (xs ∘ f) (Fin.elim0 : Fin 0 → M) = xs ∘ f := by
    funext i
    exact Fin.append_left (xs ∘ f) Fin.elim0 i
  have hr := realize_relabelToBound f φ h xs (Fin.elim0 : Fin 0 → M)
  rw [h1, h2] at hr
  exact hr

/-- Term agreement between `relabelTermToBound id` and standard `Term.realize` whenever `v : ℕ → M`
extends `t : Fin n → M`. -/
private theorem realize_relabelTermToBound_id_eq {M : Type w} [L.Structure M] {n l : ℕ}
    (t : L.Term (ℕ ⊕ Fin l)) (h : TermVarsLt n t) (xs : Fin n → M) (ys : Fin l → M)
    (v : ℕ → M) (hv : ∀ k : Fin n, v k.1 = xs k) :
    (relabelTermToBound id t h).realize (Sum.elim Empty.elim (Fin.append xs ys)) =
      t.realize (Sum.elim v ys) := by
  induction t with
  | var w =>
    rcases w with k | j
    · simp only [relabelTermToBound, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
        Fin.append_left, id_eq]
      exact (hv ⟨k, h⟩).symm
    · simp only [relabelTermToBound, Term.realize_var, Sum.elim_inr, Fin.append_right]
  | func g ts ih =>
    simp only [relabelTermToBound, Term.realize_func]
    congr 1
    funext i
    exact ih i (h i)

/-- Formula agreement between `relabelToBound id` and standard `BoundedFormula.Realize` whenever
`v : ℕ → M` extends `xs : Fin n → M`. -/
private theorem realize_relabelToBound_id_iff {M : Type w} [L.Structure M] {n l : ℕ}
    (φ : L.BoundedFormula ℕ l) (h : FormulaVarsLt n φ) (xs : Fin n → M) (ys : Fin l → M)
    (v : ℕ → M) (hv : ∀ k : Fin n, v k.1 = xs k) :
    (relabelToBound id φ h).Realize Empty.elim (Fin.append xs ys) ↔ φ.Realize v ys := by
  induction φ with
  | falsum => simp only [relabelToBound, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [relabelToBound, BoundedFormula.Realize,
      realize_relabelTermToBound_id_eq t₁ h.1 xs ys v hv,
      realize_relabelTermToBound_id_eq t₂ h.2 xs ys v hv]
  | rel R ts =>
    simp only [relabelToBound, BoundedFormula.Realize]
    have hfun : (fun i ↦ (relabelTermToBound id (ts i) (h i)).realize
        (Sum.elim Empty.elim (Fin.append xs ys))) =
        (fun i ↦ (ts i).realize (Sum.elim v ys)) := by
      funext i
      exact realize_relabelTermToBound_id_eq (ts i) (h i) xs ys v hv
    rw [hfun]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [relabelToBound, BoundedFormula.realize_imp, ih₁ h.1 ys, ih₂ h.2 ys]
  | all φ ih =>
    simp only [relabelToBound, BoundedFormula.realize_all]
    constructor
    · intro hall a
      exact (ih h (Fin.snoc ys a)).1 (by rw [← fin_snoc_append]; exact hall a)
    · intro hall a
      rw [fin_snoc_append]
      exact (ih h (Fin.snoc ys a)).2 (hall a)

/-- Agreement with Mathlib's `Formula.Realize`: for any valuation `v : ℕ → M` extending
`t : Fin n → M`, `realizeOnTuple φ h t ↔ φ.Realize v`. -/
theorem realizeOnTuple_iff_realize {M : Type w} [L.Structure M] {n : ℕ}
    (φ : L.Formula ℕ) (h : FormulaVarsLt n φ) (t : Fin n → M)
    (v : ℕ → M) (hv : ∀ k : Fin n, v k.1 = t k) :
    realizeOnTuple φ h t ↔ φ.Realize v := by
  have ht : Fin.append t (Fin.elim0 : Fin 0 → M) = t := by
    funext i
    exact Fin.append_left t Fin.elim0 i
  have hr := realize_relabelToBound_id_iff φ h t (Fin.elim0 : Fin 0 → M) v hv
  rw [ht] at hr
  simpa only [realizeOnTuple, Formula.Realize, Subsingleton.elim (Fin.elim0 : Fin 0 → M) default]
    using hr

/-- Embed a `Fin n`-indexed `L`-formula into `L.Formula ℕ` via `Fin.val`. -/
def ofFinFormula {n : ℕ} (ψ : L.Formula (Fin n)) : L.Formula ℕ :=
  ψ.relabel Fin.val

/-- `FormulaVarsLt` is preserved under `BoundedFormula.castLE`. -/
private theorem formulaVarsLt_castLE {n l₁ l₂ : ℕ} {h : l₁ ≤ l₂}
    {φ : L.BoundedFormula ℕ l₁} (hφ : FormulaVarsLt n φ) :
    FormulaVarsLt n (φ.castLE h) := by
  have hterm : ∀ {a b : ℕ} (hab : a ≤ b) (t : L.Term (ℕ ⊕ Fin a)),
      TermVarsLt n t → TermVarsLt n (t.relabel (Sum.map id (Fin.castLE hab))) := by
    intro a b hab t ht
    induction t with
    | var v =>
      rcases v with k | j
      · exact ht
      · trivial
    | func g ts ih => intro i; exact ih i (ht i)
  induction φ generalizing l₂ with
  | falsum => trivial
  | equal t₁ t₂ => exact ⟨hterm h t₁ hφ.1, hterm h t₂ hφ.2⟩
  | rel R ts => intro i; exact hterm h (ts i) (hφ i)
  | imp φ₁ φ₂ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | all φ ih => exact ih hφ

/-- Every free variable of `ofFinFormula ψ` is strictly less than `n`. -/
theorem formulaVarsLt_ofFinFormula {n : ℕ} (ψ : L.Formula (Fin n)) :
    FormulaVarsLt n (ofFinFormula ψ) := by
  have hterm : ∀ {l : ℕ} (t : L.Term (Fin n ⊕ Fin l)),
      TermVarsLt n (t.relabel
        (BoundedFormula.relabelAux (fun i : Fin n ↦ (Sum.inl i.1 : ℕ ⊕ Fin 0)) l)) := by
    intro l t
    induction t with
    | var v =>
      rcases v with i | j
      · simpa only [Term.relabel, BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inl,
          Equiv.sumAssoc_apply_inl_inl, id_eq, TermVarsLt] using i.2
      · simp only [Term.relabel, BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inr,
          Equiv.sumAssoc_apply_inr, id_eq, TermVarsLt]
    | func g ts ih => exact ih
  have hbf : ∀ {l : ℕ} (φ : L.BoundedFormula (Fin n) l),
      FormulaVarsLt n
        (BoundedFormula.relabel (n := 0) (fun i : Fin n ↦ (Sum.inl i.1 : ℕ ⊕ Fin 0)) φ) := by
    intro l φ
    induction φ with
    | falsum => trivial
    | equal t₁ t₂ => exact ⟨hterm t₁, hterm t₂⟩
    | rel R ts => intro i; exact hterm (ts i)
    | imp φ₁ φ₂ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
    | all φ ih =>
      simpa only [BoundedFormula.relabel, BoundedFormula.mapTermRel, FormulaVarsLt] using
        formulaVarsLt_castLE ih
  exact hbf ψ

/-- `ofFinFormula` preserves `IsQF`. -/
theorem isQF_ofFinFormula {n : ℕ} {ψ : L.Formula (Fin n)} (h : ψ.IsQF) :
    (ofFinFormula ψ).IsQF :=
  h.relabel _

/-- Evaluating `ofFinFormula ψ` on `t : Fin n → M` agrees with `ψ.Realize t`. -/
theorem realizeOnTuple_ofFinFormula {M : Type w} [L.Structure M] [Nonempty M] {n : ℕ}
    (ψ : L.Formula (Fin n)) (t : Fin n → M) :
    realizeOnTuple (ofFinFormula ψ) (formulaVarsLt_ofFinFormula ψ) t ↔ ψ.Realize t := by
  let v : ℕ → M := fun k ↦ if hk : k < n then t ⟨k, hk⟩ else Classical.arbitrary M
  have hv : ∀ k : Fin n, v k.1 = t k := fun k ↦ by simp only [v, k.2, ↓reduceDIte, Fin.eta]
  rw [realizeOnTuple_iff_realize _ _ t v hv, ofFinFormula, Formula.realize_relabel]
  have hcomp : v ∘ Fin.val = t := funext hv
  rw [hcomp]

/-! ### Bounded universal quantification and finite Boolean combinations -/

/-- Universally quantify the last `k` bound variables of a formula in context `m + k`. -/
@[expose]
def allN {α : Type*} : ∀ (k : ℕ) {m : ℕ}, L.BoundedFormula α (m + k) → L.BoundedFormula α m
  | 0, _, φ => φ
  | k + 1, _, φ => allN k φ.all

/-- Semantics of `allN`: universal quantification over `Fin k → M` appended to `xs`. -/
theorem realize_allN {α : Type*} {M : Type w} [L.Structure M] :
    ∀ (k : ℕ) {m : ℕ} (φ : L.BoundedFormula α (m + k)) (v : α → M) (xs : Fin m → M),
      (allN k φ).Realize v xs ↔ ∀ ys : Fin k → M, φ.Realize v (Fin.append xs ys)
  | 0, _, φ, v, xs => by
    have happ : ∀ ys : Fin 0 → M, Fin.append xs ys = xs := fun ys ↦ by
      funext i; exact Fin.append_left xs ys i
    simp only [allN, happ, forall_const]
  | k + 1, m, φ, v, xs => by
    rw [allN, realize_allN k φ.all v xs]
    constructor
    · intro h ys
      have hsnoc := (BoundedFormula.realize_all.1 (h (Fin.init ys))) (ys (Fin.last k))
      rw [fin_snoc_append, Fin.snoc_init_self] at hsnoc
      exact hsnoc
    · intro h ys
      rw [BoundedFormula.realize_all]
      intro a
      rw [fin_snoc_append]
      exact h (Fin.snoc ys a)

/-- Finite conjunction of a list of bounded formulas. -/
@[expose]
def bigConj {α : Type*} {n : ℕ} (fs : List (L.BoundedFormula α n)) : L.BoundedFormula α n :=
  fs.foldr (· ⊓ ·) ⊤

/-- Finite disjunction of a list of bounded formulas. -/
@[expose]
def bigDisj {α : Type*} {n : ℕ} (fs : List (L.BoundedFormula α n)) : L.BoundedFormula α n :=
  fs.foldr (· ⊔ ·) ⊥

/-- Semantics of `bigConj`. -/
theorem realize_bigConj {α : Type*} {M : Type w} [L.Structure M] {n : ℕ}
    (fs : List (L.BoundedFormula α n)) (v : α → M) (xs : Fin n → M) :
    (bigConj fs).Realize v xs ↔ ∀ φ ∈ fs, φ.Realize v xs := by
  induction fs with
  | nil => simp only [bigConj, List.foldr_nil, BoundedFormula.realize_top, List.not_mem_nil,
      false_implies, implies_true]
  | cons φ fs ih =>
    rw [bigConj, List.foldr_cons, BoundedFormula.realize_inf]
    change φ.Realize v xs ∧ (bigConj fs).Realize v xs ↔ _
    rw [ih]
    simp only [List.mem_cons, forall_eq_or_imp]

/-- Semantics of `bigDisj`. -/
theorem realize_bigDisj {α : Type*} {M : Type w} [L.Structure M] {n : ℕ}
    (fs : List (L.BoundedFormula α n)) (v : α → M) (xs : Fin n → M) :
    (bigDisj fs).Realize v xs ↔ ∃ φ ∈ fs, φ.Realize v xs := by
  induction fs with
  | nil => simp only [bigDisj, List.foldr_nil, BoundedFormula.realize_bot, List.not_mem_nil,
      false_and, exists_false]
  | cons φ fs ih =>
    rw [bigDisj, List.foldr_cons, BoundedFormula.realize_sup]
    change φ.Realize v xs ∨ (bigDisj fs).Realize v xs ↔ _
    rw [ih]
    simp only [List.mem_cons, exists_eq_or_imp]

/-- `bigConj` preserves quantifier-free formulas. -/
theorem isQF_bigConj {α : Type*} {n : ℕ} {fs : List (L.BoundedFormula α n)}
    (h : ∀ φ ∈ fs, φ.IsQF) : (bigConj fs).IsQF := by
  induction fs with
  | nil => exact BoundedFormula.IsQF.top
  | cons φ fs ih =>
    exact BoundedFormula.IsQF.inf (h φ List.mem_cons_self)
      (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

/-- `bigDisj` preserves quantifier-free formulas. -/
theorem isQF_bigDisj {α : Type*} {n : ℕ} {fs : List (L.BoundedFormula α n)}
    (h : ∀ φ ∈ fs, φ.IsQF) : (bigDisj fs).IsQF := by
  induction fs with
  | nil => exact BoundedFormula.isQF_bot
  | cons φ fs ih =>
    exact BoundedFormula.IsQF.sup (h φ List.mem_cons_self)
      (ih fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ))

/-- Equality atom between two bound variables in context `Fin n`. -/
@[expose]
def boundVarEq {n : ℕ} (a b : Fin n) : L.BoundedFormula Empty n :=
  Term.bdEqual (Term.var (Sum.inr a)) (Term.var (Sum.inr b))

/-- Semantics of `boundVarEq`. -/
@[simp]
theorem realize_boundVarEq {M : Type w} [L.Structure M] {n : ℕ}
    (a b : Fin n) (xs : Fin n → M) :
    (boundVarEq (L := L) a b).Realize Empty.elim xs ↔ xs a = xs b := by
  simp only [boundVarEq, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]

/-- `boundVarEq` is quantifier-free. -/
theorem isQF_boundVarEq {n : ℕ} (a b : Fin n) : (boundVarEq (L := L) a b).IsQF :=
  (BoundedFormula.IsAtomic.equal _ _).isQF

end Relabeling

/-! ### Syntactic project-select views, PSJ queries, and well-formed problem instances -/

/-- A syntactic project-select view `V = π_U σ_θ Rᵢ` over a first-order language `L`:
`proj` lists the projected column indices of `Rᵢ`, and `pred` is a first-order `L`-formula
whose free variables index the columns of `Rᵢ`. -/
@[ext]
structure PSViewSpec (L : FirstOrder.Language.{u, v}) where
  /-- Projected column indices of relation `Rᵢ`. -/
  proj : List ℕ
  /-- Selection predicate `θ_{i,j}` as an `L`-formula with free variables in `ℕ`. -/
  pred : L.Formula ℕ

/-- A syntactic project-select-join query `Q = π_U σ_θ (R₁ × ⋯ × Rₘ)` over `L`:
`proj` lists the projected `(relationIndex, columnIndex)` pairs, and `pred` is an `L`-formula
whose free variables index the flattened columns `0, …, arities.sum - 1`. -/
@[ext]
structure PSJQuerySpec (L : FirstOrder.Language.{u, v}) where
  /-- Projected `(relationIndex, columnIndex)` pairs. -/
  proj : List (ℕ × ℕ)
  /-- Selection predicate `θ` as an `L`-formula with free variables in `ℕ`. -/
  pred : L.Formula ℕ

/-- Raw (unvalidated) specification of a project-select view / PSJ query determinacy problem over
a first-order language `L`. -/
@[ext]
structure PSDetSpec (L : FirstOrder.Language.{u, v}) where
  /-- Column arities `[a₁, …, aₘ]` of relations `R₁, …, Rₘ`. -/
  arities : List ℕ
  /-- For each relation `Rᵢ`, the list of project-select views `V_{i,1}, …, V_{i,nᵢ}`. -/
  views : List (List (PSViewSpec L))
  /-- The target project-select-join query `Q` without self-joins. -/
  query : PSJQuerySpec L

/-- Well-formedness predicate for a `PSDetSpec L`: view-list length matches `arities.length`,
all projected column indices are in bounds, and all formula free variables lie within the
corresponding relation or join arity. -/
def PSDetSpec.IsWellFormed {L : FirstOrder.Language.{u, v}} (s : PSDetSpec L) : Prop :=
  s.views.length = s.arities.length ∧
  (∀ (i : Fin s.arities.length) (hi : i.1 < s.views.length) (v : PSViewSpec L),
    v ∈ s.views[i.1]'hi →
      (∀ c ∈ v.proj, c < s.arities[i]) ∧ FormulaVarsLt s.arities[i] v.pred) ∧
  (∀ p ∈ s.query.proj, ∃ hi : p.1 < s.arities.length, p.2 < s.arities[p.1]) ∧
  FormulaVarsLt s.arities.sum s.query.pred

/-- Semantic characterization of `PSDetSpec.IsWellFormed`. -/
theorem PSDetSpec.isWellFormed_iff {L : FirstOrder.Language.{u, v}} (s : PSDetSpec L) :
    s.IsWellFormed ↔
      s.views.length = s.arities.length ∧
      (∀ (i : Fin s.arities.length) (hi : i.1 < s.views.length) (v : PSViewSpec L),
        v ∈ s.views[i.1]'hi →
          (∀ c ∈ v.proj, c < s.arities[i]) ∧ FormulaVarsLt s.arities[i] v.pred) ∧
      (∀ p ∈ s.query.proj, ∃ hi : p.1 < s.arities.length, p.2 < s.arities[p.1]) ∧
      FormulaVarsLt s.arities.sum s.query.pred := by rfl

/-- A well-formed syntactic instance of the project-select view / PSJ query determinacy problem
over a first-order language `L`. -/
@[ext]
structure PSDetProblem (L : FirstOrder.Language.{u, v}) extends PSDetSpec L where
  /-- Proof that column indices and formula free variables conform to `arities`. -/
  wf : toPSDetSpec.IsWellFormed

namespace PSDetProblem

variable {L : FirstOrder.Language.{u, v}}

/-- Number of relations `m` in the schema of `inst`. -/
@[expose]
def numRelations (inst : PSDetProblem L) : ℕ :=
  inst.arities.length

/-- Column arity of relation `i`. -/
@[expose]
def relArity (inst : PSDetProblem L) (i : Fin inst.arities.length) : ℕ :=
  inst.arities[i]

/-- List of views referencing relation `i`. -/
@[expose]
def viewsAt (inst : PSDetProblem L) (i : Fin inst.arities.length) : List (PSViewSpec L) :=
  inst.views[i.1]'(by have := inst.wf.1; omega)

/-- Number of views `nᵢ` referencing relation `i`. -/
@[expose]
def viewCount (inst : PSDetProblem L) (i : Fin inst.arities.length) : ℕ :=
  (inst.viewsAt i).length

/-- Projected column bound for any view on relation `i`. -/
theorem view_proj_lt (inst : PSDetProblem L) (i : Fin inst.arities.length)
    {v : PSViewSpec L} (hv : v ∈ inst.viewsAt i) {c : ℕ} (hc : c ∈ v.proj) :
    c < inst.arities[i] :=
  (inst.wf.2.1 i (by have := inst.wf.1; omega) v hv).1 c hc

/-- Free-variable bound for any view on relation `i`. -/
theorem view_pred_vars (inst : PSDetProblem L) (i : Fin inst.arities.length)
    {v : PSViewSpec L} (hv : v ∈ inst.viewsAt i) :
    FormulaVarsLt inst.arities[i] v.pred :=
  (inst.wf.2.1 i (by have := inst.wf.1; omega) v hv).2

/-- Projected column bound for the query `Q`. -/
theorem query_proj_lt (inst : PSDetProblem L) {p : ℕ × ℕ} (hp : p ∈ inst.query.proj) :
    ∃ hi : p.1 < inst.arities.length, p.2 < inst.arities[p.1] :=
  inst.wf.2.2.1 p hp

/-- Free-variable bound for the query predicate `θ`. -/
theorem query_pred_vars (inst : PSDetProblem L) :
    FormulaVarsLt inst.arities.sum inst.query.pred :=
  inst.wf.2.2.2

/-- Predicate asserting that every selection formula in `inst` (`θ` and all `θ_{i,j}`) is
quantifier-free (`BoundedFormula.IsQF`). -/
def IsQF (inst : PSDetProblem L) : Prop :=
  inst.query.pred.IsQF ∧
    ∀ (i : Fin inst.arities.length) (v : PSViewSpec L), v ∈ inst.viewsAt i → v.pred.IsQF

/-- Construct a `PSDetProblem L` directly from `Fin`-indexed selection formulas. -/
def ofFinFormulas {m : ℕ} (arities : Fin m → ℕ)
    (views : ∀ i : Fin m, List (List (Fin (arities i)) × L.Formula (Fin (arities i))))
    (queryProj : List (Σ i : Fin m, Fin (arities i)))
    (queryPred : L.Formula (Fin (List.ofFn arities).sum)) :
    PSDetProblem L where
  arities := List.ofFn arities
  views := List.ofFn fun i : Fin m ↦
    (views i).map fun vc ↦
      { proj := vc.1.map Fin.val, pred := ofFinFormula vc.2 }
  query :=
    { proj := queryProj.map fun p ↦ (p.1.1, p.2.1)
      pred := ofFinFormula queryPred }
  wf := by
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro i hi v hv
      simp only [List.getElem_ofFn, List.mem_map] at hv
      obtain ⟨⟨cols, ψ⟩, _, rfl⟩ := hv
      refine ⟨?_, ?_⟩
      · intro c hc
        simp only [List.mem_map] at hc
        obtain ⟨c', _, rfl⟩ := hc
        simpa only [Fin.getElem_fin, List.getElem_ofFn] using c'.2
      · simpa only [Fin.getElem_fin, List.getElem_ofFn] using formulaVarsLt_ofFinFormula ψ
    · intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨⟨r, c⟩, _, rfl⟩ := hp
      refine ⟨by simpa only [List.length_ofFn] using r.2, ?_⟩
      simpa only [List.getElem_ofFn] using c.2
    · exact formulaVarsLt_ofFinFormula queryPred

/-! ### Semantic interpretation in an `L`-structure `M` and over a theory `T` -/

/-- Interpret view `(i, j)` of `inst` semantically in an `L`-structure `M`. -/
def toView (inst : PSDetProblem L) (M : Type w) [L.Structure M]
    (i : Fin inst.arities.length) (j : Fin (inst.viewCount i)) :
    ProjectSelectView (fun r : Fin inst.arities.length ↦ Fin inst.arities[r]) M i where
  proj := { c : Fin inst.arities[i] | c.1 ∈ ((inst.viewsAt i)[j]).proj }
  pred := fun t ↦ realizeOnTuple ((inst.viewsAt i)[j]).pred
    (inst.view_pred_vars i (List.getElem_mem j.2)) t

/-- Interpret the target query `Q` of `inst` semantically in an `L`-structure `M`. -/
noncomputable def toQuery (inst : PSDetProblem L) (M : Type w) [L.Structure M] :
    PSJQuery (fun r : Fin inst.arities.length ↦ Fin inst.arities[r]) M where
  proj := { p : Σ r : Fin inst.arities.length, Fin inst.arities[r] |
    (p.1.1, p.2.1) ∈ inst.query.proj }
  pred := fun t ↦ realizeOnTuple inst.query.pred inst.query_pred_vars
    (flattenTuple inst.arities t)

/-- Query determinacy of `inst` in a fixed `L`-structure `M` under unrestricted set semantics. -/
def DeterminesInModel (inst : PSDetProblem L) (M : Type w) [L.Structure M] : Prop :=
  Determines (inst.toView M) (inst.toQuery M)

/-- Query determinacy of `inst` in a fixed `L`-structure `M` under finite set semantics. -/
def FiniteDeterminesInModel (inst : PSDetProblem L) (M : Type w) [L.Structure M] : Prop :=
  FiniteDetermines (inst.toView M) (inst.toQuery M)

/-- Query determinacy of `inst` across all models of a first-order theory `T : L.Theory`. -/
def DeterminesInTheory (inst : PSDetProblem L) (T : L.Theory) : Prop :=
  ∀ M : Theory.ModelType.{u, v, max u v} T, inst.DeterminesInModel M

/-- Finite query determinacy of `inst` across all models of a first-order theory `T : L.Theory`. -/
def FiniteDeterminesInTheory (inst : PSDetProblem L) (T : L.Theory) : Prop :=
  ∀ M : Theory.ModelType.{u, v, max u v} T, inst.FiniteDeterminesInModel M

/-- Semantic characterization of `DeterminesInModel`. -/
theorem determinesInModel_iff {M : Type w} [L.Structure M] (inst : PSDetProblem L) :
    inst.DeterminesInModel M ↔ Determines (inst.toView M) (inst.toQuery M) := by rfl

/-- Semantic characterization of `DeterminesInTheory`. -/
theorem determinesInTheory_iff (inst : PSDetProblem L) (T : L.Theory) :
    inst.DeterminesInTheory T ↔
      ∀ M : Theory.ModelType.{u, v, max u v} T, inst.DeterminesInModel M := by rfl

/-- Semantic characterization of `PSDetProblem.toView` projection set. -/
@[simp]
theorem toView_proj (inst : PSDetProblem L) (M : Type w) [L.Structure M]
    (i : Fin inst.arities.length) (j : Fin (inst.viewCount i)) :
    (inst.toView M i j).proj =
      { c : Fin inst.arities[i] | c.1 ∈ ((inst.viewsAt i)[j]).proj } := by rfl

/-- Semantic characterization of `PSDetProblem.toView` selection predicate. -/
@[simp]
theorem toView_pred (inst : PSDetProblem L) (M : Type w) [L.Structure M]
    (i : Fin inst.arities.length) (j : Fin (inst.viewCount i)) (t : Fin inst.arities[i] → M) :
    (inst.toView M i j).pred t =
      realizeOnTuple ((inst.viewsAt i)[j]).pred
        (inst.view_pred_vars i (List.getElem_mem j.2)) t := by rfl

/-- Semantic characterization of `PSDetProblem.toQuery` projection set. -/
@[simp]
theorem toQuery_proj (inst : PSDetProblem L) (M : Type w) [L.Structure M] :
    (inst.toQuery M).proj =
      { p : Σ r : Fin inst.arities.length, Fin inst.arities[r] |
        (p.1.1, p.2.1) ∈ inst.query.proj } := by rfl

/-- Semantic characterization of `PSDetProblem.toQuery` selection predicate. -/
@[simp]
theorem toQuery_pred (inst : PSDetProblem L) (M : Type w) [L.Structure M]
    (t : JoinedTuple (fun r : Fin inst.arities.length ↦ Fin inst.arities[r]) M) :
    (inst.toQuery M).pred t =
      realizeOnTuple inst.query.pred inst.query_pred_vars (flattenTuple inst.arities t) := by rfl

/-- Semantic characterization of `PSDetProblem.IsQF`. -/
theorem isQF_iff (inst : PSDetProblem L) :
    inst.IsQF ↔
      inst.query.pred.IsQF ∧
      ∀ (i : Fin inst.arities.length) (v : PSViewSpec L), v ∈ inst.viewsAt i → v.pred.IsQF := by
  rfl

/-! ### Syntactic construction of the first-order determinacy sentence `(⋆)` -/

/-- Syntactic sub-formula `Φ_{i,j}(tᵢ, tᵢ')` in bound context `total + arities[i]`. -/
@[expose]
def phiFormula (inst : PSDetProblem L) (i : Fin inst.arities.length)
    (v : PSViewSpec L) (hv : v ∈ inst.viewsAt i) :
    L.BoundedFormula Empty (inst.arities.sum + inst.arities[i]) :=
  relabelToBound (Fin.natAdd inst.arities.sum) v.pred (inst.view_pred_vars i hv) ⊓
    bigConj (v.proj.attach.map fun ⟨c, hc⟩ ↦
      let cf : Fin inst.arities[i] := ⟨c, inst.view_proj_lt i hv hc⟩
      boundVarEq (Fin.natAdd inst.arities.sum cf)
        (Fin.castAdd inst.arities[i] (colIndex inst.arities i cf)))

/-- Syntactic sub-formula `Ψ_{i,j}(t, tᵢ')` in bound context `total + arities[i]`. -/
@[expose]
def psiFormula (inst : PSDetProblem L) (i : Fin inst.arities.length) :
    L.BoundedFormula Empty (inst.arities.sum + inst.arities[i]) :=
  relabelToBound (updateColIndex inst.arities i) inst.query.pred inst.query_pred_vars ⊓
    bigConj (inst.query.proj.attach.map fun ⟨p, hp⟩ ↦
      let hlt := inst.query_proj_lt hp
      let k := colIndex inst.arities ⟨p.1, hlt.1⟩ ⟨p.2, hlt.2⟩
      boundVarEq (updateColIndex inst.arities i k) (Fin.castAdd inst.arities[i] k))

/-- Disjunct for view `v` inside `(⋆)` for relation `i`, in bound context `total`. -/
@[expose]
def viewBranch (inst : PSDetProblem L) (i : Fin inst.arities.length)
    (v : PSViewSpec L) (hv : v ∈ inst.viewsAt i) :
    L.BoundedFormula Empty inst.arities.sum :=
  relabelToBound (colIndex inst.arities i) v.pred (inst.view_pred_vars i hv) ⊓
    allN inst.arities[i] ((inst.phiFormula i v hv).imp (inst.psiFormula i))

/-- The first-order sentence encoding condition `(⋆)` (`\label{eqn:determine}`) for relation `i`. -/
@[expose]
def detSentenceFor (inst : PSDetProblem L) (i : Fin inst.arities.length) : L.Sentence :=
  ((relabelToBound id inst.query.pred inst.query_pred_vars).imp
    (bigDisj ((inst.viewsAt i).attach.map fun ⟨v, hv⟩ ↦ inst.viewBranch i v hv))).alls

/-- The combined first-order sentence `⋀_{i=1}^m (⋆)_i` characterizing determinacy of `inst`. -/
@[expose]
def detSentence (inst : PSDetProblem L) : L.Sentence :=
  bigConj ((List.finRange inst.arities.length).map (inst.detSentenceFor))

/-! ### Semantic correctness of `detSentenceFor` and `detSentence` -/

/-- `Sentence.Realize` agrees with `Formula.Realize` at `Empty.elim`. -/
theorem sentence_realize_iff_empty {M : Type w} [L.Structure M] (φ : L.Sentence) :
    M ⊨ φ ↔ Formula.Realize φ (Empty.elim : Empty → M) := by
  change Formula.Realize φ default ↔ Formula.Realize φ Empty.elim
  rw [Subsingleton.elim (default : Empty → M) Empty.elim]

/-- Semantics of `phiFormula`: it holds on `Fin.append xs ys` iff `phi` holds between `tᵢ` and
`ys`. -/
theorem realize_phiFormula {M : Type w} [L.Structure M] (inst : PSDetProblem L)
    (i : Fin inst.arities.length) (j : Fin (inst.viewCount i))
    (xs : Fin inst.arities.sum → M) (ys : Fin inst.arities[i] → M) :
    (inst.phiFormula i ((inst.viewsAt i)[j]) (List.getElem_mem j.2)).Realize
        Empty.elim (Fin.append xs ys) ↔
      phi (inst.toView M i j) (unflattenTuple inst.arities xs i) ys := by
  rw [phiFormula, BoundedFormula.realize_inf, realize_relabelToBound_formula, realize_bigConj,
    phi_iff]
  have hcomp : Fin.append xs ys ∘ Fin.natAdd inst.arities.sum = ys := by
    funext c; exact Fin.append_right xs ys c
  rw [hcomp]
  constructor
  · rintro ⟨hpred, hconj⟩
    refine ⟨hpred, fun c hc ↦ ?_⟩
    have hmem : boundVarEq (L := L) (Fin.natAdd inst.arities.sum c)
        (Fin.castAdd inst.arities[i] (colIndex inst.arities i c)) ∈
        (((inst.viewsAt i)[j]).proj.attach.map fun ⟨c', hc'⟩ ↦
          let cf : Fin inst.arities[i] :=
            ⟨c', inst.view_proj_lt i (List.getElem_mem j.2) hc'⟩
          boundVarEq (L := L) (Fin.natAdd inst.arities.sum cf)
            (Fin.castAdd inst.arities[i] (colIndex inst.arities i cf))) := by
      refine List.mem_map.2 ⟨⟨c.1, hc⟩, List.mem_attach _ _, ?_⟩
      rfl
    have heq := hconj _ hmem
    rw [realize_boundVarEq, Fin.append_right, Fin.append_left] at heq
    exact heq
  · rintro ⟨hpred, hproj⟩
    refine ⟨hpred, fun φ hφ ↦ ?_⟩
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := List.mem_map.1 hφ
    rw [realize_boundVarEq, Fin.append_right, Fin.append_left]
    exact hproj ⟨c, inst.view_proj_lt i (List.getElem_mem j.2) hc⟩ hc

/-- Semantics of `psiFormula`: it holds on `Fin.append xs ys` iff `psi` holds for `t` and `ys`. -/
theorem realize_psiFormula {M : Type w} [L.Structure M] (inst : PSDetProblem L)
    (i : Fin inst.arities.length)
    (xs : Fin inst.arities.sum → M) (ys : Fin inst.arities[i] → M) :
    (inst.psiFormula i).Realize Empty.elim (Fin.append xs ys) ↔
      psi (inst.toQuery M) i (unflattenTuple inst.arities xs) ys := by
  rw [psiFormula, BoundedFormula.realize_inf, realize_relabelToBound_formula, realize_bigConj,
    psi_iff, joinedSubtuple_eq_iff, append_comp_updateColIndex]
  constructor
  · rintro ⟨hpred, hconj⟩
    refine ⟨hpred, fun ⟨r, c⟩ hrc ↦ ?_⟩
    have hmem : boundVarEq (L := L)
        (updateColIndex inst.arities i (colIndex inst.arities r c))
        (Fin.castAdd inst.arities[i] (colIndex inst.arities r c)) ∈
        (inst.query.proj.attach.map fun ⟨p, hp⟩ ↦
          let hlt := inst.query_proj_lt hp
          let k := colIndex inst.arities ⟨p.1, hlt.1⟩ ⟨p.2, hlt.2⟩
          boundVarEq (L := L) (updateColIndex inst.arities i k)
            (Fin.castAdd inst.arities[i] k)) := by
      refine List.mem_map.2 ⟨⟨(r.1, c.1), hrc⟩, List.mem_attach _ _, ?_⟩
      rfl
    have heq := hconj _ hmem
    rw [realize_boundVarEq, Fin.append_left] at heq
    have hupd := congrFun (append_comp_updateColIndex inst.arities i xs ys)
      (colIndex inst.arities r c)
    simp only [Function.comp_apply] at hupd
    rw [hupd] at heq
    have hflat : flattenTuple inst.arities
        (Function.update (unflattenTuple inst.arities xs) i ys)
        (colIndex inst.arities r c) =
        Function.update (unflattenTuple inst.arities xs) i ys r c := by
      have := congrFun (congrFun (unflattenTuple_flattenTuple inst.arities
        (Function.update (unflattenTuple inst.arities xs) i ys)) r) c
      exact this
    rw [hflat] at heq
    exact heq
  · rintro ⟨hpred, hproj⟩
    refine ⟨hpred, fun φ hφ ↦ ?_⟩
    obtain ⟨⟨⟨r, c⟩, hrc⟩, _, rfl⟩ := List.mem_map.1 hφ
    rw [realize_boundVarEq, Fin.append_left]
    let rf : Fin inst.arities.length := ⟨r, (inst.query_proj_lt hrc).1⟩
    let cf : Fin inst.arities[rf] := ⟨c, (inst.query_proj_lt hrc).2⟩
    have hupd := congrFun (append_comp_updateColIndex inst.arities i xs ys)
      (colIndex inst.arities rf cf)
    simp only [Function.comp_apply] at hupd
    rw [hupd]
    have hflat : flattenTuple inst.arities
        (Function.update (unflattenTuple inst.arities xs) i ys)
        (colIndex inst.arities rf cf) =
        Function.update (unflattenTuple inst.arities xs) i ys rf cf := by
      exact congrFun (congrFun (unflattenTuple_flattenTuple inst.arities
        (Function.update (unflattenTuple inst.arities xs) i ys)) rf) cf
    rw [hflat]
    exact hproj ⟨rf, cf⟩ hrc

/-- Exact semantic equivalence for `detSentenceFor`: `M ⊨ detSentenceFor inst i` iff condition
`(⋆)` holds for relation `i` in `M`. -/
theorem realize_detSentenceFor_iff {M : Type w} [L.Structure M] (inst : PSDetProblem L)
    (i : Fin inst.arities.length) :
    M ⊨ inst.detSentenceFor i ↔ starCondition (inst.toView M) (inst.toQuery M) i := by
  rw [sentence_realize_iff_empty, detSentenceFor, BoundedFormula.realize_alls, starCondition_iff]
  constructor
  · intro hall t ht_pred
    have h1 := hall (flattenTuple inst.arities t)
    rw [BoundedFormula.realize_imp, realize_relabelToBound_formula, Function.comp_id] at h1
    have hdisj := h1 ht_pred
    rw [realize_bigDisj] at hdisj
    obtain ⟨_, hmem, hbranch⟩ := hdisj
    obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    let jf : Fin (inst.viewCount i) := ⟨j, hj⟩
    dsimp only [viewBranch] at hbranch
    rw [BoundedFormula.realize_inf, realize_relabelToBound_formula, realize_allN] at hbranch
    refine ⟨jf, ?_, ?_⟩
    · have hti : flattenTuple inst.arities t ∘ colIndex inst.arities i = t i := by
        funext c
        exact congrFun (congrFun (unflattenTuple_flattenTuple inst.arities t) i) c
      simpa only [hti, toView, Fin.getElem_fin] using hbranch.1
    · intro t' hphi
      have himp := hbranch.2 t'
      rw [BoundedFormula.realize_imp] at himp
      have hphi' : (inst.phiFormula i ((inst.viewsAt i)[jf]) (List.getElem_mem jf.2)).Realize
          Empty.elim (Fin.append (flattenTuple inst.arities t) t') := by
        rw [realize_phiFormula, unflattenTuple_flattenTuple]
        exact hphi
      have hpsi' := himp hphi'
      rw [realize_psiFormula, unflattenTuple_flattenTuple] at hpsi'
      exact hpsi'
  · intro hstar xs
    rw [BoundedFormula.realize_imp, realize_relabelToBound_formula, Function.comp_id,
      realize_bigDisj]
    intro hpred
    have hqpred : (inst.toQuery M).pred (unflattenTuple inst.arities xs) := by
      simpa only [toQuery, flattenTuple_unflattenTuple] using hpred
    obtain ⟨jf, hpred_j, hall_j⟩ := hstar (unflattenTuple inst.arities xs) hqpred
    refine ⟨inst.viewBranch i ((inst.viewsAt i)[jf]) (List.getElem_mem jf.2), ?_, ?_⟩
    · exact List.mem_map.2 ⟨⟨(inst.viewsAt i)[jf], List.getElem_mem jf.2⟩,
        List.mem_attach _ _, rfl⟩
    · rw [viewBranch, BoundedFormula.realize_inf, realize_relabelToBound_formula, realize_allN]
      refine ⟨hpred_j, fun ys ↦ ?_⟩
      rw [BoundedFormula.realize_imp, realize_phiFormula, realize_psiFormula]
      exact hall_j ys

/-- Exact semantic equivalence for `detSentence`: `M ⊨ detSentence inst` iff `inst` determines `Q`
in `M` (under unrestricted set semantics). -/
theorem determinesInModel_iff_realize_detSentence {M : Type w} [L.Structure M]
    (inst : PSDetProblem L) :
    inst.DeterminesInModel M ↔ M ⊨ inst.detSentence := by
  rw [DeterminesInModel, determines_iff_forall_star, sentence_realize_iff_empty, detSentence]
  have hbc := realize_bigConj (M := M)
    ((List.finRange inst.arities.length).map inst.detSentenceFor)
    (Empty.elim : Empty → M) (Fin.elim0 : Fin 0 → M)
  have hdef :
      Formula.Realize (bigConj ((List.finRange inst.arities.length).map inst.detSentenceFor))
        (Empty.elim : Empty → M) ↔
      ∀ φ ∈ (List.finRange inst.arities.length).map inst.detSentenceFor,
        Formula.Realize φ (Empty.elim : Empty → M) := by
    simpa only [Formula.Realize, Subsingleton.elim (Fin.elim0 : Fin 0 → M) default] using hbc
  rw [hdef]
  constructor
  · intro hstar φ hφ
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hφ
    exact (sentence_realize_iff_empty _).1 ((inst.realize_detSentenceFor_iff i).2 (hstar i))
  · intro hall i
    refine (inst.realize_detSentenceFor_iff i).1 ((sentence_realize_iff_empty _).2 ?_)
    exact hall _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)

/-- Finite determinacy in `M` also coincides with `M ⊨ detSentence inst`. -/
theorem finiteDeterminesInModel_iff_realize_detSentence {M : Type w} [L.Structure M]
    (inst : PSDetProblem L) :
    inst.FiniteDeterminesInModel M ↔ M ⊨ inst.detSentence :=
  (finiteDetermines_iff_determines _ _).trans inst.determinesInModel_iff_realize_detSentence

/-- **Theory-level reduction (Section 3)**: `inst` determines `Q` across all models of a
first-order theory `T` iff `detSentence inst` is valid in `T` (`T ⊨ᵇ inst.detSentence`). -/
theorem determinesInTheory_iff_models_detSentence (T : L.Theory) (inst : PSDetProblem L) :
    inst.DeterminesInTheory T ↔ T ⊨ᵇ inst.detSentence := by
  rw [DeterminesInTheory, Theory.models_sentence_iff]
  exact forall_congr' fun M ↦ inst.determinesInModel_iff_realize_detSentence

/-- Finite determinacy across all models of `T` also coincides with `T ⊨ᵇ inst.detSentence`. -/
theorem finiteDeterminesInTheory_iff_models_detSentence (T : L.Theory) (inst : PSDetProblem L) :
    inst.FiniteDeterminesInTheory T ↔ T ⊨ᵇ inst.detSentence := by
  rw [FiniteDeterminesInTheory, Theory.models_sentence_iff]
  exact forall_congr' fun M ↦ inst.finiteDeterminesInModel_iff_realize_detSentence

/-- Universe-polymorphic consequence: if `T ⊨ᵇ inst.detSentence`, then `inst` determines `Q` in
every nonempty model `M` of `T` at any universe level. -/
theorem determinesInModel_of_models_detSentence {T : L.Theory} {inst : PSDetProblem L}
    (h : T ⊨ᵇ inst.detSentence) (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M] :
    inst.DeterminesInModel M :=
  inst.determinesInModel_iff_realize_detSentence.2 (h.realize_sentence M)

/-- For any complete theory `T` and any nonempty model `M ⊨ T`, determinacy in `M` is equivalent
to validity of `detSentence inst` in `T`. -/
theorem determinesInModel_iff_models_detSentence_of_isComplete {T : L.Theory}
    (hT : T.IsComplete) (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M]
    (inst : PSDetProblem L) :
    inst.DeterminesInModel M ↔ T ⊨ᵇ inst.detSentence :=
  inst.determinesInModel_iff_realize_detSentence.trans (hT.realize_sentence_iff _ M)

/-- Constructive `Decidable` transfer for theory-level determinacy from a decision procedure for
validity in `T`. -/
def decidableDeterminesInTheory (T : L.Theory) (inst : PSDetProblem L)
    [Decidable (T ⊨ᵇ inst.detSentence)] :
    Decidable (inst.DeterminesInTheory T) :=
  decidable_of_iff (T ⊨ᵇ inst.detSentence) (inst.determinesInTheory_iff_models_detSentence T).symm

/-- Constructive `Decidable` transfer for fixed-model determinacy from a decision procedure for
truth of sentences in `M`. -/
def decidableDeterminesInModel (M : Type w) [L.Structure M] (inst : PSDetProblem L)
    [Decidable (M ⊨ inst.detSentence)] :
    Decidable (inst.DeterminesInModel M) :=
  decidable_of_iff (M ⊨ inst.detSentence) inst.determinesInModel_iff_realize_detSentence.symm

end PSDetProblem

end Papers.arxiv_2411_08874
