module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, Tsubasa Takagi, "Complete
   and Terminating Tableau Calculus for Undirected Graph", arXiv:2405.09162 (v3),
   https://arxiv.org/abs/2405.09162v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09162.Semantics
public import Mathlib.Logic.Relation

/-!
# Hybrid Logic Tableau Calculi `TAB` (`K(@)`) and `TAB_IB` (`IB(@)`): States and Rules

Formalization of branch items, branch states, closure, generating relation $\prec_\Theta$,
true quasi-subformula sets $T^\Theta(i)$, twins, quasi-urfathers, computable ancestor sets,
single-step expansion rules, and saturation predicates for $\mathbf{TAB}$ ($\mathbf{K(@)}$) and
$\mathbf{TAB}_{\mathbf{IB}}$ ($\mathbf{IB(@)}$).

## Main declarations

- `Papers.arxiv_2405_09162.BranchItem`, `Papers.arxiv_2405_09162.BranchState`: prefixed
  formulas $@_i \varphi$ (with accessibility marker `*`) and finite branch states.
- `Papers.arxiv_2405_09162.IsClosedState`, `Papers.arxiv_2405_09162.IsOpenState`,
  `Papers.arxiv_2405_09162.GenRel`, `Papers.arxiv_2405_09162.trueSet`,
  `Papers.arxiv_2405_09162.IsTwin`, `Papers.arxiv_2405_09162.IsQuasiUrfather`: branch closure,
  nominal generation $\prec_\Theta$, $T^\Theta(i)$, twins, and quasi-urfathers.
- `Papers.arxiv_2405_09162.CommonRuleStep`, `Papers.arxiv_2405_09162.KStep`,
  `Papers.arxiv_2405_09162.IBStep`, `Papers.arxiv_2405_09162.ActiveStep`: single-step rules of
  $\mathbf{TAB}$ and $\mathbf{TAB}_{\mathbf{IB}}$.
- `Papers.arxiv_2405_09162.IsSaturatedCommon`, `Papers.arxiv_2405_09162.IsSaturatedK`,
  `Papers.arxiv_2405_09162.IsSaturatedIB`: saturation predicates for branch states.

## Source correspondence

- `main.tex` (`\label{secsyntaxK}`, Definitions `deftableau`,
  `defclose`, `defrules`, Figure `figrules`): `BranchItem`, `BranchState`, `IsClosedState`,
  `CommonRuleStep`, `KStep`, `ActiveStep`.
- `main.tex` (`\label{subsecconstruct}`, Definition
  `deftableauIB`): `IBStep`.
- `main.tex` (`\label{subsecterm}`, Definitions `defT`, twins,
  `defgen`, `defqur`, and finiteness lemma on lines 463–465): `trueSet`, `trueSet_finite`,
  `IsTwin`, `GenRel`, `IsQuasiUrfather`.
- `main.tex` (`\label{subseccomp}`, Definition `defsat`):
  `IsSaturatedK`, `IsSaturatedIB`.

## Formalization notes

In `main.tex` (`\label{subsecconstruct}`, line 329),
$[\square_{\mathit{sym}}]$ is printed with premise $@_i \square \varphi$ (an abbreviation for
$@_i \neg \diamondsuit \neg \varphi$) and conclusion $@_j \varphi$, whereas the proof of Lemma
`lemmodelexistIB` (line 659) applies $[\square_{\mathit{sym}}]$ to general negated-diamond formulas
$@_i \neg \diamondsuit \psi$ to derive $@_j \neg \psi$. `IBStep` includes both `boxSymPos` (the
$\square \varphi$ form used directly in Figure 2) and `boxSym` (the general $\neg \diamondsuit \psi$
form required by Lemma `lemmodelexistIB` and completeness); see `Papers/arxiv_2405_09162/README.md`
(`## Formalization Notes`) for the counterexample to the restricted rule alone.
-/

@[expose] public section

namespace Papers.arxiv_2405_09162

universe u v

section BranchItemsAndStates

variable {P : Type u} {N : Type v}

/-- Computable list of all nominals occurring in a hybrid formula `φ`. -/
def formulaNominalsList : HybridFormula P N → List N
  | .var _ => []
  | .nom i => [i]
  | .neg φ => formulaNominalsList φ
  | .and φ ψ => formulaNominalsList φ ++ formulaNominalsList ψ
  | .dia φ => formulaNominalsList φ
  | .at i φ => i :: formulaNominalsList φ

@[simp, grind =]
theorem mem_formulaNominalsList_iff {i : N} {φ : HybridFormula P N} :
    i ∈ formulaNominalsList φ ↔ HybridFormula.OccursIn i φ := by
  induction φ with
  | var _ => simp [formulaNominalsList]
  | nom j => simp [formulaNominalsList]
  | neg ψ ih => simp [formulaNominalsList, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [formulaNominalsList, ih₁, ih₂]
  | dia ψ ih => simp [formulaNominalsList, ih]
  | «at» j ψ ih => simp [formulaNominalsList, ih]

/-- A prefixed formula item $@_i \varphi$ on a tableau branch, tagged with `isAcc = true` when
introduced as an accessibility formula `@_i ◇ j *` by $[\diamondsuit]$. -/
@[ext]
structure BranchItem (P : Type u) (N : Type v) where
  /-- Prefix nominal $i$ in $@_i \varphi$. -/
  nom : N
  /-- Body formula $\varphi$ in $@_i \varphi$. -/
  formula : HybridFormula P N
  /-- Accessibility-formula marker `*`. -/
  isAcc : Bool := false
  deriving DecidableEq

namespace BranchItem

/-- `item.occursIn k` holds when nominal `k` occurs either as the prefix or inside the body of
`item`. -/
def occursIn (k : N) (item : BranchItem P N) : Prop :=
  k = item.nom ∨ HybridFormula.OccursIn k item.formula

/-- Definitional expansion of `BranchItem.occursIn`. -/
lemma occursIn_def (k : N) (item : BranchItem P N) :
    item.occursIn k = (k = item.nom ∨ HybridFormula.OccursIn k item.formula) := rfl

@[simp, grind =]
theorem occursIn_iff {k : N} {item : BranchItem P N} :
    item.occursIn k ↔ k = item.nom ∨ HybridFormula.OccursIn k item.formula := Iff.rfl

/-- Computable list of nominals occurring in `item`. -/
def nominalsList (item : BranchItem P N) : List N :=
  item.nom :: formulaNominalsList item.formula

@[simp, grind =]
theorem mem_nominalsList_iff {k : N} {item : BranchItem P N} :
    k ∈ item.nominalsList ↔ item.occursIn k := by
  simp [nominalsList, occursIn_iff]

end BranchItem

/-- Finite state of a tableau branch starting from root formula `@_{rootNom} rootFormula`. -/
@[ext]
structure BranchState (P : Type u) (N : Type v) where
  /-- Root nominal $i_0$ of the tableau. -/
  rootNom : N
  /-- Root body formula $\varphi_0$ in $@_{i_0} \varphi_0$. -/
  rootFormula : HybridFormula P N
  /-- Prefixed formula items accumulated on the branch. -/
  items : List (BranchItem P N)
  /-- Nominals introduced on the branch in order of appearance. -/
  introList : List N
  deriving DecidableEq

namespace BranchState

/-- Initial single-item branch state for root formula `@_{i₀} φ₀`. -/
def root (i₀ : N) (φ₀ : HybridFormula P N) : BranchState P N where
  rootNom := i₀
  rootFormula := φ₀
  items := [⟨i₀, φ₀, false⟩]
  introList := i₀ :: formulaNominalsList φ₀

/-- Definitional expansion of `BranchState.root`. -/
lemma root_def (i₀ : N) (φ₀ : HybridFormula P N) :
    root i₀ φ₀ =
      { rootNom := i₀, rootFormula := φ₀, items := [⟨i₀, φ₀, false⟩],
        introList := i₀ :: formulaNominalsList φ₀ } := rfl

@[simp, grind =]
theorem root_rootNom (i₀ : N) (φ₀ : HybridFormula P N) : (root i₀ φ₀).rootNom = i₀ := rfl

@[simp, grind =]
theorem root_rootFormula (i₀ : N) (φ₀ : HybridFormula P N) : (root i₀ φ₀).rootFormula = φ₀ := rfl

@[simp, grind =]
theorem root_items (i₀ : N) (φ₀ : HybridFormula P N) :
    (root i₀ φ₀).items = [⟨i₀, φ₀, false⟩] := rfl

@[simp, grind =]
theorem root_introList (i₀ : N) (φ₀ : HybridFormula P N) :
    (root i₀ φ₀).introList = i₀ :: formulaNominalsList φ₀ := rfl

/-- Append new branch items and newly introduced nominals to a branch state. -/
def appendItems (s : BranchState P N) (newItems : List (BranchItem P N))
    (newNoms : List N := []) : BranchState P N where
  rootNom := s.rootNom
  rootFormula := s.rootFormula
  items := s.items ++ newItems
  introList := s.introList ++ newNoms

/-- Definitional expansion of `BranchState.appendItems`. -/
lemma appendItems_def (s : BranchState P N) (newItems : List (BranchItem P N))
    (newNoms : List N) :
    s.appendItems newItems newNoms =
      { rootNom := s.rootNom, rootFormula := s.rootFormula,
        items := s.items ++ newItems, introList := s.introList ++ newNoms } := rfl

@[simp, grind =]
theorem appendItems_rootNom (s : BranchState P N) (newItems : List (BranchItem P N))
    (newNoms : List N) : (s.appendItems newItems newNoms).rootNom = s.rootNom := rfl

@[simp, grind =]
theorem appendItems_rootFormula (s : BranchState P N) (newItems : List (BranchItem P N))
    (newNoms : List N) : (s.appendItems newItems newNoms).rootFormula = s.rootFormula := rfl

@[simp, grind =]
theorem appendItems_items (s : BranchState P N) (newItems : List (BranchItem P N))
    (newNoms : List N) : (s.appendItems newItems newNoms).items = s.items ++ newItems := rfl

@[simp, grind =]
theorem appendItems_introList (s : BranchState P N) (newItems : List (BranchItem P N))
    (newNoms : List N) :
    (s.appendItems newItems newNoms).introList = s.introList ++ newNoms := rfl

end BranchState

/-- A list of branch items is closed when it contains both $@_i \varphi$ and $@_i \neg \varphi$
for some nominal `i` and formula `φ`. -/
def IsClosedItems (items : List (BranchItem P N)) : Prop :=
  ∃ item₁ ∈ items, ∃ item₂ ∈ items, item₁.nom = item₂.nom ∧ item₂.formula = item₁.formula.neg

/-- Definitional expansion of `IsClosedItems`. -/
lemma isClosedItems_def (items : List (BranchItem P N)) :
    IsClosedItems items =
      (∃ item₁ ∈ items, ∃ item₂ ∈ items,
        item₁.nom = item₂.nom ∧ item₂.formula = item₁.formula.neg) := rfl

instance [DecidableEq P] [DecidableEq N] (items : List (BranchItem P N)) :
    Decidable (IsClosedItems items) := by
  refine decidable_of_iff
    (items.any (fun item₁ ↦ items.any (fun item₂ ↦
      decide (item₁.nom = item₂.nom ∧ item₂.formula = item₁.formula.neg))) = true) ?_
  simp only [List.any_eq_true, decide_eq_true_eq, IsClosedItems]

/-- Closure predicate for a `BranchState`. -/
def IsClosedState (s : BranchState P N) : Prop := IsClosedItems s.items

/-- Definitional expansion of `IsClosedState`. -/
lemma isClosedState_def (s : BranchState P N) : IsClosedState s = IsClosedItems s.items := rfl

@[simp, grind =]
theorem isClosedState_iff {s : BranchState P N} : IsClosedState s ↔ IsClosedItems s.items :=
  Iff.rfl

instance [DecidableEq P] [DecidableEq N] (s : BranchState P N) : Decidable (IsClosedState s) :=
  inferInstanceAs (Decidable (IsClosedItems s.items))

/-- A branch state is open when it is not closed. -/
def IsOpenState (s : BranchState P N) : Prop := ¬ IsClosedState s

/-- Definitional expansion of `IsOpenState`. -/
lemma isOpenState_def (s : BranchState P N) : IsOpenState s = ¬ IsClosedState s := rfl

@[simp, grind =]
theorem isOpenState_iff {s : BranchState P N} : IsOpenState s ↔ ¬ IsClosedState s := Iff.rfl

instance [DecidableEq P] [DecidableEq N] (s : BranchState P N) : Decidable (IsOpenState s) :=
  inferInstanceAs (Decidable (¬ IsClosedState s))

/-- Witnessing closure from two contradictory items at the same nominal `i`. -/
theorem isClosedState_of_mem {s : BranchState P N} {i : N} {φ : HybridFormula P N}
    {b₁ b₂ : Bool} (h₁ : ⟨i, φ, b₁⟩ ∈ s.items) (h₂ : ⟨i, φ.neg, b₂⟩ ∈ s.items) :
    IsClosedState s :=
  ⟨⟨i, φ, b₁⟩, h₁, ⟨i, φ.neg, b₂⟩, h₂, rfl, rfl⟩

/-- Generating relation $i \prec_\Theta j$ on a branch state: `@_i ◇ j *` is an accessibility
formula in `s.items`. -/
def GenRel (s : BranchState P N) (i j : N) : Prop :=
  ⟨i, .dia (.nom j), true⟩ ∈ s.items

/-- Definitional expansion of `GenRel`. -/
lemma genRel_def (s : BranchState P N) (i j : N) :
    GenRel s i j = (⟨i, .dia (.nom j), true⟩ ∈ s.items) := rfl

@[simp, grind =]
theorem genRel_iff {s : BranchState P N} {i j : N} :
    GenRel s i j ↔ ⟨i, .dia (.nom j), true⟩ ∈ s.items := Iff.rfl

instance [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i j : N) :
    Decidable (GenRel s i j) :=
  inferInstanceAs (Decidable (⟨i, .dia (.nom j), true⟩ ∈ s.items))

/-- True quasi-subformula set $T^\Theta(i)$ of nominal `i` on branch state `s`. -/
def trueSet (s : BranchState P N) (i : N) : Set (HybridFormula P N) :=
  {φ | (∃ b : Bool, ⟨i, φ, b⟩ ∈ s.items) ∧ HybridFormula.IsQuasiSubformula φ s.rootFormula}

/-- Definitional expansion of `trueSet`. -/
lemma trueSet_def (s : BranchState P N) (i : N) :
    trueSet s i =
      {φ | (∃ b : Bool, ⟨i, φ, b⟩ ∈ s.items) ∧ HybridFormula.IsQuasiSubformula φ s.rootFormula} :=
  rfl

@[simp, grind =]
theorem mem_trueSet_iff {s : BranchState P N} {i : N} {φ : HybridFormula P N} :
    φ ∈ trueSet s i ↔
      (∃ b : Bool, ⟨i, φ, b⟩ ∈ s.items) ∧ HybridFormula.IsQuasiSubformula φ s.rootFormula :=
  Iff.rfl

/-- Computable finite set realization of $T^\Theta(i)$ as a subset of
`s.rootFormula.quasiSubformulas`. -/
def trueFinset [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i : N) :
    Finset (HybridFormula P N) :=
  s.rootFormula.quasiSubformulas.filter (fun φ ↦ decide (∃ b : Bool, ⟨i, φ, b⟩ ∈ s.items))

@[simp, grind =]
theorem mem_trueFinset_iff [DecidableEq P] [DecidableEq N] {s : BranchState P N} {i : N}
    {φ : HybridFormula P N} :
    φ ∈ trueFinset s i ↔ φ ∈ trueSet s i := by
  simp only [trueFinset, Finset.mem_filter, HybridFormula.mem_quasiSubformulas_iff,
    decide_eq_true_eq, mem_trueSet_iff, and_comm]

/-- `trueFinset s i` is a subset of `s.rootFormula.quasiSubformulas`. -/
theorem trueFinset_subset_quasiSubformulas [DecidableEq P] [DecidableEq N]
    (s : BranchState P N) (i : N) :
    trueFinset s i ⊆ s.rootFormula.quasiSubformulas :=
  Finset.filter_subset _ _

/-- For every nominal `i`, the set $T^\Theta(i)$ is finite. -/
theorem trueSet_finite (s : BranchState P N) (i : N) : (trueSet s i).Finite := by
  classical
  refine (trueFinset s i).finite_toSet.subset fun φ hφ ↦ ?_
  simpa using hφ

/-- Two nominals `i` and `j` are *twins* on `s` when $T^\Theta(i) = T^\Theta(j)$. -/
def IsTwin (s : BranchState P N) (i j : N) : Prop :=
  trueSet s i = trueSet s j

/-- Definitional expansion of `IsTwin`. -/
lemma isTwin_def (s : BranchState P N) (i j : N) :
    IsTwin s i j = (trueSet s i = trueSet s j) := rfl

@[simp, grind =]
theorem isTwin_iff {s : BranchState P N} {i j : N} :
    IsTwin s i j ↔ trueSet s i = trueSet s j := Iff.rfl

theorem isTwin_refl (s : BranchState P N) (i : N) : IsTwin s i i := rfl

theorem isTwin_symm {s : BranchState P N} {i j : N} (h : IsTwin s i j) : IsTwin s j i := h.symm

theorem isTwin_trans {s : BranchState P N} {i j k : N} (h₁ : IsTwin s i j) (h₂ : IsTwin s j k) :
    IsTwin s i k := h₁.trans h₂

/-- Characterization of `IsTwin` via equality of finite sets `trueFinset`. -/
theorem isTwin_iff_trueFinset_eq [DecidableEq P] [DecidableEq N] {s : BranchState P N} {i j : N} :
    IsTwin s i j ↔ trueFinset s i = trueFinset s j := by
  simp only [IsTwin, Finset.ext_iff, Set.ext_iff, mem_trueFinset_iff]

instance [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i j : N) :
    Decidable (IsTwin s i j) :=
  decidable_of_iff (trueFinset s i = trueFinset s j) isTwin_iff_trueFinset_eq.symm

/-- A nominal `i` is a *quasi-urfather* on `s` if there are no distinct twins `j ≠ k` with
$j \prec_\Theta^* i$ and $k \prec_\Theta^* i$. -/
def IsQuasiUrfather (s : BranchState P N) (i : N) : Prop :=
  ∀ j k : N, j ≠ k →
    Relation.ReflTransGen (GenRel s) j i →
    Relation.ReflTransGen (GenRel s) k i →
    ¬ IsTwin s j k

/-- Definitional expansion of `IsQuasiUrfather`. -/
lemma isQuasiUrfather_def (s : BranchState P N) (i : N) :
    IsQuasiUrfather s i =
      (∀ j k : N, j ≠ k →
        Relation.ReflTransGen (GenRel s) j i →
        Relation.ReflTransGen (GenRel s) k i →
        ¬ IsTwin s j k) := rfl

/-- Any $\prec_\Theta^*$-ancestor of a quasi-urfather is itself a quasi-urfather. -/
theorem IsQuasiUrfather.of_reflTransGen {s : BranchState P N} {k i : N}
    (hki : Relation.ReflTransGen (GenRel s) k i) (hi : IsQuasiUrfather s i) :
    IsQuasiUrfather s k :=
  fun a b hab hak hbk ↦ hi a b hab (hak.trans hki) (hbk.trans hki)

/-- Single-step backward expansion of a finite nominal set along `GenRel s`. -/
def genStepPreds [DecidableEq P] [DecidableEq N] (s : BranchState P N) (acc : Finset N) :
    Finset N :=
  acc ∪ (s.items.map BranchItem.nom).toFinset.filter (fun j ↦ decide (∃ m ∈ acc, GenRel s j m))

/-- `n`-fold backward expansion of `genStepPreds s` starting from `{i}`. -/
def genAncestorsIter [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i : N) :
    ℕ → Finset N
  | 0 => {i}
  | n + 1 => genStepPreds s (genAncestorsIter s i n)

/-- Computable finite set of all $\prec_\Theta^*$-ancestors of `i` in `s`. -/
def genAncestors [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i : N) : Finset N :=
  genAncestorsIter s i (s.items.map BranchItem.nom).toFinset.card

private theorem subset_genStepPreds [DecidableEq P] [DecidableEq N] (s : BranchState P N)
    (acc : Finset N) : acc ⊆ genStepPreds s acc :=
  Finset.subset_union_left

private theorem genAncestorsIter_mono_succ [DecidableEq P] [DecidableEq N] (s : BranchState P N)
    (i : N) (n : ℕ) : genAncestorsIter s i n ⊆ genAncestorsIter s i (n + 1) :=
  subset_genStepPreds s _

private theorem genAncestorsIter_subset_univ [DecidableEq P] [DecidableEq N]
    (s : BranchState P N) (i : N) (n : ℕ) :
    genAncestorsIter s i n ⊆ insert i (s.items.map BranchItem.nom).toFinset := by
  induction n with
  | zero => simp [genAncestorsIter]
  | succ n ih =>
    exact Finset.union_subset ih ((Finset.filter_subset _ _).trans (Finset.subset_insert _ _))

private theorem genAncestors_closed [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i : N) :
    genStepPreds s (genAncestors s i) = genAncestors s i := by
  let U := insert i (s.items.map BranchItem.nom).toFinset
  let N_card := (s.items.map BranchItem.nom).toFinset.card
  have hcard_U : U.card ≤ N_card + 1 := Finset.card_insert_le _ _
  by_contra hne
  have hstrict : ∀ k ≤ N_card, k + 1 ≤ (genAncestorsIter s i k).card := by
    intro k hk
    induction k with
    | zero => simp [genAncestorsIter]
    | succ k ih =>
      have hk_lt : k ≤ N_card := Nat.le_of_succ_le hk
      by_cases heq : genAncestorsIter s i k = genAncestorsIter s i (k + 1)
      · exfalso
        have hfix : ∀ m, k ≤ m → genAncestorsIter s i m = genAncestorsIter s i k := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => rfl
          | succ m _ ihm =>
            calc
              genAncestorsIter s i (m + 1) = genStepPreds s (genAncestorsIter s i m) := rfl
              _ = genStepPreds s (genAncestorsIter s i k) := by rw [ihm]
              _ = genAncestorsIter s i (k + 1) := rfl
              _ = genAncestorsIter s i k := heq.symm
        have hN := hfix N_card hk_lt
        have hN1 := hfix (N_card + 1) (Nat.le_succ_of_le hk_lt)
        apply hne
        change genAncestorsIter s i (N_card + 1) = genAncestorsIter s i N_card
        rw [hN1, hN]
      · have hssub : genAncestorsIter s i k ⊂ genAncestorsIter s i (k + 1) :=
          ssubset_of_subset_of_ne (genAncestorsIter_mono_succ s i k) heq
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk_lt) (Finset.card_lt_card hssub))
  have h1 : N_card + 1 ≤ (genAncestors s i).card := hstrict N_card le_rfl
  have h2 : genAncestors s i ≠ genAncestorsIter s i (N_card + 1) := fun h ↦ hne h.symm
  have h3 : (genAncestors s i).card < (genAncestorsIter s i (N_card + 1)).card :=
    Finset.card_lt_card (ssubset_of_subset_of_ne (genAncestorsIter_mono_succ s i N_card) h2)
  have h4 : (genAncestorsIter s i (N_card + 1)).card ≤ U.card :=
    Finset.card_le_card (genAncestorsIter_subset_univ s i (N_card + 1))
  omega

/-- Membership in `genAncestors s i` characterizes $\prec_\Theta^*$-ancestors of `i`. -/
@[simp, grind =]
theorem mem_genAncestors_iff [DecidableEq P] [DecidableEq N] {s : BranchState P N} {j i : N} :
    j ∈ genAncestors s i ↔ Relation.ReflTransGen (GenRel s) j i := by
  constructor
  · have hsound : ∀ n, ∀ x ∈ genAncestorsIter s i n, Relation.ReflTransGen (GenRel s) x i := by
      intro n
      induction n with
      | zero =>
        intro x hx
        rw [genAncestorsIter, Finset.mem_singleton] at hx
        subst hx
        exact Relation.ReflTransGen.refl
      | succ n ih =>
        intro x hx
        simp only [genAncestorsIter, genStepPreds, Finset.mem_union, Finset.mem_filter,
          List.mem_toFinset, List.mem_map, decide_eq_true_eq] at hx
        rcases hx with hx | ⟨_, ⟨m, hm, hxm⟩⟩
        · exact ih x hx
        · exact Relation.ReflTransGen.head hxm (ih m hm)
    exact fun hj ↦ hsound _ j hj
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have hmem : ∀ n, i ∈ genAncestorsIter s i n := by
        intro n
        induction n with
        | zero => simp [genAncestorsIter]
        | succ n ih => exact genAncestorsIter_mono_succ s i n ih
      exact hmem _
    | @head a b hab _ ih =>
      rw [← genAncestors_closed s i]
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, decide_eq_true ⟨b, ih, hab⟩⟩)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨⟨a, .dia (.nom b), true⟩, hab, rfl⟩)

/-- Computable decidability of `IsQuasiUrfather s i`. -/
instance [DecidableEq P] [DecidableEq N] (s : BranchState P N) (i : N) :
    Decidable (IsQuasiUrfather s i) := by
  refine decidable_of_iff
    (∀ j ∈ genAncestors s i, ∀ k ∈ genAncestors s i, j ≠ k → ¬ IsTwin s j k) ?_
  simp only [IsQuasiUrfather, mem_genAncestors_iff]
  exact ⟨fun h j k hne hj hk ↦ h j hj k hk hne, fun h j hj k hk hne ↦ h j k hne hj hk⟩

end BranchItemsAndStates

section TableauRulesAndSaturation

variable {P : Type u} {N : Type v}

/-- Rules shared by both $\mathbf{TAB}$ and $\mathbf{TAB}_{\mathbf{IB}}$:
$[\neg\neg]$, $[\land]$, $[\neg\land]$, $[\neg\diamondsuit]$, $[@]$, $[\neg @]$, and
$[\mathit{Id}]$. -/
inductive CommonRuleStep (s : BranchState P N) : List (BranchState P N) → Prop
  | negNeg {i : N} {φ : HybridFormula P N} {b : Bool} :
      ⟨i, φ.neg.neg, b⟩ ∈ s.items →
      CommonRuleStep s [s.appendItems [⟨i, φ, false⟩]]
  | andRule {i : N} {φ ψ : HybridFormula P N} {b : Bool} :
      ⟨i, φ.and ψ, b⟩ ∈ s.items →
      CommonRuleStep s [s.appendItems [⟨i, φ, false⟩, ⟨i, ψ, false⟩]]
  | negAnd {i : N} {φ ψ : HybridFormula P N} {b : Bool} :
      ⟨i, (φ.and ψ).neg, b⟩ ∈ s.items →
      CommonRuleStep s [s.appendItems [⟨i, φ.neg, false⟩], s.appendItems [⟨i, ψ.neg, false⟩]]
  | negDia {i j : N} {φ : HybridFormula P N} {b₁ b₂ : Bool} :
      ⟨i, φ.dia.neg, b₁⟩ ∈ s.items →
      ⟨i, .dia (.nom j), b₂⟩ ∈ s.items →
      CommonRuleStep s [s.appendItems [⟨j, φ.neg, false⟩]]
  | atRule {i j : N} {φ : HybridFormula P N} {b : Bool} :
      ⟨i, HybridFormula.at j φ, b⟩ ∈ s.items →
      CommonRuleStep s [s.appendItems [⟨j, φ, false⟩]]
  | negAt {i j : N} {φ : HybridFormula P N} {b : Bool} :
      ⟨i, (HybridFormula.at j φ).neg, b⟩ ∈ s.items →
      CommonRuleStep s [s.appendItems [⟨j, φ.neg, false⟩]]
  | idRule {i j : N} {φ : HybridFormula P N} {b₂ : Bool} :
      ⟨i, φ, false⟩ ∈ s.items →
      ⟨i, .nom j, b₂⟩ ∈ s.items →
      CommonRuleStep s [s.appendItems [⟨j, φ, false⟩]]

/-- Single-step rules of $\mathbf{TAB}$ ($\mathbf{K(@)}$). -/
inductive KStep (s : BranchState P N) : List (BranchState P N) → Prop
  | common {children : List (BranchState P N)} :
      CommonRuleStep s children → KStep s children
  | negNom {i j : N} {b : Bool} :
      ⟨i, (HybridFormula.nom j).neg, b⟩ ∈ s.items →
      KStep s [s.appendItems [⟨j, .nom j, false⟩]]
  | dia {i j : N} {φ : HybridFormula P N} :
      ⟨i, .dia φ, false⟩ ∈ s.items →
      j ∉ s.introList →
      (¬ ∃ j' : N, ⟨i, .dia (.nom j'), true⟩ ∈ s.items ∧ ⟨j', φ, false⟩ ∈ s.items) →
      KStep s [s.appendItems [⟨i, .dia (.nom j), true⟩, ⟨j, φ, false⟩] [j]]

/-- Single-step rules of $\mathbf{TAB}_{\mathbf{IB}}$ ($\mathbf{IB(@)}$). -/
inductive IBStep (s : BranchState P N) : List (BranchState P N) → Prop
  | common {children : List (BranchState P N)} :
      CommonRuleStep s children → IBStep s children
  | ref {i : N} :
      i ∈ s.introList →
      IBStep s [s.appendItems [⟨i, .nom i, false⟩]]
  | irest {i : N} :
      i ∈ s.introList →
      IBStep s [s.appendItems [⟨i, (HybridFormula.nom i).dia.neg, false⟩]]
  | boxSymPos {i j : N} {φ : HybridFormula P N} {b₁ b₂ : Bool} :
      ⟨i, φ.box, b₁⟩ ∈ s.items →
      ⟨j, .dia (.nom i), b₂⟩ ∈ s.items →
      IBStep s [s.appendItems [⟨j, φ, false⟩]]
  | boxSym {i j : N} {ψ : HybridFormula P N} {b₁ b₂ : Bool} :
      ⟨i, ψ.dia.neg, b₁⟩ ∈ s.items →
      ⟨j, .dia (.nom i), b₂⟩ ∈ s.items →
      IBStep s [s.appendItems [⟨j, ψ.neg, false⟩]]
  | diaIB {i j : N} {φ : HybridFormula P N} :
      ⟨i, .dia φ, false⟩ ∈ s.items →
      IsQuasiUrfather s i →
      j ∉ s.introList →
      (¬ ∃ j' : N, ⟨i, .dia (.nom j'), true⟩ ∈ s.items ∧ ⟨j', φ, false⟩ ∈ s.items) →
      IBStep s [s.appendItems [⟨i, .dia (.nom j), true⟩, ⟨j, φ, false⟩] [j]]

/-- Non-redundancy condition: every child state produced by a rule step contains at least one item
not already present in `s.items`. -/
def AddsNewItem (s : BranchState P N) (children : List (BranchState P N)) : Prop :=
  ∀ s' ∈ children, ∃ item ∈ s'.items, item ∉ s.items

/-- Definitional expansion of `AddsNewItem`. -/
lemma addsNewItem_def (s : BranchState P N) (children : List (BranchState P N)) :
    AddsNewItem s children = ∀ s' ∈ children, ∃ item ∈ s'.items, item ∉ s.items := rfl

/-- Active non-redundant rule transition from an open branch state. -/
def ActiveStep (step : BranchState P N → List (BranchState P N) → Prop)
    (s : BranchState P N) (children : List (BranchState P N)) : Prop :=
  ¬ IsClosedState s ∧ step s children ∧ AddsNewItem s children

/-- Definitional expansion of `ActiveStep`. -/
lemma activeStep_def (step : BranchState P N → List (BranchState P N) → Prop)
    (s : BranchState P N) (children : List (BranchState P N)) :
    ActiveStep step s children =
      (¬ IsClosedState s ∧ step s children ∧ AddsNewItem s children) := rfl

/-- Saturation of a branch state under the shared rules of `CommonRuleStep`. -/
def IsSaturatedCommon (s : BranchState P N) : Prop :=
  (∀ (i : N) (φ : HybridFormula P N) (b : Bool),
    ⟨i, φ.neg.neg, b⟩ ∈ s.items → ⟨i, φ, false⟩ ∈ s.items) ∧
  (∀ (i : N) (φ ψ : HybridFormula P N) (b : Bool),
    ⟨i, φ.and ψ, b⟩ ∈ s.items → ⟨i, φ, false⟩ ∈ s.items ∧ ⟨i, ψ, false⟩ ∈ s.items) ∧
  (∀ (i : N) (φ ψ : HybridFormula P N) (b : Bool),
    ⟨i, (φ.and ψ).neg, b⟩ ∈ s.items →
      ⟨i, φ.neg, false⟩ ∈ s.items ∨ ⟨i, ψ.neg, false⟩ ∈ s.items) ∧
  (∀ (i j : N) (φ : HybridFormula P N) (b₁ b₂ : Bool),
    ⟨i, φ.dia.neg, b₁⟩ ∈ s.items → ⟨i, .dia (.nom j), b₂⟩ ∈ s.items →
      ⟨j, φ.neg, false⟩ ∈ s.items) ∧
  (∀ (i j : N) (φ : HybridFormula P N) (b : Bool),
    ⟨i, HybridFormula.at j φ, b⟩ ∈ s.items → ⟨j, φ, false⟩ ∈ s.items) ∧
  (∀ (i j : N) (φ : HybridFormula P N) (b : Bool),
    ⟨i, (HybridFormula.at j φ).neg, b⟩ ∈ s.items → ⟨j, φ.neg, false⟩ ∈ s.items) ∧
  (∀ (i j : N) (φ : HybridFormula P N) (b₂ : Bool),
    ⟨i, φ, false⟩ ∈ s.items → ⟨i, .nom j, b₂⟩ ∈ s.items → ⟨j, φ, false⟩ ∈ s.items)

/-- Definitional expansion of `IsSaturatedCommon`. -/
lemma isSaturatedCommon_def (s : BranchState P N) :
    IsSaturatedCommon s =
      ((∀ (i : N) (φ : HybridFormula P N) (b : Bool),
        ⟨i, φ.neg.neg, b⟩ ∈ s.items → ⟨i, φ, false⟩ ∈ s.items) ∧
      (∀ (i : N) (φ ψ : HybridFormula P N) (b : Bool),
        ⟨i, φ.and ψ, b⟩ ∈ s.items → ⟨i, φ, false⟩ ∈ s.items ∧ ⟨i, ψ, false⟩ ∈ s.items) ∧
      (∀ (i : N) (φ ψ : HybridFormula P N) (b : Bool),
        ⟨i, (φ.and ψ).neg, b⟩ ∈ s.items →
          ⟨i, φ.neg, false⟩ ∈ s.items ∨ ⟨i, ψ.neg, false⟩ ∈ s.items) ∧
      (∀ (i j : N) (φ : HybridFormula P N) (b₁ b₂ : Bool),
        ⟨i, φ.dia.neg, b₁⟩ ∈ s.items → ⟨i, .dia (.nom j), b₂⟩ ∈ s.items →
          ⟨j, φ.neg, false⟩ ∈ s.items) ∧
      (∀ (i j : N) (φ : HybridFormula P N) (b : Bool),
        ⟨i, HybridFormula.at j φ, b⟩ ∈ s.items → ⟨j, φ, false⟩ ∈ s.items) ∧
      (∀ (i j : N) (φ : HybridFormula P N) (b : Bool),
        ⟨i, (HybridFormula.at j φ).neg, b⟩ ∈ s.items → ⟨j, φ.neg, false⟩ ∈ s.items) ∧
      (∀ (i j : N) (φ : HybridFormula P N) (b₂ : Bool),
        ⟨i, φ, false⟩ ∈ s.items → ⟨i, .nom j, b₂⟩ ∈ s.items → ⟨j, φ, false⟩ ∈ s.items)) := rfl

/-- Saturation of a branch state under $\mathbf{TAB}$ ($\mathbf{K(@)}$). -/
def IsSaturatedK (s : BranchState P N) : Prop :=
  IsSaturatedCommon s ∧
  (∀ (i j : N) (b : Bool), ⟨i, (HybridFormula.nom j).neg, b⟩ ∈ s.items →
    ⟨j, .nom j, false⟩ ∈ s.items) ∧
  (∀ (i : N) (φ : HybridFormula P N), ⟨i, .dia φ, false⟩ ∈ s.items →
    ∃ j' : N, ⟨i, .dia (.nom j'), true⟩ ∈ s.items ∧ ⟨j', φ, false⟩ ∈ s.items)

/-- Definitional expansion of `IsSaturatedK`. -/
lemma isSaturatedK_def (s : BranchState P N) :
    IsSaturatedK s =
      (IsSaturatedCommon s ∧
      (∀ (i j : N) (b : Bool), ⟨i, (HybridFormula.nom j).neg, b⟩ ∈ s.items →
        ⟨j, .nom j, false⟩ ∈ s.items) ∧
      (∀ (i : N) (φ : HybridFormula P N), ⟨i, .dia φ, false⟩ ∈ s.items →
        ∃ j' : N, ⟨i, .dia (.nom j'), true⟩ ∈ s.items ∧ ⟨j', φ, false⟩ ∈ s.items)) := rfl

/-- Saturation of a branch state under $\mathbf{TAB}_{\mathbf{IB}}$ ($\mathbf{IB(@)}$). -/
def IsSaturatedIB (s : BranchState P N) : Prop :=
  IsSaturatedCommon s ∧
  (∀ i : N, i ∈ s.introList → ⟨i, .nom i, false⟩ ∈ s.items) ∧
  (∀ i : N, i ∈ s.introList → ⟨i, (HybridFormula.nom i).dia.neg, false⟩ ∈ s.items) ∧
  (∀ (i j : N) (ψ : HybridFormula P N) (b₁ b₂ : Bool),
    ⟨i, ψ.dia.neg, b₁⟩ ∈ s.items → ⟨j, .dia (.nom i), b₂⟩ ∈ s.items →
      ⟨j, ψ.neg, false⟩ ∈ s.items) ∧
  (∀ (i : N) (φ : HybridFormula P N), ⟨i, .dia φ, false⟩ ∈ s.items → IsQuasiUrfather s i →
    ∃ j' : N, ⟨i, .dia (.nom j'), true⟩ ∈ s.items ∧ ⟨j', φ, false⟩ ∈ s.items)

/-- Definitional expansion of `IsSaturatedIB`. -/
lemma isSaturatedIB_def (s : BranchState P N) :
    IsSaturatedIB s =
      (IsSaturatedCommon s ∧
      (∀ i : N, i ∈ s.introList → ⟨i, .nom i, false⟩ ∈ s.items) ∧
      (∀ i : N, i ∈ s.introList → ⟨i, (HybridFormula.nom i).dia.neg, false⟩ ∈ s.items) ∧
      (∀ (i j : N) (ψ : HybridFormula P N) (b₁ b₂ : Bool),
        ⟨i, ψ.dia.neg, b₁⟩ ∈ s.items → ⟨j, .dia (.nom i), b₂⟩ ∈ s.items →
          ⟨j, ψ.neg, false⟩ ∈ s.items) ∧
      (∀ (i : N) (φ : HybridFormula P N), ⟨i, .dia φ, false⟩ ∈ s.items → IsQuasiUrfather s i →
        ∃ j' : N, ⟨i, .dia (.nom j'), true⟩ ∈ s.items ∧ ⟨j', φ, false⟩ ∈ s.items)) := rfl

end TableauRulesAndSaturation

end Papers.arxiv_2405_09162
