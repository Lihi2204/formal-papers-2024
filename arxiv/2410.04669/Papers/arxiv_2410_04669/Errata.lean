module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A lift of chromatic
   symmetric functions to NSym", arXiv:2410.04669 (arXiv:2410.04669v1),
   https://arxiv.org/abs/2410.04669. Original paper copyright (c) 2024 John M. Campbell, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex

/-!
# Source Erratum on Component-Comparison Ties (`arXiv:2410.04669v1`)

This module formalizes Definition 1 (`subsetTotalDegree`), the literal tie-breaking relation
$\triangleright_{\mathrm{raw}}^{>}$ from Definition 3 (`\label{definitionalpha}`, lines 410--424)
of John M. Campbell, *"A lift of chromatic symmetric functions to $\textsf{NSym}$"*
(`arXiv:2410.04669v1`), exhibits a compiling counterexample on a finite nonempty loopless connected
digraph (`Fin 2` with a single arc $0 \to 1$) refuting the total-order Remark (`main.tex`, lines
431--433), and proves that adding the omitted condition $\mathrm{td}\,C_j = \mathrm{td}\,C_k$ to
clause 3 yields a genuine strict total order on distinct nonempty vertex subsets.

## Main declarations

- `Papers.arxiv_2410_04669.subsetTotalDegree`, `Papers.arxiv_2410_04669.subsetTotalDegree_univ`,
  `Papers.arxiv_2410_04669.iso_subsetTotalDegree_eq`: total degree
  $\mathrm{td}(W) = \sum_{w \in W} \mathrm{od}(w) - \sum_{w \in W} \mathrm{id}(w)$ (Definition 1).
- `Papers.arxiv_2410_04669.subsetLexLt`: lexicographic comparison on vertex subsets under a
  linear order.
- `Papers.arxiv_2410_04669.rawCompRel`, `Papers.arxiv_2410_04669.rawCompLe`: literal
  clause-1 / clause-2 / clause-3 component comparison and its reflexive closure from Definition 3
  (`main.tex:412-428`), omitting `td C_j = td C_k` in clause 3.
- `Papers.arxiv_2410_04669.errataFinTwoDigraph`,
  `Papers.arxiv_2410_04669.errataFinTwoDigraph_isLoopless`,
  `Papers.arxiv_2410_04669.errataFinTwoDigraph_connected`: finite nonempty loopless connected
  digraph on `Fin 2` with arc $0 \to 1$.
- `Papers.arxiv_2410_04669.rawCompRel_errataFinTwo_asym_counterexample`,
  `Papers.arxiv_2410_04669.rawCompRel_errataFinTwo_not_strictOrder`,
  `Papers.arxiv_2410_04669.rawCompLe_errataFinTwo_antisymm_counterexample`,
  `Papers.arxiv_2410_04669.rawCompLe_errataFinTwo_not_antisymm`: proof that `rawCompRel` fails
  asymmetry and `rawCompLe` fails antisymmetry on `{0}, {1}` in `errataFinTwoDigraph`.
- `Papers.arxiv_2410_04669.compRel`, `Papers.arxiv_2410_04669.instIsStrictTotalOrderCompRel`:
  repaired strict comparison requiring `td C_j = td C_k` in clause 3, together with irreflexivity,
  asymmetry, transitivity, and trichotomy.

## Source correspondence

- `main.tex` (`arXiv:2410.04669v1`):
  - Definition 1 (`main.tex:300-305`): `subsetTotalDegree`.
  - Definition 3 (`\label{definitionalpha}`, `main.tex:394-429`) and Remark (`main.tex:431-433`):
    `rawCompRel`, `rawCompLe`, `rawCompRel_errataFinTwo_asym_counterexample`,
    `rawCompRel_errataFinTwo_not_strictOrder`, `rawCompLe_errataFinTwo_antisymm_counterexample`,
    `rawCompLe_errataFinTwo_not_antisymm`, `compRel`, `instIsStrictTotalOrderCompRel`.

## Formalization Notes

- In `arXiv:2410.04669v1` (`main.tex`, lines 413--424), clause 3 of Definition 3 states
  "$|C_j| = |C_k|$ and $C_j$ is lexicographically strictly greater than $C_k$" without requiring
  $\mathrm{td}(C_j) = \mathrm{td}(C_k)$. On the 2-vertex loopless connected digraph with arc
  $0 \to 1$ and empty arc subset $S = \emptyset$, $\{1\}$ has $\mathrm{td} = -1$ and $\{0\}$ has
  $\mathrm{td} = 1$, so $\{1\} \triangleright_{\mathrm{raw}} \{0\}$ by clause 3 while
  $\{0\} \triangleright_{\mathrm{raw}} \{1\}$ by clause 1.
-/

public section

namespace Papers.arxiv_2410_04669

open Digraph Finset

section SubsetTotalDegree

variable {V : Type*} [Fintype V]

/-- **Definition 1** (`main.tex:300-305`): for a subset $W \subseteq V(D)$ of a finite digraph
$D$, the subset total degree is
$\mathrm{td}\,W := \sum_{w \in W} \mathrm{od}\,w - \sum_{w \in W} \mathrm{id}\,w$. -/
noncomputable def subsetTotalDegree (D : Digraph V) (W : Finset V) : ℤ :=
  ∑ w ∈ W, (D.outDegree w : ℤ) - ∑ w ∈ W, (D.inDegree w : ℤ)

/-- Definitional expansion of `subsetTotalDegree`. -/
theorem subsetTotalDegree_def (D : Digraph V) (W : Finset V) :
    subsetTotalDegree D W =
      ∑ w ∈ W, (D.outDegree w : ℤ) - ∑ w ∈ W, (D.inDegree w : ℤ) := (rfl)

@[simp, grind =] theorem subsetTotalDegree_empty (D : Digraph V) :
    subsetTotalDegree D ∅ = 0 := by
  simp [subsetTotalDegree_def]

@[simp, grind =] theorem subsetTotalDegree_singleton (D : Digraph V) (v : V) :
    subsetTotalDegree D {v} = (D.outDegree v : ℤ) - (D.inDegree v : ℤ) := by
  simp [subsetTotalDegree_def]

/-- Total degree vanishes over the whole vertex set $V(D)$ by the First Theorem of Digraph Theory.
-/
@[simp] theorem subsetTotalDegree_univ (D : Digraph V) :
    subsetTotalDegree D Finset.univ = 0 := by
  rw [subsetTotalDegree_def, ← Nat.cast_sum, ← Nat.cast_sum,
    D.sum_outDegree_eq_sum_inDegree, sub_self]

/-- Graph-isomorphic digraphs preserve `subsetTotalDegree`. -/
theorem iso_subsetTotalDegree_eq {W : Type*} [Fintype W] [DecidableEq W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (S : Finset V) :
    subsetTotalDegree E (S.image φ) = subsetTotalDegree D S := by
  rw [subsetTotalDegree_def, subsetTotalDegree_def,
    Finset.sum_image (fun _ _ _ _ h ↦ φ.injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ φ.injective h)]
  congr 1
  · exact Finset.sum_congr rfl fun v _ ↦ congrArg Nat.cast (φ.outDegree_eq v)
  · exact Finset.sum_congr rfl fun v _ ↦ congrArg Nat.cast (φ.inDegree_eq v)

end SubsetTotalDegree

section ComponentOrder

variable {V : Type*}

/-- Lexicographic order on words associated to vertex subsets under `[LinearOrder V]`: sorting a
subset $C$ in strictly increasing order `C.sort (· ≤ ·)` and comparing by `List.Lex (· < ·)`. -/
def subsetLexLt [LinearOrder V] (C₁ C₂ : Finset V) : Prop :=
  List.Lex (· < ·) (C₁.sort (· ≤ ·)) (C₂.sort (· ≤ ·))

/-- Definitional expansion of `subsetLexLt`. -/
theorem subsetLexLt_def [LinearOrder V] (C₁ C₂ : Finset V) :
    subsetLexLt C₁ C₂ = List.Lex (· < ·) (C₁.sort (· ≤ ·)) (C₂.sort (· ≤ ·)) := (rfl)

private lemma list_lex_irrefl' [LinearOrder V] : ∀ l : List V, ¬ List.Lex (· < ·) l l
  | [], h => by cases h
  | _ :: _, .rel hlt => lt_irrefl _ hlt
  | _ :: t, .cons h => list_lex_irrefl' t h

private lemma list_lex_trans' [LinearOrder V] :
    ∀ {l₁ l₂ l₃ : List V}, List.Lex (· < ·) l₁ l₂ → List.Lex (· < ·) l₂ l₃ →
      List.Lex (· < ·) l₁ l₃
  | [], _ :: _, _ :: _, .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, .rel h12, .rel h23 => .rel (lt_trans h12 h23)
  | _ :: _, _ :: _, _ :: _, .rel h12, .cons _ => .rel h12
  | _ :: _, _ :: _, _ :: _, .cons _, .rel h23 => .rel h23
  | _ :: _, _ :: _, _ :: _, .cons h12, .cons h23 => .cons (list_lex_trans' h12 h23)

/-- Irreflexivity of `subsetLexLt`. -/
theorem subsetLexLt_irrefl [LinearOrder V] (C : Finset V) : ¬ subsetLexLt C C := by
  rw [subsetLexLt_def]
  exact list_lex_irrefl' _

/-- Asymmetry of `subsetLexLt`. -/
theorem subsetLexLt_asymm [LinearOrder V] {C₁ C₂ : Finset V}
    (h12 : subsetLexLt C₁ C₂) (h21 : subsetLexLt C₂ C₁) : False := by
  rw [subsetLexLt_def] at h12 h21
  exact list_lex_irrefl' _ (list_lex_trans' h12 h21)

/-- Transitivity of `subsetLexLt`. -/
theorem subsetLexLt_trans [LinearOrder V] {C₁ C₂ C₃ : Finset V}
    (h12 : subsetLexLt C₁ C₂) (h23 : subsetLexLt C₂ C₃) : subsetLexLt C₁ C₃ := by
  rw [subsetLexLt_def] at h12 h23 ⊢
  exact list_lex_trans' h12 h23

/-- On distinct equal-cardinality finite sets, `subsetLexLt` is trichotomous. -/
theorem subsetLexLt_trichotomy_of_card_eq [LinearOrder V] {C₁ C₂ : Finset V}
    (hcard : C₁.card = C₂.card) (hne : C₁ ≠ C₂) :
    subsetLexLt C₁ C₂ ∨ subsetLexLt C₂ C₁ := by
  rw [subsetLexLt_def, subsetLexLt_def]
  have hne_list : C₁.sort (· ≤ ·) ≠ C₂.sort (· ≤ ·) := by
    intro heq
    apply hne
    ext x
    have hm := congrArg (x ∈ ·) heq
    simpa [Finset.mem_sort] using hm
  have hlen : (C₁.sort (· ≤ ·)).length = (C₂.sort (· ≤ ·)).length := by
    simpa [Finset.length_sort] using hcard
  have htri : ∀ (l₁ l₂ : List V), l₁.length = l₂.length → l₁ ≠ l₂ →
      List.Lex (· < ·) l₁ l₂ ∨ List.Lex (· < ·) l₂ l₁ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ hl hne'
      cases l₂ with
      | nil => exact absurd rfl hne'
      | cons _ _ => simp at hl
    | cons a t₁ ih =>
      intro l₂ hl hne'
      cases l₂ with
      | nil => simp at hl
      | cons b t₂ =>
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact Or.inl (List.Lex.rel hab)
        · have ht : t₁ ≠ t₂ := fun h ↦ hne' (congrArg (a :: ·) h)
          have hlen' : t₁.length = t₂.length := by simpa using hl
          rcases ih t₂ hlen' ht with h12 | h21
          · exact Or.inl (List.Lex.cons h12)
          · exact Or.inr (List.Lex.cons h21)
        · exact Or.inr (List.Lex.rel hba)
  exact htri _ _ hlen hne_list

/-- Literal component comparison $\triangleright_{\mathrm{raw}}$ from Definition 3
(`main.tex:412-424` of `arXiv:2410.04669v1`), omitting the condition $\mathrm{td}\,C_1 =
\mathrm{td}\,C_2$ in clause 3:
$C_1 \triangleright_{\mathrm{raw}} C_2$ iff
1. $\mathrm{td}\,C_1 > \mathrm{td}\,C_2$, or
2. $\mathrm{td}\,C_1 = \mathrm{td}\,C_2$ and $|C_1| > |C_2|$, or
3. $|C_1| = |C_2|$ and $C_1 >_{\mathrm{lex}} C_2$. -/
noncomputable def rawCompRel [Fintype V] [LinearOrder V] (D : Digraph V)
    (C₁ C₂ : Finset V) : Prop :=
  subsetTotalDegree D C₁ > subsetTotalDegree D C₂ ∨
    (subsetTotalDegree D C₁ = subsetTotalDegree D C₂ ∧ C₁.card > C₂.card) ∨
    (C₁.card = C₂.card ∧ subsetLexLt C₂ C₁)

/-- Definitional expansion of `rawCompRel`. -/
theorem rawCompRel_def [Fintype V] [LinearOrder V] (D : Digraph V) (C₁ C₂ : Finset V) :
    rawCompRel D C₁ C₂ ↔
      subsetTotalDegree D C₁ > subsetTotalDegree D C₂ ∨
        (subsetTotalDegree D C₁ = subsetTotalDegree D C₂ ∧ C₁.card > C₂.card) ∨
        (C₁.card = C₂.card ∧ subsetLexLt C₂ C₁) := by
  rw [rawCompRel]

/-- Concrete 2-vertex finite nonempty loopless digraph with the single directed arc $0 \to 1$. -/
@[expose] def errataFinTwoDigraph : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

/-- Decidable adjacency instance for `errataFinTwoDigraph`. -/
instance instDecidableRelErrataFinTwoDigraphAdj :
    DecidableRel errataFinTwoDigraph.Adj :=
  inferInstanceAs <| DecidableRel fun u v : Fin 2 ↦ u = 0 ∧ v = 1

/-- `errataFinTwoDigraph` is loopless. -/
theorem errataFinTwoDigraph_isLoopless : errataFinTwoDigraph.IsLoopless := by
  intro v ⟨h0, h1⟩
  omega

/-- `errataFinTwoDigraph` has a connected underlying simple graph. -/
theorem errataFinTwoDigraph_connected :
    errataFinTwoDigraph.toSimpleGraphInclusive.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hadj : errataFinTwoDigraph.toSimpleGraphInclusive.Adj 0 1 := by
    rw [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by omega
  rcases hfin2 u with rfl | rfl <;> rcases hfin2 v with rfl | rfl
  · exact SimpleGraph.Reachable.refl 0
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact SimpleGraph.Reachable.refl 1

theorem errataFinTwoDigraph_outDegree_zero : errataFinTwoDigraph.outDegree 0 = 1 := by
  rw [outDegree_eq_card_filter]
  have h : Finset.univ.filter (fun w : Fin 2 ↦ errataFinTwoDigraph.Adj 0 w) = {1} := by
    ext w
    simp [errataFinTwoDigraph]
  rw [h, Finset.card_singleton]

theorem errataFinTwoDigraph_inDegree_zero : errataFinTwoDigraph.inDegree 0 = 0 := by
  rw [inDegree_eq_card_filter]
  have h : Finset.univ.filter (fun u : Fin 2 ↦ errataFinTwoDigraph.Adj u 0) = ∅ := by
    ext u
    simp [errataFinTwoDigraph]
  rw [h, Finset.card_empty]

theorem errataFinTwoDigraph_outDegree_one : errataFinTwoDigraph.outDegree 1 = 0 := by
  rw [outDegree_eq_card_filter]
  have h : Finset.univ.filter (fun w : Fin 2 ↦ errataFinTwoDigraph.Adj 1 w) = ∅ := by
    ext w
    simp [errataFinTwoDigraph]
  rw [h, Finset.card_empty]

theorem errataFinTwoDigraph_inDegree_one : errataFinTwoDigraph.inDegree 1 = 1 := by
  rw [inDegree_eq_card_filter]
  have h : Finset.univ.filter (fun u : Fin 2 ↦ errataFinTwoDigraph.Adj u 1) = {0} := by
    ext u
    simp [errataFinTwoDigraph]
  rw [h, Finset.card_singleton]

theorem errataFinTwoDigraph_td_singleton_zero :
    subsetTotalDegree errataFinTwoDigraph ({0} : Finset (Fin 2)) = 1 := by
  rw [subsetTotalDegree_singleton, errataFinTwoDigraph_outDegree_zero,
    errataFinTwoDigraph_inDegree_zero]
  norm_num

theorem errataFinTwoDigraph_td_singleton_one :
    subsetTotalDegree errataFinTwoDigraph ({1} : Finset (Fin 2)) = -1 := by
  rw [subsetTotalDegree_singleton, errataFinTwoDigraph_outDegree_one,
    errataFinTwoDigraph_inDegree_one]
  norm_num

/-- **Counterexample to Definition 3 / Remark (`main.tex:412-433`, `arXiv:2410.04669v1`)**:
for `errataFinTwoDigraph` on `Fin 2` (which is finite, nonempty, loopless, and connected) with
$S = \emptyset$, the two singleton components `{0}` and `{1}` satisfy both `{0} ▷_raw {1}` (by
clause 1, since $\mathrm{td}\{0\} = 1 > -1 = \mathrm{td}\{1\}$) and `{1} ▷_raw {0}` (by literal
clause 3, since $|\{1\}| = |\{0\}| = 1$ and $\{1\} >_{\mathrm{lex}} \{0\}$). Hence the reflexive
closure of `rawCompRel` is not antisymmetric and cannot be a total order. -/
theorem rawCompRel_errataFinTwo_asym_counterexample :
    rawCompRel errataFinTwoDigraph ({0} : Finset (Fin 2)) {1} ∧
      rawCompRel errataFinTwoDigraph ({1} : Finset (Fin 2)) {0} := by
  rw [rawCompRel_def, rawCompRel_def]
  refine ⟨Or.inl ?_, Or.inr (Or.inr ⟨by decide, ?_⟩)⟩
  · rw [errataFinTwoDigraph_td_singleton_zero, errataFinTwoDigraph_td_singleton_one]
    omega
  · rw [subsetLexLt_def]
    have hs0 : ({0} : Finset (Fin 2)).sort (· ≤ ·) = [0] := by simp
    have hs1 : ({1} : Finset (Fin 2)).sort (· ≤ ·) = [1] := by simp
    rw [hs0, hs1]
    exact List.Lex.rel (by decide)

/-- Irreflexivity failure: `rawCompRel errataFinTwoDigraph` is not a strict order. -/
theorem rawCompRel_errataFinTwo_not_strictOrder :
    ¬ IsStrictOrder (Finset (Fin 2)) (rawCompRel errataFinTwoDigraph) := by
  intro h
  have hpair := rawCompRel_errataFinTwo_asym_counterexample
  have hcyc : rawCompRel errataFinTwoDigraph ({0} : Finset (Fin 2)) {0} :=
    h.trans _ _ _ hpair.1 hpair.2
  exact h.irrefl {0} hcyc

/-- Reflexive closure $\unrhd_{\mathrm{raw}}^>$ of `rawCompRel` from Definition 3
(`main.tex:426-428`). -/
noncomputable def rawCompLe [Fintype V] [LinearOrder V] (D : Digraph V)
    (C₁ C₂ : Finset V) : Prop :=
  rawCompRel D C₁ C₂ ∨ C₁ = C₂

/-- Definitional expansion of `rawCompLe`. -/
theorem rawCompLe_def [Fintype V] [LinearOrder V] (D : Digraph V) (C₁ C₂ : Finset V) :
    rawCompLe D C₁ C₂ ↔ rawCompRel D C₁ C₂ ∨ C₁ = C₂ := by
  rw [rawCompLe]

/-- Counterexample to the Remark (`main.tex:431-433`, `arXiv:2410.04669v1`) stating that the
reflexive closure $\unrhd^>$ is a total order: for `errataFinTwoDigraph` on `Fin 2`, `{0}` and
`{1}` violate antisymmetry under `rawCompLe`. -/
theorem rawCompLe_errataFinTwo_antisymm_counterexample :
    rawCompLe errataFinTwoDigraph ({0} : Finset (Fin 2)) {1} ∧
      rawCompLe errataFinTwoDigraph ({1} : Finset (Fin 2)) {0} ∧
      ({0} : Finset (Fin 2)) ≠ {1} := by
  rw [rawCompLe_def, rawCompLe_def]
  exact ⟨Or.inl rawCompRel_errataFinTwo_asym_counterexample.1,
    Or.inl rawCompRel_errataFinTwo_asym_counterexample.2, by decide⟩

/-- Consequently `rawCompLe errataFinTwoDigraph` is not antisymmetric and hence not a total order.
-/
theorem rawCompLe_errataFinTwo_not_antisymm :
    ¬ Std.Antisymm (rawCompLe errataFinTwoDigraph) := by
  intro h
  have hpair := rawCompLe_errataFinTwo_antisymm_counterexample
  exact hpair.2.2 (h.antisymm _ _ hpair.1 hpair.2.1)

/-- Repaired component comparison $\triangleright^>$ for Definition 3 (`main.tex:412-424`), adding
the omitted tie-breaking condition $\mathrm{td}\,C_1 = \mathrm{td}\,C_2$ in clause 3:
$C_1 \triangleright C_2$ iff $(\mathrm{td}\,C_1 > \mathrm{td}\,C_2)$, or
$(\mathrm{td}\,C_1 = \mathrm{td}\,C_2 \land |C_1| > |C_2|)$, or
$(\mathrm{td}\,C_1 = \mathrm{td}\,C_2 \land |C_1| = |C_2| \land C_1 >_{\mathrm{lex}} C_2)$. -/
noncomputable def compRel [Fintype V] [LinearOrder V] (D : Digraph V)
    (C₁ C₂ : Finset V) : Prop :=
  subsetTotalDegree D C₁ > subsetTotalDegree D C₂ ∨
    (subsetTotalDegree D C₁ = subsetTotalDegree D C₂ ∧ C₁.card > C₂.card) ∨
    (subsetTotalDegree D C₁ = subsetTotalDegree D C₂ ∧ C₁.card = C₂.card ∧ subsetLexLt C₂ C₁)

/-- Definitional expansion of `compRel`. -/
theorem compRel_def [Fintype V] [LinearOrder V] (D : Digraph V) (C₁ C₂ : Finset V) :
    compRel D C₁ C₂ ↔
      subsetTotalDegree D C₁ > subsetTotalDegree D C₂ ∨
        (subsetTotalDegree D C₁ = subsetTotalDegree D C₂ ∧ C₁.card > C₂.card) ∨
        (subsetTotalDegree D C₁ = subsetTotalDegree D C₂ ∧ C₁.card = C₂.card ∧
          subsetLexLt C₂ C₁) := by
  rw [compRel]

/-- Irreflexivity of `compRel`. -/
theorem compRel_irrefl [Fintype V] [LinearOrder V] (D : Digraph V) (C : Finset V) :
    ¬ compRel D C C := by
  rw [compRel_def]
  rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h
  · exact subsetLexLt_irrefl C h

/-- Asymmetry of `compRel`. -/
theorem compRel_asymm [Fintype V] [LinearOrder V] (D : Digraph V) {C₁ C₂ : Finset V}
    (h12 : compRel D C₁ C₂) (h21 : compRel D C₂ C₁) : False := by
  rw [compRel_def] at h12 h21
  rcases h12 with htd12 | ⟨htd12, hcard12⟩ | ⟨htd12, hcard12, hlex12⟩ <;>
    rcases h21 with htd21 | ⟨htd21, hcard21⟩ | ⟨htd21, hcard21, hlex21⟩ <;>
    try omega
  exact subsetLexLt_asymm hlex12 hlex21

/-- Transitivity of `compRel`. -/
theorem compRel_trans [Fintype V] [LinearOrder V] (D : Digraph V) {C₁ C₂ C₃ : Finset V}
    (h12 : compRel D C₁ C₂) (h23 : compRel D C₂ C₃) : compRel D C₁ C₃ := by
  rw [compRel_def] at h12 h23 ⊢
  rcases h12 with htd12 | ⟨htd12, hcard12⟩ | ⟨htd12, hcard12, hlex12⟩ <;>
    rcases h23 with htd23 | ⟨htd23, hcard23⟩ | ⟨htd23, hcard23, hlex23⟩
  · exact Or.inl (lt_trans htd23 htd12)
  · exact Or.inl (htd23 ▸ htd12)
  · exact Or.inl (htd23 ▸ htd12)
  · exact Or.inl (htd12 ▸ htd23)
  · exact Or.inr (Or.inl ⟨htd12.trans htd23, lt_trans hcard23 hcard12⟩)
  · exact Or.inr (Or.inl ⟨htd12.trans htd23, hcard23 ▸ hcard12⟩)
  · exact Or.inl (htd12 ▸ htd23)
  · exact Or.inr (Or.inl ⟨htd12.trans htd23, hcard12 ▸ hcard23⟩)
  · exact Or.inr (Or.inr ⟨htd12.trans htd23, hcard12.trans hcard23,
      subsetLexLt_trans hlex23 hlex12⟩)

/-- Trichotomy of `compRel`. -/
theorem compRel_trichotomous [Fintype V] [LinearOrder V] (D : Digraph V) (C₁ C₂ : Finset V) :
    compRel D C₁ C₂ ∨ C₁ = C₂ ∨ compRel D C₂ C₁ := by
  rw [compRel_def, compRel_def]
  by_cases hne : C₁ = C₂
  · exact Or.inr (Or.inl hne)
  · rcases lt_trichotomy (subsetTotalDegree D C₁) (subsetTotalDegree D C₂) with htd | htd | htd
    · exact Or.inr (Or.inr (Or.inl htd))
    · rcases lt_trichotomy C₁.card C₂.card with hcard | hcard | hcard
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨htd.symm, hcard⟩)))
      · rcases subsetLexLt_trichotomy_of_card_eq hcard hne with h12 | h21
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨htd.symm, hcard.symm, h12⟩)))
        · exact Or.inl (Or.inr (Or.inr ⟨htd, hcard, h21⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨htd, hcard⟩))
    · exact Or.inl (Or.inl htd)

/-- **Repaired Remark** (`main.tex:431-433`): the repaired relation `compRel` is a strict total
order on `Finset V` (irreflexive, transitive, and trichotomous). -/
instance instIsStrictTotalOrderCompRel [Fintype V] [LinearOrder V] (D : Digraph V) :
    IsStrictTotalOrder (Finset V) (compRel D) where
  irrefl := compRel_irrefl D
  trans _ _ _ := compRel_trans D
  trichotomous C₁ C₂ h1 h2 := by
    rcases compRel_trichotomous D C₁ C₂ with h | h | h
    · exact (h1 h).elim
    · exact h
    · exact (h2 h).elim

end ComponentOrder

end Papers.arxiv_2410_04669
