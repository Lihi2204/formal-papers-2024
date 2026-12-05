module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shawn Standefer, Shay Allen Logan, Thomas
   Macaulay Ferguson, "Topics, Non-Uniform Substitutions, and Variable Sharing",
   arXiv:2409.08942v1, https://arxiv.org/abs/2409.08942v1, DOI:
   https://doi.org/10.1017/s1755020325100725. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08942.HilbertInvariance
public import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Order.Zorn

/-!
# Tableaux for Classical Lericone Consequence

Tableau calculus, soundness, and completeness for the classical lericone consequence relation
$\vDash_{\mathsf{LRCN}}$ of $\mathbf{CLV}$ under standard Lean axioms.

## Main declarations

- `SignedTriple`, `ConformsTo`, `tripleRuleAdds`, `IsTripleExtension`.
- `exists_literalDef25Neg_counterexample`, `exists_literalNegOrDiagram_counterexample`.
- `conformsTo_iff_exists_isTripleExtension`.
- `IsClosedBranch`, `initialBranch`, `ClosedFrom`, `TableauProves`,
  `not_conformsTo_of_closedFrom`, `lericoneEntails_of_tableauProves`.
- `IsSaturated`, `IsCompleteTableau`, `exists_finset_subset_of_closedFrom`,
  `exists_open_saturated_superset`, `branchAssign`, `branchAssign_eval_of_mem`,
  `conformsTo_branchAssign`, `not_lericoneEntails_of_not_tableauProves`,
  `tableauProves_of_lericoneEntails`, `tableauProves_iff_lericoneEntails`.

## Source correspondence

Formalizes Section 5.1 (Tableaux for $\mathbf{CLV}$) of Shawn Standefer, Shay Allen Logan, and
Thomas Macaulay Ferguson, *Topics, Non-Uniform Substitutions, and Variable Sharing*
(`arXiv:2409.08942v1`, `main.tex`, lines 948–1074):

- Tableau rules, branch closure, and derivability (`main.tex` lines 954–1010):
  `tripleRuleAdds`, `IsTripleExtension`, `IsClosedBranch`, `initialBranch`, `ClosedFrom`,
  `TableauProves`.
- Definitions 23–25 (`main.tex` lines 1013–1038): `SignedTriple`, `ConformsTo`,
  `IsTripleExtension`.
- Lemma 24 (`main.tex` lines 1040–1049): `conformsTo_iff_exists_isTripleExtension`.
- Theorem 8 (, `main.tex` lines 1051–1056):
  `lericoneEntails_of_tableauProves`.
- Definitions 26–27 & Theorem 9 (`main.tex` lines 1058–1073): `IsSaturated`, `IsCompleteTableau`,
  `exists_open_saturated_superset`, `branchAssign`, `branchAssign_eval_of_mem`,
  `not_lericoneEntails_of_not_tableauProves`, `tableauProves_of_lericoneEntails`,
  `tableauProves_iff_lericoneEntails`.

## Formalization Notes

- Section 5.1, Negative Disjunction Rule diagram (`main.tex` lines 972–976): the rule diagram
  writes sign `1` on $\langle\overline{x}, 1, B_1\rangle$ and $\langle\overline{x}, 1, B_2\rangle$
  instead of sign `0` (matching Definition 25 on line 1028);
  `exists_literalNegOrDiagram_counterexample` refutes conformity preservation for the literal
  diagram.
- Section 5.1, Definition 25 negation rows (`main.tex` lines 1029–1030): the table omits the
  negation prefix $n$ on $\overline{x}$ (writing $\langle\overline{x}, 0, B\rangle$ and
  $\langle\overline{x}, 1, B\rangle$ instead of $\langle n\overline{x}, 0, B\rangle$ and
  $\langle n\overline{x}, 1, B\rangle$, matching lines 977–986);
  `exists_literalDef25Neg_counterexample` refutes Lemma 24 for the literal table row.
-/

public section

universe u

namespace Papers.arxiv_2409_08942

open RelevantLogic RelevantLogic.RelevantFormula

variable {α : Type u}

/-! ### Signed Triples and Conformity -/

/-- A signed lericone triple $\langle \overline{x}, i, A \rangle$ with
$\overline{x} \in \mathsf{LRCN}$, $i \in \{0, 1\}$, and $A \in \mathcal{L}$. -/
@[ext] structure SignedTriple (α : Type u) where
  /-- Lericone sequence index $\overline{x} \in \mathsf{LRCN}$. -/
  seq : LericoneSeq
  /-- Boolean truth-value sign $i \in \{0, 1\}$ (`true` for $1$, `false` for $0$). -/
  sign : Bool
  /-- Formula $A \in \mathcal{L}$. -/
  formula : RelevantFormula α
  deriving DecidableEq

/-- A lericone assignment $f$ conforms to a set of signed triples $S$ when
$f(\overline{x}, A) = i$ for every $\langle \overline{x}, i, A \rangle \in S$. -/
def ConformsTo (f : LericoneAssign α) (S : Set (SignedTriple α)) : Prop :=
  ∀ t ∈ S, f.eval t.seq t.formula = t.sign

lemma conformsTo_def (f : LericoneAssign α) (S : Set (SignedTriple α)) :
    ConformsTo f S = ∀ t ∈ S, f.eval t.seq t.formula = t.sign := by rfl

@[grind =] theorem conformsTo_iff {f : LericoneAssign α} {S : Set (SignedTriple α)} :
    ConformsTo f S ↔ ∀ t ∈ S, f.eval t.seq t.formula = t.sign := Iff.rfl

/-- Conformity is antitone in the set of signed triples. -/
theorem ConformsTo.mono {f : LericoneAssign α} {S₁ S₂ : Set (SignedTriple α)} (hsub : S₁ ⊆ S₂)
    (h : ConformsTo f S₂) : ConformsTo f S₁ := fun _ ht ↦ h _ (hsub ht)

@[simp, grind =] theorem ConformsTo.empty (f : LericoneAssign α) : ConformsTo f ∅ :=
  fun _ ht ↦ False.elim ht

@[simp, grind =] theorem ConformsTo.singleton_iff {f : LericoneAssign α} {t : SignedTriple α} :
    ConformsTo f {t} ↔ f.eval t.seq t.formula = t.sign := by simp [conformsTo_iff]

@[simp, grind =] theorem ConformsTo.insert_iff {f : LericoneAssign α} {t : SignedTriple α}
    {S : Set (SignedTriple α)} :
    ConformsTo f (insert t S) ↔ f.eval t.seq t.formula = t.sign ∧ ConformsTo f S := by
  simp [conformsTo_iff]

@[simp, grind =] theorem ConformsTo.union_iff {f : LericoneAssign α}
    {S₁ S₂ : Set (SignedTriple α)} :
    ConformsTo f (S₁ ∪ S₂) ↔ ConformsTo f S₁ ∧ ConformsTo f S₂ := by
  simp [conformsTo_iff, or_imp, forall_and]

/-! ### Tableau Expansion Rules and $t$-Extensions -/

/-- Branch additions specified by the $\mathbf{CLV}$ tableau rules for a signed triple `t`.
Each element `Δ` of `tripleRuleAdds t` is the finite list of triples added on one resulting branch
(with `[[]]` for atomic formulas). -/
def tripleRuleAdds (t : SignedTriple α) : List (List (SignedTriple α)) :=
  match t.sign, t.formula with
  | _, .var _ => [[]]
  | true, .and B₁ B₂ => [[⟨t.seq, true, B₁⟩, ⟨t.seq, true, B₂⟩]]
  | false, .and B₁ B₂ => [[⟨t.seq, false, B₁⟩], [⟨t.seq, false, B₂⟩]]
  | true, .or B₁ B₂ => [[⟨t.seq, true, B₁⟩], [⟨t.seq, true, B₂⟩]]
  | false, .or B₁ B₂ => [[⟨t.seq, false, B₁⟩, ⟨t.seq, false, B₂⟩]]
  | true, .neg B => [[⟨.n t.seq, false, B⟩]]
  | false, .neg B => [[⟨.n t.seq, true, B⟩]]
  | true, .imp B₁ B₂ =>
    if t.seq = .eps then [[⟨.c, false, B₁⟩], [⟨.c, true, B₂⟩]]
    else [[⟨.l t.seq, false, B₁⟩], [⟨.r t.seq, true, B₂⟩]]
  | false, .imp B₁ B₂ =>
    if t.seq = .eps then [[⟨.c, true, B₁⟩, ⟨.c, false, B₂⟩]]
    else [[⟨.l t.seq, true, B₁⟩, ⟨.r t.seq, false, B₂⟩]]

lemma tripleRuleAdds_def (t : SignedTriple α) :
    tripleRuleAdds t = match t.sign, t.formula with
      | _, .var _ => [[]]
      | true, .and B₁ B₂ => [[⟨t.seq, true, B₁⟩, ⟨t.seq, true, B₂⟩]]
      | false, .and B₁ B₂ => [[⟨t.seq, false, B₁⟩], [⟨t.seq, false, B₂⟩]]
      | true, .or B₁ B₂ => [[⟨t.seq, true, B₁⟩], [⟨t.seq, true, B₂⟩]]
      | false, .or B₁ B₂ => [[⟨t.seq, false, B₁⟩, ⟨t.seq, false, B₂⟩]]
      | true, .neg B => [[⟨.n t.seq, false, B⟩]]
      | false, .neg B => [[⟨.n t.seq, true, B⟩]]
      | true, .imp B₁ B₂ =>
        if t.seq = .eps then [[⟨.c, false, B₁⟩], [⟨.c, true, B₂⟩]]
        else [[⟨.l t.seq, false, B₁⟩], [⟨.r t.seq, true, B₂⟩]]
      | false, .imp B₁ B₂ =>
        if t.seq = .eps then [[⟨.c, true, B₁⟩, ⟨.c, false, B₂⟩]]
        else [[⟨.l t.seq, true, B₁⟩, ⟨.r t.seq, false, B₂⟩]] := by rfl

@[simp, grind =] theorem tripleRuleAdds_var (x : LericoneSeq) (i : Bool) (a : α) :
    tripleRuleAdds ⟨x, i, .var a⟩ = [[]] := by cases i <;> rfl

@[simp, grind =] theorem tripleRuleAdds_true_and (x : LericoneSeq) (B₁ B₂ : RelevantFormula α) :
    tripleRuleAdds ⟨x, true, .and B₁ B₂⟩ = [[⟨x, true, B₁⟩, ⟨x, true, B₂⟩]] := by rfl

@[simp, grind =] theorem tripleRuleAdds_false_and (x : LericoneSeq) (B₁ B₂ : RelevantFormula α) :
    tripleRuleAdds ⟨x, false, .and B₁ B₂⟩ = [[⟨x, false, B₁⟩], [⟨x, false, B₂⟩]] := by rfl

@[simp, grind =] theorem tripleRuleAdds_true_or (x : LericoneSeq) (B₁ B₂ : RelevantFormula α) :
    tripleRuleAdds ⟨x, true, .or B₁ B₂⟩ = [[⟨x, true, B₁⟩], [⟨x, true, B₂⟩]] := by rfl

@[simp, grind =] theorem tripleRuleAdds_false_or (x : LericoneSeq) (B₁ B₂ : RelevantFormula α) :
    tripleRuleAdds ⟨x, false, .or B₁ B₂⟩ = [[⟨x, false, B₁⟩, ⟨x, false, B₂⟩]] := by rfl

@[simp, grind =] theorem tripleRuleAdds_true_neg (x : LericoneSeq) (B : RelevantFormula α) :
    tripleRuleAdds ⟨x, true, .neg B⟩ = [[⟨.n x, false, B⟩]] := by rfl

@[simp, grind =] theorem tripleRuleAdds_false_neg (x : LericoneSeq) (B : RelevantFormula α) :
    tripleRuleAdds ⟨x, false, .neg B⟩ = [[⟨.n x, true, B⟩]] := by rfl

@[simp, grind =] theorem tripleRuleAdds_eps_true_imp (B₁ B₂ : RelevantFormula α) :
    tripleRuleAdds ⟨.eps, true, .imp B₁ B₂⟩ = [[⟨.c, false, B₁⟩], [⟨.c, true, B₂⟩]] := by rfl

@[simp, grind =] theorem tripleRuleAdds_eps_false_imp (B₁ B₂ : RelevantFormula α) :
    tripleRuleAdds ⟨.eps, false, .imp B₁ B₂⟩ = [[⟨.c, true, B₁⟩, ⟨.c, false, B₂⟩]] := by rfl

/-- Conditional expansion additions for `⟨x, true, B₁.imp B₂⟩` when `x ≠ .eps`. -/
theorem tripleRuleAdds_ne_eps_true_imp {x : LericoneSeq} (hx : x ≠ .eps)
    (B₁ B₂ : RelevantFormula α) :
    tripleRuleAdds ⟨x, true, .imp B₁ B₂⟩ = [[⟨.l x, false, B₁⟩], [⟨.r x, true, B₂⟩]] := by
  rw [tripleRuleAdds_def]; simp [hx]

/-- Conditional expansion additions for `⟨x, false, B₁.imp B₂⟩` when `x ≠ .eps`. -/
theorem tripleRuleAdds_ne_eps_false_imp {x : LericoneSeq} (hx : x ≠ .eps)
    (B₁ B₂ : RelevantFormula α) :
    tripleRuleAdds ⟨x, false, .imp B₁ B₂⟩ = [[⟨.l x, true, B₁⟩, ⟨.r x, false, B₂⟩]] := by
  rw [tripleRuleAdds_def]; simp [hx]

/-- Every signed triple has at least one branch addition list. -/
theorem tripleRuleAdds_ne_nil (t : SignedTriple α) : tripleRuleAdds t ≠ [] := by
  rcases t with ⟨x, i, φ⟩
  cases i <;> cases φ <;> simp [tripleRuleAdds_def] <;> split_ifs <;> simp

/-- `S'` is a `t`-extension of `S` under the $\mathbf{CLV}$ tableau expansion rules: if `t ∉ S` then
`S' = S`, and if `t ∈ S` then `S' = S ∪ {u | u ∈ Δ}` for some `Δ ∈ tripleRuleAdds t`. -/
def IsTripleExtension (t : SignedTriple α) (S S' : Set (SignedTriple α)) : Prop :=
  (t ∉ S ∧ S' = S) ∨ (t ∈ S ∧ ∃ Δ ∈ tripleRuleAdds t, S' = S ∪ {u | u ∈ Δ})

lemma isTripleExtension_def (t : SignedTriple α) (S S' : Set (SignedTriple α)) :
    IsTripleExtension t S S' =
      ((t ∉ S ∧ S' = S) ∨ (t ∈ S ∧ ∃ Δ ∈ tripleRuleAdds t, S' = S ∪ {u | u ∈ Δ})) := by rfl

theorem isTripleExtension_iff {t : SignedTriple α} {S S' : Set (SignedTriple α)} :
    IsTripleExtension t S S' ↔
      (t ∉ S ∧ S' = S) ∨ (t ∈ S ∧ ∃ Δ ∈ tripleRuleAdds t, S' = S ∪ {u | u ∈ Δ}) := Iff.rfl

/-- Characterization of `IsTripleExtension t S S'` when `t ∉ S`. -/
theorem isTripleExtension_iff_of_not_mem {t : SignedTriple α} {S S' : Set (SignedTriple α)}
    (ht : t ∉ S) : IsTripleExtension t S S' ↔ S' = S := by simp [isTripleExtension_iff, ht]

/-- Characterization of `IsTripleExtension t S S'` when `t ∈ S`. -/
theorem isTripleExtension_iff_of_mem {t : SignedTriple α} {S S' : Set (SignedTriple α)}
    (ht : t ∈ S) :
    IsTripleExtension t S S' ↔ ∃ Δ ∈ tripleRuleAdds t, S' = S ∪ {u | u ∈ Δ} := by
  simp [isTripleExtension_iff, ht]

/-- Every `t`-extension of `S` is a superset of `S`. -/
theorem isTripleExtension_subset {t : SignedTriple α} {S S' : Set (SignedTriple α)}
    (h : IsTripleExtension t S S') : S ⊆ S' := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact Set.Subset.rfl
  · exact Set.subset_union_left

/-- For every signed triple `t` and set `S`, at least one `t`-extension of `S` exists. -/
theorem exists_isTripleExtension (t : SignedTriple α) (S : Set (SignedTriple α)) :
    ∃ S', IsTripleExtension t S S' := by
  by_cases ht : t ∈ S
  · obtain ⟨Δ, hΔ⟩ := List.exists_mem_of_ne_nil _ (tripleRuleAdds_ne_nil t)
    exact ⟨S ∪ {u | u ∈ Δ}, Or.inr ⟨ht, Δ, hΔ, rfl⟩⟩
  · exact ⟨S, Or.inl ⟨ht, rfl⟩⟩

/-! ### Source Discrepancy Counterexamples for Section 5.1 -/

/-- Counterexample to the literal negation table row omitting the prefix $n$:
over any nonempty atom carrier, there exist an assignment `f` and set `S` containing
`⟨x, true, .neg B⟩` such that `f` conforms to `S` but not to `S ∪ {⟨x, false, B⟩}`. -/
theorem exists_literalDef25Neg_counterexample [Nonempty α] :
    ∃ (f : LericoneAssign α) (S : Set (SignedTriple α)) (x : LericoneSeq)
      (B : RelevantFormula α),
      ⟨x, true, .neg B⟩ ∈ S ∧ ConformsTo f S ∧ ¬ ConformsTo f (S ∪ {⟨x, false, B⟩}) := by
  let ⟨a⟩ := ‹Nonempty α›
  let f : LericoneAssign α := fun z _ ↦ decide (z = .eps)
  refine ⟨f, {⟨.eps, true, .neg (.var a)⟩}, .eps, .var a, Set.mem_singleton _, ?_, ?_⟩
  · simp only [ConformsTo.singleton_iff, LericoneAssign.eval_neg, LericoneAssign.eval_var]
    decide
  · simp only [ConformsTo.union_iff, ConformsTo.singleton_iff, LericoneAssign.eval_neg,
      LericoneAssign.eval_var]
    decide

/-- Counterexample to the literal Negative Disjunction Rule diagram (which writes sign `1` instead
of `0`): over any nonempty atom carrier, there exist an assignment `f` and set `S` containing
`⟨x, false, .or B₁ B₂⟩` such that `f` conforms to `S` but not to
`S ∪ {⟨x, true, B₁⟩, ⟨x, true, B₂⟩}`. -/
theorem exists_literalNegOrDiagram_counterexample [Nonempty α] :
    ∃ (f : LericoneAssign α) (S : Set (SignedTriple α)) (x : LericoneSeq)
      (B₁ B₂ : RelevantFormula α),
      ⟨x, false, .or B₁ B₂⟩ ∈ S ∧ ConformsTo f S ∧
        ¬ ConformsTo f (S ∪ {⟨x, true, B₁⟩, ⟨x, true, B₂⟩}) := by
  let ⟨a⟩ := ‹Nonempty α›
  let f : LericoneAssign α := fun _ _ ↦ false
  refine ⟨f, {⟨.eps, false, .or (.var a) (.var a)⟩}, .eps, .var a, .var a, Set.mem_singleton _,
    ?_, ?_⟩
  · simp only [ConformsTo.singleton_iff, LericoneAssign.eval_or, LericoneAssign.eval_var]
    decide
  · simp only [ConformsTo.union_iff, ConformsTo.insert_iff, ConformsTo.singleton_iff,
      LericoneAssign.eval_or, LericoneAssign.eval_var]
    decide

/-! ### Conformity Preservation (Lemma 24) -/

private theorem exists_mem_tripleRuleAdds_of_eval_eq {f : LericoneAssign α}
    {t : SignedTriple α} (heval : f.eval t.seq t.formula = t.sign) :
    ∃ Δ ∈ tripleRuleAdds t, ∀ u ∈ Δ, f.eval u.seq u.formula = u.sign := by
  rcases t with ⟨x, i, φ⟩; dsimp only at heval
  cases φ with
  | var _ => exact ⟨[], by simp, fun _ hu ↦ by cases hu⟩
  | and B₁ B₂ =>
    cases i
    · rcases Bool.and_eq_false_iff.mp heval with h | h
      · exact ⟨[⟨x, false, B₁⟩], by simp, by simp [h]⟩
      · exact ⟨[⟨x, false, B₂⟩], by simp, by simp [h]⟩
    · obtain ⟨h₁, h₂⟩ := Bool.and_eq_true _ _ |>.mp heval
      exact ⟨[⟨x, true, B₁⟩, ⟨x, true, B₂⟩], by simp, by simp [h₁, h₂]⟩
  | or B₁ B₂ =>
    cases i
    · obtain ⟨h₁, h₂⟩ := Bool.or_eq_false_iff.mp heval
      exact ⟨[⟨x, false, B₁⟩, ⟨x, false, B₂⟩], by simp, by simp [h₁, h₂]⟩
    · rcases Bool.or_eq_true _ _ |>.mp heval with h | h
      · exact ⟨[⟨x, true, B₁⟩], by simp, by simp [h]⟩
      · exact ⟨[⟨x, true, B₂⟩], by simp, by simp [h]⟩
  | neg B =>
    cases i
    · simp only [LericoneAssign.eval_neg, Bool.not_eq_false'] at heval
      exact ⟨[⟨.n x, true, B⟩], by simp, by simp [heval]⟩
    · simp only [LericoneAssign.eval_neg, Bool.not_eq_true'] at heval
      exact ⟨[⟨.n x, false, B⟩], by simp, by simp [heval]⟩
  | imp B₁ B₂ =>
    by_cases hx : x = .eps
    · subst hx; cases i
      · simp only [LericoneAssign.eval_imp_eps, Bool.or_eq_false_iff, Bool.not_eq_false'] at heval
        exact ⟨[⟨.c, true, B₁⟩, ⟨.c, false, B₂⟩], by simp, by simp [heval.1, heval.2]⟩
      · simp only [LericoneAssign.eval_imp_eps, Bool.or_eq_true, Bool.not_eq_true'] at heval
        rcases heval with h | h
        · exact ⟨[⟨.c, false, B₁⟩], by simp, by simp [h]⟩
        · exact ⟨[⟨.c, true, B₂⟩], by simp, by simp [h]⟩
    · cases i
      · rw [LericoneAssign.eval_imp_of_ne_eps _ hx] at heval
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at heval
        exact ⟨[⟨.l x, true, B₁⟩, ⟨.r x, false, B₂⟩], by simp [tripleRuleAdds_ne_eps_false_imp hx],
          by simp [heval.1, heval.2]⟩
      · rw [LericoneAssign.eval_imp_of_ne_eps _ hx] at heval
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at heval
        rcases heval with h | h
        · exact ⟨[⟨.l x, false, B₁⟩], by simp [tripleRuleAdds_ne_eps_true_imp hx], by simp [h]⟩
        · exact ⟨[⟨.r x, true, B₂⟩], by simp [tripleRuleAdds_ne_eps_true_imp hx], by simp [h]⟩

/-- For `t ∈ S`, a lericone assignment `f` conforms to `S` if and only if `f` conforms to at least
one `t`-extension of `S`. -/
theorem conformsTo_iff_exists_isTripleExtension {f : LericoneAssign α}
    {S : Set (SignedTriple α)} {t : SignedTriple α} (ht : t ∈ S) :
    ConformsTo f S ↔ ∃ S', IsTripleExtension t S S' ∧ ConformsTo f S' := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, hExt, hf'⟩ ↦ hf'.mono (isTripleExtension_subset hExt)⟩
  obtain ⟨Δ, hΔ, hfΔ⟩ := exists_mem_tripleRuleAdds_of_eval_eq (hf t ht)
  exact ⟨S ∪ {u | u ∈ Δ}, Or.inr ⟨ht, Δ, hΔ, rfl⟩,
    ConformsTo.union_iff.mpr ⟨hf, fun u hu ↦ hfΔ u hu⟩⟩

/-! ### Branch Closure, Tableau Derivability, and Soundness -/

/-- A branch `S` is closed when it contains both `⟨x, true, C⟩` and `⟨x, false, C⟩` for some
lericone sequence `x` and formula `C`. -/
def IsClosedBranch (S : Set (SignedTriple α)) : Prop :=
  ∃ (x : LericoneSeq) (C : RelevantFormula α), ⟨x, true, C⟩ ∈ S ∧ ⟨x, false, C⟩ ∈ S

lemma isClosedBranch_def (S : Set (SignedTriple α)) :
    IsClosedBranch S =
      ∃ (x : LericoneSeq) (C : RelevantFormula α), ⟨x, true, C⟩ ∈ S ∧ ⟨x, false, C⟩ ∈ S := by rfl

@[simp, grind =] theorem isClosedBranch_iff {S : Set (SignedTriple α)} :
    IsClosedBranch S ↔
      ∃ (x : LericoneSeq) (C : RelevantFormula α), ⟨x, true, C⟩ ∈ S ∧ ⟨x, false, C⟩ ∈ S :=
  Iff.rfl

/-- Branch closure is monotone in the branch set. -/
theorem IsClosedBranch.mono {S₁ S₂ : Set (SignedTriple α)} (hsub : S₁ ⊆ S₂)
    (h : IsClosedBranch S₁) : IsClosedBranch S₂ :=
  let ⟨x, C, ht, hf⟩ := h; ⟨x, C, hsub ht, hsub hf⟩

/-- No lericone assignment conforms to a closed branch. -/
theorem not_conformsTo_of_isClosedBranch {S : Set (SignedTriple α)} (h : IsClosedBranch S)
    (f : LericoneAssign α) : ¬ ConformsTo f S := by
  rintro hf; obtain ⟨x, C, ht, hfa⟩ := h
  have h1 := hf _ ht; have h0 := hf _ hfa; rw [h1] at h0; cases h0

/-- The initial tableau branch for a sequent $X \Rightarrow A$, containing
$\langle \varepsilon, 1, B \rangle$ for all $B \in X$ together with
$\langle \varepsilon, 0, A \rangle$. -/
def initialBranch (X : Set (RelevantFormula α)) (A : RelevantFormula α) :
    Set (SignedTriple α) :=
  (fun B ↦ ⟨.eps, true, B⟩) '' X ∪ {⟨.eps, false, A⟩}

lemma initialBranch_def (X : Set (RelevantFormula α)) (A : RelevantFormula α) :
    initialBranch X A = (fun B ↦ ⟨.eps, true, B⟩) '' X ∪ {⟨.eps, false, A⟩} := by rfl

@[simp, grind =] theorem mem_initialBranch_iff {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} {t : SignedTriple α} :
    t ∈ initialBranch X A ↔ (∃ B ∈ X, t = ⟨.eps, true, B⟩) ∨ t = ⟨.eps, false, A⟩ := by
  rw [initialBranch_def, Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
  simp [eq_comm]

/-- Monotonicity of `initialBranch` in the premise set `X`. -/
theorem initialBranch_mono {X₁ X₂ : Set (RelevantFormula α)} (hsub : X₁ ⊆ X₂)
    (A : RelevantFormula α) : initialBranch X₁ A ⊆ initialBranch X₂ A := by
  intro t ht; rw [mem_initialBranch_iff] at ht ⊢
  rcases ht with ⟨B, hB, rfl⟩ | rfl
  · exact Or.inl ⟨B, hsub hB, rfl⟩
  · exact Or.inr rfl

@[simp, grind =] theorem conformsTo_initialBranch_iff {f : LericoneAssign α}
    {X : Set (RelevantFormula α)} {A : RelevantFormula α} :
    ConformsTo f (initialBranch X A) ↔
      (∀ B ∈ X, f.eval .eps B = true) ∧ f.eval .eps A = false := by
  rw [initialBranch_def, ConformsTo.union_iff, ConformsTo.singleton_iff, conformsTo_iff]; simp

/-- A lericone assignment fails to satisfy $X \Rightarrow A$ if and only if it conforms to
`initialBranch X A`. -/
theorem not_satisfies_iff_conformsTo_initialBranch {f : LericoneAssign α}
    {X : Set (RelevantFormula α)} {A : RelevantFormula α} :
    ¬ f.Satisfies X A ↔ ConformsTo f (initialBranch X A) := by
  rw [LericoneAssign.satisfies_iff_forall_eval_eq_true, conformsTo_initialBranch_iff]
  simp only [not_imp, Bool.not_eq_true]

/-- Inductive closure of a tableau starting from branch `S`: either `S` is already closed, or
applying a tableau rule to some `t ∈ S` closes every `t`-extension of `S`. -/
inductive ClosedFrom : Set (SignedTriple α) → Prop where
  /-- Base case: the branch already contains a complementary pair. -/
  | closed {S : Set (SignedTriple α)} : IsClosedBranch S → ClosedFrom S
  /-- Rule step: every `t`-extension of `S` for some `t ∈ S` eventually closes. -/
  | step {S : Set (SignedTriple α)} (t : SignedTriple α) (ht : t ∈ S)
      (h : ∀ S', IsTripleExtension t S S' → ClosedFrom S') : ClosedFrom S

/-- `ClosedFrom` is monotone in the branch set. -/
theorem ClosedFrom.mono {S₁ S₂ : Set (SignedTriple α)} (hsub : S₁ ⊆ S₂) (h : ClosedFrom S₁) :
    ClosedFrom S₂ := by
  induction h generalizing S₂ with
  | closed hc => exact .closed (hc.mono hsub)
  | step t ht _ ih =>
    refine .step t (hsub ht) fun S₂' hExt₂ ↦ ?_
    obtain ⟨Δ, hΔ, rfl⟩ := (isTripleExtension_iff_of_mem (hsub ht)).mp hExt₂
    exact ih _ (Or.inr ⟨ht, Δ, hΔ, rfl⟩) (Set.union_subset_union_left _ hsub)

/-- Tableau derivability $X \vdash A$ in $\mathbf{CLV}$: the initial branch for $X \Rightarrow A$
eventually closes. -/
def TableauProves (X : Set (RelevantFormula α)) (A : RelevantFormula α) : Prop :=
  ClosedFrom (initialBranch X A)

lemma tableauProves_def (X : Set (RelevantFormula α)) (A : RelevantFormula α) :
    TableauProves X A = ClosedFrom (initialBranch X A) := by rfl

theorem tableauProves_iff {X : Set (RelevantFormula α)} {A : RelevantFormula α} :
    TableauProves X A ↔ ClosedFrom (initialBranch X A) := Iff.rfl

/-- Monotonicity of `TableauProves` in the premise set `X`. -/
theorem tableauProves_mono {X₁ X₂ : Set (RelevantFormula α)} (hsub : X₁ ⊆ X₂)
    {A : RelevantFormula α} (h : TableauProves X₁ A) : TableauProves X₂ A :=
  h.mono (initialBranch_mono hsub A)

/-- No lericone assignment conforms to a branch from which a closed tableau can be built. -/
theorem not_conformsTo_of_closedFrom {S : Set (SignedTriple α)} (h : ClosedFrom S)
    (f : LericoneAssign α) : ¬ ConformsTo f S := by
  induction h with
  | closed hc => exact not_conformsTo_of_isClosedBranch hc f
  | step t ht _ ih =>
    intro hf
    obtain ⟨S', hExt, hf'⟩ := (conformsTo_iff_exists_isTripleExtension ht).mp hf
    exact ih S' hExt hf'

/-- Soundness of the $\mathbf{CLV}$ tableau calculus: if $X \vdash A$, then
$X \vDash_{\mathsf{LRCN}} A$. -/
theorem lericoneEntails_of_tableauProves {X : Set (RelevantFormula α)} {A : RelevantFormula α}
    (h : TableauProves X A) : LericoneEntails X A := fun f ↦ by
  by_contra hns
  exact not_conformsTo_of_closedFrom h f (not_satisfies_iff_conformsTo_initialBranch.mp hns)

/-! ### Saturation, Complete Tableaux, Compactness, and Completeness -/

/-- A set of signed triples `S` is saturated when for every `t ∈ S`, `S` contains at least one
`t`-extension of `S`. -/
def IsSaturated (S : Set (SignedTriple α)) : Prop :=
  ∀ t ∈ S, ∃ S', IsTripleExtension t S S' ∧ S' ⊆ S

lemma isSaturated_def (S : Set (SignedTriple α)) :
    IsSaturated S = ∀ t ∈ S, ∃ S', IsTripleExtension t S S' ∧ S' ⊆ S := by rfl

theorem isSaturated_iff {S : Set (SignedTriple α)} :
    IsSaturated S ↔ ∀ t ∈ S, ∃ S', IsTripleExtension t S S' ∧ S' ⊆ S := Iff.rfl

/-- Characterization of saturation directly via `tripleRuleAdds`. -/
theorem isSaturated_iff_tripleRuleAdds {S : Set (SignedTriple α)} :
    IsSaturated S ↔ ∀ t ∈ S, ∃ Δ ∈ tripleRuleAdds t, ∀ u ∈ Δ, u ∈ S := by
  refine ⟨fun hsat t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨S', hExt, hsub⟩ := hsat t ht
    obtain ⟨Δ, hΔ, rfl⟩ := (isTripleExtension_iff_of_mem ht).mp hExt
    exact ⟨Δ, hΔ, fun u hu ↦ hsub (Set.mem_union_right S hu)⟩
  · obtain ⟨Δ, hΔ, hsub⟩ := h t ht
    exact ⟨S ∪ {u | u ∈ Δ}, Or.inr ⟨ht, Δ, hΔ, rfl⟩, Set.union_subset Set.Subset.rfl hsub⟩

/-- Positive conjunction saturation extraction. -/
theorem IsSaturated.mem_true_and {S : Set (SignedTriple α)} (hsat : IsSaturated S)
    {x : LericoneSeq} {B₁ B₂ : RelevantFormula α} (h : ⟨x, true, .and B₁ B₂⟩ ∈ S) :
    ⟨x, true, B₁⟩ ∈ S ∧ ⟨x, true, B₂⟩ ∈ S := by
  obtain ⟨Δ, hΔ, hsub⟩ := isSaturated_iff_tripleRuleAdds.mp hsat _ h
  simp only [tripleRuleAdds_true_and, List.mem_singleton] at hΔ; subst hΔ
  exact ⟨hsub _ (by simp), hsub _ (by simp)⟩

/-- Negative conjunction saturation extraction. -/
theorem IsSaturated.mem_false_and {S : Set (SignedTriple α)} (hsat : IsSaturated S)
    {x : LericoneSeq} {B₁ B₂ : RelevantFormula α} (h : ⟨x, false, .and B₁ B₂⟩ ∈ S) :
    ⟨x, false, B₁⟩ ∈ S ∨ ⟨x, false, B₂⟩ ∈ S := by
  obtain ⟨Δ, hΔ, hsub⟩ := isSaturated_iff_tripleRuleAdds.mp hsat _ h
  simp only [tripleRuleAdds_false_and, List.mem_cons, List.not_mem_nil, or_false] at hΔ
  rcases hΔ with rfl | rfl <;> [exact Or.inl (hsub _ (by simp)); exact Or.inr (hsub _ (by simp))]

/-- Positive disjunction saturation extraction. -/
theorem IsSaturated.mem_true_or {S : Set (SignedTriple α)} (hsat : IsSaturated S)
    {x : LericoneSeq} {B₁ B₂ : RelevantFormula α} (h : ⟨x, true, .or B₁ B₂⟩ ∈ S) :
    ⟨x, true, B₁⟩ ∈ S ∨ ⟨x, true, B₂⟩ ∈ S := by
  obtain ⟨Δ, hΔ, hsub⟩ := isSaturated_iff_tripleRuleAdds.mp hsat _ h
  simp only [tripleRuleAdds_true_or, List.mem_cons, List.not_mem_nil, or_false] at hΔ
  rcases hΔ with rfl | rfl <;> [exact Or.inl (hsub _ (by simp)); exact Or.inr (hsub _ (by simp))]

/-- Negative disjunction saturation extraction. -/
theorem IsSaturated.mem_false_or {S : Set (SignedTriple α)} (hsat : IsSaturated S)
    {x : LericoneSeq} {B₁ B₂ : RelevantFormula α} (h : ⟨x, false, .or B₁ B₂⟩ ∈ S) :
    ⟨x, false, B₁⟩ ∈ S ∧ ⟨x, false, B₂⟩ ∈ S := by
  obtain ⟨Δ, hΔ, hsub⟩ := isSaturated_iff_tripleRuleAdds.mp hsat _ h
  simp only [tripleRuleAdds_false_or, List.mem_singleton] at hΔ; subst hΔ
  exact ⟨hsub _ (by simp), hsub _ (by simp)⟩

/-- Positive negation saturation extraction. -/
theorem IsSaturated.mem_true_neg {S : Set (SignedTriple α)} (hsat : IsSaturated S)
    {x : LericoneSeq} {B : RelevantFormula α} (h : ⟨x, true, .neg B⟩ ∈ S) :
    ⟨.n x, false, B⟩ ∈ S := by
  obtain ⟨Δ, hΔ, hsub⟩ := isSaturated_iff_tripleRuleAdds.mp hsat _ h
  simp only [tripleRuleAdds_true_neg, List.mem_singleton] at hΔ; subst hΔ
  exact hsub _ (by simp)

/-- Negative negation saturation extraction. -/
theorem IsSaturated.mem_false_neg {S : Set (SignedTriple α)} (hsat : IsSaturated S)
    {x : LericoneSeq} {B : RelevantFormula α} (h : ⟨x, false, .neg B⟩ ∈ S) :
    ⟨.n x, true, B⟩ ∈ S := by
  obtain ⟨Δ, hΔ, hsub⟩ := isSaturated_iff_tripleRuleAdds.mp hsat _ h
  simp only [tripleRuleAdds_false_neg, List.mem_singleton] at hΔ; subst hΔ
  exact hsub _ (by simp)

/-- Positive conditional saturation extraction at $\varepsilon$. -/
theorem IsSaturated.mem_eps_true_imp {S : Set (SignedTriple α)} (hsat : IsSaturated S)
    {B₁ B₂ : RelevantFormula α} (h : ⟨.eps, true, .imp B₁ B₂⟩ ∈ S) :
    ⟨.c, false, B₁⟩ ∈ S ∨ ⟨.c, true, B₂⟩ ∈ S := by
  obtain ⟨Δ, hΔ, hsub⟩ := isSaturated_iff_tripleRuleAdds.mp hsat _ h
  simp only [tripleRuleAdds_eps_true_imp, List.mem_cons, List.not_mem_nil, or_false] at hΔ
  rcases hΔ with rfl | rfl <;> [exact Or.inl (hsub _ (by simp)); exact Or.inr (hsub _ (by simp))]

/-- Negative conditional saturation extraction at $\varepsilon$. -/
theorem IsSaturated.mem_eps_false_imp {S : Set (SignedTriple α)} (hsat : IsSaturated S)
    {B₁ B₂ : RelevantFormula α} (h : ⟨.eps, false, .imp B₁ B₂⟩ ∈ S) :
    ⟨.c, true, B₁⟩ ∈ S ∧ ⟨.c, false, B₂⟩ ∈ S := by
  obtain ⟨Δ, hΔ, hsub⟩ := isSaturated_iff_tripleRuleAdds.mp hsat _ h
  simp only [tripleRuleAdds_eps_false_imp, List.mem_singleton] at hΔ; subst hΔ
  exact ⟨hsub _ (by simp), hsub _ (by simp)⟩

/-- Positive conditional saturation extraction at $\overline{x} \neq \varepsilon$. -/
theorem IsSaturated.mem_ne_eps_true_imp {S : Set (SignedTriple α)} (hsat : IsSaturated S)
    {x : LericoneSeq} (hx : x ≠ .eps) {B₁ B₂ : RelevantFormula α}
    (h : ⟨x, true, .imp B₁ B₂⟩ ∈ S) :
    ⟨.l x, false, B₁⟩ ∈ S ∨ ⟨.r x, true, B₂⟩ ∈ S := by
  obtain ⟨Δ, hΔ, hsub⟩ := isSaturated_iff_tripleRuleAdds.mp hsat _ h
  rw [tripleRuleAdds_ne_eps_true_imp hx] at hΔ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hΔ
  rcases hΔ with rfl | rfl <;> [exact Or.inl (hsub _ (by simp)); exact Or.inr (hsub _ (by simp))]

/-- Negative conditional saturation extraction at $\overline{x} \neq \varepsilon$. -/
theorem IsSaturated.mem_ne_eps_false_imp {S : Set (SignedTriple α)} (hsat : IsSaturated S)
    {x : LericoneSeq} (hx : x ≠ .eps) {B₁ B₂ : RelevantFormula α}
    (h : ⟨x, false, .imp B₁ B₂⟩ ∈ S) :
    ⟨.l x, true, B₁⟩ ∈ S ∧ ⟨.r x, false, B₂⟩ ∈ S := by
  obtain ⟨Δ, hΔ, hsub⟩ := isSaturated_iff_tripleRuleAdds.mp hsat _ h
  rw [tripleRuleAdds_ne_eps_false_imp hx] at hΔ
  simp only [List.mem_singleton] at hΔ; subst hΔ
  exact ⟨hsub _ (by simp), hsub _ (by simp)⟩

/-- A tableau (represented as its set of branches) is complete when every branch is saturated. -/
def IsCompleteTableau (T : Set (Set (SignedTriple α))) : Prop := ∀ B ∈ T, IsSaturated B

lemma isCompleteTableau_def (T : Set (Set (SignedTriple α))) :
    IsCompleteTableau T = ∀ B ∈ T, IsSaturated B := by rfl

@[simp, grind =] theorem isCompleteTableau_iff {T : Set (Set (SignedTriple α))} :
    IsCompleteTableau T ↔ ∀ B ∈ T, IsSaturated B := Iff.rfl

/-- Compactness of `ClosedFrom`: any closed tableau starting from `S` already closes from a finite
subset of `S`. -/
theorem exists_finset_subset_of_closedFrom {S : Set (SignedTriple α)} (h : ClosedFrom S) :
    ∃ F : Finset (SignedTriple α), (↑F : Set (SignedTriple α)) ⊆ S ∧
      ClosedFrom (↑F : Set (SignedTriple α)) := by
  classical
  induction h with
  | closed hc =>
    obtain ⟨x, C, ht, hfa⟩ := hc
    refine ⟨{⟨x, true, C⟩, ⟨x, false, C⟩}, ?_, .closed ⟨x, C, by simp, by simp⟩⟩
    intro u hu
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl <;> assumption
  | @step S t ht _ ih =>
    let F_of (Δ : List (SignedTriple α)) : Finset (SignedTriple α) :=
      if hΔ : Δ ∈ tripleRuleAdds t then
        (ih (S ∪ {u | u ∈ Δ}) (Or.inr ⟨ht, Δ, hΔ, rfl⟩)).choose
      else ∅
    have hF_spec : ∀ Δ ∈ tripleRuleAdds t,
        (↑(F_of Δ) : Set (SignedTriple α)) ⊆ S ∪ {u | u ∈ Δ} ∧
        ClosedFrom (↑(F_of Δ) : Set (SignedTriple α)) := fun Δ hΔ ↦ by
      simp only [F_of, hΔ, ↓reduceDIte]
      exact (ih (S ∪ {u | u ∈ Δ}) (Or.inr ⟨ht, Δ, hΔ, rfl⟩)).choose_spec
    let G : Finset (SignedTriple α) :=
      insert t ((tripleRuleAdds t).toFinset.biUnion fun Δ ↦ (F_of Δ).filter (· ∈ S))
    refine ⟨G, ?_, ?_⟩
    · intro u hu
      simp only [G, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_biUnion,
        List.mem_toFinset, Finset.mem_filter] at hu
      rcases hu with rfl | ⟨_, _, _, huS⟩ <;> assumption
    · have htG : t ∈ (↑G : Set (SignedTriple α)) := by simp [G]
      refine .step t htG fun S' hExt ↦ ?_
      obtain ⟨Δ, hΔ, rfl⟩ := (isTripleExtension_iff_of_mem htG).mp hExt
      refine (hF_spec Δ hΔ).2.mono fun u hu ↦ ?_
      rcases (hF_spec Δ hΔ).1 hu with huS | huΔ
      · refine Set.mem_union_left _ ?_
        simp only [G, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_biUnion,
          List.mem_toFinset, Finset.mem_filter]
        exact Or.inr ⟨Δ, hΔ, hu, huS⟩
      · exact Set.mem_union_right _ huΔ

private theorem exists_mem_chain_superset_finset {ι : Type u} {c : Set (Set ι)}
    (hc : IsChain (· ⊆ ·) c) (hcne : c.Nonempty) (F : Finset ι)
    (hF : (↑F : Set ι) ⊆ ⋃₀ c) : ∃ S ∈ c, (↑F : Set ι) ⊆ S := by
  classical
  induction F using Finset.induction_on with
  | empty => obtain ⟨S, hSc⟩ := hcne; exact ⟨S, hSc, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨S₁, hS₁, hsS₁⟩ := ih (Set.Subset.trans (by simp) hF)
    obtain ⟨S₂, hS₂, haS₂⟩ :=
      Set.mem_sUnion.mp (hF (Finset.mem_coe.mpr (Finset.mem_insert_self a s)))
    rcases hc.total hS₁ hS₂ with h12 | h21
    · exact ⟨S₂, hS₂, by rw [Finset.coe_insert]; exact Set.insert_subset haS₂ (hsS₁.trans h12)⟩
    · exact ⟨S₁, hS₁, by rw [Finset.coe_insert]; exact Set.insert_subset (h21 haS₂) hsS₁⟩

/-- Any non-closing branch `S₀` extends to an open saturated branch `B ⊇ S₀`. -/
theorem exists_open_saturated_superset {S₀ : Set (SignedTriple α)} (hopen : ¬ ClosedFrom S₀) :
    ∃ B : Set (SignedTriple α), S₀ ⊆ B ∧ ¬ IsClosedBranch B ∧ IsSaturated B := by
  let 𝒞 : Set (Set (SignedTriple α)) := {S | S₀ ⊆ S ∧ ¬ ClosedFrom S}
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ 𝒞, ∀ S ∈ c, S ⊆ ub := by
    intro c hc𝒞 hch hcne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ hS ↦ Set.subset_sUnion_of_mem hS⟩
    · obtain ⟨S, hSc⟩ := hcne; exact Set.Subset.trans (hc𝒞 hSc).1 (Set.subset_sUnion_of_mem hSc)
    · intro hU
      obtain ⟨F, hFsub, hFcl⟩ := exists_finset_subset_of_closedFrom hU
      obtain ⟨S, hSc, hFS⟩ := exists_mem_chain_superset_finset hch hcne F hFsub
      exact (hc𝒞 hSc).2 (hFcl.mono hFS)
  obtain ⟨B, hS₀B, hmax⟩ := zorn_subset_nonempty 𝒞 hchain S₀ ⟨Set.Subset.rfl, hopen⟩
  have hB𝒞 : B ∈ 𝒞 := hmax.prop
  refine ⟨B, hS₀B, fun hcl ↦ hB𝒞.2 (.closed hcl), fun t ht ↦ ?_⟩
  by_contra hnsat; push Not at hnsat
  exact hB𝒞.2 <| .step t ht fun S' hExt ↦ by
    by_contra hnotcl
    have hS'𝒞 : S' ∈ 𝒞 := ⟨Set.Subset.trans hS₀B (isTripleExtension_subset hExt), hnotcl⟩
    exact hnsat S' hExt (hmax.le_of_ge hS'𝒞 (isTripleExtension_subset hExt))

/-- Canonical lericone assignment induced by a branch `B`: $f_B(\overline{x}, p) = 1$ iff
$\langle \overline{x}, 1, p \rangle \in B$. -/
noncomputable def branchAssign (B : Set (SignedTriple α)) : LericoneAssign α :=
  fun x p ↦ by classical exact decide (⟨x, true, .var p⟩ ∈ B)

lemma branchAssign_def (B : Set (SignedTriple α)) :
    branchAssign B = fun x p ↦ by classical exact decide (⟨x, true, .var p⟩ ∈ B) := by rfl

@[simp, grind =] theorem branchAssign_apply_eq_true_iff {B : Set (SignedTriple α)}
    {x : LericoneSeq} {p : α} : branchAssign B x p = true ↔ ⟨x, true, .var p⟩ ∈ B := by
  classical simp [branchAssign_def]

@[simp, grind =] theorem branchAssign_apply_eq_false_iff {B : Set (SignedTriple α)}
    {x : LericoneSeq} {p : α} : branchAssign B x p = false ↔ ⟨x, true, .var p⟩ ∉ B := by
  classical simp [branchAssign_def]

/-- Truth lemma for open saturated branches: if `B` is open and saturated, then `branchAssign B`
agrees with the sign of every triple in `B`. -/
theorem branchAssign_eval_of_mem {B : Set (SignedTriple α)} (hopen : ¬ IsClosedBranch B)
    (hsat : IsSaturated B) {t : SignedTriple α} (ht : t ∈ B) :
    (branchAssign B).eval t.seq t.formula = t.sign := by
  rcases t with ⟨x, i, C⟩; dsimp only
  induction C generalizing x i with
  | var p =>
    cases i
    · rw [LericoneAssign.eval_var, branchAssign_apply_eq_false_iff]
      exact fun htrue ↦ hopen ⟨x, .var p, htrue, ht⟩
    · rw [LericoneAssign.eval_var, branchAssign_apply_eq_true_iff]; exact ht
  | and B₁ B₂ ih₁ ih₂ =>
    cases i
    · rcases hsat.mem_false_and ht with h | h
      · simp [ih₁ _ _ h]
      · simp [ih₂ _ _ h]
    · obtain ⟨h₁, h₂⟩ := hsat.mem_true_and ht; simp [ih₁ _ _ h₁, ih₂ _ _ h₂]
  | or B₁ B₂ ih₁ ih₂ =>
    cases i
    · obtain ⟨h₁, h₂⟩ := hsat.mem_false_or ht; simp [ih₁ _ _ h₁, ih₂ _ _ h₂]
    · rcases hsat.mem_true_or ht with h | h
      · simp [ih₁ _ _ h]
      · simp [ih₂ _ _ h]
  | neg C ih =>
    cases i
    · simp [ih _ _ (hsat.mem_false_neg ht)]
    · simp [ih _ _ (hsat.mem_true_neg ht)]
  | imp B₁ B₂ ih₁ ih₂ =>
    by_cases hx : x = .eps
    · subst hx; cases i
      · obtain ⟨h₁, h₂⟩ := hsat.mem_eps_false_imp ht; simp [ih₁ _ _ h₁, ih₂ _ _ h₂]
      · rcases hsat.mem_eps_true_imp ht with h | h
        · simp [ih₁ _ _ h]
        · simp [ih₂ _ _ h]
    · rw [LericoneAssign.eval_imp_of_ne_eps _ hx]; cases i
      · obtain ⟨h₁, h₂⟩ := hsat.mem_ne_eps_false_imp hx ht; simp [ih₁ _ _ h₁, ih₂ _ _ h₂]
      · rcases hsat.mem_ne_eps_true_imp hx ht with h | h
        · simp [ih₁ _ _ h]
        · simp [ih₂ _ _ h]

/-- Every open saturated branch `B` is conformed to by `branchAssign B`. -/
theorem conformsTo_branchAssign {B : Set (SignedTriple α)} (hopen : ¬ IsClosedBranch B)
    (hsat : IsSaturated B) : ConformsTo (branchAssign B) B :=
  fun _ ht ↦ branchAssign_eval_of_mem hopen hsat ht

/-- Completeness of the $\mathbf{CLV}$ tableau calculus (contrapositive form): if $X \not\vdash A$,
then $X \not\vDash_{\mathsf{LRCN}} A$. -/
theorem not_lericoneEntails_of_not_tableauProves {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} (h : ¬ TableauProves X A) : ¬ LericoneEntails X A := by
  obtain ⟨B, hsub, hopen, hsat⟩ := exists_open_saturated_superset h
  have hconf : ConformsTo (branchAssign B) (initialBranch X A) :=
    (conformsTo_branchAssign hopen hsat).mono hsub
  intro hent
  exact (not_satisfies_iff_conformsTo_initialBranch.mpr hconf) (hent (branchAssign B))

/-- Completeness of the $\mathbf{CLV}$ tableau calculus: if $X \vDash_{\mathsf{LRCN}} A$, then
$X \vdash A$. -/
theorem tableauProves_of_lericoneEntails {X : Set (RelevantFormula α)} {A : RelevantFormula α}
    (h : LericoneEntails X A) : TableauProves X A := by
  by_contra hnt; exact not_lericoneEntails_of_not_tableauProves hnt h

/-- Soundness and completeness of the $\mathbf{CLV}$ tableau calculus: $X \vdash A$ if and only if
$X \vDash_{\mathsf{LRCN}} A$. -/
theorem tableauProves_iff_lericoneEntails {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} : TableauProves X A ↔ LericoneEntails X A :=
  ⟨lericoneEntails_of_tableauProves, tableauProves_of_lericoneEntails⟩

end Papers.arxiv_2409_08942
