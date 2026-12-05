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

public import Papers.arxiv_2409_08942.Tableaux
public import Papers.arxiv_2409_08942.FaithfulCLV
import Mathlib.Data.Finset.Dedup
import Mathlib.Order.Zorn

/-!
# Tableaux for Faithful Classical Lericone Consequence

Tableau calculus with the Faithfulness Rule ($\vdash^\sim$), alternative closure calculi
($\vdash^\sim_2$ and its $\tilde{t}$-normalized counterpart $\vdash^\sim_{\mathrm{norm}}$),
faithful branch closures, soundness, and completeness for $\vDash_{\mathsf{LRCN}^\sim}$ under
standard Lean axioms.

## Main declarations

- `reflTransGen_faithfulStep_faithfulReduct`, `FaithfulClosedFrom`, `TableauProvesFaithful`.
- `IsFaithfullyClosedBranch`, `FaithfulClosedFrom2`, `TableauProvesFaithful2`,
  `IsNormClosedBranch`, `FaithfulClosedFromNorm2`, `TableauProvesFaithfulNorm2`.
- `tableauProvesFaithful_of_tableauProvesFaithful2`,
  `exists_tableauProvesFaithful_not_tableauProvesFaithful2`,
  `not_conformsTo_of_isFaithfullyClosedBranch`, `faithfulLericoneEntails_of_tableauProvesFaithful`,
  `faithfulLericoneEntails_of_tableauProvesFaithfulNorm2`.
- `signedAtoms`, `exists_findFaithfulCounterexample_counterexample`,
  `exists_isFaithful_eval_eq_of_faithfulNorm_consistent`.
- `faithfulClosure`, `IsFaithfulSaturated`,
  `not_isClosedBranch_faithfulClosure_of_isFaithfulSaturated`.
- `faithfulBranchAssign`, `isFaithful_faithfulBranchAssign`,
  `not_faithfulLericoneEntails_of_not_tableauProvesFaithful`,
  `tableauProvesFaithful_iff_faithfulLericoneEntails`,
  `tableauProvesFaithfulNorm2_iff_faithfulLericoneEntails`,
  `tableauProvesFaithful_iff_tableauProvesFaithfulNorm2`.

## Source correspondence

Formalizes Section 5.2 (Tableaux for Faithful $\mathbf{CLV}$) of Shawn Standefer, Shay Allen
Logan, and Thomas Macaulay Ferguson, *Topics, Non-Uniform Substitutions, and Variable Sharing*
(`arXiv:2409.08942v1`, `main.tex`, lines 1075–1206):

- Faithfulness Rule, $\vdash^\sim$, and $\vdash^\sim_2$ (`main.tex` lines 1079–1105):
  `FaithfulClosedFrom`, `TableauProvesFaithful`, `IsFaithfullyClosedBranch`,
  `FaithfulClosedFrom2`, `TableauProvesFaithful2`.
- Definition 28 & Lemma 25 (, `main.tex` lines 1106–1114):
  `LericoneSeq.faithfulReduct` and `faithfulEquiv_iff_faithfulReduct_eq` (from
  `FaithfulLericones.lean`), together with `reflTransGen_faithfulStep_faithfulReduct`.
- Lemma 26 (, `main.tex` lines 1118–1126):
  `tableauProvesFaithful_of_tableauProvesFaithful2`,
  `exists_tableauProvesFaithful_not_tableauProvesFaithful2`, and repaired equivalence
  `tableauProvesFaithful_iff_tableauProvesFaithfulNorm2`.
- Lemma 27 (, `main.tex` lines 1128–1134) & Theorem 10
  (`main.tex` lines 1138–1144): `not_conformsTo_of_isFaithfullyClosedBranch`,
  `not_conformsTo_of_faithfulClosedFrom`, `faithfulLericoneEntails_of_tableauProvesFaithful`.
- Definition 29 & Lemma 28 (, `main.tex` lines 1148–1164):
  `LericoneAssign.IsAtomicallyFaithful` and `exists_isAtomicallyFaithful_not_isFaithful` (from
  `FaithfulCLV.lean`).
- Lemma 29 (, `main.tex` lines 1166–1183):
  `signedAtoms`, `exists_findFaithfulCounterexample_counterexample`, and repaired
  `exists_isFaithful_eval_eq_of_faithfulNorm_consistent`.
- Definition 30 & Lemma 30 (`main.tex` lines 1185–1195): `faithfulClosure`, `IsFaithfulSaturated`,
  `not_isClosedBranch_faithfulClosure_of_isFaithfulSaturated`.
- Theorem 11 (`main.tex` lines 1199–1205): `faithfulBranchAssign`,
  `not_faithfulLericoneEntails_of_not_tableauProvesFaithful`,
  `tableauProvesFaithful_of_faithfulLericoneEntails`,
  `tableauProvesFaithful_iff_faithfulLericoneEntails`.

## Formalization Notes

- Section 5.2, Lemma 26 (, `main.tex` lines 1118–1126):
  $X \vdash^\sim_2 A$ implies $X \vdash^\sim A$ (`tableauProvesFaithful_of_tableauProvesFaithful2`),
  but the converse fails on $X = \emptyset$, $A = \neg\neg(p \to p)$ over any nonempty variable
  carrier (`exists_tableauProvesFaithful_not_tableauProvesFaithful2`), because $\langle nn, 0,
  p \to p \rangle$ expands under $\vdash^\sim_2$ to $\langle lnn, 1, p \rangle$ and
  $\langle rnn, 0, p \rangle$ with $lnn \not\sim rnn$. Closing modulo $\tilde{t}$
  (`TableauProvesFaithfulNorm2`) restores the exact equivalence
  (`tableauProvesFaithful_iff_tableauProvesFaithfulNorm2`).
- Section 5.2, Lemma 28 (, `main.tex` lines 1152–1164): atomic
  faithfulness does not imply full faithfulness (`exists_isAtomicallyFaithful_not_isFaithful` in
  `FaithfulCLV.lean`).
- Section 5.2, Lemma 29 (, `main.tex` lines
  1166–1183): atomic faithfulness on $\mathsf{At}(X)$ does not guarantee a faithful extension
  preserving $f(\varepsilon, B)$ on $X = \{\neg\neg(p \to p)\}$
  (`exists_findFaithfulCounterexample_counterexample`). Requiring consistency modulo $\tilde{t}$ on
  $\mathsf{At}(X)$ repairs the statement (`exists_isFaithful_eval_eq_of_faithfulNorm_consistent`).
-/

public section

universe u

namespace Papers.arxiv_2409_08942

open RelevantLogic RelevantLogic.RelevantFormula

variable {α : Type u}

/-! ### Multi-Step Faithful Reduction and Faithful Tableau Derivability -/

private theorem reflTransGen_faithfulStep_l {s t : LericoneSeq}
    (h : Relation.ReflTransGen FaithfulStep s t) :
    Relation.ReflTransGen FaithfulStep (.l s) (.l t) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.l

private theorem reflTransGen_faithfulStep_r {s t : LericoneSeq}
    (h : Relation.ReflTransGen FaithfulStep s t) :
    Relation.ReflTransGen FaithfulStep (.r s) (.r t) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.r

private theorem reflTransGen_faithfulStep_n {s t : LericoneSeq}
    (h : Relation.ReflTransGen FaithfulStep s t) :
    Relation.ReflTransGen FaithfulStep (.n s) (.n t) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.n

/-- Every lericone sequence `s` reduces to its canonical faithful reduct `s.faithfulReduct` in
finitely many single `nn`-elision steps (`FaithfulStep`). -/
theorem reflTransGen_faithfulStep_faithfulReduct (s : LericoneSeq) :
    Relation.ReflTransGen FaithfulStep s s.faithfulReduct := by
  induction s with
  | eps | c => exact .refl
  | l _ ih => exact reflTransGen_faithfulStep_l ih
  | r _ ih => exact reflTransGen_faithfulStep_r ih
  | n t ih =>
    rw [LericoneSeq.faithfulReduct_n]
    have h₁ : Relation.ReflTransGen FaithfulStep (.n t) (.n t.faithfulReduct) :=
      reflTransGen_faithfulStep_n ih
    cases ht : t.faithfulReduct with
    | eps | c | l _ | r _ => simpa [ht] using h₁
    | n u =>
      have h₂ : Relation.ReflTransGen FaithfulStep (.n t) (.n (.n u)) := by simpa [ht] using h₁
      exact h₂.tail (FaithfulStep.head u)

/-- Finite closed tableau tree rooted at `S` in the calculus with the Faithfulness Rule. -/
inductive FaithfulClosedFrom : Set (SignedTriple α) → Prop
  /-- A branch already containing $\langle \overline{x}, 1, C \rangle$ and
  $\langle \overline{x}, 0, C \rangle$ is closed. -/
  | closed {S : Set (SignedTriple α)} : IsClosedBranch S → FaithfulClosedFrom S
  /-- Apply a regular tableau rule to `t ∈ S`; every `t`-extension must close. -/
  | step {S : Set (SignedTriple α)} (t : SignedTriple α) (ht : t ∈ S)
      (h : ∀ S', IsTripleExtension t S S' → FaithfulClosedFrom S') : FaithfulClosedFrom S
  /-- Apply the Faithfulness Rule to `t ∈ S` along `FaithfulStep t.seq y`. -/
  | faithfulStep {S : Set (SignedTriple α)} (t : SignedTriple α) (ht : t ∈ S)
      {y : LericoneSeq} (hxy : FaithfulStep t.seq y)
      (h : FaithfulClosedFrom (insert ⟨y, t.sign, t.formula⟩ S)) : FaithfulClosedFrom S

private lemma isTripleExtension_step_mono {P : Set (SignedTriple α) → Prop}
    {S₁ S₂ : Set (SignedTriple α)} (hsub : S₁ ⊆ S₂) {t : SignedTriple α} (ht : t ∈ S₁)
    (ih : ∀ S', IsTripleExtension t S₁ S' → ∀ S₂', S' ⊆ S₂' → P S₂') :
    ∀ S', IsTripleExtension t S₂ S' → P S' := by
  intro S' hExt
  obtain ⟨Δ, hΔ, rfl⟩ := (isTripleExtension_iff_of_mem (hsub ht)).mp hExt
  exact ih _ ((isTripleExtension_iff_of_mem ht).mpr ⟨Δ, hΔ, rfl⟩) _
    (Set.union_subset_union_left _ hsub)

/-- Monotonicity of `FaithfulClosedFrom` under branch enlargement. -/
theorem FaithfulClosedFrom.mono {S₁ S₂ : Set (SignedTriple α)} (hsub : S₁ ⊆ S₂)
    (h : FaithfulClosedFrom S₁) : FaithfulClosedFrom S₂ := by
  induction h generalizing S₂ with
  | closed hc => exact .closed (hc.mono hsub)
  | step t ht _ ih => exact .step t (hsub ht) (isTripleExtension_step_mono hsub ht ih)
  | faithfulStep t ht hxy _ ih =>
    exact .faithfulStep t (hsub ht) hxy (ih (Set.insert_subset_insert hsub))

/-- Every ordinary closed tableau is also a faithful closed tableau. -/
theorem FaithfulClosedFrom.of_closedFrom {S : Set (SignedTriple α)} (h : ClosedFrom S) :
    FaithfulClosedFrom S := by
  induction h with
  | closed hc => exact .closed hc
  | step t ht _ ih => exact .step t ht ih

/-- Multi-step Faithfulness Rule closure along `Relation.ReflTransGen FaithfulStep`. -/
theorem FaithfulClosedFrom.of_reflTransGen_faithfulStep {S : Set (SignedTriple α)}
    {x y : LericoneSeq} {i : Bool} {C : RelevantFormula α}
    (hx : ⟨x, i, C⟩ ∈ S) (hxy : Relation.ReflTransGen FaithfulStep x y)
    (h : FaithfulClosedFrom (insert ⟨y, i, C⟩ S)) : FaithfulClosedFrom S := by
  induction hxy generalizing S with
  | refl =>
    have heq : insert (⟨x, i, C⟩ : SignedTriple α) S = S := Set.insert_eq_of_mem hx
    rwa [heq] at h
  | @tail b d _ hbd ih =>
    refine ih hx ?_
    refine .faithfulStep ⟨b, i, C⟩ (Set.mem_insert _ S) hbd ?_
    exact h.mono (fun u hu ↦ by
      rcases Set.mem_insert_iff.mp hu with rfl | huS
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ huS))

/-- Faithful tableau derivability $X \vdash^\sim A$. -/
def TableauProvesFaithful (X : Set (RelevantFormula α)) (A : RelevantFormula α) : Prop :=
  FaithfulClosedFrom (initialBranch X A)

lemma tableauProvesFaithful_def (X : Set (RelevantFormula α)) (A : RelevantFormula α) :
    TableauProvesFaithful X A = FaithfulClosedFrom (initialBranch X A) := by rfl

theorem tableauProvesFaithful_iff {X : Set (RelevantFormula α)} {A : RelevantFormula α} :
    TableauProvesFaithful X A ↔ FaithfulClosedFrom (initialBranch X A) := Iff.rfl

/-- Monotonicity of `TableauProvesFaithful` in the premise set. -/
theorem tableauProvesFaithful_mono {X₁ X₂ : Set (RelevantFormula α)} (hsub : X₁ ⊆ X₂)
    {A : RelevantFormula α} (h : TableauProvesFaithful X₁ A) : TableauProvesFaithful X₂ A :=
  h.mono (initialBranch_mono hsub A)

/-! ### Alternative Closure Calculi ($\vdash^\sim_2$ and $\vdash^\sim_{\mathrm{norm}}$) -/

/-- A branch is faithfully closed (for $\vdash^\sim_2$) when it contains
$\langle \overline{x}, 1, C \rangle$ and $\langle \overline{y}, 0, C \rangle$ with
$\overline{x} \sim \overline{y}$. -/
def IsFaithfullyClosedBranch (S : Set (SignedTriple α)) : Prop :=
  ∃ (x y : LericoneSeq) (C : RelevantFormula α),
    FaithfulEquiv x y ∧ ⟨x, true, C⟩ ∈ S ∧ ⟨y, false, C⟩ ∈ S

lemma isFaithfullyClosedBranch_def (S : Set (SignedTriple α)) :
    IsFaithfullyClosedBranch S = ∃ (x y : LericoneSeq) (C : RelevantFormula α),
      FaithfulEquiv x y ∧ ⟨x, true, C⟩ ∈ S ∧ ⟨y, false, C⟩ ∈ S := by rfl

theorem isFaithfullyClosedBranch_iff {S : Set (SignedTriple α)} :
    IsFaithfullyClosedBranch S ↔ ∃ (x y : LericoneSeq) (C : RelevantFormula α),
      FaithfulEquiv x y ∧ ⟨x, true, C⟩ ∈ S ∧ ⟨y, false, C⟩ ∈ S := Iff.rfl

theorem IsFaithfullyClosedBranch.mono {S₁ S₂ : Set (SignedTriple α)} (hsub : S₁ ⊆ S₂)
    (h : IsFaithfullyClosedBranch S₁) : IsFaithfullyClosedBranch S₂ :=
  let ⟨x, y, C, hxy, ht, hf⟩ := h; ⟨x, y, C, hxy, hsub ht, hsub hf⟩

/-- Finite closed tableau tree without the Faithfulness Rule using $\sim$-closure. -/
inductive FaithfulClosedFrom2 : Set (SignedTriple α) → Prop
  /-- A branch closes when it contains $\sim$-equivalent opposite-signed occurrences of a
  formula. -/
  | closed {S : Set (SignedTriple α)} : IsFaithfullyClosedBranch S → FaithfulClosedFrom2 S
  /-- Apply a regular tableau rule to `t ∈ S`; every `t`-extension must close. -/
  | step {S : Set (SignedTriple α)} (t : SignedTriple α) (ht : t ∈ S)
      (h : ∀ S', IsTripleExtension t S S' → FaithfulClosedFrom2 S') : FaithfulClosedFrom2 S

theorem FaithfulClosedFrom2.mono {S₁ S₂ : Set (SignedTriple α)} (hsub : S₁ ⊆ S₂)
    (h : FaithfulClosedFrom2 S₁) : FaithfulClosedFrom2 S₂ := by
  induction h generalizing S₂ with
  | closed hc => exact .closed (hc.mono hsub)
  | step t ht _ ih => exact .step t (hsub ht) (isTripleExtension_step_mono hsub ht ih)

/-- Alternative faithful tableau derivability $X \vdash^\sim_2 A$ without the Faithfulness Rule. -/
def TableauProvesFaithful2 (X : Set (RelevantFormula α)) (A : RelevantFormula α) : Prop :=
  FaithfulClosedFrom2 (initialBranch X A)

lemma tableauProvesFaithful2_def (X : Set (RelevantFormula α)) (A : RelevantFormula α) :
    TableauProvesFaithful2 X A = FaithfulClosedFrom2 (initialBranch X A) := by rfl

theorem tableauProvesFaithful2_iff {X : Set (RelevantFormula α)} {A : RelevantFormula α} :
    TableauProvesFaithful2 X A ↔ FaithfulClosedFrom2 (initialBranch X A) := Iff.rfl

/-- A branch is $\tilde{t}$-closed when it contains $\langle \overline{x}, 1, C \rangle$ and
$\langle \overline{y}, 0, C \rangle$ with $\tilde{t}(\overline{x}) = \tilde{t}(\overline{y})$. -/
def IsNormClosedBranch (S : Set (SignedTriple α)) : Prop :=
  ∃ (x y : LericoneSeq) (C : RelevantFormula α),
    x.faithfulNorm = y.faithfulNorm ∧ ⟨x, true, C⟩ ∈ S ∧ ⟨y, false, C⟩ ∈ S

lemma isNormClosedBranch_def (S : Set (SignedTriple α)) :
    IsNormClosedBranch S = ∃ (x y : LericoneSeq) (C : RelevantFormula α),
      x.faithfulNorm = y.faithfulNorm ∧ ⟨x, true, C⟩ ∈ S ∧ ⟨y, false, C⟩ ∈ S := by rfl

theorem isNormClosedBranch_iff {S : Set (SignedTriple α)} :
    IsNormClosedBranch S ↔ ∃ (x y : LericoneSeq) (C : RelevantFormula α),
      x.faithfulNorm = y.faithfulNorm ∧ ⟨x, true, C⟩ ∈ S ∧ ⟨y, false, C⟩ ∈ S := Iff.rfl

theorem IsNormClosedBranch.mono {S₁ S₂ : Set (SignedTriple α)} (hsub : S₁ ⊆ S₂)
    (h : IsNormClosedBranch S₁) : IsNormClosedBranch S₂ :=
  let ⟨x, y, C, hxy, ht, hf⟩ := h; ⟨x, y, C, hxy, hsub ht, hsub hf⟩

/-- Finite closed tableau tree without the Faithfulness Rule using $\tilde{t}$-closure. -/
inductive FaithfulClosedFromNorm2 : Set (SignedTriple α) → Prop
  /-- A branch closes when it contains opposite-signed occurrences of a formula at equal
  $\tilde{t}$-normal forms. -/
  | closed {S : Set (SignedTriple α)} : IsNormClosedBranch S → FaithfulClosedFromNorm2 S
  /-- Apply a regular tableau rule to `t ∈ S`; every `t`-extension must close. -/
  | step {S : Set (SignedTriple α)} (t : SignedTriple α) (ht : t ∈ S)
      (h : ∀ S', IsTripleExtension t S S' → FaithfulClosedFromNorm2 S') : FaithfulClosedFromNorm2 S

theorem FaithfulClosedFromNorm2.mono {S₁ S₂ : Set (SignedTriple α)} (hsub : S₁ ⊆ S₂)
    (h : FaithfulClosedFromNorm2 S₁) : FaithfulClosedFromNorm2 S₂ := by
  induction h generalizing S₂ with
  | closed hc => exact .closed (hc.mono hsub)
  | step t ht _ ih => exact .step t (hsub ht) (isTripleExtension_step_mono hsub ht ih)

/-- Repaired alternative faithful tableau derivability $X \vdash^\sim_{\mathrm{norm}} A$ closing
branches modulo $\tilde{t}$ without the Faithfulness Rule. -/
def TableauProvesFaithfulNorm2 (X : Set (RelevantFormula α)) (A : RelevantFormula α) : Prop :=
  FaithfulClosedFromNorm2 (initialBranch X A)

lemma tableauProvesFaithfulNorm2_def (X : Set (RelevantFormula α)) (A : RelevantFormula α) :
    TableauProvesFaithfulNorm2 X A = FaithfulClosedFromNorm2 (initialBranch X A) := by rfl

theorem tableauProvesFaithfulNorm2_iff {X : Set (RelevantFormula α)} {A : RelevantFormula α} :
    TableauProvesFaithfulNorm2 X A ↔ FaithfulClosedFromNorm2 (initialBranch X A) := Iff.rfl

/-! ### Lemma 26 (Sound Direction and Counterexample), Lemma 27, and Soundness (Theorem 10) -/

/-- Sound direction of faithful-closure equivalence: if $X \vdash^\sim_2 A$, then
$X \vdash^\sim A$. -/
theorem tableauProvesFaithful_of_tableauProvesFaithful2 {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} (h : TableauProvesFaithful2 X A) : TableauProvesFaithful X A := by
  have hgen : ∀ {S : Set (SignedTriple α)}, FaithfulClosedFrom2 S → FaithfulClosedFrom S := by
    intro S hS
    induction hS with
    | @closed S hc =>
      obtain ⟨x, y, C, hxy, htx, hfy⟩ := hc
      have hred : x.faithfulReduct = y.faithfulReduct := faithfulEquiv_iff_faithfulReduct_eq.mp hxy
      refine FaithfulClosedFrom.of_reflTransGen_faithfulStep htx
        (reflTransGen_faithfulStep_faithfulReduct x) ?_
      refine FaithfulClosedFrom.of_reflTransGen_faithfulStep (Set.mem_insert_of_mem _ hfy)
        (reflTransGen_faithfulStep_faithfulReduct y) ?_
      exact .closed <| isClosedBranch_iff.mpr ⟨x.faithfulReduct, C,
        Set.mem_insert_of_mem _ (Set.mem_insert _ _), hred ▸ Set.mem_insert _ _⟩
    | step t ht _ ih => exact .step t ht ih
  exact hgen h

private theorem not_faithfulClosedFrom2_of_saturated {B : Set (SignedTriple α)}
    (hopen : ¬ IsFaithfullyClosedBranch B) (hsat : IsSaturated B) : ¬ FaithfulClosedFrom2 B := by
  intro hcl
  induction hcl with
  | closed hc => exact hopen hc
  | @step S t ht _ ih =>
    obtain ⟨S', hExt, hsub⟩ := isSaturated_iff.mp hsat t ht
    have hEq : S' = S := Set.Subset.antisymm hsub (isTripleExtension_subset hExt)
    exact ih S' hExt (hEq ▸ hopen) (hEq ▸ hsat)

/-- Over any nonempty variable carrier `α`, the converse of faithful-closure equivalence fails:
$\emptyset \vdash^\sim \neg\neg(a \to a)$ while $\emptyset \nvdash^\sim_2 \neg\neg(a \to a)$. -/
theorem exists_tableauProvesFaithful_not_tableauProvesFaithful2 [Nonempty α] :
    ∃ (X : Set (RelevantFormula α)) (A : RelevantFormula α),
      TableauProvesFaithful X A ∧ ¬ TableauProvesFaithful2 X A := by
  let ⟨a⟩ := ‹Nonempty α›
  let I : RelevantFormula α := .imp (.var a) (.var a)
  let A : RelevantFormula α := .neg (.neg I)
  refine ⟨∅, A, ?_, ?_⟩
  · have h0 : (⟨.eps, false, A⟩ : SignedTriple α) ∈ initialBranch ∅ A := by simp
    refine .step ⟨.eps, false, A⟩ h0 fun S₁ h₁ ↦ ?_
    obtain ⟨Δ₁, hΔ₁, rfl⟩ := (isTripleExtension_iff_of_mem h0).mp h₁
    simp only [A, tripleRuleAdds_false_neg, List.mem_singleton] at hΔ₁; subst hΔ₁
    have h1m : (⟨.n .eps, true, .neg I⟩ : SignedTriple α) ∈
        initialBranch ∅ A ∪ {u | u ∈ [⟨.n .eps, true, .neg I⟩]} := by simp
    refine .step ⟨.n .eps, true, .neg I⟩ h1m fun S₂ h₂ ↦ ?_
    obtain ⟨Δ₂, hΔ₂, rfl⟩ := (isTripleExtension_iff_of_mem h1m).mp h₂
    simp only [tripleRuleAdds_true_neg, List.mem_singleton] at hΔ₂; subst hΔ₂
    have h2m : (⟨.n (.n .eps), false, I⟩ : SignedTriple α) ∈
        (initialBranch ∅ A ∪ {u | u ∈ [⟨.n .eps, true, .neg I⟩]}) ∪
          {u | u ∈ [⟨.n (.n .eps), false, I⟩]} := by simp
    refine .faithfulStep ⟨.n (.n .eps), false, I⟩ h2m (FaithfulStep.head .eps) ?_
    have h3m : (⟨.eps, false, I⟩ : SignedTriple α) ∈
        insert ⟨.eps, false, I⟩ ((initialBranch ∅ A ∪ {u | u ∈ [⟨.n .eps, true, .neg I⟩]}) ∪
          {u | u ∈ [⟨.n (.n .eps), false, I⟩]}) := Set.mem_insert _ _
    refine .step ⟨.eps, false, I⟩ h3m fun S₃ h₃ ↦ ?_
    obtain ⟨Δ₃, hΔ₃, rfl⟩ := (isTripleExtension_iff_of_mem h3m).mp h₃
    simp only [I, tripleRuleAdds_eps_false_imp, List.mem_singleton] at hΔ₃; subst hΔ₃
    exact .closed <| isClosedBranch_iff.mpr ⟨.c, .var a, by simp, by simp⟩
  · let B₀ : Set (SignedTriple α) :=
      {⟨.eps, false, A⟩, ⟨.n .eps, true, .neg I⟩, ⟨.n (.n .eps), false, I⟩,
       ⟨.l (.n (.n .eps)), true, .var a⟩, ⟨.r (.n (.n .eps)), false, .var a⟩}
    have hsub : initialBranch ∅ A ⊆ B₀ := by
      intro u hu
      simp only [mem_initialBranch_iff, Set.mem_empty_iff_false, false_and,
        exists_false, false_or] at hu
      subst hu; simp [B₀]
    have hopen : ¬ IsFaithfullyClosedBranch B₀ := by
      rintro ⟨x, y, C, hxy, htx, hfy⟩
      simp only [B₀, Set.mem_insert_iff, Set.mem_singleton_iff, SignedTriple.mk.injEq] at htx hfy
      rcases htx with ⟨rfl, ht, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, ht, rfl⟩ | ⟨rfl, -, rfl⟩ |
          ⟨rfl, ht, rfl⟩
      · cases ht
      · rcases hfy with ⟨rfl, -, hC⟩ | ⟨rfl, hf, -⟩ | ⟨rfl, -, hC⟩ | ⟨rfl, hf, -⟩ | ⟨rfl, -, hC⟩
        · simp [A, I] at hC
        · cases hf
        · simp [I] at hC
        · cases hf
        · simp [I] at hC
      · cases ht
      · rcases hfy with ⟨rfl, -, hC⟩ | ⟨rfl, hf, -⟩ | ⟨rfl, -, hC⟩ | ⟨rfl, hf, -⟩ | ⟨rfl, -, -⟩
        · simp [A, I] at hC
        · cases hf
        · simp [I] at hC
        · cases hf
        · have hred := faithfulEquiv_iff_faithfulReduct_eq.mp hxy
          simp at hred
      · cases ht
    have hsat : IsSaturated B₀ := by
      rw [isSaturated_iff_tripleRuleAdds]; intro t ht
      simp only [B₀, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact ⟨[⟨.n .eps, true, .neg I⟩], by simp [A],
          fun u hu ↦ by simp [B₀, List.mem_singleton.mp hu]⟩
      · exact ⟨[⟨.n (.n .eps), false, I⟩], by simp,
          fun u hu ↦ by simp [B₀, List.mem_singleton.mp hu]⟩
      · refine ⟨[⟨.l (.n (.n .eps)), true, .var a⟩, ⟨.r (.n (.n .eps)), false, .var a⟩], ?_,
          fun u hu ↦ ?_⟩
        · have hne : LericoneSeq.n (.n .eps) ≠ .eps := by rintro ⟨⟩
          simp [I, tripleRuleAdds_ne_eps_false_imp hne]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;> simp [B₀]
      · exact ⟨[], by simp, fun _ hu ↦ nomatch hu⟩
      · exact ⟨[], by simp, fun _ hu ↦ nomatch hu⟩
    intro h2
    exact not_faithfulClosedFrom2_of_saturated hopen hsat (h2.mono hsub)

/-- No faithful assignment conforms to a faithfully closed branch. -/
theorem not_conformsTo_of_isFaithfullyClosedBranch {f : LericoneAssign α} (hf : f.IsFaithful)
    {S : Set (SignedTriple α)} (hc : IsFaithfullyClosedBranch S) : ¬ ConformsTo f S := by
  intro hconf
  obtain ⟨x, y, C, hxy, htx, hfy⟩ := hc
  have h1 : f.eval x C = true := conformsTo_iff.mp hconf ⟨x, true, C⟩ htx
  have h2 : f.eval y C = false := conformsTo_iff.mp hconf ⟨y, false, C⟩ hfy
  rw [hf.eval_eq hxy C, h2] at h1; cases h1

/-- No faithful assignment conforms to a branch closing under the Faithfulness Rule. -/
theorem not_conformsTo_of_faithfulClosedFrom {S : Set (SignedTriple α)}
    (h : FaithfulClosedFrom S) {f : LericoneAssign α} (hf : f.IsFaithful) : ¬ ConformsTo f S := by
  induction h with
  | closed hc => exact not_conformsTo_of_isClosedBranch hc f
  | step t ht _ ih =>
    intro hconf
    obtain ⟨S', hExt, hconf'⟩ := (conformsTo_iff_exists_isTripleExtension ht).mp hconf
    exact ih S' hExt hconf'
  | faithfulStep t ht hxy _ ih =>
    intro hconf
    refine ih (ConformsTo.insert_iff.mpr ⟨?_, hconf⟩)
    rw [← hf.eval_eq (FaithfulEquiv.of_step hxy) t.formula]
    exact conformsTo_iff.mp hconf t ht

/-- Soundness of the faithful tableau calculus $\vdash^\sim$: if $X \vdash^\sim A$, then
$X \vDash_{\mathsf{LRCN}^\sim} A$. -/
theorem faithfulLericoneEntails_of_tableauProvesFaithful {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} (h : TableauProvesFaithful X A) : FaithfulLericoneEntails X A := by
  intro f hf; by_contra hns
  exact not_conformsTo_of_faithfulClosedFrom h hf
    (not_satisfies_iff_conformsTo_initialBranch.mp hns)

/-- Soundness of the $\tilde{t}$-normalized calculus $\vdash^\sim_{\mathrm{norm}}$: if
$X \vdash^\sim_{\mathrm{norm}} A$, then $X \vDash_{\mathsf{LRCN}^\sim} A$. -/
theorem faithfulLericoneEntails_of_tableauProvesFaithfulNorm2 {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} (h : TableauProvesFaithfulNorm2 X A) :
    FaithfulLericoneEntails X A := by
  rw [faithfulLericoneEntails_iff_eq_faithfulNorm]
  intro f hnorm; by_contra hns
  have hconf : ConformsTo f (initialBranch X A) :=
    not_satisfies_iff_conformsTo_initialBranch.mp hns
  have hfeq : f.faithfulNormalize = f := by ext z a; exact (hnorm z a).symm
  have hgen : ∀ {S : Set (SignedTriple α)}, FaithfulClosedFromNorm2 S → ¬ ConformsTo f S := by
    intro S hS
    induction hS with
    | closed hc =>
      intro hcf
      obtain ⟨x, y, C, hxy, htx, hfy⟩ := hc
      have h1 : f.eval x C = true := conformsTo_iff.mp hcf ⟨x, true, C⟩ htx
      have h2 : f.eval y C = false := conformsTo_iff.mp hcf ⟨y, false, C⟩ hfy
      have hex : f.eval x C = f.eval x.faithfulNorm C := by
        simpa [hfeq] using LericoneAssign.eval_faithfulNormalize_eq_faithfulNorm f x C
      have hey : f.eval y C = f.eval y.faithfulNorm C := by
        simpa [hfeq] using LericoneAssign.eval_faithfulNormalize_eq_faithfulNorm f y C
      rw [hex, hxy, ← hey, h2] at h1; cases h1
    | step t ht _ ih =>
      intro hcf
      obtain ⟨S', hExt, hcf'⟩ := (conformsTo_iff_exists_isTripleExtension ht).mp hcf
      exact ih S' hExt hcf'
  exact hgen h hconf

/-! ### Signed Atoms, Lemma 29 (Counterexample & Repair), and Faithful Closure (Lemma 30) -/

/-- Set of signed atoms $\mathsf{At}(X) = \{\langle \overline{x}, p \rangle \mid
\overline{x} = \mathsf{lrcn}(B[p]) \text{ for some } B \in X\}$. -/
def signedAtoms (X : Set (RelevantFormula α)) : Set (LericoneSeq × α) :=
  {xp | ∃ B ∈ X, ∃ occ : SubformulaOcc B (.var xp.2), lrcn occ = xp.1}

lemma signedAtoms_def (X : Set (RelevantFormula α)) :
    signedAtoms X = {xp | ∃ B ∈ X, ∃ occ : SubformulaOcc B (.var xp.2), lrcn occ = xp.1} := by rfl

@[simp, grind =] theorem mem_signedAtoms_iff {X : Set (RelevantFormula α)}
    {x : LericoneSeq} {p : α} :
    (x, p) ∈ signedAtoms X ↔ ∃ B ∈ X, ∃ occ : SubformulaOcc B (.var p), lrcn occ = x := Iff.rfl

/-- Over any nonempty variable carrier `α`, atomic faithfulness on `signedAtoms X` does not suffice
for faithful countermodel extension: there exist `X` and an atomically faithful assignment `f` for
which no faithful assignment `f'` agrees with `f` at `.eps` across `X`. -/
theorem exists_findFaithfulCounterexample_counterexample [Nonempty α] :
    ∃ (X : Set (RelevantFormula α)) (f : LericoneAssign α),
      f.IsAtomicallyFaithful ∧
      ¬ ∃ f' : LericoneAssign α, f'.IsFaithful ∧ ∀ B ∈ X, f'.eval .eps B = f.eval .eps B := by
  let ⟨a⟩ := ‹Nonempty α›
  let A : RelevantFormula α := .neg (.neg (.imp (.var a) (.var a)))
  let f : LericoneAssign α := fun z _ ↦ decide (z.faithfulReduct = .l .eps)
  have hf_atom : f.IsAtomicallyFaithful :=
    LericoneAssign.isAtomicallyFaithful_iff.mpr fun x y hxy _ ↦ by
      simp only [f, faithfulEquiv_iff_faithfulReduct_eq.mp hxy]
  have hfA : f.eval .eps A = false := by
    rw [LericoneAssign.eval_neg, LericoneAssign.eval_neg,
      LericoneAssign.eval_imp_of_ne_eps _ (by rintro ⟨⟩), LericoneAssign.eval_var,
      LericoneAssign.eval_var]
    have hl : (LericoneSeq.l (.n (.n .eps))).faithfulReduct = .l .eps := by simp
    have hr : (LericoneSeq.r (.n (.n .eps))).faithfulReduct = .r .eps := by simp
    simp [f, hl, hr]
  refine ⟨{A}, f, hf_atom, ?_⟩
  rintro ⟨f', hf', hagree⟩
  have h1 : f'.eval .eps A = false := (hagree A (Set.mem_singleton A)).trans hfA
  have h2 : f'.eval .eps A = true := by
    rw [LericoneAssign.eval_neg, LericoneAssign.eval_neg,
      hf'.eval_eq (FaithfulEquiv.n_n .eps) (.imp (.var a) (.var a)), LericoneAssign.eval_imp_eps,
      LericoneAssign.eval_var]
    cases f' .c a <;> rfl
  rw [h2] at h1; cases h1

/-- Faithful countermodel extension under normalization consistency: if `f` respects
`LericoneSeq.faithfulNorm` on `signedAtoms X`, then there exists a faithful assignment `f'` with
`f'.eval .eps B = f.eval .eps B` for all `B ∈ X`. -/
theorem exists_isFaithful_eval_eq_of_faithfulNorm_consistent {X : Set (RelevantFormula α)}
    {f : LericoneAssign α}
    (hcons : ∀ ⦃x y : LericoneSeq⦄ ⦃p : α⦄,
      (x, p) ∈ signedAtoms X → (y, p) ∈ signedAtoms X →
      x.faithfulNorm = y.faithfulNorm → f x p = f y p) :
    ∃ f' : LericoneAssign α, f'.IsFaithful ∧ ∀ B ∈ X, f'.eval .eps B = f.eval .eps B := by
  classical
  let f' : LericoneAssign α := fun z p ↦
    if h : ∃ x : LericoneSeq, (x, p) ∈ signedAtoms X ∧ x.faithfulNorm = z.faithfulNorm then
      f h.choose p
    else true
  have hf' : f'.IsFaithful := LericoneAssign.isFaithful_of_eq_faithfulNorm fun z p ↦ by
    simp only [f', LericoneSeq.faithfulNorm_faithfulNorm]
  refine ⟨f', hf', fun B hBX ↦ LericoneAssign.eval_congr fun {p} occ ↦ ?_⟩
  have hmem : (lrcn occ, p) ∈ signedAtoms X := ⟨B, hBX, occ, rfl⟩
  have hex : ∃ x : LericoneSeq,
      (x, p) ∈ signedAtoms X ∧ x.faithfulNorm = (lrcn occ).faithfulNorm := ⟨lrcn occ, hmem, rfl⟩
  have hsp := hex.choose_spec
  change f' (lrcn occ) p = f (lrcn occ) p
  dsimp only [f']
  simp only [hex, ↓reduceDIte]
  exact hcons hsp.1 hmem hsp.2

/-- Faithful closure $S^\sim = \{\langle \overline{x}, i, A \rangle \mid \exists \overline{y},\,
\langle \overline{y}, i, A \rangle \in S \land \overline{x} \sim \overline{y}\}$ (Def 30). -/
def faithfulClosure (S : Set (SignedTriple α)) : Set (SignedTriple α) :=
  {t | ∃ y : LericoneSeq, ⟨y, t.sign, t.formula⟩ ∈ S ∧ FaithfulEquiv t.seq y}

lemma faithfulClosure_def (S : Set (SignedTriple α)) :
    faithfulClosure S =
      {t | ∃ y : LericoneSeq, ⟨y, t.sign, t.formula⟩ ∈ S ∧ FaithfulEquiv t.seq y} := by rfl

@[simp, grind =] theorem mem_faithfulClosure_iff {S : Set (SignedTriple α)} {t : SignedTriple α} :
    t ∈ faithfulClosure S ↔ ∃ y : LericoneSeq, ⟨y, t.sign, t.formula⟩ ∈ S ∧ FaithfulEquiv t.seq y :=
  Iff.rfl

/-- Saturation of a branch under both regular tableau rules and the Faithfulness Rule. -/
def IsFaithfulSaturated (S : Set (SignedTriple α)) : Prop :=
  IsSaturated S ∧ ∀ t ∈ S, ∀ y : LericoneSeq, FaithfulStep t.seq y → ⟨y, t.sign, t.formula⟩ ∈ S

lemma isFaithfulSaturated_def (S : Set (SignedTriple α)) :
    IsFaithfulSaturated S =
      (IsSaturated S ∧
        ∀ t ∈ S, ∀ y : LericoneSeq, FaithfulStep t.seq y → ⟨y, t.sign, t.formula⟩ ∈ S) := by rfl

theorem isFaithfulSaturated_iff {S : Set (SignedTriple α)} :
    IsFaithfulSaturated S ↔
      IsSaturated S ∧
        ∀ t ∈ S, ∀ y : LericoneSeq, FaithfulStep t.seq y → ⟨y, t.sign, t.formula⟩ ∈ S := Iff.rfl

/-- A faithfully saturated branch is closed under multi-step `FaithfulStep` reductions. -/
theorem mem_of_reflTransGen_faithfulStep_of_isFaithfulSaturated {B : Set (SignedTriple α)}
    (hsat : IsFaithfulSaturated B) {x y : LericoneSeq} {i : Bool} {C : RelevantFormula α}
    (hx : ⟨x, i, C⟩ ∈ B) (hxy : Relation.ReflTransGen FaithfulStep x y) : ⟨y, i, C⟩ ∈ B := by
  induction hxy with
  | refl => exact hx
  | tail _ hstep ih => exact hsat.2 _ ih _ hstep

/-- If `B` is open and faithfully saturated, then its faithful closure `faithfulClosure B`
contains no inconsistent pair of triples. -/
theorem not_isClosedBranch_faithfulClosure_of_isFaithfulSaturated {B : Set (SignedTriple α)}
    (hopen : ¬ IsClosedBranch B) (hsat : IsFaithfulSaturated B) :
    ¬ IsClosedBranch (faithfulClosure B) := by
  intro hcl
  obtain ⟨x, C, ht, hf⟩ := isClosedBranch_iff.mp hcl
  obtain ⟨y₁, hy₁B, hxy₁⟩ := mem_faithfulClosure_iff.mp ht
  obtain ⟨y₂, hy₂B, hxy₂⟩ := mem_faithfulClosure_iff.mp hf
  have hred : y₁.faithfulReduct = y₂.faithfulReduct :=
    faithfulEquiv_iff_faithfulReduct_eq.mp (hxy₁.symm.trans hxy₂)
  have h1 : ⟨y₁.faithfulReduct, true, C⟩ ∈ B :=
    mem_of_reflTransGen_faithfulStep_of_isFaithfulSaturated hsat hy₁B
      (reflTransGen_faithfulStep_faithfulReduct y₁)
  have h2 : ⟨y₂.faithfulReduct, false, C⟩ ∈ B :=
    mem_of_reflTransGen_faithfulStep_of_isFaithfulSaturated hsat hy₂B
      (reflTransGen_faithfulStep_faithfulReduct y₂)
  exact hopen (isClosedBranch_iff.mpr ⟨y₁.faithfulReduct, C, h1, hred ▸ h2⟩)

/-! ### Compactness, Open Faithful-Saturated Branches, and Completeness (Theorem 11) -/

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

/-- Compactness of `FaithfulClosedFrom`: any faithful closed tableau starting from `S` already
closes from a finite subset of `S`. -/
theorem exists_finset_subset_of_faithfulClosedFrom {S : Set (SignedTriple α)}
    (h : FaithfulClosedFrom S) :
    ∃ F : Finset (SignedTriple α), (↑F : Set (SignedTriple α)) ⊆ S ∧
      FaithfulClosedFrom (↑F : Set (SignedTriple α)) := by
  classical
  induction h with
  | closed hc =>
    obtain ⟨x, C, ht, hfa⟩ := isClosedBranch_iff.mp hc
    refine ⟨{⟨x, true, C⟩, ⟨x, false, C⟩}, ?_,
      .closed (isClosedBranch_iff.mpr ⟨x, C, by simp, by simp⟩)⟩
    intro u hu
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl <;> assumption
  | @step S t ht _ ih =>
    let F_of (Δ : List (SignedTriple α)) : Finset (SignedTriple α) :=
      if hΔ : Δ ∈ tripleRuleAdds t then
        (ih (S ∪ {u | u ∈ Δ}) ((isTripleExtension_iff_of_mem ht).mpr ⟨Δ, hΔ, rfl⟩)).choose
      else ∅
    have hF_spec : ∀ Δ ∈ tripleRuleAdds t,
        (↑(F_of Δ) : Set (SignedTriple α)) ⊆ S ∪ {u | u ∈ Δ} ∧
        FaithfulClosedFrom (↑(F_of Δ) : Set (SignedTriple α)) := fun Δ hΔ ↦ by
      simp only [F_of, hΔ, ↓reduceDIte]
      exact (ih (S ∪ {u | u ∈ Δ}) ((isTripleExtension_iff_of_mem ht).mpr ⟨Δ, hΔ, rfl⟩)).choose_spec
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
  | @faithfulStep S t ht y hxy _ ih =>
    obtain ⟨F, hFsub, hFcl⟩ := ih
    let G : Finset (SignedTriple α) := insert t (F.filter (· ∈ S))
    refine ⟨G, ?_, ?_⟩
    · intro u hu
      simp only [G, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter] at hu
      rcases hu with rfl | ⟨_, huS⟩ <;> assumption
    · have htG : t ∈ (↑G : Set (SignedTriple α)) := by simp [G]
      refine .faithfulStep t htG hxy (hFcl.mono fun u hu ↦ ?_)
      rcases Set.mem_insert_iff.mp (hFsub hu) with rfl | huS
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (by
          simp only [G, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_filter]
          exact Or.inr ⟨Finset.mem_coe.mp hu, huS⟩)

/-- Any branch `S₀` not closing under the Faithfulness Rule extends to an open faithfully
saturated branch `B ⊇ S₀`. -/
theorem exists_open_faithfulSaturated_superset {S₀ : Set (SignedTriple α)}
    (hopen : ¬ FaithfulClosedFrom S₀) :
    ∃ B : Set (SignedTriple α), S₀ ⊆ B ∧ ¬ IsClosedBranch B ∧ IsFaithfulSaturated B := by
  let 𝒞 : Set (Set (SignedTriple α)) := {S | S₀ ⊆ S ∧ ¬ FaithfulClosedFrom S}
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ 𝒞, ∀ S ∈ c, S ⊆ ub := by
    intro c hc𝒞 hch hcne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ hS ↦ Set.subset_sUnion_of_mem hS⟩
    · obtain ⟨S, hSc⟩ := hcne; exact Set.Subset.trans (hc𝒞 hSc).1 (Set.subset_sUnion_of_mem hSc)
    · intro hU
      obtain ⟨F, hFsub, hFcl⟩ := exists_finset_subset_of_faithfulClosedFrom hU
      obtain ⟨S, hSc, hFS⟩ := exists_mem_chain_superset_finset hch hcne F hFsub
      exact (hc𝒞 hSc).2 (hFcl.mono hFS)
  obtain ⟨B, hS₀B, hmax⟩ := zorn_subset_nonempty 𝒞 hchain S₀ ⟨Set.Subset.rfl, hopen⟩
  have hB𝒞 : B ∈ 𝒞 := hmax.prop
  refine ⟨B, hS₀B, fun hcl ↦ hB𝒞.2 (.closed hcl), ⟨isSaturated_iff.mpr fun t ht ↦ ?_,
    fun t ht y hxy ↦ ?_⟩⟩
  · by_contra hnsat; push Not at hnsat
    exact hB𝒞.2 <| .step t ht fun S' hExt ↦ by
      by_contra hnotcl
      have hS'𝒞 : S' ∈ 𝒞 := ⟨Set.Subset.trans hS₀B (isTripleExtension_subset hExt), hnotcl⟩
      exact hnsat S' hExt (hmax.le_of_ge hS'𝒞 (isTripleExtension_subset hExt))
  · by_contra hnotmem
    have hclIns : FaithfulClosedFrom (insert ⟨y, t.sign, t.formula⟩ B) := by
      by_contra hnotcl
      have hIns𝒞 : insert ⟨y, t.sign, t.formula⟩ B ∈ 𝒞 :=
        ⟨Set.Subset.trans hS₀B (Set.subset_insert _ B), hnotcl⟩
      have hsub := hmax.le_of_ge hIns𝒞 (Set.subset_insert _ B)
      exact hnotmem (hsub (Set.mem_insert _ B))
    exact hB𝒞.2 (.faithfulStep t ht hxy hclIns)

/-- Canonical faithful branch assignment obtained by normalizing `branchAssign B` along
`LericoneSeq.faithfulNorm`. -/
noncomputable def faithfulBranchAssign (B : Set (SignedTriple α)) : LericoneAssign α :=
  (branchAssign B).faithfulNormalize

lemma faithfulBranchAssign_def (B : Set (SignedTriple α)) :
    faithfulBranchAssign B = (branchAssign B).faithfulNormalize := by rfl

/-- `faithfulBranchAssign B` is always faithful. -/
theorem isFaithful_faithfulBranchAssign (B : Set (SignedTriple α)) :
    (faithfulBranchAssign B).IsFaithful :=
  LericoneAssign.isFaithful_faithfulNormalize (branchAssign B)

private lemma hasNN_cTransform_false {x : Lrn} (hx : x.toLericoneSeq.hasNN = false) :
    x.cTransform.hasNN = false := by
  induction x with
  | eps => rfl
  | l t ih =>
    by_cases ht : t = .eps
    · subst ht; simp [Lrn.cTransform_l]
    · simp only [Lrn.toLericoneSeq_l, LericoneSeq.hasNN_l] at hx
      simp [Lrn.cTransform_l, ht, ih hx]
  | r t ih =>
    by_cases ht : t = .eps
    · subst ht; simp [Lrn.cTransform_r]
    · simp only [Lrn.toLericoneSeq_r, LericoneSeq.hasNN_r] at hx
      simp [Lrn.cTransform_r, ht, ih hx]
  | n t ih =>
    cases t with
    | eps => simp
    | n _ => simp at hx
    | l u | r u =>
      simp only [Lrn.toLericoneSeq_n, Lrn.toLericoneSeq_l, Lrn.toLericoneSeq_r,
        LericoneSeq.hasNN_n_l, LericoneSeq.hasNN_n_r] at hx
      by_cases hu : u = .eps
      · subst hu; simp [Lrn.cTransform_l, Lrn.cTransform_r]
      · have ihu := ih hx
        simp only [Lrn.cTransform_n, Lrn.cTransform_l, Lrn.cTransform_r, hu, ↓reduceIte,
          LericoneSeq.hasNN_l, LericoneSeq.hasNN_r, LericoneSeq.hasNN_n_l,
          LericoneSeq.hasNN_n_r] at ihu ⊢
        exact ihu

private lemma hasNN_eq_false_of_faithfulNorm_eq {z : LericoneSeq} (hz : z.faithfulNorm = z) :
    z.hasNN = false := by
  rw [← hz]
  rcases z.eq_toLericoneSeq_or_eq_snocC with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [LericoneSeq.faithfulNorm_toLericoneSeq]
    exact hasNN_cTransform_false (by rw [Lrn.toLericoneSeq_faithfulReduct]; simp)
  · rw [LericoneSeq.faithfulNorm_snocC, Lrn.snocC_faithfulReduct]; simp

private lemma faithfulNorm_n_eq_of_ne_n {z : LericoneSeq} (hz : z.faithfulNorm = z)
    (hnn : (LericoneSeq.n z).hasNN = false) : (LericoneSeq.n z).faithfulNorm = .n z := by
  have hz_nn : z.hasNN = false := hasNN_eq_false_of_faithfulNorm_eq hz
  rcases z.eq_toLericoneSeq_or_eq_snocC with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have hrx : x.faithfulReduct = x := Lrn.toLericoneSeq_injective (by
      rw [Lrn.toLericoneSeq_faithfulReduct]
      exact LericoneSeq.faithfulReduct_eq_self_of_hasNN_eq_false hz_nn)
    have hrnx : (Lrn.n x).faithfulReduct = .n x := Lrn.toLericoneSeq_injective (by
      rw [Lrn.toLericoneSeq_faithfulReduct, Lrn.toLericoneSeq_n]
      exact LericoneSeq.faithfulReduct_eq_self_of_hasNN_eq_false hnn)
    rw [LericoneSeq.faithfulNorm_toLericoneSeq, hrx] at hz
    rw [← Lrn.toLericoneSeq_n, LericoneSeq.faithfulNorm_toLericoneSeq, hrnx, Lrn.cTransform_n, hz,
      Lrn.toLericoneSeq_n]
  · have hrnx : (Lrn.n x).faithfulReduct = .n x := Lrn.snocC_injective (by
      rw [Lrn.snocC_faithfulReduct, Lrn.snocC_n]
      exact LericoneSeq.faithfulReduct_eq_self_of_hasNN_eq_false hnn)
    rw [← Lrn.snocC_n, LericoneSeq.faithfulNorm_snocC, hrnx, Lrn.snocC_n]

private lemma faithfulNorm_of_faithfulNorm_n {w : LericoneSeq}
    (hz : (LericoneSeq.n w).faithfulNorm = .n w) : w.faithfulNorm = w := by
  have hnn : (LericoneSeq.n w).hasNN = false := hasNN_eq_false_of_faithfulNorm_eq hz
  have hwnn : w.hasNN = false := by
    cases w with
    | eps | c => rfl
    | l _ | r _ => exact hnn
    | n _ => simp at hnn
  rcases w.eq_toLericoneSeq_or_eq_snocC with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have hrx : x.faithfulReduct = x := Lrn.toLericoneSeq_injective (by
      rw [Lrn.toLericoneSeq_faithfulReduct]
      exact LericoneSeq.faithfulReduct_eq_self_of_hasNN_eq_false hwnn)
    have hrnx : (Lrn.n x).faithfulReduct = .n x := Lrn.toLericoneSeq_injective (by
      rw [Lrn.toLericoneSeq_faithfulReduct, Lrn.toLericoneSeq_n]
      exact LericoneSeq.faithfulReduct_eq_self_of_hasNN_eq_false hnn)
    rw [← Lrn.toLericoneSeq_n, LericoneSeq.faithfulNorm_toLericoneSeq, hrnx, Lrn.cTransform_n] at hz
    rw [LericoneSeq.faithfulNorm_toLericoneSeq, hrx]
    exact LericoneSeq.n.inj hz
  · have hrx : x.faithfulReduct = x := Lrn.snocC_injective (by
      rw [Lrn.snocC_faithfulReduct]
      exact LericoneSeq.faithfulReduct_eq_self_of_hasNN_eq_false hwnn)
    rw [LericoneSeq.faithfulNorm_snocC, hrx]

/-- Truth lemma on $\tilde{t}$-fixed sequences for open faithfully saturated branches: if `B` is
open and faithfully saturated, `z.faithfulNorm = z`, and `⟨z, i, C⟩ ∈ B`, then
`(faithfulBranchAssign B).eval z C = i`. -/
theorem faithfulBranchAssign_eval_of_mem_of_fixed {B : Set (SignedTriple α)}
    (hopen : ¬ IsClosedBranch B) (hsat : IsFaithfulSaturated B) :
    ∀ (C : RelevantFormula α) (z : LericoneSeq) (i : Bool),
      z.faithfulNorm = z → ⟨z, i, C⟩ ∈ B → (faithfulBranchAssign B).eval z C = i := by
  intro C
  induction C with
  | var p =>
    intro z i hz hmem
    cases i
    · rw [LericoneAssign.eval_var, faithfulBranchAssign_def, LericoneAssign.faithfulNormalize_apply,
        hz, branchAssign_apply_eq_false_iff]
      exact fun htrue ↦ hopen (isClosedBranch_iff.mpr ⟨z, .var p, htrue, hmem⟩)
    · rw [LericoneAssign.eval_var, faithfulBranchAssign_def, LericoneAssign.faithfulNormalize_apply,
        hz, branchAssign_apply_eq_true_iff]
      exact hmem
  | and B₁ B₂ ih₁ ih₂ =>
    intro z i hz hmem; cases i
    · rcases hsat.1.mem_false_and hmem with h | h
      · simp [ih₁ z false hz h]
      · simp [ih₂ z false hz h]
    · obtain ⟨h₁, h₂⟩ := hsat.1.mem_true_and hmem
      simp [ih₁ z true hz h₁, ih₂ z true hz h₂]
  | or B₁ B₂ ih₁ ih₂ =>
    intro z i hz hmem; cases i
    · obtain ⟨h₁, h₂⟩ := hsat.1.mem_false_or hmem
      simp [ih₁ z false hz h₁, ih₂ z false hz h₂]
    · rcases hsat.1.mem_true_or hmem with h | h
      · simp [ih₁ z true hz h]
      · simp [ih₂ z true hz h]
  | neg C ih =>
    intro z i hz hmem
    have hstep : ⟨.n z, !i, C⟩ ∈ B := by
      cases i
      · exact hsat.1.mem_false_neg hmem
      · exact hsat.1.mem_true_neg hmem
    cases z with
    | n w =>
      have hw : ⟨w, !i, C⟩ ∈ B := hsat.2 _ hstep w (FaithfulStep.head w)
      have hiw := ih w (!i) (faithfulNorm_of_faithfulNorm_n hz) hw
      rw [LericoneAssign.eval_neg,
        (isFaithful_faithfulBranchAssign B).eval_eq (FaithfulEquiv.n_n w) C, hiw, Bool.not_not]
    | eps =>
      rw [LericoneAssign.eval_neg,
        ih (.n .eps) (!i) (faithfulNorm_n_eq_of_ne_n hz rfl) hstep, Bool.not_not]
    | c =>
      rw [LericoneAssign.eval_neg,
        ih (.n .c) (!i) (faithfulNorm_n_eq_of_ne_n hz rfl) hstep, Bool.not_not]
    | l u =>
      have hnn : (LericoneSeq.n (.l u)).hasNN = false := by
        rw [LericoneSeq.hasNN_n_l, ← LericoneSeq.hasNN_l]
        exact hasNN_eq_false_of_faithfulNorm_eq hz
      rw [LericoneAssign.eval_neg,
        ih (.n (.l u)) (!i) (faithfulNorm_n_eq_of_ne_n hz hnn) hstep, Bool.not_not]
    | r u =>
      have hnn : (LericoneSeq.n (.r u)).hasNN = false := by
        rw [LericoneSeq.hasNN_n_r, ← LericoneSeq.hasNN_r]
        exact hasNN_eq_false_of_faithfulNorm_eq hz
      rw [LericoneAssign.eval_neg,
        ih (.n (.r u)) (!i) (faithfulNorm_n_eq_of_ne_n hz hnn) hstep, Bool.not_not]
  | imp B₁ B₂ ih₁ ih₂ =>
    intro z i hz hmem
    by_cases hze : z = .eps
    · subst hze; cases i
      · obtain ⟨h₁, h₂⟩ := hsat.1.mem_eps_false_imp hmem
        simp [ih₁ .c true rfl h₁, ih₂ .c false rfl h₂]
      · rcases hsat.1.mem_eps_true_imp hmem with h | h
        · simp [ih₁ .c false rfl h]
        · simp [ih₂ .c true rfl h]
    · have hzfn : z.faithfulNorm ≠ .eps := hz.symm ▸ hze
      have hlf : (LericoneSeq.l z).faithfulNorm = .l z := by
        rw [LericoneSeq.faithfulNorm_l_of_ne_eps hzfn, hz]
      have hrf : (LericoneSeq.r z).faithfulNorm = .r z := by
        rw [LericoneSeq.faithfulNorm_r_of_ne_eps hzfn, hz]
      rw [LericoneAssign.eval_imp_of_ne_eps _ hze]; cases i
      · obtain ⟨h₁, h₂⟩ := hsat.1.mem_ne_eps_false_imp hze hmem
        simp [ih₁ (.l z) true hlf h₁, ih₂ (.r z) false hrf h₂]
      · rcases hsat.1.mem_ne_eps_true_imp hze hmem with h | h
        · simp [ih₁ (.l z) false hlf h]
        · simp [ih₂ (.r z) true hrf h]

/-- Completeness of the faithful tableau calculus $\vdash^\sim$ (contrapositive form): if
$X \nvdash^\sim A$, then $X \nvDash_{\mathsf{LRCN}^\sim} A$. -/
theorem not_faithfulLericoneEntails_of_not_tableauProvesFaithful {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} (h : ¬ TableauProvesFaithful X A) : ¬ FaithfulLericoneEntails X A := by
  obtain ⟨B, hsub, hopen, hsat⟩ := exists_open_faithfulSaturated_superset h
  intro hent
  have hsatF := hent (faithfulBranchAssign B) (isFaithful_faithfulBranchAssign B)
  rw [LericoneAssign.satisfies_iff_forall_eval_eq_true] at hsatF
  have hA : (faithfulBranchAssign B).eval .eps A = false :=
    faithfulBranchAssign_eval_of_mem_of_fixed hopen hsat A .eps false rfl
      (hsub (mem_initialBranch_iff.mpr (Or.inr rfl)))
  have hX : ∀ D ∈ X, (faithfulBranchAssign B).eval .eps D = true := fun D hDX ↦
    faithfulBranchAssign_eval_of_mem_of_fixed hopen hsat D .eps true rfl
      (hsub (mem_initialBranch_iff.mpr (Or.inl ⟨D, hDX, rfl⟩)))
  rw [hsatF hX] at hA; cases hA

/-- Completeness of the faithful tableau calculus $\vdash^\sim$: if
$X \vDash_{\mathsf{LRCN}^\sim} A$, then $X \vdash^\sim A$. -/
theorem tableauProvesFaithful_of_faithfulLericoneEntails {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} (h : FaithfulLericoneEntails X A) : TableauProvesFaithful X A := by
  by_contra hnt; exact not_faithfulLericoneEntails_of_not_tableauProvesFaithful hnt h

/-- Soundness and completeness of the faithful tableau calculus: $X \vdash^\sim A$ if and only if
$X \vDash_{\mathsf{LRCN}^\sim} A$. -/
theorem tableauProvesFaithful_iff_faithfulLericoneEntails {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} : TableauProvesFaithful X A ↔ FaithfulLericoneEntails X A :=
  ⟨faithfulLericoneEntails_of_tableauProvesFaithful,
    tableauProvesFaithful_of_faithfulLericoneEntails⟩

/-! ### Completeness of $\vdash^\sim_{\mathrm{norm}}$ and Repaired Lemma 26 -/

private theorem exists_finset_subset_of_faithfulClosedFromNorm2 {S : Set (SignedTriple α)}
    (h : FaithfulClosedFromNorm2 S) :
    ∃ F : Finset (SignedTriple α), (↑F : Set (SignedTriple α)) ⊆ S ∧
      FaithfulClosedFromNorm2 (↑F : Set (SignedTriple α)) := by
  classical
  induction h with
  | closed hc =>
    obtain ⟨x, y, C, hxy, ht, hfa⟩ := hc
    refine ⟨{⟨x, true, C⟩, ⟨y, false, C⟩}, ?_, .closed ⟨x, y, C, hxy, by simp, by simp⟩⟩
    intro u hu
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl <;> assumption
  | @step S t ht _ ih =>
    let F_of (Δ : List (SignedTriple α)) : Finset (SignedTriple α) :=
      if hΔ : Δ ∈ tripleRuleAdds t then
        (ih (S ∪ {u | u ∈ Δ}) ((isTripleExtension_iff_of_mem ht).mpr ⟨Δ, hΔ, rfl⟩)).choose
      else ∅
    have hF_spec : ∀ Δ ∈ tripleRuleAdds t,
        (↑(F_of Δ) : Set (SignedTriple α)) ⊆ S ∪ {u | u ∈ Δ} ∧
        FaithfulClosedFromNorm2 (↑(F_of Δ) : Set (SignedTriple α)) := fun Δ hΔ ↦ by
      simp only [F_of, hΔ, ↓reduceDIte]
      exact (ih (S ∪ {u | u ∈ Δ}) ((isTripleExtension_iff_of_mem ht).mpr ⟨Δ, hΔ, rfl⟩)).choose_spec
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

/-- Soundness and completeness of the $\tilde{t}$-normalized calculus
$X \vdash^\sim_{\mathrm{norm}} A \iff X \vDash_{\mathsf{LRCN}^\sim} A$. -/
theorem tableauProvesFaithfulNorm2_iff_faithfulLericoneEntails {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} : TableauProvesFaithfulNorm2 X A ↔ FaithfulLericoneEntails X A := by
  refine ⟨faithfulLericoneEntails_of_tableauProvesFaithfulNorm2, fun hent ↦ ?_⟩
  by_contra hopen
  let 𝒞 : Set (Set (SignedTriple α)) := {S | initialBranch X A ⊆ S ∧ ¬ FaithfulClosedFromNorm2 S}
  have hchain : ∀ c ⊆ 𝒞, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ 𝒞, ∀ S ∈ c, S ⊆ ub := by
    intro c hc𝒞 hch hcne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun _ hS ↦ Set.subset_sUnion_of_mem hS⟩
    · obtain ⟨S, hSc⟩ := hcne; exact Set.Subset.trans (hc𝒞 hSc).1 (Set.subset_sUnion_of_mem hSc)
    · intro hU
      obtain ⟨F, hFsub, hFcl⟩ := exists_finset_subset_of_faithfulClosedFromNorm2 hU
      obtain ⟨S, hSc, hFS⟩ := exists_mem_chain_superset_finset hch hcne F hFsub
      exact (hc𝒞 hSc).2 (hFcl.mono hFS)
  obtain ⟨B, hS₀B, hmax⟩ :=
    zorn_subset_nonempty 𝒞 hchain (initialBranch X A) ⟨Set.Subset.rfl, hopen⟩
  have hB𝒞 : B ∈ 𝒞 := hmax.prop
  have hopenB : ¬ IsNormClosedBranch B := fun hc ↦ hB𝒞.2 (.closed hc)
  have hsatB : IsSaturated B := isSaturated_iff.mpr fun t ht ↦ by
    by_contra hnsat; push Not at hnsat
    exact hB𝒞.2 <| .step t ht fun S' hExt ↦ by
      by_contra hnotcl
      have hS'𝒞 : S' ∈ 𝒞 := ⟨Set.Subset.trans hS₀B (isTripleExtension_subset hExt), hnotcl⟩
      exact hnsat S' hExt (hmax.le_of_ge hS'𝒞 (isTripleExtension_subset hExt))
  classical
  let f : LericoneAssign α := fun z p ↦
    decide (∃ x : LericoneSeq, x.faithfulNorm = z.faithfulNorm ∧ ⟨x, true, .var p⟩ ∈ B)
  have hf : f.IsFaithful := LericoneAssign.isFaithful_of_eq_faithfulNorm fun z p ↦ by
    simp only [f, LericoneSeq.faithfulNorm_faithfulNorm]
  have hconfB : ConformsTo f B := conformsTo_iff.mpr fun t ht ↦ by
    rcases t with ⟨x, i, C⟩; dsimp only
    induction C generalizing x i with
    | var p =>
      cases i
      · rw [LericoneAssign.eval_var]; simp only [f, decide_eq_false_iff_not]
        rintro ⟨x', hx', hx'B⟩; exact hopenB ⟨x', x, .var p, hx', hx'B, ht⟩
      · rw [LericoneAssign.eval_var]; simp only [f, decide_eq_true_eq]
        exact ⟨x, rfl, ht⟩
    | and B₁ B₂ ih₁ ih₂ =>
      cases i
      · rcases hsatB.mem_false_and ht with h | h
        · simp [ih₁ _ _ h]
        · simp [ih₂ _ _ h]
      · obtain ⟨h₁, h₂⟩ := hsatB.mem_true_and ht; simp [ih₁ _ _ h₁, ih₂ _ _ h₂]
    | or B₁ B₂ ih₁ ih₂ =>
      cases i
      · obtain ⟨h₁, h₂⟩ := hsatB.mem_false_or ht; simp [ih₁ _ _ h₁, ih₂ _ _ h₂]
      · rcases hsatB.mem_true_or ht with h | h
        · simp [ih₁ _ _ h]
        · simp [ih₂ _ _ h]
    | neg C ih =>
      cases i
      · simp [ih _ _ (hsatB.mem_false_neg ht)]
      · simp [ih _ _ (hsatB.mem_true_neg ht)]
    | imp B₁ B₂ ih₁ ih₂ =>
      by_cases hx : x = .eps
      · subst hx; cases i
        · obtain ⟨h₁, h₂⟩ := hsatB.mem_eps_false_imp ht; simp [ih₁ _ _ h₁, ih₂ _ _ h₂]
        · rcases hsatB.mem_eps_true_imp ht with h | h
          · simp [ih₁ _ _ h]
          · simp [ih₂ _ _ h]
      · rw [LericoneAssign.eval_imp_of_ne_eps _ hx]; cases i
        · obtain ⟨h₁, h₂⟩ := hsatB.mem_ne_eps_false_imp hx ht; simp [ih₁ _ _ h₁, ih₂ _ _ h₂]
        · rcases hsatB.mem_ne_eps_true_imp hx ht with h | h
          · simp [ih₁ _ _ h]
          · simp [ih₂ _ _ h]
  exact (not_satisfies_iff_conformsTo_initialBranch.mpr (hconfB.mono hS₀B)) (hent f hf)

/-- Equivalence of the faithful tableau calculus and normalized-closure tableau calculus:
$X \vdash^\sim A$ if and only if $X \vdash^\sim_{\mathrm{norm}} A$. -/
theorem tableauProvesFaithful_iff_tableauProvesFaithfulNorm2 {X : Set (RelevantFormula α)}
    {A : RelevantFormula α} : TableauProvesFaithful X A ↔ TableauProvesFaithfulNorm2 X A :=
  tableauProvesFaithful_iff_faithfulLericoneEntails.trans
    tableauProvesFaithfulNorm2_iff_faithfulLericoneEntails.symm

end Papers.arxiv_2409_08942
