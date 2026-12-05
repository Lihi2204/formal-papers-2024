module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Olarte, Elaine Pimentel,
   "Multi-modalities and non-commutativity/associativity in functorial linear logic: a case
   study", arXiv:2404.11445, https://arxiv.org/abs/2404.11445. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11445.Defs

/-! # Non-Commutative, Non-Associative Multi-Modal Linear Logic (`acLL`)

This module formalizes Section 2 (`main.tex:508-558`) and the substructural/preorder properties
discussed in Section 1 (`main.tex:454-500`) of Carlos Olarte and Elaine Pimentel, *"Multi-modalities
and non-commutativity/associativity in functorial linear logic: a case study"* (`arXiv:2404.11445`).

## Main definitions

- `Formula.HasSubexpAxiom` and `TreeCtx.AllHasSubexpAxiom`: leaf-level substructural axiom side
  conditions for `C`, `W`, `A1`, `A2`, `E`.
- `NonEmptyTree.UpsetRestrict` and `TreeCtx.UpsetRestrict`: the upset restriction `Γ^{↑(i)}`
  filtering banged leaves in `↑(i)` and dropping weakenable leaves outside `↑(i)`
  (`main.tex:527-558`).
- `AcLLSeq`, `AcLLProof`, and `AcLLJudgement` (with `Cslib.Logic.HasInferenceSystem`): the sequent
  calculus `acLL` over tree-shaped contexts (`main.tex:508-558`).

## Main results

- `TreeCtx.UpsetRestrict.unique` and `TreeCtx.UpsetRestrict.exists_iff`: determinism and exact
  existence characterization of `Γ^{↑(i)}`.
- `acLL_axiom_C`, `acLL_axiom_W`, `acLL_axiom_E_fwd`, `acLL_axiom_E_bwd`, `acLL_axiom_A1`,
  `acLL_axiom_A2`, `acLL_axiom_K`, `acLL_axiom_T`, `acLL_axiom_4`: derivability of all
  substructural and `LL`-style modal axioms (`main.tex:478-500`).
- `acLL_bang_atom_iff` and `acLL_non_canonical`: `!ᵇ p ⇒ !ᵃ p` is derivable in `acLL` iff `a ≤ b`
  (`main.tex:454-462`).
- `example1_upsetRestrict_of_W`, `example1_provable_of_W`, `example1_no_upsetRestrict_of_not_W`,
  `example1_unprovable_atomic`, `example1_counterexample_nonAtomicC_one`,
  `example1_counterexample_nonAtomicC_zero`, and `example1_nonvacuity`: complete formalization of
  Example 1 (`ex:preceq`, `main.tex:532-558`), including the clarifying counterexample when `C` is
  not atomic (`C = 1` or `C = 0`) and the sharp unprovability theorem when `A, B, C` are atomic.
-/

public section

namespace Papers.arxiv_2404_11445

universe u v

/-! ## Substructural Side Conditions and Upset Restriction `Γ^{↑(i)}` -/

/-- A formula satisfies substructural axiom `a` under `sig` if it is `!ʲ F` with `a ∈ sig.axioms j`.
-/
def Formula.HasSubexpAxiom {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) (a : SubexpAxiom) : Formula I Atom → Prop
  | .bang j _ => a ∈ sig.axioms j
  | _ => False

/-- `Formula.HasSubexpAxiom` on `!ʲ F`. -/
@[simp]
theorem Formula.hasSubexpAxiom_bang {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) (a : SubexpAxiom) (j : I) (F : Formula I Atom) :
    Formula.HasSubexpAxiom sig a (.bang j F) ↔ a ∈ sig.axioms j := by
  rfl

/-- `Formula.HasSubexpAxiom` is false on an atomic formula. -/
@[simp]
theorem Formula.hasSubexpAxiom_atom {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) (a : SubexpAxiom) (p : Atom) :
    ¬ Formula.HasSubexpAxiom sig a (.atom p) := by
  intro h
  exact h

/-- Characterization of `Formula.HasSubexpAxiom`. -/
theorem Formula.hasSubexpAxiom_iff {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) (a : SubexpAxiom) (F : Formula I Atom) :
    Formula.HasSubexpAxiom sig a F ↔ ∃ j A, F = .bang j A ∧ a ∈ sig.axioms j := by
  cases F with
  | bang j A =>
    constructor
    · intro h; exact ⟨j, A, rfl, h⟩
    · rintro ⟨j', A', hEq, h⟩
      injection hEq with hj _
      exact hj ▸ h
  | _ =>
    constructor
    · intro h; exact False.elim h
    · rintro ⟨_, _, hEq, _⟩; cases hEq

/-- Every leaf in `Δ` is a banged formula `!ʲ F` whose index carries substructural axiom `a`. -/
def TreeCtx.AllHasSubexpAxiom {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) (a : SubexpAxiom) (Δ : TreeCtx (Formula I Atom)) : Prop :=
  TreeCtx.AllLeaves (Formula.HasSubexpAxiom sig a) Δ

/-- `AllHasSubexpAxiom` on a single banged leaf. -/
theorem TreeCtx.allHasSubexpAxiom_single_bang {I : Type u} [Preorder I] {Atom : Type v}
    {sig : SubexpSignature I} {a : SubexpAxiom} {j : I} {F : Formula I Atom}
    (h : a ∈ sig.axioms j) :
    TreeCtx.AllHasSubexpAxiom sig a (some (.leaf (.bang j F))) := by
  unfold AllHasSubexpAxiom
  rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf, Formula.hasSubexpAxiom_bang]
  exact h

/-- Leaf-level extraction from `TreeCtx.AllHasSubexpAxiom`. -/
theorem TreeCtx.allHasSubexpAxiom_iff_forall_mem_leaves {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) (a : SubexpAxiom) (Δ : TreeCtx (Formula I Atom)) :
    TreeCtx.AllHasSubexpAxiom sig a Δ ↔ ∀ F ∈ Δ.leaves, Formula.HasSubexpAxiom sig a F := by
  unfold AllHasSubexpAxiom
  exact TreeCtx.allLeaves_iff_forall_mem_leaves _ Δ

/-- Upset restriction `t^{↑(i)} = Γ'` on non-empty tree contexts (`main.tex:527, 531-558`):
- leaves `!ʲ F` with `i ≤ j` are retained;
- leaves `!ᵏ F` with `¬(i ≤ k)` and `W ∈ f(k)` are removed (`none`);
- internal nodes combine restricted children via `TreeCtx.mkNode`. -/
inductive NonEmptyTree.UpsetRestrict {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) (i : I) :
    NonEmptyTree (Formula I Atom) → TreeCtx (Formula I Atom) → Prop where
  /-- Keep `!ʲ F` when `j ∈ ↑(i)`. -/
  | keep {j : I} {F : Formula I Atom} (hij : i ≤ j) :
      UpsetRestrict sig i (.leaf (.bang j F)) (some (.leaf (.bang j F)))
  /-- Drop `!ᵏ F` when `k ∉ ↑(i)` and `W ∈ f(k)`. -/
  | drop {k : I} {F : Formula I Atom} (hnot : ¬(i ≤ k)) (hw : SubexpAxiom.W ∈ sig.axioms k) :
      UpsetRestrict sig i (.leaf (.bang k F)) none
  /-- Recursively restrict left and right subtrees, collapsing empty children via `mkNode`. -/
  | node {l r : NonEmptyTree (Formula I Atom)} {l' r' : TreeCtx (Formula I Atom)}
      (hl : UpsetRestrict sig i l l') (hr : UpsetRestrict sig i r r') :
      UpsetRestrict sig i (.node l r) (TreeCtx.mkNode l' r')

/-- Upset restriction `Γ^{↑(i)} = Γ'` lifted to `TreeCtx` (`main.tex:527, 531-558`). -/
inductive TreeCtx.UpsetRestrict {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) (i : I) :
    TreeCtx (Formula I Atom) → TreeCtx (Formula I Atom) → Prop where
  /-- The empty context restricts to the empty context. -/
  | none : UpsetRestrict sig i none none
  /-- A non-empty tree restricts via `NonEmptyTree.UpsetRestrict`. -/
  | some {t : NonEmptyTree (Formula I Atom)} {Γ' : TreeCtx (Formula I Atom)}
      (h : NonEmptyTree.UpsetRestrict sig i t Γ') :
      UpsetRestrict sig i (some t) Γ'

/-- `NonEmptyTree.UpsetRestrict` is deterministic. -/
theorem NonEmptyTree.UpsetRestrict.unique {I : Type u} [Preorder I] {Atom : Type v}
    {sig : SubexpSignature I} {i : I} {t : NonEmptyTree (Formula I Atom)}
    {Γ₁ Γ₂ : TreeCtx (Formula I Atom)}
    (h₁ : NonEmptyTree.UpsetRestrict sig i t Γ₁) (h₂ : NonEmptyTree.UpsetRestrict sig i t Γ₂) :
    Γ₁ = Γ₂ := by
  induction h₁ generalizing Γ₂ with
  | keep hij =>
    cases h₂ with
    | keep _ => rfl
    | drop hnot _ => exact absurd hij hnot
  | drop hnot _ =>
    cases h₂ with
    | keep hij => exact absurd hij hnot
    | drop _ _ => rfl
  | node hl hr ihl ihr =>
    cases h₂ with
    | node hl' hr' => rw [ihl hl', ihr hr']

/-- `TreeCtx.UpsetRestrict` is deterministic: whenever `Γ^{↑(i)}` exists, it is unique. -/
theorem TreeCtx.UpsetRestrict.unique {I : Type u} [Preorder I] {Atom : Type v}
    {sig : SubexpSignature I} {i : I} {Γ Γ₁ Γ₂ : TreeCtx (Formula I Atom)}
    (h₁ : TreeCtx.UpsetRestrict sig i Γ Γ₁) (h₂ : TreeCtx.UpsetRestrict sig i Γ Γ₂) :
    Γ₁ = Γ₂ := by
  cases h₁ with
  | none =>
    cases h₂
    rfl
  | some ht₁ =>
    cases h₂ with
    | some ht₂ => exact ht₁.unique ht₂

/-- Exact existence criterion for `NonEmptyTree.UpsetRestrict`. -/
theorem NonEmptyTree.UpsetRestrict.exists_iff {I : Type u} [Preorder I] {Atom : Type v}
    {sig : SubexpSignature I} {i : I} {t : NonEmptyTree (Formula I Atom)} :
    (∃ Γ', NonEmptyTree.UpsetRestrict sig i t Γ') ↔
      t.AllLeaves (fun F ↦ ∃ j A, F = .bang j A ∧ (i ≤ j ∨ SubexpAxiom.W ∈ sig.axioms j)) := by
  induction t with
  | leaf F =>
    rw [NonEmptyTree.allLeaves_leaf]
    constructor
    · rintro ⟨Γ', h⟩
      cases h with
      | keep hij => exact ⟨_, _, rfl, Or.inl hij⟩
      | drop _ hw => exact ⟨_, _, rfl, Or.inr hw⟩
    · rintro ⟨j, A, rfl, h⟩
      classical
      by_cases hij : i ≤ j
      · exact ⟨Option.some (.leaf (.bang j A)), .keep hij⟩
      · rcases h with hij' | hw
        · exact absurd hij' hij
        · exact ⟨Option.none, .drop hij hw⟩
  | node l r ihl ihr =>
    rw [NonEmptyTree.allLeaves_node_iff, ← ihl, ← ihr]
    constructor
    · rintro ⟨Γ', h⟩
      cases h with
      | node hl hr => exact ⟨⟨_, hl⟩, ⟨_, hr⟩⟩
    · rintro ⟨⟨l', hl⟩, ⟨r', hr⟩⟩
      exact ⟨TreeCtx.mkNode l' r', .node hl hr⟩

/-- Exact existence criterion for `Γ^{↑(i)}` on `TreeCtx`. -/
theorem TreeCtx.UpsetRestrict.exists_iff {I : Type u} [Preorder I] {Atom : Type v}
    {sig : SubexpSignature I} {i : I} {Γ : TreeCtx (Formula I Atom)} :
    (∃ Γ', TreeCtx.UpsetRestrict sig i Γ Γ') ↔
      TreeCtx.AllLeaves
        (fun F ↦ ∃ j A, F = .bang j A ∧ (i ≤ j ∨ SubexpAxiom.W ∈ sig.axioms j)) Γ := by
  cases Γ with
  | none =>
    constructor
    · intro _
      exact TreeCtx.allLeaves_none _
    · intro _
      exact ⟨Option.none, .none⟩
  | some t =>
    rw [TreeCtx.allLeaves_some]
    constructor
    · rintro ⟨Γ', h⟩
      cases h with
      | some ht => exact NonEmptyTree.UpsetRestrict.exists_iff.mp ⟨Γ', ht⟩
    · intro h
      rcases NonEmptyTree.UpsetRestrict.exists_iff.mpr h with ⟨Γ', ht⟩
      exact ⟨Γ', .some ht⟩

/-- Every leaf surviving in `Γ^{↑(i)}` was already a leaf of `Γ` and is of the form `!ʲ F` with
`i ≤ j`. -/
theorem NonEmptyTree.UpsetRestrict.allLeaves_of {I : Type u} [Preorder I] {Atom : Type v}
    {sig : SubexpSignature I} {i : I} {P : Formula I Atom → Prop}
    {t : NonEmptyTree (Formula I Atom)} {Γ' : TreeCtx (Formula I Atom)}
    (h : NonEmptyTree.UpsetRestrict sig i t Γ') (hP : t.AllLeaves P) :
    TreeCtx.AllLeaves (fun F ↦ P F ∧ ∃ j A, F = .bang j A ∧ i ≤ j) Γ' := by
  induction h with
  | keep hij =>
    rw [NonEmptyTree.allLeaves_leaf] at hP
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf]
    exact ⟨hP, _, _, rfl, hij⟩
  | drop _ _ =>
    exact TreeCtx.allLeaves_none _
  | node hl hr ihl ihr =>
    rw [NonEmptyTree.allLeaves_node_iff] at hP
    rw [TreeCtx.allLeaves_mkNode_iff]
    exact ⟨ihl hP.1, ihr hP.2⟩

/-- Lifting `allLeaves_of` to `TreeCtx.UpsetRestrict`. -/
theorem TreeCtx.UpsetRestrict.allLeaves_of {I : Type u} [Preorder I] {Atom : Type v}
    {sig : SubexpSignature I} {i : I} {P : Formula I Atom → Prop}
    {Γ Γ' : TreeCtx (Formula I Atom)}
    (h : TreeCtx.UpsetRestrict sig i Γ Γ') (hP : TreeCtx.AllLeaves P Γ) :
    TreeCtx.AllLeaves (fun F ↦ P F ∧ ∃ j A, F = .bang j A ∧ i ≤ j) Γ' := by
  cases h with
  | none => exact TreeCtx.allLeaves_none _
  | some ht =>
    rw [TreeCtx.allLeaves_some] at hP
    exact ht.allLeaves_of hP

/-! ## The Sequent Calculus `acLL` -/

/-- A sequent `Γ ⇒ F` in the non-commutative, non-associative linear logic `acLL`
(`main.tex:508-558`). -/
@[ext]
structure AcLLSeq (I : Type u) (Atom : Type v) where
  /-- Tree-shaped antecedent context `Γ`. -/
  lhs : TreeCtx (Formula I Atom)
  /-- Single intuitionistic succedent formula `F`. -/
  rhs : Formula I Atom
  deriving DecidableEq

/-- Cut-free sequent derivations in `acLL` over a subexponential signature `sig`
(`main.tex:508-558`). -/
inductive AcLLProof {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) : AcLLSeq I Atom → Prop where
  /-- Identity axiom `A ⇒ A`. -/
  | init (A : Formula I Atom) : AcLLProof sig ⟨some (.leaf A), A⟩
  /-- Right rule for multiplicative unit `∅ ⇒ 1`. -/
  | oneR : AcLLProof sig ⟨none, .one⟩
  /-- Left rule for multiplicative unit `Γ{1} ⇒ G` from `Γ{∅} ⇒ G`. -/
  | oneL {c : TreeHole (Formula I Atom)} {G : Formula I Atom}
      (h : AcLLProof sig ⟨c.fill none, G⟩) :
      AcLLProof sig ⟨c.fill (some (.leaf .one)), G⟩
  /-- Left rule for additive falsity `Γ{0} ⇒ G`. -/
  | zeroL (c : TreeHole (Formula I Atom)) (G : Formula I Atom) :
      AcLLProof sig ⟨c.fill (some (.leaf .zero)), G⟩
  /-- Left tensor rule `Γ{A ⊗ B} ⇒ G` from `Γ{(A, B)} ⇒ G`. -/
  | tensorL {c : TreeHole (Formula I Atom)} {A B G : Formula I Atom}
      (h : AcLLProof sig ⟨c.fill (some (.node (.leaf A) (.leaf B))), G⟩) :
      AcLLProof sig ⟨c.fill (some (.leaf (.tensor A B))), G⟩
  /-- Right tensor rule `(Γ₁, Γ₂) ⇒ A ⊗ B`. -/
  | tensorR {Γ₁ Γ₂ : TreeCtx (Formula I Atom)} {A B : Formula I Atom}
      (h₁ : AcLLProof sig ⟨Γ₁, A⟩) (h₂ : AcLLProof sig ⟨Γ₂, B⟩) :
      AcLLProof sig ⟨TreeCtx.mkNode Γ₁ Γ₂, .tensor A B⟩
  /-- Right implication rule `Γ ⇒ A ⊸ B` from `(A, Γ) ⇒ B`. -/
  | limpR {Γ : TreeCtx (Formula I Atom)} {A B : Formula I Atom}
      (h : AcLLProof sig ⟨TreeCtx.mkNode (some (.leaf A)) Γ, B⟩) :
      AcLLProof sig ⟨Γ, .limp A B⟩
  /-- Left implication rule `Γ{(Δ, A ⊸ B)} ⇒ G` from `Δ ⇒ A` and `Γ{B} ⇒ G`. -/
  | limpL {c : TreeHole (Formula I Atom)} {Δ : TreeCtx (Formula I Atom)}
      {A B G : Formula I Atom}
      (h₁ : AcLLProof sig ⟨Δ, A⟩) (h₂ : AcLLProof sig ⟨c.fill (some (.leaf B)), G⟩) :
      AcLLProof sig ⟨c.fill (TreeCtx.mkNode Δ (some (.leaf (.limp A B)))), G⟩
  /-- Right left-residual rule `Γ ⇒ B ∘- A` from `(Γ, A) ⇒ B`. -/
  | blaR {Γ : TreeCtx (Formula I Atom)} {A B : Formula I Atom}
      (h : AcLLProof sig ⟨TreeCtx.mkNode Γ (some (.leaf A)), B⟩) :
      AcLLProof sig ⟨Γ, .bla B A⟩
  /-- Left left-residual rule `Γ{(B ∘- A, Δ)} ⇒ G` from `Δ ⇒ A` and `Γ{B} ⇒ G`. -/
  | blaL {c : TreeHole (Formula I Atom)} {Δ : TreeCtx (Formula I Atom)}
      {A B G : Formula I Atom}
      (h₁ : AcLLProof sig ⟨Δ, A⟩) (h₂ : AcLLProof sig ⟨c.fill (some (.leaf B)), G⟩) :
      AcLLProof sig ⟨c.fill (TreeCtx.mkNode (some (.leaf (.bla B A))) Δ), G⟩
  /-- First left additive conjunction rule `Γ{A & B} ⇒ G` from `Γ{A} ⇒ G`. -/
  | withL1 {c : TreeHole (Formula I Atom)} {A B G : Formula I Atom}
      (h : AcLLProof sig ⟨c.fill (some (.leaf A)), G⟩) :
      AcLLProof sig ⟨c.fill (some (.leaf (.with A B))), G⟩
  /-- Second left additive conjunction rule `Γ{A & B} ⇒ G` from `Γ{B} ⇒ G`. -/
  | withL2 {c : TreeHole (Formula I Atom)} {A B G : Formula I Atom}
      (h : AcLLProof sig ⟨c.fill (some (.leaf B)), G⟩) :
      AcLLProof sig ⟨c.fill (some (.leaf (.with A B))), G⟩
  /-- Right additive conjunction rule `Γ ⇒ A & B`. -/
  | withR {Γ : TreeCtx (Formula I Atom)} {A B : Formula I Atom}
      (h₁ : AcLLProof sig ⟨Γ, A⟩) (h₂ : AcLLProof sig ⟨Γ, B⟩) :
      AcLLProof sig ⟨Γ, .with A B⟩
  /-- Left additive disjunction rule `Γ{A ⊕ B} ⇒ G`. -/
  | oplusL {c : TreeHole (Formula I Atom)} {A B G : Formula I Atom}
      (h₁ : AcLLProof sig ⟨c.fill (some (.leaf A)), G⟩)
      (h₂ : AcLLProof sig ⟨c.fill (some (.leaf B)), G⟩) :
      AcLLProof sig ⟨c.fill (some (.leaf (.oplus A B))), G⟩
  /-- First right additive disjunction rule `Γ ⇒ A ⊕ B` from `Γ ⇒ A`. -/
  | oplusR1 {Γ : TreeCtx (Formula I Atom)} {A B : Formula I Atom}
      (h : AcLLProof sig ⟨Γ, A⟩) :
      AcLLProof sig ⟨Γ, .oplus A B⟩
  /-- Second right additive disjunction rule `Γ ⇒ A ⊕ B` from `Γ ⇒ B`. -/
  | oplusR2 {Γ : TreeCtx (Formula I Atom)} {A B : Formula I Atom}
      (h : AcLLProof sig ⟨Γ, B⟩) :
      AcLLProof sig ⟨Γ, .oplus A B⟩
  /-- Dereliction rule `!ⁱ L`: `Γ{!ⁱ A} ⇒ G` from `Γ{A} ⇒ G`. -/
  | bangL {c : TreeHole (Formula I Atom)} {i : I} {A G : Formula I Atom}
      (h : AcLLProof sig ⟨c.fill (some (.leaf A)), G⟩) :
      AcLLProof sig ⟨c.fill (some (.leaf (.bang i A))), G⟩
  /-- Promotion rule `!ⁱ R`: `Γ ⇒ !ⁱ F` from `Γ^{↑(i)} ⇒ F` (`main.tex:527`). -/
  | bangR {Γ Γ' : TreeCtx (Formula I Atom)} {i : I} {F : Formula I Atom}
      (hres : TreeCtx.UpsetRestrict sig i Γ Γ') (h : AcLLProof sig ⟨Γ', F⟩) :
      AcLLProof sig ⟨Γ, .bang i F⟩
  /-- Contraction rule `C` on contexts carrying `C`. -/
  | contraction {c : TreeHole (Formula I Atom)} {Δ : TreeCtx (Formula I Atom)}
      {G : Formula I Atom}
      (hC : TreeCtx.AllHasSubexpAxiom sig .C Δ)
      (h : AcLLProof sig ⟨c.fill (TreeCtx.mkNode Δ Δ), G⟩) :
      AcLLProof sig ⟨c.fill Δ, G⟩
  /-- Weakening rule `W` on contexts carrying `W`. -/
  | weakening {c : TreeHole (Formula I Atom)} {Δ : TreeCtx (Formula I Atom)}
      {G : Formula I Atom}
      (hW : TreeCtx.AllHasSubexpAxiom sig .W Δ)
      (h : AcLLProof sig ⟨c.fill none, G⟩) :
      AcLLProof sig ⟨c.fill Δ, G⟩
  /-- Left exchange rule `E1`: `Γ{(!ᵉ Δ₁, Δ₂)} ⇒ G` from `Γ{(Δ₂, !ᵉ Δ₁)} ⇒ G` (`main.tex:527`). -/
  | exchange1 {c : TreeHole (Formula I Atom)} {Δ₁ Δ₂ : TreeCtx (Formula I Atom)}
      {G : Formula I Atom}
      (hE : TreeCtx.AllHasSubexpAxiom sig .E Δ₁)
      (h : AcLLProof sig ⟨c.fill (TreeCtx.mkNode Δ₂ Δ₁), G⟩) :
      AcLLProof sig ⟨c.fill (TreeCtx.mkNode Δ₁ Δ₂), G⟩
  /-- Right exchange rule `E2`: `Γ{(Δ₁, !ᵉ Δ₂)} ⇒ G` from `Γ{(!ᵉ Δ₂, Δ₁)} ⇒ G` (`main.tex:529`). -/
  | exchange2 {c : TreeHole (Formula I Atom)} {Δ₁ Δ₂ : TreeCtx (Formula I Atom)}
      {G : Formula I Atom}
      (hE : TreeCtx.AllHasSubexpAxiom sig .E Δ₂)
      (h : AcLLProof sig ⟨c.fill (TreeCtx.mkNode Δ₂ Δ₁), G⟩) :
      AcLLProof sig ⟨c.fill (TreeCtx.mkNode Δ₁ Δ₂), G⟩
  /-- Associativity rule `A1`: `Γ{(!ᵃ Δ₁, (Δ₂, Δ₃))} ⇒ G` from `Γ{((!ᵃ Δ₁, Δ₂), Δ₃)} ⇒ G`. -/
  | assoc1 {c : TreeHole (Formula I Atom)} {Δ₁ Δ₂ Δ₃ : TreeCtx (Formula I Atom)}
      {G : Formula I Atom}
      (hA1 : TreeCtx.AllHasSubexpAxiom sig .A1 Δ₁)
      (h : AcLLProof sig ⟨c.fill (TreeCtx.mkNode (TreeCtx.mkNode Δ₁ Δ₂) Δ₃), G⟩) :
      AcLLProof sig ⟨c.fill (TreeCtx.mkNode Δ₁ (TreeCtx.mkNode Δ₂ Δ₃)), G⟩
  /-- Associativity rule `A2`: `Γ{((Δ₁, Δ₂), !ᵃ Δ₃)} ⇒ G` from `Γ{(Δ₁, (Δ₂, !ᵃ Δ₃))} ⇒ G`. -/
  | assoc2 {c : TreeHole (Formula I Atom)} {Δ₁ Δ₂ Δ₃ : TreeCtx (Formula I Atom)}
      {G : Formula I Atom}
      (hA2 : TreeCtx.AllHasSubexpAxiom sig .A2 Δ₃)
      (h : AcLLProof sig ⟨c.fill (TreeCtx.mkNode Δ₁ (TreeCtx.mkNode Δ₂ Δ₃)), G⟩) :
      AcLLProof sig ⟨c.fill (TreeCtx.mkNode (TreeCtx.mkNode Δ₁ Δ₂) Δ₃), G⟩

/-- A bundled `acLL` judgement pairing a subexponential signature with an `acLL` sequent, enabling
integration with `Cslib.Logic.HasInferenceSystem`. -/
structure AcLLJudgement (I : Type u) [Preorder I] (Atom : Type v) where
  /-- The underlying subexponential signature. -/
  sig : SubexpSignature I
  /-- The sequent to be derived. -/
  seq : AcLLSeq I Atom

/-- `AcLLJudgement` instantiates `Cslib.Logic.HasInferenceSystem` via `AcLLProof`. -/
instance instHasInferenceSystemAcLL {I : Type u} [Preorder I] {Atom : Type v} :
    Cslib.Logic.HasInferenceSystem (AcLLJudgement I Atom) where
  derivation j := AcLLProof j.sig j.seq

/-! ## Substructural, Modal, and Preorder Theorems in `acLL` -/

/-- Axiom `C`: `!ⁱ F ⊸ !ⁱ F ⊗ !ⁱ F` when `C ∈ f(i)` (`main.tex:482`). -/
theorem acLL_axiom_C {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {i : I} (hC : SubexpAxiom.C ∈ sig.axioms i)
    (F : Formula I Atom) :
    AcLLProof sig ⟨none, .limp (.bang i F) (.tensor (.bang i F) (.bang i F))⟩ := by
  apply AcLLProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have h1 : AcLLProof sig
      ⟨TreeHole.top.fill (some (.leaf (.bang i F))), .tensor (.bang i F) (.bang i F)⟩ := by
    refine AcLLProof.contraction (TreeCtx.allHasSubexpAxiom_single_bang hC) ?_
    simpa only [TreeHole.fill_top] using
      AcLLProof.tensorR (AcLLProof.init (.bang i F)) (AcLLProof.init (.bang i F))
  simpa only [TreeHole.fill_top] using h1

/-- Axiom `W`: `!ⁱ F ⊸ 1` when `W ∈ f(i)` (`main.tex:483`). -/
theorem acLL_axiom_W {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {i : I} (hW : SubexpAxiom.W ∈ sig.axioms i)
    (F : Formula I Atom) :
    AcLLProof sig ⟨none, .limp (.bang i F) .one⟩ := by
  apply AcLLProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have h1 : AcLLProof sig ⟨TreeHole.top.fill (some (.leaf (.bang i F))), .one⟩ := by
    refine AcLLProof.weakening (TreeCtx.allHasSubexpAxiom_single_bang hW) ?_
    simpa only [TreeHole.fill_top] using AcLLProof.oneR (sig := sig)
  simpa only [TreeHole.fill_top] using h1

/-- Axiom `E` (forward): `(!ⁱ F) ⊗ G ⊸ G ⊗ (!ⁱ F)` when `E ∈ f(i)` (`main.tex:484`). -/
theorem acLL_axiom_E_fwd {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {i : I} (hE : SubexpAxiom.E ∈ sig.axioms i)
    (F G : Formula I Atom) :
    AcLLProof sig ⟨none, .limp (.tensor (.bang i F) G) (.tensor G (.bang i F))⟩ := by
  apply AcLLProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have h1 : AcLLProof sig
      ⟨TreeHole.top.fill (some (.leaf (.tensor (.bang i F) G))), .tensor G (.bang i F)⟩ := by
    apply AcLLProof.tensorL
    have h2 : AcLLProof sig
        ⟨TreeHole.top.fill (TreeCtx.mkNode (some (.leaf (.bang i F))) (some (.leaf G))),
          .tensor G (.bang i F)⟩ := by
      refine AcLLProof.exchange1 (TreeCtx.allHasSubexpAxiom_single_bang hE) ?_
      simpa only [TreeHole.fill_top] using
        AcLLProof.tensorR (AcLLProof.init G) (AcLLProof.init (.bang i F))
    simpa only [TreeHole.fill_top, TreeCtx.mkNode_some_some] using h2
  simpa only [TreeHole.fill_top] using h1

/-- Axiom `E` (backward): `G ⊗ (!ⁱ F) ⊸ (!ⁱ F) ⊗ G` when `E ∈ f(i)` (`main.tex:484`). -/
theorem acLL_axiom_E_bwd {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {i : I} (hE : SubexpAxiom.E ∈ sig.axioms i)
    (F G : Formula I Atom) :
    AcLLProof sig ⟨none, .limp (.tensor G (.bang i F)) (.tensor (.bang i F) G)⟩ := by
  apply AcLLProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have h1 : AcLLProof sig
      ⟨TreeHole.top.fill (some (.leaf (.tensor G (.bang i F)))), .tensor (.bang i F) G⟩ := by
    apply AcLLProof.tensorL
    have h2 : AcLLProof sig
        ⟨TreeHole.top.fill (TreeCtx.mkNode (some (.leaf G)) (some (.leaf (.bang i F)))),
          .tensor (.bang i F) G⟩ := by
      refine AcLLProof.exchange2 (TreeCtx.allHasSubexpAxiom_single_bang hE) ?_
      simpa only [TreeHole.fill_top] using
        AcLLProof.tensorR (AcLLProof.init (.bang i F)) (AcLLProof.init G)
    simpa only [TreeHole.fill_top, TreeCtx.mkNode_some_some] using h2
  simpa only [TreeHole.fill_top] using h1

/-- Axiom `A1`: `!ⁱ F ⊗ (G ⊗ H) ⊸ (!ⁱ F ⊗ G) ⊗ H` when `A1 ∈ f(i)` (`main.tex:488`). -/
theorem acLL_axiom_A1 {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {i : I} (hA1 : SubexpAxiom.A1 ∈ sig.axioms i)
    (F G H : Formula I Atom) :
    AcLLProof sig
      ⟨none, .limp (.tensor (.bang i F) (.tensor G H)) (.tensor (.tensor (.bang i F) G) H)⟩ := by
  apply AcLLProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have hstep1 : AcLLProof sig
      ⟨TreeHole.top.fill (some (.leaf (.tensor (.bang i F) (.tensor G H)))),
        .tensor (.tensor (.bang i F) G) H⟩ := by
    apply AcLLProof.tensorL
    rw [TreeHole.fill_top]
    have hstep2 : AcLLProof sig
        ⟨(TreeHole.right (.leaf (.bang i F)) .top).fill (some (.leaf (.tensor G H))),
          .tensor (.tensor (.bang i F) G) H⟩ := by
      apply AcLLProof.tensorL
      have hstep3 : AcLLProof sig
          ⟨TreeHole.top.fill
            (TreeCtx.mkNode (some (.leaf (.bang i F)))
              (TreeCtx.mkNode (some (.leaf G)) (some (.leaf H)))),
            .tensor (.tensor (.bang i F) G) H⟩ := by
        refine AcLLProof.assoc1 (TreeCtx.allHasSubexpAxiom_single_bang hA1) ?_
        simpa only [TreeHole.fill_top] using
          AcLLProof.tensorR
            (AcLLProof.tensorR (AcLLProof.init (.bang i F)) (AcLLProof.init G))
            (AcLLProof.init H)
      simpa only [TreeHole.fill_right, TreeHole.fill_top, TreeCtx.mkNode_some_some] using hstep3
    simpa only [TreeHole.fill_right, TreeHole.fill_top, TreeCtx.mkNode_some_some] using hstep2
  simpa only [TreeHole.fill_top] using hstep1

/-- Axiom `A2`: `(G ⊗ H) ⊗ !ⁱ F ⊸ G ⊗ (H ⊗ !ⁱ F)` when `A2 ∈ f(i)` (`main.tex:489`). -/
theorem acLL_axiom_A2 {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {i : I} (hA2 : SubexpAxiom.A2 ∈ sig.axioms i)
    (F G H : Formula I Atom) :
    AcLLProof sig
      ⟨none, .limp (.tensor (.tensor G H) (.bang i F)) (.tensor G (.tensor H (.bang i F)))⟩ := by
  apply AcLLProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have hstep1 : AcLLProof sig
      ⟨TreeHole.top.fill (some (.leaf (.tensor (.tensor G H) (.bang i F)))),
        .tensor G (.tensor H (.bang i F))⟩ := by
    apply AcLLProof.tensorL
    rw [TreeHole.fill_top]
    have hstep2 : AcLLProof sig
        ⟨(TreeHole.left .top (.leaf (.bang i F))).fill (some (.leaf (.tensor G H))),
          .tensor G (.tensor H (.bang i F))⟩ := by
      apply AcLLProof.tensorL
      have hstep3 : AcLLProof sig
          ⟨TreeHole.top.fill
            (TreeCtx.mkNode (TreeCtx.mkNode (some (.leaf G)) (some (.leaf H)))
              (some (.leaf (.bang i F)))),
            .tensor G (.tensor H (.bang i F))⟩ := by
        refine AcLLProof.assoc2 (TreeCtx.allHasSubexpAxiom_single_bang hA2) ?_
        simpa only [TreeHole.fill_top] using
          AcLLProof.tensorR
            (AcLLProof.init G)
            (AcLLProof.tensorR (AcLLProof.init H) (AcLLProof.init (.bang i F)))
      simpa only [TreeHole.fill_left, TreeHole.fill_top, TreeCtx.mkNode_some_some] using hstep3
    simpa only [TreeHole.fill_left, TreeHole.fill_top, TreeCtx.mkNode_some_some] using hstep2
  simpa only [TreeHole.fill_top] using hstep1

/-- Axiom `K`: `!ⁱ(F ⊸ G) ⊸ !ⁱ F ⊸ !ⁱ G` holds in `acLL` (`main.tex:497`). -/
theorem acLL_axiom_K {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) (i : I) (F G : Formula I Atom) :
    AcLLProof sig ⟨none, .limp (.bang i (.limp F G)) (.limp (.bang i F) (.bang i G))⟩ := by
  apply AcLLProof.limpR
  rw [TreeCtx.mkNode_none_right]
  apply AcLLProof.limpR
  rw [TreeCtx.mkNode_some_some]
  apply AcLLProof.bangR (Γ' := some (.node (.leaf (.bang i F)) (.leaf (.bang i (.limp F G)))))
  · simpa only [TreeCtx.mkNode_some_some] using
      TreeCtx.UpsetRestrict.some (.node (.keep (le_refl i)) (.keep (le_refl i)))
  · have h1 : AcLLProof sig
        ⟨(TreeHole.left .top (.leaf (.bang i (.limp F G)))).fill
          (some (.leaf (.bang i F))), G⟩ := by
      apply AcLLProof.bangL
      have h2 : AcLLProof sig
          ⟨(TreeHole.right (.leaf F) .top).fill (some (.leaf (.bang i (.limp F G)))), G⟩ := by
        apply AcLLProof.bangL
        have h3 : AcLLProof sig
            ⟨TreeHole.top.fill (TreeCtx.mkNode (some (.leaf F)) (some (.leaf (.limp F G)))), G⟩ :=
          AcLLProof.limpL (AcLLProof.init F)
            (by simpa only [TreeHole.fill_top] using AcLLProof.init G)
        simpa only [TreeHole.fill_right, TreeHole.fill_top, TreeCtx.mkNode_some_some] using h3
      simpa only [TreeHole.fill_left, TreeHole.fill_right, TreeHole.fill_top,
        TreeCtx.mkNode_some_some] using h2
    simpa only [TreeHole.fill_left, TreeHole.fill_top, TreeCtx.mkNode_some_some] using h1

/-- Axiom `T`: `!ⁱ F ⊸ F` holds in `acLL` (`main.tex:478-479, 499`). -/
theorem acLL_axiom_T {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) (i : I) (F : Formula I Atom) :
    AcLLProof sig ⟨none, .limp (.bang i F) F⟩ := by
  apply AcLLProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have h1 : AcLLProof sig ⟨TreeHole.top.fill (some (.leaf (.bang i F))), F⟩ :=
    AcLLProof.bangL (by simpa only [TreeHole.fill_top] using AcLLProof.init F)
  simpa only [TreeHole.fill_top] using h1

/-- Axiom `4`: `!ⁱ F ⊸ !ⁱ !ⁱ F` holds in `acLL` (`main.tex:478-479, 499`). -/
theorem acLL_axiom_4 {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) (i : I) (F : Formula I Atom) :
    AcLLProof sig ⟨none, .limp (.bang i F) (.bang i (.bang i F))⟩ := by
  apply AcLLProof.limpR
  rw [TreeCtx.mkNode_none_right]
  apply AcLLProof.bangR (Γ' := some (.leaf (.bang i F)))
  · exact .some (.keep (le_refl i))
  · exact AcLLProof.init (.bang i F)

/-- Preorder monotonicity: if `a ≤ b`, then `!ᵇ F ⇒ !ᵃ F` is derivable in `acLL`
(`main.tex:462`). -/
theorem acLL_bang_mono {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {a b : I} (hab : a ≤ b) (F : Formula I Atom) :
    AcLLProof sig ⟨some (.leaf (.bang b F)), .bang a F⟩ := by
  apply AcLLProof.bangR (Γ' := some (.leaf (.bang b F)))
  · exact .some (.keep hab)
  · have h1 : AcLLProof sig ⟨TreeHole.top.fill (some (.leaf (.bang b F))), F⟩ :=
      AcLLProof.bangL (by simpa only [TreeHole.fill_top] using AcLLProof.init F)
    simpa only [TreeHole.fill_top] using h1

/-- Implicational form of preorder monotonicity: `a ≤ b → ⊢ !ᵇ F ⊸ !ᵃ F` (`main.tex:462`). -/
theorem acLL_bang_mono_limp {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {a b : I} (hab : a ≤ b) (F : Formula I Atom) :
    AcLLProof sig ⟨none, .limp (.bang b F) (.bang a F)⟩ := by
  apply AcLLProof.limpR
  rw [TreeCtx.mkNode_none_right]
  exact acLL_bang_mono sig hab F

private lemma treeHole_fill_ne_none_of_leaves {α : Type*} (c : TreeHole α) {t : TreeCtx α}
    (ht : t.leaves ≠ []) : c.fill t ≠ none := by
  intro h
  rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
  have h0 : l ++ t.leaves ++ r = [] := by
    rw [← hlr, h, TreeCtx.leaves_none]
  simp only [List.append_eq_nil_iff] at h0
  exact ht h0.1.2

private lemma treeHole_fill_eq_none_imp {α : Type*} {c : TreeHole α} {t : TreeCtx α}
    (h : c.fill t = none) : t = none := by
  cases t with
  | none => rfl
  | some tr =>
    exact absurd h (treeHole_fill_ne_none_of_leaves c (by simpa using tr.leaves_ne_nil))

private lemma mkNode_eq_none_iff {α : Type*} {Γ Δ : TreeCtx α} :
    TreeCtx.mkNode Γ Δ = none ↔ Γ = none ∧ Δ = none := by
  cases Γ <;> cases Δ <;> simp

private lemma acLL_no_empty_atom {I : Type u} [Preorder I] {Atom : Type v}
    {sig : SubexpSignature I} {p : Atom} :
    ∀ {seq : AcLLSeq I Atom}, AcLLProof sig seq →
      seq.lhs = none → seq.rhs = .atom p → False := by
  intro seq hproof
  induction hproof with
  | init _ => intro hl; cases hl
  | oneR => intro _ hr; cases hr
  | oneL _ _ =>
    intro hl
    exact absurd hl (treeHole_fill_ne_none_of_leaves _ (by simp))
  | zeroL c _ =>
    intro hl
    exact absurd hl (treeHole_fill_ne_none_of_leaves c (by simp))
  | tensorL _ _ =>
    intro hl
    exact absurd hl (treeHole_fill_ne_none_of_leaves _ (by simp))
  | tensorR _ _ _ _ => intro _ hr; cases hr
  | limpR _ _ => intro _ hr; cases hr
  | limpL _ _ _ _ =>
    intro hl
    exact absurd hl (treeHole_fill_ne_none_of_leaves _ (by simp))
  | blaR _ _ => intro _ hr; cases hr
  | blaL _ _ _ _ =>
    intro hl
    exact absurd hl (treeHole_fill_ne_none_of_leaves _ (by simp))
  | withL1 _ _ =>
    intro hl
    exact absurd hl (treeHole_fill_ne_none_of_leaves _ (by simp))
  | withL2 _ _ =>
    intro hl
    exact absurd hl (treeHole_fill_ne_none_of_leaves _ (by simp))
  | withR _ _ _ _ => intro _ hr; cases hr
  | oplusL _ _ _ _ =>
    intro hl
    exact absurd hl (treeHole_fill_ne_none_of_leaves _ (by simp))
  | oplusR1 _ _ => intro _ hr; cases hr
  | oplusR2 _ _ => intro _ hr; cases hr
  | bangL _ _ =>
    intro hl
    exact absurd hl (treeHole_fill_ne_none_of_leaves _ (by simp))
  | bangR _ _ _ => intro _ hr; cases hr
  | contraction _ _ ih =>
    intro hl hr
    have hΔ := treeHole_fill_eq_none_imp hl
    subst hΔ
    exact ih (by simpa using hl) hr
  | weakening _ _ ih =>
    intro hl hr
    have hΔ := treeHole_fill_eq_none_imp hl
    subst hΔ
    exact ih hl hr
  | exchange1 _ _ ih =>
    intro hl hr
    rcases mkNode_eq_none_iff.mp (treeHole_fill_eq_none_imp hl) with ⟨rfl, rfl⟩
    exact ih hl hr
  | exchange2 _ _ ih =>
    intro hl hr
    rcases mkNode_eq_none_iff.mp (treeHole_fill_eq_none_imp hl) with ⟨rfl, rfl⟩
    exact ih hl hr
  | assoc1 _ _ ih =>
    intro hl hr
    rcases mkNode_eq_none_iff.mp (treeHole_fill_eq_none_imp hl) with ⟨rfl, h23⟩
    rcases mkNode_eq_none_iff.mp h23 with ⟨rfl, rfl⟩
    exact ih (by simpa only [TreeCtx.mkNode_none_left] using hl) hr
  | assoc2 _ _ ih =>
    intro hl hr
    rcases mkNode_eq_none_iff.mp (treeHole_fill_eq_none_imp hl) with ⟨h12, rfl⟩
    rcases mkNode_eq_none_iff.mp h12 with ⟨rfl, rfl⟩
    exact ih (by simpa only [TreeCtx.mkNode_none_left] using hl) hr

private lemma acLL_no_bang_not_le {I : Type u} [Preorder I] {Atom : Type v}
    {sig : SubexpSignature I} {a b : I} {p : Atom} (hnot : ¬(a ≤ b)) :
    ∀ {seq : AcLLSeq I Atom}, AcLLProof sig seq →
      TreeCtx.AllLeaves (fun F ↦ F = .atom p ∨ F = .bang b (.atom p)) seq.lhs →
      seq.rhs = .bang a (.atom p) → False := by
  intro seq hproof
  induction hproof with
  | init A =>
    intro hall hr
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at hall
    change A = .bang a (.atom p) at hr
    rw [hr] at hall
    rcases hall with h1 | h2
    · cases h1
    · injection h2 with hba _
      exact hnot (hba ▸ le_refl a)
  | oneR => intro _ hr; cases hr
  | oneL _ _ =>
    intro hall
    have h := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h <;> cases h
  | zeroL _ _ =>
    intro hall
    have h := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h <;> cases h
  | tensorL _ _ =>
    intro hall
    have h := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h <;> cases h
  | tensorR _ _ _ _ => intro _ hr; cases hr
  | limpR _ _ => intro _ hr; cases hr
  | limpL _ _ _ _ =>
    intro hall
    have h := ((TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)).2
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h <;> cases h
  | blaR _ _ => intro _ hr; cases hr
  | blaL _ _ _ _ =>
    intro hall
    have h := ((TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)).1
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h <;> cases h
  | withL1 _ _ =>
    intro hall
    have h := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h <;> cases h
  | withL2 _ _ =>
    intro hall
    have h := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h <;> cases h
  | withR _ _ _ _ => intro _ hr; cases hr
  | oplusL _ _ _ _ =>
    intro hall
    have h := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h <;> cases h
  | oplusR1 _ _ => intro _ hr; cases hr
  | oplusR2 _ _ => intro _ hr; cases hr
  | bangL _ ih =>
    intro hall hr
    have h := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h1 | h2
    · cases h1
    · injection h2 with _ hA
      subst hA
      have hleaf : TreeCtx.AllLeaves
          (fun F : Formula I Atom ↦ F = .atom p ∨ F = .bang b (.atom p))
          (some (.leaf (.atom p))) := by
        rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf]
        exact Or.inl rfl
      exact ih (TreeHole.allLeaves_fill_of hall hleaf) hr
  | @bangR Γ Γ' idx F hres hsub _ =>
    intro hall hr
    change Formula.bang idx F = Formula.bang a (.atom p) at hr
    injection hr with hi hF
    subst hi
    subst hF
    have hΓ' := hres.allLeaves_of hall
    have hnone : Γ' = none := by
      cases Γ' with
      | none => rfl
      | some t =>
        exfalso
        rw [TreeCtx.allLeaves_some] at hΓ'
        have hex : ∃ x ∈ t.leaves, True := by
          cases ht : t.leaves with
          | nil => exact absurd ht t.leaves_ne_nil
          | cons x xs => exact ⟨x, by simp, trivial⟩
        rcases hex with ⟨x, hx, _⟩
        have hx' := (t.allLeaves_iff_forall_mem_leaves _).mp hΓ' x hx
        rcases hx' with ⟨hx1 | hx2, j, A, hjb, haj⟩
        · rw [hx1] at hjb
          cases hjb
        · rw [hx2] at hjb
          injection hjb with hbj _
          exact hnot (hbj ▸ haj)
    exact acLL_no_empty_atom hsub hnone rfl
  | contraction _ _ ih =>
    intro hall hr
    have hΔ := TreeHole.allLeaves_of_fill hall
    have hΔ2 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨hΔ, hΔ⟩
    exact ih (TreeHole.allLeaves_fill_of hall hΔ2) hr
  | weakening _ _ ih =>
    intro hall hr
    exact ih (TreeHole.allLeaves_fill_of hall (TreeCtx.allLeaves_none _)) hr
  | exchange1 _ _ ih =>
    intro hall hr
    have h12 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)
    exact ih (TreeHole.allLeaves_fill_of hall
      ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h12.2, h12.1⟩)) hr
  | exchange2 _ _ ih =>
    intro hall hr
    have h12 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)
    exact ih (TreeHole.allLeaves_fill_of hall
      ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h12.2, h12.1⟩)) hr
  | assoc1 _ _ ih =>
    intro hall hr
    have h1 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)
    have h2 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp h1.2
    exact ih (TreeHole.allLeaves_fill_of hall
      ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr
        ⟨(TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h1.1, h2.1⟩, h2.2⟩)) hr
  | assoc2 _ _ ih =>
    intro hall hr
    have h1 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)
    have h2 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp h1.1
    exact ih (TreeHole.allLeaves_fill_of hall
      ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr
        ⟨h2.1, (TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h2.2, h1.2⟩⟩)) hr

/-- Preorder characterization in `acLL`: for an atomic proposition `p`, `!ᵇ p ⇒ !ᵃ p` is derivable
if and only if `a ≤ b` (`main.tex:462`). -/
theorem acLL_bang_atom_iff {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) (a b : I) (p : Atom) :
    AcLLProof sig ⟨some (.leaf (.bang b (.atom p))), .bang a (.atom p)⟩ ↔ a ≤ b := by
  constructor
  · intro h
    classical
    by_contra hnot
    have hall : TreeCtx.AllLeaves
        (fun F : Formula I Atom ↦ F = .atom p ∨ F = .bang b (.atom p))
        (some (.leaf (.bang b (.atom p)))) := by
      rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf]
      exact Or.inr rfl
    exact acLL_no_bang_not_le hnot h hall rfl
  · intro hab
    exact acLL_bang_mono sig hab (.atom p)

/-- Non-canonicity of subexponentials in `acLL`: if `¬(a ≤ b)`, then `!ᵇ p ⇒ !ᵃ p` is not
derivable (`main.tex:454-456`). -/
theorem acLL_non_canonical {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {a b : I} (hnot : ¬(a ≤ b)) (p : Atom) :
    ¬ AcLLProof sig ⟨some (.leaf (.bang b (.atom p))), .bang a (.atom p)⟩ := by
  rw [acLL_bang_atom_iff]
  exact hnot

/-! ## Example 1 (`ex:preceq`, `main.tex:532-558`) -/

/-- The three-leaf tree context `Γ = (!ⁱ A, (!ʲ B, !ᵏ C))` of Example 1 and Example 2
(`main.tex:533, 704`). -/
def example1Ctx {I : Type u} {Atom : Type v} (i j k : I)
    (A B C : Formula I Atom) : TreeCtx (Formula I Atom) :=
  some (.node (.leaf (.bang i A)) (.node (.leaf (.bang j B)) (.leaf (.bang k C))))

/-- Skeleton embedding of `example1Ctx`. -/
@[simp]
theorem example1Ctx_toSkeleton {I : Type u} {Atom : Type v} (i j k : I)
    (A B C : Formula I Atom) :
    (example1Ctx i j k A B C).toSkeleton =
      some (.node (.leaf (some (.bang i A)))
        (.node (.leaf (some (.bang j B))) (.leaf (some (.bang k C))))) := by
  unfold example1Ctx
  simp

/-- Underlying empty-hole skeleton of `example1Ctx`. -/
@[simp]
theorem example1Ctx_skeleton {I : Type u} {Atom : Type v} (i j k : I)
    (A B C : Formula I Atom) :
    (example1Ctx i j k A B C).skeleton =
      some (.node (.leaf none) (.node (.leaf none) (.leaf none))) := by
  unfold example1Ctx
  simp

/-- Example 1 (`ex:preceq`, `main.tex:533`): when `i ≤ j`, `¬(i ≤ k)`, and `W ∈ f(k)`, the upset
restriction `Γ^{↑(i)}` equals `(!ⁱ A, !ʲ B)`. -/
theorem example1_upsetRestrict_of_W {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {i j k : I}
    (hij : i ≤ j) (hnik : ¬(i ≤ k)) (hwk : SubexpAxiom.W ∈ sig.axioms k)
    (A B C : Formula I Atom) :
    TreeCtx.UpsetRestrict sig i (example1Ctx i j k A B C)
      (some (.node (.leaf (.bang i A)) (.leaf (.bang j B)))) := by
  unfold example1Ctx
  have hright : NonEmptyTree.UpsetRestrict sig i
      (.node (.leaf (.bang j B)) (.leaf (.bang k C))) (some (.leaf (.bang j B))) := by
    simpa only [TreeCtx.mkNode_none_right] using
      NonEmptyTree.UpsetRestrict.node (.keep hij) (.drop hnik hwk)
  simpa only [TreeCtx.mkNode_some_some] using
    TreeCtx.UpsetRestrict.some (.node (.keep (le_refl i)) hright)

/-- Example 1 (`ex:preceq`, `main.tex:533-557`): when `i ≤ j`, `¬(i ≤ k)`, and `W ∈ f(k)`, the
sequent `(!ⁱ A, (!ʲ B, !ᵏ C)) ⇒ !ⁱ(A ⊗ B)` is derivable in `acLL` for all formulas `A, B, C`. -/
theorem example1_provable_of_W {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {i j k : I}
    (hij : i ≤ j) (hnik : ¬(i ≤ k)) (hwk : SubexpAxiom.W ∈ sig.axioms k)
    (A B C : Formula I Atom) :
    AcLLProof sig ⟨example1Ctx i j k A B C, .bang i (.tensor A B)⟩ := by
  apply AcLLProof.bangR (example1_upsetRestrict_of_W sig hij hnik hwk A B C)
  have h1 : AcLLProof sig ⟨some (.leaf (.bang i A)), A⟩ := by
    simpa only [TreeHole.fill_top] using
      AcLLProof.bangL (sig := sig) (c := .top) (i := i)
        (by simpa only [TreeHole.fill_top] using AcLLProof.init A)
  have h2 : AcLLProof sig ⟨some (.leaf (.bang j B)), B⟩ := by
    simpa only [TreeHole.fill_top] using
      AcLLProof.bangL (sig := sig) (c := .top) (i := j)
        (by simpa only [TreeHole.fill_top] using AcLLProof.init B)
  simpa only [TreeCtx.mkNode_some_some] using AcLLProof.tensorR h1 h2

/-- Example 1 (`ex:preceq`, `main.tex:557`): if `¬(i ≤ k)` and `W ∉ f(k)`, then `Γ^{↑(i)}` cannot
be built, so no derivation of `Γ ⇒ !ⁱ(A ⊗ B)` can conclude with promotion `!ⁱ R`. -/
theorem example1_no_upsetRestrict_of_not_W {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {i j k : I}
    (hnik : ¬(i ≤ k)) (hnwk : SubexpAxiom.W ∉ sig.axioms k)
    (A B C : Formula I Atom) :
    ¬ ∃ Γ', TreeCtx.UpsetRestrict sig i (example1Ctx i j k A B C) Γ' := by
  rw [TreeCtx.UpsetRestrict.exists_iff]
  unfold example1Ctx
  rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_node_iff, NonEmptyTree.allLeaves_node_iff]
  intro hall
  have hk := hall.2.2
  rw [NonEmptyTree.allLeaves_leaf] at hk
  rcases hk with ⟨m, D, hEq, hle | hW⟩
  · injection hEq with hkm _
    exact hnik (hkm ▸ hle)
  · injection hEq with hkm _
    exact hnwk (hkm ▸ hW)

private lemma example1_unprovable_aux {I : Type u} [Preorder I] {Atom : Type v}
    {sig : SubexpSignature I} {i j k : I} {a b c : Atom}
    (hnik : ¬(i ≤ k)) (hnwk : SubexpAxiom.W ∉ sig.axioms k) :
    ∀ {seq : AcLLSeq I Atom}, AcLLProof sig seq →
      TreeCtx.AllLeaves (fun F ↦
        F = .atom a ∨ F = .bang i (.atom a) ∨
        F = .atom b ∨ F = .bang j (.atom b) ∨
        F = .atom c ∨ F = .bang k (.atom c)) seq.lhs →
      (∃ x ∈ seq.lhs.leaves, x = .atom c ∨ x = .bang k (.atom c)) →
      seq.rhs = .bang i (.tensor (.atom a) (.atom b)) → False := by
  intro seq hproof
  induction hproof with
  | init A =>
    intro hall _ hr
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at hall
    change A = .bang i (.tensor (.atom a) (.atom b)) at hr
    rw [hr] at hall
    rcases hall with h | h | h | h | h | h <;> cases h
  | oneR => intro _ _ hr; cases hr
  | oneL _ _ =>
    intro hall
    have h := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h | h | h | h | h <;> cases h
  | zeroL _ _ =>
    intro hall
    have h := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h | h | h | h | h <;> cases h
  | tensorL _ _ =>
    intro hall
    have h := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h | h | h | h | h <;> cases h
  | tensorR _ _ _ _ => intro _ _ hr; cases hr
  | limpR _ _ => intro _ _ hr; cases hr
  | limpL _ _ _ _ =>
    intro hall
    have h := ((TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)).2
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h | h | h | h | h <;> cases h
  | blaR _ _ => intro _ _ hr; cases hr
  | blaL _ _ _ _ =>
    intro hall
    have h := ((TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)).1
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h | h | h | h | h <;> cases h
  | withL1 _ _ =>
    intro hall
    have h := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h | h | h | h | h <;> cases h
  | withL2 _ _ =>
    intro hall
    have h := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h | h | h | h | h <;> cases h
  | withR _ _ _ _ => intro _ _ hr; cases hr
  | oplusL _ _ _ _ =>
    intro hall
    have h := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at h
    rcases h with h | h | h | h | h | h <;> cases h
  | oplusR1 _ _ => intro _ _ hr; cases hr
  | oplusR2 _ _ => intro _ _ hr; cases hr
  | bangL _ ih =>
    intro hall hmem hr
    rename_i hole idx A G _
    have hA := TreeHole.allLeaves_of_fill hall
    rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf] at hA
    have hA' : TreeCtx.AllLeaves (fun F ↦
        F = .atom a ∨ F = .bang i (.atom a) ∨
        F = .atom b ∨ F = .bang j (.atom b) ∨
        F = .atom c ∨ F = .bang k (.atom c)) (some (.leaf A)) := by
      rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf]
      rcases hA with h | h | h | h | h | h
      · cases h
      · injection h with _ hEq; exact Or.inl hEq
      · cases h
      · injection h with _ hEq; exact Or.inr (Or.inr (Or.inl hEq))
      · cases h
      · injection h with _ hEq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq))))
    have hmem' : ∃ x ∈ (hole.fill (some (.leaf A))).leaves,
        x = .atom c ∨ x = .bang k (.atom c) := by
      rcases hole.leaves_fill_decomp with ⟨l, r, hlr⟩
      rw [hlr] at hmem ⊢
      rcases hmem with ⟨x, hx, hxc⟩
      simp only [TreeCtx.leaves_some, NonEmptyTree.leaves_leaf, List.mem_append,
        List.mem_singleton] at hx ⊢
      rcases hx with (hxl | rfl) | hxr
      · exact ⟨x, Or.inl (Or.inl hxl), hxc⟩
      · rcases hxc with h1 | h2
        · cases h1
        · injection h2 with _ hAeq
          exact ⟨A, Or.inl (Or.inr rfl), Or.inl hAeq⟩
      · exact ⟨x, Or.inr hxr, hxc⟩
    exact ih (TreeHole.allLeaves_fill_of hall hA') hmem' hr
  | @bangR Γ Γ' idx F hres _ _ =>
    intro _ hmem hr
    change Formula.bang idx F = Formula.bang i (.tensor (.atom a) (.atom b)) at hr
    injection hr with hidx _
    subst hidx
    have hall : TreeCtx.AllLeaves
        (fun G : Formula I Atom ↦
          ∃ m D, G = .bang m D ∧ (idx ≤ m ∨ SubexpAxiom.W ∈ sig.axioms m)) Γ :=
      TreeCtx.UpsetRestrict.exists_iff.mp ⟨Γ', hres⟩
    rcases hmem with ⟨x, hx, hxc⟩
    have hx' := (TreeCtx.allLeaves_iff_forall_mem_leaves _ _).mp hall x hx
    rcases hx' with ⟨m, D, hEq, hle | hW⟩
    · rcases hxc with h1 | h2
      · rw [h1] at hEq; cases hEq
      · rw [h2] at hEq; injection hEq with hkm _; exact hnik (hkm ▸ hle)
    · rcases hxc with h1 | h2
      · rw [h1] at hEq; cases hEq
      · rw [h2] at hEq; injection hEq with hkm _; exact hnwk (hkm ▸ hW)
  | contraction _ _ ih =>
    intro hall hmem hr
    rename_i hole Δ _ _ _
    have hΔ := TreeHole.allLeaves_of_fill hall
    have hall' := TreeHole.allLeaves_fill_of hall
      ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨hΔ, hΔ⟩)
    have hmem' : ∃ x ∈ (hole.fill (TreeCtx.mkNode Δ Δ)).leaves,
        x = .atom c ∨ x = .bang k (.atom c) := by
      rcases hole.leaves_fill_decomp with ⟨l, r, hlr⟩
      rw [hlr] at hmem ⊢
      rcases hmem with ⟨x, hx, hxc⟩
      simp only [TreeCtx.leaves_mkNode, List.mem_append] at hx ⊢
      rcases hx with (hxl | hxΔ) | hxr
      · exact ⟨x, Or.inl (Or.inl hxl), hxc⟩
      · exact ⟨x, Or.inl (Or.inr (Or.inl hxΔ)), hxc⟩
      · exact ⟨x, Or.inr hxr, hxc⟩
    exact ih hall' hmem' hr
  | weakening hW _ ih =>
    intro hall hmem hr
    rename_i hole Δ _ _
    have hall' := TreeHole.allLeaves_fill_of hall (TreeCtx.allLeaves_none _)
    have hmem' : ∃ x ∈ (hole.fill none).leaves, x = .atom c ∨ x = .bang k (.atom c) := by
      rcases hole.leaves_fill_decomp with ⟨l, r, hlr⟩
      rw [hlr] at hmem ⊢
      rcases hmem with ⟨x, hx, hxc⟩
      simp only [TreeCtx.leaves_none, List.append_nil, List.mem_append] at hx ⊢
      rcases hx with (hxl | hxΔ) | hxr
      · exact ⟨x, Or.inl hxl, hxc⟩
      · exfalso
        have hWx := (TreeCtx.allHasSubexpAxiom_iff_forall_mem_leaves sig .W Δ).mp hW x hxΔ
        rcases hxc with rfl | rfl
        · exact Formula.hasSubexpAxiom_atom sig .W c hWx
        · exact hnwk ((Formula.hasSubexpAxiom_bang sig .W k (.atom c)).mp hWx)
      · exact ⟨x, Or.inr hxr, hxc⟩
    exact ih hall' hmem' hr
  | exchange1 _ _ ih =>
    intro hall hmem hr
    rename_i hole Δ₁ Δ₂ _ _ _
    have h12 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)
    have hall' := TreeHole.allLeaves_fill_of hall
      ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h12.2, h12.1⟩)
    have hmem' : ∃ x ∈ (hole.fill (TreeCtx.mkNode Δ₂ Δ₁)).leaves,
        x = .atom c ∨ x = .bang k (.atom c) := by
      rcases hole.leaves_fill_decomp with ⟨l, r, hlr⟩
      rw [hlr] at hmem ⊢
      rcases hmem with ⟨x, hx, hxc⟩
      simp only [TreeCtx.leaves_mkNode, List.mem_append] at hx ⊢
      rcases hx with (hxl | (hx1 | hx2)) | hxr
      · exact ⟨x, Or.inl (Or.inl hxl), hxc⟩
      · exact ⟨x, Or.inl (Or.inr (Or.inr hx1)), hxc⟩
      · exact ⟨x, Or.inl (Or.inr (Or.inl hx2)), hxc⟩
      · exact ⟨x, Or.inr hxr, hxc⟩
    exact ih hall' hmem' hr
  | exchange2 _ _ ih =>
    intro hall hmem hr
    rename_i hole Δ₁ Δ₂ _ _ _
    have h12 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)
    have hall' := TreeHole.allLeaves_fill_of hall
      ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h12.2, h12.1⟩)
    have hmem' : ∃ x ∈ (hole.fill (TreeCtx.mkNode Δ₂ Δ₁)).leaves,
        x = .atom c ∨ x = .bang k (.atom c) := by
      rcases hole.leaves_fill_decomp with ⟨l, r, hlr⟩
      rw [hlr] at hmem ⊢
      rcases hmem with ⟨x, hx, hxc⟩
      simp only [TreeCtx.leaves_mkNode, List.mem_append] at hx ⊢
      rcases hx with (hxl | (hx1 | hx2)) | hxr
      · exact ⟨x, Or.inl (Or.inl hxl), hxc⟩
      · exact ⟨x, Or.inl (Or.inr (Or.inr hx1)), hxc⟩
      · exact ⟨x, Or.inl (Or.inr (Or.inl hx2)), hxc⟩
      · exact ⟨x, Or.inr hxr, hxc⟩
    exact ih hall' hmem' hr
  | assoc1 _ _ ih =>
    intro hall hmem hr
    rename_i hole Δ₁ Δ₂ Δ₃ _ _ _
    have h1 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)
    have h2 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp h1.2
    have hall' := TreeHole.allLeaves_fill_of hall
      ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr
        ⟨(TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h1.1, h2.1⟩, h2.2⟩)
    have hmem' : ∃ x ∈ (hole.fill (TreeCtx.mkNode (TreeCtx.mkNode Δ₁ Δ₂) Δ₃)).leaves,
        x = .atom c ∨ x = .bang k (.atom c) := by
      rcases hole.leaves_fill_decomp with ⟨l, r, hlr⟩
      rw [hlr] at hmem ⊢
      simpa [TreeCtx.leaves_mkNode, List.append_assoc] using hmem
    exact ih hall' hmem' hr
  | assoc2 _ _ ih =>
    intro hall hmem hr
    rename_i hole Δ₁ Δ₂ Δ₃ _ _ _
    have h1 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)
    have h2 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp h1.1
    have hall' := TreeHole.allLeaves_fill_of hall
      ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr
        ⟨h2.1, (TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h2.2, h1.2⟩⟩)
    have hmem' : ∃ x ∈ (hole.fill (TreeCtx.mkNode Δ₁ (TreeCtx.mkNode Δ₂ Δ₃))).leaves,
        x = .atom c ∨ x = .bang k (.atom c) := by
      rcases hole.leaves_fill_decomp with ⟨l, r, hlr⟩
      rw [hlr] at hmem ⊢
      simpa [TreeCtx.leaves_mkNode, List.append_assoc] using hmem
    exact ih hall' hmem' hr

/-- Example 1 (`ex:preceq`, `main.tex:557`, sharp repaired statement): if `¬(i ≤ k)`, `W ∉ f(k)`,
and `A, B, C` are atomic propositions, then `(!ⁱ A, (!ʲ B, !ᵏ C)) ⇒ !ⁱ(A ⊗ B)` is not provable in
`acLL`. -/
theorem example1_unprovable_atomic {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {i j k : I}
    (hnik : ¬(i ≤ k)) (hnwk : SubexpAxiom.W ∉ sig.axioms k) (a b c : Atom) :
    ¬ AcLLProof sig
        ⟨example1Ctx i j k (.atom a) (.atom b) (.atom c), .bang i (.tensor (.atom a) (.atom b))⟩ :=
  fun h ↦ by
    have hall : TreeCtx.AllLeaves (fun F ↦
        F = .atom a ∨ F = .bang i (.atom a) ∨
        F = .atom b ∨ F = .bang j (.atom b) ∨
        F = .atom c ∨ F = .bang k (.atom c))
        (example1Ctx i j k (.atom a) (.atom b) (.atom c)) := by
      unfold example1Ctx
      rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_node_iff, NonEmptyTree.allLeaves_leaf,
        NonEmptyTree.allLeaves_node_iff, NonEmptyTree.allLeaves_leaf, NonEmptyTree.allLeaves_leaf]
      exact ⟨Or.inr (Or.inl rfl),
        ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩⟩
    exact example1_unprovable_aux hnik hnwk h hall
      ⟨.bang k (.atom c), by simp [example1Ctx], Or.inr rfl⟩ rfl

/-- Formalization-note counterexample for Example 1 (`ex:preceq`, `main.tex:557`): if only `A` and
`B` are assumed atomic (without constraining `C`), choosing `C = 1` makes
`(!ⁱ A, (!ʲ B, !ᵏ 1)) ⇒ !ⁱ(A ⊗ B)` provable in `acLL` via dereliction `!ᵏ L` and `1 L` even when
`i ≤ j`, `¬(i ≤ k)`, and `W ∉ f(k)`. -/
theorem example1_counterexample_nonAtomicC_one {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) {i j k : I} (hij : i ≤ j) (a b : Atom) :
    AcLLProof sig
      ⟨example1Ctx i j k (.atom a) (.atom b) .one, .bang i (.tensor (.atom a) (.atom b))⟩ := by
  let hole : TreeHole (Formula I Atom) :=
    .right (.leaf (.bang i (.atom a))) (.right (.leaf (.bang j (.atom b))) .top)
  have h1 : AcLLProof sig ⟨hole.fill (some (.leaf (.bang k .one))),
      .bang i (.tensor (.atom a) (.atom b))⟩ := by
    apply AcLLProof.bangL
    apply AcLLProof.oneL
    simp only [hole, TreeHole.fill_right, TreeHole.fill_top, TreeCtx.mkNode_none_right,
      TreeCtx.mkNode_some_some]
    apply AcLLProof.bangR (Γ' := some (.node (.leaf (.bang i (.atom a)))
      (.leaf (.bang j (.atom b)))))
    · simpa only [TreeCtx.mkNode_some_some] using
        TreeCtx.UpsetRestrict.some (.node (.keep (le_refl i)) (.keep hij))
    · have ha : AcLLProof sig ⟨some (.leaf (.bang i (.atom a))), .atom a⟩ := by
        simpa only [TreeHole.fill_top] using
          AcLLProof.bangL (sig := sig) (c := .top) (i := i)
            (by simpa only [TreeHole.fill_top] using AcLLProof.init (.atom a))
      have hb : AcLLProof sig ⟨some (.leaf (.bang j (.atom b))), .atom b⟩ := by
        simpa only [TreeHole.fill_top] using
          AcLLProof.bangL (sig := sig) (c := .top) (i := j)
            (by simpa only [TreeHole.fill_top] using AcLLProof.init (.atom b))
      simpa only [TreeCtx.mkNode_some_some] using AcLLProof.tensorR ha hb
  simpa only [example1Ctx, hole, TreeHole.fill_right, TreeHole.fill_top,
    TreeCtx.mkNode_some_some] using h1

/-- Second formalization-note counterexample for Example 1 (`ex:preceq`, `main.tex:557`): choosing
`C = 0` also makes `(!ⁱ A, (!ʲ B, !ᵏ 0)) ⇒ !ⁱ(A ⊗ B)` provable via `!ᵏ L` and `0 L` even when
`¬(i ≤ k)` and `W ∉ f(k)`. -/
theorem example1_counterexample_nonAtomicC_zero {I : Type u} [Preorder I] {Atom : Type v}
    (sig : SubexpSignature I) (i j k : I) (a b : Atom) :
    AcLLProof sig
      ⟨example1Ctx i j k (.atom a) (.atom b) .zero, .bang i (.tensor (.atom a) (.atom b))⟩ := by
  let hole : TreeHole (Formula I Atom) :=
    .right (.leaf (.bang i (.atom a))) (.right (.leaf (.bang j (.atom b))) .top)
  have h1 : AcLLProof sig ⟨hole.fill (some (.leaf (.bang k .zero))),
      .bang i (.tensor (.atom a) (.atom b))⟩ :=
    AcLLProof.bangL (AcLLProof.zeroL hole (.bang i (.tensor (.atom a) (.atom b))))
  simpa only [example1Ctx, hole, TreeHole.fill_right, TreeHole.fill_top,
    TreeCtx.mkNode_some_some] using h1

/-- Three-element label type witnessing Example 1 and Example 2 (`i ≤ j`, `¬(i ≤ k)`). -/
inductive ThreeIdx : Type where
  /-- Label `i`. -/
  | i
  /-- Label `j` with `i ≤ j`. -/
  | j
  /-- Label `k` incomparable with `i` and `j`. -/
  | k
  deriving DecidableEq, Repr

/-- Preorder on `ThreeIdx` with `i ≤ j` and `k` incomparable with `i, j`. -/
instance instPreorderThreeIdx : Preorder ThreeIdx where
  le a b := a = b ∨ (a = .i ∧ b = .j)
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨rfl, rfl⟩
    · exact hbc
    · rcases hbc with rfl | ⟨h, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · cases h

/-- Joint non-vacuity witness for Example 1: there exist concrete subexponential signatures on
`ThreeIdx` with `i ≤ j`, `¬(i ≤ k)`, and both `W ∈ f(k)` and `W ∉ f(k)` (simultaneously with
`A, B, C` atomic). -/
theorem example1_nonvacuity :
    ∃ (sigW sigNoW : SubexpSignature ThreeIdx),
      ThreeIdx.i ≤ ThreeIdx.j ∧
      ¬(ThreeIdx.i ≤ ThreeIdx.k) ∧
      SubexpAxiom.W ∈ sigW.axioms ThreeIdx.k ∧
      SubexpAxiom.W ∉ sigNoW.axioms ThreeIdx.k := by
  let sigW : SubexpSignature ThreeIdx :=
    { axioms := fun x ↦ if x = .k then {.W} else ∅
      upward_closed := by
        intro a b hab x hx
        rcases hab with rfl | ⟨rfl, rfl⟩
        · exact hx
        · simp at hx }
  let sigNoW : SubexpSignature ThreeIdx :=
    { axioms := fun _ ↦ ∅
      upward_closed := fun _ _ h ↦ h }
  refine ⟨sigW, sigNoW, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro (h | ⟨_, h⟩) <;> cases h
  · simp [sigW]
  · simp [sigNoW]

end Papers.arxiv_2404_11445
