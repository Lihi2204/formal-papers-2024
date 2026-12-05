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

public import Papers.arxiv_2404_11445.NonAssocLNS

/-!
# Metatheory of Non-Associative Skeleton `LNS_Σ` (`arXiv:2404.11445`)

Completes the substructural axiom derivations (`C`, `W`, `E`) in the skeleton-based
non-associative multi-modal linear nested sequent calculus `NonAssocLNSProof`, proves the preorder
characterization `!ᵇ p ⇒ !ᵃ p ↔ a ≤ b` and non-canonicity, and proves strict non-associativity
separation (`main.tex:687-696`): without `A1`, `A2`, `E`, `C` on `i`, the right-bracketed sequent
`(!ⁱ a, (!ⁱ b, !ⁱ c)) ⇒ !ⁱ((a ⊗ b) ⊗ c)` is unprovable even though the left-bracketed sequent
`((!ⁱ a, !ⁱ b), !ⁱ c) ⇒ !ⁱ((a ⊗ b) ⊗ c)` is unconditionally provable.

## Main results

- `nonAssocLNS_axiom_C`, `nonAssocLNS_axiom_W`, `nonAssocLNS_axiom_E_fwd`,
  `nonAssocLNS_axiom_E_bwd`: substructural axioms `C`, `W`, `E` in non-associative `LNS_Σ`.
- `nonAssocLNS_bang_atom_iff`, `nonAssocLNS_non_canonical`: preorder characterization and
  non-canonicity of modalities in non-associative `LNS_Σ`.
- `nonAssocLNS_right_to_left_assoc_unprovable`: strict non-associativity separation showing that
  re-bracketing fails without `A1, A2, E, C` on `i`.
- `nonAssocLNS_strict_nonassoc_witness`: concrete joint non-vacuity witness on `ThreeIdx` and
  `Fin 3`.
-/

namespace Papers.arxiv_2404_11445

universe u v

public section

/-! ## Substructural Axioms `C`, `W`, and `E` in Non-Associative `LNS_Σ` -/

/-- Substructural axiom `C`: `!ⁱ F ⊸ !ⁱ F ⊗ !ⁱ F` when `C ∈ f(i)` (`main.tex:482`). -/
theorem nonAssocLNS_axiom_C {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hC : FunctorialAxiom.C ∈ sig.axioms i)
    (F : Formula I Atom) :
    NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton none,
      some (.limp (.bang i F) (.tensor (.bang i F) (.bang i F)))⟩) := by
  apply NonAssocLNSProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have h1 : NonAssocLNSProof sig
      (.single ⟨(TreeHole.top.fill (some (.leaf (.bang i F)))).toSkeleton,
        some (.tensor (.bang i F) (.bang i F))⟩) := by
    refine NonAssocLNSProof.contraction (TreeCtx.allHasFunctorialAxiom_single_bang hC) ?_
    simpa only [TreeHole.fill_top] using
      NonAssocLNSProof.tensorR (NonAssocLNSProof.init (.bang i F))
        (NonAssocLNSProof.init (.bang i F))
  simpa only [TreeHole.fill_top] using h1

/-- Substructural axiom `W`: `!ⁱ F ⊸ 1` when `W ∈ f(i)` (`main.tex:483`). -/
theorem nonAssocLNS_axiom_W {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hW : FunctorialAxiom.W ∈ sig.axioms i)
    (F : Formula I Atom) :
    NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton none,
      some (.limp (.bang i F) .one)⟩) := by
  apply NonAssocLNSProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have h1 : NonAssocLNSProof sig
      (.single ⟨(TreeHole.top.fill (some (.leaf (.bang i F)))).toSkeleton, some .one⟩) := by
    refine NonAssocLNSProof.weakening (TreeCtx.allHasFunctorialAxiom_single_bang hW) ?_
    simpa only [TreeHole.fill_top] using NonAssocLNSProof.oneR (sig := sig)
  simpa only [TreeHole.fill_top] using h1

/-- Substructural axiom `E` (forward): `!ⁱ F ⊗ G ⊸ G ⊗ !ⁱ F` when `E ∈ f(i)`
(`main.tex:484`). -/
theorem nonAssocLNS_axiom_E_fwd {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hE : FunctorialAxiom.E ∈ sig.axioms i)
    (F G : Formula I Atom) :
    NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton none,
      some (.limp (.tensor (.bang i F) G) (.tensor G (.bang i F)))⟩) := by
  apply NonAssocLNSProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have h1 : NonAssocLNSProof sig
      (.single ⟨(TreeHole.top.fill (some (.leaf (.tensor (.bang i F) G)))).toSkeleton,
        some (.tensor G (.bang i F))⟩) := by
    apply NonAssocLNSProof.tensorL
    have h2 : NonAssocLNSProof sig
        (.single ⟨(TreeHole.top.fill
          (TreeCtx.mkNode (some (.leaf (.bang i F))) (some (.leaf G)))).toSkeleton,
          some (.tensor G (.bang i F))⟩) := by
      refine NonAssocLNSProof.exchange1 (TreeCtx.allHasFunctorialAxiom_single_bang hE) ?_
      simpa only [TreeHole.fill_top] using
        NonAssocLNSProof.tensorR (NonAssocLNSProof.init G) (NonAssocLNSProof.init (.bang i F))
    simpa only [TreeHole.fill_top, TreeCtx.mkNode_some_some] using h2
  simpa only [TreeHole.fill_top] using h1

/-- Substructural axiom `E` (backward): `G ⊗ !ⁱ F ⊸ !ⁱ F ⊗ G` when `E ∈ f(i)`
(`main.tex:484`). -/
theorem nonAssocLNS_axiom_E_bwd {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hE : FunctorialAxiom.E ∈ sig.axioms i)
    (F G : Formula I Atom) :
    NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton none,
      some (.limp (.tensor G (.bang i F)) (.tensor (.bang i F) G))⟩) := by
  apply NonAssocLNSProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have h1 : NonAssocLNSProof sig
      (.single ⟨(TreeHole.top.fill (some (.leaf (.tensor G (.bang i F))))).toSkeleton,
        some (.tensor (.bang i F) G)⟩) := by
    apply NonAssocLNSProof.tensorL
    have h2 : NonAssocLNSProof sig
        (.single ⟨(TreeHole.top.fill
          (TreeCtx.mkNode (some (.leaf G)) (some (.leaf (.bang i F))))).toSkeleton,
          some (.tensor (.bang i F) G)⟩) := by
      refine NonAssocLNSProof.exchange2 (TreeCtx.allHasFunctorialAxiom_single_bang hE) ?_
      simpa only [TreeHole.fill_top] using
        NonAssocLNSProof.tensorR (NonAssocLNSProof.init (.bang i F)) (NonAssocLNSProof.init G)
    simpa only [TreeHole.fill_top, TreeCtx.mkNode_some_some] using h2
  simpa only [TreeHole.fill_top] using h1

/-! ## Private Tree & Skeleton Invariant Helpers -/

private def OptPred {α : Type u} (P : α → Prop) : Option α → Prop
  | none => True
  | some x => P x

private lemma toSkeleton_injective {I : Type u} {Atom : Type v}
    {Γ₁ Γ₂ : TreeCtx (Formula I Atom)} (h : Γ₁.toSkeleton = Γ₂.toSkeleton) :
    Γ₁ = Γ₂ := by
  have h' := congrArg Skeleton.prune h
  simpa only [Skeleton.prune_toSkeleton] using h'

private lemma nonEmptyTree_allLeaves_map {α : Type u} {β : Type v}
    (f : α → β) (P : β → Prop) (t : NonEmptyTree α) :
    (t.map f).AllLeaves P ↔ t.AllLeaves (fun x ↦ P (f x)) := by
  induction t with
  | leaf x => simp
  | node l r ihl ihr =>
    simp only [NonEmptyTree.map_node, NonEmptyTree.allLeaves_node_iff, ihl, ihr]

private lemma allLeaves_toSkeleton_iff {I : Type u} {Atom : Type v}
    (P : Formula I Atom → Prop) (Γ : TreeCtx (Formula I Atom)) :
    TreeCtx.AllLeaves (OptPred P) Γ.toSkeleton ↔ TreeCtx.AllLeaves P Γ := by
  cases Γ with
  | none => simp
  | some t =>
    simp only [TreeCtx.toSkeleton_some, TreeCtx.allLeaves_some, nonEmptyTree_allLeaves_map]
    rfl

private lemma allLeaves_skeleton_optPred {I : Type u} {Atom : Type v}
    (P : Formula I Atom → Prop) (Γ : TreeCtx (Formula I Atom)) :
    TreeCtx.AllLeaves (OptPred P) Γ.skeleton := by
  cases Γ with
  | none => simp
  | some t =>
    rw [TreeCtx.skeleton_some, TreeCtx.allLeaves_some, nonEmptyTree_allLeaves_map]
    induction t with
    | leaf _ => exact (NonEmptyTree.allLeaves_leaf _ _).mpr trivial
    | node l r ihl ihr => exact (NonEmptyTree.allLeaves_node_iff _ _ _).mpr ⟨ihl, ihr⟩

private lemma nonEmptyTree_allLeaves_prune_of {α : Type u} {P : α → Prop}
    {t : NonEmptyTree (Option α)} (h : t.AllLeaves (OptPred P)) :
    TreeCtx.AllLeaves P t.prune := by
  induction t with
  | leaf o =>
    cases o with
    | none => simp
    | some x =>
      rw [NonEmptyTree.prune_leaf_some, TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf]
      exact (NonEmptyTree.allLeaves_leaf (OptPred P) (some x)).mp h
  | node l r ihl ihr =>
    rcases (NonEmptyTree.allLeaves_node_iff _ _ _).mp h with ⟨hl, hr⟩
    rw [NonEmptyTree.prune_node, TreeCtx.allLeaves_mkNode_iff]
    exact ⟨ihl hl, ihr hr⟩

private lemma skeleton_allLeaves_prune_of {I : Type u} {Atom : Type v}
    {P : Formula I Atom → Prop} {S : Skeleton I Atom}
    (h : TreeCtx.AllLeaves (OptPred P) S) :
    TreeCtx.AllLeaves P S.prune := by
  cases S with
  | none => simp
  | some t =>
    rw [Skeleton.prune_some]
    exact nonEmptyTree_allLeaves_prune_of ((TreeCtx.allLeaves_some _ _).mp h)

private lemma syncTreeStep_pres_allLeaves {α : Type u}
    {R : Option α → Option α → Option α → Option α → Prop}
    {Q₁ Q₂ : Option α → Prop}
    (hR : ∀ a₁ a₂ b₁ b₂, R a₁ a₂ b₁ b₂ → Q₁ a₁ → Q₂ a₂ → Q₁ b₁ ∧ Q₂ b₂)
    {t₁ t₂ t₁' t₂' : NonEmptyTree (Option α)}
    (hstep : SyncTreeStep R t₁ t₂ t₁' t₂')
    (h₁ : t₁.AllLeaves Q₁) (h₂ : t₂.AllLeaves Q₂) :
    t₁'.AllLeaves Q₁ ∧ t₂'.AllLeaves Q₂ := by
  induction hstep with
  | leaf hr =>
    have hq := hR _ _ _ _ hr ((NonEmptyTree.allLeaves_leaf _ _).mp h₁)
      ((NonEmptyTree.allLeaves_leaf _ _).mp h₂)
    exact ⟨(NonEmptyTree.allLeaves_leaf _ _).mpr hq.1, (NonEmptyTree.allLeaves_leaf _ _).mpr hq.2⟩
  | left _ ih =>
    rcases (NonEmptyTree.allLeaves_node_iff _ _ _).mp h₁ with ⟨h1l, h1r⟩
    rcases (NonEmptyTree.allLeaves_node_iff _ _ _).mp h₂ with ⟨h2l, h2r⟩
    rcases ih h1l h2l with ⟨h1l', h2l'⟩
    exact ⟨(NonEmptyTree.allLeaves_node_iff _ _ _).mpr ⟨h1l', h1r⟩,
      (NonEmptyTree.allLeaves_node_iff _ _ _).mpr ⟨h2l', h2r⟩⟩
  | right _ ih =>
    rcases (NonEmptyTree.allLeaves_node_iff _ _ _).mp h₁ with ⟨h1l, h1r⟩
    rcases (NonEmptyTree.allLeaves_node_iff _ _ _).mp h₂ with ⟨h2l, h2r⟩
    rcases ih h1r h2r with ⟨h1r', h2r'⟩
    exact ⟨(NonEmptyTree.allLeaves_node_iff _ _ _).mpr ⟨h1l, h1r'⟩,
      (NonEmptyTree.allLeaves_node_iff _ _ _).mpr ⟨h2l, h2r'⟩⟩

private lemma syncStep_pres_allLeaves {α : Type u}
    {R : Option α → Option α → Option α → Option α → Prop}
    {Q₁ Q₂ : Option α → Prop}
    (hR : ∀ a₁ a₂ b₁ b₂, R a₁ a₂ b₁ b₂ → Q₁ a₁ → Q₂ a₂ → Q₁ b₁ ∧ Q₂ b₂)
    {S₁ S₂ S₁' S₂' : TreeCtx (Option α)}
    (hstep : SyncStep R S₁ S₂ S₁' S₂')
    (h₁ : TreeCtx.AllLeaves Q₁ S₁) (h₂ : TreeCtx.AllLeaves Q₂ S₂) :
    TreeCtx.AllLeaves Q₁ S₁' ∧ TreeCtx.AllLeaves Q₂ S₂' := by
  cases hstep with
  | some ht =>
    rcases syncTreeStep_pres_allLeaves hR ht
      ((TreeCtx.allLeaves_some _ _).mp h₁) ((TreeCtx.allLeaves_some _ _).mp h₂) with ⟨h1', h2'⟩
    exact ⟨(TreeCtx.allLeaves_some _ _).mpr h1', (TreeCtx.allLeaves_some _ _).mpr h2'⟩

private lemma syncTreeStep_extract_witness {α : Type u}
    {R : Option α → Option α → Option α → Option α → Prop}
    {Q₁ Q₂ : Option α → Prop}
    {t₁ t₂ t₁' t₂' : NonEmptyTree (Option α)}
    (hstep : SyncTreeStep R t₁ t₂ t₁' t₂')
    (h₁ : t₁.AllLeaves Q₁) (h₂ : t₂.AllLeaves Q₂) :
    ∃ a₁ a₂ b₁ b₂, R a₁ a₂ b₁ b₂ ∧ Q₁ a₁ ∧ Q₂ a₂ := by
  induction hstep with
  | leaf hr =>
    exact ⟨_, _, _, _, hr, (NonEmptyTree.allLeaves_leaf _ _).mp h₁,
      (NonEmptyTree.allLeaves_leaf _ _).mp h₂⟩
  | left _ ih =>
    exact ih ((NonEmptyTree.allLeaves_node_iff _ _ _).mp h₁).1
      ((NonEmptyTree.allLeaves_node_iff _ _ _).mp h₂).1
  | right _ ih =>
    exact ih ((NonEmptyTree.allLeaves_node_iff _ _ _).mp h₁).2
      ((NonEmptyTree.allLeaves_node_iff _ _ _).mp h₂).2

private lemma syncStep_extract_witness {α : Type u}
    {R : Option α → Option α → Option α → Option α → Prop}
    {Q₁ Q₂ : Option α → Prop}
    {S₁ S₂ S₁' S₂' : TreeCtx (Option α)}
    (hstep : SyncStep R S₁ S₂ S₁' S₂')
    (h₁ : TreeCtx.AllLeaves Q₁ S₁) (h₂ : TreeCtx.AllLeaves Q₂ S₂) :
    ∃ a₁ a₂ b₁ b₂, R a₁ a₂ b₁ b₂ ∧ Q₁ a₁ ∧ Q₂ a₂ := by
  cases hstep with
  | some ht =>
    exact syncTreeStep_extract_witness ht
      ((TreeCtx.allLeaves_some _ _).mp h₁) ((TreeCtx.allLeaves_some _ _).mp h₂)

private lemma treeHole_fill_ne_none_of_some {α : Type u} (c : TreeHole α)
    (t : NonEmptyTree α) : c.fill (some t) ≠ none := by
  induction c with
  | top => simp
  | left c r _ => rw [TreeHole.fill_left]; cases c.fill (some t) <;> simp
  | right l c _ => rw [TreeHole.fill_right]; cases c.fill (some t) <;> simp

private lemma treeHole_fill_eq_none_iff {α : Type u} (c : TreeHole α) (t : TreeCtx α) :
    c.fill t = none ↔ c = .top ∧ t = none := by
  cases c with
  | top => simp
  | left c r => rw [TreeHole.fill_left]; cases c.fill t <;> simp
  | right l c => rw [TreeHole.fill_right]; cases c.fill t <;> simp

private lemma allLeaves_of_fill_leaf {α : Type u} {P : α → Prop} {c : TreeHole α} {x : α}
    (h : TreeCtx.AllLeaves P (c.fill (some (.leaf x)))) : P x :=
  (NonEmptyTree.allLeaves_leaf P x).mp
    ((TreeCtx.allLeaves_some P _).mp (TreeHole.allLeaves_of_fill h))

private lemma allLeaves_of_fill_mkNode_left_leaf {α : Type u} {P : α → Prop} {c : TreeHole α}
    {x : α} {Δ : TreeCtx α}
    (h : TreeCtx.AllLeaves P (c.fill (TreeCtx.mkNode (some (.leaf x)) Δ))) : P x :=
  (NonEmptyTree.allLeaves_leaf P x).mp
    ((TreeCtx.allLeaves_some P _).mp ((TreeCtx.allLeaves_mkNode_iff P _ _).mp
      (TreeHole.allLeaves_of_fill h)).1)

private lemma allLeaves_of_fill_mkNode_right_leaf {α : Type u} {P : α → Prop} {c : TreeHole α}
    {Δ : TreeCtx α} {x : α}
    (h : TreeCtx.AllLeaves P (c.fill (TreeCtx.mkNode Δ (some (.leaf x))))) : P x :=
  (NonEmptyTree.allLeaves_leaf P x).mp
    ((TreeCtx.allLeaves_some P _).mp ((TreeCtx.allLeaves_mkNode_iff P _ _).mp
      (TreeHole.allLeaves_of_fill h)).2)

private lemma toSkeleton_allEmpty_iff {I : Type u} {Atom : Type v}
    (Γ : TreeCtx (Formula I Atom)) :
    Γ.toSkeleton.AllEmpty ↔ Γ = none := by
  cases Γ with
  | none => simp
  | some t =>
    simp only [TreeCtx.toSkeleton_some, Skeleton.allEmpty_some, nonEmptyTree_allLeaves_map,
      reduceCtorEq, iff_false]
    induction t with
    | leaf x => simp
    | node l _ ihl _ =>
      rw [NonEmptyTree.allLeaves_node_iff]
      intro h; exact ihl h.1

private lemma skeleton_allEmpty_iff {I : Type u} {Atom : Type v} (S : Skeleton I Atom) :
    S.AllEmpty ↔ TreeCtx.AllLeaves (· = none) S := by
  cases S <;> simp

private lemma nonEmptyTree_allLeaves_imp {α : Type u} {P Q : α → Prop}
    (hpq : ∀ x, P x → Q x) {t : NonEmptyTree α} (h : t.AllLeaves P) : t.AllLeaves Q := by
  induction t with
  | leaf x =>
    exact (NonEmptyTree.allLeaves_leaf Q x).mpr (hpq x ((NonEmptyTree.allLeaves_leaf P x).mp h))
  | node l r ihl ihr =>
    rcases (NonEmptyTree.allLeaves_node_iff P l r).mp h with ⟨hl, hr⟩
    exact (NonEmptyTree.allLeaves_node_iff Q l r).mpr ⟨ihl hl, ihr hr⟩

private lemma treeCtx_allLeaves_imp {α : Type u} {P Q : α → Prop}
    (hpq : ∀ x, P x → Q x) {Γ : TreeCtx α} (h : TreeCtx.AllLeaves P Γ) :
    TreeCtx.AllLeaves Q Γ := by
  cases Γ with
  | none => exact TreeCtx.allLeaves_none Q
  | some t =>
    exact (TreeCtx.allLeaves_some Q t).mpr
      (nonEmptyTree_allLeaves_imp hpq ((TreeCtx.allLeaves_some P t).mp h))

/-! ## General Refutation Lemmas for Empty RHS and Missing Atoms -/

private def IsAtomOrBangAtom {I : Type u} {Atom : Type v} : Formula I Atom → Prop
  | .atom _ => True
  | .bang _ (.atom _) => True
  | _ => False

private def NoneRhsInv {I : Type u} {Atom : Type v} : NonAssocLNS I Atom → Prop
  | .single ⟨S, none⟩ => TreeCtx.AllLeaves (OptPred IsAtomOrBangAtom) S
  | .nest ⟨S₁, _⟩ (.unfinished, _) (.single ⟨S₂, none⟩) =>
      TreeCtx.AllLeaves (OptPred IsAtomOrBangAtom) S₁ ∧
      TreeCtx.AllLeaves (OptPred IsAtomOrBangAtom) S₂
  | _ => False

private lemma nonAssocLNS_no_noneRhsInv {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {G : NonAssocLNS I Atom}
    (h : NonAssocLNSProof sig G) : ¬ NoneRhsInv G := by
  induction h with
  | init _ | oneR | tensorR _ _ | limpR _ | blaR _ | withR _ _ | oplusR1 _ | oplusR2 _ | bangR _ =>
    exact id
  | @oneL _ G _ _ | @zeroL _ G | @tensorL _ _ _ G _ _ | @withL1 _ _ _ G _ _ | @withL2 _ _ _ G _ _
    | @oplusL _ _ _ G _ _ _ _ =>
    cases G with
    | some _ => exact id
    | none =>
      intro hinv
      exact allLeaves_of_fill_leaf ((allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mp hinv)
  | @limpL _ _ _ _ G _ _ _ _ =>
    cases G with
    | some _ => exact id
    | none =>
      intro hinv
      exact allLeaves_of_fill_mkNode_right_leaf
        ((allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mp hinv)
  | @blaL _ _ _ _ G _ _ _ _ =>
    cases G with
    | some _ => exact id
    | none =>
      intro hinv
      exact allLeaves_of_fill_mkNode_left_leaf
        ((allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mp hinv)
  | @contraction _ _ G _ _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      intro hinv
      have hΓ := (allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mp hinv
      have hΔ := TreeHole.allLeaves_of_fill hΓ
      exact ih ((allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mpr
        (TreeHole.allLeaves_fill_of hΓ ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨hΔ, hΔ⟩)))
  | @weakening _ _ G _ _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      intro hinv
      have hΓ := (allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mp hinv
      exact ih ((allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mpr
        (TreeHole.allLeaves_fill_of hΓ (TreeCtx.allLeaves_none _)))
  | @exchange1 _ _ _ G _ _ ih | @exchange2 _ _ _ G _ _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      intro hinv
      have hΓ := (allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mp hinv
      have h12 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hΓ)
      exact ih ((allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mpr
        (TreeHole.allLeaves_fill_of hΓ ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h12.2, h12.1⟩)))
  | @assoc1 _ _ _ _ G _ _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      intro hinv
      have hΓ := (allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mp hinv
      have h1 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hΓ)
      have h2 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp h1.2
      exact ih ((allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mpr (TreeHole.allLeaves_fill_of hΓ
        ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr
          ⟨(TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h1.1, h2.1⟩, h2.2⟩)))
  | @assoc2 _ _ _ _ G _ _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      intro hinv
      have hΓ := (allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mp hinv
      have h1 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hΓ)
      have h2 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp h1.1
      exact ih ((allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mpr (TreeHole.allLeaves_fill_of hΓ
        ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr
          ⟨h2.1, (TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h2.2, h1.2⟩⟩)))
  | @bangK _ _ _ _ _ _ F _ H _ hsync _ ih =>
    cases H with
    | some _ => exact id
    | none =>
      rintro ⟨h1, h2⟩
      refine ih (syncStep_pres_allLeaves ?_ hsync h1 h2)
      intro a₁ a₂ b₁ b₂ hR ha₁ _
      rcases (syncKStep_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩
      cases F with
      | atom _ => exact ⟨trivial, trivial⟩
      | _ => exact False.elim ha₁
  | @bang4 _ _ _ _ _ _ _ _ H _ hsync _ ih =>
    cases H with
    | some _ => exact id
    | none =>
      rintro ⟨h1, h2⟩
      refine ih (syncStep_pres_allLeaves ?_ hsync h1 h2)
      intro a₁ a₂ b₁ b₂ hR ha₁ _
      rcases (sync4Step_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨trivial, ha₁⟩
  | @weakLeft _ _ _ _ _ _ _ _ H _ hsync _ ih =>
    cases H with
    | some _ => exact id
    | none =>
      rintro ⟨h1, h2⟩
      refine ih (syncStep_pres_allLeaves ?_ hsync h1 h2)
      intro a₁ a₂ b₁ b₂ hR _ _
      rcases (syncWeakStep_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨trivial, trivial⟩
  | @release _ _ _ _ H _ _ _ ih =>
    cases H with
    | some _ => exact id
    | none =>
      rintro ⟨_, h2⟩
      exact ih ((allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mpr (skeleton_allLeaves_prune_of h2))
  | @bangD Γ _ _ _ F G _ hsync _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      intro hinv
      refine ih (syncStep_pres_allLeaves ?_ hsync hinv
        (allLeaves_skeleton_optPred IsAtomOrBangAtom Γ))
      intro a₁ a₂ b₁ b₂ hR ha₁ _
      rcases (syncKStep_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩
      cases F with
      | atom _ => exact ⟨trivial, trivial⟩
      | _ => exact False.elim ha₁
  | @bangT _ _ F G _ _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      intro hinv
      have hΓ := (allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mp hinv
      have hbang := allLeaves_of_fill_leaf hΓ
      cases F with
      | atom _ =>
        exact ih ((allLeaves_toSkeleton_iff IsAtomOrBangAtom _).mpr
          (TreeHole.allLeaves_fill_of hΓ
            ((TreeCtx.allLeaves_some _ _).mpr ((NonEmptyTree.allLeaves_leaf _ _).mpr trivial))))
      | _ => exact False.elim hbang

private lemma nonAssocLNS_no_bangD_of_atomOrBang {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {Γ : TreeCtx (Formula I Atom)}
    {S₁ S₂ : Skeleton I Atom} {i : I} {F : Formula I Atom} {G : Option (Formula I Atom)}
    (hsync : SyncStep (SyncKStep i F) Γ.toSkeleton Γ.skeleton S₁ S₂)
    (hsub : NonAssocLNSProof sig (.nest ⟨S₁, G⟩ (.unfinished, i) (.single ⟨S₂, none⟩)))
    (hAtom : TreeCtx.AllLeaves (OptPred IsAtomOrBangAtom) Γ.toSkeleton) : False := by
  have h12 := syncStep_pres_allLeaves (Q₁ := OptPred IsAtomOrBangAtom)
    (Q₂ := OptPred IsAtomOrBangAtom) ?_ hsync hAtom
    (allLeaves_skeleton_optPred IsAtomOrBangAtom Γ)
  · exact nonAssocLNS_no_noneRhsInv hsub h12
  · intro a₁ a₂ b₁ b₂ hR ha₁ _
    rcases (syncKStep_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩
    cases F with
    | atom _ => exact ⟨trivial, trivial⟩
    | _ => exact False.elim ha₁

private def NoAtom {I : Type u} {Atom : Type v} (q : Atom) : Formula I Atom → Prop
  | .atom p => p ≠ q
  | .bang _ (.atom p) => p ≠ q
  | _ => False

private lemma noAtom_imp_isAtomOrBangAtom {I : Type u} {Atom : Type v} {q : Atom}
    (x : Formula I Atom) (h : NoAtom q x) : IsAtomOrBangAtom x := by
  cases x with
  | atom _ => trivial
  | bang _ F => cases F with | atom _ => trivial | _ => exact False.elim h
  | _ => exact False.elim h

private def NeedsAtom {I : Type u} {Atom : Type v} (q : Atom) : Formula I Atom → Prop
  | .atom p => p = q
  | .tensor A B => NeedsAtom q A ∨ NeedsAtom q B
  | .bang _ A => NeedsAtom q A
  | _ => False

private def MissingAtomInv {I : Type u} {Atom : Type v} (q : Atom) : NonAssocLNS I Atom → Prop
  | .single ⟨S, some F⟩ => NeedsAtom q F ∧ TreeCtx.AllLeaves (OptPred (NoAtom q)) S
  | .nest ⟨S₁, none⟩ (.unfinished, _) (.single ⟨S₂, some F⟩) =>
      NeedsAtom q F ∧
      TreeCtx.AllLeaves (OptPred (NoAtom q)) S₁ ∧
      TreeCtx.AllLeaves (OptPred (NoAtom q)) S₂
  | _ => False

private lemma nonAssocLNS_no_missingAtom {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {q : Atom} {G : NonAssocLNS I Atom}
    (h : NonAssocLNSProof sig G) : ¬ MissingAtomInv q G := by
  induction h with
  | init A =>
    rintro ⟨hneed, hall⟩
    have hA : NoAtom q A :=
      (NonEmptyTree.allLeaves_leaf _ _).mp
        ((TreeCtx.allLeaves_some _ _).mp ((allLeaves_toSkeleton_iff (NoAtom q) _).mp hall))
    cases A with
    | atom _ => exact hA hneed
    | bang _ F => cases F with | atom _ => exact hA hneed | _ => exact False.elim hA
    | _ => exact False.elim hA
  | oneR | limpR _ | blaR _ | withR _ _ | oplusR1 _ | oplusR2 _ =>
    rintro ⟨hneed, _⟩; exact hneed
  | @oneL _ G _ _ | @zeroL _ G | @tensorL _ _ _ G _ _ | @withL1 _ _ _ G _ _ | @withL2 _ _ _ G _ _
    | @oplusL _ _ _ G _ _ _ _ =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨_, hall⟩
      exact allLeaves_of_fill_leaf ((allLeaves_toSkeleton_iff (NoAtom q) _).mp hall)
  | @limpL _ _ _ _ G _ _ _ _ =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨_, hall⟩
      exact allLeaves_of_fill_mkNode_right_leaf ((allLeaves_toSkeleton_iff (NoAtom q) _).mp hall)
  | @blaL _ _ _ _ G _ _ _ _ =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨_, hall⟩
      exact allLeaves_of_fill_mkNode_left_leaf ((allLeaves_toSkeleton_iff (NoAtom q) _).mp hall)
  | tensorR _ _ ih₁ ih₂ =>
    rintro ⟨hneed, hall⟩
    have h12 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp
      ((allLeaves_toSkeleton_iff (NoAtom q) _).mp hall)
    rcases hneed with hA | hB
    · exact ih₁ ⟨hA, (allLeaves_toSkeleton_iff (NoAtom q) _).mpr h12.1⟩
    · exact ih₂ ⟨hB, (allLeaves_toSkeleton_iff (NoAtom q) _).mpr h12.2⟩
  | @contraction _ _ G _ _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨hneed, hall⟩
      have hΓ := (allLeaves_toSkeleton_iff (NoAtom q) _).mp hall
      have hΔ := TreeHole.allLeaves_of_fill hΓ
      exact ih ⟨hneed, (allLeaves_toSkeleton_iff (NoAtom q) _).mpr
        (TreeHole.allLeaves_fill_of hΓ ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨hΔ, hΔ⟩))⟩
  | @weakening _ _ G _ _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨hneed, hall⟩
      have hΓ := (allLeaves_toSkeleton_iff (NoAtom q) _).mp hall
      exact ih ⟨hneed, (allLeaves_toSkeleton_iff (NoAtom q) _).mpr
        (TreeHole.allLeaves_fill_of hΓ (TreeCtx.allLeaves_none _))⟩
  | @exchange1 _ _ _ G _ _ ih | @exchange2 _ _ _ G _ _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨hneed, hall⟩
      have hΓ := (allLeaves_toSkeleton_iff (NoAtom q) _).mp hall
      have h12 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hΓ)
      exact ih ⟨hneed, (allLeaves_toSkeleton_iff (NoAtom q) _).mpr
        (TreeHole.allLeaves_fill_of hΓ ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h12.2, h12.1⟩))⟩
  | @assoc1 _ _ _ _ G _ _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨hneed, hall⟩
      have hΓ := (allLeaves_toSkeleton_iff (NoAtom q) _).mp hall
      have h1 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hΓ)
      have h2 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp h1.2
      exact ih ⟨hneed, (allLeaves_toSkeleton_iff (NoAtom q) _).mpr (TreeHole.allLeaves_fill_of hΓ
        ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr
          ⟨(TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h1.1, h2.1⟩, h2.2⟩))⟩
  | @assoc2 _ _ _ _ G _ _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨hneed, hall⟩
      have hΓ := (allLeaves_toSkeleton_iff (NoAtom q) _).mp hall
      have h1 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hΓ)
      have h2 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp h1.1
      exact ih ⟨hneed, (allLeaves_toSkeleton_iff (NoAtom q) _).mpr (TreeHole.allLeaves_fill_of hΓ
        ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr
          ⟨h2.1, (TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h2.2, h1.2⟩⟩))⟩
  | @bangR Γ _ _ _ ih =>
    rintro ⟨hneed, hall⟩
    exact ih ⟨hneed, hall, allLeaves_skeleton_optPred (NoAtom q) Γ⟩
  | @bangK _ _ _ _ _ _ F G H _ hsync _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      cases H with
      | none => exact id
      | some _ =>
        rintro ⟨hneed, h1, h2⟩
        have h12 := syncStep_pres_allLeaves ?_ hsync h1 h2
        · exact ih ⟨hneed, h12.1, h12.2⟩
        · intro a₁ a₂ b₁ b₂ hR ha₁ _
          rcases (syncKStep_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩
          cases F with | atom _ => exact ⟨trivial, ha₁⟩ | _ => exact False.elim ha₁
  | @bang4 _ _ _ _ _ _ _ G H _ hsync _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      cases H with
      | none => exact id
      | some _ =>
        rintro ⟨hneed, h1, h2⟩
        have h12 := syncStep_pres_allLeaves ?_ hsync h1 h2
        · exact ih ⟨hneed, h12.1, h12.2⟩
        · intro a₁ a₂ b₁ b₂ hR ha₁ _
          rcases (sync4Step_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨trivial, ha₁⟩
  | @weakLeft _ _ _ _ _ _ _ G H _ hsync _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      cases H with
      | none => exact id
      | some _ =>
        rintro ⟨hneed, h1, h2⟩
        have h12 := syncStep_pres_allLeaves ?_ hsync h1 h2
        · exact ih ⟨hneed, h12.1, h12.2⟩
        · intro a₁ a₂ b₁ b₂ hR _ _
          rcases (syncWeakStep_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨trivial, trivial⟩
  | @release _ _ _ G H _ _ _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      cases H with
      | none => exact id
      | some _ =>
        rintro ⟨hneed, _, h2⟩
        exact ih ⟨hneed,
          (allLeaves_toSkeleton_iff (NoAtom q) _).mpr (skeleton_allLeaves_prune_of h2)⟩
  | @bangD _ _ _ _ _ G _ hsync hsub _ =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨_, hall⟩
      exact nonAssocLNS_no_bangD_of_atomOrBang hsync hsub
        (treeCtx_allLeaves_imp (fun o ho ↦ match o with
          | none => trivial
          | some x => noAtom_imp_isAtomOrBangAtom x ho) hall)
  | @bangT _ _ F G _ _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨hneed, hall⟩
      have hΓ := (allLeaves_toSkeleton_iff (NoAtom q) _).mp hall
      have hbang := allLeaves_of_fill_leaf hΓ
      cases F with
      | atom _ =>
        exact ih ⟨hneed, (allLeaves_toSkeleton_iff (NoAtom q) _).mpr
          (TreeHole.allLeaves_fill_of hΓ
            ((TreeCtx.allLeaves_some _ _).mpr ((NonEmptyTree.allLeaves_leaf _ _).mpr hbang)))⟩
      | _ => exact False.elim hbang

/-! ## Preorder Characterization and Non-Canonicity in Non-Associative `LNS_Σ` -/

private def IsBForm {I : Type u} {Atom : Type v} (b : I) (p : Atom) (x : Formula I Atom) : Prop :=
  x = .atom p ∨ x = .bang b (.atom p)

private lemma isBForm_imp_isAtomOrBangAtom {I : Type u} {Atom : Type v} {b : I} {p : Atom}
    (x : Formula I Atom) (h : IsBForm b p x) : IsAtomOrBangAtom x := by
  rcases h with rfl | rfl <;> trivial

private def BadBangNonAssoc {I : Type u} {Atom : Type v} (a b : I) (p : Atom) :
    NonAssocLNS I Atom → Prop
  | .single ⟨S, some R⟩ =>
      (R = .bang a (.atom p) ∧ TreeCtx.AllLeaves (OptPred (IsBForm b p)) S) ∨
      (R = .atom p ∧ S.AllEmpty)
  | .nest ⟨S₁, none⟩ (.unfinished, idx) (.single ⟨S₂, some R⟩) =>
      idx = a ∧ R = .atom p ∧ TreeCtx.AllLeaves (OptPred (IsBForm b p)) S₁ ∧ S₂.AllEmpty
  | _ => False

private lemma nonAssocLNS_no_badBang {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {a b : I} (hnot : ¬(a ≤ b)) {p : Atom}
    {G : NonAssocLNS I Atom} (h : NonAssocLNSProof sig G) :
    ¬ BadBangNonAssoc a b p G := by
  induction h with
  | init A =>
    rintro (⟨rfl, hall⟩ | ⟨rfl, hEmp⟩)
    · have hleaf := (NonEmptyTree.allLeaves_leaf _ _).mp
        ((TreeCtx.allLeaves_some _ _).mp ((allLeaves_toSkeleton_iff (IsBForm b p) _).mp hall))
      rcases hleaf with h1 | h2
      · cases h1
      · injection h2 with hab _
        exact hnot (hab ▸ le_refl b)
    · exact absurd ((toSkeleton_allEmpty_iff _).mp hEmp) (by simp)
  | oneR | tensorR _ _ | limpR _ | blaR _ | withR _ _ | oplusR1 _ | oplusR2 _ =>
    rintro (⟨hR, _⟩ | ⟨hR, _⟩) <;> cases hR
  | @oneL c G _ _ | @zeroL c G | @tensorL c _ _ G _ _ | @withL1 c _ _ G _ _
    | @withL2 c _ _ G _ _ | @oplusL c _ _ G _ _ _ _ =>
    cases G with
    | none => exact id
    | some _ =>
      rintro (⟨_, hall⟩ | ⟨_, hEmp⟩)
      · rcases allLeaves_of_fill_leaf ((allLeaves_toSkeleton_iff (IsBForm b p) _).mp hall)
          with h1 | h1 <;> cases h1
      · exact treeHole_fill_ne_none_of_some c _ ((toSkeleton_allEmpty_iff _).mp hEmp)
  | @limpL c Δ _ _ G _ _ _ _ =>
    cases G with
    | none => exact id
    | some _ =>
      rintro (⟨_, hall⟩ | ⟨_, hEmp⟩)
      · rcases allLeaves_of_fill_mkNode_right_leaf
          ((allLeaves_toSkeleton_iff (IsBForm b p) _).mp hall) with h1 | h1 <;> cases h1
      · rcases (treeHole_fill_eq_none_iff c _).mp ((toSkeleton_allEmpty_iff _).mp hEmp)
          with ⟨_, hmk⟩
        cases Δ <;> simp at hmk
  | @blaL c Δ _ _ G _ _ _ _ =>
    cases G with
    | none => exact id
    | some _ =>
      rintro (⟨_, hall⟩ | ⟨_, hEmp⟩)
      · rcases allLeaves_of_fill_mkNode_left_leaf
          ((allLeaves_toSkeleton_iff (IsBForm b p) _).mp hall) with h1 | h1 <;> cases h1
      · rcases (treeHole_fill_eq_none_iff c _).mp ((toSkeleton_allEmpty_iff _).mp hEmp)
          with ⟨_, hmk⟩
        cases Δ <;> simp at hmk
  | @contraction c Δ G _ _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro (⟨rfl, hall⟩ | ⟨rfl, hEmp⟩)
      · have hΓ := (allLeaves_toSkeleton_iff (IsBForm b p) _).mp hall
        have hΔ := TreeHole.allLeaves_of_fill hΓ
        exact ih (Or.inl ⟨rfl, (allLeaves_toSkeleton_iff (IsBForm b p) _).mpr
          (TreeHole.allLeaves_fill_of hΓ ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨hΔ, hΔ⟩))⟩)
      · rcases (treeHole_fill_eq_none_iff c Δ).mp ((toSkeleton_allEmpty_iff _).mp hEmp)
          with ⟨rfl, rfl⟩
        exact ih (Or.inr ⟨rfl, by simp⟩)
  | @weakening c Δ G _ _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro (⟨rfl, hall⟩ | ⟨rfl, hEmp⟩)
      · have hΓ := (allLeaves_toSkeleton_iff (IsBForm b p) _).mp hall
        exact ih (Or.inl ⟨rfl, (allLeaves_toSkeleton_iff (IsBForm b p) _).mpr
          (TreeHole.allLeaves_fill_of hΓ (TreeCtx.allLeaves_none _))⟩)
      · rcases (treeHole_fill_eq_none_iff c Δ).mp ((toSkeleton_allEmpty_iff _).mp hEmp)
          with ⟨rfl, _⟩
        exact ih (Or.inr ⟨rfl, by simp⟩)
  | @exchange1 c Δ₁ Δ₂ G _ _ ih | @exchange2 c Δ₁ Δ₂ G _ _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro (⟨rfl, hall⟩ | ⟨rfl, hEmp⟩)
      · have hΓ := (allLeaves_toSkeleton_iff (IsBForm b p) _).mp hall
        have h12 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hΓ)
        exact ih (Or.inl ⟨rfl, (allLeaves_toSkeleton_iff (IsBForm b p) _).mpr
          (TreeHole.allLeaves_fill_of hΓ
            ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h12.2, h12.1⟩))⟩)
      · rcases (treeHole_fill_eq_none_iff c _).mp ((toSkeleton_allEmpty_iff _).mp hEmp)
          with ⟨rfl, hmk⟩
        cases Δ₁ <;> cases Δ₂ <;> simp at hmk
        exact ih (Or.inr ⟨rfl, by simp⟩)
  | @assoc1 c Δ₁ Δ₂ Δ₃ G _ _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro (⟨rfl, hall⟩ | ⟨rfl, hEmp⟩)
      · have hΓ := (allLeaves_toSkeleton_iff (IsBForm b p) _).mp hall
        have h1 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hΓ)
        have h2 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp h1.2
        exact ih (Or.inl ⟨rfl, (allLeaves_toSkeleton_iff (IsBForm b p) _).mpr
          (TreeHole.allLeaves_fill_of hΓ ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr
            ⟨(TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h1.1, h2.1⟩, h2.2⟩))⟩)
      · rcases (treeHole_fill_eq_none_iff c _).mp ((toSkeleton_allEmpty_iff _).mp hEmp)
          with ⟨rfl, hmk⟩
        cases Δ₁ <;> cases Δ₂ <;> cases Δ₃ <;> simp at hmk
        exact ih (Or.inr ⟨rfl, by simp⟩)
  | @assoc2 c Δ₁ Δ₂ Δ₃ G _ _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro (⟨rfl, hall⟩ | ⟨rfl, hEmp⟩)
      · have hΓ := (allLeaves_toSkeleton_iff (IsBForm b p) _).mp hall
        have h1 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hΓ)
        have h2 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp h1.1
        exact ih (Or.inl ⟨rfl, (allLeaves_toSkeleton_iff (IsBForm b p) _).mpr
          (TreeHole.allLeaves_fill_of hΓ ((TreeCtx.allLeaves_mkNode_iff _ _ _).mpr
            ⟨h2.1, (TreeCtx.allLeaves_mkNode_iff _ _ _).mpr ⟨h2.2, h1.2⟩⟩))⟩)
      · rcases (treeHole_fill_eq_none_iff c _).mp ((toSkeleton_allEmpty_iff _).mp hEmp)
          with ⟨rfl, hmk⟩
        cases Δ₁ <;> cases Δ₂ <;> cases Δ₃ <;> simp at hmk
        exact ih (Or.inr ⟨rfl, by simp⟩)
  | @bangR Γ _ _ _ ih =>
    rintro (⟨hEq, hall⟩ | ⟨hEq, _⟩)
    · injection hEq with hidx hF; subst hidx; subst hF
      exact ih ⟨rfl, rfl, hall, Skeleton.allEmpty_skeleton Γ⟩
    · cases hEq
  | @bangK _ _ _ _ _ _ _ G H hj hsync _ _ =>
    cases G with
    | some _ => exact id
    | none =>
      cases H with
      | none => exact id
      | some _ =>
        rintro ⟨rfl, rfl, h1, h2⟩
        rcases syncStep_extract_witness hsync h1 ((skeleton_allEmpty_iff _).mp h2) with
          ⟨a₁, _, _, _, hR, ha₁, _⟩
        rcases (syncKStep_iff.mp hR) with ⟨rfl, _, _, _⟩
        rcases ha₁ with h1' | h2'
        · cases h1'
        · injection h2' with hjb _; exact hnot (hjb ▸ mem_upset_iff.mp hj)
  | @bang4 _ _ _ _ _ _ _ G H hj hsync _ _ =>
    cases G with
    | some _ => exact id
    | none =>
      cases H with
      | none => exact id
      | some _ =>
        rintro ⟨rfl, rfl, h1, h2⟩
        rcases syncStep_extract_witness hsync h1 ((skeleton_allEmpty_iff _).mp h2) with
          ⟨a₁, _, _, _, hR, ha₁, _⟩
        rcases (sync4Step_iff.mp hR) with ⟨rfl, _, _, _⟩
        rcases ha₁ with h1' | h2'
        · cases h1'
        · injection h2' with hjb _
          exact hnot (hjb ▸ (FunctorialSignature.mem_upsetFour_iff.mp hj).1)
  | @weakLeft _ _ _ _ _ _ _ G H _ hsync _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      cases H with
      | none => exact id
      | some _ =>
        rintro ⟨rfl, rfl, h1, h2⟩
        have h12 := syncStep_pres_allLeaves ?_ hsync h1 ((skeleton_allEmpty_iff _).mp h2)
        · exact ih ⟨rfl, rfl, h12.1, (skeleton_allEmpty_iff _).mpr h12.2⟩
        · intro a₁ a₂ b₁ b₂ hR _ _
          rcases (syncWeakStep_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨trivial, rfl⟩
  | @release _ S₂ _ G H _ _ _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      cases H with
      | none => exact id
      | some _ =>
        rintro ⟨rfl, rfl, _, h2⟩
        exact ih (Or.inr ⟨rfl, by rw [Skeleton.prune_eq_none_of_allEmpty h2]; simp⟩)
  | @bangD Γ _ _ _ _ G _ hsync hsub _ =>
    cases G with
    | none => exact id
    | some _ =>
      rintro (⟨_, hall⟩ | ⟨_, hEmp⟩)
      · exact nonAssocLNS_no_bangD_of_atomOrBang hsync hsub
          (treeCtx_allLeaves_imp (fun o ho ↦ match o with
            | none => trivial
            | some x => isBForm_imp_isAtomOrBangAtom x ho) hall)
      · have hnone := (toSkeleton_allEmpty_iff _).mp hEmp
        subst hnone
        rw [TreeCtx.toSkeleton_none] at hsync
        cases hsync
  | @bangT c _ _ G _ _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro (⟨rfl, hall⟩ | ⟨_, hEmp⟩)
      · have hΓ := (allLeaves_toSkeleton_iff (IsBForm b p) _).mp hall
        rcases allLeaves_of_fill_leaf hΓ with h1 | h2
        · cases h1
        · injection h2 with _ hF; subst hF
          exact ih (Or.inl ⟨rfl, (allLeaves_toSkeleton_iff (IsBForm b p) _).mpr
            (TreeHole.allLeaves_fill_of hΓ
              ((TreeCtx.allLeaves_some _ _).mpr
                ((NonEmptyTree.allLeaves_leaf _ _).mpr (Or.inl rfl))))⟩)
      · exact treeHole_fill_ne_none_of_some c _ ((toSkeleton_allEmpty_iff _).mp hEmp)

/-- Preorder characterization in non-associative `LNS_Σ`: for an atomic proposition `p`,
`!ᵇ p ⇒ !ᵃ p` is derivable iff `a ≤ b` (`main.tex:462-463, 686-700`). -/
theorem nonAssocLNS_bang_atom_iff {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (a b : I) (p : Atom) :
    NonAssocLNSProof sig
      (.single ⟨TreeCtx.toSkeleton (some (.leaf (.bang b (.atom p)))),
        some (.bang a (.atom p))⟩) ↔ a ≤ b := by
  constructor
  · intro hproof
    by_contra hnot
    exact nonAssocLNS_no_badBang hnot hproof
      (Or.inl ⟨rfl, (allLeaves_toSkeleton_iff (IsBForm b p) _).mpr
        ((TreeCtx.allLeaves_some _ _).mpr ((NonEmptyTree.allLeaves_leaf _ _).mpr (Or.inr rfl)))⟩)
  · intro hab
    exact nonAssocLNS_bang_mono sig hab (.atom p)

/-- Non-canonicity in non-associative `LNS_Σ`: if `¬(a ≤ b)`, then `!ᵇ p ⇒ !ᵃ p` is unprovable
(`main.tex:454-456`). -/
theorem nonAssocLNS_non_canonical {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {a b : I} (hnot : ¬(a ≤ b)) (p : Atom) :
    ¬ NonAssocLNSProof sig
      (.single ⟨TreeCtx.toSkeleton (some (.leaf (.bang b (.atom p)))),
        some (.bang a (.atom p))⟩) := by
  rw [nonAssocLNS_bang_atom_iff]
  exact hnot

/-! ## Strict Non-Associativity Separation (`main.tex:687-696`) -/

private def GoodAssocFormula {I : Type u} {Atom : Type v} (i : I) (a b c : Atom)
    (x : Formula I Atom) : Prop :=
  x = .atom a ∨ x = .atom b ∨ x = .atom c ∨
  x = .bang i (.atom a) ∨ x = .bang i (.atom b) ∨ x = .bang i (.atom c)

private lemma goodAssoc_imp_isAtomOrBangAtom {I : Type u} {Atom : Type v} {i : I} {a b c : Atom}
    (x : Formula I Atom) (h : GoodAssocFormula i a b c x) : IsAtomOrBangAtom x := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

private lemma allHasFunctorial_eq_none_of_goodAssoc {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I} {a b c : Atom} {ax : FunctorialAxiom}
    (hnax : ax ∉ sig.axioms i) {Δ : TreeCtx (Formula I Atom)}
    (hgood : TreeCtx.AllLeaves (GoodAssocFormula i a b c) Δ)
    (hax : TreeCtx.AllHasFunctorialAxiom sig ax Δ) : Δ = none := by
  cases Δ with
  | none => rfl
  | some t =>
    exfalso
    cases ht : t.leaves with
    | nil => exact t.leaves_ne_nil ht
    | cons x xs =>
      have hx : x ∈ TreeCtx.leaves (some t) := by simp [ht]
      have hxgood := (TreeCtx.allLeaves_iff_forall_mem_leaves _ _).mp hgood x hx
      have hxax := (TreeCtx.allHasFunctorialAxiom_iff_forall_mem_leaves _ _ _).mp hax x hx
      rcases hxgood with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Formula.hasFunctorialAxiom_atom sig ax a hxax
      · exact Formula.hasFunctorialAxiom_atom sig ax b hxax
      · exact Formula.hasFunctorialAxiom_atom sig ax c hxax
      · exact hnax ((Formula.hasFunctorialAxiom_bang sig ax i (.atom a)).mp hxax)
      · exact hnax ((Formula.hasFunctorialAxiom_bang sig ax i (.atom b)).mp hxax)
      · exact hnax ((Formula.hasFunctorialAxiom_bang sig ax i (.atom c)).mp hxax)

private def BadRightAssocNest {I : Type u} {Atom : Type v} (i : I) (a b c : Atom)
    (S₁ S₂ : Skeleton I Atom) : Prop :=
  ∃ L₁ R₁ L₂ R₂ : NonEmptyTree (Option (Formula I Atom)),
    S₁ = some (.node L₁ R₁) ∧ S₂ = some (.node L₂ R₂) ∧
    L₁.AllLeaves (OptPred (GoodAssocFormula i a b c)) ∧
    R₁.AllLeaves (OptPred (GoodAssocFormula i a b c)) ∧
    L₂.AllLeaves (OptPred (GoodAssocFormula i a b c)) ∧
    R₂.AllLeaves (OptPred (GoodAssocFormula i a b c)) ∧
    L₁.AllLeaves (OptPred (NoAtom b)) ∧
    L₂.AllLeaves (OptPred (NoAtom b)) ∧
    R₁.AllLeaves (OptPred (NoAtom a)) ∧
    R₂.AllLeaves (OptPred (NoAtom a))

private def BadRightAssocInv {I : Type u} {Atom : Type v} (i : I) (a b c : Atom) :
    NonAssocLNS I Atom → Prop
  | .single ⟨S, some G⟩ =>
      (G = .bang i (.tensor (.tensor (.atom a) (.atom b)) (.atom c)) ∨
        G = .tensor (.tensor (.atom a) (.atom b)) (.atom c)) ∧
      ∃ l r : NonEmptyTree (Formula I Atom),
        S = TreeCtx.toSkeleton (some (.node l r)) ∧
        l.AllLeaves (GoodAssocFormula i a b c) ∧
        r.AllLeaves (GoodAssocFormula i a b c) ∧
        l.AllLeaves (NoAtom b) ∧
        r.AllLeaves (NoAtom a)
  | .nest ⟨S₁, none⟩ (.unfinished, idx) (.single ⟨S₂, some R⟩) =>
      idx = i ∧ R = .tensor (.tensor (.atom a) (.atom b)) (.atom c) ∧
      BadRightAssocNest i a b c S₁ S₂
  | _ => False

private lemma badRightAssocNest_syncStep {I : Type u} {Atom : Type v}
    {i : I} {a b c : Atom}
    {R : Option (Formula I Atom) → Option (Formula I Atom) →
      Option (Formula I Atom) → Option (Formula I Atom) → Prop}
    (hR_good : ∀ a₁ a₂ b₁ b₂, R a₁ a₂ b₁ b₂ →
      OptPred (GoodAssocFormula i a b c) a₁ → OptPred (GoodAssocFormula i a b c) a₂ →
      OptPred (GoodAssocFormula i a b c) b₁ ∧ OptPred (GoodAssocFormula i a b c) b₂)
    (hR_no : ∀ q a₁ a₂ b₁ b₂, R a₁ a₂ b₁ b₂ →
      OptPred (NoAtom q) a₁ → OptPred (NoAtom q) a₂ →
      OptPred (NoAtom q) b₁ ∧ OptPred (NoAtom q) b₂)
    {S₁ S₂ S₁' S₂' : Skeleton I Atom}
    (hsync : SyncStep R S₁ S₂ S₁' S₂')
    (hinv : BadRightAssocNest i a b c S₁ S₂) :
    BadRightAssocNest i a b c S₁' S₂' := by
  rcases hinv with ⟨L₁, R₁, L₂, R₂, rfl, rfl, hgl1, hgr1, hgl2, hgr2, hnbl1, hnbl2, hnar1, hnar2⟩
  cases hsync with
  | some ht =>
    cases ht with
    | left hl =>
      have hg := syncTreeStep_pres_allLeaves hR_good hl hgl1 hgl2
      have hn := syncTreeStep_pres_allLeaves (hR_no b) hl hnbl1 hnbl2
      exact ⟨_, R₁, _, R₂, rfl, rfl, hg.1, hgr1, hg.2, hgr2, hn.1, hn.2, hnar1, hnar2⟩
    | right hr =>
      have hg := syncTreeStep_pres_allLeaves hR_good hr hgr1 hgr2
      have hn := syncTreeStep_pres_allLeaves (hR_no a) hr hnar1 hnar2
      exact ⟨L₁, _, L₂, _, rfl, rfl, hgl1, hg.1, hgl2, hg.2, hnbl1, hnbl2, hn.1, hn.2⟩

private lemma nonAssocLNS_no_badRightAssoc {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I} {a b c : Atom}
    (hnA1 : FunctorialAxiom.A1 ∉ sig.axioms i)
    (hnA2 : FunctorialAxiom.A2 ∉ sig.axioms i)
    (hnE : FunctorialAxiom.E ∉ sig.axioms i)
    (hnC : FunctorialAxiom.C ∉ sig.axioms i)
    {G : NonAssocLNS I Atom} (h : NonAssocLNSProof sig G) :
    ¬ BadRightAssocInv i a b c G := by
  have hNeedA : ∀ R,
      (R = Formula.bang i (.tensor (.tensor (.atom a) (.atom b)) (.atom c)) ∨
        R = .tensor (.tensor (.atom a) (.atom b)) (.atom c)) → NeedsAtom a R := by
    rintro _ (rfl | rfl) <;> exact Or.inl (Or.inl rfl)
  have hNeedB : ∀ R,
      (R = Formula.bang i (.tensor (.tensor (.atom a) (.atom b)) (.atom c)) ∨
        R = .tensor (.tensor (.atom a) (.atom b)) (.atom c)) → NeedsAtom b R := by
    rintro _ (rfl | rfl) <;> exact Or.inl (Or.inr rfl)
  induction h with
  | init _ =>
    rintro ⟨_, _, _, hEq, _⟩
    exact absurd (toSkeleton_injective hEq) (by simp)
  | oneR | limpR _ | blaR _ | withR _ _ | oplusR1 _ | oplusR2 _ =>
    rintro ⟨hG | hG, _⟩ <;> cases hG
  | @oneL hole G _ _ | @zeroL hole G | @tensorL hole _ _ G _ _ | @withL1 hole _ _ G _ _
    | @withL2 hole _ _ G _ _ | @oplusL hole _ _ G _ _ _ _ =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨_, l, r, hEq, hgl, hgr, _, _⟩
      have hall : TreeCtx.AllLeaves (GoodAssocFormula i a b c) (some (.node l r)) := by
        rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_node_iff]; exact ⟨hgl, hgr⟩
      rw [← toSkeleton_injective hEq] at hall
      rcases allLeaves_of_fill_leaf hall with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  | @limpL hole _ _ _ G _ _ _ _ =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨_, l, r, hEq, hgl, hgr, _, _⟩
      have hall : TreeCtx.AllLeaves (GoodAssocFormula i a b c) (some (.node l r)) := by
        rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_node_iff]; exact ⟨hgl, hgr⟩
      rw [← toSkeleton_injective hEq] at hall
      rcases allLeaves_of_fill_mkNode_right_leaf hall with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  | @blaL hole _ _ _ G _ _ _ _ =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨_, l, r, hEq, hgl, hgr, _, _⟩
      have hall : TreeCtx.AllLeaves (GoodAssocFormula i a b c) (some (.node l r)) := by
        rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_node_iff]; exact ⟨hgl, hgr⟩
      rw [← toSkeleton_injective hEq] at hall
      rcases allLeaves_of_fill_mkNode_left_leaf hall with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1
  | @tensorR Γ₁ Γ₂ _ _ h₁ h₂ _ _ =>
    rintro ⟨hG | hG, l, r, hEq, _, _, hnb, _⟩
    · cases hG
    · injection hG with hA hB; subst hA; subst hB
      have hctx := toSkeleton_injective hEq
      cases Γ₁ with
      | none => exact nonAssocLNS_no_missingAtom (q := a) h₁ ⟨Or.inl rfl, by simp⟩
      | some t₁ =>
        cases Γ₂ with
        | none => exact nonAssocLNS_no_missingAtom (q := c) h₂ ⟨rfl, by simp⟩
        | some t₂ =>
          rw [TreeCtx.mkNode_some_some] at hctx
          injection hctx with hnd; injection hnd with ht₁ _; subst ht₁
          exact nonAssocLNS_no_missingAtom (q := b) h₁
            ⟨Or.inr rfl, (allLeaves_toSkeleton_iff (NoAtom b) _).mpr
              ((TreeCtx.allLeaves_some _ _).mpr hnb)⟩
  | @contraction hole Δ G hC _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨hG, l, r, hEq, hgl, hgr, hnb, hna⟩
      have hall : TreeCtx.AllLeaves (GoodAssocFormula i a b c) (hole.fill Δ) := by
        rw [toSkeleton_injective hEq, TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_node_iff]
        exact ⟨hgl, hgr⟩
      have hΔnone := allHasFunctorial_eq_none_of_goodAssoc hnC (TreeHole.allLeaves_of_fill hall) hC
      subst hΔnone
      exact ih ⟨hG, l, r, by simpa only [TreeCtx.mkNode_none_left] using hEq, hgl, hgr, hnb, hna⟩
  | @exchange1 hole Δ₁ Δ₂ G hE _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨hG, l, r, hEq, hgl, hgr, hnb, hna⟩
      have hall : TreeCtx.AllLeaves (GoodAssocFormula i a b c)
          (hole.fill (TreeCtx.mkNode Δ₁ Δ₂)) := by
        rw [toSkeleton_injective hEq, TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_node_iff]
        exact ⟨hgl, hgr⟩
      have h12 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)
      have hΔnone := allHasFunctorial_eq_none_of_goodAssoc hnE h12.1 hE
      subst hΔnone
      exact ih ⟨hG, l, r,
        by simpa only [TreeCtx.mkNode_none_left, TreeCtx.mkNode_none_right] using hEq,
        hgl, hgr, hnb, hna⟩
  | @exchange2 hole Δ₁ Δ₂ G hE _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨hG, l, r, hEq, hgl, hgr, hnb, hna⟩
      have hall : TreeCtx.AllLeaves (GoodAssocFormula i a b c)
          (hole.fill (TreeCtx.mkNode Δ₁ Δ₂)) := by
        rw [toSkeleton_injective hEq, TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_node_iff]
        exact ⟨hgl, hgr⟩
      have h12 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)
      have hΔnone := allHasFunctorial_eq_none_of_goodAssoc hnE h12.2 hE
      subst hΔnone
      exact ih ⟨hG, l, r,
        by simpa only [TreeCtx.mkNode_none_left, TreeCtx.mkNode_none_right] using hEq,
        hgl, hgr, hnb, hna⟩
  | @assoc1 hole Δ₁ Δ₂ Δ₃ G hA1 _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨hG, l, r, hEq, hgl, hgr, hnb, hna⟩
      have hall : TreeCtx.AllLeaves (GoodAssocFormula i a b c)
          (hole.fill (TreeCtx.mkNode Δ₁ (TreeCtx.mkNode Δ₂ Δ₃))) := by
        rw [toSkeleton_injective hEq, TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_node_iff]
        exact ⟨hgl, hgr⟩
      have h1 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)
      have hΔnone := allHasFunctorial_eq_none_of_goodAssoc hnA1 h1.1 hA1
      subst hΔnone
      exact ih ⟨hG, l, r, by simpa only [TreeCtx.mkNode_none_left] using hEq, hgl, hgr, hnb, hna⟩
  | @assoc2 hole Δ₁ Δ₂ Δ₃ G hA2 _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨hG, l, r, hEq, hgl, hgr, hnb, hna⟩
      have hall : TreeCtx.AllLeaves (GoodAssocFormula i a b c)
          (hole.fill (TreeCtx.mkNode (TreeCtx.mkNode Δ₁ Δ₂) Δ₃)) := by
        rw [toSkeleton_injective hEq, TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_node_iff]
        exact ⟨hgl, hgr⟩
      have h1 := (TreeCtx.allLeaves_mkNode_iff _ _ _).mp (TreeHole.allLeaves_of_fill hall)
      have hΔnone := allHasFunctorial_eq_none_of_goodAssoc hnA2 h1.2 hA2
      subst hΔnone
      exact ih ⟨hG, l, r, by simpa only [TreeCtx.mkNode_none_right] using hEq, hgl, hgr, hnb, hna⟩
  | @weakening hole Δ G _ hsub ih =>
    cases G with
    | none => exact id
    | some R =>
      rintro ⟨hG, l, r, hEq, hgl, hgr, hnb, hna⟩
      have hctx := toSkeleton_injective hEq
      cases hole with
      | top => exact nonAssocLNS_no_missingAtom (q := a) hsub ⟨hNeedA R hG, by simp⟩
      | left hole' r' =>
        rw [TreeHole.fill_left] at hctx
        cases hfl : hole'.fill Δ with
        | none =>
          rw [hfl, TreeCtx.mkNode_none_left] at hctx
          injection hctx with hr'; subst hr'
          rcases (treeHole_fill_eq_none_iff hole' Δ).mp hfl with ⟨rfl, _⟩
          exact ih ⟨hG, l, r, by simp, hgl, hgr, hnb, hna⟩
        | some l0 =>
          rw [hfl, TreeCtx.mkNode_some_some] at hctx
          injection hctx with hnd; injection hnd with hl0 hr'; subst hl0; subst hr'
          cases hfn : hole'.fill none with
          | none =>
            rw [show (TreeHole.left hole' r').fill none = some r' by
              rw [TreeHole.fill_left, hfn, TreeCtx.mkNode_none_left]] at hsub
            exact nonAssocLNS_no_missingAtom (q := a) hsub
              ⟨hNeedA R hG, (allLeaves_toSkeleton_iff (NoAtom a) _).mpr
                ((TreeCtx.allLeaves_some _ _).mpr hna)⟩
          | some l' =>
            have hgl' := (TreeCtx.allLeaves_some _ _).mp (hfn ▸ TreeHole.allLeaves_fill_of
              (by rw [hfl, TreeCtx.allLeaves_some]; exact hgl) (TreeCtx.allLeaves_none _))
            have hnb' := (TreeCtx.allLeaves_some _ _).mp (hfn ▸ TreeHole.allLeaves_fill_of
              (by rw [hfl, TreeCtx.allLeaves_some]; exact hnb) (TreeCtx.allLeaves_none _))
            exact ih ⟨hG, l', r', by rw [TreeHole.fill_left, hfn, TreeCtx.mkNode_some_some],
              hgl', hgr, hnb', hna⟩
      | right l' hole' =>
        rw [TreeHole.fill_right] at hctx
        cases hfr : hole'.fill Δ with
        | none =>
          rw [hfr, TreeCtx.mkNode_none_right] at hctx
          injection hctx with hl'; subst hl'
          rcases (treeHole_fill_eq_none_iff hole' Δ).mp hfr with ⟨rfl, _⟩
          exact ih ⟨hG, l, r, by simp, hgl, hgr, hnb, hna⟩
        | some r0 =>
          rw [hfr, TreeCtx.mkNode_some_some] at hctx
          injection hctx with hnd; injection hnd with hl' hr0; subst hl'; subst hr0
          cases hfn : hole'.fill none with
          | none =>
            rw [show (TreeHole.right l' hole').fill none = some l' by
              rw [TreeHole.fill_right, hfn, TreeCtx.mkNode_none_right]] at hsub
            exact nonAssocLNS_no_missingAtom (q := b) hsub
              ⟨hNeedB R hG, (allLeaves_toSkeleton_iff (NoAtom b) _).mpr
                ((TreeCtx.allLeaves_some _ _).mpr hnb)⟩
          | some r' =>
            have hgr' := (TreeCtx.allLeaves_some _ _).mp (hfn ▸ TreeHole.allLeaves_fill_of
              (by rw [hfr, TreeCtx.allLeaves_some]; exact hgr) (TreeCtx.allLeaves_none _))
            have hna' := (TreeCtx.allLeaves_some _ _).mp (hfn ▸ TreeHole.allLeaves_fill_of
              (by rw [hfr, TreeCtx.allLeaves_some]; exact hna) (TreeCtx.allLeaves_none _))
            exact ih ⟨hG, l', r', by rw [TreeHole.fill_right, hfn, TreeCtx.mkNode_some_some],
              hgl, hgr', hnb, hna'⟩
  | @bangR Γ _ _ _ ih =>
    rintro ⟨hG | hG, l, r, hEq, hgl, hgr, hnb, hna⟩
    · injection hG with hidx hF; subst hidx; subst hF
      have hctx := toSkeleton_injective hEq; subst hctx
      exact ih ⟨rfl, rfl, l.map some, r.map some, l.map (fun _ ↦ none), r.map (fun _ ↦ none),
        by simp, by simp,
        (nonEmptyTree_allLeaves_map _ _ _).mpr hgl,
        (nonEmptyTree_allLeaves_map _ _ _).mpr hgr,
        (nonEmptyTree_allLeaves_map _ _ _).mpr (nonEmptyTree_allLeaves_imp (fun _ _ ↦ trivial) hgl),
        (nonEmptyTree_allLeaves_map _ _ _).mpr (nonEmptyTree_allLeaves_imp (fun _ _ ↦ trivial) hgr),
        (nonEmptyTree_allLeaves_map _ _ _).mpr hnb,
        (nonEmptyTree_allLeaves_map _ _ _).mpr (nonEmptyTree_allLeaves_imp (fun _ _ ↦ trivial) hnb),
        (nonEmptyTree_allLeaves_map _ _ _).mpr hna,
        (nonEmptyTree_allLeaves_map _ _ _).mpr (nonEmptyTree_allLeaves_imp (fun _ _ ↦ trivial) hna)⟩
    · cases hG
  | @bangK _ _ _ _ _ _ F G H _ hsync _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      cases H with
      | none => exact id
      | some _ =>
        rintro ⟨rfl, rfl, hnest⟩
        refine ih ⟨rfl, rfl, badRightAssocNest_syncStep ?_ ?_ hsync hnest⟩
        · intro a₁ a₂ b₁ b₂ hR ha₁ _
          rcases (syncKStep_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩
          rcases ha₁ with h1 | h1 | h1 | h1 | h1 | h1
          · cases h1
          · cases h1
          · cases h1
          · injection h1 with _ hF; subst hF; exact ⟨trivial, Or.inl rfl⟩
          · injection h1 with _ hF; subst hF; exact ⟨trivial, Or.inr (Or.inl rfl)⟩
          · injection h1 with _ hF; subst hF; exact ⟨trivial, Or.inr (Or.inr (Or.inl rfl))⟩
        · intro q a₁ a₂ b₁ b₂ hR ha₁ _
          rcases (syncKStep_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩
          cases F with | atom _ => exact ⟨trivial, ha₁⟩ | _ => exact False.elim ha₁
  | @bang4 _ _ _ _ _ _ _ G H _ hsync _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      cases H with
      | none => exact id
      | some _ =>
        rintro ⟨rfl, rfl, hnest⟩
        refine ih ⟨rfl, rfl, badRightAssocNest_syncStep ?_ ?_ hsync hnest⟩
        · intro a₁ a₂ b₁ b₂ hR ha₁ _
          rcases (sync4Step_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨trivial, ha₁⟩
        · intro _ a₁ a₂ b₁ b₂ hR ha₁ _
          rcases (sync4Step_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨trivial, ha₁⟩
  | @weakLeft _ _ _ _ _ _ _ G H _ hsync _ ih =>
    cases G with
    | some _ => exact id
    | none =>
      cases H with
      | none => exact id
      | some _ =>
        rintro ⟨rfl, rfl, hnest⟩
        refine ih ⟨rfl, rfl, badRightAssocNest_syncStep ?_ ?_ hsync hnest⟩
        · intro a₁ a₂ b₁ b₂ hR _ _
          rcases (syncWeakStep_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨trivial, trivial⟩
        · intro _ a₁ a₂ b₁ b₂ hR _ _
          rcases (syncWeakStep_iff.mp hR) with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨trivial, trivial⟩
  | @release _ _ _ G H _ _ hsub ih =>
    cases G with
    | some _ => exact id
    | none =>
      cases H with
      | none => exact id
      | some _ =>
        rintro ⟨rfl, rfl, _, _, L₂, R₂, _, rfl, _, _, hgl2, hgr2, _, hnbl2, _, hnar2⟩
        have hgl2p := nonEmptyTree_allLeaves_prune_of hgl2
        have hgr2p := nonEmptyTree_allLeaves_prune_of hgr2
        have hnbl2p := nonEmptyTree_allLeaves_prune_of hnbl2
        have hnar2p := nonEmptyTree_allLeaves_prune_of hnar2
        rw [Skeleton.prune_some, NonEmptyTree.prune_node] at hsub ih
        cases hlp : L₂.prune with
        | none =>
          rw [hlp, TreeCtx.mkNode_none_left] at hsub
          exact nonAssocLNS_no_missingAtom (q := a) hsub
            ⟨Or.inl (Or.inl rfl), (allLeaves_toSkeleton_iff (NoAtom a) _).mpr hnar2p⟩
        | some l' =>
          cases hrp : R₂.prune with
          | none =>
            rw [hlp, hrp, TreeCtx.mkNode_none_right] at hsub
            rw [hlp] at hnbl2p
            exact nonAssocLNS_no_missingAtom (q := b) hsub
              ⟨Or.inl (Or.inr rfl), (allLeaves_toSkeleton_iff (NoAtom b) _).mpr hnbl2p⟩
          | some r' =>
            rw [hlp, TreeCtx.allLeaves_some] at hgl2p hnbl2p
            rw [hrp, TreeCtx.allLeaves_some] at hgr2p hnar2p
            exact ih ⟨Or.inr rfl, l', r',
              by rw [hlp, hrp, TreeCtx.mkNode_some_some], hgl2p, hgr2p, hnbl2p, hnar2p⟩
  | @bangD Γ _ _ _ _ G _ hsync hsub _ =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨_, l, r, hEq, hgl, hgr, _, _⟩
      exact nonAssocLNS_no_bangD_of_atomOrBang hsync hsub (by
        rw [allLeaves_toSkeleton_iff, toSkeleton_injective hEq, TreeCtx.allLeaves_some,
          NonEmptyTree.allLeaves_node_iff]
        exact ⟨nonEmptyTree_allLeaves_imp goodAssoc_imp_isAtomOrBangAtom hgl,
          nonEmptyTree_allLeaves_imp goodAssoc_imp_isAtomOrBangAtom hgr⟩)
  | @bangT hole idx F G _ _ ih =>
    cases G with
    | none => exact id
    | some _ =>
      rintro ⟨hG, l, r, hEq, hgl, hgr, hnb, hna⟩
      have hctx := toSkeleton_injective hEq
      cases hole with
      | top => rw [TreeHole.fill_top] at hctx; cases hctx
      | left hole' r' =>
        rw [TreeHole.fill_left] at hctx
        cases hfl : hole'.fill (some (.leaf (.bang idx F))) with
        | none => exact absurd hfl (treeHole_fill_ne_none_of_some hole' _)
        | some l0 =>
          rw [hfl, TreeCtx.mkNode_some_some] at hctx
          injection hctx with hnd; injection hnd with hl0 hr'; subst hl0; subst hr'
          have hbang_g : GoodAssocFormula i a b c (.bang idx F) :=
            allLeaves_of_fill_leaf (by rw [hfl, TreeCtx.allLeaves_some]; exact hgl)
          have hbang_n : NoAtom b (.bang idx F) :=
            allLeaves_of_fill_leaf (by rw [hfl, TreeCtx.allLeaves_some]; exact hnb)
          have hFg : GoodAssocFormula i a b c F := by
            rcases hbang_g with h1 | h1 | h1 | h1 | h1 | h1
            · cases h1
            · cases h1
            · cases h1
            · injection h1 with _ hF; subst hF; exact Or.inl rfl
            · injection h1 with _ hF; subst hF; exact Or.inr (Or.inl rfl)
            · injection h1 with _ hF; subst hF; exact Or.inr (Or.inr (Or.inl rfl))
          have hFn : NoAtom b F := by
            cases F with | atom _ => exact hbang_n | _ => exact False.elim hbang_n
          cases hfn : hole'.fill (some (.leaf F)) with
          | none => exact absurd hfn (treeHole_fill_ne_none_of_some hole' _)
          | some l' =>
            have hgl' := (TreeCtx.allLeaves_some _ _).mp (hfn ▸ TreeHole.allLeaves_fill_of
              (by rw [hfl, TreeCtx.allLeaves_some]; exact hgl)
              ((TreeCtx.allLeaves_some _ _).mpr ((NonEmptyTree.allLeaves_leaf _ _).mpr hFg)))
            have hnb' := (TreeCtx.allLeaves_some _ _).mp (hfn ▸ TreeHole.allLeaves_fill_of
              (by rw [hfl, TreeCtx.allLeaves_some]; exact hnb)
              ((TreeCtx.allLeaves_some _ _).mpr ((NonEmptyTree.allLeaves_leaf _ _).mpr hFn)))
            exact ih ⟨hG, l', r', by rw [TreeHole.fill_left, hfn, TreeCtx.mkNode_some_some],
              hgl', hgr, hnb', hna⟩
      | right l' hole' =>
        rw [TreeHole.fill_right] at hctx
        cases hfr : hole'.fill (some (.leaf (.bang idx F))) with
        | none => exact absurd hfr (treeHole_fill_ne_none_of_some hole' _)
        | some r0 =>
          rw [hfr, TreeCtx.mkNode_some_some] at hctx
          injection hctx with hnd; injection hnd with hl' hr0; subst hl'; subst hr0
          have hbang_g : GoodAssocFormula i a b c (.bang idx F) :=
            allLeaves_of_fill_leaf (by rw [hfr, TreeCtx.allLeaves_some]; exact hgr)
          have hbang_n : NoAtom a (.bang idx F) :=
            allLeaves_of_fill_leaf (by rw [hfr, TreeCtx.allLeaves_some]; exact hna)
          have hFg : GoodAssocFormula i a b c F := by
            rcases hbang_g with h1 | h1 | h1 | h1 | h1 | h1
            · cases h1
            · cases h1
            · cases h1
            · injection h1 with _ hF; subst hF; exact Or.inl rfl
            · injection h1 with _ hF; subst hF; exact Or.inr (Or.inl rfl)
            · injection h1 with _ hF; subst hF; exact Or.inr (Or.inr (Or.inl rfl))
          have hFn : NoAtom a F := by
            cases F with | atom _ => exact hbang_n | _ => exact False.elim hbang_n
          cases hfn : hole'.fill (some (.leaf F)) with
          | none => exact absurd hfn (treeHole_fill_ne_none_of_some hole' _)
          | some r' =>
            have hgr' := (TreeCtx.allLeaves_some _ _).mp (hfn ▸ TreeHole.allLeaves_fill_of
              (by rw [hfr, TreeCtx.allLeaves_some]; exact hgr)
              ((TreeCtx.allLeaves_some _ _).mpr ((NonEmptyTree.allLeaves_leaf _ _).mpr hFg)))
            have hna' := (TreeCtx.allLeaves_some _ _).mp (hfn ▸ TreeHole.allLeaves_fill_of
              (by rw [hfr, TreeCtx.allLeaves_some]; exact hna)
              ((TreeCtx.allLeaves_some _ _).mpr ((NonEmptyTree.allLeaves_leaf _ _).mpr hFn)))
            exact ih ⟨hG, l', r', by rw [TreeHole.fill_right, hfn, TreeCtx.mkNode_some_some],
              hgl, hgr', hnb, hna'⟩

/-- Strict non-associativity separation in skeleton `LNS_Σ` (`main.tex:687-696`):
when `A1, A2, E, C ∉ f(i)` (even if `T, 4, D, W ∈ f(i)`) and `a ≠ b`, `a ≠ c`, the
right-bracketed sequent `(!ⁱ a, (!ⁱ b, !ⁱ c)) ⇒ !ⁱ((a ⊗ b) ⊗ c)` is unprovable in
`NonAssocLNSProof`, contrasting with the unconditionally provable left-bracketed sequent
`nonAssocLNS_left_assoc_provable` and with `nonAssocLNS_right_to_left_assoc_of_A1`. -/
theorem nonAssocLNS_right_to_left_assoc_unprovable {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I}
    (hnA1 : FunctorialAxiom.A1 ∉ sig.axioms i)
    (hnA2 : FunctorialAxiom.A2 ∉ sig.axioms i)
    (hnE : FunctorialAxiom.E ∉ sig.axioms i)
    (hnC : FunctorialAxiom.C ∉ sig.axioms i)
    {a b c : Atom} (hab : a ≠ b) (hac : a ≠ c) :
    ¬ NonAssocLNSProof sig
      (.single ⟨TreeCtx.toSkeleton (some (.node (.leaf (.bang i (.atom a)))
        (.node (.leaf (.bang i (.atom b))) (.leaf (.bang i (.atom c)))))),
        some (.bang i (.tensor (.tensor (.atom a) (.atom b)) (.atom c)))⟩) := by
  intro hproof
  refine nonAssocLNS_no_badRightAssoc hnA1 hnA2 hnE hnC hproof
    ⟨Or.inl rfl, .leaf (.bang i (.atom a)),
      .node (.leaf (.bang i (.atom b))) (.leaf (.bang i (.atom c))), rfl, ?_, ?_, ?_, ?_⟩
  · exact (NonEmptyTree.allLeaves_leaf _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact (NonEmptyTree.allLeaves_node_iff _ _ _).mpr
      ⟨(NonEmptyTree.allLeaves_leaf _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
       (NonEmptyTree.allLeaves_leaf _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩
  · exact (NonEmptyTree.allLeaves_leaf _ _).mpr hab
  · exact (NonEmptyTree.allLeaves_node_iff _ _ _).mpr
      ⟨(NonEmptyTree.allLeaves_leaf _ _).mpr hab.symm,
       (NonEmptyTree.allLeaves_leaf _ _).mpr hac.symm⟩

/-- Concrete joint non-vacuity witness for strict non-associativity on `ThreeIdx` and `Fin 3`:
there exists a functorial signature in which left-bracketed promotion succeeds while
right-bracketed promotion to `!ⁱ((a ⊗ b) ⊗ c)` is unprovable. -/
theorem nonAssocLNS_strict_nonassoc_witness :
    ∃ (sig : FunctorialSignature ThreeIdx),
      NonAssocLNSProof sig
        (.single ⟨TreeCtx.toSkeleton
          (some (.node (.node (.leaf (.bang ThreeIdx.i (.atom (0 : Fin 3))))
            (.leaf (.bang ThreeIdx.i (.atom 1))))
            (.leaf (.bang ThreeIdx.i (.atom 2))))),
          some (.bang ThreeIdx.i (.tensor (.tensor (.atom 0) (.atom 1)) (.atom 2)))⟩) ∧
      ¬ NonAssocLNSProof sig
        (.single ⟨TreeCtx.toSkeleton
          (some (.node (.leaf (.bang ThreeIdx.i (.atom (0 : Fin 3))))
            (.node (.leaf (.bang ThreeIdx.i (.atom 1)))
              (.leaf (.bang ThreeIdx.i (.atom 2)))))),
          some (.bang ThreeIdx.i (.tensor (.tensor (.atom 0) (.atom 1)) (.atom 2)))⟩) := by
  let sig : FunctorialSignature ThreeIdx :=
    { axioms := fun _ ↦ {.K, .T, .Four, .D, .W}
      upward_closed := fun _ _ hx ↦ hx
      has_K := fun _ ↦ by simp }
  refine ⟨sig,
    nonAssocLNS_left_assoc_provable sig .i (.atom 0) (.atom 1) (.atom 2),
    nonAssocLNS_right_to_left_assoc_unprovable sig ?_ ?_ ?_ ?_ (by decide) (by decide)⟩ <;>
  · simp [sig]

end

end Papers.arxiv_2404_11445
