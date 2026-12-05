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

public import Papers.arxiv_2404_11445.AssocLNS

/-! # Non-Associative Skeleton-Based Multi-Modal `LNS_Σ` and Example 2

This module formalizes Section 3.2 (`main.tex:686-715`) of Carlos Olarte and Elaine Pimentel,
*"Multi-modalities and non-commutativity/associativity in functorial linear logic: a case study"*
(`arXiv:2404.11445`).

## Main definitions

- `TreeCtx.AllHasFunctorialAxiom`: leaf-level functorial axiom side conditions on tree contexts.
- `SyncKStep`, `Sync4Step`, `SyncWeakStep`: synchronized skeleton leaf updates for `!ⁱ_k`, `!ⁱ_4`,
  `!ⁱ_d`, and hole-pruning weakening (`main.tex:693-700`).
- `NonAssocLNSProof`, `NonAssocLNSJudgement` (with `Cslib.Logic.HasInferenceSystem`), and
  `NonAssocLNSRuleSchema`: the end-active skeleton-based non-associative multi-modal linear nested
  sequent calculus (`main.tex:686-700`).
- `SkeletonLiftStep`, `SkeletonLiftStar`, and `NonAssocPromotionConfig`: configurations `Γ^{≤ i}`
  reachable via `K`/`4`/`W` lifting across an unfinished nesting `\\ⁱ` and skeleton pruning `r`
  (`main.tex:703-715`).

## Main results

- `nonAssocLNSRuleSchemas_endActive_bound` and `nonAssocLNS_is_endActive`: verification that every
  rule of non-associative `LNS_Σ` is end-active (Definition 3, `def:end-active`).
- `nonAssocLNS_axiom_K`, `nonAssocLNS_axiom_T`, `nonAssocLNS_axiom_4`, `nonAssocLNS_axiom_D_zero`,
  `nonAssocLNS_axiom_D_neg`, `nonAssocLNS_axiom_C`, `nonAssocLNS_axiom_W`,
  `nonAssocLNS_axiom_E_fwd`, `nonAssocLNS_axiom_E_bwd`, `nonAssocLNS_axiom_A1`,
  `nonAssocLNS_axiom_A2`, `nonAssocLNS_bang_mono`: derivability of all modal, substructural, and
  preorder axioms (`main.tex:462, 482-500`).
- `example2_config_keep_bang`, `example2_config_strip_bang`, `example2_complete_classification`,
  and `example2_nonvacuity`: complete formalization of Example 2 (`main.tex:703-715`), showing
  that both `(A, !ʲ B)` and `(A, B)` are reachable configurations of `Γ^{≤ i}` (and are the exact
  two reachable configurations when `W ∉ f(i), f(j)`).
- `acLL_to_nonAssocLNS`: faithful tree-preserving embedding from `acLL` into non-associative
  `LNS_Σ` when `T, 4 ∈ f(i)` for all `i ∈ I`.
-/

public section

namespace Papers.arxiv_2404_11445

universe u v

/-! ## Tree Functorial Side Conditions and Synchronized Skeleton Steps -/

/-- Every leaf in a `TreeCtx` is a banged formula `!ʲ F` carrying functorial axiom `a`. -/
def TreeCtx.AllHasFunctorialAxiom {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (a : FunctorialAxiom) (Δ : TreeCtx (Formula I Atom)) : Prop :=
  TreeCtx.AllLeaves (Formula.HasFunctorialAxiom sig a) Δ

/-- `TreeCtx.AllHasFunctorialAxiom` on a single banged leaf. -/
theorem TreeCtx.allHasFunctorialAxiom_single_bang {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {a : FunctorialAxiom} {j : I} {F : Formula I Atom}
    (h : a ∈ sig.axioms j) :
    TreeCtx.AllHasFunctorialAxiom sig a (some (.leaf (.bang j F))) := by
  unfold AllHasFunctorialAxiom
  rw [TreeCtx.allLeaves_some, NonEmptyTree.allLeaves_leaf, Formula.hasFunctorialAxiom_bang]
  exact h

/-- Leaf-level characterization of `TreeCtx.AllHasFunctorialAxiom`. -/
theorem TreeCtx.allHasFunctorialAxiom_iff_forall_mem_leaves {I : Type u} [Preorder I]
    {Atom : Type v} (sig : FunctorialSignature I) (a : FunctorialAxiom)
    (Δ : TreeCtx (Formula I Atom)) :
    TreeCtx.AllHasFunctorialAxiom sig a Δ ↔ ∀ F ∈ Δ.leaves, Formula.HasFunctorialAxiom sig a F := by
  unfold AllHasFunctorialAxiom
  exact TreeCtx.allLeaves_iff_forall_mem_leaves _ Δ

/-- Synchronized leaf update for `!ⁱ_k` and `!ⁱ_d`: moves `!ʲ F` from the left skeleton to `F`
at the corresponding hole of the right skeleton (`main.tex:693, 699`). -/
def SyncKStep {I : Type u} {Atom : Type v} (j : I) (F : Formula I Atom)
    (a₁ a₂ b₁ b₂ : Option (Formula I Atom)) : Prop :=
  a₁ = some (.bang j F) ∧ a₂ = none ∧ b₁ = none ∧ b₂ = some F

/-- Synchronized leaf update for `!ⁱ_4`: copies `!ʲ F` from the left skeleton to `!ʲ F` at the
corresponding hole of the right skeleton (`main.tex:676, 704`). -/
def Sync4Step {I : Type u} {Atom : Type v} (j : I) (F : Formula I Atom)
    (a₁ a₂ b₁ b₂ : Option (Formula I Atom)) : Prop :=
  a₁ = some (.bang j F) ∧ a₂ = none ∧ b₁ = none ∧ b₂ = some (.bang j F)

/-- Synchronized leaf update for weakening inside an unfinished nesting: removes `!ᵏ F` from the
left skeleton while keeping the corresponding hole empty on the right so `r` prunes it
(`main.tex:689, 704`). -/
def SyncWeakStep {I : Type u} {Atom : Type v} (k : I) (F : Formula I Atom)
    (a₁ a₂ b₁ b₂ : Option (Formula I Atom)) : Prop :=
  a₁ = some (.bang k F) ∧ a₂ = none ∧ b₁ = none ∧ b₂ = none

/-- Characterization of `SyncKStep`. -/
theorem syncKStep_iff {I : Type u} {Atom : Type v} {j : I} {F : Formula I Atom}
    {a₁ a₂ b₁ b₂ : Option (Formula I Atom)} :
    SyncKStep j F a₁ a₂ b₁ b₂ ↔
      a₁ = some (.bang j F) ∧ a₂ = none ∧ b₁ = none ∧ b₂ = some F := by
  rfl

/-- Characterization of `Sync4Step`. -/
theorem sync4Step_iff {I : Type u} {Atom : Type v} {j : I} {F : Formula I Atom}
    {a₁ a₂ b₁ b₂ : Option (Formula I Atom)} :
    Sync4Step j F a₁ a₂ b₁ b₂ ↔
      a₁ = some (.bang j F) ∧ a₂ = none ∧ b₁ = none ∧ b₂ = some (.bang j F) := by
  rfl

/-- Characterization of `SyncWeakStep`. -/
theorem syncWeakStep_iff {I : Type u} {Atom : Type v} {k : I} {F : Formula I Atom}
    {a₁ a₂ b₁ b₂ : Option (Formula I Atom)} :
    SyncWeakStep k F a₁ a₂ b₁ b₂ ↔
      a₁ = some (.bang k F) ∧ a₂ = none ∧ b₁ = none ∧ b₂ = none := by
  rfl

/-! ## The Non-Associative Skeleton `LNS_Σ` Calculus (`main.tex:686-700`) -/

/-- Cut-free derivations in the end-active skeleton-based non-associative multi-modal linear nested
sequent calculus (`main.tex:686-700`). -/
inductive NonAssocLNSProof {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) : NonAssocLNS I Atom → Prop where
  /-- Identity axiom `A ⇒ A`. -/
  | init (A : Formula I Atom) :
      NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton (some (.leaf A)), some A⟩)
  /-- Right rule for multiplicative unit `∅ ⇒ 1`. -/
  | oneR : NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton none, some .one⟩)
  /-- Left rule for multiplicative unit. -/
  | oneL {c : TreeHole (Formula I Atom)} {G : Option (Formula I Atom)}
      (h : NonAssocLNSProof sig (.single ⟨(c.fill none).toSkeleton, G⟩)) :
      NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf .one))).toSkeleton, G⟩)
  /-- Left rule for additive falsity `Γ{0} ⇒ G`. -/
  | zeroL (c : TreeHole (Formula I Atom)) (G : Option (Formula I Atom)) :
      NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf .zero))).toSkeleton, G⟩)
  /-- Left tensor rule. -/
  | tensorL {c : TreeHole (Formula I Atom)} {A B : Formula I Atom}
      {G : Option (Formula I Atom)}
      (h : NonAssocLNSProof sig
        (.single ⟨(c.fill (some (.node (.leaf A) (.leaf B)))).toSkeleton, G⟩)) :
      NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf (.tensor A B)))).toSkeleton, G⟩)
  /-- Right tensor rule. -/
  | tensorR {Γ₁ Γ₂ : TreeCtx (Formula I Atom)} {A B : Formula I Atom}
      (h₁ : NonAssocLNSProof sig (.single ⟨Γ₁.toSkeleton, some A⟩))
      (h₂ : NonAssocLNSProof sig (.single ⟨Γ₂.toSkeleton, some B⟩)) :
      NonAssocLNSProof sig (.single ⟨(TreeCtx.mkNode Γ₁ Γ₂).toSkeleton, some (.tensor A B)⟩)
  /-- Right implication rule. -/
  | limpR {Γ : TreeCtx (Formula I Atom)} {A B : Formula I Atom}
      (h : NonAssocLNSProof sig
        (.single ⟨(TreeCtx.mkNode (some (.leaf A)) Γ).toSkeleton, some B⟩)) :
      NonAssocLNSProof sig (.single ⟨Γ.toSkeleton, some (.limp A B)⟩)
  /-- Left implication rule. -/
  | limpL {c : TreeHole (Formula I Atom)} {Δ : TreeCtx (Formula I Atom)}
      {A B : Formula I Atom} {G : Option (Formula I Atom)}
      (h₁ : NonAssocLNSProof sig (.single ⟨Δ.toSkeleton, some A⟩))
      (h₂ : NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf B))).toSkeleton, G⟩)) :
      NonAssocLNSProof sig
        (.single ⟨(c.fill (TreeCtx.mkNode Δ (some (.leaf (.limp A B))))).toSkeleton, G⟩)
  /-- Right left-residual rule. -/
  | blaR {Γ : TreeCtx (Formula I Atom)} {A B : Formula I Atom}
      (h : NonAssocLNSProof sig
        (.single ⟨(TreeCtx.mkNode Γ (some (.leaf A))).toSkeleton, some B⟩)) :
      NonAssocLNSProof sig (.single ⟨Γ.toSkeleton, some (.bla B A)⟩)
  /-- Left left-residual rule. -/
  | blaL {c : TreeHole (Formula I Atom)} {Δ : TreeCtx (Formula I Atom)}
      {A B : Formula I Atom} {G : Option (Formula I Atom)}
      (h₁ : NonAssocLNSProof sig (.single ⟨Δ.toSkeleton, some A⟩))
      (h₂ : NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf B))).toSkeleton, G⟩)) :
      NonAssocLNSProof sig
        (.single ⟨(c.fill (TreeCtx.mkNode (some (.leaf (.bla B A))) Δ)).toSkeleton, G⟩)
  /-- First left additive conjunction rule. -/
  | withL1 {c : TreeHole (Formula I Atom)} {A B : Formula I Atom}
      {G : Option (Formula I Atom)}
      (h : NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf A))).toSkeleton, G⟩)) :
      NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf (.with A B)))).toSkeleton, G⟩)
  /-- Second left additive conjunction rule. -/
  | withL2 {c : TreeHole (Formula I Atom)} {A B : Formula I Atom}
      {G : Option (Formula I Atom)}
      (h : NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf B))).toSkeleton, G⟩)) :
      NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf (.with A B)))).toSkeleton, G⟩)
  /-- Right additive conjunction rule. -/
  | withR {Γ : TreeCtx (Formula I Atom)} {A B : Formula I Atom}
      (h₁ : NonAssocLNSProof sig (.single ⟨Γ.toSkeleton, some A⟩))
      (h₂ : NonAssocLNSProof sig (.single ⟨Γ.toSkeleton, some B⟩)) :
      NonAssocLNSProof sig (.single ⟨Γ.toSkeleton, some (.with A B)⟩)
  /-- Left additive disjunction rule. -/
  | oplusL {c : TreeHole (Formula I Atom)} {A B : Formula I Atom}
      {G : Option (Formula I Atom)}
      (h₁ : NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf A))).toSkeleton, G⟩))
      (h₂ : NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf B))).toSkeleton, G⟩)) :
      NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf (.oplus A B)))).toSkeleton, G⟩)
  /-- First right additive disjunction rule. -/
  | oplusR1 {Γ : TreeCtx (Formula I Atom)} {A B : Formula I Atom}
      (h : NonAssocLNSProof sig (.single ⟨Γ.toSkeleton, some A⟩)) :
      NonAssocLNSProof sig (.single ⟨Γ.toSkeleton, some (.oplus A B)⟩)
  /-- Second right additive disjunction rule. -/
  | oplusR2 {Γ : TreeCtx (Formula I Atom)} {A B : Formula I Atom}
      (h : NonAssocLNSProof sig (.single ⟨Γ.toSkeleton, some B⟩)) :
      NonAssocLNSProof sig (.single ⟨Γ.toSkeleton, some (.oplus A B)⟩)
  /-- Substructural contraction `C`. -/
  | contraction {c : TreeHole (Formula I Atom)} {Δ : TreeCtx (Formula I Atom)}
      {G : Option (Formula I Atom)}
      (hC : TreeCtx.AllHasFunctorialAxiom sig .C Δ)
      (h : NonAssocLNSProof sig (.single ⟨(c.fill (TreeCtx.mkNode Δ Δ)).toSkeleton, G⟩)) :
      NonAssocLNSProof sig (.single ⟨(c.fill Δ).toSkeleton, G⟩)
  /-- Substructural weakening `W`. -/
  | weakening {c : TreeHole (Formula I Atom)} {Δ : TreeCtx (Formula I Atom)}
      {G : Option (Formula I Atom)}
      (hW : TreeCtx.AllHasFunctorialAxiom sig .W Δ)
      (h : NonAssocLNSProof sig (.single ⟨(c.fill none).toSkeleton, G⟩)) :
      NonAssocLNSProof sig (.single ⟨(c.fill Δ).toSkeleton, G⟩)
  /-- Left exchange `E1`. -/
  | exchange1 {c : TreeHole (Formula I Atom)} {Δ₁ Δ₂ : TreeCtx (Formula I Atom)}
      {G : Option (Formula I Atom)}
      (hE : TreeCtx.AllHasFunctorialAxiom sig .E Δ₁)
      (h : NonAssocLNSProof sig (.single ⟨(c.fill (TreeCtx.mkNode Δ₂ Δ₁)).toSkeleton, G⟩)) :
      NonAssocLNSProof sig (.single ⟨(c.fill (TreeCtx.mkNode Δ₁ Δ₂)).toSkeleton, G⟩)
  /-- Right exchange `E2`. -/
  | exchange2 {c : TreeHole (Formula I Atom)} {Δ₁ Δ₂ : TreeCtx (Formula I Atom)}
      {G : Option (Formula I Atom)}
      (hE : TreeCtx.AllHasFunctorialAxiom sig .E Δ₂)
      (h : NonAssocLNSProof sig (.single ⟨(c.fill (TreeCtx.mkNode Δ₂ Δ₁)).toSkeleton, G⟩)) :
      NonAssocLNSProof sig (.single ⟨(c.fill (TreeCtx.mkNode Δ₁ Δ₂)).toSkeleton, G⟩)
  /-- Left-to-right associativity `A1`. -/
  | assoc1 {c : TreeHole (Formula I Atom)} {Δ₁ Δ₂ Δ₃ : TreeCtx (Formula I Atom)}
      {G : Option (Formula I Atom)}
      (hA1 : TreeCtx.AllHasFunctorialAxiom sig .A1 Δ₁)
      (h : NonAssocLNSProof sig
        (.single ⟨(c.fill (TreeCtx.mkNode (TreeCtx.mkNode Δ₁ Δ₂) Δ₃)).toSkeleton, G⟩)) :
      NonAssocLNSProof sig
        (.single ⟨(c.fill (TreeCtx.mkNode Δ₁ (TreeCtx.mkNode Δ₂ Δ₃))).toSkeleton, G⟩)
  /-- Right-to-left associativity `A2`. -/
  | assoc2 {c : TreeHole (Formula I Atom)} {Δ₁ Δ₂ Δ₃ : TreeCtx (Formula I Atom)}
      {G : Option (Formula I Atom)}
      (hA2 : TreeCtx.AllHasFunctorialAxiom sig .A2 Δ₃)
      (h : NonAssocLNSProof sig
        (.single ⟨(c.fill (TreeCtx.mkNode Δ₁ (TreeCtx.mkNode Δ₂ Δ₃))).toSkeleton, G⟩)) :
      NonAssocLNSProof sig
        (.single ⟨(c.fill (TreeCtx.mkNode (TreeCtx.mkNode Δ₁ Δ₂) Δ₃)).toSkeleton, G⟩)
  /-- Skeleton promotion opening `!ⁱ`: `Γ ⇒ !ⁱ F` from `Γ ⇒ · \\ⁱ Γ° ⇒ F` (`main.tex:694`). -/
  | bangR {Γ : TreeCtx (Formula I Atom)} {i : I} {F : Formula I Atom}
      (h : NonAssocLNSProof sig
        (.nest ⟨Γ.toSkeleton, none⟩ (.unfinished, i) (.single ⟨Γ.skeleton, some F⟩))) :
      NonAssocLNSProof sig (.single ⟨Γ.toSkeleton, some (.bang i F)⟩)
  /-- Synchronized modal `K` lifting `!ⁱ_k` for `j ∈ ↑(i)`:
  `Γ{!ʲ F} ⇒ G \\ⁱ Γ°{} ⇒ H` from `Γ{} ⇒ G \\ⁱ Γ°{F} ⇒ H` (`main.tex:693`). -/
  | bangK {S₁ S₂ S₁' S₂' : Skeleton I Atom} {i j : I} {F : Formula I Atom}
      {G H : Option (Formula I Atom)}
      (hj : j ∈ upset i) (hsync : SyncStep (SyncKStep j F) S₁ S₂ S₁' S₂')
      (h : NonAssocLNSProof sig (.nest ⟨S₁', G⟩ (.unfinished, i) (.single ⟨S₂', H⟩))) :
      NonAssocLNSProof sig (.nest ⟨S₁, G⟩ (.unfinished, i) (.single ⟨S₂, H⟩))
  /-- Synchronized persistence lifting `!ⁱ_4` for `j ∈ ↑⁴(i)`:
  `Γ{!ʲ F} ⇒ G \\ⁱ Γ°{} ⇒ H` from `Γ{} ⇒ G \\ⁱ Γ°{!ʲ F} ⇒ H` (`main.tex:704`). -/
  | bang4 {S₁ S₂ S₁' S₂' : Skeleton I Atom} {i j : I} {F : Formula I Atom}
      {G H : Option (Formula I Atom)}
      (hj : j ∈ sig.upsetFour i) (hsync : SyncStep (Sync4Step j F) S₁ S₂ S₁' S₂')
      (h : NonAssocLNSProof sig (.nest ⟨S₁', G⟩ (.unfinished, i) (.single ⟨S₂', H⟩))) :
      NonAssocLNSProof sig (.nest ⟨S₁, G⟩ (.unfinished, i) (.single ⟨S₂, H⟩))
  /-- Synchronized weakening in the left skeleton during an unfinished nesting (`W ∈ f(k)`),
  leaving the corresponding right hole empty so `r` prunes it (`main.tex:689, 704`). -/
  | weakLeft {S₁ S₂ S₁' S₂' : Skeleton I Atom} {i k : I} {F : Formula I Atom}
      {G H : Option (Formula I Atom)}
      (hW : FunctorialAxiom.W ∈ sig.axioms k) (hsync : SyncStep (SyncWeakStep k F) S₁ S₂ S₁' S₂')
      (h : NonAssocLNSProof sig (.nest ⟨S₁', G⟩ (.unfinished, i) (.single ⟨S₂', H⟩))) :
      NonAssocLNSProof sig (.nest ⟨S₁, G⟩ (.unfinished, i) (.single ⟨S₂, H⟩))
  /-- Skeleton release rule `r`: `ℰ \\ⁱ Γ° ⇒ H` from `Γ ⇒ H`, pruning remaining empty holes
  (`main.tex:689, 696`). -/
  | release {S₁ S₂ : Skeleton I Atom} {i : I} {G H : Option (Formula I Atom)}
      (hEmpty : S₁.AllEmpty) (hRhs : G = none ∨ H = none)
      (h : NonAssocLNSProof sig (.single ⟨S₂.prune.toSkeleton, H⟩)) :
      NonAssocLNSProof sig (.nest ⟨S₁, G⟩ (.unfinished, i) (.single ⟨S₂, H⟩))
  /-- Synchronized seriality rule `!ⁱ_d` for `D ∈ f(i)`:
  `Γ{!ⁱ F} ⇒ G` from `Γ{} ⇒ G \\ⁱ Γ°{F} ⇒ ·` (`main.tex:699`). -/
  | bangD {Γ : TreeCtx (Formula I Atom)} {S₁ S₂ : Skeleton I Atom}
      {i : I} {F : Formula I Atom} {G : Option (Formula I Atom)}
      (hD : FunctorialAxiom.D ∈ sig.axioms i)
      (hsync : SyncStep (SyncKStep i F) Γ.toSkeleton Γ.skeleton S₁ S₂)
      (h : NonAssocLNSProof sig (.nest ⟨S₁, G⟩ (.unfinished, i) (.single ⟨S₂, none⟩))) :
      NonAssocLNSProof sig (.single ⟨Γ.toSkeleton, G⟩)
  /-- Dereliction rule `!ⁱ_t` for `T ∈ f(i)`. -/
  | bangT {c : TreeHole (Formula I Atom)} {i : I} {F : Formula I Atom}
      {G : Option (Formula I Atom)}
      (hT : FunctorialAxiom.T ∈ sig.axioms i)
      (h : NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf F))).toSkeleton, G⟩)) :
      NonAssocLNSProof sig (.single ⟨(c.fill (some (.leaf (.bang i F)))).toSkeleton, G⟩)

/-- Bundled non-associative `LNS` judgement instantiating `Cslib.Logic.HasInferenceSystem`. -/
structure NonAssocLNSJudgement (I : Type u) [Preorder I] (Atom : Type v) where
  /-- The functorial signature. -/
  sig : FunctorialSignature I
  /-- The non-associative linear nested sequent. -/
  lns : NonAssocLNS I Atom

/-- `NonAssocLNSJudgement` instantiates `Cslib.Logic.HasInferenceSystem` via `NonAssocLNSProof`. -/
instance instHasInferenceSystemNonAssocLNS {I : Type u} [Preorder I] {Atom : Type v} :
    Cslib.Logic.HasInferenceSystem (NonAssocLNSJudgement I Atom) where
  derivation j := NonAssocLNSProof j.sig j.lns

/-! ## End-Active Characterization of Non-Associative `LNS_Σ` (Definition 3) -/

/-- Local rule schemas of `NonAssocLNSProof`. -/
inductive NonAssocLNSRuleSchema {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) :
    LNSRuleSchema (NonAssocSeq I Atom) (NestLabel I) → Prop where
  /-- Schema for `init`. -/
  | init (A : Formula I Atom) :
      NonAssocLNSRuleSchema sig ⟨[], .single ⟨TreeCtx.toSkeleton (some (.leaf A)), some A⟩⟩
  /-- Schema for `oneR`. -/
  | oneR :
      NonAssocLNSRuleSchema sig
        ⟨[], .single ⟨TreeCtx.toSkeleton none, some .one⟩⟩
  /-- Schema for `oneL`. -/
  | oneL (c : TreeHole (Formula I Atom)) (G : Option (Formula I Atom)) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(c.fill none).toSkeleton, G⟩],
         .single ⟨(c.fill (some (.leaf .one))).toSkeleton, G⟩⟩
  /-- Schema for `zeroL`. -/
  | zeroL (c : TreeHole (Formula I Atom)) (G : Option (Formula I Atom)) :
      NonAssocLNSRuleSchema sig
        ⟨[], .single ⟨(c.fill (some (.leaf .zero))).toSkeleton, G⟩⟩
  /-- Schema for `tensorL`. -/
  | tensorL (c : TreeHole (Formula I Atom)) (A B : Formula I Atom) (G : Option (Formula I Atom)) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(c.fill (some (.node (.leaf A) (.leaf B)))).toSkeleton, G⟩],
         .single ⟨(c.fill (some (.leaf (.tensor A B)))).toSkeleton, G⟩⟩
  /-- Schema for `tensorR`. -/
  | tensorR (Γ₁ Γ₂ : TreeCtx (Formula I Atom)) (A B : Formula I Atom) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨Γ₁.toSkeleton, some A⟩, .single ⟨Γ₂.toSkeleton, some B⟩],
         .single ⟨(TreeCtx.mkNode Γ₁ Γ₂).toSkeleton, some (.tensor A B)⟩⟩
  /-- Schema for `limpR`. -/
  | limpR (Γ : TreeCtx (Formula I Atom)) (A B : Formula I Atom) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(TreeCtx.mkNode (some (.leaf A)) Γ).toSkeleton, some B⟩],
         .single ⟨Γ.toSkeleton, some (.limp A B)⟩⟩
  /-- Schema for `limpL`. -/
  | limpL (c : TreeHole (Formula I Atom)) (Δ : TreeCtx (Formula I Atom))
      (A B : Formula I Atom) (G : Option (Formula I Atom)) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨Δ.toSkeleton, some A⟩, .single ⟨(c.fill (some (.leaf B))).toSkeleton, G⟩],
         .single ⟨(c.fill (TreeCtx.mkNode Δ (some (.leaf (.limp A B))))).toSkeleton, G⟩⟩
  /-- Schema for `blaR`. -/
  | blaR (Γ : TreeCtx (Formula I Atom)) (A B : Formula I Atom) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(TreeCtx.mkNode Γ (some (.leaf A))).toSkeleton, some B⟩],
         .single ⟨Γ.toSkeleton, some (.bla B A)⟩⟩
  /-- Schema for `blaL`. -/
  | blaL (c : TreeHole (Formula I Atom)) (Δ : TreeCtx (Formula I Atom))
      (A B : Formula I Atom) (G : Option (Formula I Atom)) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨Δ.toSkeleton, some A⟩, .single ⟨(c.fill (some (.leaf B))).toSkeleton, G⟩],
         .single ⟨(c.fill (TreeCtx.mkNode (some (.leaf (.bla B A))) Δ)).toSkeleton, G⟩⟩
  /-- Schema for `withL1`. -/
  | withL1 (c : TreeHole (Formula I Atom)) (A B : Formula I Atom) (G : Option (Formula I Atom)) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(c.fill (some (.leaf A))).toSkeleton, G⟩],
         .single ⟨(c.fill (some (.leaf (.with A B)))).toSkeleton, G⟩⟩
  /-- Schema for `withL2`. -/
  | withL2 (c : TreeHole (Formula I Atom)) (A B : Formula I Atom) (G : Option (Formula I Atom)) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(c.fill (some (.leaf B))).toSkeleton, G⟩],
         .single ⟨(c.fill (some (.leaf (.with A B)))).toSkeleton, G⟩⟩
  /-- Schema for `withR`. -/
  | withR (Γ : TreeCtx (Formula I Atom)) (A B : Formula I Atom) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨Γ.toSkeleton, some A⟩, .single ⟨Γ.toSkeleton, some B⟩],
         .single ⟨Γ.toSkeleton, some (.with A B)⟩⟩
  /-- Schema for `oplusL`. -/
  | oplusL (c : TreeHole (Formula I Atom)) (A B : Formula I Atom) (G : Option (Formula I Atom)) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(c.fill (some (.leaf A))).toSkeleton, G⟩,
          .single ⟨(c.fill (some (.leaf B))).toSkeleton, G⟩],
         .single ⟨(c.fill (some (.leaf (.oplus A B)))).toSkeleton, G⟩⟩
  /-- Schema for `oplusR1`. -/
  | oplusR1 (Γ : TreeCtx (Formula I Atom)) (A B : Formula I Atom) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨Γ.toSkeleton, some A⟩], .single ⟨Γ.toSkeleton, some (.oplus A B)⟩⟩
  /-- Schema for `oplusR2`. -/
  | oplusR2 (Γ : TreeCtx (Formula I Atom)) (A B : Formula I Atom) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨Γ.toSkeleton, some B⟩], .single ⟨Γ.toSkeleton, some (.oplus A B)⟩⟩
  /-- Schema for `contraction`. -/
  | contraction (c : TreeHole (Formula I Atom)) (Δ : TreeCtx (Formula I Atom))
      (G : Option (Formula I Atom)) (hC : TreeCtx.AllHasFunctorialAxiom sig .C Δ) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(c.fill (TreeCtx.mkNode Δ Δ)).toSkeleton, G⟩],
         .single ⟨(c.fill Δ).toSkeleton, G⟩⟩
  /-- Schema for `weakening`. -/
  | weakening (c : TreeHole (Formula I Atom)) (Δ : TreeCtx (Formula I Atom))
      (G : Option (Formula I Atom)) (hW : TreeCtx.AllHasFunctorialAxiom sig .W Δ) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(c.fill none).toSkeleton, G⟩], .single ⟨(c.fill Δ).toSkeleton, G⟩⟩
  /-- Schema for `exchange1`. -/
  | exchange1 (c : TreeHole (Formula I Atom)) (Δ₁ Δ₂ : TreeCtx (Formula I Atom))
      (G : Option (Formula I Atom)) (hE : TreeCtx.AllHasFunctorialAxiom sig .E Δ₁) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(c.fill (TreeCtx.mkNode Δ₂ Δ₁)).toSkeleton, G⟩],
         .single ⟨(c.fill (TreeCtx.mkNode Δ₁ Δ₂)).toSkeleton, G⟩⟩
  /-- Schema for `exchange2`. -/
  | exchange2 (c : TreeHole (Formula I Atom)) (Δ₁ Δ₂ : TreeCtx (Formula I Atom))
      (G : Option (Formula I Atom)) (hE : TreeCtx.AllHasFunctorialAxiom sig .E Δ₂) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(c.fill (TreeCtx.mkNode Δ₂ Δ₁)).toSkeleton, G⟩],
         .single ⟨(c.fill (TreeCtx.mkNode Δ₁ Δ₂)).toSkeleton, G⟩⟩
  /-- Schema for `assoc1`. -/
  | assoc1 (c : TreeHole (Formula I Atom)) (Δ₁ Δ₂ Δ₃ : TreeCtx (Formula I Atom))
      (G : Option (Formula I Atom)) (hA1 : TreeCtx.AllHasFunctorialAxiom sig .A1 Δ₁) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(c.fill (TreeCtx.mkNode (TreeCtx.mkNode Δ₁ Δ₂) Δ₃)).toSkeleton, G⟩],
         .single ⟨(c.fill (TreeCtx.mkNode Δ₁ (TreeCtx.mkNode Δ₂ Δ₃))).toSkeleton, G⟩⟩
  /-- Schema for `assoc2`. -/
  | assoc2 (c : TreeHole (Formula I Atom)) (Δ₁ Δ₂ Δ₃ : TreeCtx (Formula I Atom))
      (G : Option (Formula I Atom)) (hA2 : TreeCtx.AllHasFunctorialAxiom sig .A2 Δ₃) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(c.fill (TreeCtx.mkNode Δ₁ (TreeCtx.mkNode Δ₂ Δ₃))).toSkeleton, G⟩],
         .single ⟨(c.fill (TreeCtx.mkNode (TreeCtx.mkNode Δ₁ Δ₂) Δ₃)).toSkeleton, G⟩⟩
  /-- Schema for `bangR`. -/
  | bangR (Γ : TreeCtx (Formula I Atom)) (i : I) (F : Formula I Atom) :
      NonAssocLNSRuleSchema sig
        ⟨[.nest ⟨Γ.toSkeleton, none⟩ (.unfinished, i) (.single ⟨Γ.skeleton, some F⟩)],
         .single ⟨Γ.toSkeleton, some (.bang i F)⟩⟩
  /-- Schema for `bangK`. -/
  | bangK (S₁ S₂ S₁' S₂' : Skeleton I Atom) (i j : I) (F : Formula I Atom)
      (G H : Option (Formula I Atom)) (hj : j ∈ upset i)
      (hsync : SyncStep (SyncKStep j F) S₁ S₂ S₁' S₂') :
      NonAssocLNSRuleSchema sig
        ⟨[.nest ⟨S₁', G⟩ (.unfinished, i) (.single ⟨S₂', H⟩)],
         .nest ⟨S₁, G⟩ (.unfinished, i) (.single ⟨S₂, H⟩)⟩
  /-- Schema for `bang4`. -/
  | bang4 (S₁ S₂ S₁' S₂' : Skeleton I Atom) (i j : I) (F : Formula I Atom)
      (G H : Option (Formula I Atom)) (hj : j ∈ sig.upsetFour i)
      (hsync : SyncStep (Sync4Step j F) S₁ S₂ S₁' S₂') :
      NonAssocLNSRuleSchema sig
        ⟨[.nest ⟨S₁', G⟩ (.unfinished, i) (.single ⟨S₂', H⟩)],
         .nest ⟨S₁, G⟩ (.unfinished, i) (.single ⟨S₂, H⟩)⟩
  /-- Schema for `weakLeft`. -/
  | weakLeft (S₁ S₂ S₁' S₂' : Skeleton I Atom) (i k : I) (F : Formula I Atom)
      (G H : Option (Formula I Atom)) (hW : FunctorialAxiom.W ∈ sig.axioms k)
      (hsync : SyncStep (SyncWeakStep k F) S₁ S₂ S₁' S₂') :
      NonAssocLNSRuleSchema sig
        ⟨[.nest ⟨S₁', G⟩ (.unfinished, i) (.single ⟨S₂', H⟩)],
         .nest ⟨S₁, G⟩ (.unfinished, i) (.single ⟨S₂, H⟩)⟩
  /-- Schema for `release`. -/
  | release (S₁ S₂ : Skeleton I Atom) (i : I) (G H : Option (Formula I Atom))
      (hEmpty : S₁.AllEmpty) (hRhs : G = none ∨ H = none) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨S₂.prune.toSkeleton, H⟩],
         .nest ⟨S₁, G⟩ (.unfinished, i) (.single ⟨S₂, H⟩)⟩
  /-- Schema for `bangD`. -/
  | bangD (Γ : TreeCtx (Formula I Atom)) (S₁ S₂ : Skeleton I Atom) (i : I)
      (F : Formula I Atom) (G : Option (Formula I Atom))
      (hD : FunctorialAxiom.D ∈ sig.axioms i)
      (hsync : SyncStep (SyncKStep i F) Γ.toSkeleton Γ.skeleton S₁ S₂) :
      NonAssocLNSRuleSchema sig
        ⟨[.nest ⟨S₁, G⟩ (.unfinished, i) (.single ⟨S₂, none⟩)],
         .single ⟨Γ.toSkeleton, G⟩⟩
  /-- Schema for `bangT`. -/
  | bangT (c : TreeHole (Formula I Atom)) (i : I) (F : Formula I Atom)
      (G : Option (Formula I Atom)) (hT : FunctorialAxiom.T ∈ sig.axioms i) :
      NonAssocLNSRuleSchema sig
        ⟨[.single ⟨(c.fill (some (.leaf F))).toSkeleton, G⟩],
         .single ⟨(c.fill (some (.leaf (.bang i F)))).toSkeleton, G⟩⟩

/-- Every rule schema in `NonAssocLNSRuleSchema sig` is end-active (Definition 3,
`def:end-active`, `main.tex:614-620`) whenever `rightSuffix = none`. -/
theorem nonAssocLNSRuleSchemas_endActive_bound {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I}
    {s : LNSRuleSchema (NonAssocSeq I Atom) (NestLabel I)} (hs : NonAssocLNSRuleSchema sig s)
    (lp : Option (NonAssocLNS I Atom × NestLabel I)) :
    (LNSRuleApp.mk s lp none).IsEndActive := by
  rw [LNSRuleApp.isEndActive_iff]
  cases hs <;> refine ⟨rfl, ?_, ?_⟩ <;> simp

/-- Every `NonAssocLNSProof sig G` derivation is end-active (Definition 3, `def:end-active`). -/
theorem nonAssocLNS_is_endActive {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {G : NonAssocLNS I Atom}
    (h : NonAssocLNSProof sig G) :
    EndActiveDerivable {s | NonAssocLNSRuleSchema sig s} G := by
  induction h with
  | init A =>
    exact EndActiveDerivable.of_schema0 (NonAssocLNSRuleSchema.init (sig := sig) A)
      (nonAssocLNSRuleSchemas_endActive_bound (NonAssocLNSRuleSchema.init (sig := sig) A) none)
  | oneR =>
    exact EndActiveDerivable.of_schema0 (NonAssocLNSRuleSchema.oneR (sig := sig))
      (nonAssocLNSRuleSchemas_endActive_bound (NonAssocLNSRuleSchema.oneR (sig := sig)) none)
  | oneL _ ih =>
    exact EndActiveDerivable.of_schema1 (NonAssocLNSRuleSchema.oneL (sig := sig) _ _)
      (nonAssocLNSRuleSchemas_endActive_bound (NonAssocLNSRuleSchema.oneL (sig := sig) _ _) none) ih
  | zeroL c G =>
    exact EndActiveDerivable.of_schema0 (NonAssocLNSRuleSchema.zeroL (sig := sig) c G)
      (nonAssocLNSRuleSchemas_endActive_bound (NonAssocLNSRuleSchema.zeroL (sig := sig) c G) none)
  | tensorL _ ih =>
    exact EndActiveDerivable.of_schema1 (NonAssocLNSRuleSchema.tensorL (sig := sig) _ _ _ _)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.tensorL (sig := sig) _ _ _ _) none) ih
  | tensorR _ _ ih₁ ih₂ =>
    exact EndActiveDerivable.of_schema2 (NonAssocLNSRuleSchema.tensorR (sig := sig) _ _ _ _)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.tensorR (sig := sig) _ _ _ _) none) ih₁ ih₂
  | limpR _ ih =>
    exact EndActiveDerivable.of_schema1 (NonAssocLNSRuleSchema.limpR (sig := sig) _ _ _)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.limpR (sig := sig) _ _ _) none) ih
  | limpL _ _ ih₁ ih₂ =>
    exact EndActiveDerivable.of_schema2 (NonAssocLNSRuleSchema.limpL (sig := sig) _ _ _ _ _)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.limpL (sig := sig) _ _ _ _ _) none) ih₁ ih₂
  | blaR _ ih =>
    exact EndActiveDerivable.of_schema1 (NonAssocLNSRuleSchema.blaR (sig := sig) _ _ _)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.blaR (sig := sig) _ _ _) none) ih
  | blaL _ _ ih₁ ih₂ =>
    exact EndActiveDerivable.of_schema2 (NonAssocLNSRuleSchema.blaL (sig := sig) _ _ _ _ _)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.blaL (sig := sig) _ _ _ _ _) none) ih₁ ih₂
  | withL1 _ ih =>
    exact EndActiveDerivable.of_schema1 (NonAssocLNSRuleSchema.withL1 (sig := sig) _ _ _ _)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.withL1 (sig := sig) _ _ _ _) none) ih
  | withL2 _ ih =>
    exact EndActiveDerivable.of_schema1 (NonAssocLNSRuleSchema.withL2 (sig := sig) _ _ _ _)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.withL2 (sig := sig) _ _ _ _) none) ih
  | withR _ _ ih₁ ih₂ =>
    exact EndActiveDerivable.of_schema2 (NonAssocLNSRuleSchema.withR (sig := sig) _ _ _)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.withR (sig := sig) _ _ _) none) ih₁ ih₂
  | oplusL _ _ ih₁ ih₂ =>
    exact EndActiveDerivable.of_schema2 (NonAssocLNSRuleSchema.oplusL (sig := sig) _ _ _ _)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.oplusL (sig := sig) _ _ _ _) none) ih₁ ih₂
  | oplusR1 _ ih =>
    exact EndActiveDerivable.of_schema1 (NonAssocLNSRuleSchema.oplusR1 (sig := sig) _ _ _)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.oplusR1 (sig := sig) _ _ _) none) ih
  | oplusR2 _ ih =>
    exact EndActiveDerivable.of_schema1 (NonAssocLNSRuleSchema.oplusR2 (sig := sig) _ _ _)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.oplusR2 (sig := sig) _ _ _) none) ih
  | contraction hC _ ih =>
    exact EndActiveDerivable.of_schema1 (.contraction _ _ _ hC)
      (nonAssocLNSRuleSchemas_endActive_bound (.contraction _ _ _ hC) none) ih
  | weakening hW _ ih =>
    exact EndActiveDerivable.of_schema1 (.weakening _ _ _ hW)
      (nonAssocLNSRuleSchemas_endActive_bound (.weakening _ _ _ hW) none) ih
  | exchange1 hE _ ih =>
    exact EndActiveDerivable.of_schema1 (.exchange1 _ _ _ _ hE)
      (nonAssocLNSRuleSchemas_endActive_bound (.exchange1 _ _ _ _ hE) none) ih
  | exchange2 hE _ ih =>
    exact EndActiveDerivable.of_schema1 (.exchange2 _ _ _ _ hE)
      (nonAssocLNSRuleSchemas_endActive_bound (.exchange2 _ _ _ _ hE) none) ih
  | assoc1 hA1 _ ih =>
    exact EndActiveDerivable.of_schema1 (.assoc1 _ _ _ _ _ hA1)
      (nonAssocLNSRuleSchemas_endActive_bound (.assoc1 _ _ _ _ _ hA1) none) ih
  | assoc2 hA2 _ ih =>
    exact EndActiveDerivable.of_schema1 (.assoc2 _ _ _ _ _ hA2)
      (nonAssocLNSRuleSchemas_endActive_bound (.assoc2 _ _ _ _ _ hA2) none) ih
  | bangR _ ih =>
    exact EndActiveDerivable.of_schema1 (NonAssocLNSRuleSchema.bangR (sig := sig) _ _ _)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.bangR (sig := sig) _ _ _) none) ih
  | bangK hj hsync _ ih =>
    exact EndActiveDerivable.of_schema1
      (NonAssocLNSRuleSchema.bangK (sig := sig) _ _ _ _ _ _ _ _ _ hj hsync)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.bangK (sig := sig) _ _ _ _ _ _ _ _ _ hj hsync) none) ih
  | bang4 hj hsync _ ih =>
    exact EndActiveDerivable.of_schema1 (.bang4 _ _ _ _ _ _ _ _ _ hj hsync)
      (nonAssocLNSRuleSchemas_endActive_bound (.bang4 _ _ _ _ _ _ _ _ _ hj hsync) none) ih
  | weakLeft hW hsync _ ih =>
    exact EndActiveDerivable.of_schema1 (.weakLeft _ _ _ _ _ _ _ _ _ hW hsync)
      (nonAssocLNSRuleSchemas_endActive_bound (.weakLeft _ _ _ _ _ _ _ _ _ hW hsync) none) ih
  | release hEmpty hRhs _ ih =>
    exact EndActiveDerivable.of_schema1
      (NonAssocLNSRuleSchema.release (sig := sig) _ _ _ _ _ hEmpty hRhs)
      (nonAssocLNSRuleSchemas_endActive_bound
        (NonAssocLNSRuleSchema.release (sig := sig) _ _ _ _ _ hEmpty hRhs) none) ih
  | bangD hD hsync _ ih =>
    exact EndActiveDerivable.of_schema1 (.bangD _ _ _ _ _ _ hD hsync)
      (nonAssocLNSRuleSchemas_endActive_bound (.bangD _ _ _ _ _ _ hD hsync) none) ih
  | bangT hT _ ih =>
    exact EndActiveDerivable.of_schema1 (.bangT _ _ _ _ hT)
      (nonAssocLNSRuleSchemas_endActive_bound (.bangT _ _ _ _ hT) none) ih

/-! ## Skeleton Lifting Reachability and Example 2 (`main.tex:703-715`) -/

/-- One synchronized skeleton lifting step (`!ⁱ_k`, `!ⁱ_4`, or left weakening `W`) across an
unfinished nesting `\\ⁱ`. -/
inductive SkeletonLiftStep {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (i : I) :
    Skeleton I Atom → Skeleton I Atom → Skeleton I Atom → Skeleton I Atom → Prop where
  /-- Apply `!ⁱ_k` for `j ∈ ↑(i)`. -/
  | stepK {S₁ S₂ S₁' S₂' : Skeleton I Atom} {j : I} {F : Formula I Atom}
      (hj : j ∈ upset i) (hsync : SyncStep (SyncKStep j F) S₁ S₂ S₁' S₂') :
      SkeletonLiftStep sig i S₁ S₂ S₁' S₂'
  /-- Apply `!ⁱ_4` for `j ∈ ↑⁴(i)`. -/
  | step4 {S₁ S₂ S₁' S₂' : Skeleton I Atom} {j : I} {F : Formula I Atom}
      (hj : j ∈ sig.upsetFour i) (hsync : SyncStep (Sync4Step j F) S₁ S₂ S₁' S₂') :
      SkeletonLiftStep sig i S₁ S₂ S₁' S₂'
  /-- Apply left-skeleton weakening for `W ∈ f(k)`. -/
  | stepW {S₁ S₂ S₁' S₂' : Skeleton I Atom} {k : I} {F : Formula I Atom}
      (hW : FunctorialAxiom.W ∈ sig.axioms k) (hsync : SyncStep (SyncWeakStep k F) S₁ S₂ S₁' S₂') :
      SkeletonLiftStep sig i S₁ S₂ S₁' S₂'

/-- Zero or more synchronized skeleton lifting steps. -/
inductive SkeletonLiftStar {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (i : I) :
    Skeleton I Atom → Skeleton I Atom → Skeleton I Atom → Skeleton I Atom → Prop where
  /-- Zero steps. -/
  | refl (S₁ S₂ : Skeleton I Atom) : SkeletonLiftStar sig i S₁ S₂ S₁ S₂
  /-- One lifting step followed by remaining steps. -/
  | step {S₁ S₂ S₁' S₂' T₁ T₂ : Skeleton I Atom}
      (h1 : SkeletonLiftStep sig i S₁ S₂ S₁' S₂')
      (hrest : SkeletonLiftStar sig i S₁' S₂' T₁ T₂) :
      SkeletonLiftStar sig i S₁ S₂ T₁ T₂

/-- A context `Δ` is a reachable promotion configuration `Γ^{≤ i}` if starting from
`(Γ.toSkeleton, Γ.skeleton)` one can reach `(S₁, S₂)` via `!ⁱ_k`/`!ⁱ_4`/`W` steps such that `S₁`
is empty (`ℰ`) and `S₂.prune = Δ` (`main.tex:693-715`). -/
def NonAssocPromotionConfig {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (i : I) (Γ Δ : TreeCtx (Formula I Atom)) : Prop :=
  ∃ S₁ S₂ : Skeleton I Atom,
    SkeletonLiftStar sig i Γ.toSkeleton Γ.skeleton S₁ S₂ ∧ S₁.AllEmpty ∧ S₂.prune = Δ

/-- Any reachable skeleton lifting trace induces a valid derivation step in `NonAssocLNSProof`. -/
theorem nonAssocLNS_of_skeletonLiftStar {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I} {S₁ S₂ T₁ T₂ : Skeleton I Atom}
    {G H : Option (Formula I Atom)}
    (hstar : SkeletonLiftStar sig i S₁ S₂ T₁ T₂)
    (h : NonAssocLNSProof sig (.nest ⟨T₁, G⟩ (.unfinished, i) (.single ⟨T₂, H⟩))) :
    NonAssocLNSProof sig (.nest ⟨S₁, G⟩ (.unfinished, i) (.single ⟨S₂, H⟩)) := by
  induction hstar with
  | refl _ _ => exact h
  | step h1 _ ih =>
    cases h1 with
    | stepK hj hsync => exact NonAssocLNSProof.bangK hj hsync (ih h)
    | step4 hj hsync => exact NonAssocLNSProof.bang4 hj hsync (ih h)
    | stepW hW hsync => exact NonAssocLNSProof.weakLeft hW hsync (ih h)

/-- Any reachable promotion configuration `Δ` of `Γ^{≤ i}` yields a derived promotion rule
`Δ ⇒ F ⊢ Γ ⇒ !ⁱ F` in `NonAssocLNSProof` (`main.tex:693-715`). -/
theorem nonAssocLNS_of_promotionConfig {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I} {Γ Δ : TreeCtx (Formula I Atom)} {F : Formula I Atom}
    (hcfg : NonAssocPromotionConfig sig i Γ Δ)
    (h : NonAssocLNSProof sig (.single ⟨Δ.toSkeleton, some F⟩)) :
    NonAssocLNSProof sig (.single ⟨Γ.toSkeleton, some (.bang i F)⟩) := by
  rcases hcfg with ⟨S₁, S₂, hstar, hEmpty, hPrune⟩
  apply NonAssocLNSProof.bangR
  apply nonAssocLNS_of_skeletonLiftStar hstar
  apply NonAssocLNSProof.release hEmpty (Or.inl rfl)
  rw [hPrune]
  exact h

/-- Example 2 (`main.tex:703-709`, left diagram): for `Γ = (!ⁱ A, (!ʲ B, !ᵏ C))` with `i ≤ j`,
`j ∈ ↑⁴(i)`, and `W ∈ f(k)`, the tree `(A, !ʲ B)` is a reachable configuration of `Γ^{≤ i}`. -/
theorem example2_config_keep_bang {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i j k : I}
    (hj4 : j ∈ sig.upsetFour i) (hwk : FunctorialAxiom.W ∈ sig.axioms k)
    (A B C : Formula I Atom) :
    NonAssocPromotionConfig sig i (example1Ctx i j k A B C)
      (some (.node (.leaf A) (.leaf (.bang j B)))) := by
  refine ⟨some (.node (.leaf none) (.node (.leaf none) (.leaf none))),
    some (.node (.leaf (some A)) (.node (.leaf (some (.bang j B))) (.leaf none))), ?_, ?_, ?_⟩
  · simp only [example1Ctx_toSkeleton, example1Ctx_skeleton]
    refine .step (.stepK (self_mem_upset i) (.some (.left (.leaf ⟨rfl, rfl, rfl, rfl⟩)))) ?_
    refine .step (.step4 hj4 (.some (.right (.left (.leaf ⟨rfl, rfl, rfl, rfl⟩))))) ?_
    refine .step (.stepW hwk (.some (.right (.right (.leaf ⟨rfl, rfl, rfl, rfl⟩))))) ?_
    exact .refl _ _
  · simp only [Skeleton.allEmpty_some, NonEmptyTree.allLeaves_node_iff, NonEmptyTree.allLeaves_leaf,
      and_self]
  · simp

/-- Example 2 (`main.tex:703-713`, right diagram): under the same hypotheses, `(A, B)` is also a
reachable configuration of `Γ^{≤ i}`. -/
theorem example2_config_strip_bang {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i j k : I}
    (hij : i ≤ j) (hwk : FunctorialAxiom.W ∈ sig.axioms k)
    (A B C : Formula I Atom) :
    NonAssocPromotionConfig sig i (example1Ctx i j k A B C)
      (some (.node (.leaf A) (.leaf B))) := by
  refine ⟨some (.node (.leaf none) (.node (.leaf none) (.leaf none))),
    some (.node (.leaf (some A)) (.node (.leaf (some B)) (.leaf none))), ?_, ?_, ?_⟩
  · simp only [example1Ctx_toSkeleton, example1Ctx_skeleton]
    refine .step (.stepK (self_mem_upset i) (.some (.left (.leaf ⟨rfl, rfl, rfl, rfl⟩)))) ?_
    refine .step (.stepK (mem_upset_iff.mpr hij)
      (.some (.right (.left (.leaf ⟨rfl, rfl, rfl, rfl⟩))))) ?_
    refine .step (.stepW hwk (.some (.right (.right (.leaf ⟨rfl, rfl, rfl, rfl⟩))))) ?_
    exact .refl _ _
  · simp only [Skeleton.allEmpty_some, NonEmptyTree.allLeaves_node_iff, NonEmptyTree.allLeaves_leaf,
      and_self]
  · simp

private def Ex2LeafState {I : Type u} {Atom : Type v}
    (a₁ a₂ b₁ b₂ c₁ c₂ : Option (Formula I Atom))
    (i j k : I) (A B C : Formula I Atom) : Prop :=
  ((a₁ = some (.bang i A) ∧ a₂ = none) ∨ (a₁ = none ∧ a₂ = some A)) ∧
  ((b₁ = some (.bang j B) ∧ b₂ = none) ∨ (b₁ = none ∧ b₂ = some (.bang j B)) ∨
    (b₁ = none ∧ b₂ = some B)) ∧
  ((c₁ = some (.bang k C) ∧ c₂ = none) ∨ (c₁ = none ∧ c₂ = none))

private lemma ex2_step_pres {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i j k : I}
    (hn4i : FunctorialAxiom.Four ∉ sig.axioms i)
    (hnwi : FunctorialAxiom.W ∉ sig.axioms i)
    (hnwj : FunctorialAxiom.W ∉ sig.axioms j)
    (hnik : ¬(i ≤ k)) (A B C : Formula I Atom)
    {a₁ a₂ b₁ b₂ c₁ c₂ : Option (Formula I Atom)}
    {T₁ T₂ : Skeleton I Atom}
    (hinv : Ex2LeafState a₁ a₂ b₁ b₂ c₁ c₂ i j k A B C)
    (hstep : SkeletonLiftStep sig i
      (some (.node (.leaf a₁) (.node (.leaf b₁) (.leaf c₁))))
      (some (.node (.leaf a₂) (.node (.leaf b₂) (.leaf c₂))))
      T₁ T₂) :
    ∃ a₁' a₂' b₁' b₂' c₁' c₂',
      T₁ = some (.node (.leaf a₁') (.node (.leaf b₁') (.leaf c₁'))) ∧
      T₂ = some (.node (.leaf a₂') (.node (.leaf b₂') (.leaf c₂'))) ∧
      Ex2LeafState a₁' a₂' b₁' b₂' c₁' c₂' i j k A B C := by
  rcases hinv with ⟨hA, hB, hC⟩
  cases hstep with
  | @stepK m F hm hsync =>
    cases hsync with
    | some ht =>
      cases ht with
      | left hl =>
        cases hl with
        | leaf h =>
          rcases (syncKStep_iff.mp h) with ⟨ha₁, _, rfl, rfl⟩
          rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
          · injection ha₁ with hEq; injection hEq with _ hAF; subst hAF
            exact ⟨none, some A, b₁, b₂, c₁, c₂, rfl, rfl, Or.inr ⟨rfl, rfl⟩, hB, hC⟩
          · cases ha₁
      | right hr =>
        cases hr with
        | left hl =>
          cases hl with
          | leaf h =>
            rcases (syncKStep_iff.mp h) with ⟨hb₁, _, rfl, rfl⟩
            rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · injection hb₁ with hEq; injection hEq with _ hBF; subst hBF
              exact ⟨a₁, a₂, none, some B, c₁, c₂, rfl, rfl, hA, Or.inr (Or.inr ⟨rfl, rfl⟩), hC⟩
            · cases hb₁
            · cases hb₁
        | right hr' =>
          cases hr' with
          | leaf h =>
            rcases (syncKStep_iff.mp h) with ⟨hc₁, _, _, _⟩
            rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
            · injection hc₁ with hEq; injection hEq with hkm _
              exact False.elim (hnik (hkm ▸ mem_upset_iff.mp hm))
            · cases hc₁
  | @step4 m F hm hsync =>
    cases hsync with
    | some ht =>
      cases ht with
      | left hl =>
        cases hl with
        | leaf h =>
          rcases (sync4Step_iff.mp h) with ⟨ha₁, _, _, _⟩
          rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
          · injection ha₁ with hEq; injection hEq with him _
            exact False.elim (hn4i (him ▸ (FunctorialSignature.mem_upsetFour_iff.mp hm).2))
          · cases ha₁
      | right hr =>
        cases hr with
        | left hl =>
          cases hl with
          | leaf h =>
            rcases (sync4Step_iff.mp h) with ⟨hb₁, _, rfl, rfl⟩
            rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · injection hb₁ with hEq; injection hEq with hjm hBF; subst hjm; subst hBF
              exact ⟨a₁, a₂, none, some (.bang j B), c₁, c₂, rfl, rfl,
                hA, Or.inr (Or.inl ⟨rfl, rfl⟩), hC⟩
            · cases hb₁
            · cases hb₁
        | right hr' =>
          cases hr' with
          | leaf h =>
            rcases (sync4Step_iff.mp h) with ⟨hc₁, _, _, _⟩
            rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
            · injection hc₁ with hEq; injection hEq with hkm _
              exact False.elim (hnik (hkm ▸ (FunctorialSignature.mem_upsetFour_iff.mp hm).1))
            · cases hc₁
  | @stepW m F hWm hsync =>
    cases hsync with
    | some ht =>
      cases ht with
      | left hl =>
        cases hl with
        | leaf h =>
          rcases (syncWeakStep_iff.mp h) with ⟨ha₁, _, _, _⟩
          rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
          · injection ha₁ with hEq; injection hEq with him _
            exact False.elim (hnwi (him ▸ hWm))
          · cases ha₁
      | right hr =>
        cases hr with
        | left hl =>
          cases hl with
          | leaf h =>
            rcases (syncWeakStep_iff.mp h) with ⟨hb₁, _, _, _⟩
            rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · injection hb₁ with hEq; injection hEq with hjm _
              exact False.elim (hnwj (hjm ▸ hWm))
            · cases hb₁
            · cases hb₁
        | right hr' =>
          cases hr' with
          | leaf h =>
            rcases (syncWeakStep_iff.mp h) with ⟨hc₁, _, rfl, rfl⟩
            rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
            · exact ⟨a₁, a₂, b₁, b₂, none, none, rfl, rfl, hA, hB, Or.inr ⟨rfl, rfl⟩⟩
            · cases hc₁

private lemma ex2_star_pres {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i j k : I}
    (hn4i : FunctorialAxiom.Four ∉ sig.axioms i)
    (hnwi : FunctorialAxiom.W ∉ sig.axioms i)
    (hnwj : FunctorialAxiom.W ∉ sig.axioms j)
    (hnik : ¬(i ≤ k)) (A B C : Formula I Atom)
    {S₁ S₂ T₁ T₂ : Skeleton I Atom}
    (hstar : SkeletonLiftStar sig i S₁ S₂ T₁ T₂) :
    ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : Option (Formula I Atom)},
      S₁ = some (.node (.leaf a₁) (.node (.leaf b₁) (.leaf c₁))) →
      S₂ = some (.node (.leaf a₂) (.node (.leaf b₂) (.leaf c₂))) →
      Ex2LeafState a₁ a₂ b₁ b₂ c₁ c₂ i j k A B C →
      ∃ a₁' a₂' b₁' b₂' c₁' c₂',
        T₁ = some (.node (.leaf a₁') (.node (.leaf b₁') (.leaf c₁'))) ∧
        T₂ = some (.node (.leaf a₂') (.node (.leaf b₂') (.leaf c₂'))) ∧
        Ex2LeafState a₁' a₂' b₁' b₂' c₁' c₂' i j k A B C := by
  induction hstar with
  | refl _ _ =>
    intro a₁ a₂ b₁ b₂ c₁ c₂ h1 h2 hinv
    exact ⟨a₁, a₂, b₁, b₂, c₁, c₂, h1, h2, hinv⟩
  | step h1 _ ih =>
    intro a₁ a₂ b₁ b₂ c₁ c₂ hs1 hs2 hinv
    subst hs1; subst hs2
    rcases ex2_step_pres hn4i hnwi hnwj hnik A B C hinv h1 with
      ⟨a₁', a₂', b₁', b₂', c₁', c₂', ht1, ht2, hinv'⟩
    exact ih ht1 ht2 hinv'

/-- Example 2 complete classification (`main.tex:703-715`): when `j ∈ ↑⁴(i)`, `4 ∉ f(i)`,
`¬(i ≤ k)`, `W ∈ f(k)`, and `W ∉ f(i), f(j)`, the reachable configurations of `Γ^{≤ i}` are
*precisely* the two diagrams `(A, !ʲ B)` and `(A, B)` depicted in Example 2. -/
theorem example2_complete_classification {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i j k : I}
    (hj4 : j ∈ sig.upsetFour i) (hn4i : FunctorialAxiom.Four ∉ sig.axioms i)
    (hnik : ¬(i ≤ k)) (hwk : FunctorialAxiom.W ∈ sig.axioms k)
    (hnwi : FunctorialAxiom.W ∉ sig.axioms i) (hnwj : FunctorialAxiom.W ∉ sig.axioms j)
    (A B C : Formula I Atom) (Δ : TreeCtx (Formula I Atom)) :
    NonAssocPromotionConfig sig i (example1Ctx i j k A B C) Δ ↔
      Δ = some (.node (.leaf A) (.leaf (.bang j B))) ∨
      Δ = some (.node (.leaf A) (.leaf B)) := by
  constructor
  · rintro ⟨T₁, T₂, hstar, hEmpty, rfl⟩
    have hinit : Ex2LeafState
        (some (.bang i A)) none (some (.bang j B)) none (some (.bang k C)) none i j k A B C :=
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hS1 : (example1Ctx i j k A B C).toSkeleton =
        some (.node (.leaf (some (.bang i A)))
          (.node (.leaf (some (.bang j B))) (.leaf (some (.bang k C))))) :=
      example1Ctx_toSkeleton i j k A B C
    have hS2 : (example1Ctx i j k A B C).skeleton =
        some (.node (.leaf none) (.node (.leaf none) (.leaf none))) :=
      example1Ctx_skeleton i j k A B C
    rcases ex2_star_pres hn4i hnwi hnwj hnik A B C hstar hS1 hS2 hinit with
      ⟨a₁, a₂, b₁, b₂, c₁, c₂, rfl, rfl, hA, hB, hC⟩
    simp only [Skeleton.allEmpty_some, NonEmptyTree.allLeaves_node_iff, NonEmptyTree.allLeaves_leaf]
      at hEmpty
    rcases hEmpty with ⟨rfl, rfl, rfl⟩
    rcases hA with ⟨habs, _⟩ | ⟨_, rfl⟩
    · cases habs
    rcases hC with ⟨habs, _⟩ | ⟨_, rfl⟩
    · cases habs
    rcases hB with ⟨habs, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · cases habs
    · left; simp
    · right; simp
  · rintro (rfl | rfl)
    · exact example2_config_keep_bang sig hj4 hwk A B C
    · exact example2_config_strip_bang sig
        (FunctorialSignature.mem_upsetFour_iff.mp hj4).1 hwk A B C

/-- Joint non-vacuity witness for Example 2 on `ThreeIdx`: all hypotheses of
`example2_complete_classification` hold simultaneously on a concrete functorial signature. -/
theorem example2_nonvacuity :
    ∃ sig : FunctorialSignature ThreeIdx,
      ThreeIdx.j ∈ sig.upsetFour ThreeIdx.i ∧
      FunctorialAxiom.Four ∉ sig.axioms ThreeIdx.i ∧
      ¬(ThreeIdx.i ≤ ThreeIdx.k) ∧
      FunctorialAxiom.W ∈ sig.axioms ThreeIdx.k ∧
      FunctorialAxiom.W ∉ sig.axioms ThreeIdx.i ∧
      FunctorialAxiom.W ∉ sig.axioms ThreeIdx.j := by
  let sig : FunctorialSignature ThreeIdx :=
    { axioms := fun x ↦ match x with
        | .i => {.K}
        | .j => {.K, .Four}
        | .k => {.K, .W}
      upward_closed := by
        intro a b hab x hx
        rcases hab with rfl | ⟨rfl, rfl⟩
        · exact hx
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
          exact Or.inl hx
      has_K := by intro x; cases x <;> simp }
  refine ⟨sig, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FunctorialSignature.mem_upsetFour_iff]
    exact ⟨Or.inr ⟨rfl, rfl⟩, by simp [sig]⟩
  · simp [sig]
  · rintro (h | ⟨_, h⟩) <;> cases h
  · simp [sig]
  · simp [sig]
  · simp [sig]

/-! ## Modal, Substructural, and Preorder Axioms in Non-Associative `LNS_Σ` -/

/-- Modal axiom `K`: `!ⁱ(F ⊸ G) ⊸ !ⁱ F ⊸ !ⁱ G` in non-associative `LNS_Σ` (`main.tex:497`). -/
theorem nonAssocLNS_axiom_K {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (i : I) (F G : Formula I Atom) :
    NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton none,
      some (.limp (.bang i (.limp F G)) (.limp (.bang i F) (.bang i G)))⟩) := by
  apply NonAssocLNSProof.limpR
  rw [TreeCtx.mkNode_none_right]
  apply NonAssocLNSProof.limpR
  rw [TreeCtx.mkNode_some_some]
  have hcfg : NonAssocPromotionConfig sig i
      (some (.node (.leaf (.bang i F)) (.leaf (.bang i (.limp F G)))))
      (some (.node (.leaf F) (.leaf (.limp F G)))) := by
    refine ⟨some (.node (.leaf none) (.leaf none)),
      some (.node (.leaf (some F)) (.leaf (some (.limp F G)))), ?_, ?_, ?_⟩
    · simp only [TreeCtx.toSkeleton_some, TreeCtx.skeleton_some, NonEmptyTree.map_node,
        NonEmptyTree.map_leaf]
      refine .step (.stepK (self_mem_upset i) (.some (.left (.leaf ⟨rfl, rfl, rfl, rfl⟩)))) ?_
      refine .step (.stepK (self_mem_upset i) (.some (.right (.leaf ⟨rfl, rfl, rfl, rfl⟩)))) ?_
      exact .refl _ _
    · simp only [Skeleton.allEmpty_some, NonEmptyTree.allLeaves_node_iff,
        NonEmptyTree.allLeaves_leaf, and_self]
    · simp
  apply nonAssocLNS_of_promotionConfig hcfg
  have h1 : NonAssocLNSProof sig
      (.single ⟨(TreeHole.top.fill
        (TreeCtx.mkNode (some (.leaf F)) (some (.leaf (.limp F G))))).toSkeleton, some G⟩) :=
    NonAssocLNSProof.limpL (NonAssocLNSProof.init F)
      (by simpa only [TreeHole.fill_top] using NonAssocLNSProof.init G)
  simpa only [TreeHole.fill_top, TreeCtx.mkNode_some_some] using h1

/-- Modal axiom `T`: `!ⁱ F ⊸ F` when `T ∈ f(i)` (`main.tex:499`). -/
theorem nonAssocLNS_axiom_T {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hT : FunctorialAxiom.T ∈ sig.axioms i)
    (F : Formula I Atom) :
    NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton none,
      some (.limp (.bang i F) F)⟩) := by
  apply NonAssocLNSProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have h1 : NonAssocLNSProof sig
      (.single ⟨(TreeHole.top.fill (some (.leaf (.bang i F)))).toSkeleton, some F⟩) :=
    NonAssocLNSProof.bangT hT (by simpa only [TreeHole.fill_top] using NonAssocLNSProof.init F)
  simpa only [TreeHole.fill_top] using h1

/-- Modal axiom `4`: `!ⁱ F ⊸ !ⁱ !ⁱ F` when `4 ∈ f(i)` (`main.tex:499`). -/
theorem nonAssocLNS_axiom_4 {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (h4 : FunctorialAxiom.Four ∈ sig.axioms i)
    (F : Formula I Atom) :
    NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton none,
      some (.limp (.bang i F) (.bang i (.bang i F)))⟩) := by
  apply NonAssocLNSProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have hcfg : NonAssocPromotionConfig sig i
      (some (.leaf (.bang i F))) (some (.leaf (.bang i F))) := by
    refine ⟨some (.leaf none), some (.leaf (some (.bang i F))), ?_, ?_, ?_⟩
    · simp only [TreeCtx.toSkeleton_some, TreeCtx.skeleton_some, NonEmptyTree.map_leaf]
      refine .step (.step4 (FunctorialSignature.mem_upsetFour_iff.mpr ⟨le_refl i, h4⟩)
        (.some (.leaf ⟨rfl, rfl, rfl, rfl⟩))) (.refl _ _)
    · rw [Skeleton.allEmpty_some, NonEmptyTree.allLeaves_leaf]
    · simp
  exact nonAssocLNS_of_promotionConfig hcfg (NonAssocLNSProof.init (.bang i F))

/-- Modal axiom `D` (consistency form): `!ⁱ 0 ⊸ G` when `D ∈ f(i)` (`main.tex:699`). -/
theorem nonAssocLNS_axiom_D_zero {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hD : FunctorialAxiom.D ∈ sig.axioms i)
    (G : Formula I Atom) :
    NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton none,
      some (.limp (.bang i .zero) G)⟩) := by
  apply NonAssocLNSProof.limpR
  rw [TreeCtx.mkNode_none_right]
  refine NonAssocLNSProof.bangD (S₁ := some (.leaf none)) (S₂ := some (.leaf (some .zero))) hD
    (by
      simp only [TreeCtx.toSkeleton_some, TreeCtx.skeleton_some, NonEmptyTree.map_leaf]
      exact .some (.leaf ⟨rfl, rfl, rfl, rfl⟩)) ?_
  apply NonAssocLNSProof.release (by rw [Skeleton.allEmpty_some, NonEmptyTree.allLeaves_leaf])
    (Or.inr rfl)
  simpa only [Skeleton.prune_some, NonEmptyTree.prune_leaf_some, TreeHole.fill_top] using
    NonAssocLNSProof.zeroL (sig := sig) .top none

/-- Modal axiom `D` (seriality form): `!ⁱ(F ⊸ 0) ⊸ !ⁱ F ⊸ 0` when `D ∈ f(i)` (`main.tex:699`). -/
theorem nonAssocLNS_axiom_D_neg {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hD : FunctorialAxiom.D ∈ sig.axioms i)
    (F : Formula I Atom) :
    NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton none,
      some (.limp (.bang i (.limp F .zero)) (.limp (.bang i F) .zero))⟩) := by
  apply NonAssocLNSProof.limpR
  rw [TreeCtx.mkNode_none_right]
  apply NonAssocLNSProof.limpR
  rw [TreeCtx.mkNode_some_some]
  refine NonAssocLNSProof.bangD
    (S₁ := some (.node (.leaf (some (.bang i F))) (.leaf none)))
    (S₂ := some (.node (.leaf none) (.leaf (some (.limp F .zero))))) hD
    (by
      simp only [TreeCtx.toSkeleton_some, TreeCtx.skeleton_some, NonEmptyTree.map_node,
        NonEmptyTree.map_leaf]
      exact .some (.right (.leaf ⟨rfl, rfl, rfl, rfl⟩))) ?_
  refine NonAssocLNSProof.bangK (self_mem_upset i)
    (.some (.left (.leaf ⟨rfl, rfl, rfl, rfl⟩))) ?_
  apply NonAssocLNSProof.release
    (by
      simp only [Skeleton.allEmpty_some, NonEmptyTree.allLeaves_node_iff,
        NonEmptyTree.allLeaves_leaf, and_self])
    (Or.inr rfl)
  have h1 : NonAssocLNSProof sig
      (.single ⟨(TreeHole.top.fill
        (TreeCtx.mkNode (some (.leaf F)) (some (.leaf (.limp F .zero))))).toSkeleton, none⟩) :=
    NonAssocLNSProof.limpL (NonAssocLNSProof.init F)
      (by simpa only [TreeHole.fill_top] using NonAssocLNSProof.zeroL (sig := sig) .top none)
  simpa only [Skeleton.prune_some, NonEmptyTree.prune_node, NonEmptyTree.prune_leaf_some,
    TreeHole.fill_top, TreeCtx.mkNode_some_some] using h1

/-- Substructural axiom `A1`: `!ⁱ F ⊗ (G ⊗ H) ⊸ (!ⁱ F ⊗ G) ⊗ H` when `A1 ∈ f(i)`
(`main.tex:488`). -/
theorem nonAssocLNS_axiom_A1 {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hA1 : FunctorialAxiom.A1 ∈ sig.axioms i)
    (F G H : Formula I Atom) :
    NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton none,
      some (.limp (.tensor (.bang i F) (.tensor G H))
        (.tensor (.tensor (.bang i F) G) H))⟩) := by
  apply NonAssocLNSProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have h1 : NonAssocLNSProof sig
      (.single ⟨(TreeHole.top.fill (some (.leaf (.tensor (.bang i F) (.tensor G H))))).toSkeleton,
        some (.tensor (.tensor (.bang i F) G) H)⟩) := by
    apply NonAssocLNSProof.tensorL
    rw [TreeHole.fill_top]
    have h2 : NonAssocLNSProof sig
        (.single ⟨((TreeHole.right (.leaf (.bang i F)) .top).fill
          (some (.leaf (.tensor G H)))).toSkeleton,
          some (.tensor (.tensor (.bang i F) G) H)⟩) := by
      apply NonAssocLNSProof.tensorL
      have h3 : NonAssocLNSProof sig
          (.single ⟨(TreeHole.top.fill
            (TreeCtx.mkNode (some (.leaf (.bang i F)))
              (TreeCtx.mkNode (some (.leaf G)) (some (.leaf H))))).toSkeleton,
            some (.tensor (.tensor (.bang i F) G) H)⟩) := by
        refine NonAssocLNSProof.assoc1 (TreeCtx.allHasFunctorialAxiom_single_bang hA1) ?_
        simpa only [TreeHole.fill_top] using
          NonAssocLNSProof.tensorR
            (NonAssocLNSProof.tensorR (NonAssocLNSProof.init (.bang i F)) (NonAssocLNSProof.init G))
            (NonAssocLNSProof.init H)
      simpa only [TreeHole.fill_right, TreeHole.fill_top, TreeCtx.mkNode_some_some] using h3
    simpa only [TreeHole.fill_right, TreeHole.fill_top, TreeCtx.mkNode_some_some] using h2
  simpa only [TreeHole.fill_top] using h1

/-- Substructural axiom `A2`: `(G ⊗ H) ⊗ !ⁱ F ⊸ G ⊗ (H ⊗ !ⁱ F)` when `A2 ∈ f(i)`
(`main.tex:489`). -/
theorem nonAssocLNS_axiom_A2 {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hA2 : FunctorialAxiom.A2 ∈ sig.axioms i)
    (F G H : Formula I Atom) :
    NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton none,
      some (.limp (.tensor (.tensor G H) (.bang i F))
        (.tensor G (.tensor H (.bang i F))))⟩) := by
  apply NonAssocLNSProof.limpR
  rw [TreeCtx.mkNode_none_right]
  have h1 : NonAssocLNSProof sig
      (.single ⟨(TreeHole.top.fill (some (.leaf (.tensor (.tensor G H) (.bang i F))))).toSkeleton,
        some (.tensor G (.tensor H (.bang i F)))⟩) := by
    apply NonAssocLNSProof.tensorL
    rw [TreeHole.fill_top]
    have h2 : NonAssocLNSProof sig
        (.single ⟨((TreeHole.left .top (.leaf (.bang i F))).fill
          (some (.leaf (.tensor G H)))).toSkeleton,
          some (.tensor G (.tensor H (.bang i F)))⟩) := by
      apply NonAssocLNSProof.tensorL
      have h3 : NonAssocLNSProof sig
          (.single ⟨(TreeHole.top.fill
            (TreeCtx.mkNode (TreeCtx.mkNode (some (.leaf G)) (some (.leaf H)))
              (some (.leaf (.bang i F))))).toSkeleton,
            some (.tensor G (.tensor H (.bang i F)))⟩) := by
        refine NonAssocLNSProof.assoc2 (TreeCtx.allHasFunctorialAxiom_single_bang hA2) ?_
        simpa only [TreeHole.fill_top] using
          NonAssocLNSProof.tensorR
            (NonAssocLNSProof.init G)
            (NonAssocLNSProof.tensorR (NonAssocLNSProof.init H) (NonAssocLNSProof.init (.bang i F)))
      simpa only [TreeHole.fill_left, TreeHole.fill_top, TreeCtx.mkNode_some_some] using h3
    simpa only [TreeHole.fill_left, TreeHole.fill_top, TreeCtx.mkNode_some_some] using h2
  simpa only [TreeHole.fill_top] using h1

/-- Preorder monotonicity in non-associative `LNS_Σ`: `a ≤ b → ⊢ !ᵇ F ⇒ !ᵃ F` (`main.tex:462`). -/
theorem nonAssocLNS_bang_mono {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {a b : I} (hab : a ≤ b) (F : Formula I Atom) :
    NonAssocLNSProof sig (.single ⟨TreeCtx.toSkeleton (some (.leaf (.bang b F))),
      some (.bang a F)⟩) := by
  have hcfg : NonAssocPromotionConfig sig a (some (.leaf (.bang b F))) (some (.leaf F)) := by
    refine ⟨some (.leaf none), some (.leaf (some F)), ?_, ?_, ?_⟩
    · simp only [TreeCtx.toSkeleton_some, TreeCtx.skeleton_some, NonEmptyTree.map_leaf]
      refine .step (.stepK (mem_upset_iff.mpr hab) (.some (.leaf ⟨rfl, rfl, rfl, rfl⟩)))
        (.refl _ _)
    · rw [Skeleton.allEmpty_some, NonEmptyTree.allLeaves_leaf]
    · simp
  exact nonAssocLNS_of_promotionConfig hcfg (NonAssocLNSProof.init F)

/-- Left-bracketed promotion succeeds unconditionally in non-associative `LNS_Σ`:
`((!ⁱ A, !ⁱ B), !ⁱ C) ⇒ !ⁱ((A ⊗ B) ⊗ C)` (`main.tex:687-696`). -/
theorem nonAssocLNS_left_assoc_provable {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (i : I) (A B C : Formula I Atom) :
    NonAssocLNSProof sig
      (.single ⟨TreeCtx.toSkeleton (some (.node (.node (.leaf (.bang i A)) (.leaf (.bang i B)))
        (.leaf (.bang i C)))),
        some (.bang i (.tensor (.tensor A B) C))⟩) := by
  have hcfg : NonAssocPromotionConfig sig i
      (some (.node (.node (.leaf (.bang i A)) (.leaf (.bang i B))) (.leaf (.bang i C))))
      (some (.node (.node (.leaf A) (.leaf B)) (.leaf C))) := by
    refine ⟨some (.node (.node (.leaf none) (.leaf none)) (.leaf none)),
      some (.node (.node (.leaf (some A)) (.leaf (some B))) (.leaf (some C))), ?_, ?_, ?_⟩
    · simp only [TreeCtx.toSkeleton_some, TreeCtx.skeleton_some, NonEmptyTree.map_node,
        NonEmptyTree.map_leaf]
      refine .step (.stepK (self_mem_upset i)
        (.some (.left (.left (.leaf ⟨rfl, rfl, rfl, rfl⟩))))) ?_
      refine .step (.stepK (self_mem_upset i)
        (.some (.left (.right (.leaf ⟨rfl, rfl, rfl, rfl⟩))))) ?_
      refine .step (.stepK (self_mem_upset i)
        (.some (.right (.leaf ⟨rfl, rfl, rfl, rfl⟩)))) (.refl _ _)
    · simp only [Skeleton.allEmpty_some, NonEmptyTree.allLeaves_node_iff,
        NonEmptyTree.allLeaves_leaf, and_self]
    · simp
  apply nonAssocLNS_of_promotionConfig hcfg
  simpa only [TreeCtx.mkNode_some_some] using
    NonAssocLNSProof.tensorR
      (NonAssocLNSProof.tensorR (NonAssocLNSProof.init A) (NonAssocLNSProof.init B))
      (NonAssocLNSProof.init C)

/-- When `A1 ∈ f(i)`, re-bracketing enables deriving `(!ⁱ A, (!ⁱ B, !ⁱ C)) ⇒ !ⁱ((A ⊗ B) ⊗ C)`. -/
theorem nonAssocLNS_right_to_left_assoc_of_A1 {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hA1 : FunctorialAxiom.A1 ∈ sig.axioms i)
    (A B C : Formula I Atom) :
    NonAssocLNSProof sig
      (.single ⟨TreeCtx.toSkeleton (some (.node (.leaf (.bang i A))
        (.node (.leaf (.bang i B)) (.leaf (.bang i C))))),
        some (.bang i (.tensor (.tensor A B) C))⟩) := by
  have h1 : NonAssocLNSProof sig
      (.single ⟨(TreeHole.top.fill
        (TreeCtx.mkNode (some (.leaf (.bang i A)))
          (TreeCtx.mkNode (some (.leaf (.bang i B))) (some (.leaf (.bang i C)))))).toSkeleton,
        some (.bang i (.tensor (.tensor A B) C))⟩) := by
    refine NonAssocLNSProof.assoc1 (TreeCtx.allHasFunctorialAxiom_single_bang hA1) ?_
    simpa only [TreeHole.fill_top, TreeCtx.mkNode_some_some] using
      nonAssocLNS_left_assoc_provable sig i A B C
  simpa only [TreeHole.fill_top, TreeCtx.mkNode_some_some] using h1

/-! ## Faithful Tree-Preserving Embedding from `acLL` into Non-Associative `LNS_Σ` -/

private lemma skeletonLiftStar_trans {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I} {S₁ S₂ M₁ M₂ T₁ T₂ : Skeleton I Atom}
    (h₁ : SkeletonLiftStar sig i S₁ S₂ M₁ M₂) (h₂ : SkeletonLiftStar sig i M₁ M₂ T₁ T₂) :
    SkeletonLiftStar sig i S₁ S₂ T₁ T₂ := by
  induction h₁ with
  | refl _ _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

private lemma skeletonLiftStep_left {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I}
    {l₁ l₂ l₁' l₂' r₁ r₂ : NonEmptyTree (Option (Formula I Atom))}
    (h : SkeletonLiftStep sig i (some l₁) (some l₂) (some l₁') (some l₂')) :
    SkeletonLiftStep sig i (some (.node l₁ r₁)) (some (.node l₂ r₂))
      (some (.node l₁' r₁)) (some (.node l₂' r₂)) := by
  cases h with
  | stepK hj hsync =>
    cases hsync with
    | some ht => exact .stepK hj (.some (.left ht))
  | step4 hj hsync =>
    cases hsync with
    | some ht => exact .step4 hj (.some (.left ht))
  | stepW hW hsync =>
    cases hsync with
    | some ht => exact .stepW hW (.some (.left ht))

private lemma skeletonLiftStep_right {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I}
    {l₁ l₂ r₁ r₂ r₁' r₂' : NonEmptyTree (Option (Formula I Atom))}
    (h : SkeletonLiftStep sig i (some r₁) (some r₂) (some r₁') (some r₂')) :
    SkeletonLiftStep sig i (some (.node l₁ r₁)) (some (.node l₂ r₂))
      (some (.node l₁ r₁')) (some (.node l₂ r₂')) := by
  cases h with
  | stepK hj hsync =>
    cases hsync with
    | some ht => exact .stepK hj (.some (.right ht))
  | step4 hj hsync =>
    cases hsync with
    | some ht => exact .step4 hj (.some (.right ht))
  | stepW hW hsync =>
    cases hsync with
    | some ht => exact .stepW hW (.some (.right ht))

private lemma skeletonLiftStep_some_closed {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I}
    {t₁ t₂ : NonEmptyTree (Option (Formula I Atom))} {S₁' S₂' : Skeleton I Atom}
    (h : SkeletonLiftStep sig i (some t₁) (some t₂) S₁' S₂') :
    ∃ t₁' t₂', S₁' = some t₁' ∧ S₂' = some t₂' := by
  cases h with
  | stepK _ hsync => cases hsync; exact ⟨_, _, rfl, rfl⟩
  | step4 _ hsync => cases hsync; exact ⟨_, _, rfl, rfl⟩
  | stepW _ hsync => cases hsync; exact ⟨_, _, rfl, rfl⟩

private lemma skeletonLiftStar_left {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I}
    {S₁ S₂ T₁ T₂ : Skeleton I Atom}
    (h : SkeletonLiftStar sig i S₁ S₂ T₁ T₂) :
    ∀ {l₁ l₂ l₁' l₂' r₁ r₂ : NonEmptyTree (Option (Formula I Atom))},
      S₁ = some l₁ → S₂ = some l₂ → T₁ = some l₁' → T₂ = some l₂' →
      SkeletonLiftStar sig i (some (.node l₁ r₁)) (some (.node l₂ r₂))
        (some (.node l₁' r₁)) (some (.node l₂' r₂)) := by
  induction h with
  | refl _ _ =>
    intro l₁ l₂ l₁' l₂' r₁ r₂ h1 h2 h3 h4
    rw [h1] at h3; rw [h2] at h4
    injection h3 with h3'; injection h4 with h4'; subst h3'; subst h4'
    exact .refl _ _
  | step h1 _ ih =>
    intro l₁ l₂ l₁' l₂' r₁ r₂ hs1 hs2 ht1 ht2
    subst hs1; subst hs2
    rcases skeletonLiftStep_some_closed h1 with ⟨m₁, m₂, hm1, hm2⟩
    subst hm1; subst hm2
    exact .step (skeletonLiftStep_left h1) (ih rfl rfl ht1 ht2)

private lemma skeletonLiftStar_right {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I}
    {S₁ S₂ T₁ T₂ : Skeleton I Atom}
    (h : SkeletonLiftStar sig i S₁ S₂ T₁ T₂) :
    ∀ {l₁ l₂ r₁ r₂ r₁' r₂' : NonEmptyTree (Option (Formula I Atom))},
      S₁ = some r₁ → S₂ = some r₂ → T₁ = some r₁' → T₂ = some r₂' →
      SkeletonLiftStar sig i (some (.node l₁ r₁)) (some (.node l₂ r₂))
        (some (.node l₁ r₁')) (some (.node l₂ r₂')) := by
  induction h with
  | refl _ _ =>
    intro l₁ l₂ r₁ r₂ r₁' r₂' h1 h2 h3 h4
    rw [h1] at h3; rw [h2] at h4
    injection h3 with h3'; injection h4 with h4'; subst h3'; subst h4'
    exact .refl _ _
  | step h1 _ ih =>
    intro l₁ l₂ r₁ r₂ r₁' r₂' hs1 hs2 ht1 ht2
    subst hs1; subst hs2
    rcases skeletonLiftStep_some_closed h1 with ⟨m₁, m₂, hm1, hm2⟩
    subst hm1; subst hm2
    exact .step (skeletonLiftStep_right h1) (ih rfl rfl ht1 ht2)

private lemma upsetRestrict_to_skeletonLiftStar {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} (h4 : ∀ k : I, FunctorialAxiom.Four ∈ sig.axioms k)
    {i : I} {t : NonEmptyTree (Formula I Atom)} {Γ' : TreeCtx (Formula I Atom)}
    (hres : NonEmptyTree.UpsetRestrict sig.toSubexpSignature i t Γ') :
    ∃ T₁ T₂ : NonEmptyTree (Option (Formula I Atom)),
      SkeletonLiftStar sig i (some (t.map some)) (some (t.map (fun _ ↦ none)))
        (some T₁) (some T₂) ∧
      T₁.AllLeaves (· = none) ∧ T₂.prune = Γ' := by
  induction hres with
  | @keep j F hij =>
    refine ⟨.leaf none, .leaf (some (.bang j F)), ?_,
      (NonEmptyTree.allLeaves_leaf _ _).mpr rfl, by simp⟩
    simp only [NonEmptyTree.map_leaf]
    refine .step (.step4 (FunctorialSignature.mem_upsetFour_iff.mpr ⟨hij, h4 j⟩)
      (.some (.leaf ⟨rfl, rfl, rfl, rfl⟩))) (.refl _ _)
  | @drop k F _ hw =>
    have hw' : FunctorialAxiom.W ∈ sig.axioms k :=
      (FunctorialSignature.mem_toSubexpSignature_axioms sig k .W).mp hw
    refine ⟨.leaf none, .leaf none, ?_,
      (NonEmptyTree.allLeaves_leaf _ _).mpr rfl, by simp⟩
    simp only [NonEmptyTree.map_leaf]
    refine .step (.stepW hw' (.some (.leaf ⟨rfl, rfl, rfl, rfl⟩))) (.refl _ _)
  | @node l r l' r' _ _ ihl ihr =>
    rcases ihl with ⟨L₁, L₂, hLstar, hLemp, hLprune⟩
    rcases ihr with ⟨R₁, R₂, hRstar, hRemp, hRprune⟩
    refine ⟨.node L₁ R₁, .node L₂ R₂, ?_,
      (NonEmptyTree.allLeaves_node_iff _ _ _).mpr ⟨hLemp, hRemp⟩, by simp [hLprune, hRprune]⟩
    rw [NonEmptyTree.map_node, NonEmptyTree.map_node]
    exact skeletonLiftStar_trans
      (skeletonLiftStar_left hLstar rfl rfl rfl rfl)
      (skeletonLiftStar_right hRstar rfl rfl rfl rfl)

private lemma allHasSubexp_to_treeHasFunctorial {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {a : SubexpAxiom} {Δ : TreeCtx (Formula I Atom)}
    (h : TreeCtx.AllHasSubexpAxiom sig.toSubexpSignature a Δ) :
    TreeCtx.AllHasFunctorialAxiom sig a.toFunctorial Δ := by
  rw [TreeCtx.allHasFunctorialAxiom_iff_forall_mem_leaves]
  intro F hF
  have hx := (TreeCtx.allHasSubexpAxiom_iff_forall_mem_leaves _ _ _).mp h F hF
  rcases (Formula.hasSubexpAxiom_iff _ _ _).mp hx with ⟨j, A, rfl, ha⟩
  rw [Formula.hasFunctorialAxiom_bang]
  exact (FunctorialSignature.mem_toSubexpSignature_axioms sig j a).mp ha

/-- Faithful tree-preserving embedding from `acLL` into non-associative skeleton `LNS_Σ`: whenever
a functorial signature assumes `T` and `4` for every label (`main.tex:478-479`), every `acLL`
derivation `Γ ⇒ F` translates to a non-associative `LNS_Σ` derivation `Γ ⇒ F` preserving the exact
binary tree structure of `Γ`. -/
theorem acLL_to_nonAssocLNS {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I)
    (hT : ∀ i : I, FunctorialAxiom.T ∈ sig.axioms i)
    (h4 : ∀ i : I, FunctorialAxiom.Four ∈ sig.axioms i)
    {seq : AcLLSeq I Atom} (h : AcLLProof sig.toSubexpSignature seq) :
    NonAssocLNSProof sig (.single ⟨seq.lhs.toSkeleton, some seq.rhs⟩) := by
  induction h with
  | init A => exact NonAssocLNSProof.init A
  | oneR => exact NonAssocLNSProof.oneR (sig := sig)
  | oneL _ ih => exact NonAssocLNSProof.oneL ih
  | zeroL c G => exact NonAssocLNSProof.zeroL c (some G)
  | tensorL _ ih => exact NonAssocLNSProof.tensorL ih
  | tensorR _ _ ih₁ ih₂ => exact NonAssocLNSProof.tensorR ih₁ ih₂
  | limpR _ ih => exact NonAssocLNSProof.limpR ih
  | limpL _ _ ih₁ ih₂ => exact NonAssocLNSProof.limpL ih₁ ih₂
  | blaR _ ih => exact NonAssocLNSProof.blaR ih
  | blaL _ _ ih₁ ih₂ => exact NonAssocLNSProof.blaL ih₁ ih₂
  | withL1 _ ih => exact NonAssocLNSProof.withL1 ih
  | withL2 _ ih => exact NonAssocLNSProof.withL2 ih
  | withR _ _ ih₁ ih₂ => exact NonAssocLNSProof.withR ih₁ ih₂
  | oplusL _ _ ih₁ ih₂ => exact NonAssocLNSProof.oplusL ih₁ ih₂
  | oplusR1 _ ih => exact NonAssocLNSProof.oplusR1 ih
  | oplusR2 _ ih => exact NonAssocLNSProof.oplusR2 ih
  | @bangL c i A G _ ih => exact NonAssocLNSProof.bangT (hT i) ih
  | @bangR Γ Γ' i F hres _ ih =>
    cases hres with
    | none =>
      have hcfg : NonAssocPromotionConfig (Atom := Atom) sig i none none := by
        refine ⟨none, none, ?_, Skeleton.allEmpty_none, by simp⟩
        simp only [TreeCtx.toSkeleton_none, TreeCtx.skeleton_none]
        exact .refl _ _
      exact nonAssocLNS_of_promotionConfig hcfg ih
    | some ht =>
      rename_i t
      rcases upsetRestrict_to_skeletonLiftStar h4 ht with ⟨T₁, T₂, hstar, hEmpty, hPrune⟩
      have hcfg : NonAssocPromotionConfig sig i (some t) Γ' := by
        refine ⟨some T₁, some T₂, ?_, (Skeleton.allEmpty_some T₁).mpr hEmpty, ?_⟩
        · simpa only [TreeCtx.toSkeleton_some, TreeCtx.skeleton_some] using hstar
        · simpa only [Skeleton.prune_some] using hPrune
      exact nonAssocLNS_of_promotionConfig hcfg ih
  | contraction hC _ ih =>
    exact NonAssocLNSProof.contraction (allHasSubexp_to_treeHasFunctorial hC) ih
  | weakening hW _ ih =>
    exact NonAssocLNSProof.weakening (allHasSubexp_to_treeHasFunctorial hW) ih
  | exchange1 hE _ ih =>
    exact NonAssocLNSProof.exchange1 (allHasSubexp_to_treeHasFunctorial hE) ih
  | exchange2 hE _ ih =>
    exact NonAssocLNSProof.exchange2 (allHasSubexp_to_treeHasFunctorial hE) ih
  | assoc1 hA1 _ ih =>
    exact NonAssocLNSProof.assoc1 (allHasSubexp_to_treeHasFunctorial hA1) ih
  | assoc2 hA2 _ ih =>
    exact NonAssocLNSProof.assoc2 (allHasSubexp_to_treeHasFunctorial hA2) ih

end Papers.arxiv_2404_11445
