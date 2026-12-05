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

public import Papers.arxiv_2404_11445.AcLL

/-! # Single-Modality `LNS_LL` and Associative Multi-Modal `LNS_Σ`

This module formalizes Section 3.1 (`main.tex:622-684`) of Carlos Olarte and Elaine Pimentel,
*"Multi-modalities and non-commutativity/associativity in functorial linear logic: a case study"*
(`arXiv:2404.11445`).

## Main definitions

- `LLNSRuleSchema`: the single-modality end-active linear nested sequent rules `!R` and `!L` of
  `LNS_LL` (`main.tex:627-648`).
- `Formula.HasFunctorialAxiom` and `List.AllHasFunctorialAxiom`: list-level axiom side conditions
  for associative contexts.
- `AssocLNSProof`, `AssocLNSJudgement` (with `Cslib.Logic.HasInferenceSystem`), and
  `AssocLNSRuleSchema`: the end-active associative multi-modal linear nested sequent calculus
  `LNS_{(I, ≤, f)}` (`main.tex:653-684`).
- `AssocLiftRel`: pointwise order-preserving lifting relation across unfinished nestings `\\ⁱ`.

## Main results

- `llNS_all_schemas_endActive` and `llNS_local_promotion`: end-activeness and derived local
  promotion for `LNS_LL`.
- `assocLNS_is_endActive` and `assocLNSRuleSchemas_endActive_bound`: verification that every rule
  of associative `LNS_Σ` is end-active (Definition 3, `def:end-active`, `main.tex:614-620`).
- `assocLNS_lift_order_preserving` and `assocLNS_functorial_promotion`: transferring formulas
  across `\\ⁱ` via `!ⁱ_k` and `!ⁱ_4` preserves left-to-right context order (`main.tex:683`).
- `assocLNS_axiom_K`, `assocLNS_axiom_T`, `assocLNS_axiom_4`, `assocLNS_axiom_D_zero`,
  `assocLNS_axiom_D_neg`, `assocLNS_axiom_C`, `assocLNS_axiom_W`, `assocLNS_axiom_E_fwd`,
  `assocLNS_axiom_E_bwd`, `assocLNS_associativity_fwd`, `assocLNS_associativity_bwd`:
  derivability of all modal and substructural axioms (`main.tex:482-500`).
- `assocLNS_bang_mono` and `assocLNS_bang_mono_limp`: preorder monotonicity (`main.tex:462`).
- `acLL_to_assocLNS`: faithful flattening translation from `acLL` to associative `LNS_Σ` when
  `T, 4 ∈ f(i)` for all `i ∈ I`.
-/

public section

namespace Papers.arxiv_2404_11445

universe u v

/-! ## Single-Modality `LNS_LL` (`main.tex:627-648`) -/

/-- Local promotion rules of single-modality `LNS_LL` (`main.tex:632-636`) expressed as rule
schemas on `LabeledLNS (AssocSeq Unit Atom) Unit`. -/
inductive LLNSRuleSchema {Atom : Type v} :
    LNSRuleSchema (AssocSeq Unit Atom) Unit → Prop where
  /-- Local promotion `!R` without an empty prefix: `Γ ⇒ !F` from `Γ ⇒ · // · ⇒ F`
  (`main.tex:632`). -/
  | bangRSingle (Γ : List (Formula Unit Atom)) (F : Formula Unit Atom) :
      LLNSRuleSchema
        ⟨[.nest ⟨Γ, none⟩ () (.single ⟨[], some F⟩)],
         .single ⟨Γ, some (.bang () F)⟩⟩
  /-- Local promotion `!R` with an empty prefix sequent `ℰ = (· ⇒ ·)`:
  `ℰ // Γ ⇒ !F` from `Γ ⇒ · // · ⇒ F` (`main.tex:632, 638`). -/
  | bangREmptyPrefix (Γ : List (Formula Unit Atom)) (F : Formula Unit Atom) :
      LLNSRuleSchema
        ⟨[.nest ⟨Γ, none⟩ () (.single ⟨[], some F⟩)],
         .nest ⟨[], none⟩ () (.single ⟨Γ, some (.bang () F)⟩)⟩
  /-- Local left exponential transfer `!L`:
  `Γ, !F ⇒ H // Δ ⇒ G` from `Γ ⇒ H // Δ, !F ⇒ G` (`main.tex:636`). -/
  | bangL (Γ Δ : List (Formula Unit Atom)) (F : Formula Unit Atom)
      (H G : Option (Formula Unit Atom)) :
      LLNSRuleSchema
        ⟨[.nest ⟨Γ, H⟩ () (.single ⟨Δ ++ [.bang () F], G⟩)],
         .nest ⟨Γ ++ [.bang () F], H⟩ () (.single ⟨Δ, G⟩)⟩
  /-- Release of an empty left component `· ⇒ · // Δ ⇒ G` to `Δ ⇒ G`. -/
  | release (Δ : List (Formula Unit Atom)) (G : Option (Formula Unit Atom)) :
      LLNSRuleSchema
        ⟨[.single ⟨Δ, G⟩],
         .nest ⟨[], none⟩ () (.single ⟨Δ, G⟩)⟩
  /-- Identity axiom `A ⇒ A`. -/
  | init (A : Formula Unit Atom) :
      LLNSRuleSchema ⟨[], .single ⟨[A], some A⟩⟩
  /-- Dereliction `!A ⇒ A` in a single-component sequent. -/
  | dereliction (Γ₁ Γ₂ : List (Formula Unit Atom)) (A : Formula Unit Atom)
      (G : Option (Formula Unit Atom)) :
      LLNSRuleSchema
        ⟨[.single ⟨Γ₁ ++ [A] ++ Γ₂, G⟩],
         .single ⟨Γ₁ ++ [.bang () A] ++ Γ₂, G⟩⟩

/-- Every rule schema of `LNS_LL` has active conclusion and premise lengths at most `2`, so
applying it with `rightSuffix = none` is end-active (Definition 3, `main.tex:627`). -/
theorem llNS_all_schemas_endActive {Atom : Type v}
    {s : LNSRuleSchema (AssocSeq Unit Atom) Unit} (hs : LLNSRuleSchema s)
    (lp : Option (LabeledLNS (AssocSeq Unit Atom) Unit × Unit)) :
    (LNSRuleApp.mk s lp none).IsEndActive := by
  rw [LNSRuleApp.isEndActive_iff]
  cases hs <;> refine ⟨rfl, ?_, ?_⟩ <;> simp

/-- Local transfer of an entire list of banged formulas across `//` in `LNS_LL` via repeated
end-active applications of `!L` (`main.tex:636`). -/
theorem llNS_bangL_lift_all {Atom : Type v}
    (Fs : List (Formula Unit Atom)) (Δ : List (Formula Unit Atom))
    (H G : Option (Formula Unit Atom))
    (h : EndActiveDerivable {s | LLNSRuleSchema s}
      (.nest ⟨[], H⟩ () (.single ⟨Δ ++ (Fs.map (.bang ())).reverse, G⟩))) :
    EndActiveDerivable {s | LLNSRuleSchema s}
      (.nest ⟨Fs.map (.bang ()), H⟩ () (.single ⟨Δ, G⟩)) := by
  induction Fs using List.reverseRecOn generalizing Δ with
  | nil => simpa using h
  | append_singleton Γ F ih =>
    have hstep : EndActiveDerivable {s | LLNSRuleSchema s}
        (.nest ⟨Γ.map (.bang ()), H⟩ () (.single ⟨Δ ++ [Formula.bang () F], G⟩)) := by
      apply ih (Δ ++ [Formula.bang () F])
      simpa [List.map_append, List.reverse_append, List.append_assoc] using h
    have hder : EndActiveDerivable {s | LLNSRuleSchema s}
        (.nest ⟨Γ.map (.bang ()) ++ [Formula.bang () F], H⟩ () (.single ⟨Δ, G⟩)) :=
      EndActiveDerivable.of_schema1
        (LLNSRuleSchema.bangL (Γ.map (.bang ())) Δ F H G)
        (llNS_all_schemas_endActive (.bangL _ _ _ _ _) none)
        hstep
    simpa [List.map_append] using hder

/-- Derived local promotion in `LNS_LL` (`main.tex:632-638`): from `(map ! Fs).reverse ⇒ F`,
end-active applications of `!R`, `!L`, and release derive `map ! Fs ⇒ !F`. -/
theorem llNS_local_promotion {Atom : Type v}
    (Fs : List (Formula Unit Atom)) (F : Formula Unit Atom)
    (h : EndActiveDerivable {s | LLNSRuleSchema s}
      (.single ⟨(Fs.map (.bang ())).reverse, some F⟩)) :
    EndActiveDerivable {s | LLNSRuleSchema s}
      (.single ⟨Fs.map (.bang ()), some (.bang () F)⟩) := by
  have hrel : EndActiveDerivable {s | LLNSRuleSchema s}
      (.nest ⟨[], none⟩ () (.single ⟨[] ++ (Fs.map (.bang ())).reverse, some F⟩)) := by
    simpa using EndActiveDerivable.of_schema1
      (LLNSRuleSchema.release ((Fs.map (.bang ())).reverse) (some F))
      (llNS_all_schemas_endActive (.release _ _) none) h
  have hlifted := llNS_bangL_lift_all Fs [] none (some F) hrel
  exact EndActiveDerivable.of_schema1
    (LLNSRuleSchema.bangRSingle (Fs.map (.bang ())) F)
    (llNS_all_schemas_endActive (.bangRSingle _ _) none) hlifted

/-! ## Associative Multi-Modal `LNS_Σ` (`main.tex:653-684`) -/

/-- A formula satisfies functorial axiom `a` under `sig` if it is `!ʲ F` with `a ∈ sig.axioms j`.
-/
def Formula.HasFunctorialAxiom {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (a : FunctorialAxiom) : Formula I Atom → Prop
  | .bang j _ => a ∈ sig.axioms j
  | _ => False

/-- `Formula.HasFunctorialAxiom` on `!ʲ F`. -/
@[simp]
theorem Formula.hasFunctorialAxiom_bang {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (a : FunctorialAxiom) (j : I) (F : Formula I Atom) :
    Formula.HasFunctorialAxiom sig a (.bang j F) ↔ a ∈ sig.axioms j := by
  rfl

/-- `Formula.HasFunctorialAxiom` is false on an atomic formula. -/
@[simp]
theorem Formula.hasFunctorialAxiom_atom {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (a : FunctorialAxiom) (p : Atom) :
    ¬ Formula.HasFunctorialAxiom sig a (.atom p) := by
  intro h
  exact h

/-- Characterization of `Formula.HasFunctorialAxiom`. -/
theorem Formula.hasFunctorialAxiom_iff {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (a : FunctorialAxiom) (F : Formula I Atom) :
    Formula.HasFunctorialAxiom sig a F ↔ ∃ j A, F = .bang j A ∧ a ∈ sig.axioms j := by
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

/-- Every formula in a list `Δ` is a banged formula `!ʲ F` carrying functorial axiom `a`. -/
def List.AllHasFunctorialAxiom {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (a : FunctorialAxiom) (Δ : List (Formula I Atom)) : Prop :=
  ∀ F ∈ Δ, Formula.HasFunctorialAxiom sig a F

/-- Characterization of `List.AllHasFunctorialAxiom`. -/
theorem List.allHasFunctorialAxiom_iff {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (a : FunctorialAxiom) (Δ : List (Formula I Atom)) :
    List.AllHasFunctorialAxiom sig a Δ ↔ ∀ F ∈ Δ, Formula.HasFunctorialAxiom sig a F := by
  rfl

/-- `List.AllHasFunctorialAxiom` on a singleton `[!ʲ F]`. -/
theorem List.allHasFunctorialAxiom_singleton_bang {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {a : FunctorialAxiom} {j : I} {F : Formula I Atom}
    (h : a ∈ sig.axioms j) :
    List.AllHasFunctorialAxiom sig a [.bang j F] := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact h

/-- Cut-free derivations in the end-active associative multi-modal linear nested sequent calculus
`LNS_{(I, ≤, f)}` (`main.tex:653-684`). -/
inductive AssocLNSProof {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) : AssocLNS I Atom → Prop where
  /-- Identity axiom `A ⇒ A`. -/
  | init (A : Formula I Atom) : AssocLNSProof sig (.single ⟨[A], some A⟩)
  /-- Right rule for multiplicative truth `· ⇒ 1`. -/
  | oneR : AssocLNSProof sig (.single ⟨[], some .one⟩)
  /-- Left rule for multiplicative truth. -/
  | oneL {Γ₁ Γ₂ : List (Formula I Atom)} {G : Option (Formula I Atom)}
      (h : AssocLNSProof sig (.single ⟨Γ₁ ++ Γ₂, G⟩)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ [.one] ++ Γ₂, G⟩)
  /-- Left rule for additive falsity `Γ₁, 0, Γ₂ ⇒ G`. -/
  | zeroL (Γ₁ Γ₂ : List (Formula I Atom)) (G : Option (Formula I Atom)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ [.zero] ++ Γ₂, G⟩)
  /-- Left tensor rule. -/
  | tensorL {Γ₁ Γ₂ : List (Formula I Atom)} {A B : Formula I Atom}
      {G : Option (Formula I Atom)}
      (h : AssocLNSProof sig (.single ⟨Γ₁ ++ [A, B] ++ Γ₂, G⟩)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ [.tensor A B] ++ Γ₂, G⟩)
  /-- Right tensor rule. -/
  | tensorR {Γ₁ Γ₂ : List (Formula I Atom)} {A B : Formula I Atom}
      (h₁ : AssocLNSProof sig (.single ⟨Γ₁, some A⟩))
      (h₂ : AssocLNSProof sig (.single ⟨Γ₂, some B⟩)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ Γ₂, some (.tensor A B)⟩)
  /-- Right implication rule `Γ ⇒ A ⊸ B` from `A, Γ ⇒ B`. -/
  | limpR {Γ : List (Formula I Atom)} {A B : Formula I Atom}
      (h : AssocLNSProof sig (.single ⟨A :: Γ, some B⟩)) :
      AssocLNSProof sig (.single ⟨Γ, some (.limp A B)⟩)
  /-- Left implication rule `Γ₁, Δ, A ⊸ B, Γ₂ ⇒ G`. -/
  | limpL {Γ₁ Δ Γ₂ : List (Formula I Atom)} {A B : Formula I Atom}
      {G : Option (Formula I Atom)}
      (h₁ : AssocLNSProof sig (.single ⟨Δ, some A⟩))
      (h₂ : AssocLNSProof sig (.single ⟨Γ₁ ++ [B] ++ Γ₂, G⟩)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ Δ ++ [.limp A B] ++ Γ₂, G⟩)
  /-- Right left-residual rule `Γ ⇒ B ∘- A` from `Γ, A ⇒ B`. -/
  | blaR {Γ : List (Formula I Atom)} {A B : Formula I Atom}
      (h : AssocLNSProof sig (.single ⟨Γ ++ [A], some B⟩)) :
      AssocLNSProof sig (.single ⟨Γ, some (.bla B A)⟩)
  /-- Left left-residual rule `Γ₁, B ∘- A, Δ, Γ₂ ⇒ G`. -/
  | blaL {Γ₁ Δ Γ₂ : List (Formula I Atom)} {A B : Formula I Atom}
      {G : Option (Formula I Atom)}
      (h₁ : AssocLNSProof sig (.single ⟨Δ, some A⟩))
      (h₂ : AssocLNSProof sig (.single ⟨Γ₁ ++ [B] ++ Γ₂, G⟩)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ [.bla B A] ++ Δ ++ Γ₂, G⟩)
  /-- First left additive conjunction rule. -/
  | withL1 {Γ₁ Γ₂ : List (Formula I Atom)} {A B : Formula I Atom}
      {G : Option (Formula I Atom)}
      (h : AssocLNSProof sig (.single ⟨Γ₁ ++ [A] ++ Γ₂, G⟩)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ [.with A B] ++ Γ₂, G⟩)
  /-- Second left additive conjunction rule. -/
  | withL2 {Γ₁ Γ₂ : List (Formula I Atom)} {A B : Formula I Atom}
      {G : Option (Formula I Atom)}
      (h : AssocLNSProof sig (.single ⟨Γ₁ ++ [B] ++ Γ₂, G⟩)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ [.with A B] ++ Γ₂, G⟩)
  /-- Right additive conjunction rule. -/
  | withR {Γ : List (Formula I Atom)} {A B : Formula I Atom}
      (h₁ : AssocLNSProof sig (.single ⟨Γ, some A⟩))
      (h₂ : AssocLNSProof sig (.single ⟨Γ, some B⟩)) :
      AssocLNSProof sig (.single ⟨Γ, some (.with A B)⟩)
  /-- Left additive disjunction rule. -/
  | oplusL {Γ₁ Γ₂ : List (Formula I Atom)} {A B : Formula I Atom}
      {G : Option (Formula I Atom)}
      (h₁ : AssocLNSProof sig (.single ⟨Γ₁ ++ [A] ++ Γ₂, G⟩))
      (h₂ : AssocLNSProof sig (.single ⟨Γ₁ ++ [B] ++ Γ₂, G⟩)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ [.oplus A B] ++ Γ₂, G⟩)
  /-- First right additive disjunction rule. -/
  | oplusR1 {Γ : List (Formula I Atom)} {A B : Formula I Atom}
      (h : AssocLNSProof sig (.single ⟨Γ, some A⟩)) :
      AssocLNSProof sig (.single ⟨Γ, some (.oplus A B)⟩)
  /-- Second right additive disjunction rule. -/
  | oplusR2 {Γ : List (Formula I Atom)} {A B : Formula I Atom}
      (h : AssocLNSProof sig (.single ⟨Γ, some B⟩)) :
      AssocLNSProof sig (.single ⟨Γ, some (.oplus A B)⟩)
  /-- Substructural contraction `C` on list blocks carrying `C`. -/
  | contraction {Γ₁ Δ Γ₂ : List (Formula I Atom)} {G : Option (Formula I Atom)}
      (hC : List.AllHasFunctorialAxiom sig .C Δ)
      (h : AssocLNSProof sig (.single ⟨Γ₁ ++ Δ ++ Δ ++ Γ₂, G⟩)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ Δ ++ Γ₂, G⟩)
  /-- Substructural weakening `W` on list blocks carrying `W`. -/
  | weakening {Γ₁ Δ Γ₂ : List (Formula I Atom)} {G : Option (Formula I Atom)}
      (hW : List.AllHasFunctorialAxiom sig .W Δ)
      (h : AssocLNSProof sig (.single ⟨Γ₁ ++ Γ₂, G⟩)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ Δ ++ Γ₂, G⟩)
  /-- Left exchange `E1` on list blocks carrying `E`. -/
  | exchange1 {Γ₁ Δ₁ Δ₂ Γ₂ : List (Formula I Atom)} {G : Option (Formula I Atom)}
      (hE : List.AllHasFunctorialAxiom sig .E Δ₁)
      (h : AssocLNSProof sig (.single ⟨Γ₁ ++ Δ₂ ++ Δ₁ ++ Γ₂, G⟩)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ Δ₁ ++ Δ₂ ++ Γ₂, G⟩)
  /-- Right exchange `E2` on list blocks carrying `E`. -/
  | exchange2 {Γ₁ Δ₁ Δ₂ Γ₂ : List (Formula I Atom)} {G : Option (Formula I Atom)}
      (hE : List.AllHasFunctorialAxiom sig .E Δ₂)
      (h : AssocLNSProof sig (.single ⟨Γ₁ ++ Δ₂ ++ Δ₁ ++ Γ₂, G⟩)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ Δ₁ ++ Δ₂ ++ Γ₂, G⟩)
  /-- Exponential opening rule `!ⁱ`: `Γ ⇒ !ⁱ F` from `Γ ⇒ · \\ⁱ · ⇒ F` (`main.tex:672`). -/
  | bangR {Γ : List (Formula I Atom)} {i : I} {F : Formula I Atom}
      (h : AssocLNSProof sig (.nest ⟨Γ, none⟩ (.unfinished, i) (.single ⟨[], some F⟩))) :
      AssocLNSProof sig (.single ⟨Γ, some (.bang i F)⟩)
  /-- Modal `K` lifting rule `!ⁱ_k` for `j ∈ ↑(i)`:
  `Γ, !ʲ F ⇒ G \\ⁱ Δ ⇒ H` from `Γ ⇒ G \\ⁱ F, Δ ⇒ H` (`main.tex:671`). -/
  | bangK {Γ Δ : List (Formula I Atom)} {i j : I} {F : Formula I Atom}
      {G H : Option (Formula I Atom)}
      (hj : j ∈ upset i)
      (h : AssocLNSProof sig (.nest ⟨Γ, G⟩ (.unfinished, i) (.single ⟨F :: Δ, H⟩))) :
      AssocLNSProof sig (.nest ⟨Γ ++ [.bang j F], G⟩ (.unfinished, i) (.single ⟨Δ, H⟩))
  /-- Persistence lifting rule `!ⁱ_4` for `j ∈ ↑⁴(i)`:
  `Γ, !ʲ F ⇒ G \\ⁱ Δ ⇒ H` from `Γ ⇒ G \\ⁱ !ʲ F, Δ ⇒ H` (`main.tex:676`). -/
  | bang4 {Γ Δ : List (Formula I Atom)} {i j : I} {F : Formula I Atom}
      {G H : Option (Formula I Atom)}
      (hj : j ∈ sig.upsetFour i)
      (h : AssocLNSProof sig (.nest ⟨Γ, G⟩ (.unfinished, i) (.single ⟨.bang j F :: Δ, H⟩))) :
      AssocLNSProof sig (.nest ⟨Γ ++ [.bang j F], G⟩ (.unfinished, i) (.single ⟨Δ, H⟩))
  /-- Release rule `r`: `ℰ \\ⁱ Δ ⇒ H` from `Δ ⇒ H` (`main.tex:673`), where the left antecedent
  is empty and at least one succedent is empty (`G = none` after `!ⁱ`, `H = none` after `!ⁱ_d`). -/
  | release {Δ : List (Formula I Atom)} {i : I} {G H : Option (Formula I Atom)}
      (hempty : G = none ∨ H = none)
      (h : AssocLNSProof sig (.single ⟨Δ, H⟩)) :
      AssocLNSProof sig (.nest ⟨[], G⟩ (.unfinished, i) (.single ⟨Δ, H⟩))
  /-- Seriality rule `!ⁱ_d` for `D ∈ f(i)`: `Γ, !ⁱ F ⇒ G` from `Γ ⇒ G \\ⁱ F ⇒ ·`
  (`main.tex:678`). -/
  | bangD {Γ : List (Formula I Atom)} {i : I} {F : Formula I Atom}
      {G : Option (Formula I Atom)}
      (hD : FunctorialAxiom.D ∈ sig.axioms i)
      (h : AssocLNSProof sig (.nest ⟨Γ, G⟩ (.unfinished, i) (.single ⟨[F], none⟩))) :
      AssocLNSProof sig (.single ⟨Γ ++ [.bang i F], G⟩)
  /-- Dereliction rule `!ⁱ_t` for `T ∈ f(i)`: `Γ{!ⁱ F} ⇒ G` from `Γ{F} ⇒ G` (`main.tex:681`). -/
  | bangT {Γ₁ Γ₂ : List (Formula I Atom)} {i : I} {F : Formula I Atom}
      {G : Option (Formula I Atom)}
      (hT : FunctorialAxiom.T ∈ sig.axioms i)
      (h : AssocLNSProof sig (.single ⟨Γ₁ ++ [F] ++ Γ₂, G⟩)) :
      AssocLNSProof sig (.single ⟨Γ₁ ++ [.bang i F] ++ Γ₂, G⟩)

/-- Bundled associative `LNS` judgement instantiating `Cslib.Logic.HasInferenceSystem`. -/
structure AssocLNSJudgement (I : Type u) [Preorder I] (Atom : Type v) where
  /-- The functorial signature. -/
  sig : FunctorialSignature I
  /-- The associative linear nested sequent. -/
  lns : AssocLNS I Atom

/-- `AssocLNSJudgement` instantiates `Cslib.Logic.HasInferenceSystem` via `AssocLNSProof`. -/
instance instHasInferenceSystemAssocLNS {I : Type u} [Preorder I] {Atom : Type v} :
    Cslib.Logic.HasInferenceSystem (AssocLNSJudgement I Atom) where
  derivation j := AssocLNSProof j.sig j.lns

/-! ## End-Active Characterization of Associative `LNS_Σ` (Definition 3) -/

/-- The set of local `LNSRuleSchema`s corresponding to all inference rules of `AssocLNSProof`. -/
inductive AssocLNSRuleSchema {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) :
    LNSRuleSchema (AssocSeq I Atom) (NestLabel I) → Prop where
  /-- Schema for `init`. -/
  | init (A : Formula I Atom) : AssocLNSRuleSchema sig ⟨[], .single ⟨[A], some A⟩⟩
  /-- Schema for `oneR`. -/
  | oneR : AssocLNSRuleSchema sig ⟨[], .single ⟨[], some .one⟩⟩
  /-- Schema for `oneL`. -/
  | oneL (Γ₁ Γ₂ : List (Formula I Atom)) (G : Option (Formula I Atom)) :
      AssocLNSRuleSchema sig ⟨[.single ⟨Γ₁ ++ Γ₂, G⟩], .single ⟨Γ₁ ++ [.one] ++ Γ₂, G⟩⟩
  /-- Schema for `zeroL`. -/
  | zeroL (Γ₁ Γ₂ : List (Formula I Atom)) (G : Option (Formula I Atom)) :
      AssocLNSRuleSchema sig ⟨[], .single ⟨Γ₁ ++ [.zero] ++ Γ₂, G⟩⟩
  /-- Schema for `tensorL`. -/
  | tensorL (Γ₁ Γ₂ : List (Formula I Atom)) (A B : Formula I Atom) (G : Option (Formula I Atom)) :
      AssocLNSRuleSchema sig
        ⟨[.single ⟨Γ₁ ++ [A, B] ++ Γ₂, G⟩], .single ⟨Γ₁ ++ [.tensor A B] ++ Γ₂, G⟩⟩
  /-- Schema for `tensorR`. -/
  | tensorR (Γ₁ Γ₂ : List (Formula I Atom)) (A B : Formula I Atom) :
      AssocLNSRuleSchema sig
        ⟨[.single ⟨Γ₁, some A⟩, .single ⟨Γ₂, some B⟩], .single ⟨Γ₁ ++ Γ₂, some (.tensor A B)⟩⟩
  /-- Schema for `limpR`. -/
  | limpR (Γ : List (Formula I Atom)) (A B : Formula I Atom) :
      AssocLNSRuleSchema sig ⟨[.single ⟨A :: Γ, some B⟩], .single ⟨Γ, some (.limp A B)⟩⟩
  /-- Schema for `limpL`. -/
  | limpL (Γ₁ Δ Γ₂ : List (Formula I Atom)) (A B : Formula I Atom) (G : Option (Formula I Atom)) :
      AssocLNSRuleSchema sig
        ⟨[.single ⟨Δ, some A⟩, .single ⟨Γ₁ ++ [B] ++ Γ₂, G⟩],
         .single ⟨Γ₁ ++ Δ ++ [.limp A B] ++ Γ₂, G⟩⟩
  /-- Schema for `blaR`. -/
  | blaR (Γ : List (Formula I Atom)) (A B : Formula I Atom) :
      AssocLNSRuleSchema sig ⟨[.single ⟨Γ ++ [A], some B⟩], .single ⟨Γ, some (.bla B A)⟩⟩
  /-- Schema for `blaL`. -/
  | blaL (Γ₁ Δ Γ₂ : List (Formula I Atom)) (A B : Formula I Atom) (G : Option (Formula I Atom)) :
      AssocLNSRuleSchema sig
        ⟨[.single ⟨Δ, some A⟩, .single ⟨Γ₁ ++ [B] ++ Γ₂, G⟩],
         .single ⟨Γ₁ ++ [.bla B A] ++ Δ ++ Γ₂, G⟩⟩
  /-- Schema for `withL1`. -/
  | withL1 (Γ₁ Γ₂ : List (Formula I Atom)) (A B : Formula I Atom) (G : Option (Formula I Atom)) :
      AssocLNSRuleSchema sig
        ⟨[.single ⟨Γ₁ ++ [A] ++ Γ₂, G⟩], .single ⟨Γ₁ ++ [.with A B] ++ Γ₂, G⟩⟩
  /-- Schema for `withL2`. -/
  | withL2 (Γ₁ Γ₂ : List (Formula I Atom)) (A B : Formula I Atom) (G : Option (Formula I Atom)) :
      AssocLNSRuleSchema sig
        ⟨[.single ⟨Γ₁ ++ [B] ++ Γ₂, G⟩], .single ⟨Γ₁ ++ [.with A B] ++ Γ₂, G⟩⟩
  /-- Schema for `withR`. -/
  | withR (Γ : List (Formula I Atom)) (A B : Formula I Atom) :
      AssocLNSRuleSchema sig
        ⟨[.single ⟨Γ, some A⟩, .single ⟨Γ, some B⟩], .single ⟨Γ, some (.with A B)⟩⟩
  /-- Schema for `oplusL`. -/
  | oplusL (Γ₁ Γ₂ : List (Formula I Atom)) (A B : Formula I Atom) (G : Option (Formula I Atom)) :
      AssocLNSRuleSchema sig
        ⟨[.single ⟨Γ₁ ++ [A] ++ Γ₂, G⟩, .single ⟨Γ₁ ++ [B] ++ Γ₂, G⟩],
         .single ⟨Γ₁ ++ [.oplus A B] ++ Γ₂, G⟩⟩
  /-- Schema for `oplusR1`. -/
  | oplusR1 (Γ : List (Formula I Atom)) (A B : Formula I Atom) :
      AssocLNSRuleSchema sig ⟨[.single ⟨Γ, some A⟩], .single ⟨Γ, some (.oplus A B)⟩⟩
  /-- Schema for `oplusR2`. -/
  | oplusR2 (Γ : List (Formula I Atom)) (A B : Formula I Atom) :
      AssocLNSRuleSchema sig ⟨[.single ⟨Γ, some B⟩], .single ⟨Γ, some (.oplus A B)⟩⟩
  /-- Schema for `contraction`. -/
  | contraction (Γ₁ Δ Γ₂ : List (Formula I Atom)) (G : Option (Formula I Atom))
      (hC : List.AllHasFunctorialAxiom sig .C Δ) :
      AssocLNSRuleSchema sig
        ⟨[.single ⟨Γ₁ ++ Δ ++ Δ ++ Γ₂, G⟩], .single ⟨Γ₁ ++ Δ ++ Γ₂, G⟩⟩
  /-- Schema for `weakening`. -/
  | weakening (Γ₁ Δ Γ₂ : List (Formula I Atom)) (G : Option (Formula I Atom))
      (hW : List.AllHasFunctorialAxiom sig .W Δ) :
      AssocLNSRuleSchema sig ⟨[.single ⟨Γ₁ ++ Γ₂, G⟩], .single ⟨Γ₁ ++ Δ ++ Γ₂, G⟩⟩
  /-- Schema for `exchange1`. -/
  | exchange1 (Γ₁ Δ₁ Δ₂ Γ₂ : List (Formula I Atom)) (G : Option (Formula I Atom))
      (hE : List.AllHasFunctorialAxiom sig .E Δ₁) :
      AssocLNSRuleSchema sig
        ⟨[.single ⟨Γ₁ ++ Δ₂ ++ Δ₁ ++ Γ₂, G⟩], .single ⟨Γ₁ ++ Δ₁ ++ Δ₂ ++ Γ₂, G⟩⟩
  /-- Schema for `exchange2`. -/
  | exchange2 (Γ₁ Δ₁ Δ₂ Γ₂ : List (Formula I Atom)) (G : Option (Formula I Atom))
      (hE : List.AllHasFunctorialAxiom sig .E Δ₂) :
      AssocLNSRuleSchema sig
        ⟨[.single ⟨Γ₁ ++ Δ₂ ++ Δ₁ ++ Γ₂, G⟩], .single ⟨Γ₁ ++ Δ₁ ++ Δ₂ ++ Γ₂, G⟩⟩
  /-- Schema for `bangR`. -/
  | bangR (Γ : List (Formula I Atom)) (i : I) (F : Formula I Atom) :
      AssocLNSRuleSchema sig
        ⟨[.nest ⟨Γ, none⟩ (.unfinished, i) (.single ⟨[], some F⟩)],
         .single ⟨Γ, some (.bang i F)⟩⟩
  /-- Schema for `bangK`. -/
  | bangK (Γ Δ : List (Formula I Atom)) (i j : I) (F : Formula I Atom)
      (G H : Option (Formula I Atom)) (hj : j ∈ upset i) :
      AssocLNSRuleSchema sig
        ⟨[.nest ⟨Γ, G⟩ (.unfinished, i) (.single ⟨F :: Δ, H⟩)],
         .nest ⟨Γ ++ [.bang j F], G⟩ (.unfinished, i) (.single ⟨Δ, H⟩)⟩
  /-- Schema for `bang4`. -/
  | bang4 (Γ Δ : List (Formula I Atom)) (i j : I) (F : Formula I Atom)
      (G H : Option (Formula I Atom)) (hj : j ∈ sig.upsetFour i) :
      AssocLNSRuleSchema sig
        ⟨[.nest ⟨Γ, G⟩ (.unfinished, i) (.single ⟨.bang j F :: Δ, H⟩)],
         .nest ⟨Γ ++ [.bang j F], G⟩ (.unfinished, i) (.single ⟨Δ, H⟩)⟩
  /-- Schema for `release`. -/
  | release (Δ : List (Formula I Atom)) (i : I) (G H : Option (Formula I Atom))
      (hempty : G = none ∨ H = none) :
      AssocLNSRuleSchema sig
        ⟨[.single ⟨Δ, H⟩], .nest ⟨[], G⟩ (.unfinished, i) (.single ⟨Δ, H⟩)⟩
  /-- Schema for `bangD`. -/
  | bangD (Γ : List (Formula I Atom)) (i : I) (F : Formula I Atom)
      (G : Option (Formula I Atom)) (hD : FunctorialAxiom.D ∈ sig.axioms i) :
      AssocLNSRuleSchema sig
        ⟨[.nest ⟨Γ, G⟩ (.unfinished, i) (.single ⟨[F], none⟩)],
         .single ⟨Γ ++ [.bang i F], G⟩⟩
  /-- Schema for `bangT`. -/
  | bangT (Γ₁ Γ₂ : List (Formula I Atom)) (i : I) (F : Formula I Atom)
      (G : Option (Formula I Atom)) (hT : FunctorialAxiom.T ∈ sig.axioms i) :
      AssocLNSRuleSchema sig
        ⟨[.single ⟨Γ₁ ++ [F] ++ Γ₂, G⟩], .single ⟨Γ₁ ++ [.bang i F] ++ Γ₂, G⟩⟩

/-- Every rule schema in `AssocLNSRuleSchema sig` satisfies the end-active condition of
Definition 3 (`def:end-active`, `main.tex:614-620`) whenever `rightSuffix = none`. -/
theorem assocLNSRuleSchemas_endActive_bound {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I}
    {s : LNSRuleSchema (AssocSeq I Atom) (NestLabel I)} (hs : AssocLNSRuleSchema sig s)
    (lp : Option (AssocLNS I Atom × NestLabel I)) :
    (LNSRuleApp.mk s lp none).IsEndActive := by
  rw [LNSRuleApp.isEndActive_iff]
  cases hs <;> refine ⟨rfl, ?_, ?_⟩ <;> simp

/-- Every `AssocLNSProof sig G` derivation is an end-active derivation in the sense of
Definition 3 (`def:end-active`, `main.tex:614-620, 669`). -/
theorem assocLNS_is_endActive {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {G : AssocLNS I Atom}
    (h : AssocLNSProof sig G) :
    EndActiveDerivable {s | AssocLNSRuleSchema sig s} G := by
  induction h with
  | init A =>
    exact EndActiveDerivable.of_schema0 (AssocLNSRuleSchema.init (sig := sig) A)
      (assocLNSRuleSchemas_endActive_bound (AssocLNSRuleSchema.init (sig := sig) A) none)
  | oneR =>
    exact EndActiveDerivable.of_schema0 (AssocLNSRuleSchema.oneR (sig := sig))
      (assocLNSRuleSchemas_endActive_bound (AssocLNSRuleSchema.oneR (sig := sig)) none)
  | oneL _ ih =>
    exact EndActiveDerivable.of_schema1 (AssocLNSRuleSchema.oneL (sig := sig) _ _ _)
      (assocLNSRuleSchemas_endActive_bound (AssocLNSRuleSchema.oneL (sig := sig) _ _ _) none) ih
  | zeroL Γ₁ Γ₂ G =>
    exact EndActiveDerivable.of_schema0 (AssocLNSRuleSchema.zeroL (sig := sig) Γ₁ Γ₂ G)
      (assocLNSRuleSchemas_endActive_bound (AssocLNSRuleSchema.zeroL (sig := sig) Γ₁ Γ₂ G) none)
  | tensorL _ ih =>
    exact EndActiveDerivable.of_schema1 (AssocLNSRuleSchema.tensorL (sig := sig) _ _ _ _ _)
      (assocLNSRuleSchemas_endActive_bound
        (AssocLNSRuleSchema.tensorL (sig := sig) _ _ _ _ _) none) ih
  | tensorR _ _ ih₁ ih₂ =>
    exact EndActiveDerivable.of_schema2 (AssocLNSRuleSchema.tensorR (sig := sig) _ _ _ _)
      (assocLNSRuleSchemas_endActive_bound
        (AssocLNSRuleSchema.tensorR (sig := sig) _ _ _ _) none) ih₁ ih₂
  | limpR _ ih =>
    exact EndActiveDerivable.of_schema1 (AssocLNSRuleSchema.limpR (sig := sig) _ _ _)
      (assocLNSRuleSchemas_endActive_bound (AssocLNSRuleSchema.limpR (sig := sig) _ _ _) none) ih
  | limpL _ _ ih₁ ih₂ =>
    exact EndActiveDerivable.of_schema2 (AssocLNSRuleSchema.limpL (sig := sig) _ _ _ _ _ _)
      (assocLNSRuleSchemas_endActive_bound
        (AssocLNSRuleSchema.limpL (sig := sig) _ _ _ _ _ _) none) ih₁ ih₂
  | blaR _ ih =>
    exact EndActiveDerivable.of_schema1 (AssocLNSRuleSchema.blaR (sig := sig) _ _ _)
      (assocLNSRuleSchemas_endActive_bound (AssocLNSRuleSchema.blaR (sig := sig) _ _ _) none) ih
  | blaL _ _ ih₁ ih₂ =>
    exact EndActiveDerivable.of_schema2 (AssocLNSRuleSchema.blaL (sig := sig) _ _ _ _ _ _)
      (assocLNSRuleSchemas_endActive_bound
        (AssocLNSRuleSchema.blaL (sig := sig) _ _ _ _ _ _) none) ih₁ ih₂
  | withL1 _ ih =>
    exact EndActiveDerivable.of_schema1 (AssocLNSRuleSchema.withL1 (sig := sig) _ _ _ _ _)
      (assocLNSRuleSchemas_endActive_bound
        (AssocLNSRuleSchema.withL1 (sig := sig) _ _ _ _ _) none) ih
  | withL2 _ ih =>
    exact EndActiveDerivable.of_schema1 (AssocLNSRuleSchema.withL2 (sig := sig) _ _ _ _ _)
      (assocLNSRuleSchemas_endActive_bound
        (AssocLNSRuleSchema.withL2 (sig := sig) _ _ _ _ _) none) ih
  | withR _ _ ih₁ ih₂ =>
    exact EndActiveDerivable.of_schema2 (AssocLNSRuleSchema.withR (sig := sig) _ _ _)
      (assocLNSRuleSchemas_endActive_bound
        (AssocLNSRuleSchema.withR (sig := sig) _ _ _) none) ih₁ ih₂
  | oplusL _ _ ih₁ ih₂ =>
    exact EndActiveDerivable.of_schema2 (AssocLNSRuleSchema.oplusL (sig := sig) _ _ _ _ _)
      (assocLNSRuleSchemas_endActive_bound
        (AssocLNSRuleSchema.oplusL (sig := sig) _ _ _ _ _) none) ih₁ ih₂
  | oplusR1 _ ih =>
    exact EndActiveDerivable.of_schema1 (AssocLNSRuleSchema.oplusR1 (sig := sig) _ _ _)
      (assocLNSRuleSchemas_endActive_bound
        (AssocLNSRuleSchema.oplusR1 (sig := sig) _ _ _) none) ih
  | oplusR2 _ ih =>
    exact EndActiveDerivable.of_schema1 (AssocLNSRuleSchema.oplusR2 (sig := sig) _ _ _)
      (assocLNSRuleSchemas_endActive_bound
        (AssocLNSRuleSchema.oplusR2 (sig := sig) _ _ _) none) ih
  | contraction hC _ ih =>
    exact EndActiveDerivable.of_schema1 (.contraction _ _ _ _ hC)
      (assocLNSRuleSchemas_endActive_bound (.contraction _ _ _ _ hC) none) ih
  | weakening hW _ ih =>
    exact EndActiveDerivable.of_schema1 (.weakening _ _ _ _ hW)
      (assocLNSRuleSchemas_endActive_bound (.weakening _ _ _ _ hW) none) ih
  | exchange1 hE _ ih =>
    exact EndActiveDerivable.of_schema1 (.exchange1 _ _ _ _ _ hE)
      (assocLNSRuleSchemas_endActive_bound (.exchange1 _ _ _ _ _ hE) none) ih
  | exchange2 hE _ ih =>
    exact EndActiveDerivable.of_schema1 (.exchange2 _ _ _ _ _ hE)
      (assocLNSRuleSchemas_endActive_bound (.exchange2 _ _ _ _ _ hE) none) ih
  | bangR _ ih =>
    exact EndActiveDerivable.of_schema1 (AssocLNSRuleSchema.bangR (sig := sig) _ _ _)
      (assocLNSRuleSchemas_endActive_bound (AssocLNSRuleSchema.bangR (sig := sig) _ _ _) none) ih
  | bangK hj _ ih =>
    exact EndActiveDerivable.of_schema1 (AssocLNSRuleSchema.bangK (sig := sig) _ _ _ _ _ _ _ hj)
      (assocLNSRuleSchemas_endActive_bound
        (AssocLNSRuleSchema.bangK (sig := sig) _ _ _ _ _ _ _ hj) none) ih
  | bang4 hj _ ih =>
    exact EndActiveDerivable.of_schema1 (.bang4 _ _ _ _ _ _ _ hj)
      (assocLNSRuleSchemas_endActive_bound (.bang4 _ _ _ _ _ _ _ hj) none) ih
  | release hempty _ ih =>
    exact EndActiveDerivable.of_schema1 (AssocLNSRuleSchema.release (sig := sig) _ _ _ _ hempty)
      (assocLNSRuleSchemas_endActive_bound
        (AssocLNSRuleSchema.release (sig := sig) _ _ _ _ hempty) none) ih
  | bangD hD _ ih =>
    exact EndActiveDerivable.of_schema1 (.bangD _ _ _ _ hD)
      (assocLNSRuleSchemas_endActive_bound (.bangD _ _ _ _ hD) none) ih
  | bangT hT _ ih =>
    exact EndActiveDerivable.of_schema1 (.bangT _ _ _ _ _ hT)
      (assocLNSRuleSchemas_endActive_bound (.bangT _ _ _ _ _ hT) none) ih

/-! ## Order Preservation Across Unfinished Nestings (`main.tex:683`) -/

/-- Pointwise lifting relation `AssocLiftRel sig i Γ Γ'` describing valid lifts of an antecedent
list `Γ` across `\\ⁱ` via `!ⁱ_k` (stripping `!ʲ` when `j ∈ ↑(i)`) and `!ⁱ_4` (preserving `!ʲ`
when `j ∈ ↑⁴(i)`), maintaining exact left-to-right order (`main.tex:671-683`). -/
inductive AssocLiftRel {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (i : I) :
    List (Formula I Atom) → List (Formula I Atom) → Prop where
  /-- Empty list lifts to empty list. -/
  | nil : AssocLiftRel sig i [] []
  /-- Append a formula lifted via `!ⁱ_k` (`j ∈ ↑(i)`). -/
  | snocK {Γ Γ' : List (Formula I Atom)} {j : I} {F : Formula I Atom}
      (hrest : AssocLiftRel sig i Γ Γ') (hj : j ∈ upset i) :
      AssocLiftRel sig i (Γ ++ [.bang j F]) (Γ' ++ [F])
  /-- Append a formula lifted via `!ⁱ_4` (`j ∈ ↑⁴(i)`). -/
  | snoc4 {Γ Γ' : List (Formula I Atom)} {j : I} {F : Formula I Atom}
      (hrest : AssocLiftRel sig i Γ Γ') (hj : j ∈ sig.upsetFour i) :
      AssocLiftRel sig i (Γ ++ [.bang j F]) (Γ' ++ [.bang j F])

/-- Order preservation (`main.tex:683`): lifting `Γ` into `Δ` across `\\ⁱ` via `!ⁱ_k` and `!ⁱ_4`
places the lifted formulas `Γ'` in front of `Δ` in the exact original left-to-right order. -/
theorem assocLNS_lift_order_preserving {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I} {Γ Γ' Δ : List (Formula I Atom)}
    {G H : Option (Formula I Atom)}
    (hlift : AssocLiftRel sig i Γ Γ')
    (h : AssocLNSProof sig (.nest ⟨[], G⟩ (.unfinished, i) (.single ⟨Γ' ++ Δ, H⟩))) :
    AssocLNSProof sig (.nest ⟨Γ, G⟩ (.unfinished, i) (.single ⟨Δ, H⟩)) := by
  induction hlift generalizing Δ with
  | nil => simpa using h
  | snocK _ hj ih =>
    apply AssocLNSProof.bangK hj
    apply ih
    simpa [List.append_assoc] using h
  | snoc4 _ hj ih =>
    apply AssocLNSProof.bang4 hj
    apply ih
    simpa [List.append_assoc] using h

/-- Derived order-preserving functorial promotion in associative `LNS_Σ`. -/
theorem assocLNS_functorial_promotion {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I} {Γ Γ' : List (Formula I Atom)} {F : Formula I Atom}
    (hlift : AssocLiftRel sig i Γ Γ')
    (h : AssocLNSProof sig (.single ⟨Γ', some F⟩)) :
    AssocLNSProof sig (.single ⟨Γ, some (.bang i F)⟩) := by
  apply AssocLNSProof.bangR
  apply assocLNS_lift_order_preserving hlift
  simpa using AssocLNSProof.release (Or.inl rfl) h

/-! ## Modal, Substructural, and Preorder Axioms in Associative `LNS_Σ` -/

/-- Modal axiom `K`: `!ⁱ(F ⊸ G) ⊸ !ⁱ F ⊸ !ⁱ G` holds unconditionally in associative `LNS_Σ`
(`main.tex:497, 651`). -/
theorem assocLNS_axiom_K {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (i : I) (F G : Formula I Atom) :
    AssocLNSProof sig (.single ⟨[], some (.limp (.bang i (.limp F G))
      (.limp (.bang i F) (.bang i G)))⟩) := by
  apply AssocLNSProof.limpR
  apply AssocLNSProof.limpR
  apply AssocLNSProof.bangR
  have h1 : AssocLNSProof sig (.nest ⟨[.bang i F] ++ [.bang i (.limp F G)], none⟩
      (.unfinished, i) (.single ⟨[], some G⟩)) := by
    apply AssocLNSProof.bangK (self_mem_upset i)
    have h2 : AssocLNSProof sig (.nest ⟨[] ++ [.bang i F], none⟩
        (.unfinished, i) (.single ⟨[.limp F G], some G⟩)) := by
      apply AssocLNSProof.bangK (self_mem_upset i)
      apply AssocLNSProof.release (Or.inl rfl)
      have h3 : AssocLNSProof sig (.single ⟨[] ++ [F] ++ [.limp F G] ++ [], some G⟩) :=
        AssocLNSProof.limpL (AssocLNSProof.init F) (by simpa using AssocLNSProof.init G)
      simpa using h3
    simpa using h2
  simpa using h1

/-- Modal axiom `T`: `!ⁱ F ⊸ F` when `T ∈ f(i)` (`main.tex:499, 681`). -/
theorem assocLNS_axiom_T {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hT : FunctorialAxiom.T ∈ sig.axioms i)
    (F : Formula I Atom) :
    AssocLNSProof sig (.single ⟨[], some (.limp (.bang i F) F)⟩) := by
  apply AssocLNSProof.limpR
  have h1 : AssocLNSProof sig (.single ⟨[] ++ [.bang i F] ++ [], some F⟩) :=
    AssocLNSProof.bangT hT (by simpa using AssocLNSProof.init F)
  simpa using h1

/-- Modal axiom `4`: `!ⁱ F ⊸ !ⁱ !ⁱ F` when `4 ∈ f(i)` (`main.tex:499, 676`). -/
theorem assocLNS_axiom_4 {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (h4 : FunctorialAxiom.Four ∈ sig.axioms i)
    (F : Formula I Atom) :
    AssocLNSProof sig (.single ⟨[], some (.limp (.bang i F) (.bang i (.bang i F)))⟩) := by
  apply AssocLNSProof.limpR
  apply AssocLNSProof.bangR
  have h1 : AssocLNSProof sig (.nest ⟨[] ++ [.bang i F], none⟩
      (.unfinished, i) (.single ⟨[], some (.bang i F)⟩)) := by
    apply AssocLNSProof.bang4 (FunctorialSignature.mem_upsetFour_iff.mpr ⟨le_refl i, h4⟩)
    exact AssocLNSProof.release (Or.inl rfl) (AssocLNSProof.init (.bang i F))
  simpa using h1

/-- Modal axiom `D` (consistency form): `!ⁱ 0 ⊸ G` when `D ∈ f(i)` (`main.tex:678`). -/
theorem assocLNS_axiom_D_zero {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hD : FunctorialAxiom.D ∈ sig.axioms i)
    (G : Formula I Atom) :
    AssocLNSProof sig (.single ⟨[], some (.limp (.bang i .zero) G)⟩) := by
  apply AssocLNSProof.limpR
  have h1 : AssocLNSProof sig (.single ⟨[] ++ [.bang i .zero], some G⟩) := by
    apply AssocLNSProof.bangD hD
    apply AssocLNSProof.release (Or.inr rfl)
    simpa using AssocLNSProof.zeroL (sig := sig) [] [] none
  simpa using h1

/-- Modal axiom `D` (intuitionistic seriality form): `!ⁱ(F ⊸ 0) ⊸ !ⁱ F ⊸ 0` when `D ∈ f(i)`
(`main.tex:498, 678`), proved without exchange `E`. -/
theorem assocLNS_axiom_D_neg {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hD : FunctorialAxiom.D ∈ sig.axioms i)
    (F : Formula I Atom) :
    AssocLNSProof sig (.single ⟨[], some (.limp (.bang i (.limp F .zero))
      (.limp (.bang i F) .zero))⟩) := by
  apply AssocLNSProof.limpR
  apply AssocLNSProof.limpR
  have h1 : AssocLNSProof sig (.single ⟨[.bang i F] ++ [.bang i (.limp F .zero)], some .zero⟩) := by
    apply AssocLNSProof.bangD hD
    have h2 : AssocLNSProof sig (.nest ⟨[] ++ [.bang i F], some .zero⟩
        (.unfinished, i) (.single ⟨[.limp F .zero], none⟩)) := by
      apply AssocLNSProof.bangK (self_mem_upset i)
      apply AssocLNSProof.release (Or.inr rfl)
      have h3 : AssocLNSProof sig (.single ⟨[] ++ [F] ++ [.limp F .zero] ++ [], none⟩) :=
        AssocLNSProof.limpL (AssocLNSProof.init F)
          (by simpa using AssocLNSProof.zeroL (sig := sig) [] [] none)
      simpa using h3
    simpa using h2
  simpa using h1

/-- Substructural axiom `C`: `!ⁱ F ⊸ !ⁱ F ⊗ !ⁱ F` when `C ∈ f(i)` (`main.tex:482`). -/
theorem assocLNS_axiom_C {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hC : FunctorialAxiom.C ∈ sig.axioms i)
    (F : Formula I Atom) :
    AssocLNSProof sig (.single ⟨[], some (.limp (.bang i F)
      (.tensor (.bang i F) (.bang i F)))⟩) := by
  apply AssocLNSProof.limpR
  have h1 : AssocLNSProof sig
      (.single ⟨[] ++ [.bang i F] ++ [], some (.tensor (.bang i F) (.bang i F))⟩) := by
    apply AssocLNSProof.contraction (List.allHasFunctorialAxiom_singleton_bang hC)
    simpa using AssocLNSProof.tensorR (AssocLNSProof.init (.bang i F))
      (AssocLNSProof.init (.bang i F))
  simpa using h1

/-- Substructural axiom `W`: `!ⁱ F ⊸ 1` when `W ∈ f(i)` (`main.tex:483`). -/
theorem assocLNS_axiom_W {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hW : FunctorialAxiom.W ∈ sig.axioms i)
    (F : Formula I Atom) :
    AssocLNSProof sig (.single ⟨[], some (.limp (.bang i F) .one)⟩) := by
  apply AssocLNSProof.limpR
  have h1 : AssocLNSProof sig (.single ⟨[] ++ [.bang i F] ++ [], some .one⟩) :=
    AssocLNSProof.weakening (List.allHasFunctorialAxiom_singleton_bang hW) AssocLNSProof.oneR
  simpa using h1

/-- Substructural axiom `E` (forward): `(!ⁱ F) ⊗ G ⊸ G ⊗ (!ⁱ F)` when `E ∈ f(i)`
(`main.tex:484`). -/
theorem assocLNS_axiom_E_fwd {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hE : FunctorialAxiom.E ∈ sig.axioms i)
    (F G : Formula I Atom) :
    AssocLNSProof sig (.single ⟨[], some (.limp (.tensor (.bang i F) G)
      (.tensor G (.bang i F)))⟩) := by
  apply AssocLNSProof.limpR
  have h1 : AssocLNSProof sig
      (.single ⟨[] ++ [.tensor (.bang i F) G] ++ [], some (.tensor G (.bang i F))⟩) := by
    apply AssocLNSProof.tensorL
    have h2 : AssocLNSProof sig
        (.single ⟨[] ++ [.bang i F] ++ [G] ++ [], some (.tensor G (.bang i F))⟩) := by
      apply AssocLNSProof.exchange1 (List.allHasFunctorialAxiom_singleton_bang hE)
      simpa using AssocLNSProof.tensorR (AssocLNSProof.init G) (AssocLNSProof.init (.bang i F))
    simpa using h2
  simpa using h1

/-- Substructural axiom `E` (backward): `G ⊗ (!ⁱ F) ⊸ (!ⁱ F) ⊗ G` when `E ∈ f(i)`
(`main.tex:484`). -/
theorem assocLNS_axiom_E_bwd {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {i : I} (hE : FunctorialAxiom.E ∈ sig.axioms i)
    (F G : Formula I Atom) :
    AssocLNSProof sig (.single ⟨[], some (.limp (.tensor G (.bang i F))
      (.tensor (.bang i F) G))⟩) := by
  apply AssocLNSProof.limpR
  have h1 : AssocLNSProof sig
      (.single ⟨[] ++ [.tensor G (.bang i F)] ++ [], some (.tensor (.bang i F) G)⟩) := by
    apply AssocLNSProof.tensorL
    have h2 : AssocLNSProof sig
        (.single ⟨[] ++ [G] ++ [.bang i F] ++ [], some (.tensor (.bang i F) G)⟩) := by
      apply AssocLNSProof.exchange2 (List.allHasFunctorialAxiom_singleton_bang hE)
      simpa using AssocLNSProof.tensorR (AssocLNSProof.init (.bang i F)) (AssocLNSProof.init G)
    simpa using h2
  simpa using h1

/-- Full associativity (forward): `A ⊗ (B ⊗ C) ⊸ (A ⊗ B) ⊗ C` holds in associative `LNS_Σ`
because list contexts are flat (`main.tex:653`). -/
theorem assocLNS_associativity_fwd {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (A B C : Formula I Atom) :
    AssocLNSProof sig (.single ⟨[], some (.limp (.tensor A (.tensor B C))
      (.tensor (.tensor A B) C))⟩) := by
  apply AssocLNSProof.limpR
  have h1 : AssocLNSProof sig
      (.single ⟨[] ++ [.tensor A (.tensor B C)] ++ [], some (.tensor (.tensor A B) C)⟩) := by
    apply AssocLNSProof.tensorL
    have h2 : AssocLNSProof sig
        (.single ⟨[A] ++ [.tensor B C] ++ [], some (.tensor (.tensor A B) C)⟩) := by
      apply AssocLNSProof.tensorL
      simpa using AssocLNSProof.tensorR
        (AssocLNSProof.tensorR (AssocLNSProof.init A) (AssocLNSProof.init B))
        (AssocLNSProof.init C)
    simpa using h2
  simpa using h1

/-- Full associativity (backward): `(A ⊗ B) ⊗ C ⊸ A ⊗ (B ⊗ C)` holds in associative `LNS_Σ`
(`main.tex:653`). -/
theorem assocLNS_associativity_bwd {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) (A B C : Formula I Atom) :
    AssocLNSProof sig (.single ⟨[], some (.limp (.tensor (.tensor A B) C)
      (.tensor A (.tensor B C)))⟩) := by
  apply AssocLNSProof.limpR
  have h1 : AssocLNSProof sig
      (.single ⟨[] ++ [.tensor (.tensor A B) C] ++ [], some (.tensor A (.tensor B C))⟩) := by
    apply AssocLNSProof.tensorL
    have h2 : AssocLNSProof sig
        (.single ⟨[] ++ [.tensor A B] ++ [C], some (.tensor A (.tensor B C))⟩) := by
      apply AssocLNSProof.tensorL
      simpa using AssocLNSProof.tensorR
        (AssocLNSProof.init A)
        (AssocLNSProof.tensorR (AssocLNSProof.init B) (AssocLNSProof.init C))
    simpa using h2
  simpa using h1

/-- Preorder monotonicity in associative `LNS_Σ`: `a ≤ b → ⊢ !ᵇ F ⇒ !ᵃ F` (`main.tex:462`). -/
theorem assocLNS_bang_mono {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {a b : I} (hab : a ≤ b) (F : Formula I Atom) :
    AssocLNSProof sig (.single ⟨[.bang b F], some (.bang a F)⟩) := by
  apply AssocLNSProof.bangR
  have h1 : AssocLNSProof sig
      (.nest ⟨[] ++ [.bang b F], none⟩ (.unfinished, a) (.single ⟨[], some F⟩)) := by
    apply AssocLNSProof.bangK (mem_upset_iff.mpr hab)
    exact AssocLNSProof.release (Or.inl rfl) (AssocLNSProof.init F)
  simpa using h1

/-- Implicational preorder monotonicity in associative `LNS_Σ`: `a ≤ b → ⊢ !ᵇ F ⊸ !ᵃ F`. -/
theorem assocLNS_bang_mono_limp {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I) {a b : I} (hab : a ≤ b) (F : Formula I Atom) :
    AssocLNSProof sig (.single ⟨[], some (.limp (.bang b F) (.bang a F))⟩) := by
  apply AssocLNSProof.limpR
  exact assocLNS_bang_mono sig hab F

/-! ## Faithful Embedding from `acLL` into Associative `LNS_Σ` -/

private lemma assocLNS_weaken_upset_tree {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I}
    {t : NonEmptyTree (Formula I Atom)} {Γ' : TreeCtx (Formula I Atom)}
    (hres : NonEmptyTree.UpsetRestrict sig.toSubexpSignature i t Γ') :
    ∀ {L R : List (Formula I Atom)} {G : Option (Formula I Atom)},
      AssocLNSProof sig (.single ⟨L ++ Γ'.leaves ++ R, G⟩) →
      AssocLNSProof sig (.single ⟨L ++ t.leaves ++ R, G⟩) := by
  induction hres with
  | keep _ =>
    intro L R G h
    simpa using h
  | drop _ hw =>
    intro L R G h
    have hw' : FunctorialAxiom.W ∈ sig.axioms _ :=
      (FunctorialSignature.mem_toSubexpSignature_axioms sig _ .W).mp hw
    simpa using AssocLNSProof.weakening (List.allHasFunctorialAxiom_singleton_bang hw')
      (by simpa using h)
  | @node l r l' r' hl hr ihl ihr =>
    intro L R G h
    simp only [NonEmptyTree.leaves_node, TreeCtx.leaves_mkNode] at h ⊢
    have h1 : AssocLNSProof sig (.single ⟨(L ++ l'.leaves) ++ r.leaves ++ R, G⟩) := by
      apply ihr
      simpa [List.append_assoc] using h
    have h2 : AssocLNSProof sig (.single ⟨L ++ l.leaves ++ (r.leaves ++ R), G⟩) := by
      apply ihl
      simpa [List.append_assoc] using h1
    simpa [List.append_assoc] using h2

private lemma assocLiftRel_append {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {i : I} {Γ₁ Γ₁' Γ₂ Γ₂' : List (Formula I Atom)}
    (h₁ : AssocLiftRel sig i Γ₁ Γ₁') (h₂ : AssocLiftRel sig i Γ₂ Γ₂') :
    AssocLiftRel sig i (Γ₁ ++ Γ₂) (Γ₁' ++ Γ₂') := by
  induction h₂ with
  | nil => simpa using h₁
  | snocK _ hj ih =>
    simpa [List.append_assoc] using AssocLiftRel.snocK ih hj
  | snoc4 _ hj ih =>
    simpa [List.append_assoc] using AssocLiftRel.snoc4 ih hj

private lemma assocLiftRel_of_upset_self {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} (h4 : ∀ k : I, FunctorialAxiom.Four ∈ sig.axioms k)
    {i : I} {Γ : TreeCtx (Formula I Atom)}
    (hall : TreeCtx.AllLeaves (fun F ↦ ∃ j A, F = .bang j A ∧ i ≤ j) Γ) :
    AssocLiftRel sig i Γ.leaves Γ.leaves := by
  cases Γ with
  | none => simpa using AssocLiftRel.nil (sig := sig) (i := i)
  | some t =>
    rw [TreeCtx.allLeaves_some] at hall
    rw [TreeCtx.leaves_some]
    induction t with
    | leaf F =>
      rw [NonEmptyTree.allLeaves_leaf] at hall
      rcases hall with ⟨j, A, rfl, hij⟩
      simpa using AssocLiftRel.snoc4 (AssocLiftRel.nil (sig := sig) (i := i))
        (FunctorialSignature.mem_upsetFour_iff.mpr ⟨hij, h4 j⟩)
    | node l r ihl ihr =>
      rw [NonEmptyTree.allLeaves_node_iff] at hall
      rw [NonEmptyTree.leaves_node]
      exact assocLiftRel_append (ihl hall.1) (ihr hall.2)

private lemma allHasSubexp_to_listHasFunctorial {I : Type u} [Preorder I] {Atom : Type v}
    {sig : FunctorialSignature I} {a : SubexpAxiom} {Δ : TreeCtx (Formula I Atom)}
    (h : TreeCtx.AllHasSubexpAxiom sig.toSubexpSignature a Δ) :
    List.AllHasFunctorialAxiom sig a.toFunctorial Δ.leaves := by
  intro F hF
  have hx := (TreeCtx.allHasSubexpAxiom_iff_forall_mem_leaves _ _ _).mp h F hF
  rcases (Formula.hasSubexpAxiom_iff _ _ _).mp hx with ⟨j, A, rfl, ha⟩
  rw [Formula.hasFunctorialAxiom_bang]
  exact (FunctorialSignature.mem_toSubexpSignature_axioms sig j a).mp ha

/-- Faithful flattening embedding from `acLL` into associative `LNS_Σ`: whenever a functorial
signature assumes `T` and `4` for every label (the standard `LL` exponential assumptions,
`main.tex:478-479`), every `acLL` derivation `Γ ⇒ F` translates to an associative `LNS_Σ`
derivation `Γ.leaves ⇒ F`. -/
theorem acLL_to_assocLNS {I : Type u} [Preorder I] {Atom : Type v}
    (sig : FunctorialSignature I)
    (hT : ∀ i : I, FunctorialAxiom.T ∈ sig.axioms i)
    (h4 : ∀ i : I, FunctorialAxiom.Four ∈ sig.axioms i)
    {seq : AcLLSeq I Atom} (h : AcLLProof sig.toSubexpSignature seq) :
    AssocLNSProof sig (.single ⟨seq.lhs.leaves, some seq.rhs⟩) := by
  induction h with
  | init A => simpa using AssocLNSProof.init (sig := sig) A
  | oneR => simpa using AssocLNSProof.oneR (sig := sig)
  | @oneL c G _ ih =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih ⊢
    simpa [List.append_assoc] using AssocLNSProof.oneL (by simpa using ih)
  | zeroL c G =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr]
    simpa using AssocLNSProof.zeroL (sig := sig) l r (some G)
  | @tensorL c A B G _ ih =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih ⊢
    simpa [List.append_assoc] using AssocLNSProof.tensorL (by simpa [List.append_assoc] using ih)
  | tensorR _ _ ih₁ ih₂ =>
    rw [TreeCtx.leaves_mkNode]
    exact AssocLNSProof.tensorR ih₁ ih₂
  | limpR _ ih =>
    apply AssocLNSProof.limpR
    simpa using ih
  | @limpL c Δ A B G _ _ ih₁ ih₂ =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih₂ ⊢
    have h1 := AssocLNSProof.limpL ih₁ (by simpa using ih₂)
    simpa [TreeCtx.leaves_mkNode, List.append_assoc] using h1
  | blaR _ ih =>
    apply AssocLNSProof.blaR
    simpa using ih
  | @blaL c Δ A B G _ _ ih₁ ih₂ =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih₂ ⊢
    have h1 := AssocLNSProof.blaL ih₁ (by simpa using ih₂)
    simpa [TreeCtx.leaves_mkNode, List.append_assoc] using h1
  | @withL1 c A B G _ ih =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih ⊢
    simpa using AssocLNSProof.withL1 (by simpa using ih)
  | @withL2 c A B G _ ih =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih ⊢
    simpa using AssocLNSProof.withL2 (by simpa using ih)
  | withR _ _ ih₁ ih₂ => exact AssocLNSProof.withR ih₁ ih₂
  | @oplusL c A B G _ _ ih₁ ih₂ =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih₁ ih₂ ⊢
    simpa using AssocLNSProof.oplusL (by simpa using ih₁) (by simpa using ih₂)
  | oplusR1 _ ih => exact AssocLNSProof.oplusR1 ih
  | oplusR2 _ ih => exact AssocLNSProof.oplusR2 ih
  | @bangL c i A G _ ih =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih ⊢
    simpa using AssocLNSProof.bangT (hT i) (by simpa using ih)
  | @bangR Γ Γ' i F hres _ ih =>
    have hAllSurv : TreeCtx.AllLeaves (fun G ↦ ∃ j A, G = .bang j A ∧ i ≤ j) Γ' := by
      have h1 := hres.allLeaves_of (P := fun _ ↦ True) (by
        rw [TreeCtx.allLeaves_iff_forall_mem_leaves]
        intro _ _; trivial)
      rw [TreeCtx.allLeaves_iff_forall_mem_leaves] at h1 ⊢
      intro x hx
      exact (h1 x hx).2
    have hprom : AssocLNSProof sig (.single ⟨Γ'.leaves, some (.bang i F)⟩) :=
      assocLNS_functorial_promotion (assocLiftRel_of_upset_self h4 hAllSurv) ih
    cases hres with
    | none => exact hprom
    | some ht =>
      simpa using assocLNS_weaken_upset_tree ht (L := []) (R := []) (by simpa using hprom)
  | @contraction c Δ G hC _ ih =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih ⊢
    simpa [List.append_assoc] using
      AssocLNSProof.contraction (allHasSubexp_to_listHasFunctorial hC)
        (by simpa [TreeCtx.leaves_mkNode, List.append_assoc] using ih)
  | @weakening c Δ G hW _ ih =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih ⊢
    simpa [List.append_assoc] using
      AssocLNSProof.weakening (allHasSubexp_to_listHasFunctorial hW) (by simpa using ih)
  | @exchange1 c Δ₁ Δ₂ G hE _ ih =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih ⊢
    simpa [TreeCtx.leaves_mkNode, List.append_assoc] using
      AssocLNSProof.exchange1 (allHasSubexp_to_listHasFunctorial hE)
        (by simpa [TreeCtx.leaves_mkNode, List.append_assoc] using ih)
  | @exchange2 c Δ₁ Δ₂ G hE _ ih =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih ⊢
    simpa [TreeCtx.leaves_mkNode, List.append_assoc] using
      AssocLNSProof.exchange2 (allHasSubexp_to_listHasFunctorial hE)
        (by simpa [TreeCtx.leaves_mkNode, List.append_assoc] using ih)
  | @assoc1 c Δ₁ Δ₂ Δ₃ G _ _ ih =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih ⊢
    simpa [TreeCtx.leaves_mkNode, List.append_assoc] using ih
  | @assoc2 c Δ₁ Δ₂ Δ₃ G _ _ ih =>
    rcases c.leaves_fill_decomp with ⟨l, r, hlr⟩
    rw [hlr] at ih ⊢
    simpa [TreeCtx.leaves_mkNode, List.append_assoc] using ih

end Papers.arxiv_2404_11445
