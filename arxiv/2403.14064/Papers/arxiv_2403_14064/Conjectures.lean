module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Carneiro, "Lean4Lean: Verifying a
   Typechecker for Lean, in Lean", arXiv:2403.14064, https://arxiv.org/abs/2403.14064. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14064.Metatheory

/-!
# Conjectured Properties of the Typing Judgment (Section 2.4) and Non-Vacuity Witnesses

This module formalizes the three open conjectures and six proved corollaries of Section 2.4
(`main.tex:296-339`) of Mario Carneiro,
*Lean4Lean: Verifying a Typechecker for Lean, in Lean* (`arXiv:2403.14064`), strictly under
standard Lean axioms (keeping all open conjectures as explicit `Prop` predicates passed via
hypotheses, never as axioms):

- Conjecture 2.7 (`conj:IsDefEq.uniq`, `main.tex:300-302`): `UniqueTypingConjecture`.
- Corollary 2.8 (`main.tex:305-311`):
  1. `VEnv.IsDefEqU.trans` — transitivity of untyped definitional equality.
  2. `VEnv.isDefEq_iff` — equivalence with the two-judgment formulation.
  3. `VEnv.IsDefEqU.defeqDF` — untyped type conversion.
- Conjecture 2.9 (`conj:IsDefEqU.forallE_inv`, `main.tex:314-320`):
  `SortDefEqInvConjecture`, `ForallEDefEqInvConjecture`, `SortForallEDefEqInvConjecture`, and
  their conjunction `DefEqInversionConjecture`.
- Conjecture 2.10 (`conj:IsDefEqU.weakN_inv`, `main.tex:327-329`): `StrengtheningConjecture`.
- Corollary 2.11 (`main.tex:330-336`):
  1. `VEnv.IsDefEq.skips` — existence of a type not mentioning unused variables `Δ`.
  2. `VEnv.IsDefEq.weakN_iff` — typed strengthening equivalence.
  3. `VEnv.OnCtx.weakN_inv` — strengthening for well-formed contexts.
- Unconditional non-degenerate joint-hypothesis witnesses constructed via a universe-polymorphic
  identity definition `id.{u} : ∀ (A : Sort u), A → A` in a dependent context `A : Sort u, x : A`.
-/

public section

namespace Papers.arxiv_2403_14064

/-! ### Conjecture 2.7: Unique Typing (`conj:IsDefEq.uniq`, `main.tex:300-302`) -/

/-- **Conjecture 2.7** (`conj:IsDefEq.uniq`, Unique typing, `main.tex:300-302`): in a well-formed
context `Γ`, if `Γ ⊢ e : α` and `Γ ⊢ e : β`, then `Γ ⊢ α ≡ β : U_l` for some universe level `l`.
Formalized as an explicit `Prop` hypothesis (open conjecture, never an axiom). -/
def UniqueTypingConjecture (E : VEnv) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃Γ : List VExpr⦄ ⦃e α β : VExpr⦄,
    E.OnCtx n Γ → E.HasType n Γ e α → E.HasType n Γ e β →
    ∃ l, E.IsDefEq n Γ α β (.sort l)

/-- Characterization of `UniqueTypingConjecture`. -/
theorem uniqueTypingConjecture_iff {E : VEnv} :
    UniqueTypingConjecture E ↔
      ∀ ⦃n : ℕ⦄ ⦃Γ : List VExpr⦄ ⦃e α β : VExpr⦄,
        E.OnCtx n Γ → E.HasType n Γ e α → E.HasType n Γ e β →
        ∃ l, E.IsDefEq n Γ α β (.sort l) := by
  rfl

/-! ### Corollary 2.8: Consequences of Unique Typing (`main.tex:305-311`) -/

/-- **Corollary 2.8(1)** (`IsDefEqU.trans`, `main.tex:307`): assuming unique typing in a
well-formed context `Γ`, untyped definitional equality is transitive: if `Γ ⊢ e₁ ≡ e₂` and
`Γ ⊢ e₂ ≡ e₃`, then `Γ ⊢ e₁ ≡ e₃`. -/
theorem VEnv.IsDefEqU.trans {E : VEnv} {n : ℕ} {Γ : List VExpr} {e₁ e₂ e₃ : VExpr}
    (hUniq : UniqueTypingConjecture E) (hΓ : E.OnCtx n Γ)
    (h₁ : E.IsDefEqU n Γ e₁ e₂) (h₂ : E.IsDefEqU n Γ e₂ e₃) :
    E.IsDefEqU n Γ e₁ e₃ := by
  rcases (VEnv.isDefEqU_iff).mp h₁ with ⟨α, hα⟩
  rcases (VEnv.isDefEqU_iff).mp h₂ with ⟨β, hβ⟩
  rcases (uniqueTypingConjecture_iff.mp hUniq) hΓ hα.hasType_right hβ.hasType_left with ⟨_, hαβ⟩
  exact (VEnv.isDefEqU_iff).mpr ⟨β, (VEnv.IsDefEq.defeqDF hαβ hα).trans hβ⟩

/-- **Corollary 2.8(2)** (`isDefEq_iff`, `main.tex:308`): assuming unique typing in a well-formed
context `Γ`, `Γ ⊢ e ≡ e' : α` holds if and only if `Γ ⊢ e : α`, `Γ ⊢ e' : α`, and `Γ ⊢ e ≡ e'`. -/
theorem VEnv.isDefEq_iff {E : VEnv} {n : ℕ} {Γ : List VExpr} {e e' α : VExpr}
    (hUniq : UniqueTypingConjecture E) (hΓ : E.OnCtx n Γ) :
    E.IsDefEq n Γ e e' α ↔ E.HasType n Γ e α ∧ E.HasType n Γ e' α ∧ E.IsDefEqU n Γ e e' := by
  constructor
  · intro h
    exact ⟨h.hasType_left, h.hasType_right, h.isDefEqU⟩
  · rintro ⟨he, _, hu⟩
    rcases (VEnv.isDefEqU_iff).mp hu with ⟨β, hβ⟩
    rcases (uniqueTypingConjecture_iff.mp hUniq) hΓ hβ.hasType_left he with ⟨_, hβα⟩
    exact .defeqDF hβα hβ

/-- **Corollary 2.8(3)** (`IsDefEqU.defeqDF`, `main.tex:309`): assuming unique typing in an
ordered environment and well-formed context `Γ`, if `Γ ⊢ e ≡ e' : α` and `Γ ⊢ α ≡ β`, then
`Γ ⊢ e ≡ e' : β`. -/
theorem VEnv.IsDefEqU.defeqDF {E : VEnv} {n : ℕ} {Γ : List VExpr} {e e' α β : VExpr}
    (hE : E.Ordered) (hUniq : UniqueTypingConjecture E) (hΓ : E.OnCtx n Γ)
    (h : E.IsDefEq n Γ e e' α) (hαβ : E.IsDefEqU n Γ α β) :
    E.IsDefEq n Γ e e' β := by
  rcases (VEnv.isType_iff).mp (VEnv.IsDefEq.isType hE hΓ h) with ⟨l, hα_sort⟩
  rcases (VEnv.isDefEqU_iff).mp hαβ with ⟨γ, hγ⟩
  rcases (uniqueTypingConjecture_iff.mp hUniq) hΓ hγ.hasType_left hα_sort with ⟨_, hγ_sort⟩
  exact .defeqDF (.defeqDF hγ_sort hγ) h

/-! ### Conjecture 2.9: Definitional Inversion (`conj:IsDefEqU.forallE_inv`, `main.tex:314-320`) -/

/-- **Conjecture 2.9(1)** (`IsDefEqU.sort_inv`, `main.tex:316`): if `Γ ⊢ U_{l₁} ≡ U_{l₂}`, then
`l₁ ≡ l₂`. Formalized as an explicit `Prop` predicate (open conjecture). -/
def SortDefEqInvConjecture (E : VEnv) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃Γ : List VExpr⦄ ⦃l₁ l₂ : VLevel⦄,
    E.OnCtx n Γ → E.IsDefEqU n Γ (.sort l₁) (.sort l₂) → l₁.Equiv l₂

/-- Characterization of `SortDefEqInvConjecture`. -/
theorem sortDefEqInvConjecture_iff {E : VEnv} :
    SortDefEqInvConjecture E ↔
      ∀ ⦃n : ℕ⦄ ⦃Γ : List VExpr⦄ ⦃l₁ l₂ : VLevel⦄,
        E.OnCtx n Γ → E.IsDefEqU n Γ (.sort l₁) (.sort l₂) → l₁.Equiv l₂ := by
  rfl

/-- **Conjecture 2.9(2)** (`IsDefEqU.forallE_inv`, `main.tex:317`): if
`Γ ⊢ (∀ x : α. β) ≡ (∀ x : α'. β')`, then `Γ ⊢ α ≡ α'` and `Γ, x : α ⊢ β ≡ β'`.
Formalized as an explicit `Prop` predicate (open conjecture). -/
def ForallEDefEqInvConjecture (E : VEnv) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃Γ : List VExpr⦄ ⦃α α' β β' : VExpr⦄,
    E.OnCtx n Γ → E.IsDefEqU n Γ (.forallE α β) (.forallE α' β') →
    E.IsDefEqU n Γ α α' ∧ E.IsDefEqU n (α :: Γ) β β'

/-- Characterization of `ForallEDefEqInvConjecture`. -/
theorem forallEDefEqInvConjecture_iff {E : VEnv} :
    ForallEDefEqInvConjecture E ↔
      ∀ ⦃n : ℕ⦄ ⦃Γ : List VExpr⦄ ⦃α α' β β' : VExpr⦄,
        E.OnCtx n Γ → E.IsDefEqU n Γ (.forallE α β) (.forallE α' β') →
        E.IsDefEqU n Γ α α' ∧ E.IsDefEqU n (α :: Γ) β β' := by
  rfl

/-- **Conjecture 2.9(3)** (`IsDefEqU.sort_forallE_inv`, `main.tex:318`): a universe sort is never
definitionally equal to a dependent product type (`Γ ⊢ U_l ≢ ∀ x : α. β`).
Formalized as an explicit `Prop` predicate (open conjecture). -/
def SortForallEDefEqInvConjecture (E : VEnv) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃Γ : List VExpr⦄ ⦃l : VLevel⦄ ⦃α β : VExpr⦄,
    E.OnCtx n Γ → ¬ E.IsDefEqU n Γ (.sort l) (.forallE α β)

/-- Characterization of `SortForallEDefEqInvConjecture`. -/
theorem sortForallEDefEqInvConjecture_iff {E : VEnv} :
    SortForallEDefEqInvConjecture E ↔
      ∀ ⦃n : ℕ⦄ ⦃Γ : List VExpr⦄ ⦃l : VLevel⦄ ⦃α β : VExpr⦄,
        E.OnCtx n Γ → ¬ E.IsDefEqU n Γ (.sort l) (.forallE α β) := by
  rfl

/-- **Conjecture 2.9** (Definitional inversion, `conj:IsDefEqU.forallE_inv`, `main.tex:314-320`):
combined statement of parts (1)–(3). -/
def DefEqInversionConjecture (E : VEnv) : Prop :=
  SortDefEqInvConjecture E ∧ ForallEDefEqInvConjecture E ∧ SortForallEDefEqInvConjecture E

/-- Characterization of `DefEqInversionConjecture`. -/
theorem defEqInversionConjecture_iff {E : VEnv} :
    DefEqInversionConjecture E ↔
      SortDefEqInvConjecture E ∧ ForallEDefEqInvConjecture E ∧ SortForallEDefEqInvConjecture E := by
  rfl

/-! ### Conjecture 2.10: Strengthening (`conj:IsDefEqU.weakN_inv`, `main.tex:327-329`) -/

/-- **Conjecture 2.10** (`conj:IsDefEqU.weakN_inv`, Strengthening, `main.tex:327-329,338`):
if `e, e'` do not mention variables in `Δ` (expressed via `liftN m k` across `WeakN m k Γ₁ Γ₂`),
then `Γ, Δ, Γ' ⊢ e ≡ e'` if and only if `Γ, Γ' ⊢ e ≡ e'`. Formalized as an explicit `Prop`
hypothesis (open conjecture, never an axiom). -/
def StrengtheningConjecture (E : VEnv) : Prop :=
  ∀ ⦃n m k : ℕ⦄ ⦃Γ₁ Γ₂ : List VExpr⦄ ⦃e e' : VExpr⦄,
    E.OnCtx n Γ₂ → WeakN m k Γ₁ Γ₂ →
    (E.IsDefEqU n Γ₂ (e.liftN m k) (e'.liftN m k) ↔ E.IsDefEqU n Γ₁ e e')

/-- Characterization of `StrengtheningConjecture`. -/
theorem strengtheningConjecture_iff {E : VEnv} :
    StrengtheningConjecture E ↔
      ∀ ⦃n m k : ℕ⦄ ⦃Γ₁ Γ₂ : List VExpr⦄ ⦃e e' : VExpr⦄,
        E.OnCtx n Γ₂ → WeakN m k Γ₁ Γ₂ →
        (E.IsDefEqU n Γ₂ (e.liftN m k) (e'.liftN m k) ↔ E.IsDefEqU n Γ₁ e e') := by
  rfl

/-! ### Corollary 2.11: Consequences of Strengthening (`main.tex:330-336`) -/

/-- **Corollary 2.11(3)** (`OnCtx.weakN_inv`, `main.tex:334`): assuming unique typing and
strengthening in an ordered environment, if `⊢ Γ, Δ, Γ' ok` and `Γ'` does not mention variables
in `Δ` (`WeakN m k Γ₁ Γ₂`), then `⊢ Γ, Γ' ok`. -/
theorem VEnv.OnCtx.weakN_inv {E : VEnv} {n m k : ℕ} {Γ₁ Γ₂ : List VExpr}
    (hE : E.Ordered) (hUniq : UniqueTypingConjecture E) (hStr : StrengtheningConjecture E)
    (hW : WeakN m k Γ₁ Γ₂) (hΓ₂ : E.OnCtx n Γ₂) :
    E.OnCtx n Γ₁ := by
  induction hW with
  | id => exact hΓ₂
  | step _ ih =>
    cases hΓ₂ with
    | cons hΓ₂' _ => exact ih hΓ₂'
  | @succ m k A Γ₁' Γ₂' hW' ih =>
    cases hΓ₂ with
    | cons hΓ₂' hA_ty =>
      have hΓ₁' : E.OnCtx n Γ₁' := ih hΓ₂'
      rcases (VEnv.isType_iff).mp hA_ty with ⟨l, hAl⟩
      have hA_u2 : E.IsDefEqU n Γ₂' (A.liftN m k) (A.liftN m k) :=
        ((VEnv.hasType_iff).mp hAl).isDefEqU
      have hA_u1 : E.IsDefEqU n Γ₁' A A :=
        ((strengtheningConjecture_iff.mp hStr) hΓ₂' hW').mp hA_u2
      rcases (VEnv.isDefEqU_iff).mp hA_u1 with ⟨T, hAT⟩
      have hAT2 : E.IsDefEq n Γ₂' (A.liftN m k) (A.liftN m k) (T.liftN m k) :=
        VEnv.IsDefEq.weakN hE hW' hAT
      rcases (uniqueTypingConjecture_iff.mp hUniq) hΓ₂' hAT2.hasType_left hAl with ⟨_, hT_sort2⟩
      have hT_u2 : E.IsDefEqU n Γ₂' (T.liftN m k) ((VExpr.sort l).liftN m k) := by
        rw [VExpr.liftN_sort]
        exact hT_sort2.isDefEqU
      have hT_u1 : E.IsDefEqU n Γ₁' T (.sort l) :=
        ((strengtheningConjecture_iff.mp hStr) hΓ₂' hW').mp hT_u2
      have hAl1 : E.IsDefEq n Γ₁' A A (.sort l) :=
        VEnv.IsDefEqU.defeqDF hE hUniq hΓ₁' hAT hT_u1
      exact .cons hΓ₁' ((VEnv.isType_iff).mpr ⟨l, (VEnv.hasType_iff).mpr hAl1⟩)

/-- **Corollary 2.11(1)** (`IsDefEq.skips`, `main.tex:332`): assuming strengthening in an ordered
environment and well-formed context `Γ₂ = Γ, Δ, Γ'`, if `Γ, Δ, Γ' ⊢ e ≡ e' : α` where `e, e'` do
not mention `Δ`, then there exists `α'` not mentioning `Δ` such that `Γ, Δ, Γ' ⊢ e ≡ e' : α'`. -/
theorem VEnv.IsDefEq.skips {E : VEnv} {n m k : ℕ} {Γ₁ Γ₂ : List VExpr} {e e' α : VExpr}
    (hE : E.Ordered) (hStr : StrengtheningConjecture E) (hΓ₂ : E.OnCtx n Γ₂)
    (hW : WeakN m k Γ₁ Γ₂) (h : E.IsDefEq n Γ₂ (e.liftN m k) (e'.liftN m k) α) :
    ∃ α' : VExpr, E.IsDefEq n Γ₂ (e.liftN m k) (e'.liftN m k) (α'.liftN m k) := by
  have hu1 : E.IsDefEqU n Γ₁ e e' :=
    ((strengtheningConjecture_iff.mp hStr) hΓ₂ hW).mp h.isDefEqU
  rcases (VEnv.isDefEqU_iff).mp hu1 with ⟨α', hα'⟩
  exact ⟨α', VEnv.IsDefEq.weakN hE hW hα'⟩

/-- **Corollary 2.11(2)** (`IsDefEq.weakN_iff`, `main.tex:333`): assuming unique typing and
strengthening in an ordered environment and well-formed context `Γ₂ = Γ, Δ, Γ'`, if `e, e', α` do
not mention `Δ`, then `Γ, Δ, Γ' ⊢ e ≡ e' : α` if and only if `Γ, Γ' ⊢ e ≡ e' : α`. -/
theorem VEnv.IsDefEq.weakN_iff {E : VEnv} {n m k : ℕ} {Γ₁ Γ₂ : List VExpr} {e e' α : VExpr}
    (hE : E.Ordered) (hUniq : UniqueTypingConjecture E) (hStr : StrengtheningConjecture E)
    (hΓ₂ : E.OnCtx n Γ₂) (hW : WeakN m k Γ₁ Γ₂) :
    E.IsDefEq n Γ₂ (e.liftN m k) (e'.liftN m k) (α.liftN m k) ↔ E.IsDefEq n Γ₁ e e' α := by
  constructor
  · intro h
    have hΓ₁ : E.OnCtx n Γ₁ := VEnv.OnCtx.weakN_inv hE hUniq hStr hW hΓ₂
    have hu1 : E.IsDefEqU n Γ₁ e e' :=
      ((strengtheningConjecture_iff.mp hStr) hΓ₂ hW).mp h.isDefEqU
    rcases (VEnv.isDefEqU_iff).mp hu1 with ⟨β, hβ⟩
    have hβ2 : E.IsDefEq n Γ₂ (e.liftN m k) (e'.liftN m k) (β.liftN m k) :=
      VEnv.IsDefEq.weakN hE hW hβ
    rcases (uniqueTypingConjecture_iff.mp hUniq) hΓ₂ hβ2.hasType_left h.hasType_left with
      ⟨_, hβα2⟩
    have hβα1 : E.IsDefEqU n Γ₁ β α :=
      ((strengtheningConjecture_iff.mp hStr) hΓ₂ hW).mp hβα2.isDefEqU
    exact VEnv.IsDefEqU.defeqDF hE hUniq hΓ₁ hβ hβα1
  · intro h
    exact VEnv.IsDefEq.weakN hE hW h

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Universe-polymorphic identity declaration `id.{u} : ∀ (A : Sort u), A → A := λ A x, x`. -/
def sampleIdDecl : VDecl :=
  .defDecl (Lean.Name.mkSimple "id") 1
    (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1)))
    (.lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0)))

/-- Axiom declaration `P₀ : Prop` for the sample global environment. -/
def sampleAxDecl : VDecl :=
  .axiomDecl (Lean.Name.mkSimple "P0") 0 (.sort .zero)

/-- Blocked constant declaration illustrating `VDecl.block` (`main.tex:553`). -/
def sampleBlockDecl : VDecl :=
  .block (Lean.Name.mkSimple "unsafeHelper")

/-- Non-degenerate global environment containing a universe-polymorphic transparent definition
(with an extra `VDefEq`), an axiom, and a blocked constant name. -/
def sampleEnv : VEnv :=
  sampleBlockDecl.add (sampleAxDecl.add (sampleIdDecl.add VEnv.empty))

/-- Dependent local context `A : Sort u, x : A` at universe arity `n = 1`. -/
def sampleCtx : List VExpr :=
  [.bvar 0, .sort (.param 0)]

/-- Weakened dependent local context `A : Sort u, P : Prop, x : A` obtained by inserting a binder
into the middle of `sampleCtx`. -/
def sampleWeakCtx : List VExpr :=
  [.bvar 1, .sort .zero, .sort (.param 0)]

/-- `sampleEnv` is inductively well-formed (`VEnv.Ordered`), built via `VDecl.add_ordered`. -/
theorem sampleEnv_ordered : sampleEnv.Ordered := by
  have hp0 : (VLevel.param 0).WF 1 := (VLevel.wf_param 1 0).mpr (Nat.zero_lt_one)
  have hsort0 : VEnv.empty.IsDefEq 1 [] (.sort (.param 0)) (.sort (.param 0))
      (.sort (.succ (.param 0))) :=
    .sortDF hp0 hp0 (VLevel.Equiv.refl _)
  have hb0 : VEnv.empty.IsDefEq 1 [.sort (.param 0)] (.bvar 0) (.bvar 0) (.sort (.param 0)) := by
    have hL : Lookup [.sort (.param 0)] 0 (VExpr.sort (.param 0)).lift := .zero
    simpa only [VExpr.liftN_sort] using VEnv.IsDefEq.bvar (E := VEnv.empty) (n := 1) hL
  have hb1 : VEnv.empty.IsDefEq 1 [.bvar 0, .sort (.param 0)] (.bvar 1) (.bvar 1)
      (.sort (.param 0)) := by
    have hL : Lookup [.bvar 0, .sort (.param 0)] 1 (VExpr.sort (.param 0)).lift.lift := .succ .zero
    simpa only [VExpr.liftN_sort] using VEnv.IsDefEq.bvar (E := VEnv.empty) (n := 1) hL
  have hx : VEnv.empty.IsDefEq 1 [.bvar 0, .sort (.param 0)] (.bvar 0) (.bvar 0) (.bvar 1) := by
    have hL : Lookup [.bvar 0, .sort (.param 0)] 0 (VExpr.bvar 0).lift := .zero
    simpa only [VExpr.liftN_bvar, Nat.not_lt_zero, ↓reduceIte] using
      VEnv.IsDefEq.bvar (E := VEnv.empty) (n := 1) hL
  have hty : VEnv.empty.IsType 1 []
      (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1))) :=
    (VEnv.isType_iff).mpr ⟨_, (VEnv.hasType_iff).mpr (.forallEDF hsort0 (.forallEDF hb0 hb1))⟩
  have hval : VEnv.empty.HasType 1 []
      (.lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0)))
      (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1))) :=
    (VEnv.hasType_iff).mpr (.lamDF hsort0 (.lamDF hb0 hx))
  have hinst :
      (VExpr.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1))).instL (VEnv.paramList 1) =
      .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1)) := by
    rw [VEnv.paramList_one]
    simp only [VExpr.instL_forallE, VExpr.instL_sort, VExpr.instL_bvar, VLevel.inst_param,
      List.getD_cons_zero]
  have hidWF : sampleIdDecl.WF VEnv.empty :=
    (VDecl.wf_defDecl_iff _ _ _ _ _).mpr ⟨VEnv.empty_constants _, hty, hval, hinst⟩
  have hE1 : (sampleIdDecl.add VEnv.empty).Ordered := VDecl.add_ordered .empty hidWF
  have hne1 : Lean.Name.mkSimple "P0" ≠ Lean.Name.mkSimple "id" := by
    intro h; injection h with _ hs; exact absurd hs (by decide)
  have hne2 : Lean.Name.mkSimple "unsafeHelper" ≠ Lean.Name.mkSimple "P0" := by
    intro h; injection h with _ hs; exact absurd hs (by decide)
  have hne3 : Lean.Name.mkSimple "unsafeHelper" ≠ Lean.Name.mkSimple "id" := by
    intro h; injection h with _ hs; exact absurd hs (by decide)
  have haxNone : (sampleIdDecl.add VEnv.empty).constants (Lean.Name.mkSimple "P0") = none := by
    simp only [sampleIdDecl, VDecl.add_defDecl, VEnv.addDefEq_constants]
    rw [VEnv.addConst_constants_ne _ _ hne1, VEnv.empty_constants]
  have haxTy : (sampleIdDecl.add VEnv.empty).IsType 0 [] (.sort .zero) :=
    (VEnv.isType_iff).mpr
      ⟨.succ .zero, (VEnv.hasType_iff).mpr (.sortDF (VLevel.wf_zero 0) (VLevel.wf_zero 0)
        (VLevel.Equiv.refl .zero))⟩
  have haxWF : sampleAxDecl.WF (sampleIdDecl.add VEnv.empty) :=
    (VDecl.wf_axiomDecl_iff _ _ _ _).mpr ⟨haxNone, haxTy⟩
  have hE2 : (sampleAxDecl.add (sampleIdDecl.add VEnv.empty)).Ordered :=
    VDecl.add_ordered hE1 haxWF
  have hblkNone : sampleBlockDecl.WF (sampleAxDecl.add (sampleIdDecl.add VEnv.empty)) := by
    simp only [sampleBlockDecl, sampleAxDecl, sampleIdDecl, VDecl.wf_block, VDecl.add_axiomDecl,
      VDecl.add_defDecl]
    rw [VEnv.addConst_constants_ne _ _ hne2, VEnv.addDefEq_constants,
      VEnv.addConst_constants_ne _ _ hne3, VEnv.empty_constants]
  exact VDecl.add_ordered hE2 hblkNone

/-- Unconditional non-degenerate joint-hypothesis witness simultaneously inhabiting `VEnv.Ordered`,
`VEnv.OnCtx`, `CtxClosed`, nontrivial middle-context weakening `WeakN 1 1`, and a nontrivial
definitional equality derivation (`id.{u} A x ≡ x : A`) exercising `t-extra`, `t-app`, `t-beta`,
and `t-bvar` in a dependent universe-polymorphic context. -/
theorem joint_nonvacuity_metatheory :
    sampleEnv.Ordered ∧
    sampleEnv.OnCtx 1 sampleCtx ∧
    CtxClosed sampleCtx ∧
    sampleEnv.OnCtx 1 sampleWeakCtx ∧
    WeakN 1 1 sampleCtx sampleWeakCtx ∧
    sampleEnv.IsDefEq 1 sampleCtx
      (.app (.app (.const (Lean.Name.mkSimple "id") [.param 0]) (.bvar 1)) (.bvar 0))
      (.bvar 0) (.bvar 1) := by
  have hE : sampleEnv.Ordered := sampleEnv_ordered
  have hp0 : (VLevel.param 0).WF 1 := (VLevel.wf_param 1 0).mpr (Nat.zero_lt_one)
  have hsort0 : sampleEnv.IsType 1 [] (.sort (.param 0)) :=
    (VEnv.isType_iff).mpr ⟨_, (VEnv.hasType_iff).mpr (.sortDF hp0 hp0 (VLevel.Equiv.refl _))⟩
  have hA : sampleEnv.IsType 1 [.sort (.param 0)] (.bvar 0) := by
    have hL : Lookup [.sort (.param 0)] 0 (VExpr.sort (.param 0)).lift := .zero
    have hbv : sampleEnv.IsDefEq 1 [.sort (.param 0)] (.bvar 0) (.bvar 0) (.sort (.param 0)) := by
      simpa only [VExpr.liftN_sort] using VEnv.IsDefEq.bvar (E := sampleEnv) (n := 1) hL
    exact (VEnv.isType_iff).mpr ⟨.param 0, (VEnv.hasType_iff).mpr hbv⟩
  have hCtx : sampleEnv.OnCtx 1 sampleCtx := .cons (.cons .nil hsort0) hA
  have hClosed : CtxClosed sampleCtx := VEnv.OnCtx.ctxClosed hE hCtx
  have hProp : sampleEnv.IsType 1 [.sort (.param 0)] (.sort .zero) :=
    (VEnv.isType_iff).mpr
      ⟨.succ .zero, (VEnv.hasType_iff).mpr (.sortDF (VLevel.wf_zero 1) (VLevel.wf_zero 1)
        (VLevel.Equiv.refl .zero))⟩
  have hA2 : sampleEnv.IsType 1 [.sort .zero, .sort (.param 0)] (.bvar 1) := by
    have hL : Lookup [.sort .zero, .sort (.param 0)] 1 (VExpr.sort (.param 0)).lift.lift :=
      .succ .zero
    have hbv : sampleEnv.IsDefEq 1 [.sort .zero, .sort (.param 0)] (.bvar 1) (.bvar 1)
        (.sort (.param 0)) := by
      simpa only [VExpr.liftN_sort] using VEnv.IsDefEq.bvar (E := sampleEnv) (n := 1) hL
    exact (VEnv.isType_iff).mpr ⟨.param 0, (VEnv.hasType_iff).mpr hbv⟩
  have hWeakCtx : sampleEnv.OnCtx 1 sampleWeakCtx :=
    .cons (.cons (.cons .nil hsort0) hProp) hA2
  have hWeak : WeakN 1 1 sampleCtx sampleWeakCtx := by
    have hstep : WeakN 1 1 [.bvar 0, .sort (.param 0)]
        [(VExpr.bvar 0).liftN 1 0, .sort .zero, .sort (.param 0)] := .succ (.step .id)
    simpa only [sampleCtx, sampleWeakCtx, VExpr.liftN_bvar, Nat.not_lt_zero, ↓reduceIte] using hstep
  -- Derive `id.{u} A x ≡ x : A` in `sampleCtx` via `t-extra`, `t-app`, and two `t-beta` steps
  let dfId : VDefEq :=
    ⟨1, .const (Lean.Name.mkSimple "id") (VEnv.paramList 1),
      .lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0)),
      .forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1))⟩
  have hdf : dfId ∈ sampleEnv.defeqs := by
    simp only [sampleEnv, sampleBlockDecl, sampleAxDecl, sampleIdDecl, VDecl.add_block,
      VDecl.add_axiomDecl, VDecl.add_defDecl, VEnv.blockConst_defeqs, VEnv.addConst_defeqs]
    exact (VEnv.addDefEq_defeqs_iff _ _ _).mpr (Or.inr rfl)
  have hExtra_raw : sampleEnv.IsDefEq 1 sampleCtx
      (dfId.lhs.instL [.param 0]) (dfId.rhs.instL [.param 0]) (dfId.type.instL [.param 0]) :=
    .extra hdf (fun l hl ↦ by
      simp only [List.mem_singleton] at hl; subst hl; exact hp0) rfl
  have hIdEq : sampleEnv.IsDefEq 1 sampleCtx
      (.const (Lean.Name.mkSimple "id") [.param 0])
      (.lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0)))
      (.forallE (.sort (.param 0)) (.forallE (.bvar 0) (.bvar 1))) := by
    simpa only [dfId, VEnv.paramList_one, VExpr.instL_const, VExpr.instL_lam, VExpr.instL_forallE,
      VExpr.instL_sort, VExpr.instL_bvar, List.map_cons, List.map_nil, VLevel.inst_param,
      List.getD_cons_zero] using hExtra_raw
  have hAvar : sampleEnv.IsDefEq 1 sampleCtx (.bvar 1) (.bvar 1) (.sort (.param 0)) := by
    have hL : Lookup sampleCtx 1 (VExpr.sort (.param 0)).lift.lift := .succ .zero
    simpa only [VExpr.liftN_sort] using VEnv.IsDefEq.bvar (E := sampleEnv) (n := 1) hL
  have hXvar : sampleEnv.IsDefEq 1 sampleCtx (.bvar 0) (.bvar 0) (.bvar 1) := by
    have hL : Lookup sampleCtx 0 (VExpr.bvar 0).lift := .zero
    simpa only [VExpr.liftN_bvar, Nat.not_lt_zero, ↓reduceIte] using
      VEnv.IsDefEq.bvar (E := sampleEnv) (n := 1) hL
  have hApp1 : sampleEnv.IsDefEq 1 sampleCtx
      (.app (.const (Lean.Name.mkSimple "id") [.param 0]) (.bvar 1))
      (.app (.lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0))) (.bvar 1))
      (.forallE (.bvar 1) (.bvar 2)) := by
    have happ := VEnv.IsDefEq.appDF hIdEq hAvar
    have h1ne0 : ¬ (1 = 0) := by omega
    simpa only [VExpr.inst_forallE, VExpr.inst_bvar, Nat.not_lt_zero, Nat.zero_lt_succ,
      Nat.lt_irrefl, h1ne0, ↓reduceIte, VExpr.liftN_zero, VExpr.liftN_bvar] using happ
  have hBeta1 : sampleEnv.IsDefEq 1 sampleCtx
      (.app (.lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0))) (.bvar 1))
      (.lam (.bvar 1) (.bvar 0))
      (.forallE (.bvar 1) (.bvar 2)) := by
    have hb0' : sampleEnv.IsDefEq 1 (.sort (.param 0) :: sampleCtx) (.bvar 0) (.bvar 0)
        (.sort (.param 0)) := by
      have hL : Lookup (.sort (.param 0) :: sampleCtx) 0 (VExpr.sort (.param 0)).lift := .zero
      simpa only [VExpr.liftN_sort] using VEnv.IsDefEq.bvar (E := sampleEnv) (n := 1) hL
    have hx' : sampleEnv.IsDefEq 1 (.bvar 0 :: .sort (.param 0) :: sampleCtx) (.bvar 0) (.bvar 0)
        (.bvar 1) := by
      have hL : Lookup (.bvar 0 :: .sort (.param 0) :: sampleCtx) 0 (VExpr.bvar 0).lift := .zero
      simpa only [VExpr.liftN_bvar, Nat.not_lt_zero, ↓reduceIte] using
        VEnv.IsDefEq.bvar (E := sampleEnv) (n := 1) hL
    have hbody : sampleEnv.IsDefEq 1 (.sort (.param 0) :: sampleCtx)
        (.lam (.bvar 0) (.bvar 0)) (.lam (.bvar 0) (.bvar 0)) (.forallE (.bvar 0) (.bvar 1)) :=
      .lamDF hb0' hx'
    have hraw := VEnv.IsDefEq.beta hbody hAvar
    simpa only [VExpr.inst_lam, VExpr.inst_forallE, VExpr.inst_bvar, Nat.not_lt_zero,
      Nat.zero_lt_succ, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero, VExpr.liftN_bvar] using hraw
  have hStep1 : sampleEnv.IsDefEq 1 sampleCtx
      (.app (.const (Lean.Name.mkSimple "id") [.param 0]) (.bvar 1))
      (.lam (.bvar 1) (.bvar 0))
      (.forallE (.bvar 1) (.bvar 2)) := hApp1.trans hBeta1
  have hApp2 : sampleEnv.IsDefEq 1 sampleCtx
      (.app (.app (.const (Lean.Name.mkSimple "id") [.param 0]) (.bvar 1)) (.bvar 0))
      (.app (.lam (.bvar 1) (.bvar 0)) (.bvar 0))
      (.bvar 1) := by
    have happ := VEnv.IsDefEq.appDF hStep1 hXvar
    have h2ne0 : ¬ (2 = 0) := by omega
    simpa only [VExpr.inst_bvar, Nat.not_lt_zero, h2ne0, ↓reduceIte] using happ
  have hBeta2 : sampleEnv.IsDefEq 1 sampleCtx
      (.app (.lam (.bvar 1) (.bvar 0)) (.bvar 0)) (.bvar 0) (.bvar 1) := by
    have hx'' : sampleEnv.IsDefEq 1 (.bvar 1 :: sampleCtx) (.bvar 0) (.bvar 0) (.bvar 2) := by
      have hL : Lookup (.bvar 1 :: sampleCtx) 0 (VExpr.bvar 1).lift := .zero
      simpa only [VExpr.liftN_bvar, Nat.not_lt_zero, ↓reduceIte] using
        VEnv.IsDefEq.bvar (E := sampleEnv) (n := 1) hL
    have hraw := VEnv.IsDefEq.beta hx'' hXvar
    have h2ne0 : ¬ (2 = 0) := by omega
    simpa only [VExpr.inst_bvar, Nat.not_lt_zero, h2ne0, ↓reduceIte, VExpr.liftN_zero] using hraw
  exact ⟨hE, hCtx, hClosed, hWeakCtx, hWeak, hApp2.trans hBeta2⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Lemma 2.6** (`VEnv.IsDefEq.instDF`)
with distinct sides `f ≠ f'` and `a ≠ a'` in the dependent universe-polymorphic context
`sampleCtx` over `sampleEnv`. -/
theorem joint_nonvacuity_instDF :
    ∃ (α f f' β a a' : VExpr),
      sampleEnv.Ordered ∧
      sampleEnv.OnCtx 1 sampleCtx ∧
      sampleEnv.IsDefEq 1 (α :: sampleCtx) f f' β ∧
      sampleEnv.IsDefEq 1 sampleCtx a a' α ∧
      f ≠ f' ∧ a ≠ a' := by
  rcases joint_nonvacuity_metatheory with ⟨hE, hCtx, _, _, _, hId⟩
  let α : VExpr := .bvar 1
  let a : VExpr := .app (.app (.const (Lean.Name.mkSimple "id") [.param 0]) (.bvar 1)) (.bvar 0)
  let a' : VExpr := .bvar 0
  let β : VExpr := .bvar 2
  let f : VExpr := .app (.lam β (.bvar 0)) (.bvar 0)
  let f' : VExpr := .bvar 0
  have hvar0 : sampleEnv.IsDefEq 1 (α :: sampleCtx) (.bvar 0) (.bvar 0) β := by
    have hL : Lookup (α :: sampleCtx) 0 α.lift := .zero
    simpa only [α, β, VExpr.liftN_bvar, Nat.not_lt_zero, ↓reduceIte] using
      VEnv.IsDefEq.bvar (E := sampleEnv) (n := 1) hL
  have hf : sampleEnv.IsDefEq 1 (α :: sampleCtx) f f' β := by
    have hraw := VEnv.IsDefEq.beta
      (VEnv.IsDefEq.bvar (E := sampleEnv) (n := 1) (Lookup.zero (A := β) (Γ := α :: sampleCtx)))
      hvar0
    simpa only [f, f', VExpr.inst_bvar, Nat.not_lt_zero, ↓reduceIte, VExpr.liftN_zero,
      VExpr.inst_liftN_one] using hraw
  refine ⟨α, f, f', β, a, a', hE, hCtx, hf, hId, ?_, ?_⟩
  · intro h; dsimp only [f, f'] at h; cases h
  · intro h; dsimp only [a, a'] at h; cases h

end Papers.arxiv_2403_14064
