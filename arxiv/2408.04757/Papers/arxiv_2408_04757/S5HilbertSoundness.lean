module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Castaño, José Patricio Díaz Varela,
   Gabriel Savoy, "Strong standard completeness theorems for S5-modal Lukasiewicz logics",
   arXiv:2408.04757, https://arxiv.org/abs/2408.04757v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04757.S5SyntaxSemantics

/-!
# Finitary S5-Modal Łukasiewicz Hilbert Calculi and Semantic Soundness

Formalizes the finitary Hilbert calculi `S5(ℒ)` (`S5Provable`), `S5_k(ℒ)` (`S5WidthProvable`), and
general axiomatic extensions `S5AxProvable Ax Γ`, their propositional and modal deduction
combinators, semantic soundness over safe MV-chain models and `[0, 1]_Ł` models, and the
pigeonhole soundness proof for the bounded-width axiom schema `(W_k)` over models of cardinality
at most `k`, proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04757.S5AxProvable`, `S5Provable`, `widthAxiomSet`, `S5WidthProvable`:
  finitary Hilbert calculi for `S5(ℒ)`, `S5_k(ℒ)`, and arbitrary axiomatic extensions `Ax`.
- Propositional and modal Hilbert combinators in `S5AxProvable`: `ind_on_hyp`, `of_forall_provable`,
  `mono`, `impl_trans`, `uncurry`, `curry`, `impl_refl`, `perm`, `conj_mono`, `impl_mono`,
  `le_meet`, `join_le`, `join_comm`, `join_idem`, `join_mono`, `join_assoc_left`,
  `join_assoc_right`, `join_mp`, `prelin_join`, `iff_iff`, `box_mono`, `dia_mono`,
  `modal_box_join_left`, `imp_box_of_isModalComb`, and `iff_box_of_isModalComb`.
- `Papers.arxiv_2408_04757.S5AxProvable.sound_mvChain_model`, `S5Provable.sound_mvTo`,
  `S5Provable.sound_std`, `widthAxiom_sound_std`, `S5WidthProvable.sound_std`: semantic soundness
  over MV-chains, `[0, 1]_Ł`, and `≤ k`-world `[0, 1]_Ł` models.

## Source correspondence

Corresponds to Castaño, Díaz Varela, and Savoy (`arXiv:2408.04757v1`,
`main.tex`):
- Section 1 (`main.tex` lines 60–78): axiomatic system `S5(ℒ)` (`S5Provable`).
- Sections 2.2–2.3 (`main.tex` lines 297, 327–330, and 407–421,
  ): bounded-width calculus `S5_k(ℒ)`
  (`S5WidthProvable`) and pigeonhole soundness of `(W_k)` (`widthAxiom_sound_std`,
  `S5WidthProvable.sound_std`).
- Section 3 (`main.tex` lines 454–462, ): finitary modal
  combinators `modal_box_join`, `modal_box_join_left`, and `iff_box_of_isModalComb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04757

open MVAlgebra MonadicMVAlgebra PaperLib PaperLib.MVAlgebra

universe u v w

/-! ### Section 1: Finitary Hilbert Calculi `S5AxProvable`, `S5Provable`, and `S5WidthProvable` -/

/-- Finitary Hilbert provability `S5AxProvable Ax Γ φ` in an axiomatic extension `Ax` of `S5(ℒ)`
from hypotheses `Γ`, using Hájek's Basic Logic axiom-schemata `(A1)–(A7)`, Łukasiewicz double
negation `¬¬φ → φ`, the six S5-modal schemas, and Modus Ponens + Necessitation as sole rules. -/
inductive S5AxProvable {P : Type u} (Ax : Set (S5Formula P)) (Γ : Set (S5Formula P)) :
    S5Formula P → Prop where
  /-- Non-logical hypothesis `φ ∈ Γ`. -/
  | hyp {φ : S5Formula P} : φ ∈ Γ → S5AxProvable Ax Γ φ
  /-- Extension axiom `φ ∈ Ax`. -/
  | ax_ext {φ : S5Formula P} : φ ∈ Ax → S5AxProvable Ax Γ φ
  /-- `(A1)`: `(φ → ψ) → ((ψ → χ) → (φ → χ))`. -/
  | bl_a1 (φ ψ χ : S5Formula P) :
      S5AxProvable Ax Γ (.impl (.impl φ ψ) (.impl (.impl ψ χ) (.impl φ χ)))
  /-- `(A2)`: `(φ * ψ) → φ`. -/
  | bl_a2 (φ ψ : S5Formula P) : S5AxProvable Ax Γ (.impl (.conj φ ψ) φ)
  /-- `(A3)`: `(φ * ψ) → (ψ * φ)`. -/
  | bl_a3 (φ ψ : S5Formula P) : S5AxProvable Ax Γ (.impl (.conj φ ψ) (.conj ψ φ))
  /-- `(A4)`: `(φ * (φ → ψ)) → (ψ * (ψ → φ))`. -/
  | bl_a4 (φ ψ : S5Formula P) :
      S5AxProvable Ax Γ (.impl (.conj φ (.impl φ ψ)) (.conj ψ (.impl ψ φ)))
  /-- `(A5a)`: `(φ → (ψ → χ)) → ((φ * ψ) → χ)`. -/
  | bl_a5a (φ ψ χ : S5Formula P) :
      S5AxProvable Ax Γ (.impl (.impl φ (.impl ψ χ)) (.impl (.conj φ ψ) χ))
  /-- `(A5b)`: `((φ * ψ) → χ) → (φ → (ψ → χ))`. -/
  | bl_a5b (φ ψ χ : S5Formula P) :
      S5AxProvable Ax Γ (.impl (.impl (.conj φ ψ) χ) (.impl φ (.impl ψ χ)))
  /-- `(A6)`: `((φ → ψ) → χ) → (((ψ → φ) → χ) → χ)`. -/
  | bl_a6 (φ ψ χ : S5Formula P) :
      S5AxProvable Ax Γ (.impl (.impl (.impl φ ψ) χ) (.impl (.impl (.impl ψ φ) χ) χ))
  /-- `(A7)`: `⊥ → φ`. -/
  | bl_a7 (φ : S5Formula P) : S5AxProvable Ax Γ (.impl .bot φ)
  /-- Łukasiewicz double negation `¬¬φ → φ`. -/
  | luk_dn (φ : S5Formula P) : S5AxProvable Ax Γ (.impl (.neg (.neg φ)) φ)
  /-- Modal axiom `□ φ → φ`. -/
  | modal_box_counit (φ : S5Formula P) : S5AxProvable Ax Γ (.impl (.box φ) φ)
  /-- Modal axiom `φ → ⋄ φ`. -/
  | modal_dia_unit (φ : S5Formula P) : S5AxProvable Ax Γ (.impl φ (.dia φ))
  /-- Modal axiom `□ (ν → φ) → (ν → □ φ)` for modal combinations `ν`. -/
  | modal_box_imp_right {ν : S5Formula P} (hν : ν.IsModalComb) (φ : S5Formula P) :
      S5AxProvable Ax Γ (.impl (.box (.impl ν φ)) (.impl ν (.box φ)))
  /-- Modal axiom `□ (φ → ν) → (⋄ φ → ν)` for modal combinations `ν`. -/
  | modal_box_imp_left (φ : S5Formula P) {ν : S5Formula P} (hν : ν.IsModalComb) :
      S5AxProvable Ax Γ (.impl (.box (.impl φ ν)) (.impl (.dia φ) ν))
  /-- Modal axiom `□ (φ ∨ ν) → (□ φ ∨ ν)` for modal combinations `ν`. -/
  | modal_box_join (φ : S5Formula P) {ν : S5Formula P} (hν : ν.IsModalComb) :
      S5AxProvable Ax Γ (.impl (.box (.join φ ν)) (.join (.box φ) ν))
  /-- Modal axiom `⋄ (φ * φ) ≡ (⋄ φ) * (⋄ φ)`. -/
  | modal_dia_conj_self (φ : S5Formula P) :
      S5AxProvable Ax Γ (.iff (.dia (.conj φ φ)) (.conj (.dia φ) (.dia φ)))
  /-- Modus Ponens: from `φ` and `φ → ψ` infer `ψ`. -/
  | mp {φ ψ : S5Formula P} :
      S5AxProvable Ax Γ φ → S5AxProvable Ax Γ (.impl φ ψ) → S5AxProvable Ax Γ ψ
  /-- Necessitation: from `φ` infer `□ φ`. -/
  | nec {φ : S5Formula P} : S5AxProvable Ax Γ φ → S5AxProvable Ax Γ (.box φ)

/-- Finitary Hilbert provability `Γ ⊢_{S5(ℒ)} φ`. -/
def S5Provable {P : Type u} (Γ : Set (S5Formula P)) (φ : S5Formula P) : Prop :=
  S5AxProvable ∅ Γ φ
theorem s5Provable_def {P : Type u} (Γ : Set (S5Formula P)) (φ : S5Formula P) :
    S5Provable Γ φ = S5AxProvable ∅ Γ φ := by rfl
@[simp, grind =] theorem s5Provable_iff {P : Type u} {Γ : Set (S5Formula P)} {φ : S5Formula P} :
    S5Provable Γ φ ↔ S5AxProvable ∅ Γ φ := by rfl

/-- Set of all instances of the bounded-width axiom schema `(W_k)` over `P`. -/
def widthAxiomSet {P : Type u} (k : ℕ) : Set (S5Formula P) :=
  {ψ | ∃ φ : Fin (k + 1) → S5Formula P, ψ = S5Formula.widthAxiom φ}
theorem widthAxiomSet_def {P : Type u} (k : ℕ) :
    (widthAxiomSet k : Set (S5Formula P)) =
      {ψ | ∃ φ : Fin (k + 1) → S5Formula P, ψ = S5Formula.widthAxiom φ} := by rfl
@[simp, grind =] theorem mem_widthAxiomSet {P : Type u} {k : ℕ} {ψ : S5Formula P} :
    ψ ∈ widthAxiomSet k ↔ ∃ φ : Fin (k + 1) → S5Formula P, ψ = S5Formula.widthAxiom φ := by rfl

/-- Finitary Hilbert provability `Γ ⊢_{S5_k(ℒ)} φ` in the bounded-width extension `S5_k(ℒ)`. -/
def S5WidthProvable {P : Type u} (k : ℕ) (Γ : Set (S5Formula P)) (φ : S5Formula P) : Prop :=
  S5AxProvable (widthAxiomSet k) Γ φ
theorem s5WidthProvable_def {P : Type u} (k : ℕ) (Γ : Set (S5Formula P)) (φ : S5Formula P) :
    S5WidthProvable k Γ φ = S5AxProvable (widthAxiomSet k) Γ φ := by rfl
@[simp, grind =] theorem s5WidthProvable_iff {P : Type u} {k : ℕ} {Γ : Set (S5Formula P)}
    {φ : S5Formula P} :
    S5WidthProvable k Γ φ ↔ S5AxProvable (widthAxiomSet k) Γ φ := by rfl

namespace S5AxProvable
variable {P : Type u} {Ax Ax' Γ Δ : Set (S5Formula P)}

/-- Induction principle for `S5AxProvable Ax Δ` grouping all logical and extension axioms into
`S5AxProvable Ax ∅`. -/
theorem ind_on_hyp {motive : S5Formula P → Prop}
    (hhyp : ∀ {ψ : S5Formula P}, ψ ∈ Δ → motive ψ)
    (hax : ∀ {ψ : S5Formula P}, S5AxProvable Ax ∅ ψ → motive ψ)
    (hmp : ∀ {φ ψ : S5Formula P}, motive φ → motive (.impl φ ψ) → motive ψ)
    (hnec : ∀ {φ : S5Formula P}, motive φ → motive (.box φ))
    {ψ : S5Formula P} (h : S5AxProvable Ax Δ ψ) : motive ψ := by
  induction h with
  | hyp hmem => exact hhyp hmem
  | ax_ext hmem => exact hax (.ax_ext hmem)
  | bl_a1 φ ψ χ => exact hax (.bl_a1 φ ψ χ)
  | bl_a2 φ ψ => exact hax (.bl_a2 φ ψ)
  | bl_a3 φ ψ => exact hax (.bl_a3 φ ψ)
  | bl_a4 φ ψ => exact hax (.bl_a4 φ ψ)
  | bl_a5a φ ψ χ => exact hax (.bl_a5a φ ψ χ)
  | bl_a5b φ ψ χ => exact hax (.bl_a5b φ ψ χ)
  | bl_a6 φ ψ χ => exact hax (.bl_a6 φ ψ χ)
  | bl_a7 φ => exact hax (.bl_a7 φ)
  | luk_dn φ => exact hax (.luk_dn φ)
  | modal_box_counit φ => exact hax (.modal_box_counit φ)
  | modal_dia_unit φ => exact hax (.modal_dia_unit φ)
  | modal_box_imp_right hν φ => exact hax (.modal_box_imp_right hν φ)
  | modal_box_imp_left φ hν => exact hax (.modal_box_imp_left φ hν)
  | modal_box_join φ hν => exact hax (.modal_box_join φ hν)
  | modal_dia_conj_self φ => exact hax (.modal_dia_conj_self φ)
  | mp _ _ ih₁ ih₂ => exact hmp ih₁ ih₂
  | nec _ ih => exact hnec ih

/-- Cut-style transfer of `S5AxProvable` when every element of `Ax` and `Δ` is provable in
`S5AxProvable Ax' Γ`. -/
theorem of_forall_provable {φ : S5Formula P} (h : S5AxProvable Ax Δ φ)
    (hAx : ∀ α ∈ Ax, S5AxProvable Ax' Γ α) (hΔ : ∀ ψ ∈ Δ, S5AxProvable Ax' Γ ψ) :
    S5AxProvable Ax' Γ φ := by
  induction h with
  | hyp hmem => exact hΔ _ hmem
  | ax_ext hmem => exact hAx _ hmem
  | bl_a1 φ ψ χ => exact bl_a1 φ ψ χ
  | bl_a2 φ ψ => exact bl_a2 φ ψ
  | bl_a3 φ ψ => exact bl_a3 φ ψ
  | bl_a4 φ ψ => exact bl_a4 φ ψ
  | bl_a5a φ ψ χ => exact bl_a5a φ ψ χ
  | bl_a5b φ ψ χ => exact bl_a5b φ ψ χ
  | bl_a6 φ ψ χ => exact bl_a6 φ ψ χ
  | bl_a7 φ => exact bl_a7 φ
  | luk_dn φ => exact luk_dn φ
  | modal_box_counit φ => exact modal_box_counit φ
  | modal_dia_unit φ => exact modal_dia_unit φ
  | modal_box_imp_right hν φ => exact modal_box_imp_right hν φ
  | modal_box_imp_left φ hν => exact modal_box_imp_left φ hν
  | modal_box_join φ hν => exact modal_box_join φ hν
  | modal_dia_conj_self φ => exact modal_dia_conj_self φ
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
  | nec _ ih => exact nec ih

/-- Monotonicity of `S5AxProvable` in both the extension axiom set and the hypothesis set. -/
theorem mono (hAx : Ax ⊆ Ax') (hΓ : Γ ⊆ Δ) {φ : S5Formula P} (h : S5AxProvable Ax Γ φ) :
    S5AxProvable Ax' Δ φ :=
  h.of_forall_provable (fun _ hα ↦ ax_ext (hAx hα)) (fun _ hψ ↦ hyp (hΓ hψ))

/-- Syllogistic transitivity of implication. -/
theorem impl_trans {φ ψ χ : S5Formula P} (h₁ : S5AxProvable Ax Γ (.impl φ ψ))
    (h₂ : S5AxProvable Ax Γ (.impl ψ χ)) : S5AxProvable Ax Γ (.impl φ χ) :=
  mp h₂ (mp h₁ (bl_a1 φ ψ χ))

/-- Residuation uncurrying: from `φ → (ψ → χ)` infer `(φ * ψ) → χ`. -/
theorem uncurry {φ ψ χ : S5Formula P} (h : S5AxProvable Ax Γ (.impl φ (.impl ψ χ))) :
    S5AxProvable Ax Γ (.impl (.conj φ ψ) χ) := mp h (bl_a5a φ ψ χ)

/-- Residuation currying: from `(φ * ψ) → χ` infer `φ → (ψ → χ)`. -/
theorem curry {φ ψ χ : S5Formula P} (h : S5AxProvable Ax Γ (.impl (.conj φ ψ) χ)) :
    S5AxProvable Ax Γ (.impl φ (.impl ψ χ)) := mp h (bl_a5b φ ψ χ)

/-- Weakening schema `φ → (ψ → φ)`. -/
theorem ax_k (φ ψ : S5Formula P) : S5AxProvable Ax Γ (.impl φ (.impl ψ φ)) := curry (bl_a2 φ ψ)

/-- Weakening rule: from `φ` infer `ψ → φ`. -/
theorem wk {φ : S5Formula P} (h : S5AxProvable Ax Γ φ) (ψ : S5Formula P) :
    S5AxProvable Ax Γ (.impl ψ φ) := mp h (ax_k φ ψ)

/-- Provability of truth `⊤`. -/
theorem top : S5AxProvable Ax Γ .top := by rw [S5Formula.top_def]; exact bl_a7 .bot

/-- Provability of `φ → ⊤`. -/
theorem impl_top (φ : S5Formula P) : S5AxProvable Ax Γ (.impl φ .top) := wk top φ

/-- Reflexivity of implication `φ → φ`. -/
theorem impl_refl (φ : S5Formula P) : S5AxProvable Ax Γ (.impl φ φ) :=
  mp top (curry (impl_trans (bl_a3 .top φ) (bl_a2 φ .top)))

/-- Permutation of antecedents: from `φ → (ψ → χ)` infer `ψ → (φ → χ)`. -/
theorem perm {φ ψ χ : S5Formula P} (h : S5AxProvable Ax Γ (.impl φ (.impl ψ χ))) :
    S5AxProvable Ax Γ (.impl ψ (.impl φ χ)) := curry (impl_trans (bl_a3 ψ φ) (uncurry h))

/-- Left-unit elimination `(⊤ * φ) → φ`. -/
theorem top_conj (φ : S5Formula P) : S5AxProvable Ax Γ (.impl (.conj .top φ) φ) :=
  impl_trans (bl_a3 .top φ) (bl_a2 φ .top)

/-- Left-unit introduction `φ → (⊤ * φ)`. -/
theorem conj_top_intro (φ : S5Formula P) : S5AxProvable Ax Γ (.impl φ (.conj .top φ)) :=
  mp top (curry (impl_refl (.conj .top φ)))

/-- Left monotonicity of strong conjunction. -/
theorem conj_mono_left {φ₁ φ₂ : S5Formula P} (h : S5AxProvable Ax Γ (.impl φ₁ φ₂))
    (ψ : S5Formula P) : S5AxProvable Ax Γ (.impl (.conj φ₁ ψ) (.conj φ₂ ψ)) :=
  uncurry (impl_trans h (curry (impl_refl (.conj φ₂ ψ))))

/-- Right monotonicity of strong conjunction. -/
theorem conj_mono_right (φ : S5Formula P) {ψ₁ ψ₂ : S5Formula P}
    (h : S5AxProvable Ax Γ (.impl ψ₁ ψ₂)) :
    S5AxProvable Ax Γ (.impl (.conj φ ψ₁) (.conj φ ψ₂)) :=
  impl_trans (bl_a3 φ ψ₁) (impl_trans (conj_mono_left h φ) (bl_a3 ψ₂ φ))

/-- Bilateral monotonicity of strong conjunction. -/
theorem conj_mono {φ₁ φ₂ ψ₁ ψ₂ : S5Formula P}
    (hφ : S5AxProvable Ax Γ (.impl φ₁ φ₂)) (hψ : S5AxProvable Ax Γ (.impl ψ₁ ψ₂)) :
    S5AxProvable Ax Γ (.impl (.conj φ₁ ψ₁) (.conj φ₂ ψ₂)) :=
  impl_trans (conj_mono_left hφ ψ₁) (conj_mono_right φ₂ hψ)

/-- Left-to-right associativity `((φ * ψ) * χ) → (φ * (ψ * χ))`. -/
theorem conj_assoc_left (φ ψ χ : S5Formula P) :
    S5AxProvable Ax Γ (.impl (.conj (.conj φ ψ) χ) (.conj φ (.conj ψ χ))) :=
  uncurry (uncurry (impl_trans (curry (impl_refl (.conj φ (.conj ψ χ))))
    (bl_a5b ψ χ (.conj φ (.conj ψ χ)))))

/-- Right-to-left associativity `(φ * (ψ * χ)) → ((φ * ψ) * χ)`. -/
theorem conj_assoc_right (φ ψ χ : S5Formula P) :
    S5AxProvable Ax Γ (.impl (.conj φ (.conj ψ χ)) (.conj (.conj φ ψ) χ)) :=
  uncurry (impl_trans (curry (curry (impl_refl (.conj (.conj φ ψ) χ))))
    (bl_a5a ψ χ (.conj (.conj φ ψ) χ)))

/-- Antitone-monotone variance of implication `(φ₁ → ψ₁) → (φ₂ → ψ₂)` from `φ₂ → φ₁` and
`ψ₁ → ψ₂`. -/
theorem impl_mono {φ₁ φ₂ ψ₁ ψ₂ : S5Formula P}
    (hφ : S5AxProvable Ax Γ (.impl φ₂ φ₁)) (hψ : S5AxProvable Ax Γ (.impl ψ₁ ψ₂)) :
    S5AxProvable Ax Γ (.impl (.impl φ₁ ψ₁) (.impl φ₂ ψ₂)) :=
  curry (impl_trans (conj_mono_right (.impl φ₁ ψ₁) hφ)
    (impl_trans (uncurry (impl_refl (.impl φ₁ ψ₁))) hψ))

/-- Left projection `(φ ∧ ψ) → φ` of lattice meet. -/
theorem meet_le_left (φ ψ : S5Formula P) : S5AxProvable Ax Γ (.impl (.meet φ ψ) φ) := by
  rw [S5Formula.meet_def]; exact bl_a2 φ (.impl φ ψ)

/-- Right projection `(φ ∧ ψ) → ψ` of lattice meet. -/
theorem meet_le_right (φ ψ : S5Formula P) : S5AxProvable Ax Γ (.impl (.meet φ ψ) ψ) := by
  rw [S5Formula.meet_def]; exact impl_trans (bl_a4 φ ψ) (bl_a2 ψ (.impl ψ φ))

/-- Greatest-lower-bound property of lattice meet: from `χ → φ` and `χ → ψ` infer `χ → (φ ∧ ψ)`. -/
theorem le_meet {φ ψ χ : S5Formula P} (h₁ : S5AxProvable Ax Γ (.impl χ φ))
    (h₂ : S5AxProvable Ax Γ (.impl χ ψ)) : S5AxProvable Ax Γ (.impl χ (.meet φ ψ)) := by
  have hc₁ : S5AxProvable Ax Γ (.impl (.impl φ ψ) (.impl χ (.meet φ ψ))) := by
    rw [S5Formula.meet_def]; exact perm (impl_trans h₁ (curry (impl_refl (.conj φ (.impl φ ψ)))))
  have hc₂ : S5AxProvable Ax Γ (.impl (.impl ψ φ) (.impl χ (.meet φ ψ))) := by
    have hsym : S5AxProvable Ax Γ (.impl (.meet ψ φ) (.meet φ ψ)) := by
      rw [S5Formula.meet_def, S5Formula.meet_def]; exact bl_a4 ψ φ
    have h₀ : S5AxProvable Ax Γ (.impl (.impl ψ φ) (.impl χ (.meet ψ φ))) := by
      rw [S5Formula.meet_def]; exact perm (impl_trans h₂ (curry (impl_refl (.conj ψ (.impl ψ φ)))))
    exact impl_trans h₀ (impl_mono (impl_refl χ) hsym)
  exact mp hc₂ (mp hc₁ (bl_a6 φ ψ (.impl χ (.meet φ ψ))))

/-- Left injection `φ → (φ ∨ ψ)` into lattice join. -/
theorem le_join_left (φ ψ : S5Formula P) : S5AxProvable Ax Γ (.impl φ (.join φ ψ)) := by
  rw [S5Formula.join_def]
  exact le_meet (curry (impl_trans (bl_a3 φ (.impl φ ψ)) (uncurry (impl_refl (.impl φ ψ)))))
    (ax_k φ (.impl ψ φ))

/-- Right injection `ψ → (φ ∨ ψ)` into lattice join. -/
theorem le_join_right (φ ψ : S5Formula P) : S5AxProvable Ax Γ (.impl ψ (.join φ ψ)) := by
  rw [S5Formula.join_def]
  exact le_meet (ax_k ψ (.impl φ ψ))
    (curry (impl_trans (bl_a3 ψ (.impl ψ φ)) (uncurry (impl_refl (.impl ψ φ)))))

/-- Least-upper-bound elimination of lattice join: from `φ → χ` and `ψ → χ` infer `(φ ∨ ψ) → χ`. -/
theorem join_le {φ ψ χ : S5Formula P} (h₁ : S5AxProvable Ax Γ (.impl φ χ))
    (h₂ : S5AxProvable Ax Γ (.impl ψ χ)) : S5AxProvable Ax Γ (.impl (.join φ ψ) χ) := by
  have hc₁ : S5AxProvable Ax Γ (.impl (.impl φ ψ) (.impl (.join φ ψ) χ)) := by
    refine perm (impl_trans ?_ (impl_mono (impl_refl (.impl φ ψ)) h₂))
    rw [S5Formula.join_def]; exact meet_le_left _ _
  have hc₂ : S5AxProvable Ax Γ (.impl (.impl ψ φ) (.impl (.join φ ψ) χ)) := by
    refine perm (impl_trans ?_ (impl_mono (impl_refl (.impl ψ φ)) h₁))
    rw [S5Formula.join_def]; exact meet_le_right _ _
  exact mp hc₂ (mp hc₁ (bl_a6 φ ψ (.impl (.join φ ψ) χ)))

/-- Commutativity `(φ ∨ ψ) → (ψ ∨ φ)` of lattice join. -/
theorem join_comm (φ ψ : S5Formula P) : S5AxProvable Ax Γ (.impl (.join φ ψ) (.join ψ φ)) :=
  join_le (le_join_right ψ φ) (le_join_left ψ φ)

/-- Idempotence `(φ ∨ φ) → φ` of lattice join. -/
theorem join_idem (φ : S5Formula P) : S5AxProvable Ax Γ (.impl (.join φ φ) φ) :=
  join_le (impl_refl φ) (impl_refl φ)

/-- Bilateral monotonicity of lattice join. -/
theorem join_mono {φ₁ φ₂ ψ₁ ψ₂ : S5Formula P}
    (hφ : S5AxProvable Ax Γ (.impl φ₁ φ₂)) (hψ : S5AxProvable Ax Γ (.impl ψ₁ ψ₂)) :
    S5AxProvable Ax Γ (.impl (.join φ₁ ψ₁) (.join φ₂ ψ₂)) :=
  join_le (impl_trans hφ (le_join_left φ₂ ψ₂)) (impl_trans hψ (le_join_right φ₂ ψ₂))

/-- Left-to-right associativity `((φ ∨ ψ) ∨ χ) → (φ ∨ (ψ ∨ χ))` of lattice join. -/
theorem join_assoc_left (φ ψ χ : S5Formula P) :
    S5AxProvable Ax Γ (.impl (.join (.join φ ψ) χ) (.join φ (.join ψ χ))) :=
  join_le (join_mono (impl_refl φ) (le_join_left ψ χ))
    (impl_trans (le_join_right ψ χ) (le_join_right φ (.join ψ χ)))

/-- Right-to-left associativity `(φ ∨ (ψ ∨ χ)) → ((φ ∨ ψ) ∨ χ)` of lattice join. -/
theorem join_assoc_right (φ ψ χ : S5Formula P) :
    S5AxProvable Ax Γ (.impl (.join φ (.join ψ χ)) (.join (.join φ ψ) χ)) :=
  join_le (impl_trans (le_join_left φ ψ) (le_join_left (.join φ ψ) χ))
    (join_mono (le_join_right φ ψ) (impl_refl χ))

/-- Disjunctive Modus Ponens schema `(χ ∨ θ) → ((χ ∨ (θ → ψ)) → (χ ∨ ψ))`. -/
theorem join_mp (χ θ ψ : S5Formula P) :
    S5AxProvable Ax Γ (.impl (.join χ θ) (.impl (.join χ (.impl θ ψ)) (.join χ ψ))) :=
  join_le (impl_trans (le_join_left χ ψ) (ax_k (.join χ ψ) (.join χ (.impl θ ψ))))
    (perm (join_le (impl_trans (le_join_left χ ψ) (ax_k (.join χ ψ) θ))
      (impl_mono (impl_refl θ) (le_join_right χ ψ))))

/-- Prelinearity tautology `(φ → ψ) ∨ (ψ → φ)`. -/
theorem prelin_join (φ ψ : S5Formula P) :
    S5AxProvable Ax Γ (.join (.impl φ ψ) (.impl ψ φ)) :=
  mp (le_join_right (.impl φ ψ) (.impl ψ φ))
    (mp (le_join_left (.impl φ ψ) (.impl ψ φ)) (bl_a6 φ ψ (.join (.impl φ ψ) (.impl ψ φ))))

/-- Implicational prelinearity `⊤ → ((φ → ψ) ∨ (ψ → φ))`. -/
theorem prelin (φ ψ : S5Formula P) :
    S5AxProvable Ax Γ (.impl .top (.join (.impl φ ψ) (.impl ψ φ))) := wk (prelin_join φ ψ) .top

/-- Bi-implication introduction from `φ → ψ` and `ψ → φ`. -/
theorem iff_intro {φ ψ : S5Formula P} (h₁ : S5AxProvable Ax Γ (.impl φ ψ))
    (h₂ : S5AxProvable Ax Γ (.impl ψ φ)) : S5AxProvable Ax Γ (.iff φ ψ) := by
  rw [S5Formula.iff_def]; exact mp top (le_meet (wk h₁ .top) (wk h₂ .top))

/-- Left projection `(φ ≡ ψ)` yields `φ → ψ`. -/
theorem iff_elim_left {φ ψ : S5Formula P} (h : S5AxProvable Ax Γ (.iff φ ψ)) :
    S5AxProvable Ax Γ (.impl φ ψ) := by rw [S5Formula.iff_def] at h; exact mp h (meet_le_left _ _)

/-- Right projection `(φ ≡ ψ)` yields `ψ → φ`. -/
theorem iff_elim_right {φ ψ : S5Formula P} (h : S5AxProvable Ax Γ (.iff φ ψ)) :
    S5AxProvable Ax Γ (.impl ψ φ) := by rw [S5Formula.iff_def] at h; exact mp h (meet_le_right _ _)

@[simp, grind =] theorem iff_iff {φ ψ : S5Formula P} :
    S5AxProvable Ax Γ (.iff φ ψ) ↔
      S5AxProvable Ax Γ (.impl φ ψ) ∧ S5AxProvable Ax Γ (.impl ψ φ) :=
  ⟨fun h ↦ ⟨iff_elim_left h, iff_elim_right h⟩, fun ⟨h₁, h₂⟩ ↦ iff_intro h₁ h₂⟩

/-- Monotonicity of `□`: from `φ → ψ` infer `□ φ → □ ψ`. -/
theorem box_mono {φ ψ : S5Formula P} (h : S5AxProvable Ax Γ (.impl φ ψ)) :
    S5AxProvable Ax Γ (.impl (.box φ) (.box ψ)) :=
  mp (nec (impl_trans (modal_box_counit φ) h)) (modal_box_imp_right (.box φ) ψ)

/-- Monotonicity of `⋄`: from `φ → ψ` infer `⋄ φ → ⋄ ψ`. -/
theorem dia_mono {φ ψ : S5Formula P} (h : S5AxProvable Ax Γ (.impl φ ψ)) :
    S5AxProvable Ax Γ (.impl (.dia φ) (.dia ψ)) :=
  mp (nec (impl_trans h (modal_dia_unit ψ))) (modal_box_imp_left φ (.dia ψ))

/-- Left modal-join distribution `□ (ν ∨ α) → (ν ∨ □ α)` for modal combinations `ν`. -/
theorem modal_box_join_left {ν : S5Formula P} (hν : ν.IsModalComb) (α : S5Formula P) :
    S5AxProvable Ax Γ (.impl (.box (.join ν α)) (.join ν (.box α))) :=
  impl_trans (box_mono (join_comm ν α)) (impl_trans (modal_box_join α hν) (join_comm (.box α) ν))

/-- Every modal combination `ν` provably implies its necessitation `□ ν`. -/
theorem imp_box_of_isModalComb {ν : S5Formula P} (hν : ν.IsModalComb) :
    S5AxProvable Ax Γ (.impl ν (.box ν)) :=
  mp (nec (impl_refl ν)) (modal_box_imp_right hν ν)

/-- Every modal combination `ν` is provably bi-equivalent to its necessitation `□ ν`. -/
theorem iff_box_of_isModalComb {ν : S5Formula P} (hν : ν.IsModalComb) :
    S5AxProvable Ax Γ (.iff ν (.box ν)) :=
  iff_intro (imp_box_of_isModalComb hν) (modal_box_counit ν)

end S5AxProvable

/-! ### Section 2: Semantic Soundness and Pigeonhole Soundness of `(W_k)` -/

section Soundness
open BLAlgebra

private theorem mvImp_bl_a1 {B : Type*} [MVAlgebra B] (a b c : B) :
    mvImp (mvImp a b) (mvImp (mvImp b c) (mvImp a c)) = mvOne := by
  rw [← mvLe_iff_mvImp_eq_one, ← toAsResiduatedLattice_le_iff,
    ← toAsResiduatedLattice_mvImp_eq_resid, ← toAsResiduatedLattice_mvImp_eq_resid,
    ← toAsResiduatedLattice_mvImp_eq_resid, ← toAsResiduatedLattice_mvImp_eq_resid]
  exact resid_le_resid_resid _ _ _

private theorem mvImp_bl_a2 {B : Type*} [MVAlgebra B] (a b : B) : mvImp (mvMul a b) a = mvOne := by
  rw [← mvLe_iff_mvImp_eq_one, ← toAsResiduatedLattice_le_iff, toAsResiduatedLattice_mvMul]
  exact mul_le_left _ _

private theorem mvImp_bl_a3 {B : Type*} [MVAlgebra B] (a b : B) :
    mvImp (mvMul a b) (mvMul b a) = mvOne := by rw [mvMul_comm, mvImp_self]

private theorem mvImp_bl_a4 {B : Type*} [MVAlgebra B] (a b : B) :
    mvImp (mvMul a (mvImp a b)) (mvMul b (mvImp b a)) = mvOne := by
  rw [← mvInf_eq_mvMul_mvImp, ← mvInf_eq_mvMul_mvImp, ← toAsResiduatedLattice.apply_eq_iff_eq]
  rw [← toAsResiduatedLattice_mvImp_eq_resid, toAsResiduatedLattice_mvOne,
    toAsResiduatedLattice_mvInf, toAsResiduatedLattice_mvInf, inf_comm, resid_self]

private theorem mvImp_bl_a5a {B : Type*} [MVAlgebra B] (a b c : B) :
    mvImp (mvImp a (mvImp b c)) (mvImp (mvMul a b) c) = mvOne := by
  rw [← mvLe_iff_mvImp_eq_one, ← toAsResiduatedLattice_le_iff,
    ← toAsResiduatedLattice_mvImp_eq_resid, ← toAsResiduatedLattice_mvImp_eq_resid,
    ← toAsResiduatedLattice_mvImp_eq_resid, toAsResiduatedLattice_mvMul, resid_resid_eq_mul_resid]

private theorem mvImp_bl_a5b {B : Type*} [MVAlgebra B] (a b c : B) :
    mvImp (mvImp (mvMul a b) c) (mvImp a (mvImp b c)) = mvOne := by
  rw [← mvLe_iff_mvImp_eq_one, ← toAsResiduatedLattice_le_iff,
    ← toAsResiduatedLattice_mvImp_eq_resid, ← toAsResiduatedLattice_mvImp_eq_resid,
    ← toAsResiduatedLattice_mvImp_eq_resid, toAsResiduatedLattice_mvMul, resid_resid_eq_mul_resid]

private theorem mvImp_bl_a6 {B : Type*} [MVAlgebra B] (a b c : B) :
    mvImp (mvImp (mvImp a b) c) (mvImp (mvImp (mvImp b a) c) c) = mvOne := by
  rw [← mvLe_iff_mvImp_eq_one, ← toAsResiduatedLattice_le_iff,
    ← toAsResiduatedLattice_mvImp_eq_resid, ← toAsResiduatedLattice_mvImp_eq_resid,
    ← toAsResiduatedLattice_mvImp_eq_resid, ← toAsResiduatedLattice_mvImp_eq_resid,
    ← toAsResiduatedLattice_mvImp_eq_resid, le_resid_iff]
  refine (mul_le_inf _ _).trans ?_
  rw [← sup_resid, resid_sup_resid, one_resid]

/-- Universe-polymorphic soundness of `S5AxProvable Ax Γ` in any safe MV-chain model validating
both `Ax` and `Γ`. -/
theorem S5AxProvable.sound_mvChain_model {P : Type u} {A : Type v} [MVAlgebra A]
    (hchain : IsMVChain A) {K : S5Model.{u, v, w} P A} (hK : K.IsSafe)
    {Ax Γ : Set (S5Formula P)} {φ : S5Formula P} (hprov : S5AxProvable Ax Γ φ)
    (hAx : K.IsModelOf hK Ax) (hmod : K.IsModelOf hK Γ) : K.ModelsFormula hK φ := by
  rw [S5Model.isModelOf_iff] at hAx hmod
  rw [S5Model.modelsFormula_iff]
  induction hprov with
  | hyp hmem => exact hmod _ hmem
  | ax_ext hmem => exact hAx _ hmem
  | bl_a1 α β γ => intro x; simp [mvImp_bl_a1]
  | bl_a2 α β => intro x; simp [mvImp_bl_a2]
  | bl_a3 α β => intro x; simp [mvImp_bl_a3]
  | bl_a4 α β => intro x; simp [mvImp_bl_a4]
  | bl_a5a α β γ => intro x; simp [mvImp_bl_a5a]
  | bl_a5b α β γ => intro x; simp [mvImp_bl_a5b]
  | bl_a6 α β γ => intro x; simp [mvImp_bl_a6]
  | bl_a7 α => intro x; simp
  | luk_dn α => intro x; simp
  | modal_box_counit α =>
    intro x; simp only [S5Model.IsSafe.truthValue_impl, ← mvLe_iff_mvImp_eq_one,
      ← toAsResiduatedLattice_le_iff]
    exact (hK.isGLB_truthValue_box α x).1 ⟨x, rfl⟩
  | modal_dia_unit α =>
    intro x; simp only [S5Model.IsSafe.truthValue_impl, ← mvLe_iff_mvImp_eq_one,
      ← toAsResiduatedLattice_le_iff]
    exact (hK.isLUB_truthValue_dia α x).1 ⟨x, rfl⟩
  | modal_box_imp_right hν α =>
    intro x; simp only [S5Model.IsSafe.truthValue_impl, ← mvLe_iff_mvImp_eq_one,
      ← toAsResiduatedLattice_le_iff, ← toAsResiduatedLattice_mvImp_eq_resid, le_resid_iff]
    refine (hK.isGLB_truthValue_box α x).2 ?_
    rintro _ ⟨y, rfl⟩; dsimp only [Function.comp_apply]
    rw [← hK.truthValue_const_of_isModalComb hν y x, ← le_resid_iff,
      toAsResiduatedLattice_mvImp_eq_resid, ← hK.truthValue_impl]
    exact (hK.isGLB_truthValue_box (.impl _ α) x).1 ⟨y, rfl⟩
  | modal_box_imp_left α hν =>
    intro x; simp only [S5Model.IsSafe.truthValue_impl, ← mvLe_iff_mvImp_eq_one,
      ← toAsResiduatedLattice_le_iff, ← toAsResiduatedLattice_mvImp_eq_resid, le_resid_iff]
    rw [_root_.mul_comm, ← le_resid_iff]
    refine (hK.isLUB_truthValue_dia α x).2 ?_
    rintro _ ⟨y, rfl⟩; dsimp only [Function.comp_apply]
    rw [le_resid_iff, _root_.mul_comm, ← le_resid_iff,
      ← hK.truthValue_const_of_isModalComb hν y x, toAsResiduatedLattice_mvImp_eq_resid,
      ← hK.truthValue_impl]
    exact (hK.isGLB_truthValue_box (.impl α _) x).1 ⟨y, rfl⟩
  | @modal_box_join α ν hν =>
    intro x; simp only [S5Model.IsSafe.truthValue_impl, S5Model.IsSafe.truthValue_join,
      ← mvLe_iff_mvImp_eq_one, ← toAsResiduatedLattice_le_iff, toAsResiduatedLattice_mvSup]
    have htot := (isMVChain_iff.mp hchain).2
    by_cases hall : ∀ y : K.X, mvLe (hK.truthValue ν x) (hK.truthValue α y)
    · refine le_trans ?_ le_sup_left
      refine (hK.isGLB_truthValue_box α x).2 ?_
      rintro _ ⟨y, rfl⟩; dsimp only [Function.comp_apply]
      have hle : toAsResiduatedLattice (hK.truthValue (.join α ν) y) =
          toAsResiduatedLattice (hK.truthValue α y) := by
        rw [hK.truthValue_join, ← hK.truthValue_const_of_isModalComb hν x y, mvSup_comm,
          mvSup_eq_right_of_mvLe (hall y)]
      exact hle ▸ (hK.isGLB_truthValue_box (.join α ν) x).1 ⟨y, rfl⟩
    · push Not at hall
      obtain ⟨y₀, hy₀⟩ := hall
      have hy₀' : mvLe (hK.truthValue α y₀) (hK.truthValue ν x) := (htot _ _).resolve_right hy₀
      refine le_trans ?_ le_sup_right
      have hle : toAsResiduatedLattice (hK.truthValue (.join α ν) y₀) =
          toAsResiduatedLattice (hK.truthValue ν x) := by
        rw [hK.truthValue_join, ← hK.truthValue_const_of_isModalComb hν x y₀,
          mvSup_eq_right_of_mvLe hy₀']
      exact hle ▸ (hK.isGLB_truthValue_box (.join α ν) x).1 ⟨y₀, rfl⟩
  | modal_dia_conj_self α =>
    intro x
    have htot := (isMVChain_iff.mp hchain).2
    suffices heq : hK.truthValue (.dia (.conj α α)) x =
        mvMul (hK.truthValue (.dia α) x) (hK.truthValue (.dia α) x) by
      simp [heq, mvImp_self, mvInf_self]
    apply toAsResiduatedLattice.injective
    rw [toAsResiduatedLattice_mvMul]
    refine le_antisymm ?_ ?_
    · refine (hK.isLUB_truthValue_dia (.conj α α) x).2 ?_
      rintro _ ⟨y, rfl⟩
      simp only [Function.comp_apply, S5Model.IsSafe.truthValue_conj, toAsResiduatedLattice_mvMul]
      exact BLAlgebra.mul_le_mul ((hK.isLUB_truthValue_dia α x).1 ⟨y, rfl⟩)
        ((hK.isLUB_truthValue_dia α x).1 ⟨y, rfl⟩)
    · rw [← le_resid_iff]
      refine (hK.isLUB_truthValue_dia α x).2 ?_
      rintro _ ⟨y, rfl⟩
      rw [le_resid_iff, _root_.mul_comm, ← le_resid_iff]
      refine (hK.isLUB_truthValue_dia α x).2 ?_
      rintro _ ⟨z, rfl⟩
      rw [le_resid_iff]
      simp only [Function.comp_apply]
      rcases htot (hK.truthValue α y) (hK.truthValue α z) with hyz | hzy
      · refine (BLAlgebra.mul_le_mul_left (toAsResiduatedLattice_le_iff.mpr hyz) _).trans ?_
        simpa [toAsResiduatedLattice_mvMul] using
          (hK.isLUB_truthValue_dia (.conj α α) x).1 ⟨z, rfl⟩
      · refine (BLAlgebra.mul_le_mul_right (toAsResiduatedLattice_le_iff.mpr hzy) _).trans ?_
        simpa [toAsResiduatedLattice_mvMul] using
          (hK.isLUB_truthValue_dia (.conj α α) x).1 ⟨y, rfl⟩
  | mp _ _ ih₁ ih₂ =>
    intro x; have h1 := ih₁ x; have h2 := ih₂ x; rw [hK.truthValue_impl, h1, one_mvImp] at h2
    exact h2
  | nec _ ih =>
    intro x; apply toAsResiduatedLattice.injective; rw [toAsResiduatedLattice_mvOne]
    refine one_le_iff.mp ((hK.isGLB_truthValue_box _ x).2 ?_)
    rintro _ ⟨y, rfl⟩; simp [ih y]

/-- Soundness of `S5(ℒ)` with respect to `S5(𝕄𝕍_to)`. -/
theorem S5Provable.sound_mvTo {P : Type u} {Γ : Set (S5Formula P)} {φ : S5Formula P}
    (h : S5Provable Γ φ) : S5EntailsMVTo Γ φ := by
  rw [s5EntailsMVTo_iff]; rw [s5Provable_iff] at h
  intro _ _ hchain _ hK hmod
  exact S5AxProvable.sound_mvChain_model hchain hK h
    ((S5Model.isModelOf_iff hK).mpr fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)) hmod

/-- Soundness of `S5(ℒ)` with respect to standard semantics `S5([0, 1]_Ł)`. -/
theorem S5Provable.sound_std {P : Type u} {Γ : Set (S5Formula P)} {φ : S5Formula P}
    (h : S5Provable Γ φ) : S5EntailsStd Γ φ :=
  h.sound_mvTo.to_std

private theorem foldr_inf_le_of_mem {L : Type*} [SemilatticeInf L] [OrderTop L]
    {a : L} {l : List L} (ha : a ∈ l) : l.foldr (· ⊓ ·) ⊤ ≤ a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact inf_le_left
    · exact inf_le_of_right_le (ih hmem)

private theorem le_foldr_sup_of_mem {L : Type*} [SemilatticeSup L] [OrderBot L]
    {a : L} {l : List L} (ha : a ∈ l) : a ≤ l.foldr (· ⊔ ·) ⊥ := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_sup_left
    · exact le_sup_of_le_right (ih hmem)

/-- Pigeonhole soundness of the bounded-width schema `(W_k)` in every safe standard `[0, 1]_Ł`
model `K` whose world universe `K.X` has cardinality at most `k`. -/
theorem widthAxiom_sound_std {P : Type u} {k : ℕ} (φ : Fin (k + 1) → S5Formula P)
    (K : S5Model.{u, 0, w} P unitInterval) (hK : K.IsSafe)
    (hcard : Cardinal.mk K.X ≤ (k : Cardinal.{w})) :
    K.ModelsFormula hK (S5Formula.widthAxiom φ) := by
  obtain ⟨hfin, hnat⟩ := cardinal_mk_le_nat_iff.mp hcard
  let _ : Fintype K.X := Fintype.ofFinite K.X
  rw [Nat.card_eq_fintype_card] at hnat
  let idx : K.X → Fin (k + 1) := fun y ↦
    Classical.choose
      (Finset.exists_min_image Finset.univ (fun i : Fin (k + 1) ↦ hK.truthValue (φ i) y)
        Finset.univ_nonempty)
  have hidx_min (y : K.X) (i : Fin (k + 1)) :
      hK.truthValue (φ (idx y)) y ≤ hK.truthValue (φ i) y :=
    (Classical.choose_spec
      (Finset.exists_min_image Finset.univ (fun i : Fin (k + 1) ↦ hK.truthValue (φ i) y)
        Finset.univ_nonempty)).2 i (Finset.mem_univ i)
  have hlt_card : (Finset.univ.image idx).card < (Finset.univ : Finset (Fin (k + 1))).card := by
    calc (Finset.univ.image idx).card ≤ (Finset.univ : Finset K.X).card := Finset.card_image_le
      _ = Fintype.card K.X := Finset.card_univ
      _ < k + 1 := Nat.lt_succ_of_le hnat
      _ = (Finset.univ : Finset (Fin (k + 1))).card := by simp
  obtain ⟨i_star, -, hi_star⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  have hne (y : K.X) : idx y ≠ i_star := fun h ↦
    hi_star (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, h⟩)
  rw [S5Model.modelsFormula_iff]
  intro x
  rw [S5Formula.widthAxiom_def, hK.truthValue_impl, ← mvLe_iff_mvImp_eq_one, mvLe_icc_iff]
  let pairs := ((List.finRange (k + 1)).product (List.finRange (k + 1))).filter
    (fun p ↦ decide (p.1 < p.2))
  have hL_le_box : hK.truthValue (.listMeet
      (pairs.map (fun p ↦ S5Formula.box (.join (φ p.1) (φ p.2))))) x ≤
      hK.truthValue (.box (φ i_star)) x := by
    rw [hK.truthValue_unitInterval_box]
    refine le_iInf fun y ↦ ?_
    let p : Fin (k + 1) × Fin (k + 1) :=
      if idx y < i_star then (idx y, i_star) else (i_star, idx y)
    have hp_lt : p.1 < p.2 := by
      rcases lt_or_gt_of_ne (hne y) with hlt | hgt
      · simp [p, hlt]
      · simp [p, not_lt.mpr hgt.le, hgt]
    have hp_mem : p ∈ pairs := by
      rcases p with ⟨i, j⟩; simp [pairs, List.pair_mem_product, List.mem_finRange, hp_lt]
    have hmeet_le : hK.truthValue (.listMeet
        (pairs.map (fun q ↦ S5Formula.box (.join (φ q.1) (φ q.2))))) x ≤
        hK.truthValue (.box (.join (φ p.1) (φ p.2))) x := by
      rw [← mvLe_icc_iff, ← toAsResiduatedLattice_le_iff, hK.truthValue_listMeet,
        toAsResiduatedLattice_ofAsResiduatedLattice]
      refine foldr_inf_le_of_mem (List.mem_map.mpr ?_)
      exact ⟨.box (.join (φ p.1) (φ p.2)), List.mem_map_of_mem hp_mem, rfl⟩
    have hbox_le : hK.truthValue (.box (.join (φ p.1) (φ p.2))) x ≤
        hK.truthValue (.join (φ p.1) (φ p.2)) y := by
      rw [hK.truthValue_unitInterval_box]; exact iInf_le _ y
    have hjoin_eq : hK.truthValue (.join (φ p.1) (φ p.2)) y = hK.truthValue (φ i_star) y := by
      rw [hK.truthValue_join]
      have hmin := hidx_min y i_star
      by_cases hlt : idx y < i_star
      · simp only [p, hlt, ↓reduceIte]; exact mvSup_eq_right_of_mvLe (mvLe_icc_iff.mpr hmin)
      · simp only [p, hlt, ↓reduceIte]; rw [mvSup_comm]
        exact mvSup_eq_right_of_mvLe (mvLe_icc_iff.mpr hmin)
    exact hmeet_le.trans (hbox_le.trans_eq hjoin_eq)
  have hbox_le_R : hK.truthValue (.box (φ i_star)) x ≤
      hK.truthValue (.listJoin ((List.finRange (k + 1)).map (fun i ↦ S5Formula.box (φ i)))) x := by
    rw [← mvLe_icc_iff, ← toAsResiduatedLattice_le_iff, hK.truthValue_listJoin,
      toAsResiduatedLattice_ofAsResiduatedLattice]
    refine le_foldr_sup_of_mem (List.mem_map.mpr ?_)
    exact ⟨.box (φ i_star), List.mem_map_of_mem (List.mem_finRange i_star), rfl⟩
  exact hL_le_box.trans hbox_le_R

/-- Soundness of `S5_k(ℒ)` with respect to bounded-width standard semantics `S5_k([0, 1]_Ł)`. -/
theorem S5WidthProvable.sound_std {P : Type u} {k : ℕ} {Γ : Set (S5Formula P)} {φ : S5Formula P}
    (h : S5WidthProvable k Γ φ) : S5WidthEntailsStd k Γ φ := by
  rw [s5WidthEntailsStd_iff]; rw [s5WidthProvable_iff] at h
  intro K hcard hK hmod
  exact S5AxProvable.sound_mvChain_model isMVChain_unitInterval hK h
    ((S5Model.isModelOf_iff hK).mpr fun _ hmem ↦ by
      obtain ⟨χ, rfl⟩ := mem_widthAxiomSet.mp hmem
      exact (S5Model.modelsFormula_iff hK).mp (widthAxiom_sound_std χ K hK hcard))
    hmod

end Soundness

end Papers.arxiv_2408_04757
