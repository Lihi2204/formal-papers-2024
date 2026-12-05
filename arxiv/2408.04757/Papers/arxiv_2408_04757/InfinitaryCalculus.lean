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

public import Papers.arxiv_2408_04757.S5LindenbaumSemantics
public import Mathlib.SetTheory.Ordinal.Family

import Mathlib.Data.Nat.Find

/-!
# Infinitary S5-Modal Łukasiewicz Calculi, Strong Standard Soundness, and Prelinear Extensions

Formalizes the parameterized infinitary Hilbert calculus `S5AxInfProvable Ax Γ` (`S5(ℒ)_∞`,
`S5_k(ℒ)_∞`, and Kułacka-style unboxed infinitary variant `S5(ℒ)_∞'`), its transfinite
successor-ordinal proof characterization (`IsOrdinalInfProof`), strong standard soundness with
respect to `[0, 1]_Ł` and bounded-width `[0, 1]_Ł` semantics, modal-combination and disjunctive
cut-style deduction lemmas, and the countable Henkin-style `□`-prelinear theory extension
construction from Section 3 (`main.tex` lines 426–533 and 585–592) of Castaño, Díaz Varela, and
Savoy (`arXiv:2408.04757v1`), proved completely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04757.S5AxInfProvable`, `S5InfProvable`, `S5WidthInfProvable`,
  `S5InfPrimeProvable`, `S5InfProvable.to_prime`: parameterized infinitary Hilbert provability,
  specializations to `S5(ℒ)_∞` and `S5_k(ℒ)_∞`, and Kułacka's unboxed infinitary calculus.
- `Papers.arxiv_2408_04757.IsOrdinalInfProof`,
  `S5AxInfProvable.iff_exists_ordinalInfProof`: transfinite successor-ordinal proof characterization
  of `S5AxInfProvable Ax Γ φ`.
- `Papers.arxiv_2408_04757.S5AxInfProvable.sound_std_model`, `S5InfProvable.sound_std`,
  `S5WidthInfProvable.sound_std`, `S5InfPrimeProvable.sound_std`: strong standard soundness over
  `[0, 1]_Ł` and bounded-width `[0, 1]_Ł` models.
- `Papers.arxiv_2408_04757.S5AxInfProvable.modal_box_join_left`,
  `S5AxInfProvable.iff_box_of_isModalComb`, `S5AxInfProvable.box_join_hyp_right`,
  `S5AxInfProvable.box_join_hyp`, `S5AxInfProvable.box_prelinearity_elim`,
  `S5AxInfProvable.join_box_cut` (and `S5InfProvable` specializations): modal-combination
  identities, disjunctive hypothesis elimination, monadic prelinearity case-splitting, and
  boxed-disjunct cut.
- `Papers.arxiv_2408_04757.IsAxInfTheory`, `IsInfTheory`, `IsBoxPrelinear`,
  `S5AxInfProvable.exists_isBoxPrelinear_extension`,
  `S5InfProvable.exists_isBoxPrelinear_extension`: `□`-prelinear infinitary theory extension from
  unprovable non-consequences over countable variable types.

## Source correspondence

Corresponds to Castaño, Díaz Varela, and Savoy (`arXiv:2408.04757v1`,
`main.tex`):
- Section 3 (`main.tex` lines 426–439, 606): infinitary rule `□Inf`, calculi `S5(ℒ)_∞` and
  `S5_k(ℒ)_∞`, and ordinal-length proof characterization `IsOrdinalInfProof`.
- Section 3 (`main.tex` lines 443–452, 601, 632, ):
  strong standard soundness for `S5(ℒ)_∞`, `S5_k(ℒ)_∞`, and `S5(ℒ)_∞'`.
- Section 3 (`main.tex` lines 454–508, ,
  , ,
  ): modal-combination properties and infinitary
  disjunctive elimination rules.
- Section 3 (`main.tex` lines 511–532, ): `□`-prelinear
  infinitary theory extension theorem.
- Section 3 (`main.tex` lines 585–591): alternative unboxed infinitary calculus `S5(ℒ)_∞'`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04757

open MVAlgebra MonadicMVAlgebra PaperLib PaperLib.MVAlgebra

universe u w

/-! ### Section 1: Infinitary Hilbert Calculi `S5AxInfProvable` and `S5InfPrimeProvable` -/

/-- Infinitary Hilbert provability `S5AxInfProvable Ax Γ φ` in the axiomatic extension `Ax` of
`S5(ℒ)_∞`, extending finitary provability `S5AxProvable Ax Γ` with Modus Ponens, Necessitation,
and the infinitary rule `(□Inf)`. -/
inductive S5AxInfProvable {P : Type u} (Ax Γ : Set (S5Formula P)) : S5Formula P → Prop where
  /-- Inclusion of all finitary derivations `S5AxProvable Ax Γ φ`. -/
  | of_finitary {φ : S5Formula P} : S5AxProvable Ax Γ φ → S5AxInfProvable Ax Γ φ
  /-- Modus Ponens: from `φ` and `φ → ψ` infer `ψ`. -/
  | mp {φ ψ : S5Formula P} :
      S5AxInfProvable Ax Γ φ → S5AxInfProvable Ax Γ (.impl φ ψ) → S5AxInfProvable Ax Γ ψ
  /-- Necessitation: from `φ` infer `□ φ`. -/
  | nec {φ : S5Formula P} : S5AxInfProvable Ax Γ φ → S5AxInfProvable Ax Γ (.box φ)
  /-- Infinitary modal rule `(□Inf)`: from `□ φ ∨ (□ α → (□ β)^n)` for all `n : ℕ` infer
  `□ φ ∨ (□ α → (□ α * □ β))`. -/
  | box_inf {φ α β : S5Formula P} :
      (∀ n : ℕ, S5AxInfProvable Ax Γ (.join (.box φ) (.impl (.box α) (.pow (.box β) n)))) →
      S5AxInfProvable Ax Γ (.join (.box φ) (.impl (.box α) (.conj (.box α) (.box β))))

/-- Infinitary Hilbert provability `Γ ⊢_{S5(ℒ)_∞} φ`. -/
def S5InfProvable {P : Type u} (Γ : Set (S5Formula P)) (φ : S5Formula P) : Prop :=
  S5AxInfProvable ∅ Γ φ
theorem s5InfProvable_def {P : Type u} (Γ : Set (S5Formula P)) (φ : S5Formula P) :
    S5InfProvable Γ φ = S5AxInfProvable ∅ Γ φ := by rfl
@[simp, grind =] theorem s5InfProvable_iff {P : Type u} {Γ : Set (S5Formula P)} {φ : S5Formula P} :
    S5InfProvable Γ φ ↔ S5AxInfProvable ∅ Γ φ := by rfl

/-- Bounded-width infinitary Hilbert provability `Γ ⊢_{S5_k(ℒ)_∞} φ`. -/
def S5WidthInfProvable {P : Type u} (k : ℕ) (Γ : Set (S5Formula P)) (φ : S5Formula P) : Prop :=
  S5AxInfProvable (widthAxiomSet k) Γ φ
theorem s5WidthInfProvable_def {P : Type u} (k : ℕ) (Γ : Set (S5Formula P)) (φ : S5Formula P) :
    S5WidthInfProvable k Γ φ = S5AxInfProvable (widthAxiomSet k) Γ φ := by rfl
@[simp, grind =] theorem s5WidthInfProvable_iff {P : Type u} {k : ℕ} {Γ : Set (S5Formula P)}
    {φ : S5Formula P} :
    S5WidthInfProvable k Γ φ ↔ S5AxInfProvable (widthAxiomSet k) Γ φ := by rfl

/-- Alternative infinitary Hilbert provability `Γ ⊢_{S5(ℒ)_∞'} φ` extending `S5(ℒ)` with
Kułacka's unboxed infinitary rule `(Inf)`. -/
inductive S5InfPrimeProvable {P : Type u} (Γ : Set (S5Formula P)) : S5Formula P → Prop where
  /-- Inclusion of all finitary derivations `S5Provable Γ φ`. -/
  | of_finitary {φ : S5Formula P} : S5Provable Γ φ → S5InfPrimeProvable Γ φ
  /-- Modus Ponens: from `φ` and `φ → ψ` infer `ψ`. -/
  | mp {φ ψ : S5Formula P} :
      S5InfPrimeProvable Γ φ → S5InfPrimeProvable Γ (.impl φ ψ) → S5InfPrimeProvable Γ ψ
  /-- Necessitation: from `φ` infer `□ φ`. -/
  | nec {φ : S5Formula P} : S5InfPrimeProvable Γ φ → S5InfPrimeProvable Γ (.box φ)
  /-- Kułacka's unboxed infinitary rule `(Inf)`: from `φ ∨ (α → β^n)` for all `n : ℕ` infer
  `φ ∨ (α → (α * β))`. -/
  | inf_rule {φ α β : S5Formula P} :
      (∀ n : ℕ, S5InfPrimeProvable Γ (.join φ (.impl α (.pow β n)))) →
      S5InfPrimeProvable Γ (.join φ (.impl α (.conj α β)))

/-- Every `S5(ℒ)_∞` derivation embeds directly into `S5(ℒ)_∞'` since every `(□Inf)` instance is
an instance of `(Inf)`. -/
theorem S5InfProvable.to_prime {P : Type u} {Γ : Set (S5Formula P)} {φ : S5Formula P}
    (h : S5InfProvable Γ φ) : S5InfPrimeProvable Γ φ := by
  rw [s5InfProvable_iff] at h
  induction h with
  | of_finitary hf => exact .of_finitary (s5Provable_iff.mpr hf)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih
  | box_inf _ ih => exact .inf_rule ih

namespace S5AxInfProvable
variable {P : Type u} {Ax Ax' Γ Δ : Set (S5Formula P)}

/-- Every hypothesis `φ ∈ Γ` is derivable in `S5AxInfProvable Ax Γ`. -/
theorem hyp {φ : S5Formula P} (h : φ ∈ Γ) : S5AxInfProvable Ax Γ φ := of_finitary (.hyp h)

/-- Every extension axiom `φ ∈ Ax` is derivable in `S5AxInfProvable Ax Γ`. -/
theorem ax_ext {φ : S5Formula P} (h : φ ∈ Ax) : S5AxInfProvable Ax Γ φ := of_finitary (.ax_ext h)

/-- Every propositional Basic Logic tautology embeds into `S5AxInfProvable Ax Γ`. -/
theorem of_blProvable_empty {ψ : BLFormula P} (h : BLProvable ∅ ψ) :
    S5AxInfProvable Ax Γ (.ofBLFormula ψ) := of_finitary (.of_blProvable_empty h)

private theorem of_finitary_empty {P : Type u} {Ax Ax' Γ : Set (S5Formula P)} {φ : S5Formula P}
    (h : S5AxProvable Ax ∅ φ) (hAx : ∀ α ∈ Ax, S5AxInfProvable Ax' Γ α) :
    S5AxInfProvable Ax' Γ φ := by
  induction h with
  | hyp hm => exact False.elim (Set.notMem_empty _ hm)
  | ax_ext ha => exact hAx _ ha
  | bl_a1 a b c => exact of_finitary (.bl_a1 a b c)
  | bl_a2 a b => exact of_finitary (.bl_a2 a b)
  | bl_a3 a b => exact of_finitary (.bl_a3 a b)
  | bl_a4 a b => exact of_finitary (.bl_a4 a b)
  | bl_a5a a b c => exact of_finitary (.bl_a5a a b c)
  | bl_a5b a b c => exact of_finitary (.bl_a5b a b c)
  | bl_a6 a b c => exact of_finitary (.bl_a6 a b c)
  | bl_a7 a => exact of_finitary (.bl_a7 a)
  | luk_dn a => exact of_finitary (.luk_dn a)
  | modal_box_counit a => exact of_finitary (.modal_box_counit a)
  | modal_dia_unit a => exact of_finitary (.modal_dia_unit a)
  | modal_box_imp_right hν a => exact of_finitary (.modal_box_imp_right hν a)
  | modal_box_imp_left a hν => exact of_finitary (.modal_box_imp_left a hν)
  | modal_box_join a hν => exact of_finitary (.modal_box_join a hν)
  | modal_dia_conj_self a => exact of_finitary (.modal_dia_conj_self a)
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
  | nec _ ih => exact nec ih

/-- Cut-style transfer of `S5AxInfProvable` when every member of `Ax` and `Δ` is derivable in
`S5AxInfProvable Ax' Γ`. -/
theorem of_forall_provable {φ : S5Formula P} (h : S5AxInfProvable Ax Δ φ)
    (hAx : ∀ α ∈ Ax, S5AxInfProvable Ax' Γ α) (hΔ : ∀ ψ ∈ Δ, S5AxInfProvable Ax' Γ ψ) :
    S5AxInfProvable Ax' Γ φ := by
  induction h with
  | of_finitary hf =>
    exact hf.ind_on_hyp (fun hmem ↦ hΔ _ hmem) (fun hax ↦ of_finitary_empty hax hAx)
      (fun ih₁ ih₂ ↦ mp ih₁ ih₂) (fun ih ↦ nec ih)
  | mp _ _ ih₁ ih₂ => exact mp ih₁ ih₂
  | nec _ ih => exact nec ih
  | box_inf _ ih => exact box_inf ih

/-- Monotonicity of `S5AxInfProvable` in both extension axioms and hypotheses. -/
theorem mono (hAx : Ax ⊆ Ax') (hΓ : Γ ⊆ Δ) {φ : S5Formula P} (h : S5AxInfProvable Ax Γ φ) :
    S5AxInfProvable Ax' Δ φ :=
  h.of_forall_provable (fun _ hα ↦ ax_ext (hAx hα)) (fun _ hψ ↦ hyp (hΓ hψ))

/-- Syllogistic transitivity of implication in `S5AxInfProvable Ax Γ`. -/
theorem impl_trans {φ ψ χ : S5Formula P} (h₁ : S5AxInfProvable Ax Γ (.impl φ ψ))
    (h₂ : S5AxInfProvable Ax Γ (.impl ψ χ)) : S5AxInfProvable Ax Γ (.impl φ χ) :=
  mp h₂ (mp h₁ (of_finitary (.bl_a1 φ ψ χ)))

/-- Weakening rule in `S5AxInfProvable Ax Γ`: from `φ` infer `ψ → φ`. -/
theorem wk {φ : S5Formula P} (h : S5AxInfProvable Ax Γ φ) (ψ : S5Formula P) :
    S5AxInfProvable Ax Γ (.impl ψ φ) := mp h (of_finitary (.ax_k φ ψ))

/-- Left-to-right implication extraction from bi-implication in `S5AxInfProvable Ax Γ`. -/
theorem iff_elim_left {φ ψ : S5Formula P} (h : S5AxInfProvable Ax Γ (.iff φ ψ)) :
    S5AxInfProvable Ax Γ (.impl φ ψ) :=
  mp (S5Formula.iff_def φ ψ ▸ h) (of_finitary (.meet_le_left _ _))

/-- Right-to-left implication extraction from bi-implication in `S5AxInfProvable Ax Γ`. -/
theorem iff_elim_right {φ ψ : S5Formula P} (h : S5AxInfProvable Ax Γ (.iff φ ψ)) :
    S5AxInfProvable Ax Γ (.impl ψ φ) :=
  mp (S5Formula.iff_def φ ψ ▸ h) (of_finitary (.meet_le_right _ _))

/-- Disjunctive Modus Ponens inference: from `χ ∨ θ` and `χ ∨ (θ → ψ)` infer `χ ∨ ψ`. -/
theorem join_mp_rule {χ θ ψ : S5Formula P} (h₁ : S5AxInfProvable Ax Γ (.join χ θ))
    (h₂ : S5AxInfProvable Ax Γ (.join χ (.impl θ ψ))) : S5AxInfProvable Ax Γ (.join χ ψ) :=
  mp h₂ (mp h₁ (of_finitary (.join_mp χ θ ψ)))

/-- Disjunctive commutation inference: from `φ ∨ ψ` infer `ψ ∨ φ`. -/
theorem join_comm_rule {φ ψ : S5Formula P} (h : S5AxInfProvable Ax Γ (.join φ ψ)) :
    S5AxInfProvable Ax Γ (.join ψ φ) := mp h (of_finitary (.join_comm φ ψ))

/-- Disjunctive idempotence inference: from `φ ∨ φ` infer `φ`. -/
theorem join_idem_rule {φ : S5Formula P} (h : S5AxInfProvable Ax Γ (.join φ φ)) :
    S5AxInfProvable Ax Γ φ := mp h (of_finitary (.join_idem φ))

/-- Disjunctive associativity inference: from `(φ ∨ ψ) ∨ χ` infer `φ ∨ (ψ ∨ χ)`. -/
theorem join_assoc_left_rule {φ ψ χ : S5Formula P}
    (h : S5AxInfProvable Ax Γ (.join (.join φ ψ) χ)) :
    S5AxInfProvable Ax Γ (.join φ (.join ψ χ)) := mp h (of_finitary (.join_assoc_left φ ψ χ))

/-- Disjunctive associativity inference: from `φ ∨ (ψ ∨ χ)` infer `(φ ∨ ψ) ∨ χ`. -/
theorem join_assoc_right_rule {φ ψ χ : S5Formula P}
    (h : S5AxInfProvable Ax Γ (.join φ (.join ψ χ))) :
    S5AxInfProvable Ax Γ (.join (.join φ ψ) χ) := mp h (of_finitary (.join_assoc_right φ ψ χ))

end S5AxInfProvable

/-! ### Section 2: Transfinite Successor-Ordinal Proof Characterization -/

section OrdinalProofs

private abbrev OrdU := Ordinal.{max u 1}

/-- A family `ψ : {i : Ordinal.{max u 1} // i ≤ ξ} → S5Formula P` is an ordinal-indexed
infinitary proof of length `ξ` in `S5AxInfProvable Ax Γ` if every entry `ψ i` is either a
hypothesis in `Γ`, a finitary theorem of `S5AxProvable Ax ∅`, or derived from strictly earlier
entries (`j < i`) via Modus Ponens, Necessitation, or `(□Inf)`. -/
def IsOrdinalInfProof {P : Type u} (Ax Γ : Set (S5Formula P)) {ξ : Ordinal.{max u 1}}
    (ψ : {i : Ordinal.{max u 1} // i ≤ ξ} → S5Formula P) : Prop :=
  ∀ i : {i : Ordinal.{max u 1} // i ≤ ξ}, ψ i ∈ Γ ∨ S5AxProvable Ax ∅ (ψ i) ∨
    (∃ j k : {i : Ordinal.{max u 1} // i ≤ ξ}, j.1 < i.1 ∧ k.1 < i.1 ∧ ψ k = .impl (ψ j) (ψ i)) ∨
    (∃ j : {i : Ordinal.{max u 1} // i ≤ ξ}, j.1 < i.1 ∧ ψ i = .box (ψ j)) ∨
    (∃ φ α β : S5Formula P, ψ i = .join (.box φ) (.impl (.box α) (.conj (.box α) (.box β))) ∧
      ∀ n : ℕ, ∃ j : {i : Ordinal.{max u 1} // i ≤ ξ},
        j.1 < i.1 ∧ ψ j = .join (.box φ) (.impl (.box α) (.pow (.box β) n)))

theorem isOrdinalInfProof_def {P : Type u} (Ax Γ : Set (S5Formula P)) {ξ : Ordinal.{max u 1}}
    (ψ : {i : Ordinal.{max u 1} // i ≤ ξ} → S5Formula P) :
    IsOrdinalInfProof Ax Γ ψ = (∀ i : {i : Ordinal.{max u 1} // i ≤ ξ},
      ψ i ∈ Γ ∨ S5AxProvable Ax ∅ (ψ i) ∨
      (∃ j k : {i : Ordinal.{max u 1} // i ≤ ξ}, j.1 < i.1 ∧ k.1 < i.1 ∧ ψ k = .impl (ψ j) (ψ i)) ∨
      (∃ j : {i : Ordinal.{max u 1} // i ≤ ξ}, j.1 < i.1 ∧ ψ i = .box (ψ j)) ∨
      (∃ φ α β : S5Formula P, ψ i = .join (.box φ) (.impl (.box α) (.conj (.box α) (.box β))) ∧
        ∀ n : ℕ, ∃ j : {i : Ordinal.{max u 1} // i ≤ ξ},
          j.1 < i.1 ∧ ψ j = .join (.box φ) (.impl (.box α) (.pow (.box β) n)))) := by rfl

private theorem isOrdinalInfProof_sound_aux {P : Type u} {Ax Γ : Set (S5Formula P)}
    {ξ : OrdU} {ψ : {i : OrdU // i ≤ ξ} → S5Formula P} (hψ : IsOrdinalInfProof Ax Γ ψ) :
    ∀ o : OrdU, ∀ ho : o ≤ ξ, S5AxInfProvable Ax Γ (ψ ⟨o, ho⟩) := by
  intro o; induction o using WellFoundedLT.induction with
  | ind o ih =>
    intro ho
    rcases hψ ⟨o, ho⟩ with hm | hax | ⟨j, k, hj, hk, hjk⟩ | ⟨j, hj, hbox⟩ | ⟨φ, α, β, hc, hp⟩
    · exact .hyp hm
    · exact .of_finitary (hax.mono le_rfl (Set.empty_subset _))
    · exact .mp (ih j.1 hj j.2) (hjk ▸ ih k.1 hk k.2)
    · exact hbox ▸ .nec (ih j.1 hj j.2)
    · exact hc ▸ .box_inf fun n ↦ let ⟨j, hj, hjn⟩ := hp n; hjn ▸ ih j.1 hj j.2

private theorem isOrdinalInfProof_segment_step {P : Type u} {Ax Γ : Set (S5Formula P)}
    {ξ M : OrdU} {ψ : {i : OrdU // i ≤ ξ} → S5Formula P} (hψ : IsOrdinalInfProof Ax Γ ψ)
    {F : {i : OrdU // i ≤ M} → S5Formula P} {off : OrdU} (hb : off + ξ ≤ M)
    (hag : ∀ x : {i : OrdU // i ≤ ξ}, F ⟨off + x.1, (add_le_add_right x.2 off).trans hb⟩ = ψ x)
    {i : {i : OrdU // i ≤ M}} (hlo : off ≤ i.1) (hhi : i.1 ≤ off + ξ) :
    F i ∈ Γ ∨ S5AxProvable Ax ∅ (F i) ∨
    (∃ j k : {i : OrdU // i ≤ M}, j.1 < i.1 ∧ k.1 < i.1 ∧ F k = .impl (F j) (F i)) ∨
    (∃ j : {i : OrdU // i ≤ M}, j.1 < i.1 ∧ F i = .box (F j)) ∨
    (∃ φ α β : S5Formula P, F i = .join (.box φ) (.impl (.box α) (.conj (.box α) (.box β))) ∧
      ∀ n : ℕ, ∃ j : {i : OrdU // i ≤ M},
        j.1 < i.1 ∧ F j = .join (.box φ) (.impl (.box α) (.pow (.box β) n))) := by
  have hs : i.1 - off ≤ ξ := Ordinal.sub_le.mpr hhi
  have hi_eq : i = ⟨off + (i.1 - off), (add_le_add_right hs off).trans hb⟩ :=
    Subtype.ext (Ordinal.add_sub_cancel_of_le hlo).symm
  have hFi : F i = ψ ⟨i.1 - off, hs⟩ := by rw [← hag ⟨i.1 - off, hs⟩, ← hi_eq]
  have lift (j : {x : OrdU // x ≤ ξ}) (hj : j.1 < i.1 - off) :
      ∃ j' : {x : OrdU // x ≤ M}, j'.1 < i.1 ∧ F j' = ψ j :=
    ⟨⟨off + j.1, (add_le_add_right j.2 off).trans hb⟩,
      by simpa [Ordinal.add_sub_cancel_of_le hlo] using add_lt_add_right hj off, hag j⟩
  rcases hψ ⟨i.1 - off, hs⟩ with hm | hax | ⟨j, k, hj, hk, hjk⟩ | ⟨j, hj, hbox⟩ |
    ⟨φ₀, α₀, β₀, hc, hp⟩
  · exact Or.inl (hFi.symm ▸ hm)
  · exact Or.inr (Or.inl (hFi.symm ▸ hax))
  · obtain ⟨j', hj', hFj⟩ := lift j hj; obtain ⟨k', hk', hFk⟩ := lift k hk
    exact Or.inr (Or.inr (Or.inl ⟨j', k', hj', hk', hFk.trans (hjk.trans (by rw [hFj, hFi]))⟩))
  · obtain ⟨j', hj', hFj⟩ := lift j hj
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j', hj', hFi.trans (hbox.trans (by rw [hFj]))⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨φ₀, α₀, β₀, hFi.trans hc, fun n ↦ ?_⟩)))
    obtain ⟨j, hj, hjn⟩ := hp n; obtain ⟨j', hj', hFj⟩ := lift j hj; exact ⟨j', hj', hFj.trans hjn⟩

private theorem ord_lt_succ {a b : OrdU} (h : a ≤ b) : a < b + 1 := Order.lt_succ_iff.mpr h
private theorem ord_succ_le {a b : OrdU} (h : a < b) : a + 1 ≤ b := Order.succ_le_iff.mpr h
private theorem ord_le_of_lt_succ {a b : OrdU} (h : a < b + 1) : a ≤ b := Order.lt_succ_iff.mp h

private theorem exists_ordProof_mp {P : Type u} {Ax Γ : Set (S5Formula P)} {α β : S5Formula P}
    (h1 : ∃ (ξ : OrdU) (ψ : {i : OrdU // i ≤ ξ} → S5Formula P),
      IsOrdinalInfProof Ax Γ ψ ∧ ψ ⟨ξ, le_rfl⟩ = α)
    (h2 : ∃ (ξ : OrdU) (ψ : {i : OrdU // i ≤ ξ} → S5Formula P),
      IsOrdinalInfProof Ax Γ ψ ∧ ψ ⟨ξ, le_rfl⟩ = .impl α β) :
    ∃ (ξ : OrdU) (ψ : {i : OrdU // i ≤ ξ} → S5Formula P),
      IsOrdinalInfProof Ax Γ ψ ∧ ψ ⟨ξ, le_rfl⟩ = β := by
  obtain ⟨ξ₁, ψ₁, hψ₁, hα⟩ := h1; obtain ⟨ξ₂, ψ₂, hψ₂, hαβ⟩ := h2
  let M : OrdU := (ξ₁ + 1) + ξ₂ + 1
  let F : {i : OrdU // i ≤ M} → S5Formula P := fun i ↦ if h : i.1 ≤ ξ₁ then ψ₁ ⟨i.1, h⟩
    else if h' : i.1 ≤ (ξ₁ + 1) + ξ₂ then ψ₂ ⟨i.1 - (ξ₁ + 1), Ordinal.sub_le.mpr h'⟩ else β
  have hnot1 : ¬ M ≤ ξ₁ :=
    not_le_of_gt ((ord_lt_succ le_rfl).trans_le (le_add_of_le_left le_self_add))
  have hnot2 : ¬ M ≤ (ξ₁ + 1) + ξ₂ := not_le_of_gt (ord_lt_succ le_rfl)
  refine ⟨M, F, fun i ↦ ?_, by simp [F, hnot1, hnot2]⟩
  by_cases hi1 : i.1 ≤ ξ₁
  · exact isOrdinalInfProof_segment_step hψ₁ (off := 0)
      (by rw [zero_add]; exact le_add_of_le_left (le_add_of_le_left le_self_add))
      (fun x ↦ by simp [F, zero_add, x.2]) zero_le (by simpa using hi1)
  · by_cases hi2 : i.1 ≤ (ξ₁ + 1) + ξ₂
    · refine isOrdinalInfProof_segment_step hψ₂ (off := ξ₁ + 1) le_self_add (fun x ↦ ?_)
        (ord_succ_le (lt_of_not_ge hi1)) hi2
      have hnt : ¬ (ξ₁ + 1) + x.1 ≤ ξ₁ := not_le_of_gt ((ord_lt_succ le_rfl).trans_le le_self_add)
      simp [F, hnt, add_le_add_right x.2 _]
    · have hi_eq : i.1 = M := le_antisymm i.2 (ord_succ_le (lt_of_not_ge hi2))
      let j' : {x : OrdU // x ≤ M} := ⟨ξ₁, le_add_of_le_left (le_add_of_le_left le_self_add)⟩
      let k' : {x : OrdU // x ≤ M} := ⟨(ξ₁ + 1) + ξ₂, le_self_add⟩
      have hnt : ¬ (ξ₁ + 1) + ξ₂ ≤ ξ₁ := not_le_of_gt ((ord_lt_succ le_rfl).trans_le le_self_add)
      exact Or.inr (Or.inr (Or.inl ⟨j', k',
        by rw [hi_eq]; exact (ord_lt_succ le_rfl).trans_le (le_add_of_le_left le_self_add),
        by rw [hi_eq]; exact ord_lt_succ le_rfl, by simp [F, j', k', hnt, hi1, hi2, hα, hαβ]⟩))

private theorem exists_ordProof_nec {P : Type u} {Ax Γ : Set (S5Formula P)} {α : S5Formula P}
    (h1 : ∃ (ξ : OrdU) (ψ : {i : OrdU // i ≤ ξ} → S5Formula P),
      IsOrdinalInfProof Ax Γ ψ ∧ ψ ⟨ξ, le_rfl⟩ = α) :
    ∃ (ξ : OrdU) (ψ : {i : OrdU // i ≤ ξ} → S5Formula P),
      IsOrdinalInfProof Ax Γ ψ ∧ ψ ⟨ξ, le_rfl⟩ = .box α := by
  obtain ⟨ξ₁, ψ₁, hψ₁, hα⟩ := h1; let M : OrdU := ξ₁ + 1
  let F : {i : OrdU // i ≤ M} → S5Formula P := fun i ↦
    if hi : i.1 ≤ ξ₁ then ψ₁ ⟨i.1, hi⟩ else .box α
  refine ⟨M, F, fun i ↦ ?_, dite_eq_right (not_le_of_gt (ord_lt_succ le_rfl))⟩
  by_cases hi : i.1 ≤ ξ₁
  · exact isOrdinalInfProof_segment_step hψ₁ (off := 0) (by rw [zero_add]; exact le_self_add)
      (fun x ↦ by simp [F, zero_add, x.2]) zero_le (by simpa using hi)
  · have hi_eq : i.1 = M := le_antisymm i.2 (ord_succ_le (lt_of_not_ge hi))
    let j' : {x : OrdU // x ≤ M} := ⟨ξ₁, le_self_add⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j', by rw [hi_eq]; exact ord_lt_succ le_rfl,
      by simp [F, j', hi, hα]⟩)))

private noncomputable def seqOffset (ξ : ℕ → OrdU) : ℕ → OrdU
  | 0 => 0
  | n + 1 => seqOffset ξ n + (ξ n + 1)

private theorem seqOffset_strictMono {ξ : ℕ → OrdU} : StrictMono (seqOffset ξ) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [seqOffset, ← add_assoc]; exact lt_of_le_of_lt le_self_add (ord_lt_succ le_rfl)

private theorem seqOffset_add_lt (ξ : ℕ → OrdU) (n : ℕ) :
    seqOffset ξ n + ξ n < seqOffset ξ (n + 1) := by
  rw [seqOffset, ← add_assoc]; exact ord_lt_succ le_rfl

private theorem seqOffset_add_le_sup (ξ : ℕ → OrdU) (n : ℕ) :
    seqOffset ξ n + ξ n ≤ ⨆ m : ℕ, seqOffset ξ m :=
  (seqOffset_add_lt ξ n).le.trans (Ordinal.le_iSup (seqOffset ξ) (n + 1))

private noncomputable def boxInfEntry {P : Type u} (ξ : ℕ → OrdU)
    (ψ : (n : ℕ) → {i : OrdU // i ≤ ξ n} → S5Formula P) (concl : S5Formula P) (i : OrdU) :
    S5Formula P :=
  if hlt : i < ⨆ n : ℕ, seqOffset ξ n then
    match Nat.find (Ordinal.lt_iSup_iff.mp hlt) with
    | 0 => concl
    | k + 1 => if hm : i < seqOffset ξ (k + 1) then
        ψ k ⟨i - seqOffset ξ k, Ordinal.sub_le.mpr
          (ord_le_of_lt_succ (by simpa [seqOffset, ← add_assoc] using hm))⟩
      else concl
  else concl

private theorem exists_ordProof_box_inf {P : Type u} {Ax Γ : Set (S5Formula P)}
    {φ α β : S5Formula P}
    (ih : ∀ n : ℕ, ∃ (ξ : OrdU) (ψ : {i : OrdU // i ≤ ξ} → S5Formula P),
      IsOrdinalInfProof Ax Γ ψ ∧
        ψ ⟨ξ, le_rfl⟩ = .join (.box φ) (.impl (.box α) (.pow (.box β) n))) :
    ∃ (ξ : OrdU) (ψ : {i : OrdU // i ≤ ξ} → S5Formula P), IsOrdinalInfProof Ax Γ ψ ∧
      ψ ⟨ξ, le_rfl⟩ = .join (.box φ) (.impl (.box α) (.conj (.box α) (.box β))) := by
  classical
  choose ξ ψ hψ hlast using ih
  let M : OrdU := ⨆ n : ℕ, seqOffset ξ n
  let concl : S5Formula P := .join (.box φ) (.impl (.box α) (.conj (.box α) (.box β)))
  let F : {i : OrdU // i ≤ M} → S5Formula P := fun i ↦ boxInfEntry ξ ψ concl i.1
  have hagree (k : ℕ) (x : {i : OrdU // i ≤ ξ k}) :
      F ⟨seqOffset ξ k + x.1, (add_le_add_right x.2 _).trans (seqOffset_add_le_sup ξ k)⟩ =
        ψ k x := by
    have hlt_succ : seqOffset ξ k + x.1 < seqOffset ξ (k + 1) := by
      rw [seqOffset, ← add_assoc]; exact ord_lt_succ (add_le_add_right x.2 _)
    have hlt_M : seqOffset ξ k + x.1 < M :=
      hlt_succ.trans_le (Ordinal.le_iSup (seqOffset ξ) (k + 1))
    have hm_eq : Nat.find (Ordinal.lt_iSup_iff.mp hlt_M) = k + 1 := by
      refine le_antisymm (Nat.find_min' _ hlt_succ) ?_; by_contra! hle
      exact (not_le_of_gt (Nat.find_spec (Ordinal.lt_iSup_iff.mp hlt_M)))
        ((seqOffset_strictMono.monotone (Nat.lt_succ_iff.mp hle)).trans le_self_add)
    dsimp only [F, boxInfEntry]
    rw [dite_eq_left hlt_M, hm_eq]; dsimp only; rw [dite_eq_left hlt_succ]
    exact congrArg (ψ k) (Subtype.ext (Ordinal.add_sub_cancel _ _))
  refine ⟨M, F, fun i ↦ ?_, by dsimp only [F, boxInfEntry]; rw [dite_eq_right (lt_irrefl M)]⟩
  by_cases hlt : i.1 < M
  · let m := Nat.find (Ordinal.lt_iSup_iff.mp hlt)
    have hm_lt : i.1 < seqOffset ξ m := Nat.find_spec (Ordinal.lt_iSup_iff.mp hlt)
    rcases hm_eq : m with _ | k
    · exact False.elim (not_lt_zero (by rw [hm_eq, seqOffset] at hm_lt; exact hm_lt))
    · have hlo : seqOffset ξ k ≤ i.1 := by
        by_contra! hgt
        exact Nat.find_min (Ordinal.lt_iSup_iff.mp hlt)
          (lt_of_lt_of_eq (Nat.lt_succ_self k) hm_eq.symm) hgt
      have hhi : i.1 ≤ seqOffset ξ k + ξ k :=
        ord_le_of_lt_succ (by simpa [hm_eq, seqOffset, ← add_assoc] using hm_lt)
      exact isOrdinalInfProof_segment_step (hψ k) (seqOffset_add_le_sup ξ k) (hagree k) hlo hhi
  · have hi_eq : i.1 = M := le_antisymm i.2 (not_lt.mp hlt)
    have hFi : F i = concl := by dsimp only [F, boxInfEntry]; rw [dite_eq_right hlt]
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨φ, α, β, hFi, fun n ↦ ?_⟩)))
    exact ⟨⟨seqOffset ξ n + ξ n, seqOffset_add_le_sup ξ n⟩,
      by rw [hi_eq]; exact (seqOffset_add_lt ξ n).trans_le (Ordinal.le_iSup (seqOffset ξ) (n + 1)),
      (hagree n ⟨ξ n, le_rfl⟩).trans (hlast n)⟩

/-- Transfinite successor-ordinal proof characterization of `S5AxInfProvable Ax Γ φ`: `φ` is
infinitarily provable from `Γ` in extension `Ax` if and only if there exists a family of formulas
indexed by a successor ordinal `≤ ξ` starting from axioms/hypotheses and closed under Modus Ponens,
Necessitation, and `(□Inf)` terminating at `φ`. -/
theorem S5AxInfProvable.iff_exists_ordinalInfProof {P : Type u} {Ax Γ : Set (S5Formula P)}
    {φ : S5Formula P} :
    S5AxInfProvable Ax Γ φ ↔
      ∃ (ξ : Ordinal.{max u 1}) (ψ : {i : Ordinal.{max u 1} // i ≤ ξ} → S5Formula P),
        IsOrdinalInfProof Ax Γ ψ ∧ ψ ⟨ξ, le_rfl⟩ = φ := by
  refine ⟨fun h ↦ ?_, fun ⟨ξ, ψ, hψ, hlast⟩ ↦ hlast ▸ isOrdinalInfProof_sound_aux hψ ξ le_rfl⟩
  induction h with
  | of_finitary hf =>
    exact hf.ind_on_hyp
      (motive := fun χ ↦ ∃ (ξ : OrdU) (ψ : {i : OrdU // i ≤ ξ} → S5Formula P),
        IsOrdinalInfProof Ax Γ ψ ∧ ψ ⟨ξ, le_rfl⟩ = χ)
      (fun {ψ₀} hm ↦ ⟨0, fun _ ↦ ψ₀, fun _ ↦ Or.inl hm, rfl⟩)
      (fun {ψ₀} ha ↦ ⟨0, fun _ ↦ ψ₀, fun _ ↦ Or.inr (Or.inl ha), rfl⟩)
      (fun ih₁ ih₂ ↦ exists_ordProof_mp ih₁ ih₂) (fun ih ↦ exists_ordProof_nec ih)
  | mp _ _ ih₁ ih₂ => exact exists_ordProof_mp ih₁ ih₂
  | nec _ ih => exact exists_ordProof_nec ih
  | box_inf _ ih => exact exists_ordProof_box_inf ih

end OrdinalProofs

/-! ### Section 3: Strong Standard Soundness (`S5(ℒ)_∞`, `S5_k(ℒ)_∞`, and `S5(ℒ)_∞'`) -/

section InfinitarySoundness

private theorem coe_mvPow_unitInterval (b : unitInterval) (n : ℕ) :
    ((mvPow b n : unitInterval) : ℝ) = max (1 - (n : ℝ) * (1 - (b : ℝ))) 0 := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  induction n with
  | zero => simp [mvPow_zero, coe_mvOne_icc]
  | succ n ih =>
    rw [mvPow_succ, coe_mvMul_icc, ih, Nat.cast_add, Nat.cast_one]
    rcases le_total (1 - (n : ℝ) * (1 - (b : ℝ))) 0 with h | h
    · have hb_le : (b : ℝ) ≤ 1 := b.2.2
      have hneg : 1 - ((n : ℝ) + 1) * (1 - (b : ℝ)) ≤ 0 := by nlinarith
      rw [max_eq_right h, max_eq_right hneg, max_eq_right (by linarith)]
    · rw [max_eq_left h]; congr 1; ring

private theorem unitInterval_inf_rule_aux (p a b : unitInterval)
    (h : ∀ n : ℕ, mvSup p (mvImp a (mvPow b n)) = mvOne) :
    mvSup p (mvImp a (mvMul a b)) = mvOne := by
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  by_cases hp : p = mvOne
  · rw [hp, mvSup_comm, mvSup_eq_right_of_mvLe (mvLe_one _)]
  · have ha_le (n : ℕ) : a ≤ mvPow b n := by
      have hn := h n
      have hsub : mvSup p (mvImp a (mvPow b n)) = max p (mvImp a (mvPow b n)) :=
        Subtype.ext (by rw [coe_mvSup_icc]; rfl)
      rw [hsub] at hn
      rcases max_choice p (mvImp a (mvPow b n)) with hmax | hmax
      · exact absurd (hmax.symm.trans hn) hp
      · exact mvLe_icc_iff.mp (mvLe_iff_mvImp_eq_one.mpr (hmax.symm.trans hn))
    by_cases hb : b = mvOne
    · rw [hb, mvMul_one, mvImp_self, mvSup_eq_right_of_mvLe (mvLe_one _)]
    · have hpos : 0 < 1 - (b : ℝ) := sub_pos.mpr (lt_of_le_of_ne b.2.2 fun heq ↦
        hb (Subtype.ext (heq.trans coe_mvOne_icc.symm)))
      obtain ⟨n, hn⟩ := exists_nat_ge (1 / (1 - (b : ℝ)))
      have hprod : 1 ≤ (n : ℝ) * (1 - (b : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hn hpos.le
        rwa [one_div, inv_mul_cancel₀ hpos.ne'] at hm
      have hpow0 : mvPow b n = mvZero := Subtype.ext (by
        rw [coe_mvPow_unitInterval, coe_mvZero_icc]; exact max_eq_right (by linarith))
      have ha0 : a = mvZero := mvLe_zero_iff.mp (mvLe_icc_iff.mpr (hpow0 ▸ ha_le n))
      rw [ha0, zero_mvImp, mvSup_eq_right_of_mvLe (mvLe_one _)]

/-- Strong standard soundness of `S5AxInfProvable Ax Γ` over every safe `[0, 1]_Ł` model
validating `Ax` and `Γ`. -/
theorem S5AxInfProvable.sound_std_model {P : Type u} {K : S5Model.{u, 0, w} P unitInterval}
    (hK : K.IsSafe) {Ax Γ : Set (S5Formula P)} {φ : S5Formula P}
    (hprov : S5AxInfProvable Ax Γ φ) (hAx : K.IsModelOf hK Ax) (hmod : K.IsModelOf hK Γ) :
    K.ModelsFormula hK φ := by
  rw [S5Model.modelsFormula_iff]
  induction hprov with
  | of_finitary hf =>
    exact (S5Model.modelsFormula_iff hK).mp
      (S5AxProvable.sound_mvChain_model isMVChain_unitInterval hK hf hAx hmod)
  | mp _ _ ih₁ ih₂ =>
    intro x; have h1 := ih₁ x; have h2 := ih₂ x; rwa [hK.truthValue_impl, h1, one_mvImp] at h2
  | nec _ ih =>
    intro x; apply toAsResiduatedLattice.injective; rw [toAsResiduatedLattice_mvOne]
    refine BLAlgebra.one_le_iff.mp ((hK.isGLB_truthValue_box _ x).2 ?_)
    rintro _ ⟨y, rfl⟩; simp [ih y]
  | @box_inf φ₀ α₀ β₀ _ ih =>
    intro x; simp only [S5Model.IsSafe.truthValue_join, S5Model.IsSafe.truthValue_impl,
      S5Model.IsSafe.truthValue_conj]
    exact unitInterval_inf_rule_aux (hK.truthValue (.box φ₀) x) (hK.truthValue (.box α₀) x)
      (hK.truthValue (.box β₀) x) fun n ↦ by
        simpa [S5Model.IsSafe.truthValue_join, S5Model.IsSafe.truthValue_impl,
          S5Model.IsSafe.truthValue_pow] using ih n x

/-- Strong standard soundness of `S5(ℒ)_∞`: `Γ ⊢_{S5(ℒ)_∞} φ` implies `Γ ⊨_{S5([0, 1]_Ł)} φ`. -/
theorem S5InfProvable.sound_std {P : Type u} {Γ : Set (S5Formula P)} {φ : S5Formula P}
    (h : S5InfProvable Γ φ) : S5EntailsStd Γ φ := by
  rw [s5EntailsStd_iff]; rw [s5InfProvable_iff] at h; intro K hK hmod
  exact S5AxInfProvable.sound_std_model hK h
    ((S5Model.isModelOf_iff hK).mpr fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem)) hmod

/-- Strong standard soundness of `S5_k(ℒ)_∞`: `Γ ⊢_{S5_k(ℒ)_∞} φ` implies
`Γ ⊨_{S5_k([0, 1]_Ł)} φ`. -/
theorem S5WidthInfProvable.sound_std {P : Type u} {k : ℕ} {Γ : Set (S5Formula P)}
    {φ : S5Formula P} (h : S5WidthInfProvable k Γ φ) : S5WidthEntailsStd k Γ φ := by
  rw [s5WidthEntailsStd_iff]; rw [s5WidthInfProvable_iff] at h; intro K hcard hK hmod
  exact S5AxInfProvable.sound_std_model hK h ((S5Model.isModelOf_iff hK).mpr fun _ hmem ↦ by
    obtain ⟨χ, rfl⟩ := mem_widthAxiomSet.mp hmem
    exact (S5Model.modelsFormula_iff hK).mp (widthAxiom_sound_std χ K hK hcard)) hmod

/-- Strong standard soundness of Kułacka's unboxed infinitary calculus `S5(ℒ)_∞'`:
`Γ ⊢_{S5(ℒ)_∞'} φ` implies `Γ ⊨_{S5([0, 1]_Ł)} φ`. -/
theorem S5InfPrimeProvable.sound_std {P : Type u} {Γ : Set (S5Formula P)} {φ : S5Formula P}
    (h : S5InfPrimeProvable Γ φ) : S5EntailsStd Γ φ := by
  rw [s5EntailsStd_iff]; intro K hK hmod; rw [S5Model.modelsFormula_iff]
  induction h with
  | of_finitary hf =>
    exact (S5Model.modelsFormula_iff hK).mp ((s5EntailsStd_iff.mp hf.sound_std) K hK hmod)
  | mp _ _ ih₁ ih₂ =>
    intro x; have h1 := ih₁ x; have h2 := ih₂ x; rwa [hK.truthValue_impl, h1, one_mvImp] at h2
  | nec _ ih =>
    intro x; apply toAsResiduatedLattice.injective; rw [toAsResiduatedLattice_mvOne]
    refine BLAlgebra.one_le_iff.mp ((hK.isGLB_truthValue_box _ x).2 ?_)
    rintro _ ⟨y, rfl⟩; simp [ih y]
  | @inf_rule φ₀ α₀ β₀ _ ih =>
    intro x; simp only [S5Model.IsSafe.truthValue_join, S5Model.IsSafe.truthValue_impl,
      S5Model.IsSafe.truthValue_conj]
    exact unitInterval_inf_rule_aux (hK.truthValue φ₀ x) (hK.truthValue α₀ x)
      (hK.truthValue β₀ x) fun n ↦ by
        simpa [S5Model.IsSafe.truthValue_join, S5Model.IsSafe.truthValue_impl,
          S5Model.IsSafe.truthValue_pow] using ih n x

end InfinitarySoundness

/-! ### Section 4: Modal Combination Laws and Disjunctive Elimination Lemmas -/

section DeductionLemmas
namespace S5AxInfProvable
variable {P : Type u} {Ax Γ : Set (S5Formula P)}

/-- Right modal-join distribution `□ (α ∨ ν) → (□ α ∨ ν)` for modal combinations `ν`. -/
theorem modal_box_join_right (α : S5Formula P) {ν : S5Formula P} (hν : ν.IsModalComb) :
    S5AxInfProvable Ax Γ (.impl (.box (.join α ν)) (.join (.box α) ν)) :=
  of_finitary (.modal_box_join α hν)

/-- Left modal-join distribution `□ (ν ∨ α) → (ν ∨ □ α)` for modal combinations `ν`. -/
theorem modal_box_join_left {ν : S5Formula P} (hν : ν.IsModalComb) (α : S5Formula P) :
    S5AxInfProvable Ax Γ (.impl (.box (.join ν α)) (.join ν (.box α))) :=
  of_finitary (.modal_box_join_left hν α)

/-- Every modal combination `ν` is provably bi-equivalent to `□ ν` in `S5AxInfProvable Ax Γ`. -/
theorem iff_box_of_isModalComb {ν : S5Formula P} (hν : ν.IsModalComb) :
    S5AxInfProvable Ax Γ (.iff ν (.box ν)) := of_finitary (.iff_box_of_isModalComb hν)

private theorem box_inf_modal_prefix {ν ρ σ : S5Formula P} (hν : ν.IsModalComb)
    (h : ∀ n : ℕ, S5AxInfProvable Ax Γ (.join ν (.impl (.box ρ) (.pow (.box σ) n)))) :
    S5AxInfProvable Ax Γ (.join ν (.impl (.box ρ) (.conj (.box ρ) (.box σ)))) :=
  .mp (box_inf fun n ↦ .mp (h n)
      (of_finitary (.join_mono (S5AxProvable.imp_box_of_isModalComb hν) (.impl_refl _))))
    (of_finitary (.join_mono (.modal_box_counit ν) (.impl_refl _)))

/-- Disjunctive hypothesis elimination with a single boxed prefix: if `Γ, □ β ⊢ ψ` then
`Γ, □ α ∨ □ β ⊢ □ α ∨ ψ`. -/
theorem box_join_hyp_right {α β ψ : S5Formula P} (h : S5AxInfProvable Ax (insert (.box β) Γ) ψ) :
    S5AxInfProvable Ax (insert (.join (.box α) (.box β)) Γ) (.join (.box α) ψ) := by
  obtain ⟨ξ, f, hf, hlast⟩ := S5AxInfProvable.iff_exists_ordinalInfProof.mp h
  have hall : ∀ o : OrdU, ∀ ho : o ≤ ξ,
      S5AxInfProvable Ax (insert (.join (.box α) (.box β)) Γ) (.join (.box α) (f ⟨o, ho⟩)) := by
    intro o; induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro ho
      rcases hf ⟨o, ho⟩ with hmem | hax | ⟨j, k, hj, hk, hjk⟩ | ⟨j, hj, hbox⟩ | ⟨χ, ρ, σ, hc, hp⟩
      · rcases Set.mem_insert_iff.mp hmem with hβ | hΓ
        · exact hβ ▸ .hyp (Set.mem_insert _ _)
        · exact .mp (.hyp (Set.mem_insert_of_mem _ hΓ)) (of_finitary (.le_join_right (.box α) _))
      · exact .mp (of_finitary (hax.mono le_rfl (Set.empty_subset _)))
          (of_finitary (.le_join_right (.box α) _))
      · exact join_mp_rule (ih j.1 hj j.2) (hjk ▸ ih k.1 hk k.2)
      · exact hbox ▸ .mp (.nec (ih j.1 hj j.2)) (modal_box_join_left (.box α) (f j))
      · rw [hc]; exact join_assoc_left_rule (box_inf_modal_prefix (.join (.box α) (.box χ)) fun n ↦
          let ⟨j, hj, hjn⟩ := hp n; join_assoc_right_rule (hjn ▸ ih j.1 hj j.2))
  exact hlast ▸ hall ξ le_rfl

/-- Symmetric disjunctive hypothesis elimination: if `Γ, □ α ⊢ φ` and `Γ, □ β ⊢ ψ`, then
`Γ, □ α ∨ □ β ⊢ φ ∨ ψ`. -/
theorem box_join_hyp {α β φ ψ : S5Formula P} (h₁ : S5AxInfProvable Ax (insert (.box α) Γ) φ)
    (h₂ : S5AxInfProvable Ax (insert (.box β) Γ) ψ) :
    S5AxInfProvable Ax (insert (.join (.box α) (.box β)) Γ) (.join φ ψ) := by
  obtain ⟨ξ, f, hf, hlast⟩ := S5AxInfProvable.iff_exists_ordinalInfProof.mp h₁
  have hall : ∀ o : OrdU, ∀ ho : o ≤ ξ, ∀ ψ' : S5Formula P,
      S5AxInfProvable Ax (insert (.box β) Γ) ψ' →
      S5AxInfProvable Ax (insert (.join (.box α) (.box β)) Γ) (.join (f ⟨o, ho⟩) ψ') := by
    intro o; induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro ho ψ' hψ'
      rcases hf ⟨o, ho⟩ with hmem | hax | ⟨j, k, hj, hk, hjk⟩ | ⟨j, hj, hbox⟩ | ⟨χ, ρ, σ, hc, hp⟩
      · rcases Set.mem_insert_iff.mp hmem with hα | hΓ
        · exact hα ▸ box_join_hyp_right hψ'
        · exact .mp (.hyp (Set.mem_insert_of_mem _ hΓ)) (of_finitary (.le_join_left _ ψ'))
      · exact .mp (of_finitary (hax.mono le_rfl (Set.empty_subset _)))
          (of_finitary (.le_join_left _ ψ'))
      · exact join_comm_rule (join_mp_rule (join_comm_rule (ih j.1 hj j.2 ψ' hψ'))
          (join_comm_rule (hjk ▸ ih k.1 hk k.2 ψ' hψ')))
      · have hboxj := S5AxInfProvable.mp (.nec (ih j.1 hj j.2 (.box ψ') (.nec hψ')))
          (modal_box_join_right (f j) (.box ψ'))
        exact hbox ▸ .mp hboxj (of_finitary (.join_mono (.impl_refl _) (.modal_box_counit ψ')))
      · rw [hc]
        have hstep := join_comm_rule (join_assoc_left_rule
          (box_inf_modal_prefix (.join (.box ψ') (.box χ)) fun n ↦
            let ⟨j, hj, hjn⟩ := hp n
            join_assoc_right_rule (join_comm_rule (hjn ▸ ih j.1 hj j.2 (.box ψ') (.nec hψ')))))
        exact .mp hstep (of_finitary (.join_mono (.impl_refl _) (.modal_box_counit ψ')))
  exact hlast ▸ hall ξ le_rfl ψ h₂

private theorem of_insert_box_to_insert {φ χ : S5Formula P}
    (h : S5AxInfProvable Ax (insert χ Γ) φ) : S5AxInfProvable Ax (insert (.box χ) Γ) φ :=
  h.of_forall_provable (fun _ hα ↦ ax_ext hα) fun ψ hψ ↦ by
    rcases Set.mem_insert_iff.mp hψ with rfl | hΓ
    · exact .mp (.hyp (Set.mem_insert _ _)) (of_finitary (.modal_box_counit _))
    · exact .hyp (Set.mem_insert_of_mem _ hΓ)

/-- Monadic prelinearity case-splitting rule: if `Γ, □ α → □ β ⊢ φ` and
`Γ, □ β → □ α ⊢ φ`, then `Γ ⊢ φ`. -/
theorem box_prelinearity_elim {α β φ : S5Formula P}
    (h₁ : S5AxInfProvable Ax (insert (.impl (.box α) (.box β)) Γ) φ)
    (h₂ : S5AxInfProvable Ax (insert (.impl (.box β) (.box α)) Γ) φ) :
    S5AxInfProvable Ax Γ φ := by
  have hprelin : S5AxInfProvable Ax Γ
      (.join (.box (.impl (.box α) (.box β))) (.box (.impl (.box β) (.box α)))) :=
    .mp (of_finitary (.prelin_join (.box α) (.box β))) (of_finitary (.join_mono
      (S5AxProvable.imp_box_of_isModalComb (.impl (.box α) (.box β)))
      (S5AxProvable.imp_box_of_isModalComb (.impl (.box β) (.box α)))))
  exact join_idem_rule
    ((box_join_hyp (of_insert_box_to_insert h₁) (of_insert_box_to_insert h₂)).of_forall_provable
      (fun _ hα ↦ ax_ext hα) fun ψ hψ ↦
        (Set.mem_insert_iff.mp hψ).elim (fun h ↦ h ▸ hprelin) .hyp)

/-- Boxed-disjunct cut rule: if `Γ ⊢ φ ∨ □ ψ` and `Γ, □ ψ ⊢ φ`, then `Γ ⊢ φ`. -/
theorem join_box_cut {φ ψ : S5Formula P} (h₁ : S5AxInfProvable Ax Γ (.join φ (.box ψ)))
    (h₂ : S5AxInfProvable Ax (insert (.box ψ) Γ) φ) : S5AxInfProvable Ax Γ φ := by
  have hboxφ : S5AxInfProvable Ax (insert (.box φ) Γ) φ :=
    .mp (.hyp (Set.mem_insert _ _)) (of_finitary (.modal_box_counit φ))
  have hboxdisj : S5AxInfProvable Ax Γ (.join (.box φ) (.box ψ)) :=
    .mp (.nec h₁) (modal_box_join_right φ (.box ψ))
  exact join_idem_rule ((box_join_hyp hboxφ h₂).of_forall_provable (fun _ hα ↦ ax_ext hα)
    fun χ hχ ↦ (Set.mem_insert_iff.mp hχ).elim (fun h ↦ h ▸ hboxdisj) .hyp)

end S5AxInfProvable

namespace S5InfProvable
variable {P : Type u} {Γ : Set (S5Formula P)}

/-- Right-boxed disjunctive hypothesis elimination in `S5(ℒ)_∞`. -/
theorem box_join_hyp_right {α β ψ : S5Formula P} (h : S5InfProvable (insert (.box β) Γ) ψ) :
    S5InfProvable (insert (.join (.box α) (.box β)) Γ) (.join (.box α) ψ) :=
  s5InfProvable_iff.mpr (S5AxInfProvable.box_join_hyp_right (s5InfProvable_iff.mp h))

/-- Symmetric disjunctive hypothesis elimination in `S5(ℒ)_∞`. -/
theorem box_join_hyp {α β φ ψ : S5Formula P} (h₁ : S5InfProvable (insert (.box α) Γ) φ)
    (h₂ : S5InfProvable (insert (.box β) Γ) ψ) :
    S5InfProvable (insert (.join (.box α) (.box β)) Γ) (.join φ ψ) :=
  s5InfProvable_iff.mpr
    (S5AxInfProvable.box_join_hyp (s5InfProvable_iff.mp h₁) (s5InfProvable_iff.mp h₂))

/-- Monadic prelinearity case-splitting in `S5(ℒ)_∞`. -/
theorem box_prelinearity_elim {α β φ : S5Formula P}
    (h₁ : S5InfProvable (insert (.impl (.box α) (.box β)) Γ) φ)
    (h₂ : S5InfProvable (insert (.impl (.box β) (.box α)) Γ) φ) : S5InfProvable Γ φ :=
  s5InfProvable_iff.mpr
    (S5AxInfProvable.box_prelinearity_elim (s5InfProvable_iff.mp h₁) (s5InfProvable_iff.mp h₂))

/-- Boxed-disjunct cut in `S5(ℒ)_∞`. -/
theorem join_box_cut {φ ψ : S5Formula P} (h₁ : S5InfProvable Γ (.join φ (.box ψ)))
    (h₂ : S5InfProvable (insert (.box ψ) Γ) φ) : S5InfProvable Γ φ :=
  s5InfProvable_iff.mpr
    (S5AxInfProvable.join_box_cut (s5InfProvable_iff.mp h₁) (s5InfProvable_iff.mp h₂))

end S5InfProvable
end DeductionLemmas

/-! ### Section 5: Infinitary Theories and `□`-Prelinear Extensions -/

section PrelinearExtensions

/-- A set of formulas `Γ` is an `Ax`-infinitary theory if it is deductively closed under
`S5AxInfProvable Ax Γ`. -/
def IsAxInfTheory {P : Type u} (Ax Γ : Set (S5Formula P)) : Prop :=
  ∀ φ : S5Formula P, S5AxInfProvable Ax Γ φ → φ ∈ Γ
theorem isAxInfTheory_def {P : Type u} (Ax Γ : Set (S5Formula P)) :
    IsAxInfTheory Ax Γ = (∀ φ : S5Formula P, S5AxInfProvable Ax Γ φ → φ ∈ Γ) := by rfl
@[simp, grind =] theorem isAxInfTheory_iff {P : Type u} {Ax Γ : Set (S5Formula P)} :
    IsAxInfTheory Ax Γ ↔ ∀ φ : S5Formula P, S5AxInfProvable Ax Γ φ → φ ∈ Γ := by rfl

/-- A set of formulas `Γ` is an infinitary theory of `S5(ℒ)_∞` if it is deductively closed
under `S5InfProvable Γ`. -/
def IsInfTheory {P : Type u} (Γ : Set (S5Formula P)) : Prop := IsAxInfTheory ∅ Γ
theorem isInfTheory_def {P : Type u} (Γ : Set (S5Formula P)) :
    IsInfTheory Γ = IsAxInfTheory ∅ Γ := by rfl
@[simp, grind =] theorem isInfTheory_iff {P : Type u} {Γ : Set (S5Formula P)} :
    IsInfTheory Γ ↔ ∀ φ : S5Formula P, S5InfProvable Γ φ → φ ∈ Γ := by
  simp [IsInfTheory, isAxInfTheory_iff, s5InfProvable_iff]

/-- A set of formulas `Γ` is `□`-prelinear if for all formulas `α, β`, either `□ α → □ β ∈ Γ` or
`□ β → □ α ∈ Γ`. -/
def IsBoxPrelinear {P : Type u} (Γ : Set (S5Formula P)) : Prop :=
  ∀ α β : S5Formula P, S5Formula.impl (.box α) (.box β) ∈ Γ ∨ S5Formula.impl (.box β) (.box α) ∈ Γ
theorem isBoxPrelinear_def {P : Type u} (Γ : Set (S5Formula P)) :
    IsBoxPrelinear Γ = (∀ α β : S5Formula P,
      S5Formula.impl (.box α) (.box β) ∈ Γ ∨ S5Formula.impl (.box β) (.box α) ∈ Γ) := by rfl
@[simp, grind =] theorem isBoxPrelinear_iff {P : Type u} {Γ : Set (S5Formula P)} :
    IsBoxPrelinear Γ ↔ ∀ α β : S5Formula P,
      S5Formula.impl (.box α) (.box β) ∈ Γ ∨ S5Formula.impl (.box β) (.box α) ∈ Γ := by rfl

private theorem box_inf_step_exists_counterexample {P : Type u} {Ax Γ : Set (S5Formula P)}
    {φ ψ α β : S5Formula P} (hnot : ¬ S5AxInfProvable Ax Γ φ)
    (hadd : S5AxInfProvable Ax
      (insert (.join (.box ψ) (.impl (.box α) (.conj (.box α) (.box β)))) Γ) φ) :
    ∃ k : ℕ,
      ¬ S5AxInfProvable Ax Γ (.join φ (.join (.box ψ) (.impl (.box α) (.pow (.box β) k)))) := by
  by_contra! hall
  let ω : S5Formula P := .join (.box ψ) (.impl (.box α) (.conj (.box α) (.box β)))
  have hboxinf : S5AxInfProvable Ax Γ
      (.join (.box (.join φ (.box ψ))) (.impl (.box α) (.conj (.box α) (.box β)))) :=
    .box_inf fun m ↦ .mp (.nec (.join_assoc_right_rule (hall m)))
      (.of_finitary (.modal_box_join (.join φ (.box ψ)) (.impl (.box α) (.pow (.box β) m))))
  have hω : S5AxInfProvable Ax Γ (.join φ ω) := .join_assoc_left_rule (.mp hboxinf
    (.of_finitary (.join_mono (.modal_box_counit (.join φ (.box ψ))) (.impl_refl _))))
  have hboxω : S5AxInfProvable Ax Γ (.join φ (.box ω)) := .mp hω (.of_finitary (.join_mono
    (.impl_refl φ)
    (.imp_box_of_isModalComb (.join (.box ψ) (.impl (.box α) (.conj (.box α) (.box β)))))))
  exact hnot (.join_box_cut hboxω (S5AxInfProvable.of_insert_box_to_insert hadd))

private def isBoxInfForm {P : Type u} (ω : S5Formula P) : Prop :=
  ∃ ψ α β : S5Formula P, ω = .join (.box ψ) (.impl (.box α) (.conj (.box α) (.box β)))

private noncomputable def prelinearStep {P : Type u} (Ax : Set (S5Formula P)) (α : S5Formula P)
    (st : Set (S5Formula P) × S5Formula P) : Set (S5Formula P) × S5Formula P := by
  classical
  exact if h : ¬ S5AxInfProvable Ax (insert α st.1) st.2 then (insert α st.1, st.2)
  else if hex : isBoxInfForm α then
    if hnot : ¬ S5AxInfProvable Ax st.1 st.2 then
      let ψ := Classical.choose hex; let α₀ := Classical.choose (Classical.choose_spec hex)
      let β := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
      let heq := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
      let k := Nat.find (box_inf_step_exists_counterexample hnot (heq ▸ not_not.mp h))
      (st.1, .join st.2 (.join (.box ψ) (.impl (.box α₀) (.pow (.box β) k))))
    else st
  else st

private noncomputable def prelinearChain {P : Type u} (Ax Γ₀ : Set (S5Formula P)) (φ₀ : S5Formula P)
    (enum : ℕ → S5Formula P) : ℕ → Set (S5Formula P) × S5Formula P
  | 0 => (Γ₀, φ₀)
  | n + 1 => prelinearStep Ax (enum n) (prelinearChain Ax Γ₀ φ₀ enum n)

private theorem prelinearStep_spec {P : Type u} {Ax : Set (S5Formula P)} {α : S5Formula P}
    {st : Set (S5Formula P) × S5Formula P} (hnot : ¬ S5AxInfProvable Ax st.1 st.2) :
    st.1 ⊆ (prelinearStep Ax α st).1 ∧
    S5AxInfProvable Ax ∅ (.impl st.2 (prelinearStep Ax α st).2) ∧
    ¬ S5AxInfProvable Ax (prelinearStep Ax α st).1 (prelinearStep Ax α st).2 := by
  classical
  dsimp only [prelinearStep]
  by_cases h : ¬ S5AxInfProvable Ax (insert α st.1) st.2
  · rw [dite_eq_left h]; exact ⟨Set.subset_insert _ _, .of_finitary (.impl_refl _), h⟩
  · rw [dite_eq_right h]
    by_cases hex : isBoxInfForm α
    · rw [dite_eq_left hex, dite_eq_left hnot]
      exact ⟨Set.Subset.rfl, .of_finitary (.le_join_left _ _),
        Nat.find_spec (box_inf_step_exists_counterexample hnot
          ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))) ▸
            not_not.mp h))⟩
    · rw [dite_eq_right hex]; exact ⟨Set.Subset.rfl, .of_finitary (.impl_refl _), hnot⟩

private theorem prelinearChain_spec {P : Type u} {Ax Γ₀ : Set (S5Formula P)} {φ₀ : S5Formula P}
    (enum : ℕ → S5Formula P) (h₀ : ¬ S5AxInfProvable Ax Γ₀ φ₀) (n : ℕ) :
    (prelinearChain Ax Γ₀ φ₀ enum n).1 ⊆ (prelinearChain Ax Γ₀ φ₀ enum (n + 1)).1 ∧
    S5AxInfProvable Ax ∅
      (.impl (prelinearChain Ax Γ₀ φ₀ enum n).2 (prelinearChain Ax Γ₀ φ₀ enum (n + 1)).2) ∧
    ¬ S5AxInfProvable Ax (prelinearChain Ax Γ₀ φ₀ enum n).1
      (prelinearChain Ax Γ₀ φ₀ enum n).2 := by
  have hnot_all : ∀ k : ℕ, ¬ S5AxInfProvable Ax (prelinearChain Ax Γ₀ φ₀ enum k).1
      (prelinearChain Ax Γ₀ φ₀ enum k).2 :=
    fun k ↦ by induction k with | zero => exact h₀ | succ _ ih => exact (prelinearStep_spec ih).2.2
  exact ⟨(prelinearStep_spec (hnot_all n)).1, (prelinearStep_spec (hnot_all n)).2.1, hnot_all n⟩

private theorem prelinearChain_mono {P : Type u} {Ax Γ₀ : Set (S5Formula P)} {φ₀ : S5Formula P}
    (enum : ℕ → S5Formula P) (h₀ : ¬ S5AxInfProvable Ax Γ₀ φ₀) {n m : ℕ} (hnm : n ≤ m) :
    (prelinearChain Ax Γ₀ φ₀ enum n).1 ⊆ (prelinearChain Ax Γ₀ φ₀ enum m).1 ∧
    S5AxInfProvable Ax ∅
      (.impl (prelinearChain Ax Γ₀ φ₀ enum n).2 (prelinearChain Ax Γ₀ φ₀ enum m).2) := by
  induction hnm with
  | refl => exact ⟨Set.Subset.rfl, .of_finitary (.impl_refl _)⟩
  | @step k _ ih =>
    rcases prelinearChain_spec enum h₀ k with ⟨hsub, himp, _⟩
    exact ⟨ih.1.trans hsub, .impl_trans ih.2 himp⟩

private theorem prelinearChain_cross_not_provable {P : Type u} {Ax Γ₀ : Set (S5Formula P)}
    {φ₀ : S5Formula P} (enum : ℕ → S5Formula P) (h₀ : ¬ S5AxInfProvable Ax Γ₀ φ₀) (n m : ℕ) :
    ¬ S5AxInfProvable Ax (prelinearChain Ax Γ₀ φ₀ enum n).1
      (prelinearChain Ax Γ₀ φ₀ enum m).2 := fun hprov ↦ by
  have hnotk (k : ℕ) := (prelinearChain_spec enum h₀ k).2.2
  rcases le_total n m with hnm | hmn
  · exact hnotk m (hprov.mono le_rfl (prelinearChain_mono enum h₀ hnm).1)
  · exact hnotk n (.mp hprov ((prelinearChain_mono enum h₀ hmn).2.mono le_rfl (Set.empty_subset _)))

/-- Prelinear infinitary theory extension theorem: for a countable set of atomic propositional
variables `P`, if `¬ S5AxInfProvable Ax Γ φ`, then `Γ` extends to a `□`-prelinear `Ax`-infinitary
theory `Γ_star` such that `¬ S5AxInfProvable Ax Γ_star φ`. -/
theorem S5AxInfProvable.exists_isBoxPrelinear_extension {P : Type u} [Countable P]
    {Ax Γ : Set (S5Formula P)} {φ : S5Formula P} (h : ¬ S5AxInfProvable Ax Γ φ) :
    ∃ Γ_star : Set (S5Formula P), Γ ⊆ Γ_star ∧ IsAxInfTheory Ax Γ_star ∧
      IsBoxPrelinear Γ_star ∧ ¬ S5AxInfProvable Ax Γ_star φ := by
  classical
  have : Nonempty (S5Formula P) := ⟨.bot⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (S5Formula P)
  let Γn : ℕ → Set (S5Formula P) := fun n ↦ (prelinearChain Ax Γ φ enum n).1
  let φn : ℕ → S5Formula P := fun n ↦ (prelinearChain Ax Γ φ enum n).2
  let Γ_star : Set (S5Formula P) := ⋃ n : ℕ, Γn n
  have hmem (n : ℕ) (hnot : ¬ S5AxInfProvable Ax (insert (enum n) (Γn n)) (φn n)) :
      enum n ∈ Γ_star := Set.mem_iUnion.mpr ⟨n + 1, by
    dsimp [Γn, prelinearChain, prelinearStep]; rw [dite_eq_left hnot]; exact Set.mem_insert _ _⟩
  have hcut (n m : ℕ) (hnm : n ≤ m) (hp : S5AxInfProvable Ax (insert (enum n) (Γn n)) (φn n))
      (hd : S5AxInfProvable Ax (Γn m) (enum n)) : False :=
    prelinearChain_cross_not_provable enum h m n
      ((hp.mono le_rfl (Set.insert_subset_insert
          (prelinearChain_mono enum h hnm).1)).of_forall_provable
        (fun _ hm ↦ .ax_ext hm) fun χ hχ ↦
          (Set.mem_insert_iff.mp hχ).elim (fun hx ↦ hx ▸ hd) .hyp)
  have hclosed_ax {α : S5Formula P} (hax : S5AxProvable Ax ∅ α) : α ∈ Γ_star :=
    let ⟨n, hn⟩ := henum α
    hn ▸ hmem n fun hp ↦ hcut n n le_rfl hp
      (.of_finitary ((hn ▸ hax).mono le_rfl (Set.empty_subset _)))
  have hclosed_mp {α β : S5Formula P} (hα : α ∈ Γ_star) (hαβ : .impl α β ∈ Γ_star) :
      β ∈ Γ_star := by
    obtain ⟨n, hn⟩ := henum β; obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.mp hα
    obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.mp hαβ; let m := max n (max k₁ k₂)
    exact hn ▸ hmem n fun hp ↦ hcut n m (le_max_left _ _) hp (hn ▸ .mp
      (.hyp ((prelinearChain_mono enum h (le_max_of_le_right (le_max_left _ _))).1 hk₁))
      (.hyp ((prelinearChain_mono enum h (le_max_of_le_right (le_max_right _ _))).1 hk₂)))
  have hclosed_nec {α : S5Formula P} (hα : α ∈ Γ_star) : .box α ∈ Γ_star := by
    obtain ⟨n, hn⟩ := henum (.box α); obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hα
    exact hn ▸ hmem n fun hp ↦ hcut n (max n k) (le_max_left _ _) hp
      (hn ▸ .nec (.hyp ((prelinearChain_mono enum h (le_max_right _ _)).1 hk)))
  have hclosed_box_inf {ψ α β : S5Formula P}
      (hall : ∀ m : ℕ, .join (.box ψ) (.impl (.box α) (.pow (.box β) m)) ∈ Γ_star) :
      .join (.box ψ) (.impl (.box α) (.conj (.box α) (.box β))) ∈ Γ_star := by
    obtain ⟨n, hn⟩ := henum (.join (.box ψ) (.impl (.box α) (.conj (.box α) (.box β))))
    refine hn ▸ hmem n fun hprov ↦ ?_
    have hex : isBoxInfForm (enum n) := ⟨ψ, α, β, hn⟩
    let ψ' := Classical.choose hex; let α' := Classical.choose (Classical.choose_spec hex)
    let β' := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
    have heq' := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    have htriple : ψ' = ψ ∧ α' = α ∧ β' = β := by
      have heq := hn.symm.trans heq'
      rw [S5Formula.join_injective, S5Formula.box.injEq, S5Formula.impl.injEq, S5Formula.box.injEq,
        S5Formula.conj.injEq, S5Formula.box.injEq, S5Formula.box.injEq] at heq
      exact ⟨heq.1.symm, heq.2.1.symm, heq.2.2.2.symm⟩
    have hnotn := (prelinearChain_spec enum h n).2.2
    let k := Nat.find (box_inf_step_exists_counterexample hnotn (heq' ▸ hprov))
    have hφ_succ : φn (n + 1) =
        .join (φn n) (.join (.box ψ') (.impl (.box α') (.pow (.box β') k))) := by
      dsimp only [φn, prelinearChain, prelinearStep]
      rw [dite_eq_right (not_not.mpr hprov), dite_eq_left hex, dite_eq_left hnotn]
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp (hall k)
    have hmem_m : .join (.box ψ') (.impl (.box α') (.pow (.box β') k)) ∈ Γn (max (n + 1) m₀) := by
      rw [htriple.1, htriple.2.1, htriple.2.2]
      exact (prelinearChain_mono enum h (le_max_right _ _)).1 hm₀
    have hprov_m : S5AxInfProvable Ax (Γn (max (n + 1) m₀)) (φn (n + 1)) := by
      rw [hφ_succ]; exact .mp (.hyp hmem_m) (.of_finitary (.le_join_right _ _))
    exact prelinearChain_cross_not_provable enum h (max (n + 1) m₀) (n + 1) hprov_m
  have htheory : IsAxInfTheory Ax Γ_star := fun χ hχ ↦ by
    induction hχ with
    | of_finitary hf => exact hf.ind_on_hyp (fun hm ↦ hm) hclosed_ax hclosed_mp hclosed_nec
    | mp _ _ ih₁ ih₂ => exact hclosed_mp ih₁ ih₂
    | nec _ ih => exact hclosed_nec ih
    | box_inf _ ih => exact hclosed_box_inf ih
  have hprelin : IsBoxPrelinear Γ_star := fun α β ↦ by
    obtain ⟨n, hn⟩ := henum (.impl (.box α) (.box β))
    obtain ⟨m, hm⟩ := henum (.impl (.box β) (.box α))
    by_cases h1 : ¬ S5AxInfProvable Ax (insert (enum n) (Γn n)) (φn n)
    · exact Or.inl (hn ▸ hmem n h1)
    · by_cases h2 : ¬ S5AxInfProvable Ax (insert (enum m) (Γn m)) (φn m)
      · exact Or.inr (hm ▸ hmem m h2)
      · push Not at h1 h2; let k := max n m
        have hk1 : S5AxInfProvable Ax (insert (.impl (.box α) (.box β)) (Γn k)) (φn k) :=
          .mp ((h1.mono le_rfl (Set.insert_subset_insert
              (prelinearChain_mono enum h (le_max_left _ _)).1)).mono le_rfl (by rw [hn]))
            ((prelinearChain_mono enum h (le_max_left _ _)).2.mono le_rfl (Set.empty_subset _))
        have hk2 : S5AxInfProvable Ax (insert (.impl (.box β) (.box α)) (Γn k)) (φn k) :=
          .mp ((h2.mono le_rfl (Set.insert_subset_insert
              (prelinearChain_mono enum h (le_max_right _ _)).1)).mono le_rfl (by rw [hm]))
            ((prelinearChain_mono enum h (le_max_right _ _)).2.mono le_rfl (Set.empty_subset _))
        exact False.elim ((prelinearChain_spec enum h k).2.2 (.box_prelinearity_elim hk1 hk2))
  exact ⟨Γ_star, Set.subset_iUnion Γn 0, htheory, hprelin, fun hp ↦
    let ⟨m, hm⟩ := Set.mem_iUnion.mp (htheory φ hp)
    prelinearChain_cross_not_provable enum h m 0 (.hyp hm)⟩

/-- Prelinear infinitary theory extension theorem in `S5(ℒ)_∞`: for countable `P`, if
`¬ S5InfProvable Γ φ`, then `Γ` extends to a `□`-prelinear infinitary theory `Γ_star` such that
`¬ S5InfProvable Γ_star φ`. -/
theorem S5InfProvable.exists_isBoxPrelinear_extension {P : Type u} [Countable P]
    {Γ : Set (S5Formula P)} {φ : S5Formula P} (h : ¬ S5InfProvable Γ φ) :
    ∃ Γ_star : Set (S5Formula P), Γ ⊆ Γ_star ∧ IsInfTheory Γ_star ∧ IsBoxPrelinear Γ_star ∧
      ¬ S5InfProvable Γ_star φ := by
  simpa [IsInfTheory, s5InfProvable_iff] using
    S5AxInfProvable.exists_isBoxPrelinear_extension (Ax := ∅) (s5InfProvable_iff.not.mp h)

end PrelinearExtensions
end Papers.arxiv_2408_04757
