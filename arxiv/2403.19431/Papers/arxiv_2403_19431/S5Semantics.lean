module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt and David Pym,
   "Base-extension Semantics for S5 Modal Logic", arXiv:2403.19431 (v1),
   https://arxiv.org/abs/2403.19431v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19431.KripkeCompleteness
public import Papers.arxiv_2403_19431.NonEuclideanModal

/-!
# Multi-Agent $S5$ Base-Extension Semantics and Completeness

This module formalizes Sections 4 and 5 (through Theorem 5.3) of Timo Eckhardt and David Pym,
*Base-extension Semantics for S5 Modal Logic* (`arXiv:2403.19431v1`), defining multi-agent $S5$
modal relations on atomic bases, base-extension support and validity for epistemic formulas,
the structural lemmas of Section 4 (monotonicity, *ex falso quodlibet*, maximally consistent
behaviour, excluded middle, and countermodel extension to maximally consistent bases), and
completeness of the multi-agent $S5$ base-extension semantics with respect to the $S5$ Hilbert
proof calculus.

## Main declarations

- **Multi-agent $S5$ modal relations**: `Papers.arxiv_2403_19431.BaseExtension.IsModalRel`,
  `Papers.arxiv_2403_19431.BaseExtension.IsS5ModalRel`,
  `Papers.arxiv_2403_19431.BaseExtension.IsModalRelFamily`,
  `Papers.arxiv_2403_19431.BaseExtension.IsS5ModalRelFamily`,
  `Papers.arxiv_2403_19431.BaseExtension.IsS5ModalRel.symm`,
  `Papers.arxiv_2403_19431.BaseExtension.twoComponentS5ModalRel`.
- **Multi-agent $S5$ base-extension support and validity**:
  `Papers.arxiv_2403_19431.BaseExtension.S5Supports`,
  `Papers.arxiv_2403_19431.BaseExtension.S5Entails`,
  `Papers.arxiv_2403_19431.BaseExtension.S5BValid`,
  `Papers.arxiv_2403_19431.BaseExtension.S5BEntails`,
  `Papers.arxiv_2403_19431.BaseExtension.s5Inconsistent_forall_iff`,
  `Papers.arxiv_2403_19431.BaseExtension.s5Inconsistent_exists_iff`.
- **Structural lemmas (Section 4)**:
  `Papers.arxiv_2403_19431.BaseExtension.S5Supports.of_isInconsistent`,
  `Papers.arxiv_2403_19431.BaseExtension.S5Supports.mono`,
  `Papers.arxiv_2403_19431.BaseExtension.S5Entails.mono`,
  `Papers.arxiv_2403_19431.BaseExtension.IsMaxCon.not_s5Supports_bot`,
  `Papers.arxiv_2403_19431.BaseExtension.IsMaxCon.s5Supports_imp_iff`,
  `Papers.arxiv_2403_19431.BaseExtension.IsMaxCon.s5Supports_imp_iff_not_or`,
  `Papers.arxiv_2403_19431.BaseExtension.IsMaxCon.modal_behaviour`,
  `Papers.arxiv_2403_19431.BaseExtension.IsMaxCon.s5Supports_or_neg`,
  `Papers.arxiv_2403_19431.BaseExtension.exists_isMaxCon_superset_not_s5Supports`,
  `Papers.arxiv_2403_19431.BaseExtension.s5Supports_iff_forall_isMaxCon`,
  `Papers.arxiv_2403_19431.BaseExtension.s5BValid_iff_forall_isMaxCon`.
- **Completeness (Section 5)**: `Papers.arxiv_2403_19431.BaseExtension.S5Supports.mp`,
  `Papers.arxiv_2403_19431.BaseExtension.s5BValid_mp`,
  `Papers.arxiv_2403_19431.BaseExtension.s5BValid_ax1`,
  `Papers.arxiv_2403_19431.BaseExtension.s5BValid_ax2`,
  `Papers.arxiv_2403_19431.BaseExtension.s5BValid_ax3`,
  `Papers.arxiv_2403_19431.BaseExtension.s5BValid_axK`,
  `Papers.arxiv_2403_19431.BaseExtension.s5BValid_axT`,
  `Papers.arxiv_2403_19431.BaseExtension.s5BValid_ax4`,
  `Papers.arxiv_2403_19431.BaseExtension.s5BValid_ax5`,
  `Papers.arxiv_2403_19431.BaseExtension.s5BValid_nec`,
  `Papers.arxiv_2403_19431.BaseExtension.s5Proof_s5BValid`.
- **Non-vacuity benchmark over `ℕ` and `Bool`**:
  `Papers.arxiv_2403_19431.BaseExtension.natBoolS5Family`,
  `Papers.arxiv_2403_19431.BaseExtension.natBoolS5Family_benchmark`.

## Source correspondence

Corresponds to `S5-igpl_1_.tex` (`arXiv:2403.19431v1`):

- Section 4, Definition 4.1 (`lines 398–402`): `EpistemicModal.EpistemicFormula`.
- Section 4, Definition 4.2 (`\label{EXTValidity}`, `lines 408–448`):
  `S5Supports`, `S5Entails`, `S5BValid`, `S5BEntails`, `s5Inconsistent_forall_iff`,
  `s5Inconsistent_exists_iff`.
- Section 4, Definition 4.3 (`\label{modalRelation}`, `lines 481–505`) & Figures 1–3
  (`\label{11(ab)}`, `lines 509–651`):
  `IsModalRel`, `IsS5ModalRel`, `IsS5ModalRelFamily`, `IsS5ModalRel.symm`.
- Section 4, Lemma 4.4 (`\label{ModalMonotonicity}`, `lines 696–708`):
  `S5Supports.mono`, `S5Entails.mono`, `s5Entails_empty_iff`.
- Section 4, Lemma 4.5 (`\label{EFQ}`, `lines 712–721`):
  `S5Supports.of_isInconsistent`.
- Section 4, Lemma 4.6 (`\label{ModalBehaviour}`, `lines 728–743`):
  `IsMaxCon.not_s5Supports_bot`, `IsMaxCon.s5Supports_imp_iff`,
  `IsMaxCon.s5Supports_imp_iff_not_or`, `IsMaxCon.modal_behaviour`,
  `IsMaxCon.s5Supports_neg_iff`.
- Section 4, Lemma 4.7 (`\label{lem:excludedmiddle}`, `lines 747–756`):
  `IsMaxCon.s5Supports_or_neg`.
- Section 4, Lemma 4.8 (`\label{lem:nonvalidMaxcon}`, `lines 760–769`) & Corollary 4.9
  (`lines 773–775`): `exists_isMaxCon_superset_not_s5Supports`,
  `s5Supports_iff_forall_isMaxCon`, `s5BValid_iff_forall_isMaxCon`.
- Section 5, Lemma 5.1 (`\label{lem:classicalaxioms}`, `lines 804–837, 1267–1294`):
  `S5Supports.mp`, `s5BValid_mp`, `s5BValid_ax1`, `s5BEntails_ax1`, `s5BValid_ax2`,
  `s5BEntails_ax2`, `s5BValid_ax3`, `s5BEntails_ax3`.
- Section 5, Lemma 5.2 (`\label{lem:modalaxioms}`, `lines 851–877, 1298–1336`):
  `s5BValid_axK`, `s5BEntails_axK`, `s5BValid_axT`, `s5BEntails_axT`, `s5BValid_ax4`,
  `s5BEntails_ax4`, `s5BValid_ax5`, `s5BEntails_ax5`, `s5BValid_nec`.
- Section 5, Theorem 5.3 (Completeness, `lines 908–909`):
  `s5Proof_s5BValid`.

## Formalization Notes

None (minor expositional proof-sketch typos in the appendix proofs of Lemma 5.2, lines 1311 and
1319, do not affect any definitions or statements).
-/

@[expose] public section

namespace Papers.arxiv_2403_19431

namespace BaseExtension

open EpistemicModal

universe u v

/-! ### Multi-Agent Modal Relations and $S5$-Modal Relations -/

section ModalRelations

variable {P : Type u} {A : Type v}

/-- Four structural conditions for a modal relation `R` on bases `Base P`: (a) inconsistent bases
access at least one inconsistent base and only inconsistent bases; (b) consistent bases access only
consistent bases; (c) zig (no learning) upward along consistent base extensions; (d) zag (perfect
recall) downward from consistent right endpoints. -/
structure IsModalRel (R : SetRel (Base P) (Base P)) : Prop where
  /-- Every inconsistent base accesses at least one inconsistent base and only inconsistent
  bases. -/
  inconsistent_rel : ∀ B : Base P, IsInconsistent B →
    (∃ C : Base P, (B, C) ∈ R ∧ IsInconsistent C) ∧
      (∀ D : Base P, (B, D) ∈ R → IsInconsistent D)
  /-- Every consistent base accesses only consistent bases. -/
  consistent_rel : ∀ B : Base P, IsConsistent B → ∀ C : Base P, (B, C) ∈ R → IsConsistent C
  /-- Zig (no learning): if `(B, C) ∈ R` and `D ⊇ B` is consistent, then some `E ⊇ C` satisfies
  `(D, E) ∈ R`. -/
  zig : ∀ B C : Base P, (B, C) ∈ R →
    ∀ D : Base P, IsConsistent D → B ⊆ D → ∃ E : Base P, C ⊆ E ∧ (D, E) ∈ R
  /-- Zag (perfect recall): if `C` is consistent, `(B, C) ∈ R`, and `D ⊆ B`, then some `E ⊆ C`
  satisfies `(D, E) ∈ R`. -/
  zag : ∀ B C : Base P, IsConsistent C → (B, C) ∈ R →
    ∀ D : Base P, D ⊆ B → ∃ E : Base P, E ⊆ C ∧ (D, E) ∈ R

@[grind =] theorem isModalRel_iff {R : SetRel (Base P) (Base P)} :
    IsModalRel R ↔
      (∀ B : Base P, IsInconsistent B →
          (∃ C : Base P, (B, C) ∈ R ∧ IsInconsistent C) ∧
          (∀ D : Base P, (B, D) ∈ R → IsInconsistent D)) ∧
      (∀ B : Base P, IsConsistent B → ∀ C : Base P, (B, C) ∈ R → IsConsistent C) ∧
      (∀ B C : Base P, (B, C) ∈ R →
          ∀ D : Base P, IsConsistent D → B ⊆ D → ∃ E : Base P, C ⊆ E ∧ (D, E) ∈ R) ∧
      (∀ B C : Base P, IsConsistent C → (B, C) ∈ R →
          ∀ D : Base P, D ⊆ B → ∃ E : Base P, E ⊆ C ∧ (D, E) ∈ R) :=
  ⟨fun ⟨ha, hb, hc, hd⟩ ↦ ⟨ha, hb, hc, hd⟩, fun ⟨ha, hb, hc, hd⟩ ↦ ⟨ha, hb, hc, hd⟩⟩

/-- An $S5$-modal relation on bases `Base P`: a modal relation (`IsModalRel R`) that is reflexive,
transitive, and Euclidean. -/
structure IsS5ModalRel (R : SetRel (Base P) (Base P)) : Prop extends IsModalRel R where
  /-- Reflexivity: `(B, B) ∈ R` for every base `B`. -/
  refl : R.IsRefl
  /-- Transitivity: `(B, C) ∈ R` and `(C, D) ∈ R` imply `(B, D) ∈ R`. -/
  trans : R.IsTrans
  /-- Euclideanness: `(B, C) ∈ R` and `(B, D) ∈ R` imply `(C, D) ∈ R`. -/
  euclidean : R.IsEuclidean

@[grind =] theorem isS5ModalRel_iff {R : SetRel (Base P) (Base P)} :
    IsS5ModalRel R ↔ IsModalRel R ∧ R.IsRefl ∧ R.IsTrans ∧ R.IsEuclidean :=
  ⟨fun h ↦ ⟨h.toIsModalRel, h.refl, h.trans, h.euclidean⟩,
    fun ⟨hm, hr, ht, he⟩ ↦ ⟨hm, hr, ht, he⟩⟩

/-- Every $S5$-modal relation is symmetric. -/
theorem IsS5ModalRel.symm {R : SetRel (Base P) (Base P)} (hR : IsS5ModalRel R) : R.IsSymm :=
  have _ : R.IsRefl := hR.refl
  isSymm_of_isRefl_isEuclidean hR.euclidean

/-- Symmetry helper for `IsS5ModalRel`. -/
theorem IsS5ModalRel.symm_rel {R : SetRel (Base P) (Base P)} (hR : IsS5ModalRel R)
    {B C : Base P} (h : (B, C) ∈ R) : (C, B) ∈ R :=
  hR.symm.symm _ _ h

/-- An agent-indexed family `R : A → SetRel (Base P) (Base P)` is a family of modal relations if
every `R a` satisfies `IsModalRel`. -/
def IsModalRelFamily (R : A → SetRel (Base P) (Base P)) : Prop :=
  ∀ a : A, IsModalRel (R a)

lemma isModalRelFamily_def (R : A → SetRel (Base P) (Base P)) :
    IsModalRelFamily R = ∀ a : A, IsModalRel (R a) := rfl

@[simp, grind =] theorem isModalRelFamily_iff {R : A → SetRel (Base P) (Base P)} :
    IsModalRelFamily R ↔ ∀ a : A, IsModalRel (R a) := Iff.rfl

/-- An agent-indexed family `R : A → SetRel (Base P) (Base P)` is a family of $S5$-modal
relations if every `R a` satisfies `IsS5ModalRel`. -/
def IsS5ModalRelFamily (R : A → SetRel (Base P) (Base P)) : Prop :=
  ∀ a : A, IsS5ModalRel (R a)

lemma isS5ModalRelFamily_def (R : A → SetRel (Base P) (Base P)) :
    IsS5ModalRelFamily R = ∀ a : A, IsS5ModalRel (R a) := rfl

@[simp, grind =] theorem isS5ModalRelFamily_iff {R : A → SetRel (Base P) (Base P)} :
    IsS5ModalRelFamily R ↔ ∀ a : A, IsS5ModalRel (R a) := Iff.rfl

/-- Every $S5$-modal relation family is a modal relation family. -/
theorem IsS5ModalRelFamily.toIsModalRelFamily {R : A → SetRel (Base P) (Base P)}
    (hR : IsS5ModalRelFamily R) : IsModalRelFamily R := fun a ↦ (hR a).toIsModalRel

/-- The identity relation `SetRel.id` on `Base P` is an $S5$-modal relation. -/
theorem isS5ModalRel_id : IsS5ModalRel (SetRel.id : SetRel (Base P) (Base P)) where
  inconsistent_rel B hB := ⟨⟨B, rfl, hB⟩, fun _ hBD ↦ hBD ▸ hB⟩
  consistent_rel _ hB _ hBC := hBC ▸ hB
  zig _ _ hBC D _ hBD := ⟨D, hBC ▸ hBD, rfl⟩
  zag _ _ _ hBC D hDB := ⟨D, hBC ▸ hDB, rfl⟩
  refl := ⟨fun _ ↦ rfl⟩
  trans := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  euclidean := SetRel.isEuclidean_iff.mpr fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂

/-- Constant identity $S5$-modal relation family `fun _ ↦ SetRel.id`. -/
theorem isS5ModalRelFamily_const_id :
    IsS5ModalRelFamily (fun _ : A ↦ (SetRel.id : SetRel (Base P) (Base P))) :=
  fun _ ↦ isS5ModalRel_id

/-- The canonical two-component equivalence relation relating all inconsistent bases to each other
and all consistent bases to each other. -/
def twoComponentS5ModalRel : SetRel (Base P) (Base P) :=
  {x : Base P × Base P | IsInconsistent x.1 ↔ IsInconsistent x.2}

lemma twoComponentS5ModalRel_def :
    (twoComponentS5ModalRel : SetRel (Base P) (Base P)) =
      {x : Base P × Base P | IsInconsistent x.1 ↔ IsInconsistent x.2} := rfl

@[simp, grind =] theorem mem_twoComponentS5ModalRel_iff {B C : Base P} :
    (B, C) ∈ (twoComponentS5ModalRel : SetRel (Base P) (Base P)) ↔
      (IsInconsistent B ↔ IsInconsistent C) := Iff.rfl

/-- `twoComponentS5ModalRel` is an $S5$-modal relation on `Base P`. -/
theorem isS5ModalRel_twoComponentS5ModalRel :
    IsS5ModalRel (twoComponentS5ModalRel : SetRel (Base P) (Base P)) where
  inconsistent_rel B hB :=
    ⟨⟨Set.univ, (mem_twoComponentS5ModalRel_iff).mpr (iff_of_true hB isInconsistent_univ),
        isInconsistent_univ⟩,
      fun _ hBD ↦ hBD.mp hB⟩
  consistent_rel B hB C hBC hC := hB (hBC.mpr hC)
  zig B C hBC D hD hBD := by
    have hB : IsConsistent B := hD.subset hBD
    have hC : IsConsistent C := fun hinc ↦ hB (hBC.mpr hinc)
    exact ⟨C, Set.Subset.rfl, iff_of_false hD hC⟩
  zag B C hC hBC D hDB := by
    have hB : IsConsistent B := fun hinc ↦ hC (hBC.mp hinc)
    exact ⟨C, Set.Subset.rfl, iff_of_false (hB.subset hDB) hC⟩
  refl := ⟨fun _ ↦ Iff.rfl⟩
  trans := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  euclidean := SetRel.isEuclidean_iff.mpr fun _ _ _ h₁ h₂ ↦ h₁.symm.trans h₂

end ModalRelations

/-! ### Multi-Agent $S5$ Base-Extension Support, Entailment, and Validity -/

section S5Semantics

variable {P : Type u} {A : Type v}

/-- Multi-agent $S5$ base-extension support $\Vdash_{\mathscr{B}, \mathfrak{R}_A} \varphi$
for an epistemic formula `φ : EpistemicFormula A P` at a base `B : Base P` relative to an
agent-indexed relation family `R : A → SetRel (Base P) (Base P)`. -/
def S5Supports (R : A → SetRel (Base P) (Base P)) (B : Base P) : EpistemicFormula A P → Prop
  | .var p => p ∈ closure B
  | .bot => ∀ p : P, p ∈ closure B
  | .imp φ ψ => ∀ C : Base P, B ⊆ C → S5Supports R C φ → S5Supports R C ψ
  | .know a φ => ∀ C : Base P, (B, C) ∈ R a → S5Supports R C φ

lemma s5Supports_def (R : A → SetRel (Base P) (Base P)) (B : Base P)
    (φ : EpistemicFormula A P) :
    S5Supports R B φ = match φ with
      | .var p => p ∈ closure B
      | .bot => ∀ p : P, p ∈ closure B
      | .imp ψ₁ ψ₂ => ∀ C : Base P, B ⊆ C → S5Supports R C ψ₁ → S5Supports R C ψ₂
      | .know a ψ => ∀ C : Base P, (B, C) ∈ R a → S5Supports R C ψ := by
  cases φ <;> rfl

@[simp, grind =] theorem s5Supports_var {R : A → SetRel (Base P) (Base P)} {B : Base P} {p : P} :
    S5Supports R B (.var p) ↔ p ∈ closure B := Iff.rfl

@[simp, grind =] theorem s5Supports_bot {R : A → SetRel (Base P) (Base P)} {B : Base P} :
    S5Supports R B .bot ↔ ∀ p : P, p ∈ closure B := Iff.rfl

@[simp, grind =] theorem s5Supports_imp {R : A → SetRel (Base P) (Base P)} {B : Base P}
    {φ ψ : EpistemicFormula A P} :
    S5Supports R B (φ.imp ψ) ↔ ∀ C : Base P, B ⊆ C → S5Supports R C φ → S5Supports R C ψ :=
  Iff.rfl

@[simp, grind =] theorem s5Supports_know {R : A → SetRel (Base P) (Base P)} {B : Base P} {a : A}
    {φ : EpistemicFormula A P} :
    S5Supports R B (.know a φ) ↔ ∀ C : Base P, (B, C) ∈ R a → S5Supports R C φ := Iff.rfl

theorem s5Supports_neg {R : A → SetRel (Base P) (Base P)} {B : Base P}
    {φ : EpistemicFormula A P} :
    S5Supports R B φ.neg ↔ ∀ C : Base P, B ⊆ C → S5Supports R C φ → S5Supports R C .bot := by
  rw [EpistemicFormula.neg_def, s5Supports_imp]

@[simp] theorem s5Supports_top (R : A → SetRel (Base P) (Base P)) (B : Base P) :
    S5Supports R B .top := by
  rw [EpistemicFormula.top_def, s5Supports_neg]; exact fun _ _ h ↦ h

/-- Support of `.bot` in `S5Supports` coincides with `IsInconsistent`. -/
theorem s5Supports_bot_iff_isInconsistent {R : A → SetRel (Base P) (Base P)} {B : Base P} :
    S5Supports R B .bot ↔ IsInconsistent B := Iff.rfl

/-- Characterization of $S5$-inconsistency of a base `B`: `.bot` holds at `B` across all $S5$-modal
relation families iff `IsInconsistent B`. -/
theorem s5Inconsistent_forall_iff {B : Base P} :
    (∀ R : A → SetRel (Base P) (Base P), IsS5ModalRelFamily R → S5Supports R B .bot) ↔
      IsInconsistent B :=
  ⟨fun h ↦ h _ isS5ModalRelFamily_const_id, fun h _ _ ↦ h⟩

/-- Characterization of $S5$-inconsistency of a base `B`: `.bot` holds at `B` under some $S5$-modal
relation family iff `IsInconsistent B`. -/
theorem s5Inconsistent_exists_iff {B : Base P} :
    (∃ R : A → SetRel (Base P) (Base P), IsS5ModalRelFamily R ∧ S5Supports R B .bot) ↔
      IsInconsistent B :=
  ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨_, isS5ModalRelFamily_const_id, h⟩⟩

/-- Local modus ponens (`MP*`) for `S5Supports` at a fixed base `B` and relation family `R`. -/
theorem S5Supports.mp {R : A → SetRel (Base P) (Base P)} {B : Base P}
    {φ ψ : EpistemicFormula A P} (himp : S5Supports R B (φ.imp ψ)) (hφ : S5Supports R B φ) :
    S5Supports R B ψ := himp B Set.Subset.rfl hφ

/-- Multi-agent $S5$ base-extension consequence $\Gamma \Vdash_{\mathscr{B}, \mathfrak{R}_A}
\varphi$: every superset base `C ⊇ B` supporting all `ψ ∈ Γ` also supports `φ` (for any modal
relation family `R`, `s5Entails_empty_iff` identifies the `Γ = ∅` case with `S5Supports R B φ` via
`S5Supports.mono`). -/
def S5Entails (R : A → SetRel (Base P) (Base P)) (B : Base P)
    (Γ : Set (EpistemicFormula A P)) (φ : EpistemicFormula A P) : Prop :=
  ∀ C : Base P, B ⊆ C → (∀ ψ ∈ Γ, S5Supports R C ψ) → S5Supports R C φ

lemma s5Entails_def (R : A → SetRel (Base P) (Base P)) (B : Base P)
    (Γ : Set (EpistemicFormula A P)) (φ : EpistemicFormula A P) :
    S5Entails R B Γ φ =
      ∀ C : Base P, B ⊆ C → (∀ ψ ∈ Γ, S5Supports R C ψ) → S5Supports R C φ := rfl

@[grind =] theorem s5Entails_iff {R : A → SetRel (Base P) (Base P)} {B : Base P}
    {Γ : Set (EpistemicFormula A P)} {φ : EpistemicFormula A P} :
    S5Entails R B Γ φ ↔
      ∀ C : Base P, B ⊆ C → (∀ ψ ∈ Γ, S5Supports R C ψ) → S5Supports R C φ := Iff.rfl

/-- Entailment from `{φ}` at `B, R` coincides with support of `φ.imp ψ` at `B, R`. -/
@[simp, grind =] theorem s5Entails_singleton_iff {R : A → SetRel (Base P) (Base P)} {B : Base P}
    {φ ψ : EpistemicFormula A P} :
    S5Entails R B {φ} ψ ↔ S5Supports R B (φ.imp ψ) := by
  simp only [s5Entails_iff, Set.mem_singleton_iff, forall_eq, s5Supports_imp]

/-- Multi-agent $S5$ base-extension validity $\Vdash \varphi$: `S5Supports R B φ` holds for all
bases `B : Base P` and all $S5$-modal relation families `R`. -/
def S5BValid (φ : EpistemicFormula A P) : Prop :=
  ∀ (R : A → SetRel (Base P) (Base P)), IsS5ModalRelFamily R → ∀ B : Base P, S5Supports R B φ

lemma s5BValid_def (φ : EpistemicFormula A P) :
    S5BValid φ =
      ∀ (R : A → SetRel (Base P) (Base P)), IsS5ModalRelFamily R → ∀ B : Base P, S5Supports R B φ :=
  rfl

@[grind =] theorem s5BValid_iff {φ : EpistemicFormula A P} :
    S5BValid φ ↔
      ∀ (R : A → SetRel (Base P) (Base P)), IsS5ModalRelFamily R → ∀ B : Base P, S5Supports R B φ :=
  Iff.rfl

/-- Global base-extension entailment $\Gamma \Vdash \varphi$: `S5Entails R B Γ φ` holds for all
bases `B` and all $S5$-modal relation families `R`. -/
def S5BEntails (Γ : Set (EpistemicFormula A P)) (φ : EpistemicFormula A P) : Prop :=
  ∀ (R : A → SetRel (Base P) (Base P)), IsS5ModalRelFamily R → ∀ B : Base P, S5Entails R B Γ φ

lemma s5BEntails_def (Γ : Set (EpistemicFormula A P)) (φ : EpistemicFormula A P) :
    S5BEntails Γ φ =
      ∀ (R : A → SetRel (Base P) (Base P)), IsS5ModalRelFamily R → ∀ B : Base P,
        S5Entails R B Γ φ := rfl

@[grind =] theorem s5BEntails_iff {Γ : Set (EpistemicFormula A P)} {φ : EpistemicFormula A P} :
    S5BEntails Γ φ ↔
      ∀ (R : A → SetRel (Base P) (Base P)), IsS5ModalRelFamily R → ∀ B : Base P,
        S5Entails R B Γ φ := Iff.rfl

/-- Global entailment from `{φ}` to `ψ` is equivalent to base-extension validity of `φ → ψ`. -/
@[simp, grind =] theorem s5BEntails_singleton_iff {φ ψ : EpistemicFormula A P} :
    S5BEntails {φ} ψ ↔ S5BValid (φ.imp ψ) := by
  simp only [s5BEntails_iff, s5Entails_singleton_iff, s5BValid_iff]

end S5Semantics

/-! ### Structural Lemmas of Section 4: EFQ, Monotonicity, and Maximally Consistent Bases -/

section Section4Lemmas

variable {P : Type u} {A : Type v}

/-- *Ex falso quodlibet*: for any modal relation family `R` (requiring only inconsistent-base
closure), every inconsistent base supports every epistemic formula `φ`. -/
theorem S5Supports.of_isInconsistent {R : A → SetRel (Base P) (Base P)} (hR : IsModalRelFamily R)
    {B : Base P} (hB : IsInconsistent B) (φ : EpistemicFormula A P) : S5Supports R B φ := by
  induction φ generalizing B with
  | var p => exact hB p
  | bot => exact hB
  | imp _ _ _ ihψ => exact fun _ hBC _ ↦ ihψ (hB.superset hBC)
  | know a _ ih => exact fun _ hBC ↦ ih (((hR a).inconsistent_rel B hB).2 _ hBC)

/-- Monotonicity of base-extension support: for any modal relation family `R`, if `B₁ ⊆ B₂` and
`S5Supports R B₁ φ`, then `S5Supports R B₂ φ`. -/
theorem S5Supports.mono {R : A → SetRel (Base P) (Base P)} (hR : IsModalRelFamily R)
    {B₁ B₂ : Base P} (hsub : B₁ ⊆ B₂) {φ : EpistemicFormula A P} (h : S5Supports R B₁ φ) :
    S5Supports R B₂ φ := by
  induction φ generalizing B₁ B₂ with
  | var p => exact closure_mono hsub h
  | bot => exact fun p ↦ closure_mono hsub (h p)
  | imp _ _ _ _ => exact fun C hB₂C hφ ↦ h C (hsub.trans hB₂C) hφ
  | know a ψ ih =>
    intro E hBE
    by_cases hE : IsConsistent E
    · obtain ⟨D, hDE, hB₁D⟩ := (hR a).zag B₂ E hE hBE B₁ hsub
      exact ih hDE (h D hB₁D)
    · exact .of_isInconsistent hR (not_isConsistent_iff.mp hE) ψ

/-- Monotonicity of base-extension entailment: if `S5Entails R B₁ Γ φ` and `B₁ ⊆ B₂`, then
`S5Entails R B₂ Γ φ`. -/
theorem S5Entails.mono {R : A → SetRel (Base P) (Base P)} {B₁ B₂ : Base P} (hsub : B₁ ⊆ B₂)
    {Γ : Set (EpistemicFormula A P)} {φ : EpistemicFormula A P} (h : S5Entails R B₁ Γ φ) :
    S5Entails R B₂ Γ φ := fun C hB₂C hΓ ↦ h C (hsub.trans hB₂C) hΓ

/-- Entailment from the empty set coincides with support under any modal relation family. -/
theorem s5Entails_empty_iff {R : A → SetRel (Base P) (Base P)} (hR : IsModalRelFamily R)
    {B : Base P} {φ : EpistemicFormula A P} :
    S5Entails R B ∅ φ ↔ S5Supports R B φ :=
  ⟨fun h ↦ h B Set.Subset.rfl fun _ hmem ↦ False.elim hmem,
    fun h _ hBC _ ↦ h.mono hR hBC⟩

/-- Global entailment from the empty set coincides with base-extension validity. -/
@[simp] theorem s5BEntails_empty_iff {φ : EpistemicFormula A P} :
    S5BEntails (∅ : Set (EpistemicFormula A P)) φ ↔ S5BValid φ :=
  ⟨fun h R hR B ↦ (s5Entails_empty_iff hR.toIsModalRelFamily).mp (h R hR B),
    fun h R hR B ↦ (s5Entails_empty_iff hR.toIsModalRelFamily).mpr (h R hR B)⟩

/-- Falsum `.bot` is never supported at a maximally consistent base. -/
theorem IsMaxCon.not_s5Supports_bot {R : A → SetRel (Base P) (Base P)} {B : Base P}
    (hB : IsMaxCon B) : ¬ S5Supports R B .bot := hB.isConsistent

/-- At a maximally consistent base `B` under any modal relation family `R`, `φ.imp ψ` is supported
iff support of `φ` at `B` implies support of `ψ` at `B`. -/
theorem IsMaxCon.s5Supports_imp_iff {R : A → SetRel (Base P) (Base P)} (hR : IsModalRelFamily R)
    {B : Base P} (hB : IsMaxCon B) {φ ψ : EpistemicFormula A P} :
    S5Supports R B (φ.imp ψ) ↔ (S5Supports R B φ → S5Supports R B ψ) := by
  refine ⟨fun h hφ ↦ h.mp hφ, fun h C hBC hCφ ↦ ?_⟩
  rcases Set.eq_or_ssubset_of_subset hBC with rfl | hss
  · exact h hCφ
  · exact .of_isInconsistent hR (hB.isInconsistent_of_ssubset hss) ψ

/-- Disjunctive material-implication form at maximally consistent bases: `φ → ψ` is supported at
`B` iff `¬ S5Supports R B φ ∨ S5Supports R B ψ`. -/
theorem IsMaxCon.s5Supports_imp_iff_not_or {R : A → SetRel (Base P) (Base P)}
    (hR : IsModalRelFamily R) {B : Base P} (hB : IsMaxCon B) {φ ψ : EpistemicFormula A P} :
    S5Supports R B (φ.imp ψ) ↔ (¬ S5Supports R B φ ∨ S5Supports R B ψ) := by
  classical rw [hB.s5Supports_imp_iff hR, imp_iff_not_or]

/-- Truth-functional evaluation of `⊥` and `→` at maximally consistent bases under any $S5$-modal
relation family. -/
theorem IsMaxCon.modal_behaviour {R : A → SetRel (Base P) (Base P)} (hR : IsS5ModalRelFamily R)
    {B : Base P} (hB : IsMaxCon B) :
    ¬ S5Supports R B .bot ∧ ∀ φ ψ : EpistemicFormula A P,
      S5Supports R B (φ.imp ψ) ↔ (¬ S5Supports R B φ ∨ S5Supports R B ψ) :=
  ⟨hB.not_s5Supports_bot, fun _ _ ↦ hB.s5Supports_imp_iff_not_or hR.toIsModalRelFamily⟩

/-- At a maximally consistent base `B`, `φ.neg` is supported iff `φ` is not supported at `B`. -/
theorem IsMaxCon.s5Supports_neg_iff {R : A → SetRel (Base P) (Base P)} (hR : IsModalRelFamily R)
    {B : Base P} (hB : IsMaxCon B) {φ : EpistemicFormula A P} :
    S5Supports R B φ.neg ↔ ¬ S5Supports R B φ := by
  rw [EpistemicFormula.neg_def, hB.s5Supports_imp_iff hR]
  exact ⟨fun h hφ ↦ hB.not_s5Supports_bot (h hφ), fun h hφ ↦ False.elim (h hφ)⟩

/-- Law of excluded middle at maximally consistent bases: for every formula `φ`, maximally
consistent base `B`, and modal relation family `R`, either `φ` or `φ → ⊥` is supported at `B`. -/
theorem IsMaxCon.s5Supports_or_neg {R : A → SetRel (Base P) (Base P)} (hR : IsModalRelFamily R)
    {B : Base P} (hB : IsMaxCon B) (φ : EpistemicFormula A P) :
    S5Supports R B φ ∨ S5Supports R B φ.neg := by
  rw [hB.s5Supports_neg_iff hR]
  exact Classical.em _

/-- Maximally consistent countermodel extension: for every $S5$-modal relation family `R`, formula
`φ`, and base `B` with `¬ S5Supports R B φ`, there exists a maximally consistent superset `C ⊇ B`
such that `¬ S5Supports R C φ`. -/
theorem exists_isMaxCon_superset_not_s5Supports {R : A → SetRel (Base P) (Base P)}
    (hR : IsS5ModalRelFamily R) {B : Base P} {φ : EpistemicFormula A P}
    (h : ¬ S5Supports R B φ) :
    ∃ C : Base P, B ⊆ C ∧ IsMaxCon C ∧ ¬ S5Supports R C φ := by
  induction φ generalizing B with
  | var p => exact exists_isMaxCon_superset_not_mem_closure h
  | bot =>
    obtain ⟨C, hsub, hMax⟩ := exists_isMaxCon_superset h
    exact ⟨C, hsub, hMax, hMax.not_s5Supports_bot⟩
  | imp φ ψ _ ihψ =>
    rw [s5Supports_imp] at h; push Not at h
    obtain ⟨D, hBD, hDφ, hnDψ⟩ := h
    obtain ⟨C, hDC, hMax, hnCψ⟩ := ihψ hnDψ
    refine ⟨C, hBD.trans hDC, hMax, ?_⟩
    rw [hMax.s5Supports_imp_iff hR.toIsModalRelFamily]
    exact fun himp ↦ hnCψ (himp (hDφ.mono hR.toIsModalRelFamily hDC))
  | know a ψ ih =>
    rw [s5Supports_know] at h; push Not at h
    obtain ⟨C, hBC, hnCψ⟩ := h
    obtain ⟨Cstar, hCCstar, hCstarMax, hnCstarψ⟩ := ih hnCψ
    have hCB : (C, B) ∈ R a := (hR a).symm_rel hBC
    obtain ⟨B', hBB', hCstarB'⟩ :=
      (hR a).zig C B hCB Cstar hCstarMax.isConsistent hCCstar
    have hB'Cstar : (B', Cstar) ∈ R a := (hR a).symm_rel hCstarB'
    have hB'cons : IsConsistent B' :=
      (hR a).consistent_rel Cstar hCstarMax.isConsistent B' hCstarB'
    obtain ⟨Bstar, hB'Bstar, hBstarMax⟩ := exists_isMaxCon_superset hB'cons
    obtain ⟨E, hCstarE, hBstarE⟩ :=
      (hR a).zig B' Cstar hB'Cstar Bstar hBstarMax.isConsistent hB'Bstar
    have hEcons : IsConsistent E :=
      (hR a).consistent_rel Bstar hBstarMax.isConsistent E hBstarE
    have hECstar : E = Cstar :=
      (hCstarMax.eq_of_subset_of_isConsistent hCstarE hEcons).symm
    refine ⟨Bstar, hBB'.trans hB'Bstar, hBstarMax, ?_⟩
    rw [s5Supports_know]; push Not
    exact ⟨Cstar, hECstar ▸ hBstarE, hnCstarψ⟩

/-- A base `B` supports `φ` relative to an $S5$-modal relation family `R` iff every maximally
consistent superset `C ⊇ B` supports `φ`. -/
theorem s5Supports_iff_forall_isMaxCon {R : A → SetRel (Base P) (Base P)}
    (hR : IsS5ModalRelFamily R) {B : Base P} {φ : EpistemicFormula A P} :
    S5Supports R B φ ↔ ∀ C : Base P, B ⊆ C → IsMaxCon C → S5Supports R C φ := by
  refine ⟨fun h C hBC _ ↦ h.mono hR.toIsModalRelFamily hBC, fun h ↦ ?_⟩
  by_contra hn
  obtain ⟨C, hBC, hMax, hnC⟩ := exists_isMaxCon_superset_not_s5Supports hR hn
  exact hnC (h C hBC hMax)

/-- An epistemic formula `φ` is valid in multi-agent $S5$ base-extension semantics iff it is
supported at all maximally consistent bases under all $S5$-modal relation families. -/
theorem s5BValid_iff_forall_isMaxCon {φ : EpistemicFormula A P} :
    S5BValid φ ↔
      ∀ (R : A → SetRel (Base P) (Base P)), IsS5ModalRelFamily R →
        ∀ B : Base P, IsMaxCon B → S5Supports R B φ :=
  ⟨fun h R hR B _ ↦ h R hR B, fun h R hR _ ↦
    (s5Supports_iff_forall_isMaxCon hR).mpr fun C _ hC ↦ h R hR C hC⟩

end Section4Lemmas

/-! ### Completeness: Classical Axioms, Modal Axioms, and Hilbert Derivability -/

section Completeness

variable {P : Type u} {A : Type v}

/-- Global modus ponens `(MP)` for `S5BValid`: if `S5BValid (φ.imp ψ)` and `S5BValid φ`, then
`S5BValid ψ`. -/
theorem s5BValid_mp {φ ψ : EpistemicFormula A P} (himp : S5BValid (φ.imp ψ))
    (hφ : S5BValid φ) : S5BValid ψ := fun R hR B ↦ (himp R hR B).mp (hφ R hR B)

/-- Classical axiom `(1)`: `φ → (ψ → φ)` is valid in multi-agent $S5$ base-extension semantics. -/
theorem s5BValid_ax1 (φ ψ : EpistemicFormula A P) :
    S5BValid (φ.imp (ψ.imp φ)) := by
  intro R hR B C _ hφ D hCD _
  exact hφ.mono hR.toIsModalRelFamily hCD

/-- Classical axiom `(1)`, entailment form: `{φ} ⊩ ψ → φ`. -/
theorem s5BEntails_ax1 (φ ψ : EpistemicFormula A P) :
    S5BEntails ({φ} : Set (EpistemicFormula A P)) (ψ.imp φ) :=
  s5BEntails_singleton_iff.mpr (s5BValid_ax1 φ ψ)

/-- Classical axiom `(2)`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))` is valid in multi-agent $S5$
base-extension semantics. -/
theorem s5BValid_ax2 (φ ψ χ : EpistemicFormula A P) :
    S5BValid ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))) := by
  intro R hR B C _ h₁ D hCD h₂ E hDE hφ
  exact ((h₁.mono hR.toIsModalRelFamily (hCD.trans hDE)).mp hφ).mp
    ((h₂.mono hR.toIsModalRelFamily hDE).mp hφ)

/-- Classical axiom `(2)`, entailment form: `{φ → (ψ → χ)} ⊩ (φ → ψ) → (φ → χ)`. -/
theorem s5BEntails_ax2 (φ ψ χ : EpistemicFormula A P) :
    S5BEntails ({φ.imp (ψ.imp χ)} : Set (EpistemicFormula A P))
      ((φ.imp ψ).imp (φ.imp χ)) :=
  s5BEntails_singleton_iff.mpr (s5BValid_ax2 φ ψ χ)

/-- Classical axiom `(3)`: `(¬φ → ¬ψ) → (ψ → φ)` is valid in multi-agent $S5$ base-extension
semantics. -/
theorem s5BValid_ax3 (φ ψ : EpistemicFormula A P) :
    S5BValid ((φ.neg.imp ψ.neg).imp (ψ.imp φ)) := by
  rw [s5BValid_iff_forall_isMaxCon]
  intro R hR B hMax
  rw [hMax.s5Supports_imp_iff hR.toIsModalRelFamily,
    hMax.s5Supports_imp_iff hR.toIsModalRelFamily,
    hMax.s5Supports_imp_iff hR.toIsModalRelFamily,
    hMax.s5Supports_neg_iff hR.toIsModalRelFamily,
    hMax.s5Supports_neg_iff hR.toIsModalRelFamily]
  tauto

/-- Classical axiom `(3)`, entailment form: `{¬φ → ¬ψ} ⊩ ψ → φ`. -/
theorem s5BEntails_ax3 (φ ψ : EpistemicFormula A P) :
    S5BEntails ({φ.neg.imp ψ.neg} : Set (EpistemicFormula A P)) (ψ.imp φ) :=
  s5BEntails_singleton_iff.mpr (s5BValid_ax3 φ ψ)

/-- Modal distribution axiom `(K)`: `K_a (φ → ψ) → (K_a φ → K_a ψ)` is valid in multi-agent $S5$
base-extension semantics. -/
theorem s5BValid_axK (a : A) (φ ψ : EpistemicFormula A P) :
    S5BValid ((EpistemicFormula.know a (φ.imp ψ)).imp
      ((EpistemicFormula.know a φ).imp (EpistemicFormula.know a ψ))) := by
  intro R hR B C _ hKimp D hCD hKφ E hDE
  exact ((hKimp.mono hR.toIsModalRelFamily hCD E hDE).mp (hKφ E hDE))

/-- Modal distribution axiom `(K)`, entailment form: `{K_a (φ → ψ)} ⊩ K_a φ → K_a ψ`. -/
theorem s5BEntails_axK (a : A) (φ ψ : EpistemicFormula A P) :
    S5BEntails ({EpistemicFormula.know a (φ.imp ψ)} : Set (EpistemicFormula A P))
      ((EpistemicFormula.know a φ).imp (EpistemicFormula.know a ψ)) :=
  s5BEntails_singleton_iff.mpr (s5BValid_axK a φ ψ)

/-- Reflexivity axiom `(T)`: `K_a φ → φ` is valid in multi-agent $S5$ base-extension semantics. -/
theorem s5BValid_axT (a : A) (φ : EpistemicFormula A P) :
    S5BValid ((EpistemicFormula.know a φ).imp φ) :=
  fun _ hR _ C _ hK ↦ hK C ((hR a).refl.refl C)

/-- Reflexivity axiom `(T)`, entailment form: `{K_a φ} ⊩ φ`. -/
theorem s5BEntails_axT (a : A) (φ : EpistemicFormula A P) :
    S5BEntails ({EpistemicFormula.know a φ} : Set (EpistemicFormula A P)) φ :=
  s5BEntails_singleton_iff.mpr (s5BValid_axT a φ)

/-- Positive introspection axiom `(4)`: `K_a φ → K_a K_a φ` is valid in multi-agent $S5$
base-extension semantics. -/
theorem s5BValid_ax4 (a : A) (φ : EpistemicFormula A P) :
    S5BValid ((EpistemicFormula.know a φ).imp
      (EpistemicFormula.know a (.know a φ))) :=
  fun _ hR _ _ _ hK _ hCD _ hDE ↦ hK _ ((hR a).trans.trans _ _ _ hCD hDE)

/-- Positive introspection axiom `(4)`, entailment form: `{K_a φ} ⊩ K_a K_a φ`. -/
theorem s5BEntails_ax4 (a : A) (φ : EpistemicFormula A P) :
    S5BEntails ({EpistemicFormula.know a φ} : Set (EpistemicFormula A P))
      (EpistemicFormula.know a (.know a φ)) :=
  s5BEntails_singleton_iff.mpr (s5BValid_ax4 a φ)

/-- Negative introspection axiom `(5)`: `¬K_a φ → K_a ¬K_a φ` is valid in multi-agent $S5$
base-extension semantics. -/
theorem s5BValid_ax5 (a : A) (φ : EpistemicFormula A P) :
    S5BValid ((EpistemicFormula.know a φ).neg.imp
      (EpistemicFormula.know a (EpistemicFormula.know a φ).neg)) := by
  intro R hR B C _ hnK D hCD E hDE hEK
  by_cases hE : IsConsistent E
  · have hDC : (D, C) ∈ R a := (hR a).symm_rel hCD
    obtain ⟨F, hCF, hEF⟩ := (hR a).zig D C hDC E hE hDE
    have hFCons : IsConsistent F := (hR a).consistent_rel E hE F hEF
    have hFE : (F, E) ∈ R a := (hR a).symm_rel hEF
    rw [s5Supports_neg] at hnK
    by_contra hnbot
    have hnFK : ¬ S5Supports R F (.know a φ) := fun hFK ↦
      hFCons (hnK F hCF hFK)
    rw [s5Supports_know] at hnFK; push Not at hnFK
    obtain ⟨G, hFG, hnGφ⟩ := hnFK
    have hEG : (E, G) ∈ R a := (hR a).euclidean hFE hFG
    exact hnGφ (hEK G hEG)
  · exact .of_isInconsistent hR.toIsModalRelFamily (not_isConsistent_iff.mp hE) .bot

/-- Negative introspection axiom `(5)`, entailment form: `{¬K_a φ} ⊩ K_a ¬K_a φ`. -/
theorem s5BEntails_ax5 (a : A) (φ : EpistemicFormula A P) :
    S5BEntails ({(EpistemicFormula.know a φ).neg} : Set (EpistemicFormula A P))
      (EpistemicFormula.know a (EpistemicFormula.know a φ).neg) :=
  s5BEntails_singleton_iff.mpr (s5BValid_ax5 a φ)

/-- Necessitation rule `(NEC)`: if `φ` is valid in multi-agent $S5$ base-extension semantics, then
so is `K_a φ`. -/
theorem s5BValid_nec (a : A) {φ : EpistemicFormula A P} (h : S5BValid φ) :
    S5BValid (.know a φ) := fun R hR _ C _ ↦ h R hR C

/-- Completeness of base-extension semantics: every theorem of the multi-agent $S5$ Hilbert proof
system is valid in the multi-agent $S5$ base-extension semantics. -/
theorem s5Proof_s5BValid {φ : EpistemicFormula A P} (hp : S5Proof φ) : S5BValid φ := by
  induction hp with
  | ax1 φ ψ => exact s5BValid_ax1 φ ψ
  | ax2 φ ψ χ => exact s5BValid_ax2 φ ψ χ
  | ax3 φ ψ => exact s5BValid_ax3 φ ψ
  | axK a φ ψ => exact s5BValid_axK a φ ψ
  | axT a φ => exact s5BValid_axT a φ
  | ax4 a φ => exact s5BValid_ax4 a φ
  | ax5 a φ => exact s5BValid_ax5 a φ
  | mp _ _ ih₁ ih₂ => exact s5BValid_mp ih₁ ih₂
  | nec a _ ih => exact s5BValid_nec a ih

end Completeness

/-! ### Concrete Non-Vacuity Benchmarks over `ℕ` and `Bool` -/

section NatBoolBenchmarks

/-- Two-agent $S5$-modal relation family over `ℕ` indexed by `Bool`: agent `false` has the
identity relation `SetRel.id` while agent `true` has `twoComponentS5ModalRel`. -/
def natBoolS5Family : Bool → SetRel (Base ℕ) (Base ℕ)
  | false => SetRel.id
  | true => twoComponentS5ModalRel

lemma natBoolS5Family_def (b : Bool) :
    natBoolS5Family b = match b with
      | false => SetRel.id
      | true => twoComponentS5ModalRel := by cases b <;> rfl

/-- `natBoolS5Family` satisfies `IsS5ModalRelFamily`. -/
theorem isS5ModalRelFamily_natBoolS5Family : IsS5ModalRelFamily natBoolS5Family := by
  intro b; cases b
  · exact isS5ModalRel_id
  · exact isS5ModalRel_twoComponentS5ModalRel

/-- Non-vacuity benchmark on `natBoolS5Family` and `natChainBase`: agent `false` supports
`K_false (.var 0)` while agent `true` does not support `K_true (.var 0)`, and valid theorems such
as `K_false (.var 0) → .var 0` hold everywhere. -/
theorem natBoolS5Family_benchmark :
    IsS5ModalRelFamily natBoolS5Family ∧
      S5Supports natBoolS5Family natChainBase (.know false (.var 0)) ∧
      ¬ S5Supports natBoolS5Family natChainBase (.know true (.var 0)) ∧
      S5BValid ((EpistemicFormula.know false (.var 0)).imp (.var (0 : ℕ))) := by
  refine ⟨isS5ModalRelFamily_natBoolS5Family, ?_, ?_, ?_⟩
  · intro C hC
    change (natChainBase, C) ∈ (SetRel.id : SetRel (Base ℕ) (Base ℕ)) at hC
    subst hC
    simp [s5Supports_var, closure_natChainBase]
  · intro hK
    have hrel : (natChainBase, (∅ : Base ℕ)) ∈ natBoolS5Family true :=
      iff_of_false isConsistent_natChainBase isConsistent_empty
    have h0 : (0 : ℕ) ∈ closure (∅ : Base ℕ) := hK ∅ hrel
    simp at h0
  · exact s5Proof_s5BValid (S5Proof.axT false (.var (0 : ℕ)))

end NatBoolBenchmarks

end BaseExtension

end Papers.arxiv_2403_19431
