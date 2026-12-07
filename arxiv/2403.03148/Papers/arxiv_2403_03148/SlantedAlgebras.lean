module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea De Domenico, Ali Farjami, Krishna
   Manoorkar, Alessandra Palmigiano, Mattia Panettiere, Xiaolong Wang, "Obligations and
   permissions, algebraically", arXiv:2403.03148 (v2), https://arxiv.org/abs/2403.03148. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.CanonicalExtension.Basic
public import PaperLib.Order.Lattice.CanonicalExtension.Negation
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax

/-!
# Canonical Extensions, Slanted Algebras, and Lifted Adjunctions

This module formalizes Section 2.4 of *Obligations and permissions, algebraically*
(`arXiv:2403.03148v2`), building directly on `PaperLib.Order.Lattice.CanonicalExtension`:

- Proposition 2.3 (`prop:background can-ext`) and Proposition 2.4
  (`prop: compactness and existential ackermann`): closed/open density, closure under binary
  joins/meets and arbitrary meets/joins, antitone `σ`/`π` Galois extensions, and existential
  Ackermann compactness lemmas.
- Definition 2.5 (`def:slanted`): slanted algebras in the three signatures
  `τ_{◇,■}`, `τ_{▷,▶}`, and `τ_{◁,◀}` (`monotone`/`antitone`, `regular`, `normal`, `tense`).
- Definition 2.6 (`def: sigma and pi extensions of slanted`): `σ`- and `π`-extensions
  `◇^σ, ■^π, ▷^π, ▶^π, ◁^σ, ◀^σ` on `Order.CanonicalExtension A`, evaluation on closed/open and
  original elements, and compactness-decomposition characterizations.
- Lemma 2.5 (`lemma:tense and lifted adjunction`) and Corollary 2.6 (`cor:tense implies normal`):
  lifted adjoint pairs for tense lattice-based slanted algebras and normality of tense slanted
  algebras.
- Definition 2.7 (`def:slanted satisfaction and validity`): slanted `L_τ`-algebras and slanted
  satisfaction/validity of `L_τ`-inequalities.

## Main declarations

- `Papers.arxiv_2403_03148.prop_2_3_1` .. `Papers.arxiv_2403_03148.prop_2_4_3`:
  canonical extension background and existential Ackermann compactness.
- `Papers.arxiv_2403_03148.IsNormalDiaBox`, `Papers.arxiv_2403_03148.IsTenseDiaBox`,
  `Papers.arxiv_2403_03148.slantedDiaSigma`, `Papers.arxiv_2403_03148.slantedBoxPi`,
  `Papers.arxiv_2403_03148.slantedRTrPi`, `Papers.arxiv_2403_03148.slantedLTrSigma`:
  slanted algebras and `σ`/`π`-extensions.
- `Papers.arxiv_2403_03148.lemma_2_5_1` .. `Papers.arxiv_2403_03148.lemma_2_5_3`,
  `Papers.arxiv_2403_03148.cor_2_6_diabox`, `Papers.arxiv_2403_03148.cor_2_6_rtrbtr`,
  `Papers.arxiv_2403_03148.cor_2_6_ltrbltr`, `Papers.arxiv_2403_03148.SlantedLAlg`,
  `Papers.arxiv_2403_03148.IsSlantedLAlg`, `Papers.arxiv_2403_03148.slantedValid`:
  lifted tense adjunctions and slanted validity.

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v2`), Section 2.4
  (`ssec:canext slanted`): Propositions 2.3–2.4, Definitions 2.5–2.7, Lemma 2.5, and Corollary 2.6.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2403_03148

open Order Order.CanonicalExtension FirstOrder FirstOrder.Language

/-! ### Propositions 2.3 and 2.4: Canonical Extension Background and Existential Ackermann -/

section CanonicalExtensionBackground

variable {A : Type u}

/-- Proposition 2.3(1): closed/open order tests and denseness in `CanonicalExtension A`. -/
theorem prop_2_3_1 [Preorder A] (k₁ k₂ : CanonicalExtension A) (o₁ o₂ : CanonicalExtension A)
    (u₁ u₂ : CanonicalExtension A) :
    (IsClosed k₂ → (k₁ ≤ k₂ ↔ ∀ b : A, k₂ ≤ toCE b → k₁ ≤ toCE b)) ∧
    (IsOpen o₁ → (o₁ ≤ o₂ ↔ ∀ b : A, toCE b ≤ o₁ → toCE b ≤ o₂)) ∧
    (u₁ ≤ u₂ ↔ ∀ k : CanonicalExtension A, IsClosed k → k ≤ u₁ → k ≤ u₂) ∧
    (u₁ ≤ u₂ ↔ ∀ o : CanonicalExtension A, IsOpen o → u₂ ≤ o → u₁ ≤ o) :=
  ⟨fun hk₂ ↦ hk₂.le_isClosed_iff, fun ho₁ ↦ ho₁.le_isOpen_iff,
    le_iff_forall_isClosed_le, le_iff_forall_le_isOpen⟩

/-- Proposition 2.3(2): contravariant left Galois `σ`-extension `antiSigma neg`. -/
theorem prop_2_3_2 [Preorder A] {neg : A → A} (hanti : Antitone neg)
    (hadj : ∀ a b : A, neg a ≤ b ↔ neg b ≤ a) :
    Antitone (antiSigma neg) ∧
    (∀ u v : CanonicalExtension A, antiSigma neg u ≤ v ↔ antiSigma neg v ≤ u) ∧
    ((∀ a : A, a ≤ neg (neg a)) →
      ∀ u : CanonicalExtension A, u ≤ antiSigma neg (antiSigma neg u)) ∧
    (Function.Involutive neg → Function.Involutive (antiSigma neg)) :=
  ⟨antiSigma_anti neg, antiSigma_le_iff_le hanti hadj,
    fun hinv ↦ le_antiSigma_antiSigma hanti hadj hinv,
    fun hinvol ↦ antiSigma_involutive hanti hadj (fun a ↦ (hinvol a).ge)⟩

/-- Proposition 2.3(3): contravariant right Galois `π`-extension `antiPi neg`. -/
theorem prop_2_3_3 [Preorder A] {neg : A → A} (hanti : Antitone neg)
    (hadj : ∀ a b : A, a ≤ neg b ↔ b ≤ neg a) :
    Antitone (antiPi neg) ∧
    (∀ u v : CanonicalExtension A, u ≤ antiPi neg v ↔ v ≤ antiPi neg u) ∧
    ((∀ a : A, neg (neg a) ≤ a) →
      ∀ u : CanonicalExtension A, antiPi neg (antiPi neg u) ≤ u) ∧
    (Function.Involutive neg → Function.Involutive (antiPi neg)) :=
  ⟨antiPi_anti neg, le_antiPi_iff_le hanti hadj,
    fun hinv ↦ antiPi_antiPi_le hanti hadj hinv,
    fun hinvol ↦ antiPi_involutive hanti hadj (fun a ↦ (hinvol a).le)⟩

/-- Proposition 2.4(1): meets of down-directed families and existential Ackermann for `⊓`. -/
theorem prop_2_4_1 [SemilatticeInf A] (D₁ D₂ : Set A)
    (h1ne : D₁.Nonempty) (h1dir : DirectedOn (· ≥ ·) D₁)
    (h2ne : D₂.Nonempty) (h2dir : DirectedOn (· ≥ ·) D₂) :
    let D : Set A := {x : A | ∃ c₁ ∈ D₁, ∃ c₂ ∈ D₂, x = c₁ ⊓ c₂}
    let k₁ := ⨅ a ∈ D₁, toCE a
    let k₂ := ⨅ b ∈ D₂, toCE b
    (D.Nonempty ∧ DirectedOn (· ≥ ·) D) ∧
    (k₁ ⊓ k₂ = ⨅ x ∈ D, toCE x ∧ IsClosed (k₁ ⊓ k₂)) ∧
    (∀ k₁' k₂' : CanonicalExtension A, IsClosed k₁' → IsClosed k₂' →
      (∀ b : A, k₁' ⊓ k₂' ≤ toCE b ↔
        ∃ a₁ a₂ : A, k₁' ≤ toCE a₁ ∧ k₂' ≤ toCE a₂ ∧ a₁ ⊓ a₂ ≤ b) ∧
      (∀ o : CanonicalExtension A, IsOpen o →
        (k₁' ⊓ k₂' ≤ o ↔
          ∃ a₁ a₂ b : A, k₁' ≤ toCE a₁ ∧ k₂' ≤ toCE a₂ ∧ toCE b ≤ o ∧ a₁ ⊓ a₂ ≤ b))) := by
  intro D k₁ k₂
  have hDne : D.Nonempty :=
    let ⟨c₁, h₁⟩ := h1ne; let ⟨c₂, h₂⟩ := h2ne
    ⟨c₁ ⊓ c₂, c₁, h₁, c₂, h₂, rfl⟩
  have hDdir : DirectedOn (· ≥ ·) D := by
    rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩ _ ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    obtain ⟨e₁, he₁, hec₁, hed₁⟩ := h1dir c₁ hc₁ d₁ hd₁
    obtain ⟨e₂, he₂, hec₂, hed₂⟩ := h2dir c₂ hc₂ d₂ hd₂
    exact ⟨e₁ ⊓ e₂, ⟨e₁, he₁, e₂, he₂, rfl⟩, inf_le_inf hec₁ hec₂, inf_le_inf hed₁ hed₂⟩
  have heq : k₁ ⊓ k₂ = ⨅ x ∈ D, toCE x := by
    refine le_antisymm ?_ (le_inf (le_iInf₂ fun c₁ hc₁ ↦ ?_) (le_iInf₂ fun c₂ hc₂ ↦ ?_))
    · refine le_iInf₂ ?_
      rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩
      rw [toCE_inf]
      exact inf_le_inf (iInf₂_le c₁ hc₁) (iInf₂_le c₂ hc₂)
    · obtain ⟨d₂, hd₂⟩ := h2ne
      exact (iInf₂_le (c₁ ⊓ d₂) ⟨c₁, hc₁, d₂, hd₂, rfl⟩).trans (toCE_mono inf_le_left)
    · obtain ⟨d₁, hd₁⟩ := h1ne
      exact (iInf₂_le (d₁ ⊓ c₂) ⟨d₁, hd₁, c₂, hc₂, rfl⟩).trans (toCE_mono inf_le_right)
  have hcl : IsClosed (k₁ ⊓ k₂) :=
    (isClosed_iInf_of_directed h1ne h1dir).inf (isClosed_iInf_of_directed h2ne h2dir)
  refine ⟨⟨hDne, hDdir⟩, ⟨heq, hcl⟩, fun k₁' k₂' hk₁ hk₂ ↦ ⟨fun b ↦ ?_, fun o ho ↦ ?_⟩⟩
  · simpa only [toCE_le_toCE_iff] using inf_isClosed_le_isOpen_iff hk₁ hk₂ (isOpen_toCE b)
  · refine ⟨fun h ↦ ?_, fun ⟨a₁, a₂, b, ha₁, ha₂, hbo, hab⟩ ↦ ?_⟩
    · obtain ⟨a₁, a₂, ha₁, ha₂, hinf⟩ := (inf_isClosed_le_isOpen_iff hk₁ hk₂ ho).mp h
      obtain ⟨b, hab, hbo⟩ := ((isClosed_toCE (a₁ ⊓ a₂)).le_isOpen_iff_exists ho).mp hinf
      exact ⟨a₁, a₂, b, ha₁, ha₂, hbo, toCE_le_toCE_iff.mp hab⟩
    · exact (inf_isClosed_le_isOpen_iff hk₁ hk₂ ho).mpr
        ⟨a₁, a₂, ha₁, ha₂, (toCE_mono hab).trans hbo⟩

/-- Proposition 2.4(2): joins of up-directed families and existential Ackermann for `⊔`. -/
theorem prop_2_4_2 [SemilatticeSup A] (U₁ U₂ : Set A)
    (h1ne : U₁.Nonempty) (h1dir : DirectedOn (· ≤ ·) U₁)
    (h2ne : U₂.Nonempty) (h2dir : DirectedOn (· ≤ ·) U₂) :
    let U : Set A := {x : A | ∃ c₁ ∈ U₁, ∃ c₂ ∈ U₂, x = c₁ ⊔ c₂}
    let o₁ := ⨆ a ∈ U₁, toCE a
    let o₂ := ⨆ b ∈ U₂, toCE b
    (U.Nonempty ∧ DirectedOn (· ≤ ·) U) ∧
    (o₁ ⊔ o₂ = ⨆ x ∈ U, toCE x ∧ IsOpen (o₁ ⊔ o₂)) ∧
    (∀ o₁' o₂' : CanonicalExtension A, IsOpen o₁' → IsOpen o₂' →
      (∀ a : A, toCE a ≤ o₁' ⊔ o₂' ↔
        ∃ b₁ b₂ : A, toCE b₁ ≤ o₁' ∧ toCE b₂ ≤ o₂' ∧ a ≤ b₁ ⊔ b₂) ∧
      (∀ k : CanonicalExtension A, IsClosed k →
        (k ≤ o₁' ⊔ o₂' ↔
          ∃ a b₁ b₂ : A, k ≤ toCE a ∧ toCE b₁ ≤ o₁' ∧ toCE b₂ ≤ o₂' ∧ a ≤ b₁ ⊔ b₂))) := by
  intro U o₁ o₂
  have hUne : U.Nonempty :=
    let ⟨c₁, h₁⟩ := h1ne; let ⟨c₂, h₂⟩ := h2ne
    ⟨c₁ ⊔ c₂, c₁, h₁, c₂, h₂, rfl⟩
  have hUdir : DirectedOn (· ≤ ·) U := by
    rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩ _ ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    obtain ⟨e₁, he₁, hce₁, hde₁⟩ := h1dir c₁ hc₁ d₁ hd₁
    obtain ⟨e₂, he₂, hce₂, hde₂⟩ := h2dir c₂ hc₂ d₂ hd₂
    exact ⟨e₁ ⊔ e₂, ⟨e₁, he₁, e₂, he₂, rfl⟩, sup_le_sup hce₁ hce₂, sup_le_sup hde₁ hde₂⟩
  have heq : o₁ ⊔ o₂ = ⨆ x ∈ U, toCE x := by
    refine le_antisymm (sup_le (iSup₂_le fun c₁ hc₁ ↦ ?_) (iSup₂_le fun c₂ hc₂ ↦ ?_))
      (iSup₂_le ?_)
    · obtain ⟨d₂, hd₂⟩ := h2ne
      exact le_trans (toCE_mono le_sup_left)
        (le_iSup_of_le (c₁ ⊔ d₂) (le_iSup_of_le ⟨c₁, hc₁, d₂, hd₂, rfl⟩ le_rfl))
    · obtain ⟨d₁, hd₁⟩ := h1ne
      exact le_trans (toCE_mono le_sup_right)
        (le_iSup_of_le (d₁ ⊔ c₂) (le_iSup_of_le ⟨d₁, hd₁, c₂, hc₂, rfl⟩ le_rfl))
    · rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩
      rw [toCE_sup]
      exact sup_le_sup (le_iSup_of_le c₁ (le_iSup_of_le hc₁ le_rfl))
        (le_iSup_of_le c₂ (le_iSup_of_le hc₂ le_rfl))
  have hop : IsOpen (o₁ ⊔ o₂) :=
    (isOpen_iSup_of_directed h1ne h1dir).sup (isOpen_iSup_of_directed h2ne h2dir)
  refine ⟨⟨hUne, hUdir⟩, ⟨heq, hop⟩, fun o₁' o₂' ho₁ ho₂ ↦ ⟨fun a ↦ ?_, fun k hk ↦ ?_⟩⟩
  · simpa only [toCE_le_toCE_iff] using isClosed_le_sup_isOpen_iff (isClosed_toCE a) ho₁ ho₂
  · refine ⟨fun h ↦ ?_, fun ⟨a, b₁, b₂, hka, hb₁, hb₂, hab⟩ ↦ ?_⟩
    · obtain ⟨b₁, b₂, hb₁, hb₂, hsup⟩ := (isClosed_le_sup_isOpen_iff hk ho₁ ho₂).mp h
      obtain ⟨a, hka, hab⟩ := (hk.le_isOpen_iff_exists (isOpen_toCE (b₁ ⊔ b₂))).mp hsup
      exact ⟨a, b₁, b₂, hka, hb₁, hb₂, toCE_le_toCE_iff.mp hab⟩
    · exact (isClosed_le_sup_isOpen_iff hk ho₁ ho₂).mpr
        ⟨b₁, b₂, hb₁, hb₂, hka.trans (toCE_mono hab)⟩

end CanonicalExtensionBackground

/-! ### Definition 2.5: Slanted Algebras in Signatures `τ_{◇,■}`, `τ_{▷,▶}`, and `τ_{◁,◀}` -/

section SlantedDefinitions

/-- Slanted `τ_{◇,■}`-algebra: `dia : A → A^δ` is c-slanted and `box : A → A^δ` is o-slanted. -/
structure IsSlantedDiaBox {A : Type u} [Preorder A]
    (dia box : A → CanonicalExtension A) : Prop where
  /-- `dia` maps `A` into closed elements `K(A^δ)`. -/
  closed_dia : ∀ a : A, IsClosed (dia a)
  /-- `box` maps `A` into open elements `O(A^δ)`. -/
  open_box : ∀ a : A, IsOpen (box a)

/-- Monotone slanted `τ_{◇,■}`-algebra. -/
structure IsMonotoneDiaBox {A : Type u} [Preorder A]
    (dia box : A → CanonicalExtension A) : Prop extends IsSlantedDiaBox dia box where
  /-- `dia` is monotone. -/
  mono_dia : Monotone dia
  /-- `box` is monotone. -/
  mono_box : Monotone box

/-- Regular slanted `τ_{◇,■}`-algebra. -/
structure IsRegularDiaBox {A : Type u} [Lattice A]
    (dia box : A → CanonicalExtension A) : Prop extends IsSlantedDiaBox dia box where
  /-- `dia (a ⊔ b) = dia a ⊔ dia b`. -/
  dia_sup : ∀ a b : A, dia (a ⊔ b) = dia a ⊔ dia b
  /-- `box (a ⊓ b) = box a ⊓ box b`. -/
  box_inf : ∀ a b : A, box (a ⊓ b) = box a ⊓ box b

/-- Every regular slanted `τ_{◇,■}`-algebra is monotone. -/
theorem IsRegularDiaBox.toIsMonotoneDiaBox {A : Type u} [Lattice A]
    {dia box : A → CanonicalExtension A} (h : IsRegularDiaBox dia box) :
    IsMonotoneDiaBox dia box where
  toIsSlantedDiaBox := h.toIsSlantedDiaBox
  mono_dia a b hab := by
    have : dia b = dia a ⊔ dia b := by rw [← h.dia_sup, sup_eq_right.mpr hab]
    exact this ▸ le_sup_left
  mono_box a b hab := by
    have : box a = box a ⊓ box b := by rw [← h.box_inf, inf_eq_left.mpr hab]
    exact this ▸ inf_le_right

/-- Normal slanted `τ_{◇,■}`-algebra. -/
structure IsNormalDiaBox {A : Type u} [Lattice A] [BoundedOrder A]
    (dia box : A → CanonicalExtension A) : Prop extends IsRegularDiaBox dia box where
  /-- `dia ⊥ = ⊥`. -/
  dia_bot : dia ⊥ = ⊥
  /-- `box ⊤ = ⊤`. -/
  box_top : box ⊤ = ⊤

/-- Tense slanted `τ_{◇,■}`-algebra: `dia a ≤ toCE b ↔ toCE a ≤ box b`. -/
structure IsTenseDiaBox {A : Type u} [Preorder A]
    (dia box : A → CanonicalExtension A) : Prop extends IsSlantedDiaBox dia box where
  /-- Residuation law between `dia` and `box` on `A`. -/
  adj : ∀ a b : A, dia a ≤ toCE b ↔ toCE a ≤ box b

/-- Every tense slanted `τ_{◇,■}`-algebra is monotone. -/
theorem IsTenseDiaBox.toIsMonotoneDiaBox {A : Type u} [Preorder A]
    {dia box : A → CanonicalExtension A} (h : IsTenseDiaBox dia box) :
    IsMonotoneDiaBox dia box where
  toIsSlantedDiaBox := h.toIsSlantedDiaBox
  mono_dia a₁ a₂ ha := (h.closed_dia a₂).le_isClosed_iff.mpr fun b hb ↦
    (h.adj a₁ b).mpr ((toCE_mono ha).trans ((h.adj a₂ b).mp hb))
  mono_box b₁ b₂ hb := (h.open_box b₁).le_isOpen_iff.mpr fun a ha ↦
    (h.adj a b₂).mp (((h.adj a b₁).mpr ha).trans (toCE_mono hb))

/-- Slanted `τ_{▷,▶}`-algebra: `rtr, btr : A → A^δ` are both o-slanted. -/
structure IsSlantedRTrBTr {A : Type u} [Preorder A]
    (rtr btr : A → CanonicalExtension A) : Prop where
  /-- `rtr` maps `A` into open elements `O(A^δ)`. -/
  open_rtr : ∀ a : A, IsOpen (rtr a)
  /-- `btr` maps `A` into open elements `O(A^δ)`. -/
  open_btr : ∀ a : A, IsOpen (btr a)

/-- Antitone slanted `τ_{▷,▶}`-algebra. -/
structure IsAntitoneRTrBTr {A : Type u} [Preorder A]
    (rtr btr : A → CanonicalExtension A) : Prop extends IsSlantedRTrBTr rtr btr where
  /-- `rtr` is antitone. -/
  anti_rtr : Antitone rtr
  /-- `btr` is antitone. -/
  anti_btr : Antitone btr

/-- Regular slanted `τ_{▷,▶}`-algebra. -/
structure IsRegularRTrBTr {A : Type u} [SemilatticeSup A]
    (rtr btr : A → CanonicalExtension A) : Prop extends IsSlantedRTrBTr rtr btr where
  /-- `rtr (a ⊔ b) = rtr a ⊓ rtr b`. -/
  rtr_sup : ∀ a b : A, rtr (a ⊔ b) = rtr a ⊓ rtr b
  /-- `btr (a ⊔ b) = btr a ⊓ btr b`. -/
  btr_sup : ∀ a b : A, btr (a ⊔ b) = btr a ⊓ btr b

/-- Every regular slanted `τ_{▷,▶}`-algebra is antitone. -/
theorem IsRegularRTrBTr.toIsAntitoneRTrBTr {A : Type u} [SemilatticeSup A]
    {rtr btr : A → CanonicalExtension A} (h : IsRegularRTrBTr rtr btr) :
    IsAntitoneRTrBTr rtr btr where
  toIsSlantedRTrBTr := h.toIsSlantedRTrBTr
  anti_rtr a b hab := by
    have : rtr b = rtr a ⊓ rtr b := by rw [← h.rtr_sup, sup_eq_right.mpr hab]
    exact this ▸ inf_le_left
  anti_btr a b hab := by
    have : btr b = btr a ⊓ btr b := by rw [← h.btr_sup, sup_eq_right.mpr hab]
    exact this ▸ inf_le_left

/-- Normal slanted `τ_{▷,▶}`-algebra. -/
structure IsNormalRTrBTr {A : Type u} [SemilatticeSup A] [OrderBot A]
    (rtr btr : A → CanonicalExtension A) : Prop extends IsRegularRTrBTr rtr btr where
  /-- `rtr ⊥ = ⊤`. -/
  rtr_bot : rtr ⊥ = ⊤
  /-- `btr ⊥ = ⊤`. -/
  btr_bot : btr ⊥ = ⊤

/-- Tense slanted `τ_{▷,▶}`-algebra: `toCE a ≤ rtr b ↔ toCE b ≤ btr a`. -/
structure IsTenseRTrBTr {A : Type u} [Preorder A]
    (rtr btr : A → CanonicalExtension A) : Prop extends IsSlantedRTrBTr rtr btr where
  /-- Contravariant right adjunction on `A`. -/
  adj : ∀ a b : A, toCE a ≤ rtr b ↔ toCE b ≤ btr a

/-- Every tense slanted `τ_{▷,▶}`-algebra is antitone. -/
theorem IsTenseRTrBTr.toIsAntitoneRTrBTr {A : Type u} [Preorder A]
    {rtr btr : A → CanonicalExtension A} (h : IsTenseRTrBTr rtr btr) :
    IsAntitoneRTrBTr rtr btr where
  toIsSlantedRTrBTr := h.toIsSlantedRTrBTr
  anti_rtr b₁ b₂ hb := (h.open_rtr b₂).le_isOpen_iff.mpr fun a ha ↦
    (h.adj a b₁).mpr ((toCE_mono hb).trans ((h.adj a b₂).mp ha))
  anti_btr a₁ a₂ ha := (h.open_btr a₂).le_isOpen_iff.mpr fun b hb ↦
    (h.adj a₁ b).mp ((toCE_mono ha).trans ((h.adj a₂ b).mpr hb))

/-- Slanted `τ_{◁,◀}`-algebra: `ltr, bltr : A → A^δ` are both c-slanted. -/
structure IsSlantedLTrBLTr {A : Type u} [Preorder A]
    (ltr bltr : A → CanonicalExtension A) : Prop where
  /-- `ltr` maps `A` into closed elements `K(A^δ)`. -/
  closed_ltr : ∀ a : A, IsClosed (ltr a)
  /-- `bltr` maps `A` into closed elements `K(A^δ)`. -/
  closed_bltr : ∀ a : A, IsClosed (bltr a)

/-- Antitone slanted `τ_{◁,◀}`-algebra. -/
structure IsAntitoneLTrBLTr {A : Type u} [Preorder A]
    (ltr bltr : A → CanonicalExtension A) : Prop extends IsSlantedLTrBLTr ltr bltr where
  /-- `ltr` is antitone. -/
  anti_ltr : Antitone ltr
  /-- `bltr` is antitone. -/
  anti_bltr : Antitone bltr

/-- Regular slanted `τ_{◁,◀}`-algebra. -/
structure IsRegularLTrBLTr {A : Type u} [SemilatticeInf A]
    (ltr bltr : A → CanonicalExtension A) : Prop extends IsSlantedLTrBLTr ltr bltr where
  /-- `ltr (a ⊓ b) = ltr a ⊔ ltr b`. -/
  ltr_inf : ∀ a b : A, ltr (a ⊓ b) = ltr a ⊔ ltr b
  /-- `bltr (a ⊓ b) = bltr a ⊔ bltr b`. -/
  bltr_inf : ∀ a b : A, bltr (a ⊓ b) = bltr a ⊔ bltr b

/-- Every regular slanted `τ_{◁,◀}`-algebra is antitone. -/
theorem IsRegularLTrBLTr.toIsAntitoneLTrBLTr {A : Type u} [SemilatticeInf A]
    {ltr bltr : A → CanonicalExtension A} (h : IsRegularLTrBLTr ltr bltr) :
    IsAntitoneLTrBLTr ltr bltr where
  toIsSlantedLTrBLTr := h.toIsSlantedLTrBLTr
  anti_ltr a b hab := by
    have : ltr a = ltr a ⊔ ltr b := by rw [← h.ltr_inf, inf_eq_left.mpr hab]
    exact this ▸ le_sup_right
  anti_bltr a b hab := by
    have : bltr a = bltr a ⊔ bltr b := by rw [← h.bltr_inf, inf_eq_left.mpr hab]
    exact this ▸ le_sup_right

/-- Normal slanted `τ_{◁,◀}`-algebra. -/
structure IsNormalLTrBLTr {A : Type u} [SemilatticeInf A] [OrderTop A]
    (ltr bltr : A → CanonicalExtension A) : Prop extends IsRegularLTrBLTr ltr bltr where
  /-- `ltr ⊤ = ⊥`. -/
  ltr_top : ltr ⊤ = ⊥
  /-- `bltr ⊤ = ⊥`. -/
  bltr_top : bltr ⊤ = ⊥

/-- Tense slanted `τ_{◁,◀}`-algebra: `ltr a ≤ toCE b ↔ bltr b ≤ toCE a`. -/
structure IsTenseLTrBLTr {A : Type u} [Preorder A]
    (ltr bltr : A → CanonicalExtension A) : Prop extends IsSlantedLTrBLTr ltr bltr where
  /-- Contravariant left adjunction on `A`. -/
  adj : ∀ a b : A, ltr a ≤ toCE b ↔ bltr b ≤ toCE a

/-- Every tense slanted `τ_{◁,◀}`-algebra is antitone. -/
theorem IsTenseLTrBLTr.toIsAntitoneLTrBLTr {A : Type u} [Preorder A]
    {ltr bltr : A → CanonicalExtension A} (h : IsTenseLTrBLTr ltr bltr) :
    IsAntitoneLTrBLTr ltr bltr where
  toIsSlantedLTrBLTr := h.toIsSlantedLTrBLTr
  anti_ltr a₁ a₂ ha := (h.closed_ltr a₁).le_isClosed_iff.mpr fun b hb ↦
    (h.adj a₂ b).mpr (((h.adj a₁ b).mp hb).trans (toCE_mono ha))
  anti_bltr b₁ b₂ hb := (h.closed_bltr b₁).le_isClosed_iff.mpr fun a ha ↦
    (h.adj a b₂).mp (((h.adj a b₁).mpr ha).trans (toCE_mono hb))

end SlantedDefinitions

/-! ### Definition 2.6, Lemma 2.5, and Corollary 2.6: `σ`/`π` Extensions and Adjunctions -/

section SlantedExtensions

variable {A : Type u}

section MonotoneExtensions

variable [Preorder A]

/-- Closed-element `σ`-extension of a c-slanted map `dia : A → A^δ`:
`◇^σ k := ⋀ {dia a | a : A, k ≤ a}`. -/
def slantedDiaSigmaClosed (dia : A → CanonicalExtension A) (k : CanonicalExtension A) :
    CanonicalExtension A :=
  ⨅ (a : A) (_ : k ≤ toCE a), dia a

/-- Canonical `σ`-extension `◇^σ u := ⋁ {◇^σ k | k ∈ K(A^δ), k ≤ u}`. -/
def slantedDiaSigma (dia : A → CanonicalExtension A) (u : CanonicalExtension A) :
    CanonicalExtension A :=
  ⨆ (k : CanonicalExtension A) (_ : IsClosed k ∧ k ≤ u), slantedDiaSigmaClosed dia k

/-- Open-element `π`-extension of an o-slanted map `box : A → A^δ`:
`■^π o := ⋁ {box a | a : A, a ≤ o}`. -/
def slantedBoxPiOpen (box : A → CanonicalExtension A) (o : CanonicalExtension A) :
    CanonicalExtension A :=
  ⨆ (a : A) (_ : toCE a ≤ o), box a

/-- Canonical `π`-extension `■^π u := ⋀ {■^π o | o ∈ O(A^δ), u ≤ o}`. -/
def slantedBoxPi (box : A → CanonicalExtension A) (u : CanonicalExtension A) :
    CanonicalExtension A :=
  ⨅ (o : CanonicalExtension A) (_ : IsOpen o ∧ u ≤ o), slantedBoxPiOpen box o

/-- Closed-element `π`-extension of an o-slanted map `op : A → A^δ` (`▷^π k` / `▶^π k`). -/
def slantedRTrPiClosed (op : A → CanonicalExtension A) (k : CanonicalExtension A) :
    CanonicalExtension A :=
  ⨆ (a : A) (_ : k ≤ toCE a), op a

/-- Canonical `π`-extension `op^π u := ⋀ {op^π k | k ∈ K(A^δ), k ≤ u}` (`▷^π` / `▶^π`). -/
def slantedRTrPi (op : A → CanonicalExtension A) (u : CanonicalExtension A) :
    CanonicalExtension A :=
  ⨅ (k : CanonicalExtension A) (_ : IsClosed k ∧ k ≤ u), slantedRTrPiClosed op k

/-- Open-element `σ`-extension of a c-slanted map `op : A → A^δ` (`◁^σ o` / `◀^σ o`). -/
def slantedLTrSigmaOpen (op : A → CanonicalExtension A) (o : CanonicalExtension A) :
    CanonicalExtension A :=
  ⨅ (a : A) (_ : toCE a ≤ o), op a

/-- Canonical `σ`-extension `op^σ u := ⋁ {op^σ o | o ∈ O(A^δ), u ≤ o}` (`◁^σ` / `◀^σ`). -/
def slantedLTrSigma (op : A → CanonicalExtension A) (u : CanonicalExtension A) :
    CanonicalExtension A :=
  ⨆ (o : CanonicalExtension A) (_ : IsOpen o ∧ u ≤ o), slantedLTrSigmaOpen op o

theorem slantedDiaSigmaClosed_def (dia : A → CanonicalExtension A) (k : CanonicalExtension A) :
    slantedDiaSigmaClosed dia k = ⨅ (a : A) (_ : k ≤ toCE a), dia a := rfl

theorem slantedDiaSigma_def (dia : A → CanonicalExtension A) (u : CanonicalExtension A) :
    slantedDiaSigma dia u =
      ⨆ (k : CanonicalExtension A) (_ : IsClosed k ∧ k ≤ u), slantedDiaSigmaClosed dia k := rfl

theorem slantedBoxPiOpen_def (box : A → CanonicalExtension A) (o : CanonicalExtension A) :
    slantedBoxPiOpen box o = ⨆ (a : A) (_ : toCE a ≤ o), box a := rfl

theorem slantedBoxPi_def (box : A → CanonicalExtension A) (u : CanonicalExtension A) :
    slantedBoxPi box u =
      ⨅ (o : CanonicalExtension A) (_ : IsOpen o ∧ u ≤ o), slantedBoxPiOpen box o := rfl

theorem slantedRTrPiClosed_def (op : A → CanonicalExtension A) (k : CanonicalExtension A) :
    slantedRTrPiClosed op k = ⨆ (a : A) (_ : k ≤ toCE a), op a := rfl

theorem slantedRTrPi_def (op : A → CanonicalExtension A) (u : CanonicalExtension A) :
    slantedRTrPi op u =
      ⨅ (k : CanonicalExtension A) (_ : IsClosed k ∧ k ≤ u), slantedRTrPiClosed op k := rfl

theorem slantedLTrSigmaOpen_def (op : A → CanonicalExtension A) (o : CanonicalExtension A) :
    slantedLTrSigmaOpen op o = ⨅ (a : A) (_ : toCE a ≤ o), op a := rfl

theorem slantedLTrSigma_def (op : A → CanonicalExtension A) (u : CanonicalExtension A) :
    slantedLTrSigma op u =
      ⨆ (o : CanonicalExtension A) (_ : IsOpen o ∧ u ≤ o), slantedLTrSigmaOpen op o := rfl

theorem slantedDiaSigmaClosed_mono (dia : A → CanonicalExtension A) :
    Monotone (slantedDiaSigmaClosed dia) := fun _ _ h ↦
  le_iInf₂ fun a ha ↦ iInf₂_le a (h.trans ha)

theorem slantedDiaSigma_mono (dia : A → CanonicalExtension A) :
    Monotone (slantedDiaSigma dia) := fun _ _ h ↦
  iSup₂_le fun k hk ↦ le_iSup₂_of_le k ⟨hk.1, hk.2.trans h⟩ le_rfl

theorem slantedDiaSigma_of_isClosed (dia : A → CanonicalExtension A)
    {k : CanonicalExtension A} (hk : IsClosed k) :
    slantedDiaSigma dia k = slantedDiaSigmaClosed dia k :=
  le_antisymm (iSup₂_le fun _ hk' ↦ slantedDiaSigmaClosed_mono dia hk'.2)
    (le_iSup₂_of_le k ⟨hk, le_rfl⟩ le_rfl)

@[simp]
theorem slantedDiaSigma_toCE {dia : A → CanonicalExtension A} (hmono : Monotone dia) (a : A) :
    slantedDiaSigma dia (toCE a) = dia a := by
  rw [slantedDiaSigma_of_isClosed dia (isClosed_toCE a), slantedDiaSigmaClosed]
  exact le_antisymm (iInf_le_of_le a (iInf_le_of_le le_rfl le_rfl))
    (le_iInf₂ fun b hb ↦ hmono (toCE_le_toCE_iff.mp hb))

theorem slantedBoxPiOpen_mono (box : A → CanonicalExtension A) :
    Monotone (slantedBoxPiOpen box) := fun _ _ h ↦
  iSup₂_le fun a ha ↦ le_iSup₂_of_le a (ha.trans h) le_rfl

theorem slantedBoxPi_mono (box : A → CanonicalExtension A) :
    Monotone (slantedBoxPi box) := fun _ _ h ↦
  le_iInf₂ fun o ho ↦ iInf₂_le o ⟨ho.1, h.trans ho.2⟩

theorem slantedBoxPi_of_isOpen (box : A → CanonicalExtension A)
    {o : CanonicalExtension A} (ho : IsOpen o) :
    slantedBoxPi box o = slantedBoxPiOpen box o :=
  le_antisymm (iInf₂_le o ⟨ho, le_rfl⟩)
    (le_iInf₂ fun _ ho' ↦ slantedBoxPiOpen_mono box ho'.2)

@[simp]
theorem slantedBoxPi_toCE {box : A → CanonicalExtension A} (hmono : Monotone box) (a : A) :
    slantedBoxPi box (toCE a) = box a := by
  rw [slantedBoxPi_of_isOpen box (isOpen_toCE a), slantedBoxPiOpen]
  exact le_antisymm (iSup₂_le fun b hb ↦ hmono (toCE_le_toCE_iff.mp hb))
    (le_iSup₂_of_le a le_rfl le_rfl)

theorem slantedRTrPiClosed_anti (op : A → CanonicalExtension A) :
    Antitone (slantedRTrPiClosed op) := fun _ _ h ↦
  iSup₂_le fun a ha ↦ le_iSup₂_of_le a (h.trans ha) le_rfl

theorem slantedRTrPi_anti (op : A → CanonicalExtension A) :
    Antitone (slantedRTrPi op) := fun _ _ h ↦
  le_iInf₂ fun k hk ↦ iInf₂_le k ⟨hk.1, hk.2.trans h⟩

theorem slantedRTrPi_of_isClosed (op : A → CanonicalExtension A)
    {k : CanonicalExtension A} (hk : IsClosed k) :
    slantedRTrPi op k = slantedRTrPiClosed op k :=
  le_antisymm (iInf₂_le k ⟨hk, le_rfl⟩)
    (le_iInf₂ fun _ hk' ↦ slantedRTrPiClosed_anti op hk'.2)

@[simp]
theorem slantedRTrPi_toCE {op : A → CanonicalExtension A} (hanti : Antitone op) (a : A) :
    slantedRTrPi op (toCE a) = op a := by
  rw [slantedRTrPi_of_isClosed op (isClosed_toCE a), slantedRTrPiClosed]
  exact le_antisymm (iSup₂_le fun b hb ↦ hanti (toCE_le_toCE_iff.mp hb))
    (le_iSup₂_of_le a le_rfl le_rfl)

theorem slantedLTrSigmaOpen_anti (op : A → CanonicalExtension A) :
    Antitone (slantedLTrSigmaOpen op) := fun _ _ h ↦
  le_iInf₂ fun a ha ↦ iInf₂_le a (ha.trans h)

theorem slantedLTrSigma_anti (op : A → CanonicalExtension A) :
    Antitone (slantedLTrSigma op) := fun _ _ h ↦
  iSup₂_le fun o ho ↦ le_iSup₂_of_le o ⟨ho.1, h.trans ho.2⟩ le_rfl

theorem slantedLTrSigma_of_isOpen (op : A → CanonicalExtension A)
    {o : CanonicalExtension A} (ho : IsOpen o) :
    slantedLTrSigma op o = slantedLTrSigmaOpen op o :=
  le_antisymm (iSup₂_le fun _ ho' ↦ slantedLTrSigmaOpen_anti op ho'.2)
    (le_iSup₂_of_le o ⟨ho, le_rfl⟩ le_rfl)

@[simp]
theorem slantedLTrSigma_toCE {op : A → CanonicalExtension A} (hanti : Antitone op) (a : A) :
    slantedLTrSigma op (toCE a) = op a := by
  rw [slantedLTrSigma_of_isOpen op (isOpen_toCE a), slantedLTrSigmaOpen]
  exact le_antisymm (iInf_le_of_le a (iInf_le_of_le le_rfl le_rfl))
    (le_iInf₂ fun b hb ↦ hanti (toCE_le_toCE_iff.mp hb))

end MonotoneExtensions

section ClosedOpenPreservation

variable [SemilatticeInf A] [OrderTop A] in
theorem isClosed_slantedDiaSigmaClosed {dia : A → CanonicalExtension A}
    (hcl : ∀ a : A, IsClosed (dia a)) (k : CanonicalExtension A) :
    IsClosed (slantedDiaSigmaClosed dia k) := by
  have heq : slantedDiaSigmaClosed dia k = sInf {x | ∃ a : A, k ≤ toCE a ∧ x = dia a} :=
    le_antisymm (le_sInf fun _ ⟨a, ha, hx⟩ ↦ hx ▸ iInf₂_le a ha)
      (le_iInf₂ fun a ha ↦ sInf_le ⟨a, ha, rfl⟩)
  rw [heq]
  exact isClosed_sInf fun _ ⟨a, _, hx⟩ ↦ hx ▸ hcl a

variable [SemilatticeSup A] [OrderBot A] in
theorem isOpen_slantedBoxPiOpen {box : A → CanonicalExtension A}
    (hop : ∀ a : A, IsOpen (box a)) (o : CanonicalExtension A) :
    IsOpen (slantedBoxPiOpen box o) := by
  have heq : slantedBoxPiOpen box o = sSup {x | ∃ a : A, toCE a ≤ o ∧ x = box a} :=
    le_antisymm (iSup₂_le fun a ha ↦ le_sSup ⟨a, ha, rfl⟩)
      (sSup_le fun _ ⟨a, ha, hx⟩ ↦ hx ▸ le_iSup₂_of_le a ha le_rfl)
  rw [heq]
  exact isOpen_sSup fun _ ⟨a, _, hx⟩ ↦ hx ▸ hop a

variable [SemilatticeSup A] [OrderBot A] in
theorem isOpen_slantedRTrPiClosed {op : A → CanonicalExtension A}
    (hop : ∀ a : A, IsOpen (op a)) (k : CanonicalExtension A) :
    IsOpen (slantedRTrPiClosed op k) := by
  have heq : slantedRTrPiClosed op k = sSup {x | ∃ a : A, k ≤ toCE a ∧ x = op a} :=
    le_antisymm (iSup₂_le fun a ha ↦ le_sSup ⟨a, ha, rfl⟩)
      (sSup_le fun _ ⟨a, ha, hx⟩ ↦ hx ▸ le_iSup₂_of_le a ha le_rfl)
  rw [heq]
  exact isOpen_sSup fun _ ⟨a, _, hx⟩ ↦ hx ▸ hop a

variable [SemilatticeInf A] [OrderTop A] in
theorem isClosed_slantedLTrSigmaOpen {op : A → CanonicalExtension A}
    (hcl : ∀ a : A, IsClosed (op a)) (o : CanonicalExtension A) :
    IsClosed (slantedLTrSigmaOpen op o) := by
  have heq : slantedLTrSigmaOpen op o = sInf {x | ∃ a : A, toCE a ≤ o ∧ x = op a} :=
    le_antisymm (le_sInf fun _ ⟨a, ha, hx⟩ ↦ hx ▸ iInf₂_le a ha)
      (le_iInf₂ fun a ha ↦ sInf_le ⟨a, ha, rfl⟩)
  rw [heq]
  exact isClosed_sInf fun _ ⟨a, _, hx⟩ ↦ hx ▸ hcl a

end ClosedOpenPreservation

section CompactnessReductions

variable [Lattice A] [BoundedOrder A]

theorem slantedDiaSigmaClosed_le_isOpen_iff {dia : A → CanonicalExtension A}
    (hcl : ∀ a : A, IsClosed (dia a)) (hmono : Monotone dia)
    {k o : CanonicalExtension A} (ho : IsOpen o) :
    slantedDiaSigmaClosed dia k ≤ o ↔
      ∃ a b : A, k ≤ toCE a ∧ toCE b ≤ o ∧ dia a ≤ toCE b := by
  refine ⟨fun h ↦ ?_, fun ⟨a, b, hka, hbo, hab⟩ ↦ (iInf₂_le a hka).trans (hab.trans hbo)⟩
  let D : Set A := {c : A | ∃ a : A, k ≤ toCE a ∧ dia a ≤ toCE c}
  have hDne : D.Nonempty := ⟨⊤, ⊤, by simp, by simp⟩
  have hDdir : DirectedOn (· ≥ ·) D := by
    rintro _ ⟨a₁, ha₁, hc₁⟩ _ ⟨a₂, ha₂, hc₂⟩
    refine ⟨_ ⊓ _, ⟨a₁ ⊓ a₂, ?_, ?_⟩, inf_le_left, inf_le_right⟩
    · rw [toCE_inf]; exact le_inf ha₁ ha₂
    · rw [toCE_inf]; exact le_inf ((hmono inf_le_left).trans hc₁) ((hmono inf_le_right).trans hc₂)
  have heq : slantedDiaSigmaClosed dia k = ⨅ c ∈ D, toCE c := by
    refine le_antisymm (le_iInf₂ fun c ⟨a, hka, hac⟩ ↦ (iInf₂_le a hka).trans hac)
      (le_iInf₂ fun a hka ↦ ?_)
    have hcl_eq : closure (dia a) = dia a :=
      le_antisymm ((hcl a).closure_le_iff.mpr le_rfl) (le_closure (dia a))
    rw [← hcl_eq, closure_eq_iInf_toCE]
    exact le_iInf₂ fun c hc ↦ iInf₂_le c ⟨a, hka, hc⟩
  rw [heq] at h
  obtain ⟨b, ⟨a, hka, hab⟩, hbo⟩ := (ho.iInf_le_of_directed hDne hDdir).mp h
  exact ⟨a, b, hka, hbo, hab⟩

theorem isClosed_le_slantedBoxPiOpen_iff {box : A → CanonicalExtension A}
    (hop : ∀ a : A, IsOpen (box a)) (hmono : Monotone box)
    {k o : CanonicalExtension A} (hk : IsClosed k) :
    k ≤ slantedBoxPiOpen box o ↔
      ∃ a b : A, k ≤ toCE a ∧ toCE b ≤ o ∧ toCE a ≤ box b := by
  refine ⟨fun h ↦ ?_,
    fun ⟨a, b, hka, hbo, hab⟩ ↦ (hka.trans hab).trans (le_iSup₂_of_le b hbo le_rfl)⟩
  let U : Set A := {c : A | ∃ b : A, toCE b ≤ o ∧ toCE c ≤ box b}
  have hUne : U.Nonempty := ⟨⊥, ⊥, by simp, by simp⟩
  have hUdir : DirectedOn (· ≤ ·) U := by
    rintro _ ⟨b₁, hb₁, hc₁⟩ _ ⟨b₂, hb₂, hc₂⟩
    refine ⟨_ ⊔ _, ⟨b₁ ⊔ b₂, ?_, ?_⟩, le_sup_left, le_sup_right⟩
    · rw [toCE_sup]; exact sup_le hb₁ hb₂
    · rw [toCE_sup]; exact sup_le (hc₁.trans (hmono le_sup_left)) (hc₂.trans (hmono le_sup_right))
  have heq : slantedBoxPiOpen box o = ⨆ c ∈ U, toCE c := by
    refine le_antisymm (iSup₂_le fun b hbo ↦ ?_)
      (iSup₂_le fun c ⟨b, hbo, hcb⟩ ↦ hcb.trans (le_iSup₂_of_le b hbo le_rfl))
    have hop_eq : interior (box b) = box b :=
      le_antisymm (interior_le (box b)) ((hop b).le_interior_iff.mpr le_rfl)
    rw [← hop_eq, interior_eq_iSup_toCE]
    exact iSup₂_le fun c hc ↦ le_iSup_of_le c (le_iSup_of_le ⟨b, hbo, hc⟩ le_rfl)
  rw [heq] at h
  obtain ⟨a, ⟨b, hbo, hab⟩, hka⟩ := (hk.le_iSup_of_directed hUne hUdir).mp h
  exact ⟨a, b, hka, hbo, hab⟩

theorem isClosed_le_slantedRTrPiClosed_iff {op : A → CanonicalExtension A}
    (hop : ∀ a : A, IsOpen (op a)) (hanti : Antitone op)
    {h k : CanonicalExtension A} (hh : IsClosed h) :
    h ≤ slantedRTrPiClosed op k ↔
      ∃ a b : A, h ≤ toCE a ∧ k ≤ toCE b ∧ toCE a ≤ op b := by
  refine ⟨fun hle ↦ ?_,
    fun ⟨a, b, hha, hkb, hab⟩ ↦ (hha.trans hab).trans (le_iSup₂_of_le b hkb le_rfl)⟩
  let U : Set A := {c : A | ∃ b : A, k ≤ toCE b ∧ toCE c ≤ op b}
  have hUne : U.Nonempty := ⟨⊥, ⊤, by simp, by simp⟩
  have hUdir : DirectedOn (· ≤ ·) U := by
    rintro _ ⟨b₁, hb₁, hc₁⟩ _ ⟨b₂, hb₂, hc₂⟩
    refine ⟨_ ⊔ _, ⟨b₁ ⊓ b₂, ?_, ?_⟩, le_sup_left, le_sup_right⟩
    · rw [toCE_inf]; exact le_inf hb₁ hb₂
    · rw [toCE_sup]; exact sup_le (hc₁.trans (hanti inf_le_left)) (hc₂.trans (hanti inf_le_right))
  have heq : slantedRTrPiClosed op k = ⨆ c ∈ U, toCE c := by
    refine le_antisymm (iSup₂_le fun b hkb ↦ ?_)
      (iSup₂_le fun c ⟨b, hkb, hcb⟩ ↦ hcb.trans (le_iSup₂_of_le b hkb le_rfl))
    have hop_eq : interior (op b) = op b :=
      le_antisymm (interior_le (op b)) ((hop b).le_interior_iff.mpr le_rfl)
    rw [← hop_eq, interior_eq_iSup_toCE]
    exact iSup₂_le fun c hc ↦ le_iSup_of_le c (le_iSup_of_le ⟨b, hkb, hc⟩ le_rfl)
  rw [heq] at hle
  obtain ⟨a, ⟨b, hkb, hab⟩, hha⟩ := (hh.le_iSup_of_directed hUne hUdir).mp hle
  exact ⟨a, b, hha, hkb, hab⟩

theorem slantedLTrSigmaOpen_le_isOpen_iff {op : A → CanonicalExtension A}
    (hcl : ∀ a : A, IsClosed (op a)) (hanti : Antitone op)
    {o p : CanonicalExtension A} (hp : IsOpen p) :
    slantedLTrSigmaOpen op o ≤ p ↔
      ∃ a b : A, toCE a ≤ o ∧ toCE b ≤ p ∧ op a ≤ toCE b := by
  refine ⟨fun hle ↦ ?_,
    fun ⟨a, b, hao, hbp, hab⟩ ↦ (iInf₂_le a hao).trans (hab.trans hbp)⟩
  let D : Set A := {c : A | ∃ a : A, toCE a ≤ o ∧ op a ≤ toCE c}
  have hDne : D.Nonempty := ⟨⊤, ⊥, by simp, by simp⟩
  have hDdir : DirectedOn (· ≥ ·) D := by
    rintro _ ⟨a₁, ha₁, hc₁⟩ _ ⟨a₂, ha₂, hc₂⟩
    refine ⟨_ ⊓ _, ⟨a₁ ⊔ a₂, ?_, ?_⟩, inf_le_left, inf_le_right⟩
    · rw [toCE_sup]; exact sup_le ha₁ ha₂
    · rw [toCE_inf]; exact le_inf ((hanti le_sup_left).trans hc₁) ((hanti le_sup_right).trans hc₂)
  have heq : slantedLTrSigmaOpen op o = ⨅ c ∈ D, toCE c := by
    refine le_antisymm (le_iInf₂ fun c ⟨a, hao, hac⟩ ↦ (iInf₂_le a hao).trans hac)
      (le_iInf₂ fun a hao ↦ ?_)
    have hcl_eq : closure (op a) = op a :=
      le_antisymm ((hcl a).closure_le_iff.mpr le_rfl) (le_closure (op a))
    rw [← hcl_eq, closure_eq_iInf_toCE]
    exact le_iInf₂ fun c hc ↦ iInf₂_le c ⟨a, hao, hc⟩
  rw [heq] at hle
  obtain ⟨b, ⟨a, hao, hab⟩, hbp⟩ := (hp.iInf_le_of_directed hDne hDdir).mp hle
  exact ⟨a, b, hao, hbp, hab⟩

/-- Lemma 2.5(1) (`lemma:tense and lifted adjunction`): lifted adjunction `◇^σ ⊣ ■^π`. -/
theorem lemma_2_5_1 {dia box : A → CanonicalExtension A} (ht : IsTenseDiaBox dia box)
    (u v : CanonicalExtension A) :
    slantedDiaSigma dia u ≤ v ↔ u ≤ slantedBoxPi box v := by
  have hm := ht.toIsMonotoneDiaBox
  have hko : ∀ {k o : CanonicalExtension A}, IsClosed k → IsOpen o →
      (slantedDiaSigmaClosed dia k ≤ o ↔ k ≤ slantedBoxPiOpen box o) := by
    intro k o hk ho
    rw [slantedDiaSigmaClosed_le_isOpen_iff ht.closed_dia hm.mono_dia ho,
      isClosed_le_slantedBoxPiOpen_iff ht.open_box hm.mono_box hk]
    exact ⟨fun ⟨a, b, hka, hbo, hab⟩ ↦ ⟨a, b, hka, hbo, (ht.adj a b).mp hab⟩,
      fun ⟨a, b, hka, hbo, hab⟩ ↦ ⟨a, b, hka, hbo, (ht.adj a b).mpr hab⟩⟩
  refine ⟨fun huv ↦ le_iInf₂ fun o ⟨ho, hvo⟩ ↦ le_iff_forall_isClosed_le.mpr fun k hk hku ↦
      (hko hk ho).mp ((slantedDiaSigma_of_isClosed dia hk).symm ▸
        ((slantedDiaSigma_mono dia hku).trans (huv.trans hvo))),
    fun huv ↦ iSup₂_le fun k ⟨hk, hku⟩ ↦ le_iff_forall_le_isOpen.mpr fun o ho hvo ↦
      (hko hk ho).mpr (hku.trans (huv.trans (iInf₂_le o ⟨ho, hvo⟩)))⟩

/-- Lemma 2.5(2): lifted contravariant right adjunction `u ≤ ▷^π v ↔ v ≤ ▶^π u`. -/
theorem lemma_2_5_2 {rtr btr : A → CanonicalExtension A} (ht : IsTenseRTrBTr rtr btr)
    (u v : CanonicalExtension A) :
    u ≤ slantedRTrPi rtr v ↔ v ≤ slantedRTrPi btr u := by
  suffices gen : ∀ {r₁ r₂ : A → CanonicalExtension A}, IsTenseRTrBTr r₁ r₂ →
      ∀ x y : CanonicalExtension A, x ≤ slantedRTrPi r₁ y → y ≤ slantedRTrPi r₂ x from
    ⟨gen ht u v, gen ⟨⟨ht.open_btr, ht.open_rtr⟩, fun a b ↦ (ht.adj b a).symm⟩ v u⟩
  intro r₁ r₂ hr x y hxy
  have har := hr.toIsAntitoneRTrBTr
  refine le_iInf₂ fun k₁ ⟨hk₁, hkx⟩ ↦ le_iff_forall_isClosed_le.mpr fun k₂ hk₂ hky ↦ ?_
  have h12 : k₁ ≤ slantedRTrPiClosed r₁ k₂ :=
    hkx.trans (hxy.trans (iInf₂_le k₂ ⟨hk₂, hky⟩))
  obtain ⟨a, b, h1a, h2b, hab⟩ :=
    (isClosed_le_slantedRTrPiClosed_iff hr.open_rtr har.anti_rtr hk₁).mp h12
  exact (isClosed_le_slantedRTrPiClosed_iff hr.open_btr har.anti_btr hk₂).mpr
    ⟨b, a, h2b, h1a, (hr.adj a b).mp hab⟩

/-- Lemma 2.5(3): lifted contravariant left adjunction `◁^σ u ≤ v ↔ ◀^σ v ≤ u`. -/
theorem lemma_2_5_3 {ltr bltr : A → CanonicalExtension A} (ht : IsTenseLTrBLTr ltr bltr)
    (u v : CanonicalExtension A) :
    slantedLTrSigma ltr u ≤ v ↔ slantedLTrSigma bltr v ≤ u := by
  suffices gen : ∀ {l₁ l₂ : A → CanonicalExtension A}, IsTenseLTrBLTr l₁ l₂ →
      ∀ x y : CanonicalExtension A, slantedLTrSigma l₁ x ≤ y → slantedLTrSigma l₂ y ≤ x from
    ⟨gen ht u v, gen ⟨⟨ht.closed_bltr, ht.closed_ltr⟩, fun a b ↦ (ht.adj b a).symm⟩ v u⟩
  intro l₁ l₂ hl x y hxy
  have hal := hl.toIsAntitoneLTrBLTr
  refine iSup₂_le fun o₂ ⟨ho₂, hyo⟩ ↦ le_iff_forall_le_isOpen.mpr fun o₁ ho₁ hxo ↦ ?_
  have h12 : slantedLTrSigmaOpen l₁ o₁ ≤ o₂ :=
    (slantedLTrSigma_of_isOpen l₁ ho₁).symm.trans_le
      ((slantedLTrSigma_anti l₁ hxo).trans (hxy.trans hyo))
  obtain ⟨a, b, ha1, hb2, hab⟩ :=
    (slantedLTrSigmaOpen_le_isOpen_iff hl.closed_ltr hal.anti_ltr ho₂).mp h12
  exact (slantedLTrSigmaOpen_le_isOpen_iff hl.closed_bltr hal.anti_bltr ho₁).mpr
    ⟨b, a, hb2, ha1, (hl.adj a b).mp hab⟩

/-- Corollary 2.6 (`cor:tense implies normal`) for `τ_{◇,■}`: every tense bounded-lattice
slanted `τ_{◇,■}`-algebra is normal. -/
theorem cor_2_6_diabox {dia box : A → CanonicalExtension A} (ht : IsTenseDiaBox dia box) :
    IsNormalDiaBox dia box where
  toIsSlantedDiaBox := ht.toIsSlantedDiaBox
  dia_sup a b := by
    refine le_antisymm (((ht.closed_dia a).sup (ht.closed_dia b)).le_isClosed_iff.mpr
      fun c hc ↦ ?_) ((ht.closed_dia (a ⊔ b)).le_isClosed_iff.mpr fun c hc ↦ ?_)
    · rw [sup_le_iff] at hc
      rw [ht.adj, toCE_sup, sup_le_iff]
      exact ⟨(ht.adj a c).mp hc.1, (ht.adj b c).mp hc.2⟩
    · rw [sup_le_iff]
      rw [ht.adj, toCE_sup, sup_le_iff] at hc
      exact ⟨(ht.adj a c).mpr hc.1, (ht.adj b c).mpr hc.2⟩
  box_inf a b := by
    refine le_antisymm ((ht.open_box (a ⊓ b)).le_isOpen_iff.mpr fun c hc ↦ ?_)
      (((ht.open_box a).inf (ht.open_box b)).le_isOpen_iff.mpr fun c hc ↦ ?_)
    · rw [le_inf_iff]
      have h := (ht.adj c (a ⊓ b)).mpr hc
      rw [toCE_inf, le_inf_iff] at h
      exact ⟨(ht.adj c a).mp h.1, (ht.adj c b).mp h.2⟩
    · rw [le_inf_iff] at hc
      refine (ht.adj c (a ⊓ b)).mp ?_
      rw [toCE_inf, le_inf_iff]
      exact ⟨(ht.adj c a).mpr hc.1, (ht.adj c b).mpr hc.2⟩
  dia_bot := le_antisymm (toCE_bot (A := A) ▸ (ht.adj ⊥ ⊥).mpr (by rw [toCE_bot]; exact bot_le))
    bot_le
  box_top := le_antisymm le_top
    (toCE_top (A := A) ▸ (ht.adj ⊤ ⊤).mp (by rw [toCE_top]; exact le_top))

/-- Corollary 2.6 for `τ_{▷,▶}`: every tense bounded-lattice slanted `τ_{▷,▶}`-algebra is
normal. -/
theorem cor_2_6_rtrbtr {rtr btr : A → CanonicalExtension A} (ht : IsTenseRTrBTr rtr btr) :
    IsNormalRTrBTr rtr btr where
  toIsSlantedRTrBTr := ht.toIsSlantedRTrBTr
  rtr_sup a b := by
    refine le_antisymm ((ht.open_rtr (a ⊔ b)).le_isOpen_iff.mpr fun c hc ↦ ?_)
      (((ht.open_rtr a).inf (ht.open_rtr b)).le_isOpen_iff.mpr fun c hc ↦ ?_)
    · rw [le_inf_iff]
      have h := (ht.adj c (a ⊔ b)).mp hc
      rw [toCE_sup, sup_le_iff] at h
      exact ⟨(ht.adj c a).mpr h.1, (ht.adj c b).mpr h.2⟩
    · rw [le_inf_iff] at hc
      refine (ht.adj c (a ⊔ b)).mpr ?_
      rw [toCE_sup, sup_le_iff]
      exact ⟨(ht.adj c a).mp hc.1, (ht.adj c b).mp hc.2⟩
  btr_sup a b := by
    refine le_antisymm ((ht.open_btr (a ⊔ b)).le_isOpen_iff.mpr fun c hc ↦ ?_)
      (((ht.open_btr a).inf (ht.open_btr b)).le_isOpen_iff.mpr fun c hc ↦ ?_)
    · rw [le_inf_iff]
      have h := (ht.adj (a ⊔ b) c).mpr hc
      rw [toCE_sup, sup_le_iff] at h
      exact ⟨(ht.adj a c).mp h.1, (ht.adj b c).mp h.2⟩
    · rw [le_inf_iff] at hc
      refine (ht.adj (a ⊔ b) c).mp ?_
      rw [toCE_sup, sup_le_iff]
      exact ⟨(ht.adj a c).mpr hc.1, (ht.adj b c).mpr hc.2⟩
  rtr_bot := le_antisymm le_top
    (toCE_top (A := A) ▸ (ht.adj ⊤ ⊥).mpr (by rw [toCE_bot]; exact bot_le))
  btr_bot := le_antisymm le_top
    (toCE_top (A := A) ▸ (ht.adj ⊥ ⊤).mp (by rw [toCE_bot]; exact bot_le))

/-- Corollary 2.6 for `τ_{◁,◀}`: every tense bounded-lattice slanted `τ_{◁,◀}`-algebra is
normal. -/
theorem cor_2_6_ltrbltr {ltr bltr : A → CanonicalExtension A} (ht : IsTenseLTrBLTr ltr bltr) :
    IsNormalLTrBLTr ltr bltr where
  toIsSlantedLTrBLTr := ht.toIsSlantedLTrBLTr
  ltr_inf a b := by
    refine le_antisymm (((ht.closed_ltr a).sup (ht.closed_ltr b)).le_isClosed_iff.mpr
      fun c hc ↦ ?_) ((ht.closed_ltr (a ⊓ b)).le_isClosed_iff.mpr fun c hc ↦ ?_)
    · rw [sup_le_iff] at hc
      refine (ht.adj (a ⊓ b) c).mpr ?_
      rw [toCE_inf, le_inf_iff]
      exact ⟨(ht.adj a c).mp hc.1, (ht.adj b c).mp hc.2⟩
    · rw [sup_le_iff]
      have h := (ht.adj (a ⊓ b) c).mp hc
      rw [toCE_inf, le_inf_iff] at h
      exact ⟨(ht.adj a c).mpr h.1, (ht.adj b c).mpr h.2⟩
  bltr_inf a b := by
    refine le_antisymm (((ht.closed_bltr a).sup (ht.closed_bltr b)).le_isClosed_iff.mpr
      fun c hc ↦ ?_) ((ht.closed_bltr (a ⊓ b)).le_isClosed_iff.mpr fun c hc ↦ ?_)
    · rw [sup_le_iff] at hc
      refine (ht.adj c (a ⊓ b)).mp ?_
      rw [toCE_inf, le_inf_iff]
      exact ⟨(ht.adj c a).mpr hc.1, (ht.adj c b).mpr hc.2⟩
    · rw [sup_le_iff]
      have h := (ht.adj c (a ⊓ b)).mpr hc
      rw [toCE_inf, le_inf_iff] at h
      exact ⟨(ht.adj c a).mp h.1, (ht.adj c b).mp h.2⟩
  ltr_top := le_antisymm (toCE_bot (A := A) ▸ (ht.adj ⊤ ⊥).mpr (by rw [toCE_top]; exact le_top))
    bot_le
  bltr_top := le_antisymm (toCE_bot (A := A) ▸ (ht.adj ⊥ ⊤).mp (by rw [toCE_top]; exact le_top))
    bot_le

end CompactnessReductions

end SlantedExtensions

/-! ### Definition 2.7: Slanted `L_τ`-Algebras, Satisfaction, and Validity -/

section SlantedSemantics

/-- Polarity and `σ`/`π` lifting mode of a unary slanted modal connective. -/
inductive SlantedPolarity : Type
  | cMono
  | oMono
  | oAnti
  | cAnti
  deriving DecidableEq

/-- Combined algebraic-modal signature `L_τ` extending an algebraic signature `L` with a
type `τ` of unary modal operators. -/
def slantedLanguage (L : Language.{u, v}) (τ : Type w) : Language.{max u w, v} where
  Functions
    | 1 => ULift.{w} (L.Functions 1) ⊕ ULift.{u} τ
    | n => ULift.{w} (L.Functions n)
  Relations _ := PEmpty

/-- Lift a slanted unary operation `op : A → CanonicalExtension A` according to its polarity. -/
def liftSlantedOp {A : Type u} [Preorder A] (mode : SlantedPolarity)
    (op : A → CanonicalExtension A) : CanonicalExtension A → CanonicalExtension A :=
  match mode with
  | .cMono => slantedDiaSigma op
  | .oMono => slantedBoxPi op
  | .oAnti => slantedRTrPi op
  | .cAnti => slantedLTrSigma op

/-- Data of a slanted `L_τ`-algebra on `A` whose `L`-operations extend to `CanonicalExtension A`.
(Separates `Type` data from `Prop` slantedness axioms via `IsSlantedLAlg`.) -/
structure SlantedLAlg (L : Language.{u, v}) (τ : Type w) (A : Type*) [Preorder A] where
  /-- Algebraic `L`-structure on `CanonicalExtension A`. -/
  algExt : L.Structure (CanonicalExtension A)
  /-- Polarity (`cMono`, `oMono`, `oAnti`, `cAnti`) of each modal operator in `τ`. -/
  mode : τ → SlantedPolarity
  /-- Slanted modal operations `A → CanonicalExtension A`. -/
  op : τ → A → CanonicalExtension A

/-- Well-formedness predicate on `SlantedLAlg`: each modal operation is c-slanted or o-slanted
with matching monotonicity/antitonicity. -/
def IsSlantedLAlg {L : Language.{u, v}} {τ : Type w} {A : Type*} [Preorder A]
    (S : SlantedLAlg L τ A) : Prop :=
  ∀ m : τ, match S.mode m with
    | .cMono => (∀ a : A, IsClosed (S.op m a)) ∧ Monotone (S.op m)
    | .oMono => (∀ a : A, IsOpen (S.op m a)) ∧ Monotone (S.op m)
    | .oAnti => (∀ a : A, IsOpen (S.op m a)) ∧ Antitone (S.op m)
    | .cAnti => (∀ a : A, IsClosed (S.op m a)) ∧ Antitone (S.op m)

/-- Induced `L_τ`-structure on `CanonicalExtension A` (denoted `(A, τ^A)^δ` in Def. 2.7). -/
@[instance_reducible]
def slantedStructure {L : Language.{u, v}} {τ : Type w} {A : Type*} [Preorder A]
    (S : SlantedLAlg L τ A) : (slantedLanguage L τ).Structure (CanonicalExtension A) where
  funMap {n} f xs := match n, f with
    | 1, Sum.inl g => @Structure.funMap L _ S.algExt 1 g.down xs
    | 1, Sum.inr m => liftSlantedOp (S.mode m.down) (S.op m.down) (xs 0)
    | 0, g => @Structure.funMap L _ S.algExt 0 g.down xs
    | k + 2, g => @Structure.funMap L _ S.algExt (k + 2) g.down xs
  RelMap r _ := PEmpty.elim r

/-- Definition 2.7 (`def:slanted satisfaction and validity`): satisfaction `(A, v) ⊨ φ ≤ ψ` of an
`L_τ`-inequality in a slanted `L_τ`-algebra under assignment `v : P → A`. -/
def slantedSatisfies {L : Language.{u, v}} {τ : Type w} {A : Type*} [Preorder A]
    {P : Type*} (S : SlantedLAlg L τ A) (v : P → A)
    (φ ψ : (slantedLanguage L τ).Term P) : Prop :=
  @Term.realize (slantedLanguage L τ) _ (slantedStructure S) _ (toCE ∘ v) φ ≤
    @Term.realize (slantedLanguage L τ) _ (slantedStructure S) _ (toCE ∘ v) ψ

/-- Definition 2.7: validity `A ⊨ φ ≤ ψ` (i.e. `A^δ ⊨_A φ ≤ ψ`) for all assignments `v : P → A`.
-/
def slantedValid {L : Language.{u, v}} {τ : Type w} {A : Type*} [Preorder A]
    {P : Type*} (S : SlantedLAlg L τ A)
    (φ ψ : (slantedLanguage L τ).Term P) : Prop :=
  ∀ v : P → A, slantedSatisfies S v φ ψ

@[simp]
theorem slantedSatisfies_iff {L : Language.{u, v}} {τ : Type w} {A : Type*} [Preorder A]
    {P : Type*} (S : SlantedLAlg L τ A) (v : P → A)
    (φ ψ : (slantedLanguage L τ).Term P) :
    slantedSatisfies S v φ ψ ↔
      @Term.realize (slantedLanguage L τ) _ (slantedStructure S) _ (toCE ∘ v) φ ≤
        @Term.realize (slantedLanguage L τ) _ (slantedStructure S) _ (toCE ∘ v) ψ :=
  Iff.rfl

@[simp]
theorem slantedValid_iff {L : Language.{u, v}} {τ : Type w} {A : Type*} [Preorder A]
    {P : Type*} (S : SlantedLAlg L τ A)
    (φ ψ : (slantedLanguage L τ).Term P) :
    slantedValid S φ ψ ↔ ∀ v : P → A, slantedSatisfies S v φ ψ :=
  Iff.rfl

end SlantedSemantics

end Papers.arxiv_2403_03148
