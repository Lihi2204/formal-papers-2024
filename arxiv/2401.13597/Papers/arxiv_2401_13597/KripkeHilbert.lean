module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Eckhardt, David J. Pym,
   "Base-extension Semantics for Modal Logic", arXiv:2401.13597 (v1),
   https://arxiv.org/abs/2401.13597. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13597.ProofSystems

import Mathlib.Order.Zorn
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Kripke Soundness, Canonical Model Completeness, and Finite Countermodel Reduction

Formalization of Kripke soundness for all combinations of the modal axioms in Table 1 (`K`, `T`,
`4`, `5`), local Hilbert consequence, Lindenbaum's lemma and canonical Kripke model completeness
for arbitrary `γ : Set TableAxiom`, finite filtration countermodel reduction for `K`, `KT`, `K4`,
and `S4`, and syntactic consistency and axiom-independence witnesses from Section 3 of
`arXiv:2401.13597v1`.

## Main declarations

- `Papers.arxiv_2401_13597.ModalTheorem.kripkeValidUniv`: universe-polymorphic Kripke soundness
  of `ModalTheorem γ`.
- `Papers.arxiv_2401_13597.ModalDerives`, `Papers.arxiv_2401_13597.ModalConsistent`,
  `Papers.arxiv_2401_13597.IsModalMCS`, `Papers.arxiv_2401_13597.exists_modalMCS_superset`,
  `Papers.arxiv_2401_13597.ModalMCS`, `Papers.arxiv_2401_13597.canonicalRel`,
  `Papers.arxiv_2401_13597.canonicalModel`, `Papers.arxiv_2401_13597.satisfies_canonical_iff`,
  `Papers.arxiv_2401_13597.isGammaFrame_canonicalRel`: local derivability, maximal consistent
  sets, Lindenbaum extension, canonical model construction, and the Canonical Truth Lemma.
- `Papers.arxiv_2401_13597.modalTheorem_iff_kripkeValid`,
  `Papers.arxiv_2401_13597.modalTheorem_toUnimodal_iff_kripkeFormulaValid`: Kripke soundness and
  completeness for every `γ : Set TableAxiom`.
- `Papers.arxiv_2401_13597.exists_fin_countermodel_of_not_kripkeValidUniv`,
  `Papers.arxiv_2401_13597.kripkeValidUniv_iff_kripkeValidZero`,
  `Papers.arxiv_2401_13597.kripkeValidUniv_iff_kripkeValid`: finite filtration countermodel
  reduction and world-universe invariance for `K`, `KT`, `K4`, and `S4`.
- `Papers.arxiv_2401_13597.modalConsistent_empty`,
  `Papers.arxiv_2401_13597.not_modalTheorem_systemK4_axT`,
  `Papers.arxiv_2401_13597.not_modalTheorem_systemS4_axFive`: non-vacuity and modal system
  separation witnesses.

## Source correspondence

Corresponds to `modalPTS.tex` (`arXiv:2401.13597v1`):

- Section 3 (`\label{KripkeComp}`, Theorem 1, lines 399–402): `ModalTheorem.kripkeValidUniv`,
  `ModalDerives`, `ModalConsistent`, `IsModalMCS`, `exists_modalMCS_superset`, `ModalMCS`,
  `canonicalRel`, `canonicalVal`, `canonicalModel`, `satisfies_canonical_iff`,
  `isGammaFrame_canonicalRel`, `modalTheorem_iff_kripkeValid`,
  `modalTheorem_toUnimodal_iff_kripkeFormulaValid`,
  `exists_fin_countermodel_of_not_kripkeValidUniv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_13597

universe u w

/-! ### Kripke soundness, canonical model completeness, and finite countermodel reduction -/

/-- Universe-polymorphic soundness: every `γ`-theorem is valid in all `γ`-Kripke models across
arbitrary world universes `Type v`. -/
theorem ModalTheorem.kripkeValidUniv.{v, u₁} {At : Type u₁} {γ : Set TableAxiom}
    {φ : UnimodalFormula At} (h : ModalTheorem γ φ) : KripkeValidUniv.{v, u₁} γ φ := by
  intro W M hγ
  induction h with
  | ax1 α β => exact fun _ hα _ ↦ hα
  | ax2 α β δ => exact fun _ h₁ h₂ h₃ ↦ h₁ h₃ (h₂ h₃)
  | ax3 α β =>
    intro w
    classical
    simp only [UnimodalFormula.satisfies_imp, UnimodalFormula.satisfies_neg]
    tauto
  | axK α β => exact fun _ hαβ hα u hwu ↦ hαβ u hwu (hα u hwu)
  | @modalAx ax χ hmem hinst =>
    intro w
    cases ax with
    | axK =>
      rcases hinst with ⟨α, β, rfl⟩
      exact fun hαβ hα u hwu ↦ hαβ u hwu (hα u hwu)
    | axT =>
      rcases hinst with ⟨α, rfl⟩
      have hrefl : ∀ x : W, M.rel x x := hγ .axT hmem
      exact fun hbox ↦ hbox w (hrefl w)
    | axFour =>
      rcases hinst with ⟨α, rfl⟩
      have htrans : ∀ x y z : W, M.rel x y → M.rel y z → M.rel x z := hγ .axFour hmem
      exact fun hbox u hwu z huz ↦ hbox z (htrans w u z hwu huz)
    | axFive =>
      rcases hinst with ⟨α, rfl⟩
      have heucl : IsEuclideanRel M.rel := hγ .axFive hmem
      simp only [UnimodalFormula.satisfies_imp, UnimodalFormula.satisfies_box,
        UnimodalFormula.satisfies_diamond]
      rintro ⟨u, hwu, hu⟩ z hwz
      exact ⟨u, heucl w z u hwz hwu, hu⟩
  | mp _ _ ih₁ ih₂ => exact fun w ↦ ih₁ w (ih₂ w)
  | nec _ ih => exact fun _ u _ ↦ ih u

/-- Identity `φ → φ` as a theorem of `ModalTheorem γ`. -/
theorem ModalTheorem.id {At : Type u} (γ : Set TableAxiom) (φ : UnimodalFormula At) :
    ModalTheorem γ (φ.imp φ) :=
  (ClassicalHilbert.id ∅ φ).toModalTheorem

/-- Ex falso quodlibet `⊥ → φ` as a theorem of `ModalTheorem γ`. -/
theorem ModalTheorem.efq {At : Type u} (γ : Set TableAxiom) (φ : UnimodalFormula At) :
    ModalTheorem γ (UnimodalFormula.bot.imp φ) :=
  (ClassicalHilbert.efq ∅ φ).toModalTheorem

/-- Double-negation elimination `¬¬φ → φ` as a theorem of `ModalTheorem γ`. -/
theorem ModalTheorem.dne {At : Type u} (γ : Set TableAxiom) (φ : UnimodalFormula At) :
    ModalTheorem γ (φ.neg.neg.imp φ) :=
  (ClassicalHilbert.dne ∅ φ).toModalTheorem

/-- Local Hilbert consequence from open assumptions `Γ` over `ModalTheorem γ`. -/
inductive ModalDerives {At : Type u} (γ : Set TableAxiom)
    (Γ : Set (UnimodalFormula At)) : UnimodalFormula At → Prop
  | hyp {φ : UnimodalFormula At} : φ ∈ Γ → ModalDerives γ Γ φ
  | thm {φ : UnimodalFormula At} : ModalTheorem γ φ → ModalDerives γ Γ φ
  | mp {φ ψ : UnimodalFormula At} :
      ModalDerives γ Γ (φ.imp ψ) → ModalDerives γ Γ φ → ModalDerives γ Γ ψ

namespace ModalDerives

/-- Local derivability from the empty hypothesis set coincides with `ModalTheorem γ`. -/
@[simp]
theorem empty_iff {At : Type u} {γ : Set TableAxiom} {φ : UnimodalFormula At} :
    ModalDerives γ ∅ φ ↔ ModalTheorem γ φ := by
  refine ⟨fun h ↦ ?_, .thm⟩
  induction h with
  | hyp h => exact False.elim h
  | thm h => exact h
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Monotonicity of `ModalDerives` in the hypothesis set `Γ`. -/
theorem mono {At : Type u} {γ : Set TableAxiom} {Γ₁ Γ₂ : Set (UnimodalFormula At)}
    (hsub : Γ₁ ⊆ Γ₂) {φ : UnimodalFormula At} (h : ModalDerives γ Γ₁ φ) :
    ModalDerives γ Γ₂ φ := by
  induction h with
  | hyp h => exact .hyp (hsub h)
  | thm h => exact .thm h
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

/-- Deduction theorem for `ModalDerives`: `insert φ Γ ⊢ ψ` implies `Γ ⊢ φ → ψ`. -/
theorem imp_of_insert {At : Type u} {γ : Set TableAxiom} {Γ : Set (UnimodalFormula At)}
    {φ ψ : UnimodalFormula At} (h : ModalDerives γ (insert φ Γ) ψ) :
    ModalDerives γ Γ (φ.imp ψ) := by
  induction h with
  | @hyp χ hmem =>
    rcases Set.mem_insert_iff.mp hmem with rfl | hΓ
    · exact .thm (ModalTheorem.id γ χ)
    · exact .mp (.thm (.ax1 χ φ)) (.hyp hΓ)
  | thm hthm => exact .mp (.thm (.ax1 _ φ)) (.thm hthm)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.thm (.ax2 φ _ _)) ih₁) ih₂

/-- Syntactic compactness of `ModalDerives`: every derivation uses finitely many hypotheses. -/
theorem exists_finset_subset {At : Type u} {γ : Set TableAxiom} {Γ : Set (UnimodalFormula At)}
    {φ : UnimodalFormula At} (h : ModalDerives γ Γ φ) :
    ∃ Δ : Finset (UnimodalFormula At),
      (↑Δ : Set (UnimodalFormula At)) ⊆ Γ ∧ ModalDerives γ (↑Δ) φ := by
  classical
  induction h with
  | @hyp ψ hψ =>
    refine ⟨{ψ}, ?_, .hyp (by simp)⟩
    rw [Finset.coe_singleton]
    exact Set.singleton_subset_iff.mpr hψ
  | thm hthm =>
    refine ⟨∅, ?_, .thm hthm⟩
    rw [Finset.coe_empty]
    exact Set.empty_subset _
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Δ₁, hΔ₁, hd₁⟩
    rcases ih₂ with ⟨Δ₂, hΔ₂, hd₂⟩
    refine ⟨Δ₁ ∪ Δ₂, ?_, .mp (hd₁.mono ?_) (hd₂.mono ?_)⟩
    · rw [Finset.coe_union]; exact Set.union_subset hΔ₁ hΔ₂
    · rw [Finset.coe_union]; exact Set.subset_union_left
    · rw [Finset.coe_union]; exact Set.subset_union_right

/-- Boxed-context rule: if `Γ ⊢ φ`, then `box '' Γ ⊢ □φ`. -/
theorem box_image {At : Type u} {γ : Set TableAxiom} {Γ : Set (UnimodalFormula At)}
    {φ : UnimodalFormula At} (h : ModalDerives γ Γ φ) :
    ModalDerives γ (UnimodalFormula.box '' Γ) φ.box := by
  induction h with
  | hyp h => exact .hyp (Set.mem_image_of_mem UnimodalFormula.box h)
  | thm h => exact .thm h.nec
  | @mp α β _ _ ih₁ ih₂ => exact .mp (.mp (.thm (.axK α β)) ih₁) ih₂

end ModalDerives

/-- Syntactic `γ`-consistency of a set of modal formulas `Γ`. -/
def ModalConsistent {At : Type u} (γ : Set TableAxiom) (Γ : Set (UnimodalFormula At)) : Prop :=
  ¬ ModalDerives γ Γ .bot

/-- Maximal `γ`-consistency of a set of modal formulas `Γ`. -/
def IsModalMCS {At : Type u} (γ : Set TableAxiom) (Γ : Set (UnimodalFormula At)) : Prop :=
  ModalConsistent γ Γ ∧ ∀ φ : UnimodalFormula At, ModalConsistent γ (insert φ Γ) → φ ∈ Γ

private lemma exists_mem_chain_of_finset_subset_sUnion {β : Type*} {c : Set (Set β)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (Δ : Finset β)
    (hΔ : (↑Δ : Set β) ⊆ ⋃₀ c) : ∃ U ∈ c, (↑Δ : Set β) ⊆ U := by
  classical
  induction Δ using Finset.induction with
  | empty =>
    rcases hne with ⟨U, hU⟩
    exact ⟨U, hU, by simp⟩
  | insert a Δ _ ih =>
    have ha : a ∈ ⋃₀ c := hΔ (by simp)
    have hΔ' : (↑Δ : Set β) ⊆ ⋃₀ c :=
      fun x hx ↦ hΔ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    rcases ha with ⟨U₁, hU₁, haU₁⟩
    rcases ih hΔ' with ⟨U₂, hU₂, hΔU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, h₁W, h₂W⟩
    refine ⟨W, hW, ?_⟩
    rw [Finset.coe_insert]
    exact Set.insert_subset (h₁W haU₁) (hΔU₂.trans h₂W)

/-- Lindenbaum's lemma for normal modal logic `γ`: every `γ`-consistent set extends to a maximal
`γ`-consistent set. -/
theorem exists_modalMCS_superset {At : Type u} {γ : Set TableAxiom}
    {Γ : Set (UnimodalFormula At)} (hcons : ModalConsistent γ Γ) :
    ∃ M : Set (UnimodalFormula At), Γ ⊆ M ∧ IsModalMCS γ M := by
  let S : Set (Set (UnimodalFormula At)) := {Δ | Γ ⊆ Δ ∧ ModalConsistent γ Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨U, hU⟩
      exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · intro hbot
      rcases hbot.exists_finset_subset with ⟨Δ, hΔ, hd⟩
      rcases exists_mem_chain_of_finset_subset_sUnion hch hne Δ hΔ with ⟨U, hU, hΔU⟩
      exact (hc hU).2 (hd.mono hΔU)
  rcases zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hcons⟩ with ⟨M, hΓM, hmax⟩
  exact ⟨M, hΓM, hmax.prop.2, fun φ hφ ↦
    hmax.le_of_ge ⟨hmax.prop.1.trans (Set.subset_insert φ M), hφ⟩
      (Set.subset_insert φ M) (Set.mem_insert φ M)⟩

namespace IsModalMCS

/-- Maximal `γ`-consistent sets are closed under `ModalDerives γ`. -/
theorem mem_of_derives {At : Type u} {γ : Set TableAxiom} {M : Set (UnimodalFormula At)}
    (hM : IsModalMCS γ M) {φ : UnimodalFormula At} (h : ModalDerives γ M φ) : φ ∈ M :=
  hM.2 φ fun hbot ↦ hM.1 (.mp hbot.imp_of_insert h)

/-- Maximal `γ`-consistent sets contain all theorems of `ModalTheorem γ`. -/
theorem mem_of_thm {At : Type u} {γ : Set TableAxiom} {M : Set (UnimodalFormula At)}
    (hM : IsModalMCS γ M) {φ : UnimodalFormula At} (h : ModalTheorem γ φ) : φ ∈ M :=
  hM.mem_of_derives (.thm h)

/-- Falsum `bot` never belongs to a maximal `γ`-consistent set. -/
theorem bot_notMem {At : Type u} {γ : Set TableAxiom} {M : Set (UnimodalFormula At)}
    (hM : IsModalMCS γ M) : .bot ∉ M :=
  fun h ↦ hM.1 (.hyp h)

/-- Negation completeness of maximal `γ`-consistent sets: `φ.neg ∈ M ↔ φ ∉ M`. -/
theorem neg_mem_iff {At : Type u} {γ : Set TableAxiom} {M : Set (UnimodalFormula At)}
    (hM : IsModalMCS γ M) (φ : UnimodalFormula At) : φ.neg ∈ M ↔ φ ∉ M := by
  refine ⟨fun hneg hφ ↦ hM.1 (.mp (.hyp hneg) (.hyp hφ)), fun hnot ↦ hM.mem_of_derives ?_⟩
  have hinc : ¬ ModalConsistent γ (insert φ M) := fun hcons ↦ hnot (hM.2 φ hcons)
  exact (Classical.not_not.mp hinc).imp_of_insert

/-- Material implication in a maximal `γ`-consistent set: `φ.imp ψ ∈ M ↔ (φ ∈ M → ψ ∈ M)`. -/
theorem imp_mem_iff {At : Type u} {γ : Set TableAxiom} {M : Set (UnimodalFormula At)}
    (hM : IsModalMCS γ M) (φ ψ : UnimodalFormula At) :
    φ.imp ψ ∈ M ↔ (φ ∈ M → ψ ∈ M) := by
  refine ⟨fun himp hφ ↦ hM.mem_of_derives (.mp (.hyp himp) (.hyp hφ)), fun h ↦ ?_⟩
  by_cases hφ : φ ∈ M
  · exact hM.mem_of_derives (.mp (.thm (.ax1 ψ φ)) (.hyp (h hφ)))
  · have hneg : φ.neg ∈ M := (hM.neg_mem_iff φ).mpr hφ
    have hbot : ModalDerives γ (insert φ M) .bot :=
      .mp (.hyp (Set.mem_insert_of_mem φ hneg)) (.hyp (Set.mem_insert φ M))
    exact hM.mem_of_derives (ModalDerives.mp (.thm (ModalTheorem.efq γ ψ)) hbot).imp_of_insert

end IsModalMCS

/-- Type of maximal `γ`-consistent sets of modal formulas, serving as canonical worlds. -/
def ModalMCS {At : Type u} (γ : Set TableAxiom) : Type u :=
  {M : Set (UnimodalFormula At) // IsModalMCS γ M}

/-- Canonical accessibility relation on `ModalMCS γ`: `M R N` iff `∀ ψ, □ψ ∈ M → ψ ∈ N`. -/
def canonicalRel {At : Type u} (γ : Set TableAxiom) (M N : ModalMCS (At := At) γ) : Prop :=
  ∀ ψ : UnimodalFormula At, ψ.box ∈ M.1 → ψ ∈ N.1

/-- Canonical valuation on `ModalMCS γ`: `M ∈ V(p)` iff `.var p ∈ M`. -/
def canonicalVal {At : Type u} (γ : Set TableAxiom) (p : At) : Set (ModalMCS (At := At) γ) :=
  {M : ModalMCS (At := At) γ | .var p ∈ M.1}

/-- Canonical Kripke model for normal modal logic `γ` on `ModalMCS γ`. -/
def canonicalModel {At : Type u} (γ : Set TableAxiom) :
    KripkeModel At (ModalMCS (At := At) γ) where
  rel := canonicalRel γ
  val := canonicalVal γ

/-- Box-witness consistency lemma: if `□χ ∉ M` for `M : ModalMCS γ`, then
`{ψ | □ψ ∈ M} ∪ {¬χ}` is `γ`-consistent. -/
theorem modalConsistent_insert_neg_unbox {At : Type u} {γ : Set TableAxiom}
    (M : ModalMCS (At := At) γ) {χ : UnimodalFormula At} (hnot : χ.box ∉ M.1) :
    ModalConsistent γ (insert χ.neg {ψ : UnimodalFormula At | ψ.box ∈ M.1}) := by
  intro hbot
  have hχ : ModalDerives γ {ψ : UnimodalFormula At | ψ.box ∈ M.1} χ :=
    .mp (.thm (ModalTheorem.dne γ χ)) hbot.imp_of_insert
  have hbox : ModalDerives γ M.1 χ.box := by
    refine hχ.box_image.mono ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hψ
  exact hnot (M.2.mem_of_derives hbox)

/-- Canonical Truth Lemma: satisfaction at `M : ModalMCS γ` in `canonicalModel γ` coincides with
membership in `M`. -/
theorem satisfies_canonical_iff {At : Type u} (γ : Set TableAxiom) (M : ModalMCS (At := At) γ)
    (φ : UnimodalFormula At) :
    UnimodalFormula.satisfies (canonicalRel γ) (canonicalVal γ) M φ ↔ φ ∈ M.1 := by
  induction φ generalizing M with
  | var p => rfl
  | bot => simp [M.2.bot_notMem]
  | imp α β ihα ihβ =>
    simp only [UnimodalFormula.satisfies_imp, ihα M, ihβ M, M.2.imp_mem_iff]
  | box χ ih =>
    simp only [UnimodalFormula.satisfies_box]
    refine ⟨fun h ↦ ?_, fun hbox N hMN ↦ (ih N).mpr (hMN χ hbox)⟩
    by_contra hnot
    rcases exists_modalMCS_superset (modalConsistent_insert_neg_unbox M hnot) with
      ⟨N₀, hsub, hN₀⟩
    let N : ModalMCS (At := At) γ := ⟨N₀, hN₀⟩
    have hMN : canonicalRel γ M N :=
      fun ψ hψ ↦ hsub (Set.mem_insert_of_mem χ.neg hψ)
    have hneg : χ.neg ∈ N.1 := hsub (Set.mem_insert χ.neg _)
    exact (N.2.neg_mem_iff χ).mp hneg ((ih N).mp (h N hMN))

/-- Possibility membership in `ModalMCS γ` via `canonicalRel γ`. -/
theorem diamond_mem_canonical_iff {At : Type u} (γ : Set TableAxiom) (M : ModalMCS (At := At) γ)
    (ψ : UnimodalFormula At) :
    ψ.diamond ∈ M.1 ↔ ∃ N : ModalMCS (At := At) γ, canonicalRel γ M N ∧ ψ ∈ N.1 := by
  rw [← satisfies_canonical_iff γ M ψ.diamond, UnimodalFormula.satisfies_diamond]
  exact exists_congr fun N ↦ and_congr_right fun _ ↦ satisfies_canonical_iff γ N ψ

/-- For every `γ : Set TableAxiom`, `canonicalRel γ` satisfies all frame conditions of `γ`. -/
theorem isGammaFrame_canonicalRel {At : Type u} (γ : Set TableAxiom) :
    IsGammaFrame γ (canonicalRel (At := At) γ) := by
  intro ax hax
  cases ax with
  | axK => trivial
  | axT =>
    intro M ψ hbox
    exact M.2.mem_of_derives (.mp (.thm (.axT_of_mem hax ψ)) (.hyp hbox))
  | axFour =>
    intro M N P hMN hNP ψ hbox
    have hbox2 : ψ.box.box ∈ M.1 :=
      M.2.mem_of_derives (.mp (.thm (.axFour_of_mem hax ψ)) (.hyp hbox))
    exact hNP ψ (hMN ψ.box hbox2)
  | axFive =>
    intro M N P hMN hMP ψ hboxN
    by_contra hnotP
    have hnegP : ψ.neg ∈ P.1 := (P.2.neg_mem_iff ψ).mpr hnotP
    have hdiaM : ψ.neg.diamond ∈ M.1 :=
      (diamond_mem_canonical_iff γ M ψ.neg).mpr ⟨P, hMP, hnegP⟩
    have hboxDiaM : ψ.neg.diamond.box ∈ M.1 :=
      M.2.mem_of_derives (.mp (.thm (.axFive_of_mem hax ψ.neg)) (.hyp hdiaM))
    have hdiaN : ψ.neg.diamond ∈ N.1 := hMN ψ.neg.diamond hboxDiaM
    rcases (diamond_mem_canonical_iff γ N ψ.neg).mp hdiaN with ⟨Q, hNQ, hnegQ⟩
    exact (Q.2.neg_mem_iff ψ).mp hnegQ (hNQ ψ hboxN)

/-- Soundness and completeness of the modal Hilbert system `ModalTheorem γ` with respect to
`γ`-Kripke validity for every `γ : Set TableAxiom`. -/
theorem modalTheorem_iff_kripkeValid {At : Type u} (γ : Set TableAxiom)
    (φ : UnimodalFormula At) :
    ModalTheorem γ φ ↔ KripkeValid γ φ := by
  refine ⟨fun h ↦ h.kripkeValidUniv, fun hvalid ↦ ?_⟩
  by_contra hnot
  have hcons : ModalConsistent γ {φ.neg} := by
    intro hbot
    have hbot' : ModalDerives γ (insert φ.neg ∅) .bot := by simpa using hbot
    have hφ : ModalDerives γ ∅ φ :=
      .mp (.thm (ModalTheorem.dne γ φ)) hbot'.imp_of_insert
    exact hnot (ModalDerives.empty_iff.mp hφ)
  rcases exists_modalMCS_superset hcons with ⟨M₀, hsub, hM₀⟩
  let M : ModalMCS (At := At) γ := ⟨M₀, hM₀⟩
  have hsat : UnimodalFormula.satisfies (canonicalRel γ) (canonicalVal γ) M φ :=
    hvalid (ModalMCS (At := At) γ) (canonicalModel γ) (isGammaFrame_canonicalRel γ) M
  have hneg : φ.neg ∈ M.1 := hsub (Set.mem_singleton φ.neg)
  exact (M.2.neg_mem_iff φ).mp hneg ((satisfies_canonical_iff γ M φ).mp hsat)

/-- Six-connective Kripke-language formulation of soundness and completeness for all
`γ : Set TableAxiom`. -/
theorem modalTheorem_toUnimodal_iff_kripkeFormulaValid {At : Type u} (γ : Set TableAxiom)
    (ψ : KripkeFormula At) :
    ModalTheorem γ ψ.toUnimodal ↔ KripkeFormulaValid γ ψ := by
  rw [show KripkeFormulaValid γ ψ ↔ KripkeValid γ ψ.toUnimodal from
    kripkeFormulaValidUniv_iff_toUnimodal γ ψ, modalTheorem_iff_kripkeValid]

private theorem exists_finite_filtration_countermodel {At : Type u} {W : Type w}
    {γ : Set TableAxiom}
    (hγ_mem : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    (M : KripkeModel At W) (hγ : IsGammaFrame γ M.rel) {φ : UnimodalFormula At} {w : W}
    (hw : ¬ UnimodalFormula.satisfies M.rel M.val w φ) :
    ∃ (n : ℕ) (M' : KripkeModel At (Fin n)) (w₀ : Fin n),
      IsGammaFrame γ M'.rel ∧ ¬ UnimodalFormula.satisfies M'.rel M'.val w₀ φ := by
  classical
  let S : Finset (UnimodalFormula At) := UnimodalFormula.subformulas φ
  have hS : UnimodalFormula.IsSubformulaClosed S := UnimodalFormula.isSubformulaClosed_subformulas φ
  have hφS : φ ∈ S := UnimodalFormula.self_mem_subformulas φ
  let Q := UnimodalFormula.FiltrationWorld M.rel M.val S
  let _ : Fintype Q := Fintype.ofFinite Q
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let q₀ : Q := UnimodalFormula.toFiltrationWorld M.rel M.val S w
  rcases hγ_mem with rfl | rfl | rfl | rfl
  · let M_Q : KripkeModel At Q :=
      ⟨⟨UnimodalFormula.minFiltrationRel M.rel M.val S⟩,
        UnimodalFormula.filtrationVal M.rel M.val S⟩
    have hnotQ : ¬ UnimodalFormula.satisfies M_Q.rel M_Q.val q₀ φ :=
      fun h ↦ hw ((UnimodalFormula.satisfies_minFiltrationRel_iff hS hφS w).mp h)
    exact ⟨Fintype.card Q, M_Q.equivMap e, e q₀, isGammaFrame_systemK _,
      fun h ↦ hnotQ ((satisfies_equivMap_iff e M_Q q₀ φ).mp h)⟩
  · have hrefl : ∀ x : W, M.rel x x := isGammaFrame_systemKT.mp hγ
    let M_Q : KripkeModel At Q :=
      ⟨⟨UnimodalFormula.minFiltrationRel M.rel M.val S⟩,
        UnimodalFormula.filtrationVal M.rel M.val S⟩
    have hreflQ : IsGammaFrame systemKT M_Q.rel :=
      isGammaFrame_systemKT.mpr fun x ↦
        Quotient.inductionOn (motive := fun q ↦ M_Q.rel q q) x fun u ↦
          ⟨u, u, rfl, rfl, hrefl u⟩
    have hnotQ : ¬ UnimodalFormula.satisfies M_Q.rel M_Q.val q₀ φ :=
      fun h ↦ hw ((UnimodalFormula.satisfies_minFiltrationRel_iff hS hφS w).mp h)
    exact ⟨Fintype.card Q, M_Q.equivMap e, e q₀, hreflQ.equivMap e,
      fun h ↦ hnotQ ((satisfies_equivMap_iff e M_Q q₀ φ).mp h)⟩
  · have htrans : ∀ x y z : W, M.rel x y → M.rel y z → M.rel x z :=
      isGammaFrame_systemK4.mp hγ
    let M_Q : KripkeModel At Q :=
      ⟨⟨UnimodalFormula.transFiltrationRel M.rel M.val S⟩,
        UnimodalFormula.filtrationVal M.rel M.val S⟩
    have htransQ : IsGammaFrame systemK4 M_Q.rel :=
      isGammaFrame_systemK4.mpr fun x y z hxy hyz ↦
        (UnimodalFormula.instIsTransTransFiltrationRel M.rel M.val S).trans x y z hxy hyz
    have hnotQ : ¬ UnimodalFormula.satisfies M_Q.rel M_Q.val q₀ φ :=
      fun h ↦ hw ((UnimodalFormula.satisfies_transFiltrationRel_iff hS htrans hφS w).mp h)
    exact ⟨Fintype.card Q, M_Q.equivMap e, e q₀, htransQ.equivMap e,
      fun h ↦ hnotQ ((satisfies_equivMap_iff e M_Q q₀ φ).mp h)⟩
  · obtain ⟨hrefl, htrans⟩ := isGammaFrame_systemS4.mp hγ
    let M_Q : KripkeModel At Q :=
      ⟨⟨UnimodalFormula.transFiltrationRel M.rel M.val S⟩,
        UnimodalFormula.filtrationVal M.rel M.val S⟩
    have hS4Q : IsGammaFrame systemS4 M_Q.rel :=
      isGammaFrame_systemS4.mpr
        ⟨UnimodalFormula.transFiltrationRel_refl M.val S hrefl,
          fun x y z hxy hyz ↦
            (UnimodalFormula.instIsTransTransFiltrationRel M.rel M.val S).trans x y z hxy hyz⟩
    have hnotQ : ¬ UnimodalFormula.satisfies M_Q.rel M_Q.val q₀ φ :=
      fun h ↦ hw ((UnimodalFormula.satisfies_transFiltrationRel_iff hS htrans hφS w).mp h)
    exact ⟨Fintype.card Q, M_Q.equivMap e, e q₀, hS4Q.equivMap e,
      fun h ↦ hnotQ ((satisfies_equivMap_iff e M_Q q₀ φ).mp h)⟩

/-- Finite countermodel reduction for `K`, `KT`, `K4`, and `S4`: any failure of
`KripkeValidUniv.{v, u₁}` in an arbitrary world universe `Type v` is witnessed on a finite world
type `Fin n`. -/
theorem exists_fin_countermodel_of_not_kripkeValidUniv.{v, u₁} {At : Type u₁}
    {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    {φ : UnimodalFormula At} (hnot : ¬ KripkeValidUniv.{v, u₁} γ φ) :
    ∃ (n : ℕ) (M : KripkeModel At (Fin n)) (w₀ : Fin n),
      IsGammaFrame γ M.rel ∧ ¬ UnimodalFormula.satisfies M.rel M.val w₀ φ := by
  classical
  rw [kripkeValidUniv_def] at hnot
  push Not at hnot
  rcases hnot with ⟨W, M, hframe, hvalid⟩
  rw [validInKripkeModel_iff] at hvalid
  push Not at hvalid
  rcases hvalid with ⟨w, hw⟩
  exact exists_finite_filtration_countermodel hγ M hframe hw

/-- Finite countermodel reduction specialized to `¬ KripkeValid γ φ`. -/
theorem exists_fin_countermodel_of_not_kripkeValid {At : Type u} {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    {φ : UnimodalFormula At} (hnot : ¬ KripkeValid γ φ) :
    ∃ (n : ℕ) (M : KripkeModel At (Fin n)) (w₀ : Fin n),
      IsGammaFrame γ M.rel ∧ ¬ UnimodalFormula.satisfies M.rel M.val w₀ φ :=
  exists_fin_countermodel_of_not_kripkeValidUniv hγ hnot

/-- For `γ ∈ {systemK, systemKT, systemK4, systemS4}`, Kripke validity in any world universe
`Type v` coincides with `KripkeValidZero` (`Type 0` worlds). -/
theorem kripkeValidUniv_iff_kripkeValidZero.{v, u₁} {At : Type u₁} {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    (φ : UnimodalFormula At) :
    KripkeValidUniv.{v, u₁} γ φ ↔ KripkeValidZero γ φ := by
  refine ⟨KripkeValidUniv.toZero, fun hzero ↦ ?_⟩
  by_contra hnot
  rcases exists_fin_countermodel_of_not_kripkeValidUniv hγ hnot with ⟨n, M, w₀, hframe, hw₀⟩
  exact hw₀ (hzero (Fin n) M hframe w₀)

/-- For `γ ∈ {systemK, systemKT, systemK4, systemS4}`, Kripke validity is independent of the world
universe `Type v`. -/
theorem kripkeValidUniv_iff_kripkeValid.{v, u₁} {At : Type u₁} {γ : Set TableAxiom}
    (hγ : γ ∈ ({systemK, systemKT, systemK4, systemS4} : Set (Set TableAxiom)))
    (φ : UnimodalFormula At) :
    KripkeValidUniv.{v, u₁} γ φ ↔ KripkeValid γ φ :=
  (kripkeValidUniv_iff_kripkeValidZero.{v, u₁} hγ φ).trans
    (kripkeValidUniv_iff_kripkeValidZero.{u₁, u₁} hγ φ).symm

/-! ### Non-vacuity and system-separation witnesses -/

/-- Every normal modal logic `γ : Set TableAxiom` is syntactically consistent (`⊥` is
unprovable). -/
theorem modalConsistent_empty (At : Type u) (γ : Set TableAxiom) :
    ModalConsistent (At := At) γ ∅ := by
  intro hbot
  have hthm : ModalTheorem γ (.bot : UnimodalFormula At) := ModalDerives.empty_iff.mp hbot
  let M : KripkeModel At PUnit.{1} := ⟨⟨fun _ _ ↦ True⟩, fun _ ↦ ∅⟩
  have hframe : IsGammaFrame γ M.rel := by
    intro ax _
    cases ax with
    | axK => trivial
    | axT => intro _; trivial
    | axFour => intro _ _ _ _ _; trivial
    | axFive => intro _ _ _ _ _; trivial
  exact hthm.kripkeValidUniv PUnit.{1} M hframe PUnit.unit

/-- Axiom `T` (`□p → p`) is not a theorem of `systemK4` (and hence not a theorem of `systemK`). -/
theorem not_modalTheorem_systemK4_axT {At : Type u} (p : At) :
    ¬ ModalTheorem systemK4 ((UnimodalFormula.var p).box.imp (.var p)) := by
  intro h
  let M : KripkeModel At PUnit.{1} := ⟨⟨fun _ _ ↦ False⟩, fun _ ↦ ∅⟩
  have hframe : IsGammaFrame systemK4 M.rel :=
    isGammaFrame_systemK4.mpr fun _ _ _ hxy _ ↦ False.elim hxy
  have hsat := h.kripkeValidUniv PUnit.{1} M hframe PUnit.unit
  exact hsat fun _ hrel ↦ False.elim hrel

/-- Axiom `5` (`◇p → □◇p`) is not a theorem of `systemS4`. -/
theorem not_modalTheorem_systemS4_axFive {At : Type u} (p : At) :
    ¬ ModalTheorem systemS4
      ((UnimodalFormula.var p).diamond.imp (UnimodalFormula.var p).diamond.box) := by
  intro h
  let R : Fin 3 → Fin 3 → Prop := fun i j ↦ i = j ∨ i = 0
  let M : KripkeModel At (Fin 3) := ⟨⟨R⟩, fun _ ↦ {1}⟩
  have hframe : IsGammaFrame systemS4 M.rel := by
    refine isGammaFrame_systemS4.mpr ⟨fun _ ↦ Or.inl rfl, fun i j k hij hjk ↦ ?_⟩
    rcases hij with rfl | hi0
    · exact hjk
    · exact Or.inr hi0
  have h0 : UnimodalFormula.satisfies M.rel M.val 0 (UnimodalFormula.var p).diamond := by
    rw [UnimodalFormula.satisfies_diamond]
    exact ⟨1, Or.inr rfl, rfl⟩
  have hbox := h.kripkeValidUniv (Fin 3) M hframe 0 h0
  have h2 : UnimodalFormula.satisfies M.rel M.val 2 (UnimodalFormula.var p).diamond :=
    hbox 2 (Or.inr rfl)
  rw [UnimodalFormula.satisfies_diamond] at h2
  rcases h2 with ⟨u, h2u, hu1⟩
  rcases h2u with h2u_eq | h20
  · subst h2u_eq
    exact absurd (Set.mem_singleton_iff.mp hu1) (by decide)
  · exact absurd h20 (by decide)

end Papers.arxiv_2401_13597
