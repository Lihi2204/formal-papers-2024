module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Rozplokhas, "LEGO-like Small-Model
   Constructions for Åqvist's Logics", arXiv:2404.18205, https://arxiv.org/abs/2404.18205.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18205.Defs
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Rearrangements, Blocks, and Composite Constructions

This module formalizes Section 3 (preliminary framework: rearrangements, falsifying worlds,
blocks, composite constructions, and block compatibility) and Appendix A (detailed proof of
`lem:rearranged_countermodel_conditions`) of Dmitry Rozplokhas, *LEGO-like Small-Model
Constructions for Åqvist's Logics* (`arXiv:2404.18205`, `main.tex:557-923,1749-1775`).

## Main definitions

* `Papers.arxiv_2404_18205.PreferenceModel.Rearranges`: model rearrangement via a prototype map.
* `Papers.arxiv_2404_18205.fal`: finite set `Fal(φ, M)` of representative falsifying worlds.
* `Papers.arxiv_2404_18205.Block`, `Block.antichain`, `Block.chain`, `Block.clique`: elementary
  LEGO building blocks.
* `Papers.arxiv_2404_18205.CompositeConstruction`, `GenWorld`, `CompositeConstruction.gen`:
  composite constructions and their generated preference models.
* `Papers.arxiv_2404_18205.Block.IsFlat`, `IsIIISuitable`, `IsIVSafe`, `IVCovers`: block
  compatibility predicates.

## Main results

* `Papers.arxiv_2404_18205.rearranged_countermodel_conditions`
  (`lem:rearranged_countermodel_conditions`, Appendix A): conditions (i)–(iv) guarantee subformula
  truth preservation and countermodel preservation under rearrangement.
* `Papers.arxiv_2404_18205.composite_countermodel_conditions`
  (`lem:composite_countermodel_conditions`): conditions (a)–(b) together with irreflexivity of the
  block relation `⪰_L` guarantee that `gen(C)` is a countermodel for `φ`.
* `Papers.arxiv_2404_18205.composite_countermodel_conditions_counterexample`: concrete 3-world
  `G`-model showing that omitting irreflexivity of `⪰_L` under the literal disjunction in
  `main.tex:666` falsifies `lem:composite_countermodel_conditions`.
-/

public section

namespace Papers.arxiv_2404_18205

universe u v w

variable {Var : Type u} {W : Type v} {W' : Type w}

/-! ### Rearrangements and Theorem `lem:rearranged_countermodel_conditions` -/

/-- A model `M'` *rearranges* `M` with prototype function `prot : W' → W` when every world `w'`
in `M'` satisfies the same propositional variables as `prot w'` in `M` (`main.tex:563-565`). -/
def PreferenceModel.Rearranges (M' : PreferenceModel Var W') (M : PreferenceModel Var W)
    (prot : W' → W) : Prop :=
  ∀ (x : Var) (w' : W'), w' ∈ M'.val x ↔ prot w' ∈ M.val x

/-- `Box⁺(φ, M)`: boxed subformulas of `φ` validated by `M` (`main.tex:574`). -/
noncomputable def posBox [DecidableEq Var] (φ : Formula Var) (M : PreferenceModel Var W) :
    Finset (Formula Var) := by
  classical
  exact φ.subformulas.filter fun ψ => ∃ β, ψ = .box β ∧ M.Validates (.box β)

/-- `Box⁻(φ, M)`: boxed subformulas of `φ` not validated by `M` (`main.tex:574`). -/
noncomputable def negBox [DecidableEq Var] (φ : Formula Var) (M : PreferenceModel Var W) :
    Finset (Formula Var) := by
  classical
  exact φ.subformulas.filter fun ψ => ∃ β, ψ = .box β ∧ ¬M.Validates (.box β)

/-- `Ob⁺(φ, M)`: conditional-obligation subformulas of `φ` validated by `M` (`main.tex:574`). -/
noncomputable def posOb [DecidableEq Var] (φ : Formula Var) (M : PreferenceModel Var W) :
    Finset (Formula Var) := by
  classical
  exact φ.subformulas.filter fun ψ => ∃ γ α, ψ = .ob γ α ∧ M.Validates (.ob γ α)

/-- `Ob⁻(φ, M)`: conditional-obligation subformulas of `φ` not validated by `M`
(`main.tex:574`). -/
noncomputable def negOb [DecidableEq Var] (φ : Formula Var) (M : PreferenceModel Var W) :
    Finset (Formula Var) := by
  classical
  exact φ.subformulas.filter fun ψ => ∃ γ α, ψ = .ob γ α ∧ ¬M.Validates (.ob γ α)

theorem mem_negBox_iff [DecidableEq Var] {φ : Formula Var} {M : PreferenceModel Var W}
    {β : Formula Var} :
    Formula.box β ∈ negBox φ M ↔ Formula.box β ∈ φ.subformulas ∧ ¬M.Validates (.box β) := by
  classical
  simp [negBox]

theorem mem_posOb_iff [DecidableEq Var] {φ : Formula Var} {M : PreferenceModel Var W}
    {γ α : Formula Var} :
    Formula.ob γ α ∈ posOb φ M ↔ Formula.ob γ α ∈ φ.subformulas ∧ M.Validates (.ob γ α) := by
  classical
  simp [posOb]

theorem mem_negOb_iff [DecidableEq Var] {φ : Formula Var} {M : PreferenceModel Var W}
    {γ α : Formula Var} :
    Formula.ob γ α ∈ negOb φ M ↔ Formula.ob γ α ∈ φ.subformulas ∧ ¬M.Validates (.ob γ α) := by
  classical
  simp [negOb]

/-- Subformula truth-preservation lemma (Appendix A, `main.tex:1764-1775`): under conditions
(ii)–(iv) of `lem:rearranged_countermodel_conditions`, every world `w'` in a rearrangement `M'`
satisfies the same subformulas of `φ` as its prototype `prot w'` in `M`. -/
theorem rearranged_subformula_sat_iff [DecidableEq Var] {φ : Formula Var}
    {M : PreferenceModel Var W} {M' : PreferenceModel Var W'} {prot : W' → W}
    (hrearr : M'.Rearranges M prot)
    (hii : ∀ β, Formula.box β ∈ negBox φ M → ∃ v' : W', ¬M.Sat (prot v') β)
    (hiii : ∀ γ α, Formula.ob γ α ∈ negOb φ M →
      ∃ v' : W', prot v' ∈ M.maximalSet (M.truthSet α) ∧ ¬M.Sat (prot v') γ ∧
        ∀ u' : W', M'.strictPref u' v' → M.strictPref (prot u') (prot v'))
    (hiv : ∀ w' : W', ∀ γ α, Formula.ob γ α ∈ posOb φ M →
      (∃ u : W, M.strictPref u (prot w') ∧ M.Sat u α) →
      ∃ s' : W', M'.strictPref s' w' ∧ M.Sat (prot s') α) :
    ∀ ψ ∈ φ.subformulas, ∀ w' : W', M'.Sat w' ψ ↔ M.Sat (prot w') ψ := by
  intro ψ hψ
  induction ψ with
  | var x =>
    intro w'
    simpa only [PreferenceModel.sat_var] using hrearr x w'
  | neg χ ih =>
    intro w'
    have hχ : χ ∈ φ.subformulas :=
      Formula.subformulas_subset_of_mem hψ
        (Formula.subformulas_neg_subset χ (Formula.self_mem_subformulas χ))
    simp only [PreferenceModel.sat_neg, ih hχ w']
  | and χ₁ χ₂ ih₁ ih₂ =>
    intro w'
    have h₁ : χ₁ ∈ φ.subformulas :=
      Formula.subformulas_subset_of_mem hψ
        (Formula.subformulas_and_left_subset χ₁ χ₂ (Formula.self_mem_subformulas χ₁))
    have h₂ : χ₂ ∈ φ.subformulas :=
      Formula.subformulas_subset_of_mem hψ
        (Formula.subformulas_and_right_subset χ₁ χ₂ (Formula.self_mem_subformulas χ₂))
    simp only [PreferenceModel.sat_and, ih₁ h₁ w', ih₂ h₂ w']
  | box β ih =>
    intro w'
    have hβ : β ∈ φ.subformulas :=
      Formula.subformulas_subset_of_mem hψ
        (Formula.subformulas_box_subset β (Formula.self_mem_subformulas β))
    simp only [PreferenceModel.sat_box_iff]
    by_cases hval : M.Validates (.box β)
    · have hMβ : M.Validates β := (M.validates_box_iff β).mp hval
      have hM'β : M'.Validates β :=
        (M'.validates_iff).mpr fun u' => (ih hβ u').mpr ((M.validates_iff).mp hMβ (prot u'))
      exact iff_of_true hM'β hMβ
    · have hneg : Formula.box β ∈ negBox φ M := mem_negBox_iff.mpr ⟨hψ, hval⟩
      obtain ⟨v', hv'⟩ := hii β hneg
      have hnotM' : ¬M'.Validates β := fun h => hv' ((ih hβ v').mp ((M'.validates_iff).mp h v'))
      have hnotM : ¬M.Validates β := fun h => hval ((M.validates_box_iff β).mpr h)
      exact iff_of_false hnotM' hnotM
  | ob γ α ihγ ihα =>
    intro w'
    have hγ : γ ∈ φ.subformulas :=
      Formula.subformulas_subset_of_mem hψ
        (Formula.subformulas_ob_left_subset γ α (Formula.self_mem_subformulas γ))
    have hα : α ∈ φ.subformulas :=
      Formula.subformulas_subset_of_mem hψ
        (Formula.subformulas_ob_right_subset γ α (Formula.self_mem_subformulas α))
    simp only [PreferenceModel.sat_ob_iff]
    by_cases hval : M.Validates (.ob γ α)
    · have hpos : Formula.ob γ α ∈ posOb φ M := mem_posOb_iff.mpr ⟨hψ, hval⟩
      have hM : M.maximalSet (M.truthSet α) ⊆ M.truthSet γ := (M.validates_ob_iff γ α).mp hval
      have hM' : M'.maximalSet (M'.truthSet α) ⊆ M'.truthSet γ := by
        intro u' hu'
        have hu'_spec := (M'.mem_maximalSet_iff).mp hu'
        have hprot_max : prot u' ∈ M.maximalSet (M.truthSet α) := by
          rw [M.mem_maximalSet_iff]
          refine ⟨(M.mem_truthSet_iff).mpr ((ihα hα u').mp ((M'.mem_truthSet_iff).mp hu'_spec.1)),
            fun s hs hsu => ?_⟩
          obtain ⟨s', hs'u', hs'α⟩ := hiv u' γ α hpos ⟨s, hsu, (M.mem_truthSet_iff).mp hs⟩
          exact hu'_spec.2 s' ((M'.mem_truthSet_iff).mpr ((ihα hα s').mpr hs'α)) hs'u'
        exact (M'.mem_truthSet_iff).mpr ((ihγ hγ u').mpr ((M.mem_truthSet_iff).mp (hM hprot_max)))
      exact iff_of_true hM' hM
    · have hneg : Formula.ob γ α ∈ negOb φ M := mem_negOb_iff.mpr ⟨hψ, hval⟩
      obtain ⟨v', hv'max, hv'ng, hv'strict⟩ := hiii γ α hneg
      have hnotM : ¬(M.maximalSet (M.truthSet α) ⊆ M.truthSet γ) := fun h =>
        hval ((M.validates_ob_iff γ α).mpr h)
      have hnotM' : ¬(M'.maximalSet (M'.truthSet α) ⊆ M'.truthSet γ) := by
        intro hsub
        have hv'max_spec := (M.mem_maximalSet_iff).mp hv'max
        have hv'max' : v' ∈ M'.maximalSet (M'.truthSet α) := by
          rw [M'.mem_maximalSet_iff]
          refine ⟨(M'.mem_truthSet_iff).mpr
              ((ihα hα v').mpr ((M.mem_truthSet_iff).mp hv'max_spec.1)),
            fun u' hu' hu'v' => ?_⟩
          exact hv'max_spec.2 (prot u')
            ((M.mem_truthSet_iff).mpr ((ihα hα u').mp ((M'.mem_truthSet_iff).mp hu')))
            (hv'strict u' hu'v')
        exact hv'ng ((ihγ hγ v').mp ((M'.mem_truthSet_iff).mp (hsub hv'max')))
      exact iff_of_false hnotM' hnotM

/-- **Theorem (`lem:rearranged_countermodel_conditions`, `main.tex:594-603`, Appendix A
`main.tex:1753-1775`):**
If `M'` rearranges `M` via `prot` and satisfies conditions (i)–(iv), then `M' ⊭ φ`. -/
theorem rearranged_countermodel_conditions [DecidableEq Var] {φ : Formula Var}
    {M : PreferenceModel Var W} {M' : PreferenceModel Var W'} {prot : W' → W}
    (hrearr : M'.Rearranges M prot)
    (hi : ∃ v' : W', ¬M.Sat (prot v') φ)
    (hii : ∀ β, Formula.box β ∈ negBox φ M → ∃ v' : W', ¬M.Sat (prot v') β)
    (hiii : ∀ γ α, Formula.ob γ α ∈ negOb φ M →
      ∃ v' : W', prot v' ∈ M.maximalSet (M.truthSet α) ∧ ¬M.Sat (prot v') γ ∧
        ∀ u' : W', M'.strictPref u' v' → M.strictPref (prot u') (prot v'))
    (hiv : ∀ w' : W', ∀ γ α, Formula.ob γ α ∈ posOb φ M →
      (∃ u : W, M.strictPref u (prot w') ∧ M.Sat u α) →
      ∃ s' : W', M'.strictPref s' w' ∧ M.Sat (prot s') α) :
    ¬M'.Validates φ := by
  obtain ⟨v', hv'⟩ := hi
  intro hval
  have hiff := rearranged_subformula_sat_iff hrearr hii hiii hiv φ
    (Formula.self_mem_subformulas φ) v'
  exact hv' (hiff.mp ((M'.validates_iff).mp hval v'))

/-! ### Falsifying Worlds `Fal(φ, M)` -/

/-- Representative choice function `rep(S) ∈ S` for any nonempty set `S` (`main.tex:629`). -/
noncomputable def rep {α : Type*} {S : Set α} (h : S.Nonempty) : α :=
  h.some

/-- `rep(S)` belongs to `S`. -/
theorem rep_mem {α : Type*} {S : Set α} (h : S.Nonempty) : rep h ∈ S :=
  h.some_mem

/-- Representative falsifying worlds `Fal^□(φ, M)` for boxed subformulas (`main.tex:631-634`). -/
noncomputable def falBox [DecidableEq Var] (φ : Formula Var) (M : PreferenceModel Var W) :
    Finset W := by
  classical
  exact (negBox φ M).attach.image fun ⟨ψ, _⟩ =>
    if h : ∃ β, ψ = .box β ∧ ¬M.Validates (.box β) then
      have hne : (M.truthSet h.choose)ᶜ.Nonempty := by
        obtain ⟨w, hw⟩ := (M.not_validates_box_iff h.choose).mp h.choose_spec.2
        exact ⟨w, fun hm => hw ((M.mem_truthSet_iff).mp hm)⟩
      rep hne
    else
      M.nonempty.some

/-- Representative falsifying worlds `Fal^○(φ, M)` for obligation subformulas
(`main.tex:631-634`). -/
noncomputable def falOb [DecidableEq Var] (φ : Formula Var) (M : PreferenceModel Var W) :
    Finset W := by
  classical
  exact (negOb φ M).attach.image fun ⟨ψ, _⟩ =>
    if h : ∃ γ α, ψ = .ob γ α ∧ ¬M.Validates (.ob γ α) then
      let γ := h.choose
      let α := h.choose_spec.choose
      have hne : (M.maximalSet (M.truthSet α) \ M.truthSet γ).Nonempty := by
        obtain ⟨w, hw1, hw2⟩ := (M.not_validates_ob_iff γ α).mp h.choose_spec.choose_spec.2
        exact ⟨w, hw1, fun hm => hw2 ((M.mem_truthSet_iff).mp hm)⟩
      rep hne
    else
      M.nonempty.some

/-- The set `Fal(φ, M) = {rep(W \ ||φ||^M)} ∪ Fal^□(φ, M) ∪ Fal^○(φ, M)` of representative
falsifying worlds (`main.tex:631-634`). -/
noncomputable def fal [DecidableEq Var] (φ : Formula Var) (M : PreferenceModel Var W)
    (hM : ¬M.Validates φ) : Finset W := by
  classical
  have hne : (M.truthSet φ)ᶜ.Nonempty := by
    obtain ⟨w, hw⟩ := (M.not_validates_iff).mp hM
    exact ⟨w, fun hm => hw ((M.mem_truthSet_iff).mp hm)⟩
  exact insert (rep hne) (falBox φ M ∪ falOb φ M)

/-- `Fal(φ, M)` contains a world falsifying `φ`. -/
theorem exists_fal_not_sat [DecidableEq Var] {φ : Formula Var} {M : PreferenceModel Var W}
    (hM : ¬M.Validates φ) : ∃ v ∈ fal φ M hM, ¬M.Sat v φ := by
  classical
  have hne : (M.truthSet φ)ᶜ.Nonempty := by
    obtain ⟨w, hw⟩ := (M.not_validates_iff).mp hM
    exact ⟨w, fun hm => hw ((M.mem_truthSet_iff).mp hm)⟩
  refine ⟨rep hne, ?_, fun hsat => rep_mem hne ((M.mem_truthSet_iff).mpr hsat)⟩
  simp [fal]

/-- `Fal(φ, M)` is nonempty whenever `M ⊭ φ`. -/
theorem fal_nonempty [DecidableEq Var] {φ : Formula Var} {M : PreferenceModel Var W}
    (hM : ¬M.Validates φ) : (fal φ M hM).Nonempty := by
  obtain ⟨v, hv, _⟩ := exists_fal_not_sat hM
  exact ⟨v, hv⟩

/-- For every `□β ∈ Box⁻(φ, M)`, `Fal(φ, M)` contains a world falsifying `β`. -/
theorem exists_fal_not_sat_box [DecidableEq Var] {φ : Formula Var} {M : PreferenceModel Var W}
    (hM : ¬M.Validates φ) {β : Formula Var} (hβ : Formula.box β ∈ negBox φ M) :
    ∃ v ∈ fal φ M hM, ¬M.Sat v β := by
  classical
  have hEx : ∃ β', Formula.box β = Formula.box β' ∧ ¬M.Validates (.box β') :=
    ⟨β, rfl, (mem_negBox_iff.mp hβ).2⟩
  have hβeq : hEx.choose = β := by
    have := hEx.choose_spec.1
    injection this with h
    exact h.symm
  have hne : (M.truthSet hEx.choose)ᶜ.Nonempty := by
    obtain ⟨w, hw⟩ := (M.not_validates_box_iff hEx.choose).mp hEx.choose_spec.2
    exact ⟨w, fun hm => hw ((M.mem_truthSet_iff).mp hm)⟩
  let w : W := rep hne
  have hw_mem : w ∈ falBox φ M := by
    simp only [falBox, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨.box β, hβ, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true hEx)]
  have hw_not : ¬M.Sat w β := by
    have hm : w ∈ (M.truthSet hEx.choose)ᶜ := rep_mem hne
    rw [hβeq] at hm
    exact fun hsat => hm ((M.mem_truthSet_iff).mpr hsat)
  refine ⟨w, ?_, hw_not⟩
  simp [fal, hw_mem]

/-- For every `○(γ | α) ∈ Ob⁻(φ, M)`, `Fal(φ, M)` contains a world in `max(||α||^M) \ ||γ||^M`. -/
theorem exists_fal_not_sat_ob [DecidableEq Var] {φ : Formula Var} {M : PreferenceModel Var W}
    (hM : ¬M.Validates φ) {γ α : Formula Var} (hob : Formula.ob γ α ∈ negOb φ M) :
    ∃ v ∈ fal φ M hM, v ∈ M.maximalSet (M.truthSet α) ∧ ¬M.Sat v γ := by
  classical
  have hEx : ∃ γ' α', Formula.ob γ α = Formula.ob γ' α' ∧ ¬M.Validates (.ob γ' α') :=
    ⟨γ, α, rfl, (mem_negOb_iff.mp hob).2⟩
  have hγeq : hEx.choose = γ := by
    have := hEx.choose_spec.choose_spec.1
    injection this with h1 _
    exact h1.symm
  have hαeq : hEx.choose_spec.choose = α := by
    have := hEx.choose_spec.choose_spec.1
    injection this with _ h2
    exact h2.symm
  have hne : (M.maximalSet (M.truthSet hEx.choose_spec.choose) \
      M.truthSet hEx.choose).Nonempty := by
    obtain ⟨w, hw1, hw2⟩ :=
      (M.not_validates_ob_iff hEx.choose hEx.choose_spec.choose).mp hEx.choose_spec.choose_spec.2
    exact ⟨w, hw1, fun hm => hw2 ((M.mem_truthSet_iff).mp hm)⟩
  let w : W := rep hne
  have hw_mem : w ∈ falOb φ M := by
    simp only [falOb, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    refine ⟨.ob γ α, hob, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true hEx)]
  have hw_spec : w ∈ M.maximalSet (M.truthSet hEx.choose_spec.choose) \ M.truthSet hEx.choose :=
    rep_mem hne
  have hw_max : w ∈ M.maximalSet (M.truthSet α) := hαeq ▸ hw_spec.1
  have hw_ng : ¬M.Sat w γ := fun hsat => (hγeq ▸ hw_spec.2) ((M.mem_truthSet_iff).mpr hsat)
  refine ⟨w, ?_, hw_max, hw_ng⟩
  simp [fal, hw_mem]

/-- The number of falsifying worlds is at most the formula size: `|Fal(φ, M)| ≤ |φ|`. -/
theorem card_fal_le_size [DecidableEq Var] {φ : Formula Var} {M : PreferenceModel Var W}
    (hM : ¬M.Validates φ) : (fal φ M hM).card ≤ φ.size := by
  classical
  have hdisj : Disjoint (negBox φ M) (negOb φ M) := by
    rw [Finset.disjoint_left]
    intro ψ h1 h2
    simp only [negBox, negOb, Finset.mem_filter] at h1 h2
    obtain ⟨β, rfl, _⟩ := h1.2
    obtain ⟨γ, α, h, _⟩ := h2.2
    cases h
  have hsub : negBox φ M ∪ negOb φ M ⊆ φ.subformulas.filter (fun ψ => ψ.isModal = true) := by
    intro ψ hψ
    simp only [Finset.mem_union, negBox, negOb, Finset.mem_filter] at hψ
    simp only [Finset.mem_filter]
    rcases hψ with ⟨h1, β, rfl, _⟩ | ⟨h1, γ, α, rfl, _⟩
    · exact ⟨h1, rfl⟩
    · exact ⟨h1, rfl⟩
  have hcard_box : (falBox φ M).card ≤ (negBox φ M).card := by
    simpa [falBox] using Finset.card_image_le (s := (negBox φ M).attach)
  have hcard_ob : (falOb φ M).card ≤ (negOb φ M).card := by
    simpa [falOb] using Finset.card_image_le (s := (negOb φ M).attach)
  have hcard_union : (negBox φ M).card + (negOb φ M).card < φ.size := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans_lt (Formula.card_modal_subformulas_lt_size φ)
  have h1 : (fal φ M hM).card ≤ (falBox φ M ∪ falOb φ M).card + 1 := Finset.card_insert_le _ _
  have h2 : (falBox φ M ∪ falOb φ M).card ≤ (falBox φ M).card + (falOb φ M).card :=
    Finset.card_union_le _ _
  omega

/-! ### Blocks (`main.tex:640-656`) -/

/-- A *block* on worlds `W` is a subset `worlds ⊆ W` equipped with a binary relation `pref`
(`main.tex:640-641`). -/
@[ext]
structure Block (W : Type v) where
  /-- The subset of worlds contained in this block. -/
  worlds : Set W
  /-- The internal preference relation `⪰_U` of this block. -/
  pref : W → W → Prop

namespace Block

/-- The strict internal preference relation `≻_U` of a block. -/
def strictPref (B : Block W) (w₁ w₂ : W) : Prop :=
  B.pref w₁ w₂ ∧ ¬B.pref w₂ w₁

theorem strictPref_iff (B : Block W) {w₁ w₂ : W} :
    B.strictPref w₁ w₂ ↔ B.pref w₁ w₂ ∧ ¬B.pref w₂ w₁ := Iff.rfl

/-- Antichain block `antichain(U) = ⟨U, ∅⟩` (`main.tex:644`). -/
def antichain (U : Set W) : Block W where
  worlds := U
  pref _ _ := False

/-- Chain block `chain(S)` for a finite ordered list `S = [w₁, …, wₙ]` of worlds, with
`wᵢ ⪰^{ch} wⱼ ↔ i ≤ j` (`main.tex:645`). -/
def chain (S : List W) : Block W where
  worlds := { w | w ∈ S }
  pref w₁ w₂ := ∃ i j : ℕ, i ≤ j ∧ S[i]? = some w₁ ∧ S[j]? = some w₂

/-- Clique block `clique(U) = ⟨U, U × U⟩` (`main.tex:646`). -/
def clique (U : Set W) : Block W where
  worlds := U
  pref w₁ w₂ := w₁ ∈ U ∧ w₂ ∈ U

theorem antichain_worlds (U : Set W) : (antichain U).worlds = U :=
  Set.ext fun _ => Iff.rfl

theorem antichain_pref (U : Set W) (w₁ w₂ : W) : (antichain U).pref w₁ w₂ ↔ False := Iff.rfl

theorem chain_worlds (S : List W) : (chain S).worlds = { w | w ∈ S } :=
  Set.ext fun _ => Iff.rfl

theorem chain_pref_iff (S : List W) {w₁ w₂ : W} :
    (chain S).pref w₁ w₂ ↔ ∃ i j : ℕ, i ≤ j ∧ S[i]? = some w₁ ∧ S[j]? = some w₂ := Iff.rfl

theorem clique_worlds (U : Set W) : (clique U).worlds = U :=
  Set.ext fun _ => Iff.rfl

theorem clique_pref_iff (U : Set W) {w₁ w₂ : W} :
    (clique U).pref w₁ w₂ ↔ w₁ ∈ U ∧ w₂ ∈ U := Iff.rfl

/-- Strict preference in a duplicate-free chain corresponds to strictly earlier list position. -/
theorem chain_strictPref_iff {S : List W} (hnd : S.Nodup) {w₁ w₂ : W} :
    (chain S).strictPref w₁ w₂ ↔ ∃ i j : ℕ, i < j ∧ S[i]? = some w₁ ∧ S[j]? = some w₂ := by
  constructor
  · rintro ⟨⟨i, j, hij, hi, hj⟩, hnot⟩
    refine ⟨i, j, lt_of_le_of_ne hij ?_, hi, hj⟩
    rintro rfl
    exact hnot ⟨i, i, le_rfl, hj, hi⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨⟨i, j, hij.le, hi, hj⟩, ?_⟩
    rintro ⟨i', j', hi'j', hi', hj'⟩
    have hi_eq : j' = i := by
      have hi1 : i < S.length := by
        by_contra h
        rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hi
        cases hi
      have hj1 : j' < S.length := by
        by_contra h
        rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj'
        cases hj'
      have hget : S[j'] = S[i] := by
        have h1 : some S[j'] = some w₁ := by rw [← List.getElem?_eq_getElem hj1]; exact hj'
        have h2 : some S[i] = some w₁ := by rw [← List.getElem?_eq_getElem hi1]; exact hi
        exact Option.some.inj (h1.trans h2.symm)
      exact (List.Nodup.getElem_inj_iff hnd).mp hget
    have hj_eq : i' = j := by
      have hj1 : j < S.length := by
        by_contra h
        rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj
        cases hj
      have hi1 : i' < S.length := by
        by_contra h
        rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hi'
        cases hi'
      have hget : S[i'] = S[j] := by
        have h1 : some S[i'] = some w₂ := by rw [← List.getElem?_eq_getElem hi1]; exact hi'
        have h2 : some S[j] = some w₂ := by rw [← List.getElem?_eq_getElem hj1]; exact hj
        exact Option.some.inj (h1.trans h2.symm)
      exact (List.Nodup.getElem_inj_iff hnd).mp hget
    omega

/-- In a duplicate-free chain, internal preference `⪰^{ch}` is transitive. -/
theorem chain_pref_trans {S : List W} (hnd : S.Nodup) {w₁ w₂ w₃ : W}
    (h₁₂ : (chain S).pref w₁ w₂) (h₂₃ : (chain S).pref w₂ w₃) :
    (chain S).pref w₁ w₃ := by
  obtain ⟨i, j, hij, hi, hj⟩ := h₁₂
  obtain ⟨j', k, hj'k, hj', hk⟩ := h₂₃
  have hjeq : j = j' := by
    have hj1 : j < S.length := by
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj; cases hj
    have hj2 : j' < S.length := by
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj'; cases hj'
    have hget : S[j] = S[j'] := by
      have h1 : some S[j] = some w₂ := by rw [← List.getElem?_eq_getElem hj1]; exact hj
      have h2 : some S[j'] = some w₂ := by rw [← List.getElem?_eq_getElem hj2]; exact hj'
      exact Option.some.inj (h1.trans h2.symm)
    exact (List.Nodup.getElem_inj_iff hnd).mp hget
  exact ⟨i, k, hij.trans (hjeq ▸ hj'k), hi, hk⟩

/-- In a duplicate-free chain, internal preference `⪰^{ch}` is antisymmetric. -/
theorem chain_pref_antisymm {S : List W} (hnd : S.Nodup) {w₁ w₂ : W}
    (h₁₂ : (chain S).pref w₁ w₂) (h₂₁ : (chain S).pref w₂ w₁) : w₁ = w₂ := by
  obtain ⟨i, j, hij, hi, hj⟩ := h₁₂
  obtain ⟨j', i', hj'i', hj', hi'⟩ := h₂₁
  have h1 : i = i' := by
    have hi1 : i < S.length := by
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hi; cases hi
    have hi2 : i' < S.length := by
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hi'; cases hi'
    have hget : S[i] = S[i'] := by
      have ha : some S[i] = some w₁ := by rw [← List.getElem?_eq_getElem hi1]; exact hi
      have hb : some S[i'] = some w₁ := by rw [← List.getElem?_eq_getElem hi2]; exact hi'
      exact Option.some.inj (ha.trans hb.symm)
    exact (List.Nodup.getElem_inj_iff hnd).mp hget
  have h2 : j = j' := by
    have hj1 : j < S.length := by
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj; cases hj
    have hj2 : j' < S.length := by
      by_contra h; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hj'; cases hj'
    have hget : S[j] = S[j'] := by
      have ha : some S[j] = some w₂ := by rw [← List.getElem?_eq_getElem hj1]; exact hj
      have hb : some S[j'] = some w₂ := by rw [← List.getElem?_eq_getElem hj2]; exact hj'
      exact Option.some.inj (ha.trans hb.symm)
    exact (List.Nodup.getElem_inj_iff hnd).mp hget
  have heq : i = j := by omega
  subst heq
  exact Option.some.inj (hi.symm.trans hj)

/-- In any chain, internal preference `⪰^{ch}` is total on its worlds. -/
theorem chain_pref_total {S : List W} {w₁ w₂ : W}
    (h₁ : w₁ ∈ (chain S).worlds) (h₂ : w₂ ∈ (chain S).worlds) :
    (chain S).pref w₁ w₂ ∨ (chain S).pref w₂ w₁ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
  rcases le_total i j with hij | hji
  · exact Or.inl ⟨i, j, hij, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj⟩
  · exact Or.inr ⟨j, i, hji, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hi⟩

/-! ### Block Compatibility Properties (`main.tex:676-684`) -/

/-- A block `⟨U, ⪰_U⟩` is *flat* when `w₁ ⊁_U w₂` for all `w₁, w₂ ∈ U` (`main.tex:678`). -/
def IsFlat (B : Block W) : Prop :=
  ∀ w₁ ∈ B.worlds, ∀ w₂ ∈ B.worlds, ¬B.strictPref w₁ w₂

/-- Block `B'` is *(iii)-suitable* for `B` when `W(B') ⊆ Bet_≻(w)` for all `w ∈ W(B)`
(`main.tex:680`). -/
def IsIIISuitable (M : PreferenceModel Var W) (B' B : Block W) : Prop :=
  ∀ w ∈ B.worlds, B'.worlds ⊆ M.betterThan w

/-- Block `⟨U, ⪰_U⟩` is *(iv)-safe* when for every `w ∈ U` and every
`α ∈ SatF_M(Bet_≻(w)) ∩ Cond(φ)` there exists `w' ∈ U` with `w' ≻_U w` and `M, w' ⊨ α`
(`main.tex:681`). -/
def IsIVSafe [DecidableEq Var] (M : PreferenceModel Var W) (φ : Formula Var) (B : Block W) :
    Prop :=
  ∀ w ∈ B.worlds, ∀ α ∈ φ.conds, α ∈ M.satFormulas (M.betterThan w) →
    ∃ w' ∈ B.worlds, B.strictPref w' w ∧ M.Sat w' α

/-- Block `B'` *(iv)-covers* `B` when `SatF_M(Bet_≻(w)) ∩ Cond(φ) ⊆ SatF_M(W(B'))` for all
`w ∈ W(B)` (`main.tex:682`). -/
def IVCovers [DecidableEq Var] (M : PreferenceModel Var W) (φ : Formula Var)
    (B' B : Block W) : Prop :=
  ∀ w ∈ B.worlds, ∀ α ∈ φ.conds, α ∈ M.satFormulas (M.betterThan w) →
    α ∈ M.satFormulas B'.worlds

theorem isIIISuitable_iff (M : PreferenceModel Var W) {B' B : Block W} :
    B'.IsIIISuitable M B ↔ ∀ w ∈ B.worlds, B'.worlds ⊆ M.betterThan w := Iff.rfl

theorem isIVSafe_iff [DecidableEq Var] (M : PreferenceModel Var W) (φ : Formula Var)
    {B : Block W} :
    B.IsIVSafe M φ ↔ ∀ w ∈ B.worlds, ∀ α ∈ φ.conds, α ∈ M.satFormulas (M.betterThan w) →
      ∃ w' ∈ B.worlds, B.strictPref w' w ∧ M.Sat w' α := Iff.rfl

theorem ivCovers_iff [DecidableEq Var] (M : PreferenceModel Var W) (φ : Formula Var)
    {B' B : Block W} :
    B'.IVCovers M φ B ↔ ∀ w ∈ B.worlds, ∀ α ∈ φ.conds, α ∈ M.satFormulas (M.betterThan w) →
      α ∈ M.satFormulas B'.worlds := Iff.rfl

/-- Every antichain block is flat. -/
theorem isFlat_antichain (U : Set W) : (antichain U).IsFlat :=
  fun _ _ _ _ h => h.1

/-- Every clique block is flat. -/
theorem isFlat_clique (U : Set W) : (clique U).IsFlat :=
  fun _ h₁ _ h₂ h => h.2 ⟨h₂, h₁⟩

end Block

/-! ### Composite Constructions (`main.tex:661-669`) -/

/-- A *composite construction* on worlds `W` with label type `L` consists of a binary preference
relation `labelPref` (`⪰_L`) on labels and a block labeling `labeling : L → Block W`
(`main.tex:661-662`). -/
@[ext]
structure CompositeConstruction (W : Type v) (L : Type w) where
  /-- Preference relation `⪰_L` on block labels. -/
  labelPref : L → L → Prop
  /-- Mapping each label to a block of worlds from `W`. -/
  labeling : L → Block W

/-- A world `(l, w)` in the model generated by a composite construction `C`: a label `l ∈ L`
together with a world `w ∈ W(B(l))` (`main.tex:665`). -/
@[ext]
structure GenWorld {L : Type w} (C : CompositeConstruction W L) where
  /-- The block label `l ∈ L`. -/
  label : L
  /-- The underlying prototype world `w ∈ W(B(l))`. -/
  world : W
  /-- Membership witness `w ∈ W(B(l))`. -/
  mem : world ∈ (C.labeling label).worlds

namespace CompositeConstruction

variable {L : Type w}

/-- The strict preference relation `≻_L` on block labels. -/
def labelStrictPref (C : CompositeConstruction W L) (l₁ l₂ : L) : Prop :=
  C.labelPref l₁ l₂ ∧ ¬C.labelPref l₂ l₁

theorem labelStrictPref_iff (C : CompositeConstruction W L) {l₁ l₂ : L} :
    C.labelStrictPref l₁ l₂ ↔ C.labelPref l₁ l₂ ∧ ¬C.labelPref l₂ l₁ := Iff.rfl

/-- The preference model `gen(C) = ⟨W^{gen}, ⪰^{gen}, V^{gen}⟩` generated by a composite
construction `C` on `M` (`main.tex:663-668`, literal disjunction). -/
def gen (C : CompositeConstruction W L) (M : PreferenceModel Var W)
    (hne : Nonempty (GenWorld C)) : PreferenceModel Var (GenWorld C) where
  pref x y := C.labelPref x.label y.label ∨
    (x.label = y.label ∧ (C.labeling x.label).pref x.world y.world)
  val a := { p | p.world ∈ M.val a }
  nonempty := hne

theorem gen_pref_iff (C : CompositeConstruction W L) (M : PreferenceModel Var W)
    (hne : Nonempty (GenWorld C)) {x y : GenWorld C} :
    (C.gen M hne).pref x y ↔
      C.labelPref x.label y.label ∨
        (x.label = y.label ∧ (C.labeling x.label).pref x.world y.world) := Iff.rfl

/-- `gen(C)` rearranges `M` with prototype map `GenWorld.world` (`main.tex:916`). -/
theorem gen_rearranges (C : CompositeConstruction W L) (M : PreferenceModel Var W)
    (hne : Nonempty (GenWorld C)) :
    (C.gen M hne).Rearranges M GenWorld.world :=
  fun _ _ => Iff.rfl

/-- Strict preference in `gen(C)` between distinct labels coincides with `≻_L`. -/
theorem gen_strictPref_of_ne (C : CompositeConstruction W L) (M : PreferenceModel Var W)
    (hne : Nonempty (GenWorld C)) {x y : GenWorld C} (hxy : x.label ≠ y.label) :
    (C.gen M hne).strictPref x y ↔ C.labelStrictPref x.label y.label := by
  rw [PreferenceModel.strictPref_iff, labelStrictPref_iff, gen_pref_iff, gen_pref_iff]
  simp only [hxy, hxy.symm, false_and, or_false]

/-- Strict preference in `gen(C)` within the same label `l` holds iff `¬(l ⪰_L l)` and
`x.world ≻_{B(l)} y.world`. -/
theorem gen_strictPref_of_eq (C : CompositeConstruction W L) (M : PreferenceModel Var W)
    (hne : Nonempty (GenWorld C)) {x y : GenWorld C} (hxy : x.label = y.label) :
    (C.gen M hne).strictPref x y ↔
      ¬C.labelPref x.label x.label ∧ (C.labeling x.label).strictPref x.world y.world := by
  rw [PreferenceModel.strictPref_iff, gen_pref_iff, gen_pref_iff]
  simp only [Block.strictPref, hxy, true_and]
  tauto

/-- Equivalence between `GenWorld C` and the sigma type `(l : L) × (C.labeling l).worlds`,
useful for finiteness and cardinality bounds. -/
def genWorldEquivSigma (C : CompositeConstruction W L) :
    GenWorld C ≃ (l : L) × { w : W // w ∈ (C.labeling l).worlds } where
  toFun p := ⟨p.label, ⟨p.world, p.mem⟩⟩
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end CompositeConstruction

/-! ### Theorem `lem:composite_countermodel_conditions` and Counterexample -/

/-- **Theorem (`lem:composite_countermodel_conditions`, `main.tex:903-914`, sharpened with
`Irreflexive C.labelPref`):**
Let `M ⊭ φ` and `C = ⟨L, ⪰_L, B⟩` be a composite construction on `M` whose block relation `⪰_L`
is irreflexive. If conditions (a) and (b) hold, then `gen(C)` is nonempty and `gen(C) ⊭ φ`.

Note: See `composite_countermodel_conditions_counterexample` below and `README.md`
(`## Formalization Notes`) for a counterexample showing that the irreflexivity hypothesis
`∀ l, ¬C.labelPref l l` is required under the literal disjunction of `main.tex:666`. -/
theorem composite_countermodel_conditions [DecidableEq Var] {L : Type w} {φ : Formula Var}
    {M : PreferenceModel Var W} (hM : ¬M.Validates φ) (C : CompositeConstruction W L)
    (hirrefl : ∀ l : L, ¬C.labelPref l l)
    (ha : ∀ v ∈ fal φ M hM, ∃ b : L,
      v ∈ (C.labeling b).worlds ∧ (C.labeling b).IsFlat ∧
      ∀ b' : L, C.labelStrictPref b' b → (C.labeling b').IsIIISuitable M (C.labeling b))
    (hb : ∀ b : L, (C.labeling b).IsIVSafe M φ ∨
      ∃ b' : L, C.labelStrictPref b' b ∧ (C.labeling b').IVCovers M φ (C.labeling b)) :
    ∃ hne : Nonempty (GenWorld C), ¬(C.gen M hne).Validates φ := by
  obtain ⟨v₀, hv₀_fal, hv₀_nsat⟩ := exists_fal_not_sat hM
  obtain ⟨b₀, hb₀_mem, _, _⟩ := ha v₀ hv₀_fal
  have hne : Nonempty (GenWorld C) := ⟨⟨b₀, v₀, hb₀_mem⟩⟩
  refine ⟨hne, rearranged_countermodel_conditions (C.gen_rearranges M hne) ?_ ?_ ?_ ?_⟩
  · -- Condition (i)
    exact ⟨⟨b₀, v₀, hb₀_mem⟩, hv₀_nsat⟩
  · -- Condition (ii)
    intro β hβ
    obtain ⟨v, hv_fal, hv_nsat⟩ := exists_fal_not_sat_box hM hβ
    obtain ⟨bv, hbv_mem, _, _⟩ := ha v hv_fal
    exact ⟨⟨bv, v, hbv_mem⟩, hv_nsat⟩
  · -- Condition (iii)
    intro γ α hob
    obtain ⟨v, hv_fal, hv_max, hv_ng⟩ := exists_fal_not_sat_ob hM hob
    obtain ⟨bv, hbv_mem, hbv_flat, hbv_suit⟩ := ha v hv_fal
    refine ⟨⟨bv, v, hbv_mem⟩, hv_max, hv_ng, ?_⟩
    intro u' hu'
    by_cases hlbl : u'.label = bv
    · have hst := (C.gen_strictPref_of_eq M hne hlbl).mp hu'
      rw [hlbl] at hst
      exact absurd hst.2 (hbv_flat u'.world (hlbl ▸ u'.mem) v hbv_mem)
    · have hlbl_st : C.labelStrictPref u'.label bv :=
        (C.gen_strictPref_of_ne M hne hlbl).mp hu'
      exact (M.mem_betterThan_iff).mp (hbv_suit u'.label hlbl_st v hbv_mem u'.mem)
  · -- Condition (iv)
    intro w' γ α hpos ⟨u, hu_st, hu_sat⟩
    have hα_cond : α ∈ φ.conds :=
      Formula.mem_conds_iff.mpr ⟨γ, (mem_posOb_iff.mp hpos).1⟩
    have hα_sat : α ∈ M.satFormulas (M.betterThan w'.world) :=
      (M.mem_satFormulas_iff).mpr ⟨u, (M.mem_betterThan_iff).mpr hu_st, hu_sat⟩
    rcases hb w'.label with hsafe | ⟨b', hb'_st, hcov⟩
    · obtain ⟨u₀, hu₀_mem, hu₀_st, hu₀_sat⟩ := hsafe w'.world w'.mem α hα_cond hα_sat
      refine ⟨⟨w'.label, u₀, hu₀_mem⟩, ?_, hu₀_sat⟩
      exact (C.gen_strictPref_of_eq M hne (x := ⟨w'.label, u₀, hu₀_mem⟩) (y := w') rfl).mpr
        ⟨hirrefl w'.label, hu₀_st⟩
    · obtain ⟨u₀, hu₀_mem, hu₀_sat⟩ :=
        (M.mem_satFormulas_iff).mp (hcov w'.world w'.mem α hα_cond hα_sat)
      have hne_lbl : b' ≠ w'.label := fun heq => hb'_st.2 (heq ▸ hb'_st.1)
      refine ⟨⟨b', u₀, hu₀_mem⟩, ?_, hu₀_sat⟩
      exact (C.gen_strictPref_of_ne M hne hne_lbl).mpr hb'_st

/-- **Counterexample to unguarded `lem:composite_countermodel_conditions`
(`main.tex:666,903-914`):**
There exist a formula `φ`, a 3-world `G`-countermodel `M` (hence an `E`-, `F`-, `F+(CM)`-, and
`G`-countermodel), and a composite construction `C` on `M` satisfying hypotheses (a) and (b) of
`lem:composite_countermodel_conditions` (with a reflexive self-loop in `C.labelPref`), such that
the generated model `gen(C)` of `main.tex:666` validates `φ`. -/
theorem composite_countermodel_conditions_counterexample :
    ∃ (φ : Formula ℕ) (M : PreferenceModel ℕ (Fin 3)) (hM : ¬M.Validates φ)
      (C : CompositeConstruction (Fin 3) (Fin 2)) (hne : Nonempty (GenWorld C)),
      M.SatisfiesLogic .G ∧
      (∀ v ∈ fal φ M hM, ∃ b : Fin 2,
        v ∈ (C.labeling b).worlds ∧ (C.labeling b).IsFlat ∧
        ∀ b' : Fin 2, C.labelStrictPref b' b → (C.labeling b').IsIIISuitable M (C.labeling b)) ∧
      (∀ b : Fin 2, (C.labeling b).IsIVSafe M φ ∨
        ∃ b' : Fin 2, C.labelStrictPref b' b ∧ (C.labeling b').IVCovers M φ (C.labeling b)) ∧
      (C.gen M hne).Validates φ := by
  -- Formula `φ = ○(1 | 0) → 2`, i.e., `¬(○(1 | 0) ∧ ¬2)`.
  let φ : Formula ℕ := Formula.imp (.ob (.var 1) (.var 0)) (.var 2)
  -- 3-world linear G-model `2 ≻ 1 ≻ 0` with `V(0) = {0,1,2}`, `V(1) = {2}`, `V(2) = {1,2}`.
  let M : PreferenceModel ℕ (Fin 3) :=
    { pref := fun a b => b.val ≤ a.val
      val := fun x =>
        if x = 0 then Set.univ
        else if x = 1 then {2}
        else if x = 2 then {1, 2}
        else ∅
      nonempty := ⟨0⟩ }
  have hM_trans : M.IsTransitive :=
    (M.isTransitive_iff).mpr fun _ _ _ h1 h2 => le_trans h2 h1
  have hM_total : M.IsTotal :=
    (M.isTotal_iff).mpr fun a b => le_total b.val a.val
  have hM_G : M.SatisfiesLogic .G :=
    (M.satisfiesLogic_G).mpr
      ⟨PreferenceModel.isSmooth_of_finite_transitive hM_trans, hM_trans, hM_total⟩
  have hM_strict : ∀ a b : Fin 3, M.strictPref a b ↔ b.val < a.val := by
    intro a b
    rw [M.strictPref_iff]
    change b.val ≤ a.val ∧ ¬(a.val ≤ b.val) ↔ b.val < a.val
    omega
  have hM_ob : M.Validates (.ob (.var 1) (.var 0)) := by
    rw [M.validates_ob_iff]
    intro w hw
    have hw_spec := (M.mem_maximalSet_iff).mp hw
    have hw2 : w = 2 := by
      by_contra hne
      have hlt : w.val < (2 : Fin 3).val := by omega
      have h2_mem : (2 : Fin 3) ∈ M.truthSet (.var 0) :=
        (M.mem_truthSet_iff).mpr (by simp [PreferenceModel.sat_var, M])
      exact hw_spec.2 2 h2_mem ((hM_strict 2 w).mpr hlt)
    subst hw2
    exact (M.mem_truthSet_iff).mpr (by simp [PreferenceModel.sat_var, M])
  have hM_not_val : ¬M.Validates φ := by
    intro h
    have h0 := (M.validates_iff).mp h 0
    simp only [φ, PreferenceModel.sat_imp] at h0
    have h2 : M.Sat 0 (.var 2) := h0 ((M.validates_iff).mp hM_ob 0)
    simp [PreferenceModel.sat_var, M] at h2
  -- Show `Fal(φ, M) = {0}`.
  have hfal_eq : fal φ M hM_not_val = {0} := by
    have hnegBox_empty : negBox φ M = ∅ := by
      ext ψ
      simp only [Finset.notMem_empty, iff_false]
      intro h
      classical
      simp only [negBox, Finset.mem_filter] at h
      obtain ⟨hsub, β, rfl, _⟩ := h
      simp [φ, Formula.imp_eq] at hsub
    have hnegOb_empty : negOb φ M = ∅ := by
      ext ψ
      simp only [Finset.notMem_empty, iff_false]
      intro h
      classical
      simp only [negOb, Finset.mem_filter] at h
      obtain ⟨hsub, γ, α, rfl, hnot⟩ := h
      simp only [φ, Formula.imp_eq, Formula.subformulas_neg, Formula.subformulas_and,
        Formula.subformulas_ob, Formula.subformulas_var, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton, reduceCtorEq, false_or, or_false, Formula.ob.injEq] at hsub
      rcases hsub with ⟨rfl, rfl⟩
      exact hnot hM_ob
    have hfalBox_empty : falBox φ M = ∅ := by
      classical
      simp [falBox, hnegBox_empty]
    have hfalOb_empty : falOb φ M = ∅ := by
      classical
      simp [falOb, hnegOb_empty]
    have hcompl_eq : (M.truthSet φ)ᶜ = {0} := by
      ext w
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, M.mem_truthSet_iff]
      simp only [φ, PreferenceModel.sat_imp, not_imp]
      constructor
      · rintro ⟨_, hw2⟩
        simp only [PreferenceModel.sat_var, M, OfNat.ofNat_ne_zero, ↓reduceIte,
          OfNat.ofNat_ne_one, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw2
        omega
      · rintro rfl
        refine ⟨(M.validates_iff).mp hM_ob 0, ?_⟩
        simp [PreferenceModel.sat_var, M]
    have hne_c : (M.truthSet φ)ᶜ.Nonempty := ⟨0, by rw [hcompl_eq]; rfl⟩
    have hrep0 : rep hne_c = 0 := by
      have hm : rep hne_c ∈ ({0} : Set (Fin 3)) := hcompl_eq ▸ rep_mem hne_c
      exact Set.mem_singleton_iff.mp hm
    classical
    simp only [fal, hfalBox_empty, hfalOb_empty, Finset.union_empty]
    rw [hrep0]
    rfl
  -- Composite construction: label `0 ↦ antichain {0}`, label `1 ↦ chain [2, 1]`,
  -- with `1 ⪰_L 0` AND reflexive loop `1 ⪰_L 1`.
  let C : CompositeConstruction (Fin 3) (Fin 2) :=
    { labelPref := fun a _ => a = 1
      labeling := fun
        | 0 => Block.antichain {0}
        | 1 => Block.chain [2, 1] }
  have hlbl_strict : ∀ a b : Fin 2, C.labelStrictPref a b ↔ a = 1 ∧ b = 0 := by
    intro a b
    rw [C.labelStrictPref_iff]
    fin_cases a <;> fin_cases b <;> simp [C]
  have hne : Nonempty (GenWorld C) := ⟨⟨0, 0, by simp [C, Block.antichain_worlds]⟩⟩
  refine ⟨φ, M, hM_not_val, C, hne, hM_G, ?_, ?_, ?_⟩
  · -- Condition (a)
    intro v hv
    rw [hfal_eq, Finset.mem_singleton] at hv
    subst hv
    refine ⟨0, by simp [C, Block.antichain_worlds], Block.isFlat_antichain _, ?_⟩
    intro b' hb'
    obtain ⟨rfl, _⟩ := (hlbl_strict b' 0).mp hb'
    intro w hw u hu
    simp only [C, Block.antichain_worlds, Set.mem_singleton_iff] at hw
    subst hw
    simp only [C, Block.chain_worlds, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rw [M.mem_betterThan_iff, hM_strict]
    rcases hu with rfl | rfl <;> decide
  · -- Condition (b)
    intro b
    fin_cases b
    · -- Block 0 is (iv)-covered by block 1 (`1 ≻_L 0`).
      refine Or.inr ⟨1, (hlbl_strict 1 0).mpr ⟨rfl, rfl⟩, ?_⟩
      intro w _ α hα _
      have hα0 : α = .var 0 := by
        simpa [φ, Formula.imp_eq] using hα
      subst hα0
      exact (M.mem_satFormulas_iff).mpr
        ⟨2, by simp [C, Block.chain_worlds], by simp [PreferenceModel.sat_var, M]⟩
    · -- Block 1 = chain [2, 1] is (iv)-safe.
      refine Or.inl ?_
      intro w hw α hα hsat
      obtain ⟨u, hu_bet, _⟩ := (M.mem_satFormulas_iff).mp hsat
      have hu_st : M.strictPref u w := (M.mem_betterThan_iff).mp hu_bet
      have hα0 : α = .var 0 := by
        simpa [φ, Formula.imp_eq] using hα
      subst hα0
      simp only [C, Block.chain_worlds, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl
      · exfalso
        have hlt := (hM_strict u 2).mp hu_st
        omega
      · refine ⟨2, by simp [C, Block.chain_worlds], ?_, by simp [PreferenceModel.sat_var, M]⟩
        have hnd : ([2, 1] : List (Fin 3)).Nodup := by decide
        exact (Block.chain_strictPref_iff hnd).mpr ⟨0, 1, by omega, rfl, rfl⟩
  · -- Yet `gen(C) ⊨ φ`, because `1 ⪰_L 1` collapses `chain [2, 1]` into a clique!
    rw [PreferenceModel.validates_iff]
    intro x
    simp only [φ, PreferenceModel.sat_imp, PreferenceModel.sat_ob_iff]
    intro hob
    exfalso
    let y : GenWorld C := ⟨1, 1, by simp [C, Block.chain_worlds]⟩
    have hy_max : y ∈ (C.gen M hne).maximalSet ((C.gen M hne).truthSet (.var 0)) := by
      rw [PreferenceModel.mem_maximalSet_iff]
      refine ⟨(PreferenceModel.mem_truthSet_iff _).mpr ?_, ?_⟩
      · rw [PreferenceModel.sat_var]
        change y.world ∈ M.val 0
        simp [M]
      · intro u _ huy
        by_cases hlbl : u.label = 1
        · have hst := (C.gen_strictPref_of_eq M hne hlbl).mp huy
          exact hst.1 (by simp [C, hlbl])
        · have hst := (C.gen_strictPref_of_ne M hne hlbl).mp huy
          have h1 := (hlbl_strict u.label 1).mp hst
          exact absurd h1.2 (by decide)
    have hy_sat1 : (C.gen M hne).Sat y (.var 1) :=
      (PreferenceModel.mem_truthSet_iff _).mp (hob hy_max)
    rw [PreferenceModel.sat_var] at hy_sat1
    change y.world ∈ M.val 1 at hy_sat1
    simp [M, y] at hy_sat1

end Papers.arxiv_2404_18205
