module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eden Frenkel, Tej Chajed, Oded Padon,
   Sharon Shoham, "Efficient Implementation of an Abstract Domain of Quantified First-Order
   Formulas", arXiv:2405.10308, https://arxiv.org/abs/2405.10308. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10308.Defs

/-!
# Syntactic Subsumption for Bounded First-Order Languages

This module formalizes Section 3.2 (Definition 2 `def:subsumption` in `main.tex:471-506` and
Theorem 1 `thm:subsumption` in `main.tex:536-539`) of Eden Frenkel, Tej Chajed, Oded Padon,
and Sharon Shoham, *Efficient Implementation of an Abstract Domain of Quantified First-Order
Formulas* (`arXiv:2405.10308`).

## Main definitions

- `BoundedLang.Subsumes`: the syntactic subsumption relation `⊑_L` defined inductively on `L`.
- `BoundedLang.SubsumesEquiv`: subsumption-equivalence `φ ≡_⊑ ψ ↔ φ ⊑_L ψ ∧ ψ ⊑_L φ`.

## Main results

- `BoundedLang.subsumes_permAct`: subsumption is invariant under free-variable permutations.
- `BoundedLang.subsumes_refl` and `BoundedLang.subsumes_trans`: `⊑_L` is a preorder.
- `BoundedLang.subsumes_entails`: `φ ⊑_L ψ → φ ⊨ ψ`.
- `BoundedLang.bot_subsumes`: `⊥_L ⊑_L φ` for every `φ : L.Form`.
- `BoundedLang.thm_subsumption`: bundled statement of Theorem 1 (`thm:subsumption`).
-/

public section

namespace Papers.arxiv_2405_10308

open FirstOrder

universe u v w s

namespace BoundedLang

variable {Sig : FirstOrder.Language.{u, v}} {V : Type w} [DecidableEq V]

/-- Definition 2 (Subsumption, `def:subsumption` in `main.tex:471-506`).
Inductive syntactic subsumption relation `φ ⊑_L ψ` on formulas of a bounded first-order
language `L`. -/
@[expose] def Subsumes : ∀ {bv : Finset V} (L : BoundedLang Sig V bv), L.Form → L.Form → Prop
  | _, .base _ _ _, φ, ψ => φ.val = ⊥ ∨ φ = ψ
  | _, .orBin L₁ L₂, φ, ψ => L₁.Subsumes φ.left ψ.left ∧ L₂.Subsumes φ.right ψ.right
  | _, .andBin L₁ L₂, φ, ψ => L₁.Subsumes φ.left ψ.left ∧ L₂.Subsumes φ.right ψ.right
  | _, .orK _ L, φ, ψ =>
      ∃ m : Fin φ.disjuncts.length → Fin ψ.disjuncts.length,
        Function.Injective m ∧
        ∀ i : Fin φ.disjuncts.length, L.Subsumes (φ.disjuncts[i]) (ψ.disjuncts[m i])
  | _, .andOmega L, φ, ψ =>
      ∃ m : Fin ψ.conjuncts.length → Fin φ.conjuncts.length,
        ∀ i : Fin ψ.conjuncts.length, L.Subsumes (φ.conjuncts[m i]) (ψ.conjuncts[i])
  | _, .existsQ X L hX, φ, ψ =>
      ∃ π : Equiv.Perm X,
        L.Subsumes φ.body (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)
  | _, .forallQ X L hX, φ, ψ =>
      ∃ π : Equiv.Perm X,
        L.Subsumes φ.body (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)
  | _, .existsForallQ X L hX, φ, ψ =>
      (∃ π : Equiv.Perm X,
        L.Subsumes φ.body (L.permAct (extendPerm X π) (extendPerm_fixes_of_disjoint hX π) ψ.body)) ∧
      φ.quant.Subsumes ψ.quant

/-- Subsumption-equivalence `φ ≡_{⊑_L} ψ` (`main.tex:543`). -/
@[expose] def SubsumesEquiv {bv : Finset V} (L : BoundedLang Sig V bv) (φ ψ : L.Form) : Prop :=
  L.Subsumes φ ψ ∧ L.Subsumes ψ φ

lemma subsumesEquiv_iff {bv : Finset V} (L : BoundedLang Sig V bv) (φ ψ : L.Form) :
    L.SubsumesEquiv φ ψ ↔ L.Subsumes φ ψ ∧ L.Subsumes ψ φ :=
  Iff.rfl

lemma permAct_congr {bv : Finset V} (L : BoundedLang Sig V bv)
    {π₁ π₂ : Equiv.Perm V} (heq : π₁ = π₂)
    (h₁ : ∀ x ∈ bv, π₁ x = x) (h₂ : ∀ x ∈ bv, π₂ x = x) (φ : L.Form) :
    L.permAct π₁ h₁ φ = L.permAct π₂ h₂ φ := by
  subst heq
  rfl

lemma permAct_extendPerm_congr {bv X : Finset V} (L : BoundedLang Sig V bv)
    (hX : Disjoint X bv) {π₁ π₂ : Equiv.Perm X} (heq : π₁ = π₂) (φ : L.Form) :
    L.permAct (extendPerm X π₁) (extendPerm_fixes_of_disjoint hX π₁) φ =
    L.permAct (extendPerm X π₂) (extendPerm_fixes_of_disjoint hX π₂) φ := by
  subst heq
  rfl

lemma permAct_extendPerm_mul {bv X : Finset V} (L : BoundedLang Sig V bv)
    (hX : Disjoint X bv) (π₁ π₂ : Equiv.Perm X) (φ : L.Form) :
    L.permAct (extendPerm X π₁) (extendPerm_fixes_of_disjoint hX π₁)
      (L.permAct (extendPerm X π₂) (extendPerm_fixes_of_disjoint hX π₂) φ) =
    L.permAct (extendPerm X (π₁ * π₂)) (extendPerm_fixes_of_disjoint hX (π₁ * π₂)) φ := by
  have hmul : ∀ x ∈ bv, (extendPerm X π₁ * extendPerm X π₂) x = x := fun x hx => by
    simp [Equiv.Perm.mul_apply, extendPerm_fixes_of_disjoint hX _ x hx]
  rw [← L.permAct_mul (extendPerm X π₁) (extendPerm X π₂) _ _ hmul]
  exact L.permAct_congr (extendPerm_mul X π₁ π₂).symm hmul _ φ

private lemma perm_comm_extendPerm {X : Finset V} (π : Equiv.Perm V)
    (hπ : ∀ x ∈ X, π x = x) (σ : Equiv.Perm X) :
    π * extendPerm X σ = extendPerm X σ * π := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  by_cases hx : x ∈ X
  · rw [extendPerm_apply_mem σ hx, hπ x hx, extendPerm_apply_mem σ hx, hπ _ (σ ⟨x, hx⟩).2]
  · have hπx : π x ∉ X := by
      intro hmem
      exact hx (π.injective (hπ (π x) hmem) ▸ hmem)
    rw [extendPerm_apply_notMem σ hx, extendPerm_apply_notMem σ hπx]

private lemma permAct_comm_extendPerm {bv X : Finset V} (L : BoundedLang Sig V bv)
    (hX : Disjoint X bv) (π : Equiv.Perm V) (hπ : ∀ x ∈ X ∪ bv, π x = x) (σ : Equiv.Perm X)
    (ψ : L.Form) :
    L.permAct π (fun x hx => hπ x (Finset.mem_union_right _ hx))
      (L.permAct (extendPerm X σ) (extendPerm_fixes_of_disjoint hX σ) ψ) =
    L.permAct (extendPerm X σ) (extendPerm_fixes_of_disjoint hX σ)
      (L.permAct π (fun x hx => hπ x (Finset.mem_union_right _ hx)) ψ) := by
  have hπbv : ∀ x ∈ bv, π x = x := fun x hx => hπ x (Finset.mem_union_right _ hx)
  have hπX : ∀ x ∈ X, π x = x := fun x hx => hπ x (Finset.mem_union_left _ hx)
  have hcomm : π * extendPerm X σ = extendPerm X σ * π := perm_comm_extendPerm π hπX σ
  have hmul₁ : ∀ x ∈ bv, (π * extendPerm X σ) x = x := fun x hx => by
    simp [Equiv.Perm.mul_apply, extendPerm_fixes_of_disjoint hX σ x hx, hπbv x hx]
  have hmul₂ : ∀ x ∈ bv, (extendPerm X σ * π) x = x := fun x hx => by
    simp [Equiv.Perm.mul_apply, extendPerm_fixes_of_disjoint hX σ x hx, hπbv x hx]
  rw [← L.permAct_mul π (extendPerm X σ) hπbv (extendPerm_fixes_of_disjoint hX σ) hmul₁,
    ← L.permAct_mul (extendPerm X σ) π (extendPerm_fixes_of_disjoint hX σ) hπbv hmul₂]
  exact L.permAct_congr hcomm hmul₁ hmul₂ ψ

/-- Subsumption is preserved by free-variable permutations fixing the bound variables `bv`. -/
theorem subsumes_permAct {bv : Finset V} (L : BoundedLang Sig V bv)
    (π : Equiv.Perm V) (hπ : ∀ x ∈ bv, π x = x) {φ ψ : L.Form} (h : L.Subsumes φ ψ) :
    L.Subsumes (L.permAct π hπ φ) (L.permAct π hπ ψ) := by
  induction L with
  | base A hfin hclosed =>
    rcases h with hbot | rfl
    · left
      change permFormula π φ.val = ⊥
      rw [hbot, permFormula_bot]
    · right
      rfl
  | orBin L₁ L₂ ih₁ ih₂ =>
    exact ⟨ih₁ _ h.1, ih₂ _ h.2⟩
  | andBin L₁ L₂ ih₁ ih₂ =>
    exact ⟨ih₁ _ h.1, ih₂ _ h.2⟩
  | orK k L ih =>
    rcases h with ⟨m, hinj, hm⟩
    let m' : Fin (φ.disjuncts.map (L.permAct π hπ)).length →
        Fin (ψ.disjuncts.map (L.permAct π hπ)).length :=
      fun i => (m (i.cast (List.length_map _))).cast (List.length_map _).symm
    refine ⟨m', (Fin.cast_injective _).comp (hinj.comp (Fin.cast_injective _)), fun i => ?_⟩
    change L.Subsumes (φ.disjuncts.map (L.permAct π hπ))[i.1]
      (ψ.disjuncts.map (L.permAct π hπ))[(m' i).1]
    simp only [List.getElem_map, m', Fin.val_cast]
    exact ih hπ (hm (i.cast (List.length_map _)))
  | andOmega L ih =>
    rcases h with ⟨m, hm⟩
    let m' : Fin (ψ.conjuncts.map (L.permAct π hπ)).length →
        Fin (φ.conjuncts.map (L.permAct π hπ)).length :=
      fun i => (m (i.cast (List.length_map _))).cast (List.length_map _).symm
    refine ⟨m', fun i => ?_⟩
    change L.Subsumes (φ.conjuncts.map (L.permAct π hπ))[(m' i).1]
      (ψ.conjuncts.map (L.permAct π hπ))[i.1]
    simp only [List.getElem_map, m', Fin.val_cast]
    exact ih hπ (hm (i.cast (List.length_map _)))
  | existsQ X L hX ih =>
    rcases h with ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    have hstep := ih (fun x hx => hπ x (Finset.mem_union_right _ hx)) hσ
    rw [L.permAct_comm_extendPerm hX π hπ σ ψ.body] at hstep
    exact hstep
  | forallQ X L hX ih =>
    rcases h with ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    have hstep := ih (fun x hx => hπ x (Finset.mem_union_right _ hx)) hσ
    rw [L.permAct_comm_extendPerm hX π hπ σ ψ.body] at hstep
    exact hstep
  | existsForallQ X L hX ih =>
    rcases h with ⟨⟨σ, hσ⟩, hq⟩
    refine ⟨⟨σ, ?_⟩, hq⟩
    have hstep := ih (fun x hx => hπ x (Finset.mem_union_right _ hx)) hσ
    rw [L.permAct_comm_extendPerm hX π hπ σ ψ.body] at hstep
    exact hstep

lemma permAct_inv_apply {bv : Finset V} (L : BoundedLang Sig V bv)
    (π : Equiv.Perm V) (hπ : ∀ x ∈ bv, π x = x)
    (hπinv : ∀ x ∈ bv, π⁻¹ x = x) (φ : L.Form) :
    L.permAct π⁻¹ hπinv (L.permAct π hπ φ) = φ := by
  have h1 : ∀ x ∈ bv, (π⁻¹ * π) x = x := fun x _ => by simp
  rw [← L.permAct_mul π⁻¹ π hπinv hπ h1,
    L.permAct_congr (inv_mul_cancel π) h1 (fun x _ => Equiv.Perm.one_apply x) φ]
  exact L.permAct_one _ φ

lemma permAct_extendPerm_one {bv X : Finset V} (L : BoundedLang Sig V bv)
    (hX : Disjoint X bv) (φ : L.Form) :
    L.permAct (extendPerm X 1) (extendPerm_fixes_of_disjoint hX 1) φ = φ := by
  rw [L.permAct_congr (extendPerm_one X) _ (fun x _ => Equiv.Perm.one_apply x)]
  exact L.permAct_one _ φ

omit [DecidableEq V] in
lemma fixes_inv {bv : Finset V} {π : Equiv.Perm V} (hπ : ∀ x ∈ bv, π x = x) :
    ∀ x ∈ bv, π⁻¹ x = x := by
  intro x hx
  apply π.injective
  simp [hπ x hx]

theorem subsumes_permAct_iff {bv : Finset V} (L : BoundedLang Sig V bv)
    (π : Equiv.Perm V) (hπ : ∀ x ∈ bv, π x = x) (φ ψ : L.Form) :
    L.Subsumes (L.permAct π hπ φ) (L.permAct π hπ ψ) ↔ L.Subsumes φ ψ := by
  refine ⟨fun h => ?_, L.subsumes_permAct π hπ⟩
  have hinv := L.subsumes_permAct π⁻¹ (fixes_inv hπ) h
  rwa [L.permAct_inv_apply π hπ (fixes_inv hπ) φ,
    L.permAct_inv_apply π hπ (fixes_inv hπ) ψ] at hinv

/-- Reflexivity of `⊑_L` (part of Theorem 1, `thm:subsumption`). -/
theorem subsumes_refl {bv : Finset V} (L : BoundedLang Sig V bv) (φ : L.Form) :
    L.Subsumes φ φ := by
  induction L with
  | base => exact Or.inr rfl
  | orBin L₁ L₂ ih₁ ih₂ => exact ⟨ih₁ φ.left, ih₂ φ.right⟩
  | andBin L₁ L₂ ih₁ ih₂ => exact ⟨ih₁ φ.left, ih₂ φ.right⟩
  | orK k L ih => exact ⟨id, Function.injective_id, fun i => ih _⟩
  | andOmega L ih => exact ⟨id, fun i => ih _⟩
  | existsQ X L hX ih =>
    refine ⟨1, ?_⟩
    rw [L.permAct_extendPerm_one hX]
    exact ih φ.body
  | forallQ X L hX ih =>
    refine ⟨1, ?_⟩
    rw [L.permAct_extendPerm_one hX]
    exact ih φ.body
  | existsForallQ X L hX ih =>
    refine ⟨⟨1, ?_⟩, le_refl φ.quant⟩
    rw [L.permAct_extendPerm_one hX]
    exact ih φ.body

private lemma subsumes_permAct_extendPerm_mul {bv X : Finset V} (L : BoundedLang Sig V bv)
    (hX : Disjoint X bv) {φ ψ θ : L.Form} (π₁ π₂ : Equiv.Perm X)
    (htrans : ∀ a b c : L.Form, L.Subsumes a b → L.Subsumes b c → L.Subsumes a c)
    (h₁ : L.Subsumes φ (L.permAct (extendPerm X π₁) (extendPerm_fixes_of_disjoint hX π₁) ψ))
    (h₂ : L.Subsumes ψ (L.permAct (extendPerm X π₂) (extendPerm_fixes_of_disjoint hX π₂) θ)) :
    L.Subsumes φ (L.permAct (extendPerm X (π₁ * π₂))
      (extendPerm_fixes_of_disjoint hX (π₁ * π₂)) θ) := by
  have hstep := L.subsumes_permAct (extendPerm X π₁) (extendPerm_fixes_of_disjoint hX π₁) h₂
  have hmul : ∀ x ∈ bv, (extendPerm X π₁ * extendPerm X π₂) x = x := fun x hx => by
    simp [Equiv.Perm.mul_apply, extendPerm_fixes_of_disjoint hX π₁ x hx,
      extendPerm_fixes_of_disjoint hX π₂ x hx]
  rw [← L.permAct_mul (extendPerm X π₁) (extendPerm X π₂)
    (extendPerm_fixes_of_disjoint hX π₁) (extendPerm_fixes_of_disjoint hX π₂) hmul,
    L.permAct_congr (extendPerm_mul X π₁ π₂).symm hmul
      (extendPerm_fixes_of_disjoint hX (π₁ * π₂))] at hstep
  exact htrans φ _ _ h₁ hstep

/-- Transitivity of `⊑_L` (part of Theorem 1, `thm:subsumption`). -/
theorem subsumes_trans {bv : Finset V} (L : BoundedLang Sig V bv) {φ ψ θ : L.Form}
    (h₁ : L.Subsumes φ ψ) (h₂ : L.Subsumes ψ θ) : L.Subsumes φ θ := by
  induction L with
  | base =>
    rcases h₁ with hbot | rfl
    · exact Or.inl hbot
    · exact h₂
  | orBin L₁ L₂ ih₁ ih₂ =>
    exact ⟨ih₁ h₁.1 h₂.1, ih₂ h₁.2 h₂.2⟩
  | andBin L₁ L₂ ih₁ ih₂ =>
    exact ⟨ih₁ h₁.1 h₂.1, ih₂ h₁.2 h₂.2⟩
  | orK k L ih =>
    rcases h₁ with ⟨m₁, hinj₁, hm₁⟩
    rcases h₂ with ⟨m₂, hinj₂, hm₂⟩
    exact ⟨m₂ ∘ m₁, hinj₂.comp hinj₁, fun i => ih (hm₁ i) (hm₂ (m₁ i))⟩
  | andOmega L ih =>
    rcases h₁ with ⟨m₁, hm₁⟩
    rcases h₂ with ⟨m₂, hm₂⟩
    exact ⟨m₁ ∘ m₂, fun i => ih (hm₁ (m₂ i)) (hm₂ i)⟩
  | existsQ X L hX ih =>
    rcases h₁ with ⟨π₁, hπ₁⟩
    rcases h₂ with ⟨π₂, hπ₂⟩
    exact ⟨π₁ * π₂, L.subsumes_permAct_extendPerm_mul hX π₁ π₂ (fun _ _ _ => ih) hπ₁ hπ₂⟩
  | forallQ X L hX ih =>
    rcases h₁ with ⟨π₁, hπ₁⟩
    rcases h₂ with ⟨π₂, hπ₂⟩
    exact ⟨π₁ * π₂, L.subsumes_permAct_extendPerm_mul hX π₁ π₂ (fun _ _ _ => ih) hπ₁ hπ₂⟩
  | existsForallQ X L hX ih =>
    rcases h₁ with ⟨⟨π₁, hπ₁⟩, hq₁⟩
    rcases h₂ with ⟨⟨π₂, hπ₂⟩, hq₂⟩
    refine ⟨⟨π₁ * π₂, L.subsumes_permAct_extendPerm_mul hX π₁ π₂ (fun _ _ _ => ih) hπ₁ hπ₂⟩, ?_⟩
    exact le_trans (α := Quant) hq₁ hq₂

lemma subsumesEquiv_refl {bv : Finset V} (L : BoundedLang Sig V bv) (φ : L.Form) :
    L.SubsumesEquiv φ φ :=
  ⟨L.subsumes_refl φ, L.subsumes_refl φ⟩

lemma subsumesEquiv_symm {bv : Finset V} (L : BoundedLang Sig V bv) {φ ψ : L.Form}
    (h : L.SubsumesEquiv φ ψ) : L.SubsumesEquiv ψ φ :=
  ⟨h.2, h.1⟩

lemma subsumesEquiv_trans {bv : Finset V} (L : BoundedLang Sig V bv) {φ ψ θ : L.Form}
    (h₁ : L.SubsumesEquiv φ ψ) (h₂ : L.SubsumesEquiv ψ θ) : L.SubsumesEquiv φ θ :=
  ⟨L.subsumes_trans h₁.1 h₂.1, L.subsumes_trans h₂.2 h₁.2⟩

/-- Soundness of subsumption: `φ ⊑_L ψ` implies semantic entailment `φ ⊨ ψ`
(part of Theorem 1, `thm:subsumption`). -/
theorem subsumes_entails {bv : Finset V} (L : BoundedLang Sig V bv) {φ ψ : L.Form}
    (h : L.Subsumes φ ψ) : L.Entails.{u, v, w, s} φ ψ := by
  rw [entails_iff]
  intro st hsat
  induction L generalizing st with
  | base =>
    rcases h with hbot | rfl
    · change φ.val.Realize st.asgn at hsat
      rw [hbot] at hsat
      exact False.elim hsat
    · exact hsat
  | orBin L₁ L₂ ih₁ ih₂ =>
    rcases hsat with hsat | hsat
    · exact Or.inl (ih₁ h.1 st hsat)
    · exact Or.inr (ih₂ h.2 st hsat)
  | andBin L₁ L₂ ih₁ ih₂ =>
    exact ⟨ih₁ h.1 st hsat.1, ih₂ h.2 st hsat.2⟩
  | orK k L ih =>
    rcases h with ⟨m, _, hm⟩
    rcases hsat with ⟨d, hd, hdsat⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    refine ⟨ψ.disjuncts[m ⟨i, hi⟩], List.getElem_mem _, ?_⟩
    exact ih (hm ⟨i, hi⟩) st hdsat
  | andOmega L ih =>
    rcases h with ⟨m, hm⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact ih (hm ⟨i, hi⟩) st (hsat _ (List.getElem_mem _))
  | existsQ X L hX ih =>
    rcases h with ⟨π, hπ⟩
    rcases hsat with ⟨ν, hν⟩
    refine ⟨ν ∘ π, ?_⟩
    have hstep := ih hπ (st.update X ν) hν
    rw [L.realize_permAct, FOState.update_relabel_extendPerm] at hstep
    exact hstep
  | forallQ X L hX ih =>
    rcases h with ⟨π, hπ⟩
    intro ν
    have hstep := ih hπ (st.update X (ν ∘ π.symm)) (hsat (ν ∘ π.symm))
    rw [L.realize_permAct, FOState.update_relabel_extendPerm] at hstep
    have hcomp : (ν ∘ π.symm) ∘ ⇑π = ν := by
      funext x
      simp
    simpa [hcomp] using hstep
  | existsForallQ X L hX ih =>
    rcases φ with ⟨qφ, bφ⟩
    rcases ψ with ⟨qψ, bψ⟩
    rcases h with ⟨⟨π, hπ⟩, hq⟩
    cases qφ <;> cases qψ
    · intro ν
      have hstep := ih hπ (st.update X (ν ∘ π.symm)) (hsat (ν ∘ π.symm))
      rw [L.realize_permAct, FOState.update_relabel_extendPerm] at hstep
      have hcomp : (ν ∘ π.symm) ∘ ⇑π = ν := by
        funext x
        simp
      simpa [hcomp] using hstep
    · obtain ⟨a⟩ := st.nonemptyUniv
      refine ⟨(fun _ => a) ∘ π, ?_⟩
      have hstep := ih hπ (st.update X (fun _ => a)) (hsat (fun _ => a))
      rw [L.realize_permAct, FOState.update_relabel_extendPerm] at hstep
      exact hstep
    · exact False.elim (Quant.not_subsumes_ex_all hq)
    · rcases hsat with ⟨ν, hν⟩
      refine ⟨ν ∘ π, ?_⟩
      have hstep := ih hπ (st.update X ν) hν
      rw [L.realize_permAct, FOState.update_relabel_extendPerm] at hstep
      exact hstep

lemma realize_of_subsumes {bv : Finset V} (L : BoundedLang Sig V bv)
    (st : FOState.{u, v, w, s} Sig V) {φ ψ : L.Form} (h : L.Subsumes φ ψ)
    (hsat : L.Realize st φ) : L.Realize st ψ :=
  (L.entails_iff φ ψ).mp (L.subsumes_entails h) st hsat

lemma realize_iff_of_subsumesEquiv {bv : Finset V} (L : BoundedLang Sig V bv)
    (st : FOState.{u, v, w, s} Sig V) {φ ψ : L.Form} (h : L.SubsumesEquiv φ ψ) :
    L.Realize st φ ↔ L.Realize st ψ :=
  ⟨L.realize_of_subsumes st h.1, L.realize_of_subsumes st h.2⟩

/-- Bottom element property: `⊥_L ⊑_L φ` for every formula `φ ∈ L`
(part of Theorem 1, `thm:subsumption`). -/
theorem bot_subsumes {bv : Finset V} (L : BoundedLang Sig V bv) (φ : L.Form) :
    L.Subsumes L.bot φ := by
  induction L with
  | base => exact Or.inl rfl
  | orBin L₁ L₂ ih₁ ih₂ => exact ⟨ih₁ φ.left, ih₂ φ.right⟩
  | andBin L₁ L₂ ih₁ ih₂ => exact ⟨ih₁ φ.left, ih₂ φ.right⟩
  | orK k L _ => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | andOmega L ih =>
    refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun i => ?_⟩
    exact ih (φ.conjuncts[i])
  | existsQ X L hX ih =>
    refine ⟨1, ?_⟩
    rw [L.permAct_extendPerm_one hX]
    exact ih φ.body
  | forallQ X L hX ih =>
    refine ⟨1, ?_⟩
    rw [L.permAct_extendPerm_one hX]
    exact ih φ.body
  | existsForallQ X L hX ih =>
    refine ⟨⟨1, ?_⟩, Or.inl rfl⟩
    rw [L.permAct_extendPerm_one hX]
    exact ih φ.body

/-- Theorem 1 (Properties of `⊑_L`, `thm:subsumption` in `main.tex:536-539`).
For any bounded first-order language `L`, `⊑_L` is a preorder (reflexive and transitive),
under-approximates semantic entailment (`φ ⊑_L ψ → φ ⊨ ψ`), and has `⊥_L` as a bottom element
(`⊥_L ⊑_L φ`). -/
theorem thm_subsumption {bv : Finset V} (L : BoundedLang Sig V bv) :
    (∀ φ : L.Form, L.Subsumes φ φ) ∧
    (∀ φ ψ θ : L.Form, L.Subsumes φ ψ → L.Subsumes ψ θ → L.Subsumes φ θ) ∧
    (∀ φ ψ : L.Form, L.Subsumes φ ψ → L.Entails.{u, v, w, s} φ ψ) ∧
    (∀ φ : L.Form, L.Subsumes L.bot φ) :=
  ⟨L.subsumes_refl, fun _ _ _ => L.subsumes_trans, fun _ _ => L.subsumes_entails, L.bot_subsumes⟩

end BoundedLang

end Papers.arxiv_2405_10308
