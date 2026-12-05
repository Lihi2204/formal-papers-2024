module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Burešová, Pavel Pták, "Quantum
   Logics that are Symmetric-difference-closed", arXiv:2401.13651,
   https://arxiv.org/abs/2401.13651v1, DOI: https://doi.org/10.1007/s10773-021-04950-6. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13651.GeneralizedEQL
public import Papers.arxiv_2401_13651.States

import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Set-Representable GEQLs and Parametrizations

This module formalizes set-representable generalized enriched quantum logics (GEQLs), the
criterion for GEQL isomorphism to a set-representable EQL (Proposition 2.10), parametrizations
and their product examples, Theorem 2.11 showing that every parametrized image of a
set-representable GEQL is set-representable, and a joint non-Boolean, non-injective intended-domain
witness for Theorem 2.11.

## Main declarations

All declarations live in `namespace Papers.arxiv_2401_13651`:

- `EnrichedQuantumLogic.instGeneralizedEnrichedQuantumLogic`,
  `EnrichedQuantumLogic.isState_iff_geql_isState`,
  `EnrichedQuantumLogic.stateSpace_eq_geql_stateSpace`
- `GeneralizedEnrichedQuantumLogic.IsSetRepresentable`,
  `EnrichedQuantumLogic.isSetRepresentable`, `GEQLIso.isSetRepresentable_iff`,
  `StatelessGEQL.not_isSetRepresentable`
- `GeneralizedEnrichedQuantumLogic.isSetRepresentable_of_setMap`,
  `GeneralizedEnrichedQuantumLogic.isSetRepresentable_iff_exists_setMap`
- `GeneralizedEnrichedQuantumLogic.IsParametrization`, `GEQLIso.isParametrization`,
  `GeneralizedEnrichedQuantumLogic.IsParametrization.comp_geqlIso`,
  `GeneralizedEnrichedQuantumLogic.isParametrization_prod_fst`
- `GeneralizedEnrichedQuantumLogic.isSetRepresentable_of_isParametrization`
- `GeneralizedEnrichedQuantumLogic.witnessSixEQL`,
  `GeneralizedEnrichedQuantumLogic.witnessSixProdEQL`,
  `GeneralizedEnrichedQuantumLogic.witnessSixProdIso`,
  `GeneralizedEnrichedQuantumLogic.witnessSixProd_fst_joint_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.13651`, lines 416–417 and
475–566):
- EQLs as GEQLs and state space agreement (lines 416–417, 439–445, 485):
  `EnrichedQuantumLogic.instGeneralizedEnrichedQuantumLogic`,
  `EnrichedQuantumLogic.isState_iff_geql_isState`,
  `GeneralizedEnrichedQuantumLogic.IsSetRepresentable`.
- Definition of parametrization and product example (lines 483–499):
  `GeneralizedEnrichedQuantumLogic.IsParametrization`,
  `GeneralizedEnrichedQuantumLogic.isParametrization_prod_fst`.
- Proposition 2.10 (`\label{prop:GEQL.isomorphic.to.EQL}`, lines 504–514):
  `GeneralizedEnrichedQuantumLogic.isSetRepresentable_of_setMap`,
  `GeneralizedEnrichedQuantumLogic.isSetRepresentable_iff_exists_setMap`.
- Theorem 2.11 (lines 518–565):
  `GeneralizedEnrichedQuantumLogic.isSetRepresentable_of_isParametrization`.

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2401_13651

open PaperLib

open scoped GEQLIso

section SetRepresentability

namespace EnrichedQuantumLogic

section EQLAsGEQL
variable {S : Type*} [Nonempty S]

/-- Every set-representable EQL `Δ` on a nonempty set `S` is canonically a GEQL. -/
@[instance_reducible]
instance instGeneralizedEnrichedQuantumLogic (Δ : EnrichedQuantumLogic S) :
    GeneralizedEnrichedQuantumLogic Δ where
  toOrthoposet := Δ.instOrthoposetCoe
  exists_pair_ne := (Δ.instNontrivialCoe).exists_pair_ne
  symmDiff := Δ.symmDiff
  symmDiff_assoc A B C := Subtype.ext (by simp only [coe_symmDiff, _root_.symmDiff_assoc])
  symmDiff_top A := Subtype.ext <| by
    ext x
    simp only [coe_symmDiff, coe_top, coe_compl, Set.mem_symmDiff, Set.mem_univ,
      Set.mem_compl_iff]
    tauto
  top_symmDiff A := Subtype.ext <| by
    ext x
    simp only [coe_symmDiff, coe_top, coe_compl, Set.mem_symmDiff, Set.mem_univ,
      Set.mem_compl_iff]
    tauto
  symmDiff_le {A B C} hAC hBC := fun x hx ↦ by
    rw [coe_symmDiff, Set.mem_symmDiff] at hx
    exact hx.elim (fun h ↦ hAC h.1) (fun h ↦ hBC h.1)

private lemma orthomodularPoset_eq_of_toOrthoposet_eq {α : Type*}
    (a b : OrthomodularPoset α) (h : a.toOrthoposet = b.toOrthoposet) : a = b := by
  cases a with | @mk oa ha ma =>
  cases b with | @mk ob hb mb =>
  dsimp only at h
  subst h
  rfl

/-- The orthomodular poset structure on `Δ` from `EnrichedQuantumLogic` equals
the one induced by `EnrichedQuantumLogic.instGeneralizedEnrichedQuantumLogic`. -/
theorem instOrthomodularPosetCoe_eq_geql (Δ : EnrichedQuantumLogic S) :
    (Δ.instOrthomodularPosetCoe : OrthomodularPoset Δ) =
      (GeneralizedEnrichedQuantumLogic.toOrthomodularPoset : OrthomodularPoset Δ) :=
  orthomodularPoset_eq_of_toOrthoposet_eq _ _ rfl

/-- The GEQL symmetric difference on `Δ` agrees definitionally with `Δ.symmDiff`. -/
@[simp] theorem geql_symmDiff_eq (Δ : EnrichedQuantumLogic S) (A B : Δ) :
    GeneralizedEnrichedQuantumLogic.symmDiff A B = Δ.symmDiff A B := by rfl

/-- EQL states on `Δ` coincide with GEQL states on `Δ`. -/
theorem isState_iff_geql_isState {Δ : EnrichedQuantumLogic S} {s : Δ → ℝ} :
    Δ.IsState s ↔ GeneralizedEnrichedQuantumLogic.IsState s := by
  rw [EnrichedQuantumLogic.isState_def, GeneralizedEnrichedQuantumLogic.isState_def]
  have hunion_eq_sd : ∀ {A B : Δ} (hd : Disjoint (A : Set S) B),
      (⟨(A : Set S) ∪ B, Δ.union_mem_of_disjoint hd A.2 B.2⟩ : Δ) = Δ.symmDiff A B :=
    fun {A B} hd ↦ Subtype.ext <| by
      rw [coe_symmDiff]
      ext x; simp only [Set.mem_union, Set.mem_symmDiff]
      exact ⟨fun h ↦ h.elim (fun hx ↦ Or.inl ⟨hx, fun hy ↦ Set.disjoint_left.mp hd hx hy⟩)
          (fun hy ↦ Or.inr ⟨hy, fun hx ↦ Set.disjoint_left.mp hd hx hy⟩),
        fun h ↦ h.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)⟩
  constructor
  · intro hs
    refine ⟨fun A ↦ (hs.1 A).1, hs.2.1, fun A B hAB ↦ ?_, fun A B ↦ ?_⟩
    · have hd : Disjoint (A : Set S) B :=
        (orthogonal_iff_disjoint (A := A) (B := B)).mp hAB
      rw [GeneralizedEnrichedQuantumLogic.orthJoin_eq_symmDiff hAB, geql_symmDiff_eq,
        ← hunion_eq_sd hd]
      exact hs.2.2.1 hd
    · rw [geql_symmDiff_eq]
      exact hs.2.2.2 A B
  · intro hs
    refine ⟨fun A ↦ @GeneralizedEnrichedQuantumLogic.IsState.mem_Icc Δ _ s
        ((GeneralizedEnrichedQuantumLogic.isState_def s).mpr hs) A,
      hs.2.1, fun A B hd ↦ ?_, fun A B ↦ ?_⟩
    · have hAB : Orthoposet.Orthogonal A B :=
        (orthogonal_iff_disjoint (A := A) (B := B)).mpr hd
      rw [hunion_eq_sd hd, ← geql_symmDiff_eq,
        ← GeneralizedEnrichedQuantumLogic.orthJoin_eq_symmDiff hAB]
      exact hs.2.2.1 hAB
    · rw [← geql_symmDiff_eq]
      exact hs.2.2.2 A B

/-- The EQL state space and GEQL state space of `Δ` coincide as subsets of `Δ → ℝ`. -/
theorem stateSpace_eq_geql_stateSpace (Δ : EnrichedQuantumLogic S) :
    Δ.stateSpace = GeneralizedEnrichedQuantumLogic.stateSpace Δ := by
  ext s
  rw [EnrichedQuantumLogic.mem_stateSpace_iff, GeneralizedEnrichedQuantumLogic.mem_stateSpace_iff]
  exact Δ.isState_iff_geql_isState

end EQLAsGEQL

end EnrichedQuantumLogic

namespace GeneralizedEnrichedQuantumLogic

/-- A GEQL `Q` is **set-representable** (GEQL-isomorphic to an EQL) if there exists a nonempty
base set `S` in the same universe and an `EnrichedQuantumLogic S` GEQL-isomorphic to `Q`. -/
def IsSetRepresentable (Q : Type u) [GeneralizedEnrichedQuantumLogic Q] : Prop :=
  ∃ (S : Type u) (_ : Nonempty S) (Δ : EnrichedQuantumLogic S), Nonempty (Q ≃geql Δ)

lemma isSetRepresentable_def (Q : Type u) [GeneralizedEnrichedQuantumLogic Q] :
    IsSetRepresentable Q =
      (∃ (S : Type u) (_ : Nonempty S) (Δ : EnrichedQuantumLogic S), Nonempty (Q ≃geql Δ)) := by
  dsimp only [IsSetRepresentable]

end GeneralizedEnrichedQuantumLogic

namespace EnrichedQuantumLogic

/-- Every EQL `Δ` is set-representable as a GEQL. -/
theorem isSetRepresentable {S : Type u} [Nonempty S] (Δ : EnrichedQuantumLogic S) :
    GeneralizedEnrichedQuantumLogic.IsSetRepresentable Δ :=
  ⟨S, inferInstance, Δ, ⟨GEQLIso.refl Δ⟩⟩

end EnrichedQuantumLogic

namespace StatelessGEQL

private lemma not_geqlIso_eql {S : Type*} [Nonempty S] {Δ : EnrichedQuantumLogic S}
    (e : StatelessGEQL ≃geql Δ) : False := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have hs : (Δ.diracState x₀) ∈ GeneralizedEnrichedQuantumLogic.stateSpace Δ := by
    rw [← Δ.stateSpace_eq_geql_stateSpace]
    exact Δ.diracState_mem_stateSpace x₀
  have hmem : (Δ.diracState x₀) ∘ e ∈ GeneralizedEnrichedQuantumLogic.stateSpace StatelessGEQL :=
    GEQLIso.comp_mem_stateSpace e hs
  rw [StatelessGEQL.stateSpace_eq_empty] at hmem
  exact hmem

/-- The Pták–Voráček GEQL `StatelessGEQL` is not set-representable because every EQL admits at
least one Dirac state whereas `StatelessGEQL` admits no states. -/
theorem not_isSetRepresentable :
    ¬ GeneralizedEnrichedQuantumLogic.IsSetRepresentable StatelessGEQL := by
  rintro ⟨S, hSne, Δ, ⟨e⟩⟩
  exact @not_geqlIso_eql S hSne Δ e

end StatelessGEQL

end SetRepresentability

section Proposition2_10

namespace GeneralizedEnrichedQuantumLogic

/-- A GEQL `Q : Type u` is set-representable if there exists a map `m : Q → Set M` into the power
set of any type `M : Type v` satisfying `x ≤ yᶜ ↔ m x ⊆ (m y)ᶜ` and
`m (symmDiff x y) = symmDiff (m x) (m y)`. -/
theorem isSetRepresentable_of_setMap {Q : Type u} [GeneralizedEnrichedQuantumLogic Q]
    {M : Type v} (m : Q → Set M) (horth : ∀ x y : Q, x ≤ yᶜ ↔ m x ⊆ (m y)ᶜ)
    (hsymm : ∀ x y : Q, m (symmDiff x y) = _root_.symmDiff (m x) (m y)) :
    IsSetRepresentable Q := by
  have hm_bot : m ⊥ = ∅ := by
    rw [← top_symmDiff_top, hsymm, _root_.symmDiff_self]
    rfl
  have hm_top_ne : (m ⊤).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hle : m ⊤ ⊆ (m ⊤)ᶜ := by rw [h]; exact Set.empty_subset _
    have htop_bot : (⊤ : Q) ≤ ⊥ := by
      simpa only [Orthoposet.compl_top] using (horth ⊤ ⊤).mpr hle
    exact top_ne_bot (le_bot_iff.mp htop_bot)
  have hm_sub_top : ∀ x : Q, m x ⊆ m ⊤ := by
    intro x a hax
    have hxc : m x ⊆ (m xᶜ)ᶜ :=
      (horth x xᶜ).mp (by rw [Orthoposet.compl_compl])
    by_contra ha_top
    have hac : a ∈ m xᶜ := by
      rw [← symmDiff_top x, hsymm, Set.mem_symmDiff]
      exact Or.inl ⟨hax, ha_top⟩
    exact hxc hax hac
  have hm_compl : ∀ x : Q, m xᶜ = m ⊤ \ m x := by
    intro x
    rw [← symmDiff_top x, hsymm]
    ext a
    simp only [Set.mem_symmDiff, Set.mem_sdiff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd (hm_sub_top x h1.1) h1.2) (fun h2 ↦ h2),
      fun h ↦ Or.inr h⟩
  have hm_le : ∀ {x y : Q}, x ≤ y ↔ m x ⊆ m y := by
    intro x y
    have h1 : x ≤ y ↔ x ≤ yᶜᶜ := by rw [Orthoposet.compl_compl]
    rw [h1, horth x yᶜ, hm_compl y]
    refine ⟨fun h a ha ↦ ?_, fun h a ha hdiff ↦ hdiff.2 (h ha)⟩
    have ha_top := hm_sub_top x ha
    have hnot : a ∉ m ⊤ \ m y := h ha
    by_contra hay
    exact hnot ⟨ha_top, hay⟩
  let S₀ : Type u := Set.range (fun a : {z : M // z ∈ m ⊤} ↦ {q : Q | (a : M) ∈ m q})
  have hS₀_ne : Nonempty S₀ := by
    obtain ⟨a₀, ha₀⟩ := hm_top_ne
    exact ⟨⟨{q : Q | a₀ ∈ m q}, ⟨⟨a₀, ha₀⟩, rfl⟩⟩⟩
  let m₀ : Q → Set S₀ := fun q ↦ {f : S₀ | q ∈ f.1}
  have hm₀_top : m₀ ⊤ = Set.univ := by
    ext ⟨U, ⟨⟨a, ha⟩, rfl⟩⟩
    simpa [m₀] using ha
  have hm₀_symm : ∀ x y : Q, m₀ (symmDiff x y) = _root_.symmDiff (m₀ x) (m₀ y) := by
    intro x y
    ext ⟨U, ⟨⟨a, _⟩, rfl⟩⟩
    change a ∈ m (symmDiff x y) ↔ _
    rw [hsymm]
    rfl
  have hm₀_le : ∀ {x y : Q}, x ≤ y ↔ m₀ x ⊆ m₀ y := by
    intro x y
    rw [hm_le]
    refine ⟨?_, fun h a ha ↦ ?_⟩
    · rintro h ⟨U, ⟨a, _⟩, rfl⟩ ha
      exact h ha
    · let a' : {z : M // z ∈ m ⊤} := ⟨a, hm_sub_top x ha⟩
      let f : S₀ := ⟨{q : Q | (a' : M) ∈ m q}, ⟨a', rfl⟩⟩
      exact h (show f ∈ m₀ x from ha)
  have hm₀_inj : Function.Injective m₀ := fun x y h ↦
    le_antisymm (hm₀_le.mpr h.subset) (hm₀_le.mpr h.superset)
  let Δ : EnrichedQuantumLogic S₀ :=
    { carrier := Set.range m₀
      univ_mem' := ⟨⊤, hm₀_top⟩
      symmDiff_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨symmDiff x y, hm₀_symm x y⟩ }
  have hΔ_mem : ∀ x : Q, m₀ x ∈ Δ := fun x ↦ ⟨x, rfl⟩
  let eOrd : Q ≃o Δ :=
    { toFun := fun x ↦ ⟨m₀ x, hΔ_mem x⟩
      invFun := fun A ↦ Classical.choose A.2
      left_inv := fun x ↦ hm₀_inj (Classical.choose_spec (hΔ_mem x))
      right_inv := fun A ↦ Subtype.ext (Classical.choose_spec A.2)
      map_rel_iff' := fun {_ _} ↦ hm₀_le.symm }
  let e : Q ≃geql Δ :=
    { toOrthoposetIso := OrthoposetIso.ofOrderIsoCompl eOrd fun x ↦ Subtype.ext <| by
        change m₀ xᶜ = (m₀ x)ᶜ
        rw [← symmDiff_top x, hm₀_symm, hm₀_top]
        ext z
        simp [Set.mem_symmDiff]
      map_symmDiff' := fun x y ↦ Subtype.ext <| by
        simp only [OrthoposetIso.toHom_apply, OrthoposetIso.ofOrderIsoCompl_apply]
        change m₀ (symmDiff x y) = ((GeneralizedEnrichedQuantumLogic.symmDiff
          ⟨m₀ x, hΔ_mem x⟩ ⟨m₀ y, hΔ_mem y⟩ : Δ) : Set S₀)
        rw [EnrichedQuantumLogic.geql_symmDiff_eq, EnrichedQuantumLogic.coe_symmDiff]
        exact hm₀_symm x y }
  exact ⟨S₀, hS₀_ne, Δ, ⟨e⟩⟩

/-- A GEQL `Q` is set-representable if and only if there exist a type `M` and a map `m : Q → Set M`
preserving orthogonality and symmetric difference. -/
theorem isSetRepresentable_iff_exists_setMap {Q : Type u} [GeneralizedEnrichedQuantumLogic Q] :
    IsSetRepresentable Q ↔
      ∃ (M : Type u) (m : Q → Set M),
        (∀ x y : Q, x ≤ yᶜ ↔ m x ⊆ (m y)ᶜ) ∧
        (∀ x y : Q, m (symmDiff x y) = _root_.symmDiff (m x) (m y)) := by
  constructor
  · rintro ⟨S, _, Δ, ⟨e⟩⟩
    refine ⟨S, fun x ↦ (e x : Set S), fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [← e.map_le_map_iff, e.map_compl, ← EnrichedQuantumLogic.coe_le_coe,
        EnrichedQuantumLogic.coe_compl]
    · change ((e (symmDiff x y) : Δ) : Set S) = _
      rw [e.map_symmDiff, EnrichedQuantumLogic.geql_symmDiff_eq, EnrichedQuantumLogic.coe_symmDiff]
  · rintro ⟨M, m, horth, hsymm⟩
    exact isSetRepresentable_of_setMap m horth hsymm

end GeneralizedEnrichedQuantumLogic

namespace GEQLIso
open GeneralizedEnrichedQuantumLogic

/-- Set-representability is invariant under GEQL isomorphism across arbitrary universes. -/
theorem isSetRepresentable_iff {P : Type u} {Q : Type v}
    [GeneralizedEnrichedQuantumLogic P] [GeneralizedEnrichedQuantumLogic Q] (e : P ≃geql Q) :
    IsSetRepresentable P ↔ IsSetRepresentable Q := by
  constructor
  · rintro ⟨S, _, Δ, ⟨e₁⟩⟩
    refine isSetRepresentable_of_setMap (fun q ↦ (e₁ (e.symm q) : Set S))
      (fun x y ↦ ?_) (fun x y ↦ ?_)
    · have h1 : x ≤ yᶜ ↔ e.symm x ≤ (e.symm y)ᶜ := by
        rw [← e.symm.map_le_map_iff, e.symm.map_compl]
      rw [h1, ← e₁.map_le_map_iff, e₁.map_compl, ← EnrichedQuantumLogic.coe_le_coe,
        EnrichedQuantumLogic.coe_compl]
    · rw [e.symm.map_symmDiff, e₁.map_symmDiff, EnrichedQuantumLogic.geql_symmDiff_eq,
        EnrichedQuantumLogic.coe_symmDiff]
  · rintro ⟨S, _, Δ, ⟨e₂⟩⟩
    refine isSetRepresentable_of_setMap (fun p ↦ (e₂ (e p) : Set S))
      (fun x y ↦ ?_) (fun x y ↦ ?_)
    · have h1 : x ≤ yᶜ ↔ e x ≤ (e y)ᶜ := by
        rw [← e.map_le_map_iff, e.map_compl]
      rw [h1, ← e₂.map_le_map_iff, e₂.map_compl, ← EnrichedQuantumLogic.coe_le_coe,
        EnrichedQuantumLogic.coe_compl]
    · rw [e.map_symmDiff, e₂.map_symmDiff, EnrichedQuantumLogic.geql_symmDiff_eq,
        EnrichedQuantumLogic.coe_symmDiff]

end GEQLIso

end Proposition2_10

section Parametrizations

namespace GeneralizedEnrichedQuantumLogic

/-- A mapping `p : P → Q` between GEQLs is a **parametrization** if `p` is surjective, preserves
`⊤`, orthogonal joins, order, and symmetric difference, and reflects order comparability in `Q` to
compatibility in `P`. -/
def IsParametrization {P : Type u} {Q : Type v}
    [GeneralizedEnrichedQuantumLogic P] [GeneralizedEnrichedQuantumLogic Q]
    (p : P → Q) : Prop :=
  Function.Surjective p ∧
    p ⊤ = ⊤ ∧
    (∀ ⦃a b : P⦄ (hab : Orthoposet.Orthogonal a b),
      ∃ hpab : Orthoposet.Orthogonal (p a) (p b),
        p (OrthomodularPoset.orthJoin hab) = OrthomodularPoset.orthJoin hpab) ∧
    Monotone p ∧
    (∀ a b : P, p (symmDiff a b) = symmDiff (p a) (p b)) ∧
    ∀ ⦃A B : P⦄, p A ≤ p B → OrthomodularPoset.AreCompatible A B

lemma isParametrization_def {P : Type u} {Q : Type v}
    [GeneralizedEnrichedQuantumLogic P] [GeneralizedEnrichedQuantumLogic Q] (p : P → Q) :
    IsParametrization p =
      (Function.Surjective p ∧
        p ⊤ = ⊤ ∧
        (∀ ⦃a b : P⦄ (hab : Orthoposet.Orthogonal a b),
          ∃ hpab : Orthoposet.Orthogonal (p a) (p b),
            p (OrthomodularPoset.orthJoin hab) = OrthomodularPoset.orthJoin hpab) ∧
        Monotone p ∧
        (∀ a b : P, p (symmDiff a b) = symmDiff (p a) (p b)) ∧
        ∀ ⦃A B : P⦄, p A ≤ p B → OrthomodularPoset.AreCompatible A B) := by
  dsimp only [IsParametrization]

namespace IsParametrization
variable {P : Type u} {Q : Type v} {P' : Type w}
  [GeneralizedEnrichedQuantumLogic P] [GeneralizedEnrichedQuantumLogic Q]
  [GeneralizedEnrichedQuantumLogic P']

/-- Every parametrization is surjective. -/
theorem surjective {p : P → Q} (hp : IsParametrization p) : Function.Surjective p := hp.1
/-- Every parametrization maps `⊤` to `⊤`. -/
theorem map_top {p : P → Q} (hp : IsParametrization p) : p ⊤ = ⊤ := hp.2.1
/-- Every parametrization is monotone. -/
theorem mono {p : P → Q} (hp : IsParametrization p) : Monotone p := hp.2.2.2.1
/-- Every parametrization preserves symmetric difference. -/
theorem map_symmDiff {p : P → Q} (hp : IsParametrization p) (a b : P) :
    p (symmDiff a b) = symmDiff (p a) (p b) := hp.2.2.2.2.1 a b
/-- A parametrization reflects order comparability in `Q` to compatibility in `P`. -/
theorem areCompatible_of_le {p : P → Q} (hp : IsParametrization p) {A B : P} (h : p A ≤ p B) :
    OrthomodularPoset.AreCompatible A B := hp.2.2.2.2.2 h

/-- Every parametrization maps `⊥` to `⊥`. -/
theorem map_bot {p : P → Q} (hp : IsParametrization p) : p ⊥ = ⊥ := by
  rw [← top_symmDiff_top, hp.map_symmDiff, hp.map_top, top_symmDiff_top]

/-- Every parametrization commutes with orthocomplementation. -/
theorem map_compl {p : P → Q} (hp : IsParametrization p) (a : P) : p aᶜ = (p a)ᶜ := by
  rw [← symmDiff_top a, hp.map_symmDiff, hp.map_top, symmDiff_top]

/-- Every parametrization preserves orthogonality. -/
theorem map_orthogonal {p : P → Q} (hp : IsParametrization p) {a b : P}
    (hab : Orthoposet.Orthogonal a b) : Orthoposet.Orthogonal (p a) (p b) := by
  rw [Orthoposet.orthogonal_iff] at hab ⊢
  rw [← hp.map_compl]
  exact hp.mono hab

/-- Every parametrization preserves orthogonal joins. -/
theorem map_orthJoin {p : P → Q} (hp : IsParametrization p) {a b : P}
    (hab : Orthoposet.Orthogonal a b) :
    p (OrthomodularPoset.orthJoin hab) = OrthomodularPoset.orthJoin (hp.map_orthogonal hab) := by
  obtain ⟨_, heq⟩ := hp.2.2.1 hab
  exact heq

/-- Precomposing a parametrization with a GEQL isomorphism yields a parametrization. -/
theorem comp_geqlIso {p : P → Q} (hp : IsParametrization p) (e : P' ≃geql P) :
    IsParametrization (p ∘ e) := by
  refine ⟨hp.surjective.comp e.toEquiv.surjective, ?_, fun a b hab ↦ ?_,
    fun a b hab ↦ hp.mono (e.map_le_map_iff.mpr hab), fun a b ↦ ?_, fun A B hle ↦ ?_⟩
  · simp [hp.map_top]
  · have heab : Orthoposet.Orthogonal (e a) (e b) := e.toOrthoposetIso.map_orthogonal_iff.mpr hab
    refine ⟨hp.map_orthogonal heab, ?_⟩
    simp only [Function.comp_apply, orthJoin_eq_symmDiff hab, e.map_symmDiff,
      ← orthJoin_eq_symmDiff heab, hp.map_orthJoin heab]
  · simp [hp.map_symmDiff]
  · exact (OrthoposetIso.areCompatible_map_iff e.toOrthoposetIso).mp (hp.areCompatible_of_le hle)

end IsParametrization
end GeneralizedEnrichedQuantumLogic

namespace GEQLIso
open GeneralizedEnrichedQuantumLogic

/-- Every GEQL isomorphism is a parametrization. -/
theorem isParametrization {P : Type u} {Q : Type v}
    [GeneralizedEnrichedQuantumLogic P] [GeneralizedEnrichedQuantumLogic Q] (e : P ≃geql Q) :
    IsParametrization e := by
  refine ⟨e.toEquiv.surjective, e.map_top, fun a b hab ↦ ?_,
    fun _ _ hab ↦ e.map_le_map_iff.mpr hab, e.map_symmDiff, fun A B hle ↦ ?_⟩
  · have heab : Orthoposet.Orthogonal (e a) (e b) := e.toOrthoposetIso.map_orthogonal_iff.mpr hab
    exact ⟨heab, by rw [orthJoin_eq_symmDiff hab, orthJoin_eq_symmDiff heab, e.map_symmDiff]⟩
  · exact OrthomodularPoset.AreCompatible.of_le (e.map_le_map_iff.mp hle)

/-- Postcomposing a parametrization with a GEQL isomorphism yields a parametrization. -/
theorem comp_isParametrization {P : Type u} {Q : Type v} {R : Type w}
    [GeneralizedEnrichedQuantumLogic P] [GeneralizedEnrichedQuantumLogic Q]
    [GeneralizedEnrichedQuantumLogic R] (e : Q ≃geql R) {p : P → Q}
    (hp : IsParametrization p) : IsParametrization (e ∘ p) := by
  refine ⟨e.toEquiv.surjective.comp hp.surjective, by simp [hp.map_top], fun a b hab ↦ ?_,
    fun _ _ h ↦ e.map_le_map_iff.mpr (hp.mono h), fun a b ↦ by simp [hp.map_symmDiff],
    fun A B hle ↦ hp.areCompatible_of_le (e.map_le_map_iff.mp hle)⟩
  have hpab : Orthoposet.Orthogonal (p a) (p b) := hp.map_orthogonal hab
  have hepab : Orthoposet.Orthogonal (e (p a)) (e (p b)) :=
    e.toOrthoposetIso.map_orthogonal_iff.mpr hpab
  refine ⟨hepab, ?_⟩
  simp only [Function.comp_apply, hp.map_orthJoin hab, orthJoin_eq_symmDiff hpab, e.map_symmDiff,
    orthJoin_eq_symmDiff hepab]

end GEQLIso

namespace GeneralizedEnrichedQuantumLogic

private lemma prod_instOrthomodularPoset_eq_geql {Q : Type u} [GeneralizedEnrichedQuantumLogic Q]
    {B : Type v} [BooleanAlgebra B] [Nontrivial B] :
    (Prod.instOrthomodularPoset : OrthomodularPoset (Q × B)) =
      (toOrthomodularPoset : OrthomodularPoset (Q × B)) := rfl

/-- Product projection `Prod.fst : Q × B → Q` from the product of any GEQL `Q` with any
nontrivial Boolean algebra `B` is a parametrization. -/
theorem isParametrization_prod_fst {Q : Type u} [GeneralizedEnrichedQuantumLogic Q]
    {B : Type v} [BooleanAlgebra B] [Nontrivial B] :
    IsParametrization (Prod.fst : Q × B → Q) := by
  refine ⟨fun q ↦ ⟨(q, ⊥), rfl⟩, rfl, fun a b hab ↦ ⟨(Prod.orthogonal_iff.mp hab).1, ?_⟩,
    fun _ _ h ↦ h.1, fun a b ↦ prod_symmDiff_fst a b, fun x y hle ↦ ?_⟩
  · exact Prod.fst_orthJoin hab
  · refine Prod.areCompatible_iff.mpr ⟨OrthomodularPoset.AreCompatible.of_le hle, ?_⟩
    exact OrthomodularPoset.areCompatible_iff_exists_orth_triple.mpr
      ((OrthomodularPoset.isBoolean_of_booleanAlgebra B).exists_orth_triple x.2 y.2)

end GeneralizedEnrichedQuantumLogic

end Parametrizations

section Theorem2_11

namespace GeneralizedEnrichedQuantumLogic

/-- If `p : P → Q` is a parametrization between GEQLs and `P` is set-representable
(GEQL-isomorphic to an EQL), then `Q` is also set-representable. -/
theorem isSetRepresentable_of_isParametrization {P : Type u} {Q : Type v}
    [GeneralizedEnrichedQuantumLogic P] [GeneralizedEnrichedQuantumLogic Q]
    {p : P → Q} (hp : IsParametrization p) (hP : IsSetRepresentable P) :
    IsSetRepresentable Q := by
  obtain ⟨S, hSne, Δ, ⟨e⟩⟩ := hP
  let q : Δ → Q := p ∘ e.symm
  have hq : IsParametrization q := hp.comp_geqlIso e.symm
  have hcompat_sets : ∀ A B : Δ, q A ≤ q B →
      (A : Set S) ∩ (B : Set S) ∈ Δ ∧ (A : Set S) ∪ (B : Set S) ∈ Δ ∧
        (A : Set S) \ (B : Set S) ∈ Δ := fun A B hle ↦ by
    have hcomp : OrthomodularPoset.AreCompatible A B :=
      Δ.instOrthomodularPosetCoe_eq_geql ▸ hq.areCompatible_of_le hle
    have hinter : (A : Set S) ∩ (B : Set S) ∈ Δ :=
      EnrichedQuantumLogic.areCompatible_iff_inter_mem.mp hcomp
    have hunion : (A : Set S) ∪ (B : Set S) ∈ Δ :=
      EnrichedQuantumLogic.areCompatible_iff_union_mem.mp hcomp
    have hsdiff : (A : Set S) \ (B : Set S) ∈ Δ :=
      (Δ.sdiff_mem_iff_inter_mem A.2).mpr hinter
    exact ⟨hinter, hunion, hsdiff⟩
  have hunion_bot : ∀ E₁ E₂ : Δ, q E₁ = ⊥ → q E₂ = ⊥ →
      ∃ U₀ : Δ, q U₀ = ⊥ ∧ (E₁ : Set S) ∪ E₂ = U₀ := by
    intro E₁ E₂ hE₁ hE₂
    have hle : q E₁ ≤ q E₂ := by rw [hE₁, hE₂]
    obtain ⟨-, hunion, hsdiff⟩ := hcompat_sets E₁ E₂ hle
    let D₀ : Δ := ⟨(E₁ : Set S) \ E₂, hsdiff⟩
    let U₀ : Δ := ⟨(E₁ : Set S) ∪ E₂, hunion⟩
    have hD₀_bot : q D₀ = ⊥ :=
      le_bot_iff.mp ((hq.mono (show D₀ ≤ E₁ from Set.sdiff_subset)).trans_eq hE₁)
    have hU₀_eq : U₀ = Δ.symmDiff D₀ E₂ := Subtype.ext <| by
      ext x
      simp only [U₀, D₀, EnrichedQuantumLogic.coe_symmDiff, Set.mem_union, Set.mem_symmDiff,
        Set.mem_sdiff]
      tauto
    have hU₀_bot : q U₀ = ⊥ := by
      rw [hU₀_eq, ← EnrichedQuantumLogic.geql_symmDiff_eq Δ D₀ E₂, hq.map_symmDiff, hD₀_bot,
        hE₂, symmDiff_self]
    exact ⟨U₀, hU₀_bot, rfl⟩
  let M : Type u := {U : Ultrafilter S // ∀ E : Δ, q E = ⊥ → (E : Set S) ∉ U}
  let m : Q → Set M := fun x ↦ {U : M | ((hq.surjective x).choose : Set S) ∈ U.1}
  have hm_eq : ∀ (A : Δ) (U : M), U ∈ m (q A) ↔ (A : Set S) ∈ U.1 := fun A U ↦ by
    let A₁ : Δ := (hq.surjective (q A)).choose
    have hqeq : q A₁ = q A := (hq.surjective (q A)).choose_spec
    let D : Δ := Δ.symmDiff A₁ A
    have hD_bot : q D = ⊥ := by
      dsimp only [D]
      rw [← EnrichedQuantumLogic.geql_symmDiff_eq Δ A₁ A, hq.map_symmDiff, hqeq, symmDiff_self]
    have hD_notMem : _root_.symmDiff (A₁ : Set S) A ∉ U.1 := by
      rw [← EnrichedQuantumLogic.coe_symmDiff Δ A₁ A]
      exact U.2 D hD_bot
    change (A₁ : Set S) ∈ U.1 ↔ (A : Set S) ∈ U.1
    constructor
    · intro hA₁
      by_contra hA
      have hAc : (A : Set S)ᶜ ∈ U.1 := Ultrafilter.compl_mem_iff_notMem.mpr hA
      have hinter : (A₁ : Set S) ∩ (A : Set S)ᶜ ∈ U.1 := Filter.inter_mem hA₁ hAc
      exact hD_notMem (Filter.mem_of_superset hinter fun _ hx ↦ Or.inl hx)
    · intro hA
      by_contra hA₁
      have hA₁c : (A₁ : Set S)ᶜ ∈ U.1 := Ultrafilter.compl_mem_iff_notMem.mpr hA₁
      have hinter : (A : Set S) ∩ (A₁ : Set S)ᶜ ∈ U.1 := Filter.inter_mem hA hA₁c
      exact hD_notMem (Filter.mem_of_superset hinter fun _ hx ↦ Or.inr hx)
  have hm_symm : ∀ x y : Q, m (symmDiff x y) = _root_.symmDiff (m x) (m y) := by
    intro x y
    obtain ⟨A, rfl⟩ := hq.surjective x
    obtain ⟨B, rfl⟩ := hq.surjective y
    ext U
    have hsd : symmDiff (q A) (q B) = q (Δ.symmDiff A B) := by
      rw [← hq.map_symmDiff, EnrichedQuantumLogic.geql_symmDiff_eq]
    have hsd_set : _root_.symmDiff (A : Set S) B =
        ((A : Set S) ∩ (B : Set S)ᶜ) ∪ ((B : Set S) ∩ (A : Set S)ᶜ) := by
      ext z
      simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    have hmem_inter : ∀ X Y : Set S, X ∩ Y ∈ U.1 ↔ X ∈ U.1 ∧ Y ∈ U.1 :=
      fun X Y ↦ Filter.inter_mem_iff (f := (U.1 : Filter S))
    rw [hsd, Set.mem_symmDiff, hm_eq, hm_eq, hm_eq, EnrichedQuantumLogic.coe_symmDiff, hsd_set,
      Ultrafilter.union_mem_iff, hmem_inter, hmem_inter,
      Ultrafilter.compl_mem_iff_notMem, Ultrafilter.compl_mem_iff_notMem]
  have hm_orth : ∀ x y : Q, x ≤ yᶜ ↔ m x ⊆ (m y)ᶜ := by
    intro x y
    obtain ⟨A, rfl⟩ := hq.surjective x
    obtain ⟨C, rfl⟩ := hq.surjective y
    constructor
    · intro hle U hU_A hU_C
      have hACc : @OrthomodularPoset.AreCompatible Δ Δ.instOrthomodularPosetCoe A Cᶜ :=
        Δ.instOrthomodularPosetCoe_eq_geql ▸
          hq.areCompatible_of_le (by rw [hq.map_compl]; exact hle)
      have hAC : @OrthomodularPoset.AreCompatible Δ Δ.instOrthomodularPosetCoe A C :=
        (@OrthomodularPoset.areCompatible_compl_right_iff Δ Δ.instOrthomodularPosetCoe A C).mp hACc
      have hinter : (A : Set S) ∩ (C : Set S) ∈ Δ :=
        EnrichedQuantumLogic.areCompatible_iff_inter_mem.mp hAC
      let K : Δ := ⟨(A : Set S) ∩ (C : Set S), hinter⟩
      have hK_le_A : q K ≤ q A := hq.mono Set.inter_subset_left
      have hK_le_C : q K ≤ q C := hq.mono Set.inter_subset_right
      have hK_bot : q K = ⊥ := le_bot_iff.mp ((Orthoposet.isGLB_compl (q C)).2 (by
        rintro _ (rfl | rfl) <;> [exact hK_le_C; exact hK_le_A.trans hle]))
      have hK_U : (K : Set S) ∈ U.1 :=
        Filter.inter_mem ((hm_eq A U).mp hU_A) ((hm_eq C U).mp hU_C)
      exact U.2 K hK_bot hK_U
    · intro hsub
      have hexE : ∃ E : Δ, q E = ⊥ ∧ (A : Set S) ∩ (C : Set S) ⊆ E := by
        by_contra hno
        push Not at hno
        let F : Filter S :=
          { sets := {X : Set S | ∃ E : Δ, q E = ⊥ ∧ ((A : Set S) ∩ C) \ E ⊆ X}
            univ_sets := ⟨⊥, hq.map_bot, Set.subset_univ _⟩
            sets_of_superset := fun ⟨E, hE0, hEX⟩ hXY ↦ ⟨E, hE0, hEX.trans hXY⟩
            inter_sets := fun ⟨E₁, hE₁, hX₁⟩ ⟨E₂, hE₂, hX₂⟩ ↦ by
              obtain ⟨U₀, hU₀, hU₀_eq⟩ := hunion_bot E₁ E₂ hE₁ hE₂
              refine ⟨U₀, hU₀, fun z hz ↦ ⟨hX₁ ⟨hz.1, fun h1 ↦ hz.2 ?_⟩,
                hX₂ ⟨hz.1, fun h2 ↦ hz.2 ?_⟩⟩⟩
              · rw [← hU₀_eq]; exact Or.inl h1
              · rw [← hU₀_eq]; exact Or.inr h2 }
        have hF_neBot : F.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
          rw [← Filter.empty_mem_iff_bot] at hbot
          obtain ⟨E, hE0, hEsub⟩ := hbot
          exact hno E hE0 fun z hz ↦ by_contra fun hzE ↦ hEsub ⟨hz, hzE⟩
        obtain ⟨U, hUF⟩ := Ultrafilter.exists_le F
        have hUM : ∀ E : Δ, q E = ⊥ → (E : Set S) ∉ U := fun E hE0 hEU ↦ by
          have hEc : (E : Set S)ᶜ ∈ F := ⟨E, hE0, fun z hz ↦ hz.2⟩
          exact absurd (Filter.inter_mem hEU (hUF hEc))
            (by rw [Set.inter_compl_self]; exact U.empty_notMem)
        have hA_U : (A : Set S) ∈ U := hUF ⟨⊥, hq.map_bot, fun z hz ↦ hz.1.1⟩
        have hC_U : (C : Set S) ∈ U := hUF ⟨⊥, hq.map_bot, fun z hz ↦ hz.1.2⟩
        let UM : M := ⟨U, hUM⟩
        exact hsub ((hm_eq A UM).mpr hA_U) ((hm_eq C UM).mpr hC_U)
      obtain ⟨E, hE0, hsub'⟩ := hexE
      have hEA : q E ≤ q A := by rw [hE0]; exact bot_le
      obtain ⟨hinter, -, hsdiff⟩ := hcompat_sets E A hEA
      have hinter' : (A : Set S) ∩ (E : Set S) ∈ Δ := by rw [Set.inter_comm]; exact hinter
      have hsdiff' : (A : Set S) \ (E : Set S) ∈ Δ := (Δ.sdiff_mem_iff_inter_mem A.2).mpr hinter'
      let A' : Δ := ⟨(A : Set S) \ (E : Set S), hsdiff'⟩
      let AE : Δ := ⟨(A : Set S) ∩ (E : Set S), hinter'⟩
      have hAE_bot : q AE = ⊥ :=
        le_bot_iff.mp ((hq.mono (show AE ≤ E from Set.inter_subset_right)).trans_eq hE0)
      have hA_eq : A = Δ.symmDiff A' AE := Subtype.ext <| by
        ext z
        simp only [A', AE, EnrichedQuantumLogic.coe_symmDiff, Set.mem_symmDiff, Set.mem_sdiff,
          Set.mem_inter_iff]
        tauto
      have hqA_eq : q A = q A' := by
        rw [hA_eq, ← EnrichedQuantumLogic.geql_symmDiff_eq Δ A' AE, hq.map_symmDiff, hAE_bot,
          symmDiff_bot]
      have hA'_le_Cc : A' ≤ Cᶜ := fun z hzA' hzC ↦ hzA'.2 (hsub' ⟨hzA'.1, hzC⟩)
      rw [hqA_eq, ← hq.map_compl]
      exact hq.mono hA'_le_Cc
  exact isSetRepresentable_of_setMap m hm_orth hm_symm

end GeneralizedEnrichedQuantumLogic

end Theorem2_11

section JointIntendedDomainWitness

namespace GeneralizedEnrichedQuantumLogic

/-- Concrete non-Boolean, non-lattice EQL on `Fin 6` consisting of even-cardinality subsets. -/
def witnessSixEQL : EnrichedQuantumLogic (Fin 6) :=
  EnrichedQuantumLogic.evenCardEQL (Fin 6) (by decide)

/-- Explicit EQL on `Fin 6 ⊕ Fin 2` realizing the product `witnessSixEQL × Bool`. -/
def witnessSixProdEQL : EnrichedQuantumLogic (Fin 6 ⊕ Fin 2) where
  carrier := {U : Set (Fin 6 ⊕ Fin 2) |
    (Sum.inl ⁻¹' U) ∈ witnessSixEQL ∧ (Sum.inr ⁻¹' U = ∅ ∨ Sum.inr ⁻¹' U = Set.univ)}
  univ_mem' := ⟨witnessSixEQL.univ_mem, Or.inr rfl⟩
  symmDiff_mem' {U V} hU hV := by
    refine ⟨?_, ?_⟩
    · rw [Set.preimage_symmDiff]
      exact witnessSixEQL.symmDiff_mem hU.1 hV.1
    · rw [Set.preimage_symmDiff]
      rcases hU.2 with hU0 | hU1 <;> rcases hV.2 with hV0 | hV1
      · left; simp [hU0, hV0]
      · right; simp [hU0, hV1]
      · right; simp [hU1, hV0]
      · left; simp [hU1, hV1]

/-- Explicit GEQL isomorphism between `witnessSixEQL × Bool` and `witnessSixProdEQL`. -/
noncomputable def witnessSixProdIso : (witnessSixEQL × Bool) ≃geql witnessSixProdEQL :=
  let toSet : witnessSixEQL × Bool → Set (Fin 6 ⊕ Fin 2) := fun p ↦
    {z | match z with | Sum.inl i => i ∈ (p.1 : Set (Fin 6)) | Sum.inr _ => p.2 = true}
  have hmem : ∀ p : witnessSixEQL × Bool, toSet p ∈ witnessSixProdEQL := fun ⟨A, b⟩ ↦ by
    refine ⟨A.2, ?_⟩
    cases b
    · left; ext j; simp [toSet]
    · right; ext j; simp [toSet]
  let eOrd : (witnessSixEQL × Bool) ≃o witnessSixProdEQL :=
    { toFun := fun p ↦ ⟨toSet p, hmem p⟩
      invFun := fun U ↦ (⟨Sum.inl ⁻¹' U.1, U.2.1⟩,
        @decide (Sum.inr (0 : Fin 2) ∈ (U : Set (Fin 6 ⊕ Fin 2))) (Classical.propDecidable _))
      left_inv := fun ⟨A, b⟩ ↦ Prod.ext (Subtype.ext rfl) (by cases b <;> simp [toSet])
      right_inv := fun U ↦ Subtype.ext <| by
        ext z
        rcases z with i | j
        · rfl
        · rcases U.2.2 with h0 | h1
          · have h0' : Sum.inr (0 : Fin 2) ∉ (U : Set (Fin 6 ⊕ Fin 2)) := by
              intro hz; have : (0 : Fin 2) ∈ Sum.inr ⁻¹' (U : Set (Fin 6 ⊕ Fin 2)) := hz
              rw [h0] at this; exact this
            have hj' : Sum.inr j ∉ (U : Set (Fin 6 ⊕ Fin 2)) := by
              intro hz; have : j ∈ Sum.inr ⁻¹' (U : Set (Fin 6 ⊕ Fin 2)) := hz
              rw [h0] at this; exact this
            simp [toSet, h0', hj']
          · have h0' : Sum.inr (0 : Fin 2) ∈ (U : Set (Fin 6 ⊕ Fin 2)) := by
              change (0 : Fin 2) ∈ Sum.inr ⁻¹' (U : Set (Fin 6 ⊕ Fin 2))
              rw [h1]; trivial
            have hj' : Sum.inr j ∈ (U : Set (Fin 6 ⊕ Fin 2)) := by
              change j ∈ Sum.inr ⁻¹' (U : Set (Fin 6 ⊕ Fin 2))
              rw [h1]; trivial
            simp [toSet, h0', hj']
      map_rel_iff' := by
        rintro ⟨A₁, b₁⟩ ⟨A₂, b₂⟩
        constructor
        · intro h
          refine ⟨fun i hi ↦ h (show Sum.inl i ∈ toSet (A₁, b₁) from hi), ?_⟩
          cases b₁
          · exact bot_le
          · cases b₂
            · exact absurd (h (show Sum.inr (0 : Fin 2) ∈ toSet (A₁, true) from rfl))
                (by simp [toSet])
            · exact le_rfl
        · rintro ⟨hA, hb⟩ z hz
          rcases z with i | j
          · exact hA hz
          · cases b₁ <;> cases b₂
            · exact False.elim (by simp [toSet] at hz)
            · trivial
            · dsimp only at hb; exact absurd hb (by decide)
            · trivial }
  { toOrthoposetIso := OrthoposetIso.ofOrderIsoCompl eOrd fun ⟨A, b⟩ ↦ Subtype.ext <| by
      change toSet ((A, b)ᶜ) = (toSet (A, b))ᶜ
      ext z
      rcases z with i | j
      · rfl
      · dsimp only [toSet]
        change (((A, b)ᶜ).2 = true) ↔ ¬ (b = true)
        have hc : ((A, b)ᶜ).2 = bᶜ := rfl
        rw [hc]
        cases b <;> decide
    map_symmDiff' := fun ⟨A₁, b₁⟩ ⟨A₂, b₂⟩ ↦ Subtype.ext <| by
      rw [EnrichedQuantumLogic.geql_symmDiff_eq, EnrichedQuantumLogic.coe_symmDiff]
      simp only [OrthoposetIso.toHom_apply, OrthoposetIso.ofOrderIsoCompl_apply]
      change toSet (symmDiff (A₁, b₁) (A₂, b₂)) = _root_.symmDiff (toSet (A₁, b₁)) (toSet (A₂, b₂))
      ext z
      rcases z with i | j
      · change i ∈ ((symmDiff (A₁, b₁) (A₂, b₂)).1 : Set (Fin 6)) ↔ _
        rw [prod_symmDiff_fst, EnrichedQuantumLogic.geql_symmDiff_eq,
          EnrichedQuantumLogic.coe_symmDiff]
        simp only [toSet, Set.mem_symmDiff, Set.mem_ofPred_eq]
      · change (symmDiff (A₁, b₁) (A₂, b₂)).2 = true ↔ _
        rw [prod_symmDiff_snd]
        change (symmDiff b₁ b₂ = true) ↔ (b₁ = true ∧ ¬b₂ = true) ∨ (b₂ = true ∧ ¬b₁ = true)
        cases b₁ <;> cases b₂ <;> decide }

/-- `witnessSixEQL × Bool` is set-representable. -/
theorem witnessSixProd_isSetRepresentable : IsSetRepresentable (witnessSixEQL × Bool) :=
  ⟨Fin 6 ⊕ Fin 2, inferInstance, witnessSixProdEQL, ⟨witnessSixProdIso⟩⟩

/-- `witnessSixEQL × Bool` contains non-compatible pairs, hence is non-Boolean. -/
theorem witnessSixProd_not_isBoolean :
    ∃ x y : witnessSixEQL × Bool, ¬ OrthomodularPoset.AreCompatible x y := by
  let A : witnessSixEQL := ⟨({0, 1} : Finset (Fin 6)), by
    rw [witnessSixEQL, EnrichedQuantumLogic.mem_evenCardEQL_iff, Set.ncard_coe_finset]; decide⟩
  let B : witnessSixEQL := ⟨({1, 2} : Finset (Fin 6)), by
    rw [witnessSixEQL, EnrichedQuantumLogic.mem_evenCardEQL_iff, Set.ncard_coe_finset]; decide⟩
  refine ⟨(A, false), (B, false), fun h ↦ ?_⟩
  have hAB : OrthomodularPoset.AreCompatible A B := (Prod.areCompatible_iff.mp h).1
  have hinter := EnrichedQuantumLogic.areCompatible_iff_inter_mem.mp hAB
  dsimp only [witnessSixEQL] at hinter
  rw [EnrichedQuantumLogic.mem_evenCardEQL_iff] at hinter
  have h1 : ((A : Set (Fin 6)) ∩ B).ncard = 1 := by
    have heq : (A : Set (Fin 6)) ∩ B = {1} := by
      ext x; simp only [A, B, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, Set.mem_singleton_iff]
      fin_cases x <;> decide
    rw [heq, Set.ncard_singleton]
  rw [h1] at hinter
  exact absurd hinter (by decide)

/-- The projection `Prod.fst : witnessSixEQL × Bool → witnessSixEQL` is not injective. -/
theorem witnessSixProd_fst_not_injective :
    ¬ Function.Injective (Prod.fst : witnessSixEQL × Bool → witnessSixEQL) := fun h ↦
  Bool.false_ne_true (congrArg Prod.snd (@h ((⊥ : witnessSixEQL), false) (⊥, true) rfl))

/-- The projection `Prod.fst : witnessSixEQL × Bool → witnessSixEQL` is a parametrization. -/
theorem witnessSixProd_fst_isParametrization :
    IsParametrization (Prod.fst : witnessSixEQL × Bool → witnessSixEQL) :=
  isParametrization_prod_fst

/-- Joint non-vacuity witness for `isSetRepresentable_of_isParametrization` on an intended-domain
non-Boolean, non-injective parametrized EQL. -/
theorem witnessSixProd_fst_joint_witness :
    IsParametrization (Prod.fst : witnessSixEQL × Bool → witnessSixEQL) ∧
      IsSetRepresentable (witnessSixEQL × Bool) ∧
      (∃ x y : witnessSixEQL × Bool, ¬ OrthomodularPoset.AreCompatible x y) ∧
      ¬ Function.Injective (Prod.fst : witnessSixEQL × Bool → witnessSixEQL) :=
  ⟨witnessSixProd_fst_isParametrization, witnessSixProd_isSetRepresentable,
    witnessSixProd_not_isBoolean, witnessSixProd_fst_not_injective⟩

end GeneralizedEnrichedQuantumLogic

end JointIntendedDomainWitness

end Papers.arxiv_2401_13651
