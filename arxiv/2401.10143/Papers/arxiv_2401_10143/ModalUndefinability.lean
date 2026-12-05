module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar, Alessandra
Palmigiano, and Mattia Panettiere, "Labelled calculi for the logics of rough concepts",
arXiv:2401.10143 (v1), https://arxiv.org/abs/2401.10143v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Logic.Modal.Correspondence
public import Mathlib.Order.Concept

/-!
# Kripke-to-Polarity Undefinability and Rough Formal Context Relations

Foundational classical modal undefinability witnesses, Kripke-to-polarity liftings, and rough
formal context approximation relations and characterization lemmas for `arXiv:2401.10143v1`.

## Main declarations

- **Classical modal non-definability building blocks**:
  `irreflCycle2`, `irreflCycle2_def`, `mem_irreflCycle2_iff`, `irrefl_irreflCycle2`, `reflLoop1`,
  `reflLoop1_def`, `mem_reflLoop1`, `not_irrefl_reflLoop1`,
  `isFrameBoundedMorphism_irreflCycle2_reflLoop1`, `not_modalDefinable_irrefl`, `arrowFrame2`,
  `arrowFrame2_def`, `mem_arrowFrame2_iff`, `compl_trans_arrowFrame2`,
  `not_compl_trans_disjUnion_arrowFrame2`, `not_modalDefinable_compl_trans`.
- **Kripke-to-polarity lifting**:
  `neRel`, `neRel_def`, `neRel_iff`, `upperPolar_neRel`, `lowerPolar_neRel`, `isExtent_neRel`,
  `isIntent_neRel`, `conceptNeRelOrderIso`, `conceptNeRelOrderIso_def`,
  `conceptNeRelOrderIso_apply`, `conceptNeRelOrderIso_symm_apply_extent`,
  `conceptNeRelOrderIso_symm_apply_intent`, `complRel`, `complRel_def`, `complRel_iff`,
  `lowerPolar_complRel_eq`, `refl_complRel_iff`, `trans_complRel_iff`.
- **Rough formal context approximation relations and lemmas**:
  `laxApprox`, `laxApprox_def`, `laxApprox_iff`, `strictApprox`, `strictApprox_def`,
  `strictApprox_iff`, `strictApproxConv`, `strictApproxConv_def`, `strictApproxConv_iff`,
  `strictApprox_le_I_of_refl`, `I_le_laxApprox_of_refl`, `strictApproxConv_iff_forall_swap`,
  `strictApproxConv_eq_relComp_swap_I_E`, `strictApproxConv_iff_forall_swap_of_equivalence`,
  `strictApproxConv_eq_relComp_swap_I_E_of_equivalence`, `refl_iff_strictApprox_subset_I`,
  `trans_iff_strictApprox_subset_iComp`, `exists_iCompat_equiv_not_iCompat_strictApprox`,
  `forall_lowerPolar_iff_subset_biInter`, `biInter_lowerPolar_eq_extent`,
  `subset_extent_iff_forall_lowerPolar`.

## Source correspondence

- `main.tex`:
  `irreflCycle2`, `irrefl_irreflCycle2`, `reflLoop1`, `not_irrefl_reflLoop1`,
  `isFrameBoundedMorphism_irreflCycle2_reflLoop1`, `not_modalDefinable_irrefl`, `arrowFrame2`,
  `compl_trans_arrowFrame2`, `not_compl_trans_disjUnion_arrowFrame2`,
  `not_modalDefinable_compl_trans`, `neRel`, `upperPolar_neRel`, `lowerPolar_neRel`,
  `isExtent_neRel`, `isIntent_neRel`, `conceptNeRelOrderIso`, `complRel`,
  `lowerPolar_complRel_eq`, `refl_complRel_iff`, `trans_complRel_iff`.
- `main.tex`:
  `laxApprox`, `strictApprox`, `strictApproxConv`, `strictApprox_le_I_of_refl`,
  `I_le_laxApprox_of_refl`, and footnote 3 counterexample
  `exists_iCompat_equiv_not_iCompat_strictApprox`.
- `main.tex`:
  `strictApproxConv_iff_forall_swap`, `strictApproxConv_eq_relComp_swap_I_E`,
  `strictApproxConv_iff_forall_swap_of_equivalence`,
  `strictApproxConv_eq_relComp_swap_I_E_of_equivalence`.
- `main.tex`:
  `refl_iff_strictApprox_subset_I`, `trans_iff_strictApprox_subset_iComp`.
- `kent_calculus.tex`:
  `forall_lowerPolar_iff_subset_biInter`, `biInter_lowerPolar_eq_extent`,
  `subset_extent_iff_forall_lowerPolar`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

section ModalNonDefinability

universe u

/-- The irreflexive 2-cycle Kripke frame on `Fin 2`, where `a` accesses `b` iff `a ≠ b`. -/
def irreflCycle2 : SetRel (Fin 2) (Fin 2) := {p | p.1 ≠ p.2}

/-- Definitional expansion of `irreflCycle2`. -/
lemma irreflCycle2_def : irreflCycle2 = {p : Fin 2 × Fin 2 | p.1 ≠ p.2} := rfl

/-- Membership characterization for `irreflCycle2`. -/
@[simp, grind =]
theorem mem_irreflCycle2_iff {a b : Fin 2} : (a, b) ∈ irreflCycle2 ↔ a ≠ b := Iff.rfl

/-- The frame `irreflCycle2` is irreflexive. -/
theorem irrefl_irreflCycle2 : ∀ w : Fin 2, (w, w) ∉ irreflCycle2 :=
  fun _ h ↦ h rfl

/-- The 1-world reflexive loop Kripke frame on `PUnit`. -/
def reflLoop1 : SetRel PUnit.{1} PUnit.{1} := Set.univ

/-- Definitional expansion of `reflLoop1`. -/
lemma reflLoop1_def : reflLoop1 = (Set.univ : SetRel PUnit.{1} PUnit.{1}) := rfl

/-- Every pair belongs to `reflLoop1`. -/
@[simp]
theorem mem_reflLoop1 (a b : PUnit.{1}) : (a, b) ∈ reflLoop1 := Set.mem_univ _

/-- The frame `reflLoop1` is not irreflexive. -/
theorem not_irrefl_reflLoop1 : ¬ ∀ w : PUnit.{1}, (w, w) ∉ reflLoop1 :=
  fun h ↦ h PUnit.unit (Set.mem_univ _)

/-- The constant map `Fin 2 → PUnit` is a surjective frame bounded morphism from `irreflCycle2`
to `reflLoop1`. -/
theorem isFrameBoundedMorphism_irreflCycle2_reflLoop1 :
    SetRel.IsFrameBoundedMorphism irreflCycle2 reflLoop1 (fun _ ↦ PUnit.unit) ∧
      Function.Surjective (fun _ : Fin 2 ↦ PUnit.unit) := by
  refine ⟨⟨fun _ _ _ ↦ Set.mem_univ _, fun w u _ ↦ ?_⟩, fun ⟨⟩ ↦ ⟨0, rfl⟩⟩
  rcases w with ⟨_ | _ | n, hn⟩
  · exact ⟨1, fun heq ↦ by have hval : (0 : ℕ) = 1 := congrArg Fin.val heq; omega, rfl⟩
  · exact ⟨0, fun heq ↦ by have hval : (1 : ℕ) = 0 := congrArg Fin.val heq; omega, rfl⟩
  · omega

/-- No set of classical modal formulas defines the class of irreflexive Kripke frames. -/
theorem not_modalDefinable_irrefl {K : Type u} (S : Set (ModalFormula K)) :
    ¬ (∀ (W : Type) (R : SetRel W W),
      (∀ φ ∈ S, φ.ValidOnFrame R) ↔ ∀ w, (w, w) ∉ R) := by
  intro h
  have hvalid2 : ∀ φ ∈ S, φ.ValidOnFrame irreflCycle2 :=
    (h (Fin 2) irreflCycle2).mpr irrefl_irreflCycle2
  obtain ⟨hbm, hsurj⟩ := isFrameBoundedMorphism_irreflCycle2_reflLoop1
  have hvalid1 : ∀ φ ∈ S, φ.ValidOnFrame reflLoop1 :=
    fun φ hφ ↦ hbm.validOnFrame_of_surjective hsurj (hvalid2 φ hφ)
  exact not_irrefl_reflLoop1 ((h PUnit reflLoop1).mp hvalid1)

/-- The 2-world directed edge frame `{(0, 1)}` on `Fin 2`. -/
def arrowFrame2 : SetRel (Fin 2) (Fin 2) := {(0, 1)}

/-- Definitional expansion of `arrowFrame2`. -/
lemma arrowFrame2_def : arrowFrame2 = ({(0, 1)} : SetRel (Fin 2) (Fin 2)) := rfl

/-- Membership characterization for `arrowFrame2`. -/
@[simp, grind =]
theorem mem_arrowFrame2_iff {a b : Fin 2} :
    (a, b) ∈ arrowFrame2 ↔ a = 0 ∧ b = 1 := by
  simp only [arrowFrame2_def, Set.mem_singleton_iff, Prod.mk.injEq]

/-- The complement of `arrowFrame2` is transitive. -/
theorem compl_trans_arrowFrame2 :
    ∀ a b c : Fin 2, (a, b) ∉ arrowFrame2 → (b, c) ∉ arrowFrame2 → (a, c) ∉ arrowFrame2 := by
  intro a b c hab hbc hac
  simp only [mem_arrowFrame2_iff] at hab hbc hac
  rcases hac with ⟨rfl, rfl⟩
  rcases b with ⟨_ | _ | n, hn⟩
  · exact hbc ⟨rfl, rfl⟩
  · exact hab ⟨rfl, rfl⟩
  · omega

/-- The complement of `arrowFrame2.disjUnion arrowFrame2` is not transitive, witnessed by
`Sum.inl 0`, `Sum.inr 0`, and `Sum.inl 1`. -/
theorem not_compl_trans_disjUnion_arrowFrame2 :
    ¬ ∀ a b c, (a, b) ∉ arrowFrame2.disjUnion arrowFrame2 →
      (b, c) ∉ arrowFrame2.disjUnion arrowFrame2 →
      (a, c) ∉ arrowFrame2.disjUnion arrowFrame2 := by
  intro h
  have h01 : (Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2)) ∉
      arrowFrame2.disjUnion arrowFrame2 :=
    h (Sum.inl 0) (Sum.inr 0) (Sum.inl 1)
      SetRel.not_inl_inr_mem_disjUnion SetRel.not_inr_inl_mem_disjUnion
  exact h01 (SetRel.inl_inl_mem_disjUnion.mpr (mem_arrowFrame2_iff.mpr ⟨rfl, rfl⟩))

/-- No set of classical modal formulas defines the class of Kripke frames whose complement relation
is transitive. -/
theorem not_modalDefinable_compl_trans {K : Type u} (S : Set (ModalFormula K)) :
    ¬ (∀ (W : Type) (R : SetRel W W),
      (∀ φ ∈ S, φ.ValidOnFrame R) ↔ ∀ a b c, (a, b) ∉ R → (b, c) ∉ R → (a, c) ∉ R) := by
  intro h
  have hvalid2 : ∀ φ ∈ S, φ.ValidOnFrame arrowFrame2 :=
    (h (Fin 2) arrowFrame2).mpr compl_trans_arrowFrame2
  have hvalidUnion : ∀ φ ∈ S, φ.ValidOnFrame (arrowFrame2.disjUnion arrowFrame2) :=
    fun φ hφ ↦ ModalFormula.validOnFrame_disjUnion_iff.mpr ⟨hvalid2 φ hφ, hvalid2 φ hφ⟩
  exact not_compl_trans_disjUnion_arrowFrame2
    ((h (Fin 2 ⊕ Fin 2) (arrowFrame2.disjUnion arrowFrame2)).mp hvalidUnion)

end ModalNonDefinability

section KripkePolarityLifting

/-- The inequality incidence relation $I_{\Delta^c} = ( \cdot \neq \cdot )$ on a type `W`,
forming the polarity $\mathbb{P}_W = (W, W, I_{\Delta^c})$. -/
def neRel (W : Type*) : W → W → Prop := (· ≠ ·)

/-- Definitional expansion of `neRel`. -/
lemma neRel_def (W : Type*) : neRel W = (· ≠ ·) := rfl

/-- Unfolding characterization of `neRel`. -/
@[simp, grind =]
theorem neRel_iff {W : Type*} {a b : W} : neRel W a b ↔ a ≠ b := Iff.rfl

/-- The upper polar of a set `s : Set W` under `neRel W` is its complement `sᶜ`. -/
@[simp, grind =]
theorem upperPolar_neRel {W : Type*} (s : Set W) : upperPolar (neRel W) s = sᶜ := by
  ext x
  exact ⟨fun h hx ↦ h hx rfl, fun hx _ ha heq ↦ hx (heq ▸ ha)⟩

/-- The lower polar of a set `t : Set W` under `neRel W` is its complement `tᶜ`. -/
@[simp, grind =]
theorem lowerPolar_neRel {W : Type*} (t : Set W) : lowerPolar (neRel W) t = tᶜ := by
  ext a
  exact ⟨fun h ha ↦ h ha rfl, fun ha _ hx heq ↦ ha (heq ▸ hx)⟩

/-- Every subset `s : Set W` is an extent of `neRel W`. -/
theorem isExtent_neRel {W : Type*} (s : Set W) : Order.IsExtent (neRel W) s :=
  ⟨sᶜ, by rw [lowerPolar_neRel, compl_compl]⟩

/-- Every subset `t : Set W` is an intent of `neRel W`. -/
theorem isIntent_neRel {W : Type*} (t : Set W) : Order.IsIntent (neRel W) t :=
  ⟨tᶜ, by rw [upperPolar_neRel, compl_compl]⟩

/-- Canonical order isomorphism $\mathbb{P}_W^+ \cong \mathcal{P}(W)$ between the concept
lattice of `neRel W` and `Set W`. -/
def conceptNeRelOrderIso (W : Type*) : Concept W W (neRel W) ≃o Set W where
  toFun c := c.extent
  invFun s := ⟨s, sᶜ, upperPolar_neRel s, by rw [lowerPolar_neRel, compl_compl]⟩
  left_inv _ := Concept.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional expansion of `conceptNeRelOrderIso`. -/
lemma conceptNeRelOrderIso_def (W : Type*) :
    conceptNeRelOrderIso W =
      { toFun := Concept.extent
        invFun := fun s ↦ ⟨s, sᶜ, upperPolar_neRel s, by rw [lowerPolar_neRel, compl_compl]⟩
        left_inv := fun _ ↦ Concept.ext rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl } := rfl

/-- Evaluating `conceptNeRelOrderIso W` on a concept returns its extent. -/
@[simp, grind =]
theorem conceptNeRelOrderIso_apply {W : Type*} (c : Concept W W (neRel W)) :
    conceptNeRelOrderIso W c = c.extent := rfl

/-- The extent of `(conceptNeRelOrderIso W).symm s` equals `s`. -/
@[simp, grind =]
theorem conceptNeRelOrderIso_symm_apply_extent {W : Type*} (s : Set W) :
    ((conceptNeRelOrderIso W).symm s).extent = s := rfl

/-- The intent of `(conceptNeRelOrderIso W).symm s` equals `sᶜ`. -/
@[simp, grind =]
theorem conceptNeRelOrderIso_symm_apply_intent {W : Type*} (s : Set W) :
    ((conceptNeRelOrderIso W).symm s).intent = sᶜ := rfl

/-- The complement relation $H_{R^c}(a, b) \iff (a, b) \notin R$ associated with `R : SetRel W W`.
-/
def complRel {W : Type*} (R : SetRel W W) : W → W → Prop := fun a b ↦ (a, b) ∉ R

/-- Definitional expansion of `complRel`. -/
lemma complRel_def {W : Type*} (R : SetRel W W) : complRel R = fun a b ↦ (a, b) ∉ R := rfl

/-- Unfolding characterization of `complRel`. -/
@[simp, grind =]
theorem complRel_iff {W : Type*} {R : SetRel W W} {a b : W} :
    complRel R a b ↔ (a, b) ∉ R := Iff.rfl

/-- Lower polar along `complRel R` equals the box-negation set
`{a | ∀ b, (a, b) ∈ R → b ∉ s}`. -/
theorem lowerPolar_complRel_eq {W : Type*} (R : SetRel W W) (s : Set W) :
    lowerPolar (complRel R) s = {a | ∀ b, (a, b) ∈ R → b ∉ s} := by
  ext a
  exact ⟨fun h b hab hbs ↦ h hbs hab, fun h b hbs hab ↦ h b hab hbs⟩

/-- `complRel R` is reflexive iff `R` is irreflexive. -/
theorem refl_complRel_iff {W : Type*} (R : SetRel W W) :
    (∀ a, complRel R a a) ↔ ∀ w, (w, w) ∉ R := Iff.rfl

/-- `complRel R` is transitive iff the complement of `R` is transitive. -/
theorem trans_complRel_iff {W : Type*} (R : SetRel W W) :
    (∀ a b c, complRel R a b → complRel R b c → complRel R a c) ↔
      ∀ a b c, (a, b) ∉ R → (b, c) ∉ R → (a, c) ∉ R := Iff.rfl

end KripkePolarityLifting

section RoughFormalContextApproximations

variable {A X : Type*}

/-- Lax (upper) approximation relation $a R_\Box x \iff \exists b, a E b \land b I x$. -/
def laxApprox (I : A → X → Prop) (E : A → A → Prop) (a : A) (x : X) : Prop :=
  ∃ b, E a b ∧ I b x

/-- Definitional expansion of `laxApprox`. -/
lemma laxApprox_def (I : A → X → Prop) (E : A → A → Prop) (a : A) (x : X) :
    laxApprox I E a x = ∃ b, E a b ∧ I b x := rfl

/-- Unfolding characterization of `laxApprox`. -/
@[simp, grind =]
theorem laxApprox_iff {I : A → X → Prop} {E : A → A → Prop} {a : A} {x : X} :
    laxApprox I E a x ↔ ∃ b, E a b ∧ I b x := Iff.rfl

/-- Strict (lower) approximation relation $a S_\Box x \iff \forall b, a E b \to b I x$. -/
def strictApprox (I : A → X → Prop) (E : A → A → Prop) (a : A) (x : X) : Prop :=
  ∀ b, E a b → I b x

/-- Definitional expansion of `strictApprox`. -/
lemma strictApprox_def (I : A → X → Prop) (E : A → A → Prop) (a : A) (x : X) :
    strictApprox I E a x = ∀ b, E a b → I b x := rfl

/-- Unfolding characterization of `strictApprox`. -/
@[simp, grind =]
theorem strictApprox_iff {I : A → X → Prop} {E : A → A → Prop} {a : A} {x : X} :
    strictApprox I E a x ↔ ∀ b, E a b → I b x := Iff.rfl

/-- Converse strict approximation relation $x S_\Diamondblack a \iff a S_\Box x$. -/
def strictApproxConv (I : A → X → Prop) (E : A → A → Prop) (x : X) (a : A) : Prop :=
  strictApprox I E a x

/-- Definitional expansion of `strictApproxConv`. -/
lemma strictApproxConv_def (I : A → X → Prop) (E : A → A → Prop) (x : X) (a : A) :
    strictApproxConv I E x a = strictApprox I E a x := rfl

/-- Unfolding characterization of `strictApproxConv`. -/
@[simp, grind =]
theorem strictApproxConv_iff {I : A → X → Prop} {E : A → A → Prop} {x : X} {a : A} :
    strictApproxConv I E x a ↔ strictApprox I E a x := Iff.rfl

/-- When `E` is reflexive, `strictApprox I E ≤ I`. -/
theorem strictApprox_le_I_of_refl {I : A → X → Prop} {E : A → A → Prop} (hE : ∀ a, E a a) :
    strictApprox I E ≤ I :=
  fun a _ hax ↦ hax a (hE a)

/-- When `E` is reflexive, `I ≤ laxApprox I E`. -/
theorem I_le_laxApprox_of_refl {I : A → X → Prop} {E : A → A → Prop} (hE : ∀ a, E a a) :
    I ≤ laxApprox I E :=
  fun a _ hax ↦ ⟨a, hE a, hax⟩

/-- When `E` is symmetric, `strictApproxConv I E x a` holds iff `∀ b, E b a → Function.swap I x b`.
-/
theorem strictApproxConv_iff_forall_swap {I : A → X → Prop} {E : A → A → Prop}
    (hE : Std.Symm E) (x : X) (a : A) :
    strictApproxConv I E x a ↔ ∀ b, E b a → Function.swap I x b :=
  ⟨fun h b hb ↦ h b (hE.symm _ _ hb), fun h b hb ↦ h b (hE.symm _ _ hb)⟩

/-- When `E` is symmetric, `strictApproxConv I E x a` holds iff
`x ∈ lowerPolar (Function.swap I) (lowerPolar E {a})`, i.e., $S_\Diamondblack = J ; E$. -/
theorem strictApproxConv_eq_relComp_swap_I_E {I : A → X → Prop} {E : A → A → Prop}
    (hE : Std.Symm E) (x : X) (a : A) :
    strictApproxConv I E x a ↔ x ∈ lowerPolar (Function.swap I) (lowerPolar E {a}) := by
  rw [strictApproxConv_iff_forall_swap hE]
  exact ⟨fun h _ hb ↦ h _ ((mem_lowerPolar_singleton E).mp hb),
    fun h _ hb ↦ h ((mem_lowerPolar_singleton E).mpr hb)⟩

/-- Equivalence-relation corollary for `strictApproxConv_iff_forall_swap`. -/
theorem strictApproxConv_iff_forall_swap_of_equivalence {I : A → X → Prop} {E : A → A → Prop}
    (hE : Equivalence E) (x : X) (a : A) :
    strictApproxConv I E x a ↔ ∀ b, E b a → Function.swap I x b :=
  strictApproxConv_iff_forall_swap hE.stdSymm x a

/-- Equivalence-relation corollary for `strictApproxConv_eq_relComp_swap_I_E`: for any rough
formal context, $S_\Diamondblack = J ; E$. -/
theorem strictApproxConv_eq_relComp_swap_I_E_of_equivalence {I : A → X → Prop} {E : A → A → Prop}
    (hE : Equivalence E) (x : X) (a : A) :
    strictApproxConv I E x a ↔ x ∈ lowerPolar (Function.swap I) (lowerPolar E {a}) :=
  strictApproxConv_eq_relComp_swap_I_E hE.stdSymm x a

/-- Given that each upper polar `upperPolar E {a}` is an `I`-extent, `E` is reflexive iff
`strictApprox I E` is contained in `I`. -/
theorem refl_iff_strictApprox_subset_I {I : A → X → Prop} {E : A → A → Prop}
    (hE : ∀ a, Order.IsExtent I (upperPolar E {a})) :
    (∀ a, E a a) ↔ ∀ a x, strictApprox I E a x → I a x := by
  refine ⟨fun hrefl a x hax ↦ strictApprox_le_I_of_refl hrefl a x hax, fun h a ↦ ?_⟩
  rw [← mem_upperPolar_singleton E, ← (hE a).eq]
  intro x hx
  exact h a x fun b hb ↦ hx ((mem_upperPolar_singleton E).mpr hb)

/-- Given that each `upperPolar E {a}` and each `lowerPolar (strictApprox I E) {x}` is an
`I`-extent, `E` is transitive iff `strictApprox I E` is contained in the `I`-composition
`strictApprox I E ; strictApprox I E`. -/
theorem trans_iff_strictApprox_subset_iComp {I : A → X → Prop} {E : A → A → Prop}
    (hE : ∀ a, Order.IsExtent I (upperPolar E {a}))
    (hS : ∀ x, Order.IsExtent I (lowerPolar (strictApprox I E) {x})) :
    (∀ a b c, E a b → E b c → E a c) ↔
      ∀ a x, strictApprox I E a x →
        a ∈ lowerPolar (strictApprox I E) (upperPolar I (lowerPolar (strictApprox I E) {x})) := by
  refine ⟨fun htrans a x hax y hy b hab ↦ ?_, fun h a b c hab hbc ↦ ?_⟩
  · exact hy ((mem_lowerPolar_singleton (strictApprox I E)).mpr
      fun c hbc ↦ hax c (htrans a b c hab hbc))
  · rw [← mem_upperPolar_singleton E, ← (hE a).eq]
    intro x hx
    have ha : a ∈ lowerPolar (strictApprox I E)
        (upperPolar I (lowerPolar (strictApprox I E) {x})) :=
      h a x fun d had ↦ hx ((mem_upperPolar_singleton E).mpr had)
    have hb : b ∈ lowerPolar I (upperPolar I (lowerPolar (strictApprox I E) {x})) :=
      fun y hy ↦ ha hy b hab
    rw [(hS x).eq, mem_lowerPolar_singleton] at hb
    exact hb c hbc

/-- Counterexample showing that an `I`-compatible equivalence relation `E` need not induce an
`I`-compatible strict approximation `strictApprox I E`. -/
theorem exists_iCompat_equiv_not_iCompat_strictApprox :
    ∃ (I : Fin 2 → Fin 2 → Prop) (E : Fin 2 → Fin 2 → Prop),
      Equivalence E ∧
        ((∀ b, Order.IsExtent I (lowerPolar E {b})) ∧
          (∀ a, Order.IsExtent I (upperPolar E {a}))) ∧
        ¬ Order.IsExtent I (lowerPolar (strictApprox I E) {0}) := by
  let I : Fin 2 → Fin 2 → Prop := fun a x ↦ a = 0 ∨ x = 1
  let E : Fin 2 → Fin 2 → Prop := fun _ _ ↦ True
  refine ⟨I, E, { refl := fun _ ↦ trivial, symm := fun _ ↦ trivial, trans := fun _ _ ↦ trivial },
    ⟨fun b ↦ ?_, fun a ↦ ?_⟩, fun h ↦ ?_⟩
  · have hlb : lowerPolar E {b} = Set.univ := Set.eq_univ_of_forall fun _ _ _ ↦ trivial
    exact hlb ▸ Order.IsExtent.univ
  · have hua : upperPolar E {a} = Set.univ := Set.eq_univ_of_forall fun _ _ _ ↦ trivial
    exact hua ▸ Order.IsExtent.univ
  · have h0mem : (0 : Fin 2) ∈ lowerPolar I (upperPolar I (lowerPolar (strictApprox I E) {0})) :=
      fun _ _ ↦ Or.inl rfl
    rw [h.eq, mem_lowerPolar_singleton] at h0mem
    have h10 : I 1 0 := h0mem 1 trivial
    simp only [I, Fin.isValue] at h10
    exact absurd h10 (by decide)

/-- Rewriting a universal implication over feature lower polars covering `c.extent` as inclusion
into their intersection. -/
theorem forall_lowerPolar_iff_subset_biInter {I : A → X → Prop} (c : Concept A X I) (B : Set A) :
    (∀ x : X, c.extent ⊆ lowerPolar I {x} → B ⊆ lowerPolar I {x}) ↔
      B ⊆ ⋂ x ∈ {x : X | c.extent ⊆ lowerPolar I {x}}, lowerPolar I {x} :=
  Set.subset_iInter₂_iff.symm

/-- The intersection of all feature lower polars `lowerPolar I {x}` containing `c.extent` equals
`c.extent`. -/
theorem biInter_lowerPolar_eq_extent {I : A → X → Prop} (c : Concept A X I) :
    (⋂ x ∈ {x : X | c.extent ⊆ lowerPolar I {x}}, lowerPolar I {x}) = c.extent := by
  ext a
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_lowerPolar_singleton]
  refine ⟨fun h ↦ ?_, fun ha x hx ↦ (mem_lowerPolar_singleton I).mp (hx ha)⟩
  rw [← c.lowerPolar_intent]
  intro x hx
  exact h x fun b hb ↦ (mem_lowerPolar_singleton I).mpr (c.rel_extent_intent hb hx)

/-- A set `B` is contained in `c.extent` iff `B` is contained in every feature lower polar
`lowerPolar I {x}` containing `c.extent`. -/
theorem subset_extent_iff_forall_lowerPolar {I : A → X → Prop} (c : Concept A X I) (B : Set A) :
    B ⊆ c.extent ↔ ∀ x : X, c.extent ⊆ lowerPolar I {x} → B ⊆ lowerPolar I {x} := by
  rw [forall_lowerPolar_iff_subset_biInter, biInter_lowerPolar_eq_extent]

end RoughFormalContextApproximations

end Papers.arxiv_2401_10143
