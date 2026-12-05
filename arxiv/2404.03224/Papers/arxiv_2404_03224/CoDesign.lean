module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vincent Abbott and Gioele Zardini,
"Diagrammatic Negative Information", arXiv:2404.03224 (v2), https://arxiv.org/abs/2404.03224.
Original paper copyright (c) 2024 V. Abbott, G. Zardini, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.CategoryTheory.Enriched.BooleanDistributor
public import PaperLib.CategoryTheory.Enriched.LocallyPreordered
public import Papers.arxiv_2404_03224.Nategory
public import Papers.arxiv_2404_03224.PreorderNorphism

/-!
# Diagrammatic Co-designs, Internal Performance Norphisms, and Physical Resource Conservation

Formalization of Section 5 ("Diagrammatic Co-designs") of `arXiv:2404.03224v2` directly on the
canonical Boolean distributor category `Preord.Distributor.{u}` (all declarations live in
`namespace Papers.«arxiv-2404.03224»`):

1. **Generic performance norphisms via a separator** (`geHomPred`, `perfNorphism`,
   `exactOrderNorCompLeft_perfNorphism`, `orderPredEquivPreordHom_perfNorphism`,
   `isSeparator_preordCoyoneda_faithful_and_eq_iff`, `eq_of_perfNorphism_eq`).
2. **Co-designs, vectors, covectors, contraction, and monotonicity** (`dpVec_mono_up`,
   `dpCovec_mono_down`, `dpContraction_iff`, `dpContraction_mono`, `dpHom_action_mono`,
   `dpHom_boolMatrix_eq_true_iff`, `dp_isSeparator_unitObj`).
3. **Internal co-design norphisms, performance norphisms, and `∨`-sums** (`dpIncompat`,
   `dpIncompat_rankOneCovec_iff`, `dpIncompat_rankOneCovec_eq_perfNorphism_top`,
   `dpIncompat_rankOneCovec_principal_eq_perfNorphism`, `dpIncompat_iSup_rankOneCovec_iff`,
   `dpIncompat_eq_iSup_rankOneCovec`, `dpIncompatOrderEmbedding`,
   `mem_range_dpIncompatOrderEmbedding_iff`).
4. **Exact internal norphism composition and `ExpansiveNategory` structure on `DP`**
   (`dpNorCompLeft`, `dpNorCompRight`, `dpIncompat_dpNorCompLeft`, `dpIncompat_dpNorCompRight`,
   `dpNorCompLeft_rankOneCovec`, `dpNorCompRight_rankOneCovec`,
   `instExpansiveNategoryDistributor`).
5. **Norphism schemas, transposed negation, and physical resource conservation** (`negPool`,
   `negPool_comp_self`, `resourceLimitationNor`, `conservationNor`, `conservationNor_rel`,
   `conservationNor_eq_iSup_principal`, `dpIncompat_conservationNor_eq_true_iff`,
   `dpIncompat_dpNorCompLeft_conservationNor_of_not_le_id`).
6. **Concrete non-degenerate co-design benchmark on `Preord.Distributor.of ℕ`** (`lossyNatDP`,
   `freeEnergyNatDP`, `doublingNatDP`, `codesign_conservation_benchmark`).

## Source correspondence

Formalizes Section 5 (`\label{sec:diagrammatic-co-designs}`) of `arXiv:2404.03224v2`:
- `fig:vectorcovector`, `fig:designproblem`: `dpVec_mono_up`, `dpCovec_mono_down`,
  `dpContraction_iff`, `dpContraction_of_le`, `dpContraction_mono`, `dpHom_action_mono`,
  `dpHom_vecAction_iSup`, `dpHom_covecAction_iSup`, `dpHom_vecAction_sup`,
  `dpHom_covecAction_sup`, `dpHom_boolMatrix_eq_true_iff`, `dp_isSeparator_unitObj`.
- `fig:performancenorphism`: `geHomPred`, `perfNorphism`, `exactOrderNorCompLeft_perfNorphism`,
  `orderPredEquivPreordHom_perfNorphism`, `preordCoyonedaObj_map_comp_geHomPred_apply`,
  `isSeparator_preordCoyoneda_faithful_and_eq_iff`, `eq_of_perfNorphism_eq`.
- `fig:transposes`, `fig:codesignperformance`: `dpIncompat`, `dpIncompat_eq_true_iff`,
  `dpIncompat_eq_true_iff_exists`, `dpIncompat_rankOneCovec_iff`,
  `dpIncompat_rankOneCovec_eq_perfNorphism_top`,
  `dpIncompat_rankOneCovec_principal_eq_perfNorphism`.
- `fig:combocodesign`: `dpIncompat_iSup_rankOneCovec_iff`, `dpIncompat_eq_iSup_rankOneCovec`,
  `dpIncompatOrderEmbedding`, `mem_range_dpIncompatOrderEmbedding_iff`.
- `fig:codesigncomposition`: `dpNorCompLeft`, `dpNorCompRight`, `dpIncompat_dpNorCompLeft`,
  `dpIncompat_dpNorCompRight`, `dpNorCompLeft_id`, `dpNorCompRight_id`, `dpNorCompLeft_comp`,
  `dpNorCompRight_comp`, `dpNorCompRight_dpNorCompLeft`, `dpNorCompLeft_rankOneCovec`,
  `dpNorCompRight_rankOneCovec`, `instExpansiveNategoryDistributor`,
  `dp_incompat_norCompLeft_iff`, `dp_incompat_norCompRight_iff`.
- `fig:schema`: `negPool`, `negPool_comp_self`, `dpIncompat_poolConservation_id`,
  `dpIncompat_poolConservation_of_le_id`, `resourceLimitationNor`, `conservationNor`,
  `conservationNor_rel`, `conservationNor_eq_iSup_principal`,
  `dpIncompat_conservationNor_eq_true_iff`, `dpIncompat_conservationNor_eq_false_iff`,
  `dpIncompat_conservationNor_id`, `dpIncompat_conservationNor_of_id_lt`,
  `dpIncompat_dpNorCompLeft_conservationNor_of_not_le_id`,
  `dpIncompat_dpNorCompRight_conservationNor_of_not_le_id`, `lossyNatDP`, `freeEnergyNatDP`,
  `doublingNatDP`, `codesign_conservation_benchmark`.
-/

public section

universe v u

namespace Papers.arxiv_2404_03224

open CategoryTheory MonoidalCategory

/-! ### 1. Generic Performance Norphisms via a Separator -/

section GenericPerformanceNorphism

variable {C : Type u} [Category.{v} C] [LocallyPreordered C]

/-- Monotone upper-threshold Boolean predicate `(φ ≤ ·) : (s ⟶ y) →o Bool` on a hom-preorder. -/
noncomputable def geHomPred {s y : C} (φ : s ⟶ y) : (s ⟶ y) →o Bool where
  toFun u := @decide (φ ≤ u) (Classical.propDecidable _)
  monotone' _ _ hu :=
    Bool.le_iff_imp.mpr fun h ↦
      @decide_eq_true _ (Classical.propDecidable _)
        ((@of_decide_eq_true _ (Classical.propDecidable _) h).trans hu)

/-- Definitional formula for `geHomPred`. -/
theorem geHomPred_def {s y : C} (φ : s ⟶ y) :
    geHomPred φ =
      ⟨fun u ↦ @decide (φ ≤ u) (Classical.propDecidable _),
        fun _ _ hu ↦ Bool.le_iff_imp.mpr fun h ↦
          @decide_eq_true _ (Classical.propDecidable _)
            ((@of_decide_eq_true _ (Classical.propDecidable _) h).trans hu)⟩ := by
  rfl

@[simp, grind =]
theorem geHomPred_apply_eq_true_iff {s y : C} (φ u : s ⟶ y) :
    geHomPred φ u = true ↔ φ ≤ u := by
  exact iff_of_eq (@decide_eq_true_eq (φ ≤ u) (Classical.propDecidable _))

@[simp, grind =]
theorem geHomPred_apply_eq_false_iff {s y : C} (φ u : s ⟶ y) :
    geHomPred φ u = false ↔ ¬ φ ≤ u := by
  rw [Bool.eq_false_iff, ne_eq, geHomPred_apply_eq_true_iff]

/-- Raising the threshold `φ₁ ≤ φ₂` shrinks `geHomPred`. -/
theorem geHomPred_anti {s y : C} {φ₁ φ₂ : s ⟶ y} (h : φ₁ ≤ φ₂) :
    geHomPred φ₂ ≤ geHomPred φ₁ :=
  fun u ↦ Bool.le_iff_imp.mpr fun hu ↦
    (geHomPred_apply_eq_true_iff φ₁ u).mpr (h.trans ((geHomPred_apply_eq_true_iff φ₂ u).mp hu))

/-- Generic performance norphism `(x ⟶ y) →o Bool` determined by `ψ : s ⟶ x` and `φ : s ⟶ y`,
testing whether `φ ≤ ψ ≫ m`. -/
noncomputable def perfNorphism {s x y : C} (ψ : s ⟶ x) (φ : s ⟶ y) : (x ⟶ y) →o Bool :=
  (geHomPred φ).comp (LocallyPreordered.precompOrderHom ψ y)

/-- Definitional formula for `perfNorphism`. -/
theorem perfNorphism_def {s x y : C} (ψ : s ⟶ x) (φ : s ⟶ y) :
    perfNorphism ψ φ = (geHomPred φ).comp (LocallyPreordered.precompOrderHom ψ y) := by
  rfl

@[simp, grind =]
theorem perfNorphism_apply_eq_true_iff {s x y : C} (ψ : s ⟶ x) (φ : s ⟶ y) (m : x ⟶ y) :
    perfNorphism ψ φ m = true ↔ φ ≤ ψ ≫ m := by
  exact geHomPred_apply_eq_true_iff φ (ψ ≫ m)

@[simp, grind =]
theorem perfNorphism_apply_eq_false_iff {s x y : C} (ψ : s ⟶ x) (φ : s ⟶ y) (m : x ⟶ y) :
    perfNorphism ψ φ m = false ↔ ¬ φ ≤ ψ ≫ m := by
  exact geHomPred_apply_eq_false_iff φ (ψ ≫ m)

/-- `perfNorphism ψ φ` is monotone (expansive) in the tested morphism `m : x ⟶ y`. -/
theorem perfNorphism_mono_hom {s x y : C} (ψ : s ⟶ x) (φ : s ⟶ y) {m₁ m₂ : x ⟶ y}
    (hm : m₁ ≤ m₂) : perfNorphism ψ φ m₁ ≤ perfNorphism ψ φ m₂ :=
  (perfNorphism ψ φ).monotone hm

/-- `perfNorphism ψ φ` is monotone in the input morphism `ψ : s ⟶ x`. -/
theorem perfNorphism_mono_left {s x y : C} {ψ₁ ψ₂ : s ⟶ x} (hψ : ψ₁ ≤ ψ₂) (φ : s ⟶ y) :
    perfNorphism ψ₁ φ ≤ perfNorphism ψ₂ φ :=
  fun m ↦ Bool.le_iff_imp.mpr fun hm ↦
    (perfNorphism_apply_eq_true_iff ψ₂ φ m).mpr <|
      ((perfNorphism_apply_eq_true_iff ψ₁ φ m).mp hm).trans (LocallyPreordered.comp_mono_left hψ m)

/-- `perfNorphism ψ φ` is antitone in the target threshold `φ : s ⟶ y`. -/
theorem perfNorphism_anti_target {s x y : C} (ψ : s ⟶ x) {φ₁ φ₂ : s ⟶ y} (hφ : φ₁ ≤ φ₂) :
    perfNorphism ψ φ₂ ≤ perfNorphism ψ φ₁ := by
  intro m
  rw [perfNorphism_def]
  exact geHomPred_anti hφ (ψ ≫ m)

/-- Exact left composition advances the input of `perfNorphism ψ φ` from `ψ` to `ψ ≫ e`. -/
@[simp, grind =]
theorem exactOrderNorCompLeft_perfNorphism {s x z y : C} (e : x ⟶ z) (ψ : s ⟶ x) (φ : s ⟶ y) :
    exactOrderNorCompLeft e (perfNorphism ψ φ) = perfNorphism (ψ ≫ e) φ := by
  ext k
  rw [Bool.eq_iff_iff]
  simp [Category.assoc]

/-- Categorical factorization of `perfNorphism ψ φ` in `Preord.{v}` via `precompOrderHom` and
`geHomPred`. -/
theorem orderPredEquivPreordHom_perfNorphism {s x y : C} (ψ : s ⟶ x) (φ : s ⟶ y) :
    orderPredEquivPreordHom x y (perfNorphism ψ φ) =
      Preord.ofHom (LocallyPreordered.precompOrderHom ψ y) ≫
        orderPredEquivPreordHom s y (geHomPred φ) := by
  ext m
  rw [perfNorphism_def]
  rfl

/-- Hom-functor rearrangement in `Preord.{v}`: evaluating `(preordCoyonedaObj s).map m` followed by
`geHomPred φ` at `ψ` equals evaluating `perfNorphism ψ φ` at `m`. -/
theorem preordCoyonedaObj_map_comp_geHomPred_apply {s x y : C} (ψ : s ⟶ x) (φ : s ⟶ y)
    (m : x ⟶ y) :
    ((LocallyPreordered.preordCoyonedaObj s).map m ≫ orderPredEquivPreordHom s y (geHomPred φ)) ψ =
      orderPredEquivPreordHom x y (perfNorphism ψ φ) m := by
  rw [perfNorphism_def]
  rfl

/-- When `s : C` is a separator, `LocallyPreordered.preordCoyonedaObj s` is faithful and detects
morphism equality via postcomposition on `s ⟶ x`. -/
theorem isSeparator_preordCoyoneda_faithful_and_eq_iff {s : C} (hs : IsSeparator s) :
    (LocallyPreordered.preordCoyonedaObj s).Faithful ∧
      ∀ {x y : C} (m₁ m₂ : x ⟶ y),
        (m₁ = m₂ ↔
          (LocallyPreordered.preordCoyonedaObj s).map m₁ =
            (LocallyPreordered.preordCoyonedaObj s).map m₂) ∧
        (m₁ = m₂ ↔ ∀ ψ : s ⟶ x, ψ ≫ m₁ = ψ ≫ m₂) := by
  have hF := LocallyPreordered.faithful_preordCoyonedaObj_of_isSeparator hs
  refine ⟨hF, fun m₁ m₂ ↦ ⟨⟨fun h ↦ h ▸ rfl, fun h ↦ hF.map_injective h⟩,
    ⟨fun h _ ↦ h ▸ rfl, fun h ↦ hs.def m₁ m₂ h⟩⟩⟩

/-- Morphism reconstruction from performance norphisms: if `s` is a separator and `s ⟶ y` is
antisymmetric, agreeing on all `perfNorphism ψ φ` forces `m₁ = m₂`. -/
theorem eq_of_perfNorphism_eq {s x y : C} (hs : IsSeparator s)
    (hanti : ∀ ⦃u v : s ⟶ y⦄, u ≤ v → v ≤ u → u = v) {m₁ m₂ : x ⟶ y}
    (h : ∀ (ψ : s ⟶ x) (φ : s ⟶ y), perfNorphism ψ φ m₁ = perfNorphism ψ φ m₂) :
    m₁ = m₂ := by
  refine hs.def m₁ m₂ fun ψ ↦ hanti ?_ ?_
  · have h1 := h ψ (ψ ≫ m₁)
    rw [(perfNorphism_apply_eq_true_iff ψ (ψ ≫ m₁) m₁).mpr le_rfl] at h1
    exact (perfNorphism_apply_eq_true_iff ψ (ψ ≫ m₁) m₂).mp h1.symm
  · have h2 := h ψ (ψ ≫ m₂)
    rw [(perfNorphism_apply_eq_true_iff ψ (ψ ≫ m₂) m₂).mpr le_rfl] at h2
    exact (perfNorphism_apply_eq_true_iff ψ (ψ ≫ m₂) m₁).mp h2

end GenericPerformanceNorphism

/-! ### 2. Co-designs (`Preord.Distributor`), Vectors, Covectors, Contraction, and Monotonicity -/

section CoDesignCategory

open Preord.Distributor

/-- Functionality requirement vectors `f : unitObj ⟶ P` are upward-closed in `P`. -/
theorem dpVec_mono_up {P : Preord.Distributor.{u}} (f : unitObj ⟶ P) {p₁ p₂ : P}
    (hp : p₁ ≤ p₂) (hf : f.rel PUnit.unit p₁) : f.rel PUnit.unit p₂ :=
  f.mono_right hp hf

/-- Resource availability covectors `r : P ⟶ unitObj` are downward-closed in `P`. -/
theorem dpCovec_mono_down {P : Preord.Distributor.{u}} (r : P ⟶ unitObj) {p₁ p₂ : P}
    (hp : p₁ ≤ p₂) (hr : r.rel p₂ PUnit.unit) : r.rel p₁ PUnit.unit :=
  r.mono_left hp hr

/-- Contraction of a functionality vector `f` with a resource availability covector `r`. -/
theorem dpContraction_iff {P : Preord.Distributor.{u}} (f : unitObj ⟶ P) (r : P ⟶ unitObj) :
    (f ≫ r).rel PUnit.unit PUnit.unit ↔ ∃ p : P, f.rel PUnit.unit p ∧ r.rel p PUnit.unit :=
  Iff.rfl

/-- Contraction holds whenever required functionality `p₁` lies below available resource `p₂`. -/
theorem dpContraction_of_le {P : Preord.Distributor.{u}} (f : unitObj ⟶ P) (r : P ⟶ unitObj)
    {p₁ p₂ : P} (h12 : p₁ ≤ p₂) (hf : f.rel PUnit.unit p₁) (hr : r.rel p₂ PUnit.unit) :
    (f ≫ r).rel PUnit.unit PUnit.unit :=
  ⟨p₂, f.mono_right h12 hf, hr⟩

/-- Contraction preserves satisfaction under `f₁ ≤ f₂` and `r₁ ≤ r₂`. -/
theorem dpContraction_mono {P : Preord.Distributor.{u}} {f₁ f₂ : unitObj ⟶ P}
    {r₁ r₂ : P ⟶ unitObj} (hf : f₁ ≤ f₂) (hr : r₁ ≤ r₂)
    (h : (f₁ ≫ r₁).rel PUnit.unit PUnit.unit) : (f₂ ≫ r₂).rel PUnit.unit PUnit.unit :=
  Preord.Distributor.comp_mono hf hr PUnit.unit PUnit.unit h

/-- Every design problem `d : P ⟶ Q` acts monotonically on vectors `f ↦ f ≫ d` and covectors
`r ↦ d ≫ r`. -/
theorem dpHom_action_mono {P Q : Preord.Distributor.{u}} (d : P ⟶ Q) :
    Monotone (fun f : unitObj ⟶ P ↦ f ≫ d) ∧ Monotone (fun r : Q ⟶ unitObj ↦ d ≫ r) :=
  ⟨fun _ _ hf ↦ Preord.Distributor.comp_mono_left hf d,
    fun _ _ hr ↦ Preord.Distributor.comp_mono_right d hr⟩

/-- Left action of a design problem `d : P ⟶ Q` preserves arbitrary joins of vectors. -/
theorem dpHom_vecAction_iSup {ι : Sort*} {P Q : Preord.Distributor.{u}}
    (f : ι → (unitObj ⟶ P)) (d : P ⟶ Q) : (⨆ i, f i) ≫ d = ⨆ i, (f i ≫ d) :=
  Preord.Distributor.iSup_comp f d

/-- Right action of a design problem `d : P ⟶ Q` preserves arbitrary joins of covectors. -/
theorem dpHom_covecAction_iSup {ι : Sort*} {P Q : Preord.Distributor.{u}} (d : P ⟶ Q)
    (r : ι → (Q ⟶ unitObj)) : d ≫ (⨆ i, r i) = ⨆ i, (d ≫ r i) :=
  Preord.Distributor.comp_iSup d r

/-- Left action of a design problem `d : P ⟶ Q` distributes over binary joins of vectors. -/
theorem dpHom_vecAction_sup {P Q : Preord.Distributor.{u}} (f₁ f₂ : unitObj ⟶ P) (d : P ⟶ Q) :
    (f₁ ⊔ f₂) ≫ d = (f₁ ≫ d) ⊔ (f₂ ≫ d) := by
  ext u q; simp only [comp_rel, sup_rel]
  exact ⟨fun ⟨p, h, hd⟩ ↦ h.imp (fun h₁ ↦ ⟨p, h₁, hd⟩) (fun h₂ ↦ ⟨p, h₂, hd⟩),
    fun h ↦ h.elim (fun ⟨p, h₁, hd⟩ ↦ ⟨p, Or.inl h₁, hd⟩) (fun ⟨p, h₂, hd⟩ ↦ ⟨p, Or.inr h₂, hd⟩)⟩

/-- Right action of a design problem `d : P ⟶ Q` distributes over binary joins of covectors. -/
theorem dpHom_covecAction_sup {P Q : Preord.Distributor.{u}} (d : P ⟶ Q) (r₁ r₂ : Q ⟶ unitObj) :
    d ≫ (r₁ ⊔ r₂) = (d ≫ r₁) ⊔ (d ≫ r₂) := by
  ext p u; simp only [comp_rel, sup_rel]
  exact ⟨fun ⟨q, hd, h⟩ ↦ h.imp (fun h₁ ↦ ⟨q, hd, h₁⟩) (fun h₂ ↦ ⟨q, hd, h₂⟩),
    fun h ↦ h.elim (fun ⟨q, hd, h₁⟩ ↦ ⟨q, hd, Or.inl h₁⟩) (fun ⟨q, hd, h₂⟩ ↦ ⟨q, hd, Or.inr h₂⟩)⟩

/-- Boolean-matrix evaluation of a design problem `d : P ⟶ Q` via `homOrderIsoOrderHomBool`. -/
theorem dpHom_boolMatrix_eq_true_iff {P Q : Preord.Distributor.{u}} (d : P ⟶ Q) (p : P) (q : Q) :
    homOrderIsoOrderHomBool P Q d (OrderDual.toDual p, q) = true ↔ d.rel p q :=
  homOrderIsoOrderHomBool_apply_eq_true_iff P Q d (OrderDual.toDual p, q)

/-- The singleton preorder `unitObj` is a separating object in `Preord.Distributor`. -/
theorem dp_isSeparator_unitObj : IsSeparator unitObj.{u} :=
  isSeparator_unitObj

/-- The enriched covariant hom-functor `preordCoyonedaObj unitObj` on `Preord.Distributor` is
faithful. -/
private theorem dp_faithful_preordCoyonedaObj_unitObj :
    (LocallyPreordered.preordCoyonedaObj unitObj.{u}).Faithful :=
  LocallyPreordered.faithful_preordCoyonedaObj_of_isSeparator isSeparator_unitObj

end CoDesignCategory

/-! ### 3. Internal Co-design Norphisms, Performance Norphisms, and `∨`-Sums -/

section InternalNorphisms

open Preord.Distributor

/-- Internal incompatibility pairing a covector `n : dualObj P ⊗ Q ⟶ unitObj` against
`transpose m : unitObj ⟶ dualObj P ⊗ Q`. -/
noncomputable def dpIncompat {P Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (m : P ⟶ Q) : Bool :=
  @decide ((transpose m ≫ n).rel PUnit.unit PUnit.unit) (Classical.propDecidable _)

/-- Definitional formula for `dpIncompat`. -/
theorem dpIncompat_def {P Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (m : P ⟶ Q) :
    dpIncompat n m =
      @decide ((transpose m ≫ n).rel PUnit.unit PUnit.unit) (Classical.propDecidable _) := by
  rfl

/-- An internal co-design norphism `n` bans `m` iff the scalar contraction `transpose m ≫ n` holds
at `(PUnit.unit, PUnit.unit)`. -/
@[simp, grind =]
theorem dpIncompat_eq_true_iff {P Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (m : P ⟶ Q) :
    dpIncompat n m = true ↔ (transpose m ≫ n).rel PUnit.unit PUnit.unit := by
  exact iff_of_eq
    (@decide_eq_true_eq ((transpose m ≫ n).rel PUnit.unit PUnit.unit) (Classical.propDecidable _))

@[simp, grind =]
theorem dpIncompat_eq_false_iff {P Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (m : P ⟶ Q) :
    dpIncompat n m = false ↔ ¬ (transpose m ≫ n).rel PUnit.unit PUnit.unit := by
  rw [Bool.eq_false_iff, ne_eq, dpIncompat_eq_true_iff]

/-- Elementwise witness characterization of `dpIncompat n m = true`. -/
theorem dpIncompat_eq_true_iff_exists {P Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (m : P ⟶ Q) :
    dpIncompat n m = true ↔
      ∃ (p : P) (q : Q), m.rel p q ∧ n.rel (OrderDual.toDual p, q) PUnit.unit := by
  rw [dpIncompat_eq_true_iff, comp_rel]
  exact ⟨fun ⟨pq, hm, hn⟩ ↦ ⟨(OrderDual.ofDual pq.1 : P), pq.2, (transpose_rel m _ pq).mp hm, hn⟩,
    fun ⟨p, q, hm, hn⟩ ↦ ⟨(OrderDual.toDual p, q), (transpose_rel m _ _).mpr hm, hn⟩⟩

/-- `dpIncompat` is monotone in the internal norphism argument `n`. -/
theorem dpIncompat_mono_left {P Q : Preord.Distributor.{u}}
    {n₁ n₂ : dualObj P ⊗ Q ⟶ unitObj} (hn : n₁ ≤ n₂) (m : P ⟶ Q) :
    dpIncompat n₁ m ≤ dpIncompat n₂ m :=
  Bool.le_iff_imp.mpr fun h ↦ (dpIncompat_eq_true_iff n₂ m).mpr <|
    Preord.Distributor.comp_mono_right (transpose m) hn PUnit.unit PUnit.unit
      ((dpIncompat_eq_true_iff n₁ m).mp h)

/-- `dpIncompat` is monotone (expansive) in the design problem argument `m`. -/
theorem dpIncompat_mono_right {P Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) {m₁ m₂ : P ⟶ Q} (hm : m₁ ≤ m₂) :
    dpIncompat n m₁ ≤ dpIncompat n m₂ :=
  Bool.le_iff_imp.mpr fun h ↦ (dpIncompat_eq_true_iff n m₂).mpr <|
    Preord.Distributor.comp_mono_left ((transposeOrderIso P Q).monotone hm) n PUnit.unit PUnit.unit
      ((dpIncompat_eq_true_iff n m₁).mp h)

@[simp, grind =]
theorem dpIncompat_bot_left {P Q : Preord.Distributor.{u}} (m : P ⟶ Q) :
    dpIncompat (⊥ : dualObj P ⊗ Q ⟶ unitObj) m = false := by
  rw [dpIncompat_eq_false_iff, comp_bot]; simp

@[simp, grind =]
theorem dpIncompat_bot_right {P Q : Preord.Distributor.{u}} (n : dualObj P ⊗ Q ⟶ unitObj) :
    dpIncompat n (⊥ : P ⟶ Q) = false := by
  rw [dpIncompat_eq_false_iff]
  intro h
  obtain ⟨_, _, hm, _⟩ :=
    (dpIncompat_eq_true_iff_exists n ⊥).mp ((dpIncompat_eq_true_iff n ⊥).mpr h)
  exact hm

/-- An indexed join of internal norphisms bans `m` iff at least one component bans `m`. -/
theorem dpIncompat_iSup_left {ι : Sort*} {P Q : Preord.Distributor.{u}}
    (n : ι → (dualObj P ⊗ Q ⟶ unitObj)) (m : P ⟶ Q) :
    dpIncompat (⨆ i, n i) m = true ↔ ∃ i, dpIncompat (n i) m = true := by
  simp only [dpIncompat_eq_true_iff, comp_iSup, iSup_rel]

/-- An internal norphism bans an indexed join of design problems iff it bans at least one term. -/
theorem dpIncompat_iSup_right {ι : Sort*} {P Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (m : ι → (P ⟶ Q)) :
    dpIncompat n (⨆ i, m i) = true ↔ ∃ i, dpIncompat n (m i) = true := by
  simp only [dpIncompat_eq_true_iff_exists, iSup_rel]
  exact ⟨fun ⟨p, q, ⟨i, hm⟩, hn⟩ ↦ ⟨i, p, q, hm, hn⟩,
    fun ⟨i, p, q, hm, hn⟩ ↦ ⟨p, q, ⟨i, hm⟩, hn⟩⟩

/-- A rank-one internal performance norphism `rankOneCovec f r` bans `m` iff `f ≫ m ≫ r` holds. -/
theorem dpIncompat_rankOneCovec_iff {P Q : Preord.Distributor.{u}}
    (f : unitObj ⟶ P) (r : Q ⟶ unitObj) (m : P ⟶ Q) :
    dpIncompat (rankOneCovec f r) m = true ↔ (f ≫ m ≫ r).rel PUnit.unit PUnit.unit := by
  rw [dpIncompat_eq_true_iff, transpose_comp_rankOneCovec]

/-- Bridge from rank-one internal norphisms to abstract `perfNorphism` at top threshold `⊤`. -/
theorem dpIncompat_rankOneCovec_eq_perfNorphism_top {P Q : Preord.Distributor.{u}}
    (f : unitObj ⟶ P) (r : Q ⟶ unitObj) (m : P ⟶ Q) :
    dpIncompat (rankOneCovec f r) m = perfNorphism f (⊤ : unitObj ⟶ unitObj) (m ≫ r) := by
  rw [Bool.eq_iff_iff, dpIncompat_rankOneCovec_iff, perfNorphism_apply_eq_true_iff,
    Preord.Distributor.le_iff]
  exact ⟨fun h u v _ ↦ by cases u; cases v; exact h, fun h ↦ h PUnit.unit PUnit.unit trivial⟩

/-- On principal generators, `rankOneCovec (principalUpper p₀) (principalLower q₀)` agrees with
`perfNorphism (principalUpper p₀) (principalUpper q₀)`. -/
theorem dpIncompat_rankOneCovec_principal_eq_perfNorphism {P Q : Preord.Distributor.{u}}
    (p₀ : P) (q₀ : Q) (m : P ⟶ Q) :
    dpIncompat (rankOneCovec (principalUpper p₀) (principalLower q₀)) m =
      perfNorphism (principalUpper p₀) (principalUpper q₀) m := by
  rw [Bool.eq_iff_iff, dpIncompat_rankOneCovec_iff, principalUpper_comp_comp_principalLower_rel,
    perfNorphism_apply_eq_true_iff, Preord.Distributor.le_iff]
  exact ⟨fun hm u q hq ↦ (principalUpper_comp_rel p₀ m u q).mpr (m.mono_right hq hm),
    fun h ↦ (principalUpper_comp_rel p₀ m PUnit.unit q₀).mp (h PUnit.unit q₀ le_rfl)⟩

/-- A `∨`-sum (`⨆`) of rank-one internal norphisms bans `m` iff some constituent does. -/
theorem dpIncompat_iSup_rankOneCovec_iff {ι : Sort*} {P Q : Preord.Distributor.{u}}
    (f : ι → (unitObj ⟶ P)) (r : ι → (Q ⟶ unitObj)) (m : P ⟶ Q) :
    dpIncompat (⨆ i, rankOneCovec (f i) (r i)) m = true ↔
      ∃ i, (f i ≫ m ≫ r i).rel PUnit.unit PUnit.unit := by
  rw [dpIncompat_iSup_left]
  simp only [dpIncompat_rankOneCovec_iff]

/-- Canonical decomposition of any internal norphism `n` into principal rank-one bans. -/
theorem dpIncompat_eq_iSup_rankOneCovec {P Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (m : P ⟶ Q) :
    dpIncompat n m = true ↔
      ∃ pq : { x : P × Q // n.rel (OrderDual.toDual x.1, x.2) PUnit.unit },
        (principalUpper pq.1.1 ≫ m ≫ principalLower pq.1.2).rel PUnit.unit PUnit.unit := by
  conv_lhs => rw [eq_iSup_rankOneCovec n]
  exact dpIncompat_iSup_rankOneCovec_iff
    (fun pq : { x : P × Q // n.rel (OrderDual.toDual x.1, x.2) PUnit.unit } ↦
      principalUpper pq.1.1)
    (fun pq ↦ principalLower pq.1.2) m

/-- Faithful order embedding identifying internal norphisms `dualObj P ⊗ Q ⟶ unitObj` with
expansive Boolean predicates `(P ⟶ Q) →o Bool`. -/
noncomputable def dpIncompatOrderEmbedding (P Q : Preord.Distributor.{u}) :
    (dualObj P ⊗ Q ⟶ unitObj) ↪o ((P ⟶ Q) →o Bool) :=
  OrderEmbedding.ofMapLEIff
    (fun n ↦ ⟨dpIncompat n, fun _ _ hm ↦ dpIncompat_mono_right n hm⟩)
    (fun {n₁ n₂} ↦ by
      refine ⟨fun h ↦ ?_, fun h m ↦ dpIncompat_mono_left h m⟩
      intro pq u hn₁; cases u
      let m : P ⟶ Q := (transposeOrderIso P Q).symm (principalUpper pq)
      have htr : transpose m = principalUpper pq := (transposeOrderIso P Q).apply_symm_apply _
      have h1 : dpIncompat n₁ m = true := by
        rw [dpIncompat_eq_true_iff, htr, principalUpper_comp_rel]; exact hn₁
      have h2 : dpIncompat n₂ m = true := Bool.le_iff_imp.mp (h m) h1
      rw [dpIncompat_eq_true_iff, htr, principalUpper_comp_rel] at h2
      exact h2)

/-- Definitional formula for `dpIncompatOrderEmbedding`. -/
theorem dpIncompatOrderEmbedding_def (P Q : Preord.Distributor.{u})
    (n : dualObj P ⊗ Q ⟶ unitObj) :
    dpIncompatOrderEmbedding P Q n =
      ⟨dpIncompat n, fun _ _ hm ↦ dpIncompat_mono_right n hm⟩ := by
  rfl

@[simp, grind =]
theorem dpIncompatOrderEmbedding_apply (P Q : Preord.Distributor.{u})
    (n : dualObj P ⊗ Q ⟶ unitObj) (m : P ⟶ Q) :
    dpIncompatOrderEmbedding P Q n m = dpIncompat n m := by
  rfl

/-- An expansive predicate `ν : (P ⟶ Q) →o Bool` lies in the image of `dpIncompatOrderEmbedding`
if and only if it preserves all `Type u`-indexed joins `⨆`. -/
theorem mem_range_dpIncompatOrderEmbedding_iff {P Q : Preord.Distributor.{u}}
    (ν : (P ⟶ Q) →o Bool) :
    ν ∈ Set.range (dpIncompatOrderEmbedding P Q) ↔
      ∀ {ι : Type u} (m : ι → (P ⟶ Q)), ν (⨆ i, m i) = true ↔ ∃ i, ν (m i) = true := by
  constructor
  · rintro ⟨n, rfl⟩ ι m; exact dpIncompat_iSup_right n m
  · intro hν
    let atom : (dualObj P ⊗ Q : Preord.Distributor.{u}) → (P ⟶ Q) :=
      fun pq ↦ (transposeOrderIso P Q).symm (principalUpper pq)
    have hatom_rel : ∀ (pq : (dualObj P ⊗ Q : Preord.Distributor.{u})) (p : P) (q : Q),
        (atom pq).rel p q ↔ p ≤ (OrderDual.ofDual pq.1 : P) ∧ pq.2 ≤ q := fun _ _ _ ↦ Iff.rfl
    let n : dualObj P ⊗ Q ⟶ unitObj :=
      { rel := fun pq _ ↦ ν (atom pq) = true
        mono := fun {pq₁ pq₂ _ _} hpq _ h ↦ by
          have hle : atom pq₂ ≤ atom pq₁ := fun p q h2 ↦ by
            rw [hatom_rel] at h2 ⊢
            have hp : (OrderDual.ofDual pq₂.1 : P) ≤ (OrderDual.ofDual pq₁.1 : P) := hpq.1
            exact ⟨h2.1.trans hp, hpq.2.trans h2.2⟩
          exact Bool.le_iff_imp.mp (ν.monotone hle) h }
    refine ⟨n, ?_⟩
    ext m
    rw [Bool.eq_iff_iff, dpIncompatOrderEmbedding_apply, dpIncompat_eq_true_iff_exists]
    have hm_eq : m =
        ⨆ (x : { pq : P × Q // m.rel pq.1 pq.2 }), atom (OrderDual.toDual x.1.1, x.1.2) := by
      ext p q; simp only [iSup_rel, hatom_rel]
      exact ⟨fun hm ↦ ⟨⟨(p, q), hm⟩, le_rfl, le_rfl⟩,
        fun ⟨⟨⟨_, _⟩, hm'⟩, hp, hq⟩ ↦ m.mono hp hq hm'⟩
    conv_rhs => rw [hm_eq]
    rw [hν]
    exact ⟨fun ⟨p, q, hm, hn⟩ ↦ ⟨⟨(p, q), hm⟩, hn⟩,
      fun ⟨⟨⟨p, q⟩, hm⟩, hn⟩ ↦ ⟨p, q, hm, hn⟩⟩

end InternalNorphisms

/-! ### 4. Exact Internal Norphism Composition and `ExpansiveNategory` Structure on `DP` -/

section InternalComposition

open Preord.Distributor

/-- Exact internal left composition `(opHom e ⊗ₘ 𝟙 Q) ≫ n`. -/
def dpNorCompLeft {P R Q : Preord.Distributor.{u}} (e : P ⟶ R)
    (n : dualObj P ⊗ Q ⟶ unitObj) : dualObj R ⊗ Q ⟶ unitObj :=
  (opHom e ⊗ₘ 𝟙 Q) ≫ n

/-- Definitional formula for `dpNorCompLeft`. -/
theorem dpNorCompLeft_def {P R Q : Preord.Distributor.{u}} (e : P ⟶ R)
    (n : dualObj P ⊗ Q ⟶ unitObj) :
    dpNorCompLeft e n = (opHom e ⊗ₘ 𝟙 Q) ≫ n := by
  rfl

@[simp, grind =]
theorem dpNorCompLeft_rel {P R Q : Preord.Distributor.{u}} (e : P ⟶ R)
    (n : dualObj P ⊗ Q ⟶ unitObj) (rq : (dualObj R ⊗ Q : Preord.Distributor.{u})) (u : unitObj) :
    (dpNorCompLeft e n).rel rq u ↔
      ∃ p : P, e.rel p (OrderDual.ofDual rq.1 : R) ∧ n.rel (OrderDual.toDual p, rq.2) u := by
  simp only [dpNorCompLeft_def, comp_rel, tensorHom_rel, opHom_rel, id_rel]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨he, hq⟩, hn⟩
    exact ⟨(OrderDual.ofDual p : P), he,
      n.mono_left (p₁ := (p, rq.2)) (p₂ := (p, q)) ⟨le_rfl, hq⟩ hn⟩
  · rintro ⟨p, he, hn⟩
    exact ⟨(OrderDual.toDual p, rq.2), ⟨he, le_rfl⟩, hn⟩

/-- Exact internal right composition `(𝟙 (dualObj P) ⊗ₘ g) ≫ n`. -/
def dpNorCompRight {P R Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (g : R ⟶ Q) : dualObj P ⊗ R ⟶ unitObj :=
  (𝟙 (dualObj P) ⊗ₘ g) ≫ n

/-- Definitional formula for `dpNorCompRight`. -/
theorem dpNorCompRight_def {P R Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (g : R ⟶ Q) :
    dpNorCompRight n g = (𝟙 (dualObj P) ⊗ₘ g) ≫ n := by
  rfl

@[simp, grind =]
theorem dpNorCompRight_rel {P R Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (g : R ⟶ Q)
    (pr : (dualObj P ⊗ R : Preord.Distributor.{u})) (u : unitObj) :
    (dpNorCompRight n g).rel pr u ↔ ∃ q : Q, g.rel pr.2 q ∧ n.rel (pr.1, q) u := by
  simp only [dpNorCompRight_def, comp_rel, tensorHom_rel, id_rel]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hg⟩, hn⟩
    exact ⟨q, hg, n.mono_left (p₁ := (pr.1, q)) (p₂ := (p, q)) ⟨hp, le_rfl⟩ hn⟩
  · rintro ⟨q, hg, hn⟩
    exact ⟨(pr.1, q), ⟨le_rfl, hg⟩, hn⟩

/-- Exact left equivariance of internal co-design norphism composition. -/
@[simp, grind =]
theorem dpIncompat_dpNorCompLeft {P R Q : Preord.Distributor.{u}} (e : P ⟶ R)
    (n : dualObj P ⊗ Q ⟶ unitObj) (k : R ⟶ Q) :
    dpIncompat (dpNorCompLeft e n) k = dpIncompat n (e ≫ k) := by
  rw [Bool.eq_iff_iff, dpIncompat_eq_true_iff, dpIncompat_eq_true_iff, dpNorCompLeft_def,
    ← Category.assoc, ← transpose_comp_left]

/-- Exact right equivariance of internal co-design norphism composition. -/
@[simp, grind =]
theorem dpIncompat_dpNorCompRight {P R Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (g : R ⟶ Q) (h : P ⟶ R) :
    dpIncompat (dpNorCompRight n g) h = dpIncompat n (h ≫ g) := by
  rw [Bool.eq_iff_iff, dpIncompat_eq_true_iff, dpIncompat_eq_true_iff, dpNorCompRight_def,
    ← Category.assoc, ← transpose_comp_right]

/-- Internal left norphism composition with the identity `𝟙 P` fixes `n`. -/
@[simp, grind =]
theorem dpNorCompLeft_id {P Q : Preord.Distributor.{u}} (n : dualObj P ⊗ Q ⟶ unitObj) :
    dpNorCompLeft (𝟙 P) n = n := by
  rw [dpNorCompLeft_def, opHom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- Internal right norphism composition with the identity `𝟙 Q` fixes `n`. -/
@[simp, grind =]
theorem dpNorCompRight_id {P Q : Preord.Distributor.{u}} (n : dualObj P ⊗ Q ⟶ unitObj) :
    dpNorCompRight n (𝟙 Q) = n := by
  rw [dpNorCompRight_def, MonoidalCategory.id_tensorHom_id, Category.id_comp]

/-- Contravariant functoriality of `dpNorCompLeft` along a composite `e₁ ≫ e₂`. -/
@[grind =]
theorem dpNorCompLeft_comp {P R S Q : Preord.Distributor.{u}} (e₁ : P ⟶ R) (e₂ : R ⟶ S)
    (n : dualObj P ⊗ Q ⟶ unitObj) :
    dpNorCompLeft (e₁ ≫ e₂) n = dpNorCompLeft e₂ (dpNorCompLeft e₁ n) := by
  rw [dpNorCompLeft_def, dpNorCompLeft_def, dpNorCompLeft_def, opHom_comp, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

/-- Contravariant functoriality of `dpNorCompRight` along a composite `g₁ ≫ g₂`. -/
@[grind =]
theorem dpNorCompRight_comp {P S R Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (g₁ : S ⟶ R) (g₂ : R ⟶ Q) :
    dpNorCompRight n (g₁ ≫ g₂) = dpNorCompRight (dpNorCompRight n g₂) g₁ := by
  rw [dpNorCompRight_def, dpNorCompRight_def, dpNorCompRight_def, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

/-- Bimodule commutativity of internal left and right norphism compositions. -/
theorem dpNorCompRight_dpNorCompLeft {P R S Q : Preord.Distributor.{u}} (e : P ⟶ R)
    (n : dualObj P ⊗ Q ⟶ unitObj) (g : S ⟶ Q) :
    dpNorCompRight (dpNorCompLeft e n) g = dpNorCompLeft e (dpNorCompRight n g) := by
  simp only [dpNorCompLeft_def, dpNorCompRight_def, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- Internal left norphism composition preserves arbitrary joins of norphisms. -/
theorem dpNorCompLeft_iSup {ι : Sort*} {P R Q : Preord.Distributor.{u}} (e : P ⟶ R)
    (n : ι → (dualObj P ⊗ Q ⟶ unitObj)) :
    dpNorCompLeft e (⨆ i, n i) = ⨆ i, dpNorCompLeft e (n i) :=
  Preord.Distributor.comp_iSup (opHom e ⊗ₘ 𝟙 Q) n

/-- Internal right norphism composition preserves arbitrary joins of norphisms. -/
theorem dpNorCompRight_iSup {ι : Sort*} {P R Q : Preord.Distributor.{u}}
    (n : ι → (dualObj P ⊗ Q ⟶ unitObj)) (g : R ⟶ Q) :
    dpNorCompRight (⨆ i, n i) g = ⨆ i, dpNorCompRight (n i) g :=
  Preord.Distributor.comp_iSup (𝟙 (dualObj P) ⊗ₘ g) n

/-- Internal left composition of `e` with a rank-one performance norphism advances `f` to
`f ≫ e`. -/
@[simp, grind =]
theorem dpNorCompLeft_rankOneCovec {P R Q : Preord.Distributor.{u}} (e : P ⟶ R)
    (f : unitObj ⟶ P) (r : Q ⟶ unitObj) :
    dpNorCompLeft e (rankOneCovec f r) = rankOneCovec (f ≫ e) r := by
  ext rq u; cases u; simp only [dpNorCompLeft_rel, rankOneCovec_rel, comp_rel]
  exact ⟨fun ⟨p, he, hf, hr⟩ ↦ ⟨⟨p, hf, he⟩, hr⟩, fun ⟨⟨p, hf, he⟩, hr⟩ ↦ ⟨p, he, hf, hr⟩⟩

/-- Internal right composition of a rank-one performance norphism with `g` pulls `r` back to
`g ≫ r`. -/
@[simp, grind =]
theorem dpNorCompRight_rankOneCovec {P R Q : Preord.Distributor.{u}}
    (f : unitObj ⟶ P) (r : Q ⟶ unitObj) (g : R ⟶ Q) :
    dpNorCompRight (rankOneCovec f r) g = rankOneCovec f (g ≫ r) := by
  ext pr u; cases u; simp only [dpNorCompRight_rel, rankOneCovec_rel, comp_rel]
  exact ⟨fun ⟨q, hg, hf, hr⟩ ↦ ⟨hf, q, hg, hr⟩, fun ⟨hf, q, hg, hr⟩ ↦ ⟨q, hg, hf, hr⟩⟩

/-- Scoped exact `ExpansiveNategory` structure on `Preord.Distributor.{u}` with internal
norphisms `Nom P Q = (dualObj P ⊗ Q ⟶ unitObj)`. -/
noncomputable scoped instance instExpansiveNategoryDistributor :
    ExpansiveNategory.{u} Preord.Distributor.{u} where
  Nom P Q := dualObj P ⊗ Q ⟶ unitObj
  incompat n m := dpIncompat n m
  norCompLeft e n := dpNorCompLeft e n
  norCompRight n g := dpNorCompRight n g
  equiv_left e n k h := by rwa [dpIncompat_dpNorCompLeft] at h
  equiv_right n g h hh := by rwa [dpIncompat_dpNorCompRight] at hh
  incompat_mono n _ _ hm := dpIncompat_mono_right n hm

@[scoped simp, scoped grind =]
theorem dp_incompat_apply {P Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (m : P ⟶ Q) :
    Nategory.incompat (C := Preord.Distributor.{u}) n m = dpIncompat n m :=
  rfl

@[scoped simp, scoped grind =]
theorem dp_norCompLeft_eq {P R Q : Preord.Distributor.{u}} (e : P ⟶ R)
    (n : dualObj P ⊗ Q ⟶ unitObj) :
    Nategory.norCompLeft (C := Preord.Distributor.{u}) e n = dpNorCompLeft e n :=
  rfl

@[scoped simp, scoped grind =]
theorem dp_norCompRight_eq {P R Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (g : R ⟶ Q) :
    Nategory.norCompRight (C := Preord.Distributor.{u}) n g = dpNorCompRight n g :=
  rfl

/-- Exact left equivariance of the `ExpansiveNategory` instance on `Preord.Distributor.{u}`. -/
theorem dp_incompat_norCompLeft_iff {P R Q : Preord.Distributor.{u}} (e : P ⟶ R)
    (n : dualObj P ⊗ Q ⟶ unitObj) (k : R ⟶ Q) :
    Nategory.incompat (C := Preord.Distributor.{u}) (Nategory.norCompLeft e n) k = true ↔
      Nategory.incompat (C := Preord.Distributor.{u}) n (e ≫ k) = true := by
  simp

/-- Exact right equivariance of the `ExpansiveNategory` instance on `Preord.Distributor.{u}`. -/
theorem dp_incompat_norCompRight_iff {P R Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (g : R ⟶ Q) (h : P ⟶ R) :
    Nategory.incompat (C := Preord.Distributor.{u}) (Nategory.norCompRight n g) h = true ↔
      Nategory.incompat (C := Preord.Distributor.{u}) n (h ≫ g) = true := by
  simp

/-- Curried monotone incompatibility of `norCompLeft` equals `exactOrderNorCompLeft`. -/
theorem dp_curriedOrderIncompat_norCompLeft {P R Q : Preord.Distributor.{u}} (e : P ⟶ R)
    (n : dualObj P ⊗ Q ⟶ unitObj) :
    curriedOrderIncompat (C := Preord.Distributor.{u}) (Nategory.norCompLeft e n) =
      exactOrderNorCompLeft e (curriedOrderIncompat (C := Preord.Distributor.{u}) n) := by
  ext k; simp

/-- Curried monotone incompatibility of `norCompRight` equals `exactOrderNorCompRight`. -/
theorem dp_curriedOrderIncompat_norCompRight {P R Q : Preord.Distributor.{u}}
    (n : dualObj P ⊗ Q ⟶ unitObj) (g : R ⟶ Q) :
    curriedOrderIncompat (C := Preord.Distributor.{u}) (Nategory.norCompRight n g) =
      exactOrderNorCompRight (curriedOrderIncompat (C := Preord.Distributor.{u}) n) g := by
  ext h; simp

end InternalComposition

/-! ### 5. Norphism Schemas, Transposed Negation, and Physical Resource Conservation -/

section ResourceConservation

open Preord.Distributor

/-- Transposed negation of a resource pool `φ : P ⟶ unitObj`, producing the upward-closed
functionality vector `negPool φ : unitObj ⟶ P` of demands outside `φ`. -/
def negPool {P : Preord.Distributor.{u}} (φ : P ⟶ unitObj) : unitObj ⟶ P where
  rel _ p := ¬ φ.rel p PUnit.unit
  mono {_ _ _ _} _ hp h h₂ := h (φ.mono_left hp h₂)

/-- Definitional formula for `negPool`. -/
theorem negPool_def {P : Preord.Distributor.{u}} (φ : P ⟶ unitObj) :
    negPool φ =
      { rel := fun _ p ↦ ¬ φ.rel p PUnit.unit
        mono := fun {_ _ _ _} _ hp h h₂ ↦ h (φ.mono_left hp h₂) } := by
  rfl

@[simp, grind =]
theorem negPool_rel {P : Preord.Distributor.{u}} (φ : P ⟶ unitObj) (u : unitObj) (p : P) :
    (negPool φ).rel u p ↔ ¬ φ.rel p PUnit.unit := by
  exact Iff.rfl

/-- Zero overlap between a resource pool `φ` and its transposed negation `negPool φ`. -/
@[simp, grind =]
theorem negPool_comp_self {P : Preord.Distributor.{u}} (φ : P ⟶ unitObj) :
    negPool φ ≫ φ = ⊥ := by
  ext u v; simp only [comp_rel, negPool_rel, bot_rel, iff_false]
  rintro ⟨p, hnp, hp⟩; exact hnp hp

/-- A single-pool conservation norphism `rankOneCovec (negPool φ) φ` does not ban `𝟙 P`. -/
@[simp, grind =]
theorem dpIncompat_poolConservation_id {P : Preord.Distributor.{u}} (φ : P ⟶ unitObj) :
    dpIncompat (rankOneCovec (negPool φ) φ) (𝟙 P) = false := by
  rw [dpIncompat_eq_false_iff, transpose_comp_rankOneCovec, Category.id_comp, negPool_comp_self]
  simp

/-- A single-pool conservation norphism allows every `m ≤ 𝟙 P`. -/
theorem dpIncompat_poolConservation_of_le_id {P : Preord.Distributor.{u}} (φ : P ⟶ unitObj)
    {m : P ⟶ P} (hm : m ≤ 𝟙 P) : dpIncompat (rankOneCovec (negPool φ) φ) m = false := by
  have hle := dpIncompat_mono_right (rankOneCovec (negPool φ) φ) hm
  rw [dpIncompat_poolConservation_id] at hle
  exact Bool.eq_false_iff.mpr fun h ↦ Bool.noConfusion (Bool.le_iff_imp.mp hle h)

/-- Resource-limitation norphism schema summing single-pool conservation bans over `S`. -/
def resourceLimitationNor {P : Preord.Distributor.{u}} (S : Set (P ⟶ unitObj)) :
    dualObj P ⊗ P ⟶ unitObj :=
  ⨆ φ ∈ S, rankOneCovec (negPool φ) φ

/-- Definitional formula for `resourceLimitationNor`. -/
theorem resourceLimitationNor_def {P : Preord.Distributor.{u}} (S : Set (P ⟶ unitObj)) :
    resourceLimitationNor S = ⨆ φ ∈ S, rankOneCovec (negPool φ) φ := by
  rfl

@[simp, grind =]
theorem resourceLimitationNor_rel {P : Preord.Distributor.{u}} (S : Set (P ⟶ unitObj))
    (pq : (dualObj P ⊗ P : Preord.Distributor.{u})) (u : unitObj) :
    (resourceLimitationNor S).rel pq u ↔
      ∃ φ ∈ S, ¬ φ.rel (OrderDual.ofDual pq.1 : P) PUnit.unit ∧ φ.rel pq.2 PUnit.unit := by
  simp only [resourceLimitationNor_def, iSup_rel, rankOneCovec_rel, negPool_rel]
  exact ⟨fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, h⟩, fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, h⟩⟩

/-- Any resource-limitation schema `resourceLimitationNor S` allows every `m ≤ 𝟙 P`. -/
theorem dpIncompat_resourceLimitationNor_of_le_id {P : Preord.Distributor.{u}}
    (S : Set (P ⟶ unitObj)) {m : P ⟶ P} (hm : m ≤ 𝟙 P) :
    dpIncompat (resourceLimitationNor S) m = false := by
  rw [dpIncompat_eq_false_iff]; intro h
  obtain ⟨p, q, hmq, hn⟩ :=
    (dpIncompat_eq_true_iff_exists _ m).mp ((dpIncompat_eq_true_iff _ m).mpr h)
  rw [resourceLimitationNor_rel] at hn
  obtain ⟨φ, _, hnp, hq⟩ := hn
  exact hnp (φ.mono_left (hm p q hmq) hq)

/-- Full physical resource-conservation norphism on `P`. -/
def conservationNor (P : Preord.Distributor.{u}) : dualObj P ⊗ P ⟶ unitObj :=
  ⨆ (φ : P ⟶ unitObj), rankOneCovec (negPool φ) φ

/-- Definitional formula for `conservationNor`. -/
theorem conservationNor_def (P : Preord.Distributor.{u}) :
    conservationNor P = ⨆ (φ : P ⟶ unitObj), rankOneCovec (negPool φ) φ := by
  rfl

/-- Elementwise characterization of `conservationNor P`: relates `(toDual p, q)` to `*` iff
`¬ (p ≤ q)`. -/
@[simp, grind =]
theorem conservationNor_rel (P : Preord.Distributor.{u})
    (pq : (dualObj P ⊗ P : Preord.Distributor.{u})) (u : unitObj) :
    (conservationNor P).rel pq u ↔ ¬ ((OrderDual.ofDual pq.1 : P) ≤ pq.2) := by
  simp only [conservationNor_def, iSup_rel, rankOneCovec_rel, negPool_rel]
  exact ⟨fun ⟨φ, hnp, hq⟩ hpq ↦ hnp (φ.mono_left hpq hq),
    fun h ↦ ⟨principalLower pq.2, h, le_rfl⟩⟩

/-- `conservationNor P` is already generated by principal lower-set resource pools. -/
theorem conservationNor_eq_iSup_principal (P : Preord.Distributor.{u}) :
    conservationNor P =
      ⨆ (q : P), rankOneCovec (negPool (principalLower q)) (principalLower q) := by
  ext pq u
  simp only [conservationNor_rel, iSup_rel, rankOneCovec_rel, negPool_rel, principalLower_rel]
  exact ⟨fun h ↦ ⟨pq.2, h, le_rfl⟩, fun ⟨_, hnp, hq⟩ hpq ↦ hnp (hpq.trans hq)⟩

/-- `conservationNor P` bans `m : P ⟶ P` if and only if `¬ (m ≤ 𝟙 P)`. -/
theorem dpIncompat_conservationNor_eq_true_iff {P : Preord.Distributor.{u}} (m : P ⟶ P) :
    dpIncompat (conservationNor P) m = true ↔ ¬ (m ≤ 𝟙 P) := by
  rw [dpIncompat_eq_true_iff_exists, Preord.Distributor.le_iff]
  simp only [conservationNor_rel, id_rel]
  push Not
  exact Iff.rfl

/-- `conservationNor P` allows `m : P ⟶ P` if and only if `m ≤ 𝟙 P`. -/
theorem dpIncompat_conservationNor_eq_false_iff {P : Preord.Distributor.{u}} (m : P ⟶ P) :
    dpIncompat (conservationNor P) m = false ↔ m ≤ 𝟙 P := by
  rw [Bool.eq_false_iff, ne_eq, dpIncompat_conservationNor_eq_true_iff, not_not]

/-- The full resource-conservation norphism `conservationNor P` does not ban `𝟙 P`. -/
@[simp, grind =]
theorem dpIncompat_conservationNor_id (P : Preord.Distributor.{u}) :
    dpIncompat (conservationNor P) (𝟙 P) = false :=
  (dpIncompat_conservationNor_eq_false_iff (𝟙 P)).mpr le_rfl

/-- Any design problem strictly exceeding `𝟙 P` is banned by `conservationNor P`. -/
theorem dpIncompat_conservationNor_of_id_lt {P : Preord.Distributor.{u}} {m : P ⟶ P}
    (hm : 𝟙 P < m) : dpIncompat (conservationNor P) m = true :=
  (dpIncompat_conservationNor_eq_true_iff m).mpr (not_le_of_gt hm)

/-- Left loop-impossibility propagation from `¬ (e ≫ g ≤ 𝟙 P)`. -/
theorem dpIncompat_dpNorCompLeft_conservationNor_of_not_le_id {P R : Preord.Distributor.{u}}
    (e : P ⟶ R) (g : R ⟶ P) (h : ¬ (e ≫ g ≤ 𝟙 P)) :
    dpIncompat (dpNorCompLeft e (conservationNor P)) g = true := by
  rw [dpIncompat_dpNorCompLeft, dpIncompat_conservationNor_eq_true_iff]
  exact h

/-- Right loop-impossibility propagation from `¬ (e ≫ g ≤ 𝟙 P)`. -/
theorem dpIncompat_dpNorCompRight_conservationNor_of_not_le_id {P R : Preord.Distributor.{u}}
    (e : P ⟶ R) (g : R ⟶ P) (h : ¬ (e ≫ g ≤ 𝟙 P)) :
    dpIncompat (dpNorCompRight (conservationNor P) g) e = true := by
  rw [dpIncompat_dpNorCompRight, dpIncompat_conservationNor_eq_true_iff]
  exact h

end ResourceConservation

/-! ### 6. Concrete Non-Degenerate Co-design Benchmark on `Preord.Distributor.of ℕ` -/

section NatBenchmark

open Preord.Distributor

/-- Lossy converter on `of ℕ` requiring `p + 1 ≤ q`. -/
def lossyNatDP : of ℕ ⟶ of ℕ where
  rel (p q : ℕ) := p + 1 ≤ q
  mono {_ _ _ _} hp hq h := Nat.le_trans (Nat.add_le_add_right hp 1) (Nat.le_trans h hq)

@[simp, grind =]
theorem lossyNatDP_rel (p q : ℕ) : lossyNatDP.rel p q ↔ p + 1 ≤ q := by
  exact Iff.rfl

/-- Resource-creating converter on `of ℕ` satisfying `p ≤ q + 1`. -/
def freeEnergyNatDP : of ℕ ⟶ of ℕ where
  rel (p q : ℕ) := p ≤ q + 1
  mono {_ _ _ _} hp hq h := Nat.le_trans hp (Nat.le_trans h (Nat.add_le_add_right hq 1))

@[simp, grind =]
theorem freeEnergyNatDP_rel (p q : ℕ) : freeEnergyNatDP.rel p q ↔ p ≤ q + 1 := by
  exact Iff.rfl

/-- Resource-doubling converter on `of ℕ` satisfying `p ≤ 2 * q`. -/
def doublingNatDP : of ℕ ⟶ of ℕ where
  rel (p q : ℕ) := p ≤ 2 * q
  mono {_ _ _ _} hp hq h := Nat.le_trans hp (Nat.le_trans h (Nat.mul_le_mul_left 2 hq))

@[simp, grind =]
theorem doublingNatDP_rel (p q : ℕ) : doublingNatDP.rel p q ↔ p ≤ 2 * q := by
  exact Iff.rfl

/-- Concrete intended-domain co-design benchmark on `of ℕ`: `𝟙 (of ℕ)` and `lossyNatDP` satisfy
resource conservation, `freeEnergyNatDP` strictly exceeds `𝟙 (of ℕ)` and is banned, and composing
`doublingNatDP` on the left of `conservationNor (of ℕ)` bans closing the loop with `𝟙 (of ℕ)`. -/
theorem codesign_conservation_benchmark :
    dpIncompat (conservationNor (of ℕ)) (𝟙 (of ℕ)) = false ∧
      dpIncompat (conservationNor (of ℕ)) lossyNatDP = false ∧
      𝟙 (of ℕ) < freeEnergyNatDP ∧
      dpIncompat (conservationNor (of ℕ)) freeEnergyNatDP = true ∧
      dpIncompat (dpNorCompLeft doublingNatDP (conservationNor (of ℕ))) (𝟙 (of ℕ)) = true := by
  have hlossy : lossyNatDP ≤ 𝟙 (of ℕ) := fun (p q : ℕ) h ↦
    Nat.le_trans (Nat.le_succ p) ((lossyNatDP_rel p q).mp h)
  have hfree_lt : 𝟙 (of ℕ) < freeEnergyNatDP := by
    refine lt_iff_le_not_ge.mpr ⟨fun (p q : ℕ) h ↦ Nat.le_trans h (Nat.le_succ q), fun hle ↦ ?_⟩
    have h10 : (1 : ℕ) ≤ 0 := hle (1 : ℕ) (0 : ℕ) (Nat.le_refl 1)
    exact Nat.not_succ_le_zero 0 h10
  have hdouble_not : ¬ (doublingNatDP ≫ 𝟙 (of ℕ) ≤ 𝟙 (of ℕ)) := by
    rw [Category.comp_id]
    intro hle
    have h21 : (2 : ℕ) ≤ 1 := hle (2 : ℕ) (1 : ℕ) (Nat.le_refl 2)
    omega
  exact ⟨dpIncompat_conservationNor_id (of ℕ),
    (dpIncompat_conservationNor_eq_false_iff lossyNatDP).mpr hlossy,
    hfree_lt,
    dpIncompat_conservationNor_of_id_lt hfree_lt,
    dpIncompat_dpNorCompLeft_conservationNor_of_not_le_id doublingNatDP (𝟙 (of ℕ)) hdouble_not⟩

end NatBenchmark

end Papers.arxiv_2404_03224
