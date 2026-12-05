module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, "On Geometric
   Implications", arXiv:2405.04625 (arXiv:2405.04625v1), https://arxiv.org/abs/2405.04625, DOI:
   https://doi.org/10.1007/s11225-023-10094-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04625.GeometricDefs

/-!
# Classification of Geometric Categories Over Local Subcategories of `TopCat`

Formalizes the classification of geometric categories of strong spaces over local subcategories of
`TopCat` with a terminal object, its specialization to full local subcategories and to `TopCat`,
and non-degenerate witnesses for every branch (`arXiv:2405.04625v1`) under standard Lean axioms.

## Main declarations
- `Subcat.IsGeometricOver.{isWeaklyBooleanSpace_of_isLocal, isFullOver_of_isLocal,
  eq_iff_obj_eq_of_isLocal, exists_obj_core_eq_comap_of_isLocal}`.
- `Subcat.{geometricOver_iff_eq_trivialGeom_of_exists_not_isLocallyIndiscrete,
  classification_of_isLocallyIndiscrete, classification_of_indiscreteTopology}`.
- `Subcat.{IsLocal.exists_isTerminal_of_isFullSubcat,
  geometricOver_full_iff_eq_trivialGeom_of_exists_not_isLocallyIndiscrete,
  classification_full_of_isLocallyIndiscrete, classification_full_of_indiscreteTopology}`.
- `sierpinskiTop`, `isGeometricOver_top_iff`, `setOf_isGeometricOver_top`, `hausdorffFullSubcat`,
  `locallyIndiscreteFullSubcat`, `locallyIndiscreteFiniteRangeSubcat`, `indiscreteFullSubcat`,
  `hausdorffInjectiveSubcat`.

## Source correspondence
Corresponds to `main.tex` (`arXiv:2405.04625v1`), Section 4:
- Theorem 4.5 (lines 443–464):
  `Subcat.IsGeometricOver.isWeaklyBooleanSpace_of_isLocal`,
  `Subcat.geometricOver_iff_eq_trivialGeom_of_exists_not_isLocallyIndiscrete`,
  `Subcat.classification_of_isLocallyIndiscrete`, `Subcat.classification_of_indiscreteTopology`.
- Corollary 4.6 (lines 466–479):
  `Subcat.geometricOver_full_iff_eq_trivialGeom_of_exists_not_isLocallyIndiscrete`,
  `Subcat.classification_full_of_isLocallyIndiscrete`,
  `Subcat.classification_full_of_indiscreteTopology`.
- Corollary 4.7 (lines 481–483): `isGeometricOver_top_iff`, `setOf_isGeometricOver_top`.
-/

public section
namespace Papers.arxiv_2405_04625
open CategoryTheory _root_.TopologicalSpace _root_.Topology
open Papers.arxiv_2405_04625.TopologicalSpace Papers.arxiv_2405_04625.Topology
universe u

namespace Subcat.IsGeometricOver
variable {C C₁ C₂ : Subcat StrongSpaceCat.{u}} {S : Subcat TopCat.{u}}

/-- Over a local subcategory `S` of `TopCat`, every object of a geometric category `C` over `S` is
a weakly Boolean strong space. -/
theorem isWeaklyBooleanSpace_of_isLocal (hC : C.IsGeometricOver S) (hLoc : S.IsLocal)
    {B : StrongSpaceCat.{u}} (hB : C.obj B) : B.IsWeaklyBooleanSpace := by
  rw [StrongSpaceCat.isWeaklyBooleanSpace_iff, Order.StrongAlgebra.isWeaklyBoolean_iff]
  refine ⟨((TopologicalSpace.Opens.open_preservation_tfae B.space B.alg).out 3 5).mp ?_,
    ((TopologicalSpace.Opens.closed_preservation_tfae B.space B.alg).out 3 5).mp ?_⟩
  all_goals
    intro X _ f hf
    obtain ⟨SX, hf', _, _⟩ := hC.exists_lift hB
      (hLoc.of_isEmbedding (f := TopCat.ofHom ⟨f, hf.continuous⟩) (hC.map_obj hB) hf.isEmbedding).2
    exact ⟨SX, hf'⟩
/-- Every geometric category over a local subcategory `S` is automatically full over `S`. -/
theorem isFullOver_of_isLocal (hC : C.IsGeometricOver S) (hLoc : S.IsLocal) : C.IsFullOver S :=
  hC.isFullOver_of_forall_isWeaklyBooleanSpace fun _ hA ↦ hC.isWeaklyBooleanSpace_of_isLocal hLoc hA
/-- Geometric categories over a local subcategory `S` with equal object predicates are equal. -/
theorem eq_of_obj_eq_of_isLocal (h₁ : C₁.IsGeometricOver S) (h₂ : C₂.IsGeometricOver S)
    (hLoc : S.IsLocal) (hobj : C₁.obj = C₂.obj) : C₁ = C₂ :=
  h₁.eq_of_obj_eq_of_forall_isWeaklyBooleanSpace h₂
    (fun _ hA ↦ h₁.isWeaklyBooleanSpace_of_isLocal hLoc hA) hobj
/-- Two geometric categories over a local subcategory `S` are equal iff their objects coincide. -/
theorem eq_iff_obj_eq_of_isLocal (h₁ : C₁.IsGeometricOver S) (h₂ : C₂.IsGeometricOver S)
    (hLoc : S.IsLocal) : C₁ = C₂ ↔ C₁.obj = C₂.obj :=
  ⟨congrArg Subcat.obj, h₁.eq_of_obj_eq_of_isLocal h₂ hLoc⟩
/-- Pulling back `B` in `C` along `f : X ⟶ B.space` in a local subcategory `S` yields a weakly
Boolean space over `X` in `C` with core `Opens.comap f.hom B.core`. -/
theorem exists_obj_core_eq_comap_of_isLocal (hC : C.IsGeometricOver S) (hLoc : S.IsLocal)
    {B : StrongSpaceCat.{u}} (hB : C.obj B) {X : TopCat.{u}} {f : X ⟶ B.space} (hf : S.hom f) :
    ∃ SX : Order.StrongAlgebra (Opens X), C.obj ⟨X, SX⟩ ∧
      (⟨X, SX⟩ : StrongSpaceCat.{u}).IsWeaklyBooleanSpace ∧
      (⟨X, SX⟩ : StrongSpaceCat.{u}).core = Opens.comap f.hom B.core := by
  obtain ⟨SX, hf', hCX, _⟩ := hC.exists_lift hB hf
  have hSX := hC.isWeaklyBooleanSpace_of_isLocal hLoc hCX
  have hBw := hC.isWeaklyBooleanSpace_of_isLocal hLoc hB
  exact ⟨SX, hCX, hSX, ((Topology.isStrongSpaceMap_iff_comap_neg_top_eq hSX hBw f.hom).mp hf').symm⟩

end Subcat.IsGeometricOver

private lemma isEmbedding_of_subsingleton' {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [Subsingleton α] (f : α → β) : _root_.Topology.IsEmbedding f := by
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_⟩, fun a b _ ↦ Subsingleton.elim a b⟩
  by_cases hU : U.Nonempty
  · obtain ⟨a, ha⟩ := hU
    have hEq : U = Set.univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x a ▸ ha
    rw [hEq]; exact ⟨fun _ ↦ isOpen_induced isOpen_univ, fun _ ↦ isOpen_univ⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hU]
    exact ⟨fun _ ↦ isOpen_induced isOpen_empty, fun _ ↦ isOpen_empty⟩
private lemma exists_open_ne_bot_ne_top_of_not_indiscrete {X : Type*} [TopologicalSpace X]
    (h : ¬ IndiscreteTopology X) : ∃ U : Opens X, U ≠ ⊥ ∧ U ≠ ⊤ := by
  by_contra hAll; push Not at hAll; apply h; refine ⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_⟩
  rw [isOpen_top_iff]
  refine ⟨fun hU ↦ ?_, fun hU ↦ hU.elim (fun e ↦ e ▸ isOpen_empty) (fun e ↦ e ▸ isOpen_univ)⟩
  by_cases hbot : (⟨U, hU⟩ : Opens X) = ⊥
  · exact Or.inl (congrArg SetLike.coe hbot)
  · exact Or.inr (congrArg SetLike.coe (hAll ⟨U, hU⟩ hbot))
private lemma exists_notMem_of_ne_top {X : Type*} [TopologicalSpace X] {U : Opens X}
    (hU : U ≠ ⊤) : ∃ x : X, x ∉ (U : Set X) := by
  by_contra hall; push Not at hall; exact hU (Opens.ext (Set.eq_univ_of_forall hall))
private lemma exists_mem_of_ne_bot {X : Type*} [TopologicalSpace X] {U : Opens X}
    (hU : U ≠ ⊥) : ∃ x : X, x ∈ (U : Set X) := by
  by_contra hall; push Not at hall; exact hU (Opens.ext (Set.eq_empty_of_forall_notMem hall))
private lemma isEmbedding_twoPoint_of_isClopen {D Y : Type*} [TopologicalSpace D]
    [DiscreteTopology D] [TopologicalSpace Y] (e : Fin 2 ≃ D) {U : Set Y} (hU : IsClopen U)
    {y z : Y} (hy : y ∈ U) (hz : z ∉ U) :
    _root_.Topology.IsEmbedding
      (fun d : D ↦ @ite Y (e.symm d = 0) (Classical.propDecidable _) y z) := by
  let i : D → Y := fun d ↦ @ite Y (e.symm d = 0) (Classical.propDecidable _) y z
  change _root_.Topology.IsEmbedding i; classical
  have hyz : y ≠ z := fun h ↦ hz (h ▸ hy)
  have hcase : ∀ d : D, e.symm d = 0 ∨ e.symm d = 1 := fun d ↦ Fin.exists_fin_two.mp ⟨e.symm d, rfl⟩
  have hinj : Function.Injective i := fun d₁ d₂ hEq ↦ by
    apply e.symm.injective
    rcases hcase d₁ with h₁ | h₁ <;> rcases hcase d₂ with h₂ | h₂
    · exact h₁.trans h₂.symm
    · exfalso; apply hyz; dsimp only [i] at hEq; simpa [h₁, h₂] using hEq
    · exfalso; apply hyz; dsimp only [i] at hEq; simpa [h₁, h₂] using hEq.symm
    · exact h₁.trans h₂.symm
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun W ↦
    ⟨fun _ ↦ isOpen_induced_iff.mpr ?_, fun _ ↦ isOpen_discrete W⟩⟩, hinj⟩
  by_cases h0 : e 0 ∈ W <;> by_cases h1 : e 1 ∈ W
  · refine ⟨Set.univ, isOpen_univ, ?_⟩; rw [Set.preimage_univ]
    refine (Set.eq_univ_iff_forall.mpr fun d ↦ ?_).symm
    rcases hcase d with hd | hd <;> rw [← e.apply_symm_apply d, hd] <;> assumption
  · refine ⟨U, hU.2, Set.ext fun d ↦ ?_⟩
    rcases hcase d with hd | hd
    · have hd' : d = e 0 := by rw [← e.apply_symm_apply d, hd]
      subst hd'; dsimp only [i]; simp [hy, h0]
    · have hd' : d = e 1 := by rw [← e.apply_symm_apply d, hd]
      subst hd'; dsimp only [i]; simp [hz, h1]
  · refine ⟨Uᶜ, hU.1.isOpen_compl, Set.ext fun d ↦ ?_⟩
    rcases hcase d with hd | hd
    · have hd' : d = e 0 := by rw [← e.apply_symm_apply d, hd]
      subst hd'; dsimp only [i]; simp [hy, h0]
    · have hd' : d = e 1 := by rw [← e.apply_symm_apply d, hd]
      subst hd'; dsimp only [i]; simp [hz, h1]
  · refine ⟨∅, isOpen_empty, ?_⟩; rw [Set.preimage_empty]
    refine (Set.eq_empty_iff_forall_notMem.mpr fun d hdW ↦ ?_).symm
    rcases hcase d with hd | hd
    · exact h0 (by rwa [← e.apply_symm_apply d, hd] at hdW)
    · exact h1 (by rwa [← e.apply_symm_apply d, hd] at hdW)

namespace Subcat

/-- Over a local subcategory `S` with a terminal object, if `S` contains a space that is not
locally indiscrete, then `S.trivialGeom` is the unique geometric category over `S`. -/
theorem geometricOver_iff_eq_trivialGeom_of_exists_not_isLocallyIndiscrete (S : Subcat TopCat.{u})
    (hLoc : S.IsLocal) (hTerm : ∃ T : S.Obj, Nonempty (Limits.IsTerminal T))
    (hNotLI : ∃ X : TopCat.{u}, S.obj X ∧ ¬ TopologicalSpace.IsLocallyIndiscrete X)
    (C : Subcat StrongSpaceCat.{u}) : C.IsGeometricOver S ↔ C = S.trivialGeom := by
  refine ⟨fun hC ↦ ?_, fun hEq ↦ hEq ▸ S.isGeometricOver_trivialGeom⟩
  obtain ⟨_, hUnitHom⟩ := isFullObj_iff.mp ((hLoc.exists_isTerminal_iff_isFullObj_unit).mp hTerm)
  have hTriv : ∀ B : StrongSpaceCat.{u}, C.obj B → B = StrongSpaceCat.trivial B.space := by
    intro B hB
    apply StrongSpaceCat.eq_trivial_of_core_eq_top (hC.isWeaklyBooleanSpace_of_isLocal hLoc hB)
    by_contra hne
    obtain ⟨y, hy⟩ := exists_notMem_of_ne_top hne; obtain ⟨X, hX, hXnotLI⟩ := hNotLI
    let pt : X ⟶ TopCat.of (ULift.{u} Unit) := TopCat.ofHom ⟨fun _ ↦ ULift.up (), continuous_const⟩
    let emb : TopCat.of (ULift.{u} Unit) ⟶ B.space := TopCat.ofHom ⟨fun _ ↦ y, continuous_const⟩
    have hf : S.hom (pt ≫ emb) := S.comp_mem (hUnitHom pt hX)
      (hLoc.of_isEmbedding (f := emb) (hC.map_obj hB) (isEmbedding_of_subsingleton' emb.hom)).2
    obtain ⟨SX, _, hSXw, hcore⟩ := hC.exists_obj_core_eq_comap_of_isLocal hLoc hB hf
    have hbot : (⟨X, SX⟩ : StrongSpaceCat.{u}).core = ⊥ := by
      rw [hcore]; ext x; exact ⟨fun hx ↦ False.elim (hy hx), False.elim⟩
    exact hXnotLI (StrongSpaceCat.isLocallyIndiscrete_of_core_eq_bot hSXw hbot)
  refine hC.eq_of_obj_eq_of_isLocal S.isGeometricOver_trivialGeom hLoc (funext fun B ↦ propext ?_)
  rw [trivialGeom_obj]
  refine ⟨fun hB ↦ ⟨hC.map_obj hB, hTriv B hB⟩, fun ⟨hX, hEq⟩ ↦ ?_⟩
  obtain ⟨SB, hSB⟩ := hC.exists_alg hX
  exact ((hTriv ⟨B.space, SB⟩ hSB).trans hEq.symm) ▸ hSB
/-- Set-of-categories form of uniqueness over a local subcategory with a terminal object and a
non-locally-indiscrete space. -/
theorem setOf_isGeometricOver_eq_singleton_trivialGeom (S : Subcat TopCat.{u}) (hLoc : S.IsLocal)
    (hTerm : ∃ T : S.Obj, Nonempty (Limits.IsTerminal T))
    (hNotLI : ∃ X : TopCat.{u}, S.obj X ∧ ¬ TopologicalSpace.IsLocallyIndiscrete X) :
    {C : Subcat StrongSpaceCat.{u} | C.IsGeometricOver S} = {S.trivialGeom} :=
  Set.ext (S.geometricOver_iff_eq_trivialGeom_of_exists_not_isLocallyIndiscrete hLoc hTerm hNotLI)
/-- Over any local subcategory `S` consisting of locally indiscrete spaces, `S.trivialGeom`,
`S.booleanGeom hLI`, and `S.booleanTrivialGeom hLI` are pairwise distinct. -/
theorem pairwise_ne_geometricOver_three (S : Subcat TopCat.{u}) (hLoc : S.IsLocal)
    (hLI : ∀ X : TopCat.{u}, S.obj X → TopologicalSpace.IsLocallyIndiscrete X) :
    List.Pairwise (· ≠ ·) [S.trivialGeom, S.booleanGeom hLI, S.booleanTrivialGeom hLI] := by
  let P₀ : TopCat.{u} := TopCat.of (ULift.{u} Unit)
  have hP₀ : S.obj P₀ := hLoc.obj_of_unique P₀; let _ := hLI P₀ hP₀
  have hbot_ne_top : (⊥ : Opens P₀) ≠ ⊤ := fun h ↦
    (show ULift.up () ∈ (⊥ : Opens P₀) from h.symm ▸ trivial)
  have hbt_ne : StrongSpaceCat.boolean P₀ ≠ StrongSpaceCat.trivial P₀ := fun h ↦
    hbot_ne_top ((StrongSpaceCat.core_boolean P₀).symm.trans
      (((StrongSpaceCat.eq_iff_core_eq_of_space_eq (StrongSpaceCat.isWeaklyBooleanSpace_boolean P₀)
        (StrongSpaceCat.isWeaklyBooleanSpace_trivial P₀) rfl).mp h).trans
        (StrongSpaceCat.core_trivial P₀)))
  have h_not_triv : ¬ S.trivialGeom.obj (StrongSpaceCat.boolean P₀) := by
    rw [trivialGeom_obj]; exact fun ⟨_, h⟩ ↦ hbt_ne h
  have h_not_bool : ¬ (S.booleanGeom hLI).obj (StrongSpaceCat.trivial P₀) := by
    rw [booleanGeom_obj]; exact fun ⟨_, h⟩ ↦ hbt_ne h.symm
  have h_in_triv : S.trivialGeom.obj (StrongSpaceCat.trivial P₀) :=
    (trivialGeom_obj S _).mpr ⟨hP₀, rfl⟩
  have h_in_bool : (S.booleanGeom hLI).obj (StrongSpaceCat.boolean P₀) :=
    (booleanGeom_obj S hLI _).mpr ⟨hP₀, rfl⟩
  refine List.Pairwise.cons (fun b hb hEq ↦ ?_)
    (List.Pairwise.cons (fun b hb hEq ↦ ?_) (List.pairwise_singleton _ _))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact h_not_bool (hEq ▸ h_in_triv)
    · exact h_not_triv (hEq.symm ▸ (booleanTrivialGeom_obj S hLI _).mpr (Or.inl h_in_bool))
  · rw [List.mem_singleton.mp hb] at hEq
    exact h_not_bool (hEq.symm ▸ (booleanTrivialGeom_obj S hLI _).mpr (Or.inr h_in_triv))

private lemma eq_of_forall_core_eq_bot_or_top {S : Subcat TopCat.{u}} (hLoc : S.IsLocal)
    (hTerm : ∃ T : S.Obj, Nonempty (Limits.IsTerminal T))
    (hLI : ∀ X : TopCat.{u}, S.obj X → TopologicalSpace.IsLocallyIndiscrete X)
    {C : Subcat StrongSpaceCat.{u}} (hC : C.IsGeometricOver S)
    (hCore : ∀ B : StrongSpaceCat.{u}, C.obj B → B.core = ⊥ ∨ B.core = ⊤) :
    C = S.trivialGeom ∨ C = S.booleanGeom hLI ∨ C = S.booleanTrivialGeom hLI := by
  let P₀ : TopCat.{u} := TopCat.of (ULift.{u} Unit)
  obtain ⟨hP₀, hUnitHom⟩ := isFullObj_iff.mp ((hLoc.exists_isTerminal_iff_isFullObj_unit).mp hTerm)
  let _ := hLI P₀ hP₀
  have hPullBool : C.obj (StrongSpaceCat.boolean P₀) →
      ∀ Y : TopCat.{u}, ∀ hY : S.obj Y, C.obj (@StrongSpaceCat.boolean Y (hLI Y hY)) := by
    intro hb₀ Y hY; let _ := hLI Y hY
    let pt : Y ⟶ P₀ := TopCat.ofHom ⟨fun _ ↦ ULift.up (), continuous_const⟩
    obtain ⟨SY, hCY, hSYw, hcore⟩ :=
      hC.exists_obj_core_eq_comap_of_isLocal hLoc hb₀ (hUnitHom pt hY)
    rw [StrongSpaceCat.core_boolean P₀, map_bot] at hcore
    exact StrongSpaceCat.eq_boolean_of_core_eq_bot hSYw hcore ▸ hCY
  have hPullTriv : C.obj (StrongSpaceCat.trivial P₀) →
      ∀ Y : TopCat.{u}, S.obj Y → C.obj (StrongSpaceCat.trivial Y) := by
    intro ht₀ Y hY
    let pt : Y ⟶ P₀ := TopCat.ofHom ⟨fun _ ↦ ULift.up (), continuous_const⟩
    obtain ⟨SY, hCY, hSYw, hcore⟩ :=
      hC.exists_obj_core_eq_comap_of_isLocal hLoc ht₀ (hUnitHom pt hY)
    rw [StrongSpaceCat.core_trivial P₀, map_top] at hcore
    exact StrongSpaceCat.eq_trivial_of_core_eq_top hSYw hcore ▸ hCY
  have hMemBT : ∀ B : StrongSpaceCat.{u}, C.obj B → (S.booleanTrivialGeom hLI).obj B := by
    intro B hB; rw [booleanTrivialGeom_obj, booleanGeom_obj, trivialGeom_obj]
    have hY : S.obj B.space := hC.map_obj hB; let _ := hLI B.space hY
    have hBw := hC.isWeaklyBooleanSpace_of_isLocal hLoc hB
    exact (hCore B hB).elim (fun h ↦ Or.inl ⟨hY, StrongSpaceCat.eq_boolean_of_core_eq_bot hBw h⟩)
      (fun h ↦ Or.inr ⟨hY, StrongSpaceCat.eq_trivial_of_core_eq_top hBw h⟩)
  by_cases hb₀ : C.obj (StrongSpaceCat.boolean P₀) <;>
    by_cases ht₀ : C.obj (StrongSpaceCat.trivial P₀)
  · right; right
    refine hC.eq_of_obj_eq_of_isLocal (S.isGeometricOver_booleanTrivialGeom hLI) hLoc
      (funext fun B ↦ propext ⟨hMemBT B, fun hB ↦ ?_⟩)
    rw [booleanTrivialGeom_obj, booleanGeom_obj, trivialGeom_obj] at hB
    exact hB.elim (fun ⟨hY, hEq⟩ ↦ hEq.symm ▸ hPullBool hb₀ B.space hY)
      (fun ⟨hY, hEq⟩ ↦ hEq.symm ▸ hPullTriv ht₀ B.space hY)
  · right; left
    refine hC.eq_of_obj_eq_of_isLocal (S.isGeometricOver_booleanGeom hLI) hLoc (funext fun B ↦ ?_)
    rw [booleanGeom_obj]
    refine propext ⟨fun hB ↦ ?_, fun ⟨hY, hEq⟩ ↦ hEq.symm ▸ hPullBool hb₀ B.space hY⟩
    have hY : S.obj B.space := hC.map_obj hB; let _ := hLI B.space hY
    refine ⟨hY, StrongSpaceCat.eq_boolean_of_core_eq_bot
      (hC.isWeaklyBooleanSpace_of_isLocal hLoc hB) ?_⟩
    rcases hCore B hB with hbot | htop
    · exact hbot
    · by_cases hne : Nonempty B.space
      · obtain ⟨y⟩ := hne; let emb : P₀ ⟶ B.space := TopCat.ofHom ⟨fun _ ↦ y, continuous_const⟩
        obtain ⟨SP, hCP, hSPw, hcore⟩ := hC.exists_obj_core_eq_comap_of_isLocal hLoc hB
          (hLoc.of_isEmbedding (f := emb) hY (isEmbedding_of_subsingleton' emb.hom)).2
        rw [htop, map_top] at hcore
        exact False.elim (ht₀ (StrongSpaceCat.eq_trivial_of_core_eq_top hSPw hcore ▸ hCP))
      · have _ : IsEmpty B.space := not_nonempty_iff.mp hne
        exact Opens.ext (Set.eq_empty_of_isEmpty _)
  · left
    refine hC.eq_of_obj_eq_of_isLocal S.isGeometricOver_trivialGeom hLoc (funext fun B ↦ ?_)
    rw [trivialGeom_obj]
    refine propext ⟨fun hB ↦ ?_, fun ⟨hY, hEq⟩ ↦ hEq.symm ▸ hPullTriv ht₀ B.space hY⟩
    have hY : S.obj B.space := hC.map_obj hB; let _ := hLI B.space hY
    refine ⟨hY, StrongSpaceCat.eq_trivial_of_core_eq_top
      (hC.isWeaklyBooleanSpace_of_isLocal hLoc hB) ?_⟩
    rcases hCore B hB with hbot | htop
    · by_cases hne : Nonempty B.space
      · obtain ⟨y⟩ := hne; let emb : P₀ ⟶ B.space := TopCat.ofHom ⟨fun _ ↦ y, continuous_const⟩
        obtain ⟨SP, hCP, hSPw, hcore⟩ := hC.exists_obj_core_eq_comap_of_isLocal hLoc hB
          (hLoc.of_isEmbedding (f := emb) hY (isEmbedding_of_subsingleton' emb.hom)).2
        rw [hbot, map_bot] at hcore
        exact False.elim (hb₀ (StrongSpaceCat.eq_boolean_of_core_eq_bot hSPw hcore ▸ hCP))
      · have _ : IsEmpty B.space := not_nonempty_iff.mp hne
        exact Opens.ext (Subsingleton.elim _ _)
    · exact htop
  · obtain ⟨SP, hCP⟩ := hC.exists_alg hP₀; have hBT := hMemBT ⟨P₀, SP⟩ hCP
    rw [booleanTrivialGeom_obj, booleanGeom_obj, trivialGeom_obj] at hBT
    exact hBT.elim (fun ⟨_, hEq⟩ ↦ False.elim (hb₀ (hEq ▸ hCP)))
      (fun ⟨_, hEq⟩ ↦ False.elim (ht₀ (hEq ▸ hCP)))
/-- Over a local subcategory `S` of locally indiscrete spaces containing a non-indiscrete space,
`S.trivialGeom`, `S.booleanGeom hLI`, `S.booleanTrivialGeom hLI`, and `S.allWBIGeom` are pairwise
distinct. -/
theorem pairwise_ne_geometricOver_four (S : Subcat TopCat.{u}) (hLoc : S.IsLocal)
    (hLI : ∀ X : TopCat.{u}, S.obj X → TopologicalSpace.IsLocallyIndiscrete X)
    (hNonInd : ∃ X : TopCat.{u}, S.obj X ∧ ¬ IndiscreteTopology X) :
    List.Pairwise (· ≠ ·)
      [S.trivialGeom, S.booleanGeom hLI, S.booleanTrivialGeom hLI, S.allWBIGeom] := by
  obtain ⟨X, hX, hXnon⟩ := hNonInd
  obtain ⟨M, hMbot, hMtop⟩ := exists_open_ne_bot_ne_top_of_not_indiscrete hXnon
  let _ := hLI X hX; let A : StrongSpaceCat.{u} := StrongSpaceCat.wbsOfLocallyIndiscrete X M
  have hAw : A.IsWeaklyBooleanSpace :=
    StrongSpaceCat.isWeaklyBooleanSpace_wbsOfLocallyIndiscrete X M
  have hA_all : S.allWBIGeom.obj A := (allWBIGeom_obj S A).mpr ⟨hX, hAw⟩
  have hA_not_bt : ¬ (S.booleanTrivialGeom hLI).obj A := by
    rw [booleanTrivialGeom_obj, booleanGeom_obj, trivialGeom_obj]
    rintro (⟨_, hEq⟩ | ⟨_, hEq⟩)
    · have hc := (StrongSpaceCat.eq_iff_core_eq_of_space_eq hAw
        (@StrongSpaceCat.isWeaklyBooleanSpace_boolean A.space (hLI A.space hX)) rfl).mp hEq
      exact hMbot ((StrongSpaceCat.core_wbsOfLocallyIndiscrete X M).symm.trans
        (hc.trans (@StrongSpaceCat.core_boolean A.space (hLI A.space hX))))
    · have hc := (StrongSpaceCat.eq_iff_core_eq_of_space_eq hAw
        (StrongSpaceCat.isWeaklyBooleanSpace_trivial A.space) rfl).mp hEq
      exact hMtop ((StrongSpaceCat.core_wbsOfLocallyIndiscrete X M).symm.trans
        (hc.trans (StrongSpaceCat.core_trivial A.space)))
  change List.Pairwise (· ≠ ·)
    ([S.trivialGeom, S.booleanGeom hLI, S.booleanTrivialGeom hLI] ++ [S.allWBIGeom])
  refine List.pairwise_append.mpr ⟨S.pairwise_ne_geometricOver_three hLoc hLI,
    List.pairwise_singleton _ _, fun C hC D hD hEq ↦ ?_⟩
  rw [List.mem_singleton.mp hD] at hEq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl
  · exact hA_not_bt ((booleanTrivialGeom_obj S hLI A).mpr (Or.inr (hEq.symm ▸ hA_all)))
  · exact hA_not_bt ((booleanTrivialGeom_obj S hLI A).mpr (Or.inl (hEq.symm ▸ hA_all)))
  · exact hA_not_bt (hEq.symm ▸ hA_all)
/-- Over a local subcategory `S` with a terminal object consisting of locally indiscrete spaces and
containing a full discrete two-point space, the geometric categories over `S` are precisely
`S.trivialGeom`, `S.booleanGeom hLI`, `S.booleanTrivialGeom hLI`, and `S.allWBIGeom`. -/
theorem geometricOver_iff_of_isLocallyIndiscrete_of_exists_full_two (S : Subcat TopCat.{u})
    (hLoc : S.IsLocal) (hTerm : ∃ T : S.Obj, Nonempty (Limits.IsTerminal T))
    (hLI : ∀ X : TopCat.{u}, S.obj X → TopologicalSpace.IsLocallyIndiscrete X)
    (hTwo : ∃ D : TopCat.{u}, DiscreteTopology D ∧ Nat.card D = 2 ∧ S.IsFullObj D)
    (C : Subcat StrongSpaceCat.{u}) :
    C.IsGeometricOver S ↔ C = S.trivialGeom ∨ C = S.booleanGeom hLI ∨
      C = S.booleanTrivialGeom hLI ∨ C = S.allWBIGeom := by
  refine ⟨fun hC ↦ ?_, ?_⟩
  · by_cases hAll : ∀ B : StrongSpaceCat.{u}, C.obj B → B.core = ⊥ ∨ B.core = ⊤
    · rcases eq_of_forall_core_eq_bot_or_top hLoc hTerm hLI hC hAll with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
    · right; right; right; push Not at hAll
      obtain ⟨B, hB, hBbot, hBtop⟩ := hAll
      obtain ⟨y, hy⟩ := exists_mem_of_ne_bot hBbot; obtain ⟨z, hz⟩ := exists_notMem_of_ne_top hBtop
      obtain ⟨D, hDdisc, hDcard, hDfull⟩ := hTwo
      obtain ⟨_, hDfullHom⟩ := isFullObj_iff.mp hDfull
      let _ := hDdisc; have _ : Finite D := Nat.finite_of_card_ne_zero (by omega)
      let e : Fin 2 ≃ D := (Finite.equivFinOfCardEq hDcard).symm
      have hBY : S.obj B.space := hC.map_obj hB; let _ := hLI B.space hBY
      have hBclopen : IsClopen (B.core : Set B.space) :=
        ⟨TopologicalSpace.IsLocallyIndiscrete.isClosed_of_isOpen B.core.isOpen, B.core.isOpen⟩
      let iFun : D → B.space := fun d ↦
        @ite B.space (e.symm d = 0) (Classical.propDecidable _) y z
      have hiEmb : _root_.Topology.IsEmbedding iFun :=
        isEmbedding_twoPoint_of_isClopen e hBclopen hy hz
      let iMap : D ⟶ B.space := TopCat.ofHom ⟨iFun, hiEmb.continuous⟩
      have hiHom : S.hom iMap := (hLoc.of_isEmbedding (f := iMap) hBY hiEmb).2
      refine hC.eq_of_obj_eq_of_isLocal (S.isGeometricOver_allWBIGeom hLI) hLoc (funext fun A ↦ ?_)
      rw [allWBIGeom_obj]
      refine propext ⟨fun hA ↦ ⟨hC.map_obj hA,
        hC.isWeaklyBooleanSpace_of_isLocal hLoc hA⟩, fun ⟨hZ, hAw⟩ ↦ ?_⟩
      let Z : TopCat.{u} := A.space; let _ := hLI Z hZ; let N : Opens Z := A.core
      let fFun : Z → D := fun x ↦ @ite D (x ∈ N) (Classical.propDecidable _) (e 0) (e 1)
      have hfCont : Continuous fFun := by
        classical
        refine continuous_def.mpr fun W _ ↦ ?_
        have hNcl := TopologicalSpace.IsLocallyIndiscrete.isClosed_of_isOpen N.isOpen
        by_cases h0 : e 0 ∈ W <;> by_cases h1 : e 1 ∈ W
        · convert isOpen_univ; ext x; by_cases hx : x ∈ N <;> simp [fFun, hx, h0, h1]
        · convert N.isOpen; ext x; by_cases hx : x ∈ N <;> simp [fFun, hx, h0, h1]
        · convert hNcl.isOpen_compl; ext x; by_cases hx : x ∈ N <;> simp [fFun, hx, h0, h1]
        · convert isOpen_empty; ext x; by_cases hx : x ∈ N <;> simp [fFun, hx, h0, h1]
      let fMap : Z ⟶ D := TopCat.ofHom ⟨fFun, hfCont⟩
      have hgHom : S.hom (fMap ≫ iMap) := S.comp_mem (hDfullHom fMap hZ) hiHom
      obtain ⟨SZ, hCZ, hSZw, hcore⟩ := hC.exists_obj_core_eq_comap_of_isLocal hLoc hB hgHom
      have hcoreEq : (⟨Z, SZ⟩ : StrongSpaceCat.{u}).core = A.core := by
        rw [hcore]; apply Opens.ext; ext x; classical
        change iFun (fFun x) ∈ B.core ↔ x ∈ N
        by_cases hx : x ∈ N
        · simp only [fFun, iFun, hx, ↓reduceIte, e.symm_apply_apply, iff_true]; exact hy
        · simp only [fFun, iFun, hx, ↓reduceIte, e.symm_apply_apply, one_ne_zero, iff_false]
          exact hz
      exact (StrongSpaceCat.eq_of_isWeaklyBooleanSpace_of_core_eq hSZw hAw rfl hcoreEq) ▸ hCZ
  · rintro (rfl | rfl | rfl | rfl)
    exacts [S.isGeometricOver_trivialGeom, S.isGeometricOver_booleanGeom hLI,
      S.isGeometricOver_booleanTrivialGeom hLI, S.isGeometricOver_allWBIGeom hLI]
/-- Locally indiscrete branch of the characterization over a local subcategory `S` with a terminal
object, a non-indiscrete space, and a full discrete two-point space: the four geometric categories
`S.trivialGeom`, `S.booleanGeom hLI`, `S.booleanTrivialGeom hLI`, and `S.allWBIGeom` are pairwise
distinct and exhaust all geometric categories over `S`. -/
theorem classification_of_isLocallyIndiscrete (S : Subcat TopCat.{u})
    (hLoc : S.IsLocal) (hTerm : ∃ T : S.Obj, Nonempty (Limits.IsTerminal T))
    (hLI : ∀ X : TopCat.{u}, S.obj X → TopologicalSpace.IsLocallyIndiscrete X)
    (hNonInd : ∃ X : TopCat.{u}, S.obj X ∧ ¬ IndiscreteTopology X)
    (hTwo : ∃ D : TopCat.{u}, DiscreteTopology D ∧ Nat.card D = 2 ∧ S.IsFullObj D) :
    List.Pairwise (· ≠ ·)
      [S.trivialGeom, S.booleanGeom hLI, S.booleanTrivialGeom hLI, S.allWBIGeom] ∧
    ∀ C : Subcat StrongSpaceCat.{u}, C.IsGeometricOver S ↔
      C = S.trivialGeom ∨ C = S.booleanGeom hLI ∨
        C = S.booleanTrivialGeom hLI ∨ C = S.allWBIGeom :=
  ⟨S.pairwise_ne_geometricOver_four hLoc hLI hNonInd,
    S.geometricOver_iff_of_isLocallyIndiscrete_of_exists_full_two hLoc hTerm hLI hTwo⟩
/-- Every subcategory consisting of indiscrete spaces consists of locally indiscrete spaces. -/
theorem isLocallyIndiscrete_of_indiscrete (S : Subcat TopCat.{u})
    (hInd : ∀ X : TopCat.{u}, S.obj X → IndiscreteTopology X) (X : TopCat.{u}) (hX : S.obj X) :
    TopologicalSpace.IsLocallyIndiscrete X := by
  let _ := hInd X hX; exact TopologicalSpace.instIsLocallyIndiscreteOfIndiscreteTopology
/-- Over a local subcategory `S` with a terminal object whose objects are all indiscrete spaces,
the geometric categories over `S` are precisely `S.trivialGeom`,
`S.booleanGeom (S.isLocallyIndiscrete_of_indiscrete hInd)`, and
`S.booleanTrivialGeom (S.isLocallyIndiscrete_of_indiscrete hInd)`. -/
theorem geometricOver_iff_of_indiscreteTopology (S : Subcat TopCat.{u}) (hLoc : S.IsLocal)
    (hTerm : ∃ T : S.Obj, Nonempty (Limits.IsTerminal T))
    (hInd : ∀ X : TopCat.{u}, S.obj X → IndiscreteTopology X)
    (C : Subcat StrongSpaceCat.{u}) :
    C.IsGeometricOver S ↔
      C = S.trivialGeom ∨ C = S.booleanGeom (S.isLocallyIndiscrete_of_indiscrete hInd) ∨
        C = S.booleanTrivialGeom (S.isLocallyIndiscrete_of_indiscrete hInd) := by
  let hLI := S.isLocallyIndiscrete_of_indiscrete hInd
  refine ⟨fun hC ↦ eq_of_forall_core_eq_bot_or_top hLoc hTerm hLI hC fun B hB ↦ ?_, ?_⟩
  · let _ := hInd B.space (hC.map_obj hB)
    exact ((IndiscreteTopology.isOpen_iff (B.core : Set B.space)).mp B.core.isOpen).imp
      Opens.ext Opens.ext
  · rintro (rfl | rfl | rfl)
    exacts [S.isGeometricOver_trivialGeom, S.isGeometricOver_booleanGeom hLI,
      S.isGeometricOver_booleanTrivialGeom hLI]
/-- Indiscrete branch of the characterization over a local subcategory `S` with a terminal object:
`S.trivialGeom`, `S.booleanGeom (S.isLocallyIndiscrete_of_indiscrete hInd)`, and
`S.booleanTrivialGeom (S.isLocallyIndiscrete_of_indiscrete hInd)` are pairwise distinct and
exhaust all geometric categories over `S`. -/
theorem classification_of_indiscreteTopology (S : Subcat TopCat.{u}) (hLoc : S.IsLocal)
    (hTerm : ∃ T : S.Obj, Nonempty (Limits.IsTerminal T))
    (hInd : ∀ X : TopCat.{u}, S.obj X → IndiscreteTopology X) :
    List.Pairwise (· ≠ ·) [S.trivialGeom,
      S.booleanGeom (S.isLocallyIndiscrete_of_indiscrete hInd),
      S.booleanTrivialGeom (S.isLocallyIndiscrete_of_indiscrete hInd)] ∧
    ∀ C : Subcat StrongSpaceCat.{u}, C.IsGeometricOver S ↔
      C = S.trivialGeom ∨ C = S.booleanGeom (S.isLocallyIndiscrete_of_indiscrete hInd) ∨
        C = S.booleanTrivialGeom (S.isLocallyIndiscrete_of_indiscrete hInd) :=
  ⟨S.pairwise_ne_geometricOver_three hLoc (S.isLocallyIndiscrete_of_indiscrete hInd),
    S.geometricOver_iff_of_indiscreteTopology hLoc hTerm hInd⟩
/-- Every full local subcategory of `TopCat` admits a terminal object. -/
theorem IsLocal.exists_isTerminal_of_isFullSubcat {S : Subcat TopCat.{u}} (hLoc : S.IsLocal)
    (hFull : S.IsFullSubcat) : ∃ T : S.Obj, Nonempty (Limits.IsTerminal T) := by
  have hP : S.obj (TopCat.of (ULift.{u} Unit)) := hLoc.obj_of_unique _
  exact (hLoc.exists_isTerminal_iff_isFullObj_unit).mpr
    (isFullObj_iff.mpr ⟨hP, fun f hY ↦ isFullSubcat_def.mp hFull f hY hP⟩)

private lemma exists_full_discrete_two_of_isFullSubcat {S : Subcat TopCat.{u}}
    (hFull : S.IsFullSubcat) (hLoc : S.IsLocal)
    (hLI : ∀ X : TopCat.{u}, S.obj X → TopologicalSpace.IsLocallyIndiscrete X)
    (hNonInd : ∃ X : TopCat.{u}, S.obj X ∧ ¬ IndiscreteTopology X) :
    ∃ D : TopCat.{u}, DiscreteTopology D ∧ Nat.card D = 2 ∧ S.IsFullObj D := by
  obtain ⟨Y, hY, hYnon⟩ := hNonInd
  obtain ⟨U, hUbot, hUtop⟩ := exists_open_ne_bot_ne_top_of_not_indiscrete hYnon
  obtain ⟨x, hx⟩ := exists_mem_of_ne_bot hUbot; obtain ⟨y, hy⟩ := exists_notMem_of_ne_top hUtop
  let _ := hLI Y hY
  have hUcl : IsClopen (U : Set Y) :=
    ⟨TopologicalSpace.IsLocallyIndiscrete.isClosed_of_isOpen U.isOpen, U.isOpen⟩
  let D : TopCat.{u} := TopCat.of (ULift.{u} Bool)
  let e : Fin 2 ≃ D := finTwoEquiv.trans Equiv.ulift.symm
  let gFun : D → Y := fun d ↦ @ite Y (e.symm d = 0) (Classical.propDecidable _) x y
  have hgEmb : _root_.Topology.IsEmbedding gFun := isEmbedding_twoPoint_of_isClopen e hUcl hx hy
  have hDobj : S.obj D := (hLoc.of_isEmbedding (f := TopCat.ofHom ⟨gFun, hgEmb.continuous⟩) hY
    hgEmb).1
  exact ⟨D, inferInstance, (Nat.card_congr e.symm).trans (Nat.card_fin 2),
    isFullObj_iff.mpr ⟨hDobj, fun f hZ ↦ isFullSubcat_def.mp hFull f hZ hDobj⟩⟩
/-- Over a full local subcategory `S` containing a non-locally-indiscrete space, `S.trivialGeom`
is the unique geometric category over `S`. -/
theorem geometricOver_full_iff_eq_trivialGeom_of_exists_not_isLocallyIndiscrete
    (S : Subcat TopCat.{u}) (hFull : S.IsFullSubcat) (hLoc : S.IsLocal)
    (hNotLI : ∃ X : TopCat.{u}, S.obj X ∧ ¬ TopologicalSpace.IsLocallyIndiscrete X)
    (C : Subcat StrongSpaceCat.{u}) : C.IsGeometricOver S ↔ C = S.trivialGeom :=
  S.geometricOver_iff_eq_trivialGeom_of_exists_not_isLocallyIndiscrete hLoc
    (hLoc.exists_isTerminal_of_isFullSubcat hFull) hNotLI C
/-- Over a full local subcategory `S` of locally indiscrete spaces containing a non-indiscrete
space, the geometric categories over `S` are precisely `S.trivialGeom`, `S.booleanGeom hLI`,
`S.booleanTrivialGeom hLI`, and `S.allWBIGeom`. -/
theorem geometricOver_full_iff_of_isLocallyIndiscrete_of_exists_not_indiscrete
    (S : Subcat TopCat.{u}) (hFull : S.IsFullSubcat) (hLoc : S.IsLocal)
    (hLI : ∀ X : TopCat.{u}, S.obj X → TopologicalSpace.IsLocallyIndiscrete X)
    (hNonInd : ∃ X : TopCat.{u}, S.obj X ∧ ¬ IndiscreteTopology X)
    (C : Subcat StrongSpaceCat.{u}) :
    C.IsGeometricOver S ↔ C = S.trivialGeom ∨ C = S.booleanGeom hLI ∨
      C = S.booleanTrivialGeom hLI ∨ C = S.allWBIGeom :=
  S.geometricOver_iff_of_isLocallyIndiscrete_of_exists_full_two hLoc
    (hLoc.exists_isTerminal_of_isFullSubcat hFull) hLI
    (exists_full_discrete_two_of_isFullSubcat hFull hLoc hLI hNonInd) C
/-- Over a full local subcategory `S` of locally indiscrete spaces containing a non-indiscrete
space, `S.trivialGeom`, `S.booleanGeom hLI`, `S.booleanTrivialGeom hLI`, and `S.allWBIGeom` are
four pairwise distinct geometric categories and exhaust all geometric categories over `S`. -/
theorem classification_full_of_isLocallyIndiscrete
    (S : Subcat TopCat.{u}) (hFull : S.IsFullSubcat) (hLoc : S.IsLocal)
    (hLI : ∀ X : TopCat.{u}, S.obj X → TopologicalSpace.IsLocallyIndiscrete X)
    (hNonInd : ∃ X : TopCat.{u}, S.obj X ∧ ¬ IndiscreteTopology X) :
    List.Pairwise (· ≠ ·)
      [S.trivialGeom, S.booleanGeom hLI, S.booleanTrivialGeom hLI, S.allWBIGeom] ∧
    ∀ C : Subcat StrongSpaceCat.{u}, C.IsGeometricOver S ↔
      C = S.trivialGeom ∨ C = S.booleanGeom hLI ∨
        C = S.booleanTrivialGeom hLI ∨ C = S.allWBIGeom :=
  ⟨S.pairwise_ne_geometricOver_four hLoc hLI hNonInd,
    S.geometricOver_full_iff_of_isLocallyIndiscrete_of_exists_not_indiscrete hFull hLoc hLI hNonInd⟩
/-- Over a full local subcategory `S` consisting of indiscrete spaces, the geometric categories
over `S` are precisely `S.trivialGeom`,
`S.booleanGeom (S.isLocallyIndiscrete_of_indiscrete hInd)`, and
`S.booleanTrivialGeom (S.isLocallyIndiscrete_of_indiscrete hInd)`. -/
theorem geometricOver_full_iff_of_indiscreteTopology (S : Subcat TopCat.{u})
    (hFull : S.IsFullSubcat) (hLoc : S.IsLocal)
    (hInd : ∀ X : TopCat.{u}, S.obj X → IndiscreteTopology X)
    (C : Subcat StrongSpaceCat.{u}) :
    C.IsGeometricOver S ↔
      C = S.trivialGeom ∨ C = S.booleanGeom (S.isLocallyIndiscrete_of_indiscrete hInd) ∨
        C = S.booleanTrivialGeom (S.isLocallyIndiscrete_of_indiscrete hInd) :=
  S.geometricOver_iff_of_indiscreteTopology hLoc
    (hLoc.exists_isTerminal_of_isFullSubcat hFull) hInd C
/-- Over a full local subcategory `S` of indiscrete spaces, `S.trivialGeom`,
`S.booleanGeom (S.isLocallyIndiscrete_of_indiscrete hInd)`, and
`S.booleanTrivialGeom (S.isLocallyIndiscrete_of_indiscrete hInd)` are pairwise distinct and exhaust
all geometric categories over `S`. -/
theorem classification_full_of_indiscreteTopology (S : Subcat TopCat.{u})
    (hFull : S.IsFullSubcat) (hLoc : S.IsLocal)
    (hInd : ∀ X : TopCat.{u}, S.obj X → IndiscreteTopology X) :
    List.Pairwise (· ≠ ·) [S.trivialGeom,
      S.booleanGeom (S.isLocallyIndiscrete_of_indiscrete hInd),
      S.booleanTrivialGeom (S.isLocallyIndiscrete_of_indiscrete hInd)] ∧
    ∀ C : Subcat StrongSpaceCat.{u}, C.IsGeometricOver S ↔
      C = S.trivialGeom ∨ C = S.booleanGeom (S.isLocallyIndiscrete_of_indiscrete hInd) ∨
        C = S.booleanTrivialGeom (S.isLocallyIndiscrete_of_indiscrete hInd) :=
  ⟨S.pairwise_ne_geometricOver_three hLoc (S.isLocallyIndiscrete_of_indiscrete hInd),
    S.geometricOver_full_iff_of_indiscreteTopology hFull hLoc hInd⟩

end Subcat

private structure SierpinskiCarrier : Type u where
  val : Bool
private instance instTopologicalSpaceSierpinskiCarrier :
    TopologicalSpace SierpinskiCarrier.{u} where
  IsOpen s := ⟨true⟩ ∈ s → s = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht h := by rw [hs h.1, ht h.2, Set.univ_inter]
  isOpen_sUnion S hS := fun ⟨t, htS, ht⟩ ↦
    Set.eq_univ_of_forall fun x ↦ ⟨t, htS, hS t htS ht ▸ Set.mem_univ x⟩
/-- The universe-polymorphic Sierpiński space in `TopCat.{u}`. -/
def sierpinskiTop : TopCat.{u} := TopCat.of SierpinskiCarrier.{u}
/-- `sierpinskiTop` is not locally indiscrete, as `{⟨true⟩}` is closed but not open. -/
theorem not_isLocallyIndiscrete_sierpinskiTop :
    ¬ TopologicalSpace.IsLocallyIndiscrete sierpinskiTop.{u} := by
  intro hLI; let _ := hLI
  have hOpenFalse : IsOpen ({(⟨false⟩ : SierpinskiCarrier.{u})} : Set sierpinskiTop.{u}) :=
    fun h ↦ by cases h
  have huniv : ({(⟨false⟩ : SierpinskiCarrier.{u})}ᶜ : Set SierpinskiCarrier.{u}) = Set.univ :=
    (TopologicalSpace.IsLocallyIndiscrete.isOpen_of_isClosed hOpenFalse.isClosed_compl)
      (fun h ↦ by cases h)
  exact (congrArg (fun s : Set SierpinskiCarrier.{u} ↦ (⟨false⟩ : SierpinskiCarrier.{u}) ∈ s)
    huniv).mpr (Set.mem_univ _) rfl
/-- Over `(⊤ : Subcat TopCat.{u})`, `(⊤ : Subcat TopCat.{u}).trivialGeom` is the unique geometric
category. -/
theorem isGeometricOver_top_iff (C : Subcat StrongSpaceCat.{u}) :
    C.IsGeometricOver (⊤ : Subcat TopCat.{u}) ↔ C = (⊤ : Subcat TopCat.{u}).trivialGeom :=
  (⊤ : Subcat TopCat.{u}).geometricOver_full_iff_eq_trivialGeom_of_exists_not_isLocallyIndiscrete
    (Subcat.isFullSubcat_def.mpr fun _ _ _ ↦ trivial)
    (Subcat.isLocal_def.mpr ⟨⟨TopCat.of (ULift.{u} Unit), trivial, ⟨ULift.up ()⟩⟩,
      fun _ _ _ ↦ ⟨trivial, trivial⟩⟩)
    ⟨sierpinskiTop.{u}, trivial, not_isLocallyIndiscrete_sierpinskiTop.{u}⟩ C
/-- Set equality stating `(⊤ : Subcat TopCat.{u}).trivialGeom` is the sole geometric category over
`TopCat`. -/
theorem setOf_isGeometricOver_top :
    {C : Subcat StrongSpaceCat.{u} | C.IsGeometricOver (⊤ : Subcat TopCat.{u})} =
      {(⊤ : Subcat TopCat.{u}).trivialGeom} :=
  Set.ext isGeometricOver_top_iff

private inductive SeqInfty : Type u
  | nat (n : ℕ)
  | infty
private instance instTopologicalSpaceSeqInfty : TopologicalSpace SeqInfty.{u} where
  IsOpen s := SeqInfty.infty ∈ s → {n : ℕ | SeqInfty.nat n ∉ s}.Finite
  isOpen_univ _ := Set.Subsingleton.finite fun _ h ↦ False.elim (h trivial)
  isOpen_inter _ _ hs ht h := ((hs h.1).union (ht h.2)).subset fun _ hn ↦
    Classical.not_and_iff_not_or_not.mp hn
  isOpen_sUnion _ hS := fun ⟨t, htS, ht⟩ ↦
    (hS t htS ht).subset fun _ hn hnt ↦ hn ⟨t, htS, hnt⟩
private instance instT2SpaceSeqInfty : T2Space SeqInfty.{u} := by
  have hSing : ∀ m : ℕ, IsOpen ({SeqInfty.nat m} : Set SeqInfty.{u}) :=
    fun _ h ↦ SeqInfty.noConfusion h
  have hCompl : ∀ m : ℕ, IsOpen ({SeqInfty.nat m}ᶜ : Set SeqInfty.{u}) := fun m _ ↦
    (Set.finite_singleton m).subset fun _ hn ↦ SeqInfty.nat.inj (Classical.not_not.mp hn)
  refine ⟨fun x y hxy ↦ ?_⟩
  cases x with
  | nat m => cases y with
    | nat n => exact ⟨{SeqInfty.nat m}, {SeqInfty.nat n}, hSing m, hSing n, rfl, rfl,
        Set.disjoint_singleton.mpr hxy⟩
    | infty => exact ⟨{SeqInfty.nat m}, {SeqInfty.nat m}ᶜ, hSing m, hCompl m, rfl,
        fun h ↦ SeqInfty.noConfusion h, disjoint_compl_right⟩
  | infty => cases y with
    | nat n => exact ⟨{SeqInfty.nat n}ᶜ, {SeqInfty.nat n}, hCompl n, hSing n,
        fun h ↦ SeqInfty.noConfusion h, rfl, disjoint_compl_left⟩
    | infty => exact False.elim (hxy rfl)
/-- The full subcategory of `TopCat.{u}` consisting of Hausdorff (`T2Space`) topological spaces. -/
def hausdorffFullSubcat : Subcat TopCat.{u} := Subcat.full fun X ↦ T2Space X
/-- Object membership in `hausdorffFullSubcat`. -/
@[simp, grind =] theorem hausdorffFullSubcat_obj (X : TopCat.{u}) :
    hausdorffFullSubcat.{u}.obj X ↔ T2Space X := Subcat.full_obj _ X
/-- `hausdorffFullSubcat` is local and has a unique geometric category `trivialGeom`, witnessed by
the one-point compactification of a countable discrete space. -/
theorem isGeometricOver_hausdorffFullSubcat_iff (C : Subcat StrongSpaceCat.{u}) :
    C.IsGeometricOver hausdorffFullSubcat.{u} ↔ C = hausdorffFullSubcat.{u}.trivialGeom := by
  have hLoc : hausdorffFullSubcat.{u}.IsLocal := Subcat.isLocal_def.mpr
    ⟨⟨TopCat.of (ULift.{u} Unit), (hausdorffFullSubcat_obj _).mpr
      (inferInstanceAs (T2Space (ULift.{u} Unit))), ⟨ULift.up ()⟩⟩, fun f hX hf ↦ by
        let _ : T2Space _ := (hausdorffFullSubcat_obj _).mp hX
        exact ⟨(hausdorffFullSubcat_obj _).mpr hf.t2Space,
          (Subcat.full_hom _ f).mpr ⟨hf.t2Space, ‹_›⟩⟩⟩
  let Xinf : TopCat.{u} := TopCat.of SeqInfty.{u}
  have hNotLI : ¬ TopologicalSpace.IsLocallyIndiscrete Xinf := fun hLI ↦ by
    let _ := hLI
    have hCl : IsClosed ({SeqInfty.infty} : Set Xinf) := by
      rw [← compl_compl ({SeqInfty.infty} : Set SeqInfty.{u})]
      exact (show IsOpen ({SeqInfty.infty}ᶜ : Set SeqInfty.{u}) from
        fun h ↦ False.elim (h rfl)).isClosed_compl
    have hOp : IsOpen ({SeqInfty.infty} : Set SeqInfty.{u}) :=
      TopologicalSpace.IsLocallyIndiscrete.isOpen_of_isClosed hCl
    exact Set.infinite_univ ((hOp rfl).subset fun _ _ h ↦ SeqInfty.noConfusion h)
  exact Subcat.geometricOver_full_iff_eq_trivialGeom_of_exists_not_isLocallyIndiscrete _
    (Subcat.isFullSubcat_full _) hLoc
    ⟨Xinf, (hausdorffFullSubcat_obj _).mpr inferInstance, hNotLI⟩ C
/-- The full subcategory of `TopCat.{u}` consisting of locally indiscrete spaces. -/
def locallyIndiscreteFullSubcat : Subcat TopCat.{u} :=
  Subcat.full fun X ↦ TopologicalSpace.IsLocallyIndiscrete X
/-- Object membership in `locallyIndiscreteFullSubcat`. -/
@[simp, grind =] theorem locallyIndiscreteFullSubcat_obj (X : TopCat.{u}) :
    locallyIndiscreteFullSubcat.{u}.obj X ↔ TopologicalSpace.IsLocallyIndiscrete X :=
  Subcat.full_obj _ X

private lemma exists_not_indiscrete_locallyIndiscrete :
    ∃ X : TopCat.{u}, TopologicalSpace.IsLocallyIndiscrete X ∧ ¬ IndiscreteTopology X := by
  refine ⟨TopCat.of (ULift.{u} Bool), inferInstance, fun hInd ↦ ?_⟩
  rcases (@IndiscreteTopology.isOpen_iff (ULift.{u} Bool) _ hInd {ULift.up true}).mp
      (isOpen_discrete _) with h | h
  · exact Set.notMem_empty (ULift.up true) (h ▸ Set.mem_singleton _)
  · exact Bool.noConfusion (ULift.up.inj
      (show ULift.up false ∈ ({ULift.up true} : Set (ULift.{u} Bool)) from h.symm ▸ trivial))
/-- Over `locallyIndiscreteFullSubcat`, there are exactly four distinct geometric categories. -/
theorem isGeometricOver_locallyIndiscreteFullSubcat_iff (C : Subcat StrongSpaceCat.{u}) :
    C.IsGeometricOver locallyIndiscreteFullSubcat.{u} ↔
      C = locallyIndiscreteFullSubcat.{u}.trivialGeom ∨
      C = locallyIndiscreteFullSubcat.{u}.booleanGeom
        (fun X h ↦ (locallyIndiscreteFullSubcat_obj X).mp h) ∨
      C = locallyIndiscreteFullSubcat.{u}.booleanTrivialGeom
        (fun X h ↦ (locallyIndiscreteFullSubcat_obj X).mp h) ∨
      C = locallyIndiscreteFullSubcat.{u}.allWBIGeom := by
  obtain ⟨X₀, hX₀, hNon⟩ := exists_not_indiscrete_locallyIndiscrete.{u}
  exact Subcat.geometricOver_full_iff_of_isLocallyIndiscrete_of_exists_not_indiscrete _
    (Subcat.isFullSubcat_full _)
    (Subcat.isLocal_def.mpr ⟨⟨TopCat.of (ULift.{u} Unit),
      (locallyIndiscreteFullSubcat_obj _).mpr inferInstance, ⟨ULift.up ()⟩⟩, fun f hX hf ↦ by
        let _ := (locallyIndiscreteFullSubcat_obj _).mp hX
        have hY := TopologicalSpace.isLocallyIndiscrete_of_isInducing hf.isInducing
        exact ⟨(locallyIndiscreteFullSubcat_obj _).mpr hY, (Subcat.full_hom _ f).mpr ⟨hY, ‹_›⟩⟩⟩)
    (fun X h ↦ (locallyIndiscreteFullSubcat_obj X).mp h)
    ⟨X₀, (locallyIndiscreteFullSubcat_obj X₀).mpr hX₀, hNon⟩ C
/-- A genuinely *non-full* local subcategory of locally indiscrete spaces whose morphisms have
either finite range or are topological embeddings. -/
def locallyIndiscreteFiniteRangeSubcat : Subcat TopCat.{u} where
  obj X := TopologicalSpace.IsLocallyIndiscrete X
  hom {X Y} f := TopologicalSpace.IsLocallyIndiscrete X ∧ TopologicalSpace.IsLocallyIndiscrete Y ∧
    ((Set.range f.hom).Finite ∨ _root_.Topology.IsEmbedding f.hom)
  src_mem h := h.1; tgt_mem h := h.2.1
  id_mem h := ⟨h, h, Or.inr _root_.Topology.IsEmbedding.id⟩
  comp_mem {_ _ _ f g} hf hg := ⟨hf.1, hg.2.1, by
    rcases hf.2.2 with hfin | hemb
    · left; rw [TopCat.hom_comp, ContinuousMap.coe_comp, Set.range_comp]; exact hfin.image g.hom
    · rcases hg.2.2 with hfin | hemb'
      · left; rw [TopCat.hom_comp, ContinuousMap.coe_comp]
        exact hfin.subset (Set.range_comp_subset_range f.hom g.hom)
      · right; rw [TopCat.hom_comp, ContinuousMap.coe_comp]; exact hemb'.comp hemb⟩
/-- Object membership in `locallyIndiscreteFiniteRangeSubcat`. -/
@[simp, grind =] theorem locallyIndiscreteFiniteRangeSubcat_obj (X : TopCat.{u}) :
    locallyIndiscreteFiniteRangeSubcat.{u}.obj X ↔ TopologicalSpace.IsLocallyIndiscrete X :=
  Iff.rfl
/-- Morphism membership in `locallyIndiscreteFiniteRangeSubcat`. -/
@[simp, grind =] theorem locallyIndiscreteFiniteRangeSubcat_hom {X Y : TopCat.{u}} (f : X ⟶ Y) :
    locallyIndiscreteFiniteRangeSubcat.{u}.hom f ↔
      TopologicalSpace.IsLocallyIndiscrete X ∧ TopologicalSpace.IsLocallyIndiscrete Y ∧
        ((Set.range f.hom).Finite ∨ _root_.Topology.IsEmbedding f.hom) := Iff.rfl
/-- `locallyIndiscreteFiniteRangeSubcat` is NOT a full subcategory of `TopCat`. -/
theorem not_isFullSubcat_locallyIndiscreteFiniteRangeSubcat :
    ¬ locallyIndiscreteFiniteRangeSubcat.{u}.IsFullSubcat := by
  intro hFull; let N : TopCat.{u} := TopCat.of (ULift.{u} ℕ)
  let f : N ⟶ N := TopCat.ofHom ⟨fun x ↦ ULift.up (x.down / 2), continuous_of_discreteTopology⟩
  have hN : locallyIndiscreteFiniteRangeSubcat.{u}.obj N :=
    (locallyIndiscreteFiniteRangeSubcat_obj N).mpr inferInstance
  rcases ((locallyIndiscreteFiniteRangeSubcat_hom f).mp
      (Subcat.isFullSubcat_def.mp hFull f hN hN)).2.2 with hFin | hEmb
  · have hInf : (Set.range f.hom).Infinite := Set.infinite_of_injective_forall_mem
      (fun _ _ h ↦ ULift.up.inj h : Function.Injective fun k : ℕ ↦ (ULift.up k : N))
      fun k ↦ ⟨ULift.up (2 * k), congrArg ULift.up (Nat.mul_div_right k (by decide))⟩
    exact hInf hFin
  · exact Nat.zero_ne_one (ULift.up.inj (hEmb.injective (rfl : f.hom (ULift.up 0) = _)))
/-- Classification of geometric categories over `locallyIndiscreteFiniteRangeSubcat`. -/
theorem isGeometricOver_locallyIndiscreteFiniteRangeSubcat_iff (C : Subcat StrongSpaceCat.{u}) :
    C.IsGeometricOver locallyIndiscreteFiniteRangeSubcat.{u} ↔
      C = locallyIndiscreteFiniteRangeSubcat.{u}.trivialGeom ∨
      C = locallyIndiscreteFiniteRangeSubcat.{u}.booleanGeom
        (fun X h ↦ (locallyIndiscreteFiniteRangeSubcat_obj X).mp h) ∨
      C = locallyIndiscreteFiniteRangeSubcat.{u}.booleanTrivialGeom
        (fun X h ↦ (locallyIndiscreteFiniteRangeSubcat_obj X).mp h) ∨
      C = locallyIndiscreteFiniteRangeSubcat.{u}.allWBIGeom := by
  have hUobj : locallyIndiscreteFiniteRangeSubcat.{u}.obj (TopCat.of (ULift.{u} Unit)) :=
    (locallyIndiscreteFiniteRangeSubcat_obj _).mpr inferInstance
  have hLoc : locallyIndiscreteFiniteRangeSubcat.{u}.IsLocal := Subcat.isLocal_def.mpr
    ⟨⟨TopCat.of (ULift.{u} Unit), hUobj, ⟨ULift.up ()⟩⟩, fun f hX hf ↦ by
      let hX' := (locallyIndiscreteFiniteRangeSubcat_obj _).mp hX
      have hY := TopologicalSpace.isLocallyIndiscrete_of_isInducing hf.isInducing
      exact ⟨(locallyIndiscreteFiniteRangeSubcat_obj _).mpr hY,
        (locallyIndiscreteFiniteRangeSubcat_hom f).mpr ⟨hY, hX', Or.inr hf⟩⟩⟩
  have hTerm : ∃ T : locallyIndiscreteFiniteRangeSubcat.{u}.Obj, Nonempty (Limits.IsTerminal T) :=
    (hLoc.exists_isTerminal_iff_isFullObj_unit).mpr (Subcat.isFullObj_iff.mpr ⟨hUobj, fun f hY ↦
      (locallyIndiscreteFiniteRangeSubcat_hom f).mpr ⟨(locallyIndiscreteFiniteRangeSubcat_obj _).mp
        hY, inferInstance, Or.inl (Set.toFinite (Set.range f.hom))⟩⟩)
  let D : TopCat.{u} := TopCat.of (ULift.{u} Bool)
  let e : Fin 2 ≃ D := finTwoEquiv.trans Equiv.ulift.symm
  have hTwo : ∃ D : TopCat.{u}, DiscreteTopology D ∧ Nat.card D = 2 ∧
      locallyIndiscreteFiniteRangeSubcat.{u}.IsFullObj D :=
    ⟨D, inferInstance, (Nat.card_congr e.symm).trans (Nat.card_fin 2),
      Subcat.isFullObj_iff.mpr ⟨(locallyIndiscreteFiniteRangeSubcat_obj D).mpr inferInstance,
        fun f hY ↦ (locallyIndiscreteFiniteRangeSubcat_hom f).mpr
          ⟨(locallyIndiscreteFiniteRangeSubcat_obj _).mp hY, inferInstance,
            Or.inl (Set.toFinite (Set.range f.hom))⟩⟩⟩
  exact Subcat.geometricOver_iff_of_isLocallyIndiscrete_of_exists_full_two _ hLoc hTerm
    (fun X h ↦ (locallyIndiscreteFiniteRangeSubcat_obj X).mp h) hTwo C
/-- The full subcategory of `TopCat.{u}` consisting of indiscrete spaces. -/
def indiscreteFullSubcat : Subcat TopCat.{u} := Subcat.full fun X ↦ IndiscreteTopology X
/-- Object membership in `indiscreteFullSubcat`. -/
@[simp, grind =] theorem indiscreteFullSubcat_obj (X : TopCat.{u}) :
    indiscreteFullSubcat.{u}.obj X ↔ IndiscreteTopology X := Subcat.full_obj _ X
/-- Over `indiscreteFullSubcat`, there are exactly three distinct geometric categories. -/
theorem isGeometricOver_indiscreteFullSubcat_iff (C : Subcat StrongSpaceCat.{u}) :
    C.IsGeometricOver indiscreteFullSubcat.{u} ↔
      C = indiscreteFullSubcat.{u}.trivialGeom ∨
      C = indiscreteFullSubcat.{u}.booleanGeom
        (indiscreteFullSubcat.{u}.isLocallyIndiscrete_of_indiscrete
          fun X h ↦ (indiscreteFullSubcat_obj X).mp h) ∨
      C = indiscreteFullSubcat.{u}.booleanTrivialGeom
        (indiscreteFullSubcat.{u}.isLocallyIndiscrete_of_indiscrete
          fun X h ↦ (indiscreteFullSubcat_obj X).mp h) := by
  have hUind : IndiscreteTopology (ULift.{u} Unit) :=
    ⟨TopologicalSpace.ext_iff.mpr fun U ↦ by
      rw [isOpen_top_iff]
      refine ⟨fun _ ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ isOpen_empty) (fun e ↦ e ▸ isOpen_univ)⟩
      by_cases hU : U.Nonempty
      · obtain ⟨a, ha⟩ := hU
        exact Or.inr (Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x a ▸ ha)
      · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hU)⟩
  have hLoc : indiscreteFullSubcat.{u}.IsLocal := Subcat.isLocal_def.mpr
    ⟨⟨TopCat.of (ULift.{u} Unit), (indiscreteFullSubcat_obj _).mpr hUind, ⟨ULift.up ()⟩⟩,
      fun {X Y} f hX hf ↦ by
        have hX' : IndiscreteTopology X := (indiscreteFullSubcat_obj X).mp hX
        have hY : IndiscreteTopology Y := ⟨TopologicalSpace.ext_iff.mpr fun U ↦ by
          rw [isOpen_top_iff]
          refine ⟨fun hU ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ isOpen_empty) (fun e ↦ e ▸ isOpen_univ)⟩
          obtain ⟨V, hV, rfl⟩ := hf.isInducing.isOpen_iff.mp hU
          rcases (@IndiscreteTopology.isOpen_iff X _ hX' V).mp hV with rfl | rfl <;> simp⟩
        exact ⟨(indiscreteFullSubcat_obj Y).mpr hY, (Subcat.full_hom _ f).mpr ⟨hY, hX'⟩⟩⟩
  exact indiscreteFullSubcat.{u}.geometricOver_full_iff_of_indiscreteTopology
    (Subcat.isFullSubcat_full _) hLoc (fun X h ↦ (indiscreteFullSubcat_obj X).mp h) C
/-- The subcategory of `TopCat.{u}` of Hausdorff spaces and injective continuous morphisms. -/
def hausdorffInjectiveSubcat : Subcat TopCat.{u} where
  obj X := T2Space X; hom {X Y} f := T2Space X ∧ T2Space Y ∧ Function.Injective f.hom
  src_mem h := h.1; tgt_mem h := h.2.1; id_mem h := ⟨h, h, Function.injective_id⟩
  comp_mem hf hg := ⟨hf.1, hg.2.1, hg.2.2.comp hf.2.2⟩
/-- Object membership in `hausdorffInjectiveSubcat`. -/
@[simp, grind =] theorem hausdorffInjectiveSubcat_obj (X : TopCat.{u}) :
    hausdorffInjectiveSubcat.{u}.obj X ↔ T2Space X := Iff.rfl
/-- Morphism membership in `hausdorffInjectiveSubcat`. -/
@[simp, grind =] theorem hausdorffInjectiveSubcat_hom {X Y : TopCat.{u}} (f : X ⟶ Y) :
    hausdorffInjectiveSubcat.{u}.hom f ↔ T2Space X ∧ T2Space Y ∧ Function.Injective f.hom := Iff.rfl
/-- Over `hausdorffInjectiveSubcat`, there exist infinitely many distinct geometric categories. -/
theorem infinite_isGeometricOver_hausdorffInjectiveSubcat :
    {C : Subcat StrongSpaceCat.{u} | C.IsGeometricOver hausdorffInjectiveSubcat.{u}}.Infinite := by
  refine hausdorffInjectiveSubcat.{u}.infinite_isGeometricOver_of_t2Space_of_injective
    (fun X h ↦ (hausdorffInjectiveSubcat_obj X).mp h)
    (fun f h ↦ ((hausdorffInjectiveSubcat_hom f).mp h).2.2) ?_
  rw [Subcat.not_exists_finite_natCard_le_iff]
  exact fun n ↦ ⟨TopCat.of (ULift.{u} ℕ),
    (hausdorffInjectiveSubcat_obj _).mpr (inferInstanceAs (T2Space (ULift.{u} ℕ))),
    ⟨Fin.valEmbedding.trans ⟨ULift.up, ULift.up_injective⟩⟩⟩

end Papers.arxiv_2405_04625
