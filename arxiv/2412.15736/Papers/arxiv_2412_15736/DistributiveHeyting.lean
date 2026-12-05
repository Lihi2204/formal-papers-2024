module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis Hartonas, "Distribution-Free
   Normal Modal Logics", arXiv:2412.15736 (v1), https://arxiv.org/abs/2412.15736v1, DOI:
   https://doi.org/10.3390/logics3020003. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15736.RelationalSemantics
public import Papers.arxiv_2412_15736.CanonicalNLE
public import Mathlib.Order.CompleteBooleanAlgebra

import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Constructions
import Mathlib.Data.Set.Finite.Basic

/-!
# Distributive and Heyting Frames

Upper bound relations, frame distributivity, complete distributivity of canonical frames of
distributive lattices, Heyting frames, upper-set residuation, automatic validity of the `(K)`
axiom in Heyting frames, and relational soundness and completeness for minimal intuitionistic
modal logic from Chrysafis Hartonas, *Distribution-Free Normal Modal Logics*
(`arXiv:2412.15736v1`).

## Main definitions and results

* `upperBoundDistType`, `PolarityFrame.upperBoundRel`, `PolarityFrame.upperBoundRel₃`,
  `PolarityFrame.upperBoundRelDual`, `PolarityFrame.isSmooth_upperBoundRel_iff`: the upper bound
  relation `R_≤` on a polarity frame and its smoothness characterization.
* `singleSortedOp_upperBoundRel_eq_inf`, `galoisOp_upperBoundRel_eq_inf`,
  `inf_iSup_of_isSmooth_upperBoundRel`, `PolarityFrame.toOrderFrame`: smoothness of `R_≤` yields
  an `Order.Frame` (join-infinite distributivity and complete Heyting algebra structure) on
  `StableSet F`.
* `completeLatticePolarityFrame`, `stableSetCompleteLatticeEquiv`, `frameModalFrame`,
  `exists_smooth_upperBoundRel_not_coframe_law`, `exists_smooth_upperBoundRel_not_completeDistrib`:
  polarity and modal frames of frames, together with a cofinite-topology opens counterexample
  showing smoothness of `R_≤` does not imply `Order.Coframe`, `CompleteDistribLattice`, or
  `CompletelyDistribLattice`.
* `canonicalPolarityFrame_upperBoundRel_isSmooth`, `canonicalDistribCompletelyDistribMinimalAxioms`,
  `canonicalDistribCompletelyDistribLattice`: smoothness of `R_≤` and complete distributivity for
  the canonical polarity frame of any bounded distributive lattice.
* `ModalFrame.IsHeytingFrame`, `ModalFrame.toCompleteHeytingAlgebra`,
  `isHeytingFrame_iff_R111_eq_upperBoundRel`, `heyting_mem_impOp_iff`,
  `ModalModel.heyting_satisfies_imp_iff`, `PolarityFrame.IsUpSet`, `heyting_upset_residuation`,
  `exists_heyting_odotOp_ne_inter`, `canonicalNLEFrame_isHeytingFrame`: characterization of
  Heyting frames, intuitionistic implication clause, upper-set residuation, and canonical Heyting
  frames.
* `heyting_K`, `axIML`, `eval_canonicalNLEFrame_zeta₁`, `soundness_iml_heytingFrames`,
  `completeness_iml_heytingFrames`, `sound_and_complete_iml_heytingFrames`: automatic validity of
  the `(K)` axiom in Heyting frames and soundness/completeness of minimal intuitionistic modal
  logic with respect to Heyting frames.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_15736

universe u

/-! ### Upper bound relation `R_≤` and frame distributivity -/

/-- Distribution type `(1, 1; 1)` of the ternary upper bound relation `R_≤`. -/
abbrev upperBoundDistType : DistType := ⟨2, fun _ => .one, .one⟩

namespace PolarityFrame
section UpperBoundRel
variable (F : PolarityFrame.{u})

/-- Galois stable sets are upward-closed with respect to the frame preorder `le₁`. -/
theorem mem_extent_of_le₁ {A : StableSet F} {x z : F.Z₁}
    (hxz : F.le₁ x z) (hx : x ∈ A.extent) : z ∈ A.extent :=
  F.mem_extent_of_sortLe (s := .one) ((F.sortLe_one x z).mpr hxz) hx

/-- The upper bound relation `R_≤` on `Z₁`: `u R_≤ (x, z)` holds iff `x ⪯ u` and `z ⪯ u`. -/
def upperBoundRel : SortedRel F upperBoundDistType :=
  fun u xz => F.le₁ (xz 0) u ∧ F.le₁ (xz 1) u
theorem upperBoundRel_def :
    F.upperBoundRel = fun u xz => F.le₁ (xz 0) u ∧ F.le₁ (xz 1) u := by
  funext u xz; exact propext Iff.rfl
@[simp] theorem upperBoundRel_iff (u : F.Z₁) (xz : Fin 2 → F.Z₁) :
    F.upperBoundRel u xz ↔ F.le₁ (xz 0) u ∧ F.le₁ (xz 1) u := Iff.rfl

/-- Curried ternary form of the upper bound relation: `u R_≤ x z ↔ x ⪯ u ∧ z ⪯ u`. -/
def upperBoundRel₃ (u x z : F.Z₁) : Prop := F.le₁ x u ∧ F.le₁ z u
theorem upperBoundRel₃_def : F.upperBoundRel₃ = fun u x z => F.le₁ x u ∧ F.le₁ z u := by
  funext u x z; exact propext Iff.rfl
@[simp] theorem upperBoundRel₃_iff (u x z : F.Z₁) :
    F.upperBoundRel₃ u x z ↔ F.le₁ x u ∧ F.le₁ z u := Iff.rfl
theorem upperBoundRel_iff_upperBoundRel₃ (u : F.Z₁) (xz : Fin 2 → F.Z₁) :
    F.upperBoundRel u xz ↔ F.upperBoundRel₃ u (xz 0) (xz 1) := Iff.rfl

/-- Curried Galois dual relation `R'_≤`: `y R'_≤ x z ↔ ∀ u, x ⪯ u ∧ z ⪯ u → u ⊥ y`. -/
def upperBoundRelDual (y : F.ZDual) (x z : F.Z₁) : Prop :=
  ∀ u : F.Z₁, F.le₁ x u ∧ F.le₁ z u → F.upv u y
theorem upperBoundRelDual_def :
    F.upperBoundRelDual = fun y x z => ∀ u : F.Z₁, F.le₁ x u ∧ F.le₁ z u → F.upv u y := by
  funext y x z; exact propext Iff.rfl
@[simp] theorem upperBoundRelDual_iff (y : F.ZDual) (x z : F.Z₁) :
    F.upperBoundRelDual y x z ↔ ∀ u : F.Z₁, F.le₁ x u ∧ F.le₁ z u → F.upv u y := Iff.rfl

/-- The Galois dual of `upperBoundRel` coincides with `upperBoundRelDual`. -/
theorem galoisDualRel_upperBoundRel_iff (y : F.ZDual) (xz : Fin 2 → F.Z₁) :
    galoisDualRel F.upperBoundRel y xz ↔ F.upperBoundRelDual y (xz 0) (xz 1) :=
  (galoisDualRel_iff F.upperBoundRel y xz).trans (F.upperBoundRelDual_iff y (xz 0) (xz 1)).symm

/-- Symmetry of the Galois dual relation `R'_≤` in its two state arguments. -/
theorem upperBoundRelDual_symm (y : F.ZDual) (x z : F.Z₁) :
    F.upperBoundRelDual y x z ↔ F.upperBoundRelDual y z x := by
  simp only [upperBoundRelDual_iff, and_comm]

/-- Smoothness of `R_≤` is equivalent to every section `{z | y R'_≤ x z}` being an extent. -/
theorem isSmooth_upperBoundRel_iff :
    IsSmooth F.upperBoundRel ↔
      ∀ (y : F.ZDual) (x : F.Z₁), Order.IsExtent F.upv {z : F.Z₁ | F.upperBoundRelDual y x z} := by
  rw [isSmooth_iff]
  constructor
  · intro h y x
    have hs := h 1 y (fun _ : Fin 2 => x)
    have heq : relDualSection F.upperBoundRel 1 y (fun _ : Fin 2 => x) =
        {z : F.Z₁ | F.upperBoundRelDual y x z} := Set.ext fun z =>
      (mem_relDualSection_iff F.upperBoundRel 1 y (fun _ : Fin 2 => x) z).trans <|
        (F.galoisDualRel_upperBoundRel_iff y _).trans (by simp)
    rwa [heq] at hs
  · intro h k y u
    have hk : k = 0 ∨ k = 1 := by
      rcases k with ⟨k, _⟩; match k with | 0 => exact .inl rfl | 1 => exact .inr rfl
    rcases hk with rfl | rfl
    · have heq : relDualSection F.upperBoundRel 0 y u =
          {z : F.Z₁ | F.upperBoundRelDual y (u 1) z} := Set.ext fun z =>
        (mem_relDualSection_iff F.upperBoundRel 0 y u z).trans <|
          (F.galoisDualRel_upperBoundRel_iff y _).trans <| by
            have hne : (1 : Fin 2) ≠ 0 := by decide
            simp only [Function.update_self, Function.update_of_ne hne, Set.mem_ofPred_eq]
            exact F.upperBoundRelDual_symm y z (u 1)
      rw [heq]; exact h y (u 1)
    · have heq : relDualSection F.upperBoundRel 1 y u =
          {z : F.Z₁ | F.upperBoundRelDual y (u 0) z} := Set.ext fun z =>
        (mem_relDualSection_iff F.upperBoundRel 1 y u z).trans <|
          (F.galoisDualRel_upperBoundRel_iff y _).trans (by simp)
      rw [heq]; exact h y (u 0)

end UpperBoundRel
end PolarityFrame

/-- The powerset image operator of `R_≤` coincides with intersection on Galois stable sets. -/
theorem imageOp_upperBoundRel_eq_inter (F : PolarityFrame.{u}) (A C : StableSet F) :
    imageOp F.upperBoundRel (fun i : Fin 2 => if i = 0 then A.extent else C.extent) =
      A.extent ∩ C.extent := by
  ext u; rw [mem_imageOp_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨xz, ⟨hx, hz⟩, hmem⟩
    have h0 : xz 0 ∈ A.extent := by simpa using hmem 0
    have h1 : xz 1 ∈ C.extent := by
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simpa [hne] using hmem 1
    exact ⟨F.mem_extent_of_le₁ hx h0, F.mem_extent_of_le₁ hz h1⟩
  · rintro ⟨huA, huC⟩
    refine ⟨fun _ => u, ⟨F.le₁_refl u, F.le₁_refl u⟩, fun k => ?_⟩
    by_cases hk : k = 0 <;> simp [hk, huA, huC]

/-- The single-sorted operator generated by `R_≤` coincides with binary meet `⊓` on stable sets. -/
theorem singleSortedOp_upperBoundRel_eq_inf (F : PolarityFrame.{u}) (A C : StableSet F) :
    singleSortedOp F.upperBoundRel (fun i : Fin 2 => if i = 0 then A else C) = A ⊓ C := by
  rw [singleSortedOp_apply]
  refine (F.ofSortConcept_one _).trans ?_
  apply Concept.ext
  have hext := extent_galoisOp F.upperBoundRel
    (fun k => F.toSortConcept (upperBoundDistType.input k) (if k = 0 then A else C))
  have hfun : (fun k : Fin 2 =>
      (F.toSortConcept (upperBoundDistType.input k) (if k = 0 then A else C)).extent) =
      (fun k : Fin 2 => if k = 0 then A.extent else C.extent) := by
    funext k
    change (F.toSortConcept .one (if k = 0 then A else C)).extent = _
    rw [PolarityFrame.toSortConcept_one]
    by_cases hk : k = 0 <;> simp [hk]
  have himg : imageOp F.upperBoundRel (fun k =>
      (F.toSortConcept (upperBoundDistType.input k) (if k = 0 then A else C)).extent) =
      (A ⊓ C).extent := by
    rw [hfun, imageOp_upperBoundRel_eq_inter, ← Concept.extent_inf]
  exact hext.trans <| by
    change lowerPolar F.upv (upperPolar F.upv _) = (A ⊓ C).extent
    rw [himg]; exact Order.isExtent_iff.mp (A ⊓ C).isExtent_extent

/-- The Galois operator generated by `R_≤` coincides with binary meet `⊓` on stable sets. -/
theorem galoisOp_upperBoundRel_eq_inf (F : PolarityFrame.{u}) (A C : StableSet F) :
    galoisOp F.upperBoundRel (fun i : Fin 2 => if i = 0 then A else C) = A ⊓ C := by
  have h := singleSortedOp_upperBoundRel_eq_inf F A C
  rw [singleSortedOp_apply] at h
  have h' : galoisOp F.upperBoundRel (fun k => F.toSortConcept (upperBoundDistType.input k)
      (if k = 0 then A else C)) = A ⊓ C := (F.ofSortConcept_one _).symm.trans h
  have harg : (fun k : Fin 2 => F.toSortConcept (upperBoundDistType.input k)
      (if k = 0 then A else C)) = (fun k : Fin 2 => if k = 0 then A else C) :=
    funext fun k => F.toSortConcept_one (if k = 0 then A else C)
  rwa [harg] at h'

/-- If `R_≤` is smooth, binary meet distributes over arbitrary indexed joins in `StableSet F`. -/
theorem inf_iSup_of_isSmooth_upperBoundRel {F : PolarityFrame.{u}} (h : IsSmooth F.upperBoundRel)
    {ι : Sort*} (A : StableSet F) (B : ι → StableSet F) :
    A ⊓ (⨆ i, B i) = ⨆ i, (A ⊓ B i) := by
  have hdist := (singleSortedOp_isCompleteNormalOp h).map_iJoin 1
    (fun i : Fin 2 => if i = 0 then A else ⨆ j, B j) B
  have hupd : ∀ X : StableSet F,
      Function.update (fun i : Fin 2 => if i = 0 then A else ⨆ j, B j) 1 X =
        fun i : Fin 2 => if i = 0 then A else X := fun X => by
    funext ⟨i, _⟩; match i with | 0 => simp | 1 => simp
  simpa only [SortSign.iJoin_one, hupd, singleSortedOp_upperBoundRel_eq_inf] using hdist

/-- If `R_≤` is smooth, binary meet distributes over arbitrary set joins in `StableSet F`. -/
theorem inf_sSup_eq_of_isSmooth_upperBoundRel {F : PolarityFrame.{u}} (h : IsSmooth F.upperBoundRel)
    (A : StableSet F) (S : Set (StableSet F)) : A ⊓ sSup S = ⨆ B ∈ S, A ⊓ B := by
  rw [sSup_eq_iSup', inf_iSup_of_isSmooth_upperBoundRel h, iSup_subtype']

/-- If `R_≤` is smooth, `StableSet F` satisfies binary distributivity of meet over join. -/
theorem inf_sup_of_isSmooth_upperBoundRel {F : PolarityFrame.{u}} (h : IsSmooth F.upperBoundRel)
    (A B C : StableSet F) : A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) := by
  simpa [iSup_bool_eq] using
    inf_iSup_of_isSmooth_upperBoundRel h A (fun b : Bool => if b then B else C)

/-- Construct an `Order.Frame` (complete Heyting algebra) structure on `StableSet F` whenever the
upper bound relation `R_≤` is smooth. -/
@[instance_reducible] noncomputable def PolarityFrame.toOrderFrame (F : PolarityFrame.{u})
    (h : IsSmooth F.upperBoundRel) : Order.Frame (StableSet F) :=
  Order.Frame.ofMinimalAxioms ⟨fun A S => (inf_sSup_eq_of_isSmooth_upperBoundRel h A S).le⟩

/-! ### Polarity and modal frames of frames, and counterexample to complete distributivity -/

/-- Polarity frame associated to a complete lattice `H`, with `Z₁ = Z∂ = H` and `I x y ↔ ¬ x ≤ y`.
-/
abbrev completeLatticePolarityFrame (H : Type u) [CompleteLattice H] : PolarityFrame.{u} where
  Z₁ := H
  ZDual := H
  nonempty₁ := ⟨⊥⟩
  nonemptyDual := ⟨⊥⟩
  I x y := ¬ x ≤ y

theorem completeLatticePolarityFrame_upv_iff {H : Type u} [CompleteLattice H] (x y : H) :
    (completeLatticePolarityFrame H).upv x y ↔ x ≤ y := by
  rw [PolarityFrame.upv_iff]; exact not_not

@[simp] theorem completeLatticePolarityFrame_le₁_iff {H : Type u} [CompleteLattice H] (x z : H) :
    (completeLatticePolarityFrame H).le₁ x z ↔ z ≤ x := by
  rw [PolarityFrame.le₁_iff]; simp only [completeLatticePolarityFrame_upv_iff]
  exact ⟨fun h => h x le_rfl, fun h y hxy => le_trans h hxy⟩

@[simp] theorem completeLatticePolarityFrame_leDual_iff {H : Type u} [CompleteLattice H]
    (y v : H) : (completeLatticePolarityFrame H).leDual y v ↔ y ≤ v := by
  rw [PolarityFrame.leDual_iff]; simp only [completeLatticePolarityFrame_upv_iff]
  exact ⟨fun h => h y le_rfl, fun h x hxy => le_trans hxy h⟩

/-- The polarity frame of any complete lattice is separated. -/
theorem completeLatticePolarityFrame_isSeparated (H : Type u) [CompleteLattice H] :
    (completeLatticePolarityFrame H).IsSeparated := by
  rw [PolarityFrame.isSeparated_iff]
  exact ⟨fun x z hxz hzx => le_antisymm ((completeLatticePolarityFrame_le₁_iff z x).mp hzx)
      ((completeLatticePolarityFrame_le₁_iff x z).mp hxz),
    fun y v hyv hvy => le_antisymm ((completeLatticePolarityFrame_leDual_iff y v).mp hyv)
      ((completeLatticePolarityFrame_leDual_iff v y).mp hvy)⟩

/-- The complete lattice of stable sets of `completeLatticePolarityFrame H` is order-isomorphic to
`H`. -/
noncomputable def stableSetCompleteLatticeEquiv (H : Type u) [CompleteLattice H] :
    StableSet (completeLatticePolarityFrame H) ≃o H where
  toFun c := sSup c.extent
  invFun a := (completeLatticePolarityFrame H).open₁ a
  left_inv c := Concept.ext <| Set.ext fun x => by
    change x ∈ ((completeLatticePolarityFrame H).open₁ (sSup c.extent)).extent ↔ x ∈ c.extent
    rw [PolarityFrame.mem_open₁_iff, completeLatticePolarityFrame_upv_iff]
    refine ⟨fun hx => ?_, fun hx => le_sSup hx⟩
    rw [← c.lowerPolar_intent, mem_lowerPolar_iff]
    intro y hy; rw [completeLatticePolarityFrame_upv_iff]
    exact le_trans hx (sSup_le fun z hz =>
      (completeLatticePolarityFrame_upv_iff z y).mp (Concept.rel_extent_intent hz hy))
  right_inv a := le_antisymm
    (sSup_le fun x hx => (completeLatticePolarityFrame_upv_iff x a).mp
      ((PolarityFrame.mem_open₁_iff (completeLatticePolarityFrame H) a x).mp hx))
    (le_sSup ((PolarityFrame.mem_open₁_iff (completeLatticePolarityFrame H) a a).mpr
      ((completeLatticePolarityFrame_upv_iff a a).mpr le_rfl)))
  map_rel_iff' {c₁ c₂} := by
    change sSup c₁.extent ≤ sSup c₂.extent ↔ c₁ ≤ c₂
    refine ⟨fun h => ?_, fun h => sSup_le_sSup (Concept.extent_subset_extent_iff.mpr h)⟩
    rw [← Concept.extent_subset_extent_iff]; intro x hx
    rw [← c₂.lowerPolar_intent, mem_lowerPolar_iff]; intro y hy
    rw [completeLatticePolarityFrame_upv_iff]
    exact le_trans (le_trans (le_sSup hx) h) (sSup_le fun z hz =>
      (completeLatticePolarityFrame_upv_iff z y).mp (Concept.rel_extent_intent hz hy))

@[simp] theorem stableSetCompleteLatticeEquiv_apply {H : Type u} [CompleteLattice H]
    (c : StableSet (completeLatticePolarityFrame H)) :
    stableSetCompleteLatticeEquiv H c = sSup c.extent := by
  simp only [stableSetCompleteLatticeEquiv]; rfl

@[simp] theorem stableSetCompleteLatticeEquiv_symm_apply {H : Type u} [CompleteLattice H]
    (a : H) :
    (stableSetCompleteLatticeEquiv H).symm a = (completeLatticePolarityFrame H).open₁ a := by
  simp only [stableSetCompleteLatticeEquiv]; rfl

/-- For any `Order.Frame H`, the upper bound relation of `completeLatticePolarityFrame H` is
smooth. -/
theorem completeLatticePolarityFrame_upperBoundRel_isSmooth (H : Type u) [Order.Frame H] :
    IsSmooth (completeLatticePolarityFrame H).upperBoundRel := by
  rw [PolarityFrame.isSmooth_upperBoundRel_iff]; intro y x
  have heq : {z : H | (completeLatticePolarityFrame H).upperBoundRelDual y x z} =
      ((completeLatticePolarityFrame H).open₁ (x ⇨ y)).extent := by
    ext z
    rw [Set.mem_ofPred_eq, PolarityFrame.upperBoundRelDual_iff, PolarityFrame.mem_open₁_iff,
      completeLatticePolarityFrame_upv_iff]
    simp only [completeLatticePolarityFrame_le₁_iff, completeLatticePolarityFrame_upv_iff]
    rw [le_himp_iff]
    exact ⟨fun h => h (z ⊓ x) ⟨inf_le_right, inf_le_left⟩,
      fun h u ⟨hux, huz⟩ => le_trans (le_inf huz hux) h⟩
  rw [heq]; exact ((completeLatticePolarityFrame H).open₁ (x ⇨ y)).isExtent_extent

/-- Modal frame canonically associated to any `Order.Frame H`, with identity modalities and
Heyting implication. -/
abbrev frameModalFrame (H : Type u) [Order.Frame H] : ModalFrame.{u} where
  toPolarityFrame := completeLatticePolarityFrame H
  separated := completeLatticePolarityFrame_isSeparated H
  rel
    | .box => fun y u => @LE.le H _ (u 0) y
    | .dia => fun z u => @LE.le H _ z (u 0)
    | .imp => fun y u => @LE.le H _ (@HImp.himp H _ (u 0) (u 1)) y
  smooth := (ModalFrame.ofRels (completeLatticePolarityFrame H)
    (completeLatticePolarityFrame_isSeparated H)
    (fun y v => v ≤ y) (fun z x => z ≤ x) (fun y z v => (z ⇨ v) ≤ y)
    (fun (x : H) => by
      have heq : {v : H | ∀ y : H, v ≤ y → (completeLatticePolarityFrame H).upv x y} =
          ((completeLatticePolarityFrame H).gamma₁ x).intent := by
        ext v; rw [Set.mem_ofPred_eq, PolarityFrame.mem_intent_gamma₁_iff]
        simp only [completeLatticePolarityFrame_upv_iff]
        exact ⟨fun h => h v le_rfl, fun h y hvy => le_trans h hvy⟩
      rw [heq]; exact ((completeLatticePolarityFrame H).gamma₁ x).isIntent_intent)
    (fun (y : H) => by
      have heq : {z : H | ∀ w : H, w ≤ z → (completeLatticePolarityFrame H).upv w y} =
          ((completeLatticePolarityFrame H).open₁ y).extent := by
        ext z; rw [Set.mem_ofPred_eq, PolarityFrame.mem_open₁_iff]
        simp only [completeLatticePolarityFrame_upv_iff]
        exact ⟨fun h => h z le_rfl, fun h w hwz => le_trans hwz h⟩
      rw [heq]; exact ((completeLatticePolarityFrame H).open₁ y).isExtent_extent)
    (fun (x v : H) => by
      have heq : {z : H | ∀ y : H, (z ⇨ v) ≤ y → (completeLatticePolarityFrame H).upv x y} =
          ((completeLatticePolarityFrame H).open₁ (x ⇨ v)).extent := by
        ext z; rw [Set.mem_ofPred_eq, PolarityFrame.mem_open₁_iff]
        simp only [completeLatticePolarityFrame_upv_iff]
        refine ⟨fun h => ?_, fun h y hy => ?_⟩
        · have hx : x ≤ z ⇨ v := h (z ⇨ v) le_rfl
          rw [le_himp_iff, inf_comm] at hx; exact le_himp_iff.mpr hx
        · have hzx : z ⊓ x ≤ v := le_himp_iff.mp h
          rw [inf_comm] at hzx; exact le_trans (le_himp_iff.mpr hzx) hy
      rw [heq]; exact ((completeLatticePolarityFrame H).open₁ (x ⇨ v)).isExtent_extent)
    (fun (x z : H) => by
      have heq : {v : H | ∀ y : H, (z ⇨ v) ≤ y → (completeLatticePolarityFrame H).upv x y} =
          ((completeLatticePolarityFrame H).gamma₁ (x ⊓ z)).intent := by
        ext v; rw [Set.mem_ofPred_eq, PolarityFrame.mem_intent_gamma₁_iff]
        simp only [completeLatticePolarityFrame_upv_iff]
        exact ⟨fun h => le_himp_iff.mp (h (z ⇨ v) le_rfl),
          fun h y hy => le_trans (le_himp_iff.mpr h) hy⟩
      rw [heq]; exact ((completeLatticePolarityFrame H).gamma₁ (x ⊓ z)).isIntent_intent)).smooth

theorem frameModalFrame_TPrime_iff {H : Type u} [Order.Frame H] (x z v : H) :
    (frameModalFrame H).TPrime x z v ↔ x ⊓ z ≤ v := by
  rw [ModalFrame.TPrime_iff]
  simp only [ModalFrame.TImp_iff, completeLatticePolarityFrame_upv_iff]
  change (∀ y : H, (z ⇨ v) ≤ y → x ≤ y) ↔ x ⊓ z ≤ v
  exact ⟨fun h => le_himp_iff.mp (h (z ⇨ v) le_rfl),
    fun h y hy => le_trans (le_himp_iff.mpr h) hy⟩

theorem frameModalFrame_R111_iff {H : Type u} [Order.Frame H] (u z x : H) :
    (frameModalFrame H).R111 u z x ↔ u ≤ z ∧ u ≤ x := by
  rw [ModalFrame.R111_iff]
  simp only [ModalFrame.RPerm_iff, frameModalFrame_TPrime_iff, completeLatticePolarityFrame_upv_iff]
  exact ⟨fun h => ⟨le_trans (h (x ⊓ z) le_rfl) inf_le_right,
      le_trans (h (x ⊓ z) le_rfl) inf_le_left⟩,
    fun ⟨huz, hux⟩ v hv => le_trans (le_inf hux huz) hv⟩

private theorem cofiniteOpens_not_coframe :
    ∃ (U₀ : TopologicalSpace.Opens (CofiniteTopology (ULift.{u} ℕ)))
      (V : ℕ → TopologicalSpace.Opens (CofiniteTopology (ULift.{u} ℕ))),
      ¬ ((⨅ n : ℕ, U₀ ⊔ V n) ≤ U₀ ⊔ (⨅ n : ℕ, V n)) := by
  let pt : ℕ → CofiniteTopology (ULift.{u} ℕ) := fun n => CofiniteTopology.of (ULift.up n)
  have hpt_inj : Function.Injective pt :=
    fun _ _ h => ULift.up.inj (CofiniteTopology.of.injective h)
  have hopen : ∀ n : ℕ, IsOpen ({pt n}ᶜ : Set (CofiniteTopology (ULift.{u} ℕ))) := fun n =>
    CofiniteTopology.isOpen_iff'.mpr <| Or.inr <| by rw [compl_compl]; exact Set.finite_singleton _
  let U₀ : TopologicalSpace.Opens (CofiniteTopology (ULift.{u} ℕ)) := ⟨{pt 0}ᶜ, hopen 0⟩
  let V : ℕ → TopologicalSpace.Opens (CofiniteTopology (ULift.{u} ℕ)) :=
    fun n => ⟨{pt (n + 1)}ᶜ, hopen (n + 1)⟩
  refine ⟨U₀, V, fun hle => ?_⟩
  have hsup_top : ∀ n : ℕ, U₀ ⊔ V n = ⊤ := fun n => by
    apply TopologicalSpace.Opens.ext; ext x
    simp only [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top,
      Set.mem_union, Set.mem_univ, iff_true]
    change x ≠ pt 0 ∨ x ≠ pt (n + 1)
    by_cases hx : x = pt 0
    · right; intro h; exact Nat.zero_ne_add_one n (hpt_inj (hx.symm.trans h))
    · exact Or.inl hx
  have hinf_top : (⨅ n : ℕ, U₀ ⊔ V n) = ⊤ := by simp only [hsup_top, iInf_top]
  have hinf_bot : (⨅ n : ℕ, V n) = ⊥ := by
    let W := ⨅ n : ℕ, V n
    rcases CofiniteTopology.isOpen_iff'.mp W.isOpen with hempty | hfin
    · exact TopologicalSpace.Opens.ext hempty
    · exfalso
      let f : ℕ → CofiniteTopology (ULift.{u} ℕ) := fun n => pt (n + 1)
      have hf_inj : Function.Injective f := fun _ _ h => Nat.succ.inj (hpt_inj h)
      have hsub : Set.range f ⊆ (W : Set (CofiniteTopology (ULift.{u} ℕ)))ᶜ := by
        rintro _ ⟨n, rfl⟩ hmem; exact (iInf_le V n) hmem rfl
      exact (Set.infinite_range_of_injective hf_inj) (hfin.subset hsub)
  rw [hinf_top, hinf_bot, sup_bot_eq] at hle
  exact hle (trivial : pt 0 ∈ (⊤ : TopologicalSpace.Opens (CofiniteTopology (ULift.{u} ℕ)))) rfl

/-- Counterexample showing that smoothness of `R_≤` on a separated modal frame does not imply the
coframe distributivity law `(⨅ n, A ⊔ B n) ≤ A ⊔ (⨅ n, B n)` in `StableSet F`. -/
theorem exists_smooth_upperBoundRel_not_coframe_law :
    ∃ (F : ModalFrame.{u}) (A : StableSet F.toPolarityFrame)
      (B : ℕ → StableSet F.toPolarityFrame),
      IsSmooth F.toPolarityFrame.upperBoundRel ∧
      ¬ ((⨅ n : ℕ, A ⊔ B n) ≤ A ⊔ (⨅ n : ℕ, B n)) := by
  let H := TopologicalSpace.Opens (CofiniteTopology (ULift.{u} ℕ))
  let F : ModalFrame.{u} := frameModalFrame H
  let e : StableSet F.toPolarityFrame ≃o H := stableSetCompleteLatticeEquiv H
  obtain ⟨U₀, V, hnot⟩ := cofiniteOpens_not_coframe.{u}
  refine ⟨F, e.symm U₀, fun n => e.symm (V n),
    completeLatticePolarityFrame_upperBoundRel_isSmooth H, fun hle => hnot ?_⟩
  simpa [e.map_iInf, e.map_sup] using e.monotone hle

private theorem sup_eq_of_le_eq {α : Type u} (c₁ c₂ : CompleteLattice α)
    (hle : c₂.toLE = c₁.toLE) (a b : α) : @Max.max α c₂.toMax a b = @Max.max α c₁.toMax a b := by
  have hle_iff : ∀ x y : α, @LE.le α c₂.toLE x y ↔ @LE.le α c₁.toLE x y := by
    rw [hle]; intro _ _; exact Iff.rfl
  exact @le_antisymm α c₁.toPartialOrder _ _
    ((hle_iff _ _).mp (@sup_le α c₂.toSemilatticeSup a b (@Max.max α c₁.toMax a b)
      ((hle_iff _ _).mpr (@le_sup_left α c₁.toSemilatticeSup a b))
      ((hle_iff _ _).mpr (@le_sup_right α c₁.toSemilatticeSup a b))))
    (@sup_le α c₁.toSemilatticeSup a b _
      ((hle_iff _ _).mp (@le_sup_left α c₂.toSemilatticeSup a b))
      ((hle_iff _ _).mp (@le_sup_right α c₂.toSemilatticeSup a b)))

private theorem sInf_eq_of_le_eq {α : Type u} (c₁ c₂ : CompleteLattice α)
    (hle : c₂.toLE = c₁.toLE) (s : Set α) :
    @InfSet.sInf α c₂.toInfSet s = @InfSet.sInf α c₁.toInfSet s := by
  have hle_iff : ∀ x y : α, @LE.le α c₂.toLE x y ↔ @LE.le α c₁.toLE x y := by
    rw [hle]; intro _ _; exact Iff.rfl
  exact @le_antisymm α c₁.toPartialOrder _ _
    (@le_sInf α c₁.toCompleteSemilatticeInf s _ fun a ha =>
      (hle_iff _ _).mp (@sInf_le α c₂.toCompleteSemilatticeInf s a ha))
    ((hle_iff _ _).mp (@le_sInf α c₂.toCompleteSemilatticeInf s _ fun a ha =>
      (hle_iff _ _).mpr (@sInf_le α c₁.toCompleteSemilatticeInf s a ha)))

private theorem not_coframe_of_not_coframe_law {α : Type u} (c₁ c₂ : CompleteLattice α)
    {A : α} {B : ℕ → α}
    (hNot : ¬ @LE.le α c₁.toLE
      (@iInf α ℕ c₁.toInfSet fun n => @Max.max α c₁.toMax A (B n))
      (@Max.max α c₁.toMax A (@iInf α ℕ c₁.toInfSet B)))
    (hco : @Order.Coframe.MinimalAxioms α c₂) (hle : c₂.toLE = c₁.toLE) : False := by
  have hlaw := hco.iInf_sup_le_sup_sInf A (Set.range B)
  have hle_iff : ∀ x y : α, @LE.le α c₂.toLE x y ↔ @LE.le α c₁.toLE x y := by
    rw [hle]; intro _ _; exact Iff.rfl
  have h1 : @LE.le α c₂.toLE
      (@iInf α ℕ c₁.toInfSet fun n => @Max.max α c₁.toMax A (B n))
      (@iInf α α c₂.toInfSet fun b => @iInf α (b ∈ Set.range B) c₂.toInfSet fun _ =>
        @Max.max α c₂.toMax A b) := by
    refine @le_iInf α α c₂ _ _ fun b =>
      @le_iInf α (b ∈ Set.range B) c₂ _ _ fun hb => ?_
    rcases hb with ⟨n, rfl⟩
    rw [sup_eq_of_le_eq c₁ c₂ hle A (B n), hle_iff]
    exact @iInf_le α ℕ c₁ (fun m => @Max.max α c₁.toMax A (B m)) n
  have h2 : @Max.max α c₂.toMax A (@InfSet.sInf α c₂.toInfSet (Set.range B)) =
      @Max.max α c₁.toMax A (@iInf α ℕ c₁.toInfSet B) := by
    rw [sInf_eq_of_le_eq c₁ c₂ hle (Set.range B), @sInf_range α ℕ c₁.toInfSet]
    exact sup_eq_of_le_eq c₁ c₂ hle A (@iInf α ℕ c₁.toInfSet B)
  exact hNot (h2 ▸ (hle_iff _ _).mp (@le_trans α c₂.toPreorder _ _ _ h1 hlaw))

/-- Counterexample showing that a separated modal frame with smooth `R_≤` need not admit a
`Coframe`, `CompleteDistribLattice`, or `CompletelyDistribLattice` structure compatible with the
canonical concept order on `StableSet F`. -/
theorem exists_smooth_upperBoundRel_not_completeDistrib :
    ∃ F : ModalFrame.{u},
      IsSmooth F.toPolarityFrame.upperBoundRel ∧
      IsEmpty (Order.Coframe.MinimalAxioms (StableSet F.toPolarityFrame)) ∧
      IsEmpty (CompleteDistribLattice.MinimalAxioms (StableSet F.toPolarityFrame)) ∧
      IsEmpty (CompletelyDistribLattice.MinimalAxioms (StableSet F.toPolarityFrame)) ∧
      (∀ inst : CompleteDistribLattice (StableSet F.toPolarityFrame),
        inst.toLE = (inferInstance : LE (StableSet F.toPolarityFrame)) → False) ∧
      (∀ inst : CompletelyDistribLattice (StableSet F.toPolarityFrame),
        inst.toLE = (inferInstance : LE (StableSet F.toPolarityFrame)) → False) := by
  obtain ⟨F, A, B, hSmooth, hNot⟩ := exists_smooth_upperBoundRel_not_coframe_law.{u}
  have hNoCoframe : IsEmpty (Order.Coframe.MinimalAxioms (StableSet F.toPolarityFrame)) :=
    ⟨fun h => by
      have hlaw := h.iInf_sup_le_sup_sInf A (Set.range B)
      rw [iInf_range, sInf_range] at hlaw; exact hNot hlaw⟩
  have hNoCD : IsEmpty (CompleteDistribLattice.MinimalAxioms (StableSet F.toPolarityFrame)) :=
    ⟨fun h => hNoCoframe.false h.toCoframe⟩
  have hNoCCD : IsEmpty (CompletelyDistribLattice.MinimalAxioms (StableSet F.toPolarityFrame)) :=
    ⟨fun h => hNoCD.false h.toCompleteDistribLattice⟩
  refine ⟨F, hSmooth, hNoCoframe, hNoCD, hNoCCD, ?_, ?_⟩
  · intro inst hle
    exact not_coframe_of_not_coframe_law inferInstance inst.toCompleteLattice hNot
      (@Order.Coframe.MinimalAxioms.of _ inst.toCoframe) hle
  · intro inst hle
    exact not_coframe_of_not_coframe_law inferInstance inst.toCompleteLattice hNot
      (@CompleteDistribLattice.MinimalAxioms.toCoframe _ inst.toCompleteLattice
        (@CompletelyDistribLattice.MinimalAxioms.toCompleteDistribLattice _ inst.toCompleteLattice
          (@CompletelyDistribLattice.MinimalAxioms.of _ inst))) hle

/-! ### Canonical frame of a bounded distributive lattice -/

/-- The upper bound relation of the canonical polarity frame of any bounded distributive lattice is
smooth (choice-free). -/
theorem canonicalPolarityFrame_upperBoundRel_isSmooth (L : Type u)
    [DistribLattice L] [BoundedOrder L] :
    IsSmooth (canonicalPolarityFrame L).upperBoundRel := by
  rw [PolarityFrame.isSmooth_upperBoundRel_iff]; intro y x
  let I₀ : Order.Ideal L := Order.IsIdeal.toIdeal (I := {c : L | ∃ a ∈ x, a ⊓ c ∈ y})
    { IsLowerSet := fun _ _ hle ⟨a, hax, hac⟩ => ⟨a, hax, y.lower (inf_le_inf_left a hle) hac⟩
      Nonempty := ⟨⊥, ⊤, Order.PFilter.top_mem, by simp⟩
      Directed := fun c₁ ⟨a₁, ha₁, h₁⟩ c₂ ⟨a₂, ha₂, h₂⟩ => by
        refine ⟨c₁ ⊔ c₂, ⟨a₁ ⊓ a₂, Order.PFilter.inf_mem ha₁ ha₂, ?_⟩, le_sup_left, le_sup_right⟩
        rw [inf_sup_left]
        exact Order.Ideal.sup_mem (y.lower (inf_le_inf_right c₁ inf_le_left) h₁)
          (y.lower (inf_le_inf_right c₂ inf_le_right) h₂) }
  have heq : {z : Order.PFilter L | (canonicalPolarityFrame L).upperBoundRelDual y x z} =
      ((canonicalPolarityFrame L).open₁ I₀).extent := by
    ext z
    rw [Set.mem_ofPred_eq, PolarityFrame.upperBoundRelDual_iff, PolarityFrame.mem_open₁_iff,
      canonicalPolarityFrame_upv_iff]
    constructor
    · intro h
      let u₀ : Order.PFilter L := Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
        (F := {w : L | ∃ a ∈ x, ∃ c ∈ z, a ⊓ c ≤ w})
        ⟨⊤, ⊤, Order.PFilter.top_mem, ⊤, Order.PFilter.top_mem, le_top⟩
        (fun w₁ ⟨a₁, ha₁, c₁, hc₁, h₁⟩ w₂ ⟨a₂, ha₂, c₂, hc₂, h₂⟩ =>
          ⟨w₁ ⊓ w₂, ⟨a₁ ⊓ a₂, Order.PFilter.inf_mem ha₁ ha₂,
            c₁ ⊓ c₂, Order.PFilter.inf_mem hc₁ hc₂,
            le_inf (le_trans (inf_le_inf inf_le_left inf_le_left) h₁)
              (le_trans (inf_le_inf inf_le_right inf_le_right) h₂)⟩,
            inf_le_left, inf_le_right⟩)
        (fun hle ⟨a, hax, c, hcz, hac⟩ => ⟨a, hax, c, hcz, le_trans hac hle⟩)
      have hxu : (canonicalPolarityFrame L).le₁ x u₀ :=
        (canonicalPolarityFrame_le₁_iff L x u₀).mpr fun a ha =>
          ⟨a, ha, ⊤, Order.PFilter.top_mem, by simp⟩
      have hzu : (canonicalPolarityFrame L).le₁ z u₀ :=
        (canonicalPolarityFrame_le₁_iff L z u₀).mpr fun c hc =>
          ⟨⊤, Order.PFilter.top_mem, c, hc, by simp⟩
      obtain ⟨w, ⟨a, hax, c, hcz, hacw⟩, hwy⟩ :=
        (canonicalPolarityFrame_upv_iff L u₀ y).mp (h u₀ ⟨hxu, hzu⟩)
      exact ⟨c, hcz, a, hax, y.lower hacw hwy⟩
    · rintro ⟨c, hcz, a, hax, hacy⟩ u ⟨hxu, hzu⟩
      exact (canonicalPolarityFrame_upv_iff L u y).mpr
        ⟨a ⊓ c, Order.PFilter.inf_mem ((canonicalPolarityFrame_le₁_iff L x u).mp hxu hax)
          ((canonicalPolarityFrame_le₁_iff L z u).mp hzu hcz), hacy⟩
  rw [heq]; exact ((canonicalPolarityFrame L).open₁ I₀).isExtent_extent

/-- For a prime filter `P` in a bounded distributive lattice, `P ∈ A.extent` iff its complementary
prime ideal `Pᶜ` does not belong to `A.intent`. -/
theorem mem_extent_iff_primePair_notMem_intent {L : Type u} [DistribLattice L] [BoundedOrder L]
    {P : Order.PFilter L} (hP : P.IsPrime) (A : StableSet (canonicalPolarityFrame L)) :
    P ∈ A.extent ↔ hP.toPrimePair.I ∉ A.intent := by
  constructor
  · intro hPA hIA
    obtain ⟨a, haP, haI⟩ :=
      (canonicalPolarityFrame_upv_iff L P hP.toPrimePair.I).mp (Concept.rel_extent_intent hPA hIA)
    exact Set.disjoint_left.mp hP.toPrimePair.disjoint haI haP
  · intro hnotI; by_contra hnotP
    rw [← A.lowerPolar_intent, mem_lowerPolar_iff] at hnotP; push Not at hnotP
    obtain ⟨y, hyA, hnotupv⟩ := hnotP
    have hdisj : Disjoint (P : Set L) (y : Set L) := by simpa [PolarityFrame.upv_iff] using hnotupv
    have hle : y ≤ hP.toPrimePair.I := fun a ha => by
      change a ∈ (hP.toPrimePair.I : Set L)
      rw [← hP.toPrimePair.compl_F_eq_I]; exact Set.disjoint_right.mp hdisj ha
    have hleDual : (canonicalPolarityFrame L).leDual y hP.toPrimePair.I :=
      (canonicalPolarityFrame_leDual_iff L y hP.toPrimePair.I).mpr hle
    have hmem : hP.toPrimePair.I ∈ A.swap.extent :=
      (canonicalPolarityFrame L).mem_extent_of_sortLe (s := .dual)
        (((canonicalPolarityFrame L).sortLe_dual y hP.toPrimePair.I).mpr hleDual)
        (by rwa [Concept.extent_swap])
    rw [Concept.extent_swap] at hmem; exact hnotI hmem

/-- Prime filters behave as complete join-primes in the canonical frame of a bounded distributive
lattice. -/
theorem mem_extent_iSup_iff_of_isPrime {L : Type u} [DistribLattice L] [BoundedOrder L]
    {ι : Sort*} {P : Order.PFilter L} (hP : P.IsPrime)
    (B : ι → StableSet (canonicalPolarityFrame L)) :
    P ∈ (⨆ i, B i).extent ↔ ∃ i, P ∈ (B i).extent := by
  rw [mem_extent_iff_primePair_notMem_intent hP, Concept.intent_iSup, Set.mem_iInter]
  push Not; exact exists_congr fun i => (mem_extent_iff_primePair_notMem_intent hP (B i)).symm

/-- Minimal axioms for complete distributivity of the canonical frame's stable-set lattice for any
bounded distributive lattice `L`. -/
theorem canonicalDistribCompletelyDistribMinimalAxioms (L : Type u)
    [DistribLattice L] [BoundedOrder L] :
    CompletelyDistribLattice.MinimalAxioms (StableSet (canonicalPolarityFrame L)) where
  iInf_iSup_eq {ι} {κ} f := by
    let lhs : StableSet (canonicalPolarityFrame L) := ⨅ a, ⨆ b, f a b
    let rhs : StableSet (canonicalPolarityFrame L) := ⨆ g : ∀ a, κ a, ⨅ a, f a (g a)
    refine le_antisymm ?_ le_iInf_iSup
    change lhs ≤ rhs
    rw [← Concept.extent_subset_extent_iff]; intro x hx
    rw [← rhs.lowerPolar_intent, mem_lowerPolar_iff]
    intro y hy; by_contra hnot
    have hdisj : Disjoint (x : Set L) (y : Set L) := by simpa [PolarityFrame.upv_iff] using hnot
    obtain ⟨P, hP, hxP, hPy⟩ := exists_prime_pfilter_disjoint x y hdisj
    have hPx : P ∈ lhs.extent :=
      (canonicalPolarityFrame L).mem_extent_of_le₁
        ((canonicalPolarityFrame_le₁_iff L x P).mpr hxP) hx
    have hex : ∀ a : ι, ∃ b : κ a, P ∈ (f a b).extent := fun a =>
      (mem_extent_iSup_iff_of_isPrime hP (f a)).mp
        (Concept.extent_subset_extent_iff.mpr (iInf_le (fun a => ⨆ b, f a b) a) hPx)
    choose g hg using hex
    have hPg : (canonicalPolarityFrame L).gamma₁ P ≤ ⨅ a, f a (g a) :=
      le_iInf fun a => ((canonicalPolarityFrame L).gamma₁_le_iff P (f a (g a))).mpr (hg a)
    have hPsup : P ∈ rhs.extent :=
      ((canonicalPolarityFrame L).gamma₁_le_iff P rhs).mp
        (le_trans hPg (le_iSup (fun g' : ∀ a, κ a => ⨅ a, f a (g' a)) g))
    have hupv : (canonicalPolarityFrame L).upv P y := Concept.rel_extent_intent hPsup hy
    exact ((PolarityFrame.upv_iff (canonicalPolarityFrame L) P y).mp hupv) hPy

/-- The complete lattice of stable sets of the canonical polarity frame of a bounded distributive
lattice is completely distributive. -/
@[instance_reducible] noncomputable def canonicalDistribCompletelyDistribLattice (L : Type u)
    [DistribLattice L] [BoundedOrder L] :
    CompletelyDistribLattice (StableSet (canonicalPolarityFrame L)) :=
  CompletelyDistribLattice.ofMinimalAxioms (canonicalDistribCompletelyDistribMinimalAxioms L)

/-! ### Heyting frames, upper sets, and canonical Heyting frames -/

namespace ModalFrame
section HeytingBasics
variable (F : ModalFrame.{u})

/-- A modal frame `F` is a Heyting frame if its full complex algebra satisfies the Heyting
axioms. -/
def IsHeytingFrame : Prop :=
  @SatisfiesHeyting (StableSet F.toPolarityFrame) _ _
    F.toImplicativeModalLattice.toImplicativeLattice

theorem isHeytingFrame_iff :
    F.IsHeytingFrame ↔
      (∀ A C : StableSet F.toPolarityFrame, A ⊓ F.impOp A C ≤ C) ∧
        (∀ A C : StableSet F.toPolarityFrame, C ≤ F.impOp A (A ⊓ C)) := by
  let _ := F.toImplicativeModalLattice
  simp only [IsHeytingFrame, satisfiesHeyting_iff, F.impOp_apply]

/-- A modal frame is a Heyting frame iff its complex implication is right adjoint to meet. -/
theorem isHeytingFrame_iff_adj :
    F.IsHeytingFrame ↔
      ∀ A C H : StableSet F.toPolarityFrame, A ⊓ H ≤ C ↔ H ≤ F.impOp A C := by
  let _ := F.toImplicativeModalLattice
  have hadj := @satisfiesHeyting_iff_adj (StableSet F.toPolarityFrame) _ _
    F.toImplicativeModalLattice.toImplicativeLattice
  simpa only [IsHeytingFrame, F.impOp_apply] using hadj

/-- A modal frame is a Heyting frame iff its residuated product `⊘` coincides with `⊓`. -/
theorem isHeytingFrame_iff_overtOp_eq_inf :
    F.IsHeytingFrame ↔ ∀ A H : StableSet F.toPolarityFrame, F.overtOp A H = A ⊓ H := by
  rw [isHeytingFrame_iff_adj]
  constructor
  · intro h A H
    exact le_antisymm
      ((F.overtOp_le_iff_le_impOp A H (A ⊓ H)).mpr ((h A (A ⊓ H) H).mp le_rfl))
      ((h A (F.overtOp A H) H).mpr ((F.overtOp_le_iff_le_impOp A H (F.overtOp A H)).mp le_rfl))
  · intro h A C H; rw [← h A H, F.overtOp_le_iff_le_impOp]

/-- Complete Heyting algebra (`Order.Frame`) structure on `StableSet F` for a Heyting frame `F`,
whose Heyting implication is `F.impOp`. -/
@[expose, instance_reducible] def toCompleteHeytingAlgebra (h : F.IsHeytingFrame) :
    Order.Frame (StableSet F.toPolarityFrame) where
  __ := (inferInstance : CompleteLattice (StableSet F.toPolarityFrame))
  __ := @ImplicativeLattice.toHeytingAlgebra (StableSet F.toPolarityFrame) _ _
    F.toImplicativeModalLattice.toImplicativeLattice ((isHeytingFrame_iff F).mp h |> fun ⟨h1, h2⟩ =>
      (@satisfiesHeyting_iff (StableSet F.toPolarityFrame) _ _
        F.toImplicativeModalLattice.toImplicativeLattice).mpr
        ⟨fun A C => by simpa only [F.impOp_apply] using h1 A C,
         fun A C => by simpa only [F.impOp_apply] using h2 A C⟩)

theorem toCompleteHeytingAlgebra_himp (h : F.IsHeytingFrame)
    (A C : StableSet F.toPolarityFrame) :
    @HImp.himp _ (F.toCompleteHeytingAlgebra h).toHImp A C = F.impOp A C := by
  rw [F.impOp_apply]; rfl

/-- A modal frame is a Heyting frame iff it validates the syntactic Heyting axiom set. -/
theorem isHeytingFrame_iff_valid_axHeyting :
    F.IsHeytingFrame ↔ ∀ s ∈ axHeyting, ValidSequentInModalFrame F s.1 s.2 := by
  have hiff := @valid_axHeyting_iff (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice
  rw [F.toImplicativeModalLattice_toNLE] at hiff
  refine (show F.IsHeytingFrame ↔ @SatisfiesHeyting (StableSet F.toPolarityFrame) _ _
    F.toImplicativeModalLattice.toImplicativeLattice from Iff.rfl).trans (hiff.symm.trans ?_)
  exact forall₂_congr fun s _ => (validSequentInModalFrame_iff_validSequentInAlg F s.1 s.2).symm

end HeytingBasics
end ModalFrame

/-- Characterization of Heyting frames: the full complex algebra of a modal frame is a complete
Heyting algebra iff `R^{111}` coincides with the upper bound relation `R_≤`. -/
theorem isHeytingFrame_iff_R111_eq_upperBoundRel (F : ModalFrame.{u}) :
    F.IsHeytingFrame ↔ ∀ u z x : F.Z₁, F.R111 u z x ↔ (F.le₁ z u ∧ F.le₁ x u) := by
  rw [ModalFrame.isHeytingFrame_iff_overtOp_eq_inf]
  constructor
  · intro h u z x
    have hodot : F.odotOp (F.gamma₁ z).extent (F.gamma₁ x).extent = {w | F.R111 w z x} := by
      ext w; rw [ModalFrame.mem_odotOp_iff, Set.mem_ofPred_eq]
      refine ⟨?_, fun hR => ⟨z, F.mem_self_gamma₁ z, x, F.mem_self_gamma₁ x, hR⟩⟩
      rintro ⟨z', hz', x', hx', hR⟩; rw [PolarityFrame.mem_gamma₁_iff] at hz' hx'
      exact F.R111_anti_second_third hz' hx' hR
    have hext : (F.overtOp (F.gamma₁ z) (F.gamma₁ x)).extent = {w | F.R111 w z x} := by
      rw [ModalFrame.overtOp_apply, hodot]
      exact Concept.extent_ofObjects_of_isExtent (F.isExtent_R111 z x)
    have hinf := congrArg Concept.extent (h (F.gamma₁ z) (F.gamma₁ x))
    rw [hext, Concept.extent_inf] at hinf
    simpa [Set.mem_inter_iff, PolarityFrame.mem_gamma₁_iff] using Set.ext_iff.mp hinf u
  · intro h A H
    have hodot : F.odotOp A.extent H.extent = A.extent ∩ H.extent := by
      ext u; rw [ModalFrame.mem_odotOp_iff, Set.mem_inter_iff]
      refine ⟨?_, fun ⟨huA, huH⟩ => ⟨u, huA, u, huH, (h u u u).mpr ⟨F.le₁_refl u, F.le₁_refl u⟩⟩⟩
      rintro ⟨z, hz, x, hx, hR⟩; obtain ⟨hzu, hxu⟩ := (h u z x).mp hR
      exact ⟨F.toPolarityFrame.mem_extent_of_le₁ hzu hz, F.toPolarityFrame.mem_extent_of_le₁ hxu hx⟩
    rw [ModalFrame.overtOp_apply, hodot, ← Concept.extent_inf, Concept.ofObjects_extent]

/-- Equivalent form of the Heyting frame characterization using `upperBoundRel₃`. -/
theorem isHeytingFrame_iff_R111_eq_upperBoundRel₃ (F : ModalFrame.{u}) :
    F.IsHeytingFrame ↔ ∀ u z x : F.Z₁, F.R111 u z x ↔ F.toPolarityFrame.upperBoundRel₃ u z x :=
  isHeytingFrame_iff_R111_eq_upperBoundRel F

/-- Intuitionistic Kripke clause for complex implication in a Heyting frame:
`x ∈ A ⇒ C ↔ ∀ z, x ⪯ z → z ∈ A → z ∈ C`. -/
theorem heyting_mem_impOp_iff {F : ModalFrame.{u}} (hH : F.IsHeytingFrame)
    (A C : StableSet F.toPolarityFrame) (x : F.Z₁) :
    x ∈ (F.impOp A C).extent ↔ ∀ z : F.Z₁, F.le₁ x z → z ∈ A.extent → z ∈ C.extent := by
  have hR := (isHeytingFrame_iff_R111_eq_upperBoundRel F).mp hH
  rw [ModalFrame.mem_impOp_iff_R111]
  refine ⟨fun h z hxz hzA => h z hzA z ((hR z z x).mpr ⟨F.le₁_refl z, hxz⟩),
    fun h u huA z hRuzx => ?_⟩
  obtain ⟨huz, hxz⟩ := (hR z u x).mp hRuzx
  exact h z hxz (F.toPolarityFrame.mem_extent_of_le₁ huz huA)

/-- Intuitionistic Kripke satisfaction clause for implication in a relational model on a Heyting
frame. -/
theorem ModalModel.heyting_satisfies_imp_iff {F : ModalFrame.{u}} (hH : F.IsHeytingFrame)
    (M : ModalModel F) (x : F.Z₁) (φ ψ : ModalFormula) :
    M.satisfies x (ModalFormula.imp φ ψ) ↔
      ∀ z : F.Z₁, F.le₁ x z → M.satisfies z φ → M.satisfies z ψ := by
  simp only [ModalModel.satisfies_iff, ModalModel.interp_imp, heyting_mem_impOp_iff hH]

/-- In any Heyting modal frame, the upper bound relation `R_≤` is automatically smooth. -/
theorem ModalFrame.IsHeytingFrame.isSmooth_upperBoundRel {F : ModalFrame.{u}}
    (hH : F.IsHeytingFrame) : IsSmooth F.toPolarityFrame.upperBoundRel := by
  have hR := (isHeytingFrame_iff_R111_eq_upperBoundRel F).mp hH
  rw [PolarityFrame.isSmooth_upperBoundRel_iff]; intro y x
  have heq : {z : F.Z₁ | F.toPolarityFrame.upperBoundRelDual y x z} =
      {z : F.Z₁ | F.TPrime z x y} := by
    ext z; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, PolarityFrame.upperBoundRelDual_iff]
    have h1 : (∀ u : F.Z₁, F.le₁ x u ∧ F.le₁ z u → F.upv u y) ↔
        y ∈ upperPolar F.upv {u : F.Z₁ | F.R111 u x z} := by
      rw [mem_upperPolar_iff]
      exact forall_congr' fun u => imp_congr (hR u x z).symm Iff.rfl
    have h2 : {u : F.Z₁ | F.R111 u x z} = lowerPolar F.upv {v : F.ZDual | F.TPrime z x v} := by
      ext u
      simp only [Set.mem_ofPred_eq, ModalFrame.R111_iff, ModalFrame.RPerm_iff, mem_lowerPolar_iff]
    rw [h1, h2, Order.isIntent_iff.mp (F.isIntent_TPrime_third z x)]; rfl
  rw [heq]; exact F.isExtent_TPrime_first x y

/-- For any `Order.Frame H`, `frameModalFrame H` is a Heyting modal frame. -/
theorem frameModalFrame_isHeytingFrame (H : Type u) [Order.Frame H] :
    (frameModalFrame H).IsHeytingFrame := by
  rw [isHeytingFrame_iff_R111_eq_upperBoundRel]; intro u z x
  rw [frameModalFrame_R111_iff]
  simp [completeLatticePolarityFrame_le₁_iff]

/-- Even a separated Heyting modal frame (hence with smooth `R_≤`) need not have a
`CompleteDistribLattice` or `CompletelyDistribLattice` of stable sets. -/
theorem exists_heytingFrame_not_completeDistrib :
    ∃ F : ModalFrame.{u},
      F.IsHeytingFrame ∧ IsSmooth F.toPolarityFrame.upperBoundRel ∧
      IsEmpty (Order.Coframe.MinimalAxioms (StableSet F.toPolarityFrame)) ∧
      IsEmpty (CompleteDistribLattice.MinimalAxioms (StableSet F.toPolarityFrame)) ∧
      IsEmpty (CompletelyDistribLattice.MinimalAxioms (StableSet F.toPolarityFrame)) := by
  let H := TopologicalSpace.Opens (CofiniteTopology (ULift.{u} ℕ))
  let F : ModalFrame.{u} := frameModalFrame H
  let e : StableSet F.toPolarityFrame ≃o H := stableSetCompleteLatticeEquiv H
  obtain ⟨U₀, V, hnot⟩ := cofiniteOpens_not_coframe.{u}
  have hNotLaw : ¬ ((⨅ n : ℕ, e.symm U₀ ⊔ e.symm (V n)) ≤
      e.symm U₀ ⊔ (⨅ n : ℕ, e.symm (V n))) := fun hle =>
    hnot (by simpa [e.map_iInf, e.map_sup] using e.monotone hle)
  have hNoCoframe : IsEmpty (Order.Coframe.MinimalAxioms (StableSet F.toPolarityFrame)) :=
    ⟨fun h => hNotLaw (by
      have hlaw := h.iInf_sup_le_sup_sInf (e.symm U₀) (Set.range fun n => e.symm (V n))
      rwa [iInf_range, sInf_range] at hlaw)⟩
  have hNoCD : IsEmpty (CompleteDistribLattice.MinimalAxioms (StableSet F.toPolarityFrame)) :=
    ⟨fun h => hNoCoframe.false h.toCoframe⟩
  have hNoCCD : IsEmpty (CompletelyDistribLattice.MinimalAxioms (StableSet F.toPolarityFrame)) :=
    ⟨fun h => hNoCD.false h.toCompleteDistribLattice⟩
  exact ⟨F, frameModalFrame_isHeytingFrame H,
    completeLatticePolarityFrame_upperBoundRel_isSmooth H, hNoCoframe, hNoCD, hNoCCD⟩

/-! ### Upper closed sets and restriction of powerset residuation in Heyting frames -/

/-- A subset `U ⊆ Z₁` is an upper set (increasing) with respect to the frame preorder `le₁`. -/
def PolarityFrame.IsUpSet (F : PolarityFrame.{u}) (U : Set F.Z₁) : Prop :=
  ∀ ⦃u w : F.Z₁⦄, F.le₁ u w → u ∈ U → w ∈ U
theorem PolarityFrame.isUpSet_def (F : PolarityFrame.{u}) :
    F.IsUpSet = fun U => ∀ ⦃u w : F.Z₁⦄, F.le₁ u w → u ∈ U → w ∈ U := by
  funext U; exact propext Iff.rfl
theorem PolarityFrame.isUpSet_iff (F : PolarityFrame.{u}) (U : Set F.Z₁) :
    F.IsUpSet U ↔ ∀ ⦃u w : F.Z₁⦄, F.le₁ u w → u ∈ U → w ∈ U := Iff.rfl

/-- Every Galois stable set has an upward-closed extent. -/
theorem PolarityFrame.isUpSet_extent (F : PolarityFrame.{u}) (A : StableSet F) :
    F.IsUpSet A.extent := fun _ _ huw hu => F.mem_extent_of_le₁ huw hu

/-- In a Heyting frame, `⊙` coincides with intersection on upper closed subsets of `Z₁`. -/
theorem heyting_odotOp_eq_inter_of_isUpSet {F : ModalFrame.{u}} (hH : F.IsHeytingFrame)
    {U W : Set F.Z₁} (hU : F.toPolarityFrame.IsUpSet U) (hW : F.toPolarityFrame.IsUpSet W) :
    F.odotOp U W = U ∩ W := by
  have hR := (isHeytingFrame_iff_R111_eq_upperBoundRel F).mp hH
  ext u; rw [ModalFrame.mem_odotOp_iff, Set.mem_inter_iff]
  refine ⟨?_, fun ⟨huU, huW⟩ => ⟨u, huU, u, huW, (hR u u u).mpr ⟨F.le₁_refl u, F.le₁_refl u⟩⟩⟩
  rintro ⟨x, hx, z, hz, hRxz⟩; obtain ⟨hxu, hzu⟩ := (hR u x z).mp hRxz
  exact ⟨hU hxu hx, hW hzu hz⟩

/-- In a Heyting frame, `⊙` coincides with intersection on Galois stable sets. -/
theorem heyting_odotOp_eq_inter_stable {F : ModalFrame.{u}} (hH : F.IsHeytingFrame)
    (A C : StableSet F.toPolarityFrame) : F.odotOp A.extent C.extent = A.extent ∩ C.extent :=
  heyting_odotOp_eq_inter_of_isUpSet hH
    (F.toPolarityFrame.isUpSet_extent A) (F.toPolarityFrame.isUpSet_extent C)

/-- In a Heyting frame, `U ⇒_T W` is always an upper closed subset of `Z₁`. -/
theorem heyting_impPowOp_isUpSet {F : ModalFrame.{u}} (hH : F.IsHeytingFrame) (U W : Set F.Z₁) :
    F.toPolarityFrame.IsUpSet (F.impPowOp U W) := by
  have hR := (isHeytingFrame_iff_R111_eq_upperBoundRel F).mp hH
  rw [PolarityFrame.isUpSet_iff]; intro x x' hxx' hx
  rw [ModalFrame.mem_impPowOp_iff] at hx ⊢; intro u hu z hRuzx'
  obtain ⟨huz, hx'z⟩ := (hR z u x').mp hRuzx'
  exact hx u hu z ((hR z u x).mpr ⟨huz, F.le₁_trans hxx' hx'z⟩)

/-- Membership in `U ⇒_T W` for an upper closed subset `U` in a Heyting frame. -/
theorem heyting_mem_impPowOp_iff_of_isUpSet {F : ModalFrame.{u}} (hH : F.IsHeytingFrame)
    {U : Set F.Z₁} (hU : F.toPolarityFrame.IsUpSet U) (W : Set F.Z₁) (x : F.Z₁) :
    x ∈ F.impPowOp U W ↔ ∀ z : F.Z₁, F.le₁ x z → z ∈ U → z ∈ W := by
  have hR := (isHeytingFrame_iff_R111_eq_upperBoundRel F).mp hH
  rw [ModalFrame.mem_impPowOp_iff]
  refine ⟨fun h z hxz hzU => h z hzU z ((hR z z x).mpr ⟨F.le₁_refl z, hxz⟩),
    fun h u huU z hRuzx => ?_⟩
  obtain ⟨huz, hxz⟩ := (hR z u x).mp hRuzx; exact h z hxz (hU huz huU)

/-- In a Heyting frame, powerset residuation `(⊙, ⇒_T)` restricts to residuation `(∩, ⇒_T)` on
upper closed subsets of `Z₁`. -/
theorem heyting_upset_residuation {F : ModalFrame.{u}} (hH : F.IsHeytingFrame)
    {U V W : Set F.Z₁} (hU : F.toPolarityFrame.IsUpSet U) (hV : F.toPolarityFrame.IsUpSet V) :
    V ⊆ F.impPowOp U W ↔ U ∩ V ⊆ W := by
  rw [F.subset_impPowOp_iff, heyting_odotOp_eq_inter_of_isUpSet hH hU hV]

/-- In a Heyting frame, `⊙` need not coincide with intersection on arbitrary (non-upward-closed)
subsets of `Z₁`. -/
theorem exists_heyting_odotOp_ne_inter :
    ∃ (F : ModalFrame.{u}) (U : Set F.Z₁), F.IsHeytingFrame ∧ F.odotOp U U ≠ U ∩ U := by
  let H := Set (PUnit.{u + 1})
  let F : ModalFrame.{u} := frameModalFrame H
  let U : Set F.Z₁ := {Set.univ}
  refine ⟨F, U, frameModalFrame_isHeytingFrame H, fun heq => ?_⟩
  have hmem : (∅ : F.Z₁) ∈ F.odotOp U U := by
    rw [ModalFrame.mem_odotOp_iff]
    refine ⟨Set.univ, rfl, Set.univ, rfl, ?_⟩
    exact (frameModalFrame_R111_iff (H := H) ∅ Set.univ Set.univ).mpr
      ⟨Set.empty_subset _, Set.empty_subset _⟩
  rw [heq] at hmem; exact Set.empty_ne_univ hmem.1

/-! ### Canonical modal frame of a Heyting modal lattice -/

private theorem nle_imp_eq_toImplicativeModalLattice_imp {L : Type u} [Lattice L] [BoundedOrder L]
    [NormalLatticeExpansion modalSimType L] (a : Fin 2 → L) :
    NormalLatticeExpansion.op (τ := modalSimType) .imp a =
      (NormalLatticeExpansion.toImplicativeModalLattice L).imp (a 0) (a 1) := by
  rw [NormalLatticeExpansion.toImplicativeModalLattice_imp]
  congr 1; funext ⟨k, _⟩; match k with | 0 => rfl | 1 => rfl

/-- Characterization of `T'` in the canonical modal frame of a Heyting normal lattice expansion. -/
theorem canonicalNLEFrame_TPrime_iff_of_heyting (L : Type u) [Lattice L] [BoundedOrder L]
    [NormalLatticeExpansion modalSimType L]
    (hH : @SatisfiesHeyting L _ _
      (NormalLatticeExpansion.toImplicativeModalLattice L).toImplicativeLattice)
    (x z : Order.PFilter L) (v : Order.Ideal L) :
    ModalFrame.TPrime (canonicalNLEFrame modalSimType L) x z v ↔
      ∃ a ∈ z, ∃ e ∈ x, a ⊓ e ∈ v := by
  let F : ModalFrame.{u} := canonicalNLEFrame modalSimType L
  let instIML := NormalLatticeExpansion.toImplicativeModalLattice L
  have hadj : ∀ a b c : L, a ⊓ c ≤ b ↔ c ≤ instIML.imp a b :=
    (@satisfiesHeyting_iff_adj L _ _ instIML.toImplicativeLattice).mp hH
  have hT : F.TPrime x z v ↔
      (canonicalPolarityFrame L).sortRel (modalSimType .imp).output
        (canonicalPtOp modalSimType L .imp (impArgs (canonicalPolarityFrame L) z v)) x :=
    (F.galoisDualRel_imp_iff x (impArgs (canonicalPolarityFrame L) z v)).symm.trans
      (galoisDualRel_canonicalRel_iff modalSimType L .imp x
        (impArgs (canonicalPolarityFrame L) z v))
  rw [show ModalFrame.TPrime (canonicalNLEFrame modalSimType L) x z v = F.TPrime x z v from rfl,
    hT, PolarityFrame.sortRel_dual, canonicalPolarityFrame_upv_iff]
  constructor
  · rintro ⟨e, hex, hept⟩
    have hept' : memSortCarrier (modalSimType .imp).output e
        (canonicalPtOp modalSimType L .imp (impArgs (canonicalPolarityFrame L) z v)) :=
      (memSortCarrier_dual e _).mpr hept
    obtain ⟨a, ha, hle⟩ := (mem_canonicalPtOp_iff modalSimType L .imp _ e).mp hept'
    have hle' : e ≤ instIML.imp (a 0) (a 1) := by
      have h1 : e ≤ NormalLatticeExpansion.op (τ := modalSimType) .imp a :=
        (SortSign.le_dual _ _).mp hle
      rwa [nle_imp_eq_toImplicativeModalLattice_imp] at h1
    exact ⟨a 0, by simpa using ha 0, e, hex,
      v.lower ((hadj (a 0) (a 1) e).mpr hle') (by simpa using ha 1)⟩
  · rintro ⟨a, haz, e, hex, haev⟩
    refine ⟨e, hex, (memSortCarrier_dual e _).mp ?_⟩
    refine (mem_canonicalPtOp_iff modalSimType L .imp _ e).mpr
      ⟨fun i : Fin 2 => if i = 0 then a else a ⊓ e, ?_, ?_⟩
    · intro ⟨k, _⟩; match k with | 0 => simpa using haz | 1 => simpa using haev
    · refine (SortSign.le_dual _ e).mpr ?_
      rw [nle_imp_eq_toImplicativeModalLattice_imp]
      exact (hadj a (a ⊓ e) e).mp le_rfl

/-- Characterization of `R^{111}` in the canonical modal frame of a Heyting normal lattice
expansion: `u R^{111} z x ↔ z ≤ u ∧ x ≤ u`. -/
theorem canonicalNLEFrame_R111_iff_of_heyting (L : Type u) [Lattice L] [BoundedOrder L]
    [NormalLatticeExpansion modalSimType L]
    (hH : @SatisfiesHeyting L _ _
      (NormalLatticeExpansion.toImplicativeModalLattice L).toImplicativeLattice)
    (u z x : Order.PFilter L) :
    ModalFrame.R111 (canonicalNLEFrame modalSimType L) u z x ↔ z ≤ u ∧ x ≤ u := by
  let F : ModalFrame.{u} := canonicalNLEFrame modalSimType L
  change F.R111 u z x ↔ z ≤ u ∧ x ≤ u
  rw [ModalFrame.R111_iff]
  have hT : ∀ v : Order.Ideal L, F.TPrime x z v ↔ ∃ a ∈ z, ∃ e ∈ x, a ⊓ e ∈ v :=
    canonicalNLEFrame_TPrime_iff_of_heyting L hH x z
  simp only [ModalFrame.RPerm_iff, hT]
  change (∀ v : Order.Ideal L, (∃ a ∈ z, ∃ e ∈ x, a ⊓ e ∈ v) →
      (canonicalPolarityFrame L).upv u v) ↔ z ≤ u ∧ x ≤ u
  simp only [canonicalPolarityFrame_upv_iff]
  constructor
  · intro h
    refine ⟨fun a haz => ?_, fun e hex => ?_⟩
    · obtain ⟨w, hwu, hwa⟩ := h (Order.Ideal.principal a)
        ⟨a, haz, ⊤, Order.PFilter.top_mem, by simp⟩
      exact Order.PFilter.mem_of_le (Order.Ideal.mem_principal.mp hwa) hwu
    · obtain ⟨w, hwu, hwe⟩ := h (Order.Ideal.principal e)
        ⟨⊤, Order.PFilter.top_mem, e, hex, by simp⟩
      exact Order.PFilter.mem_of_le (Order.Ideal.mem_principal.mp hwe) hwu
  · rintro ⟨hzu, hxu⟩ v ⟨a, haz, e, hex, haev⟩
    exact ⟨a ⊓ e, Order.PFilter.inf_mem (hzu haz) (hxu hex), haev⟩

/-- The canonical modal frame of any `modalSimType` normal lattice expansion satisfying the
Heyting axioms is a Heyting frame. -/
theorem canonicalNLEFrame_isHeytingFrame_of_nle (L : Type u) [Lattice L] [BoundedOrder L]
    [NormalLatticeExpansion modalSimType L]
    (hH : @SatisfiesHeyting L _ _
      (NormalLatticeExpansion.toImplicativeModalLattice L).toImplicativeLattice) :
    ModalFrame.IsHeytingFrame (canonicalNLEFrame modalSimType L) := by
  rw [isHeytingFrame_iff_R111_eq_upperBoundRel]; intro u z x
  rw [canonicalNLEFrame_R111_iff_of_heyting L hH]
  exact ⟨fun ⟨hzu, hxu⟩ => ⟨(canonicalPolarityFrame_le₁_iff L z u).mpr hzu,
      (canonicalPolarityFrame_le₁_iff L x u).mpr hxu⟩,
    fun ⟨hzu, hxu⟩ => ⟨(canonicalPolarityFrame_le₁_iff L z u).mp hzu,
      (canonicalPolarityFrame_le₁_iff L x u).mp hxu⟩⟩

/-- The canonical modal frame of any implicative modal lattice satisfying `SatisfiesHeyting` is a
Heyting frame. -/
theorem canonicalNLEFrame_isHeytingFrame (L : Type u) [Lattice L] [BoundedOrder L]
    [ImplicativeModalLattice L] (hH : SatisfiesHeyting L) :
    ModalFrame.IsHeytingFrame
      (@canonicalNLEFrame ModalOp modalSimType L _ _ (ImplicativeModalLattice.toNLE L)) := by
  let _ : NormalLatticeExpansion modalSimType L := ImplicativeModalLattice.toNLE L
  exact canonicalNLEFrame_isHeytingFrame_of_nle L hH

/-! ### The `(K)` axiom in Heyting frames and intuitionistic modal logic -/

/-- Automatic validity of the `(K)` axiom in every Heyting modal frame:
`⊞(A ⇒ C) ≤ ⊞A ⇒ ⊞C`. -/
theorem heyting_K {F : ModalFrame.{u}} (hH : F.IsHeytingFrame)
    (A C : StableSet F.toPolarityFrame) :
    F.boxOp (F.impOp A C) ≤ F.impOp (F.boxOp A) (F.boxOp C) := by
  rw [← Concept.extent_subset_extent_iff]; intro u hu
  rw [heyting_mem_impOp_iff hH]; intro z huz hzA
  rw [ModalFrame.mem_boxOp_iff]; intro p hzp
  have hup : F.RBoxDoublePrime u p := F.rBoxDoublePrime_anti_left huz hzp
  have hpAC : p ∈ (F.impOp A C).extent := (F.mem_boxOp_iff (F.impOp A C) u).mp hu p hup
  have hpA : p ∈ A.extent := (F.mem_boxOp_iff A z).mp hzA p hzp
  exact (heyting_mem_impOp_iff hH A C p).mp hpAC p (F.le₁_refl p) hpA

/-- The full complex algebra of any Heyting modal frame satisfies the `(K)` axiom. -/
theorem ModalFrame.IsHeytingFrame.satisfiesK {F : ModalFrame.{u}} (hH : F.IsHeytingFrame) :
    @SatisfiesK (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice := by
  let _ := F.toImplicativeModalLattice
  rw [satisfiesK_iff]; intro A C
  simpa only [← F.boxOp_apply, ← F.impOp_apply] using heyting_K hH A C

/-- Every Heyting modal frame validates the syntactic `(K)` axiom. -/
theorem ModalFrame.IsHeytingFrame.valid_axK {F : ModalFrame.{u}} (hH : F.IsHeytingFrame) :
    ∀ s ∈ axK, ValidSequentInModalFrame F s.1 s.2 := by
  have hiff := @valid_axK_iff (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice
  rw [F.toImplicativeModalLattice_toNLE] at hiff
  intro s hs
  exact (validSequentInModalFrame_iff_validSequentInAlg F s.1 s.2).mpr (hiff.mpr hH.satisfiesK s hs)

/-- Algebraically, every implicative modal lattice satisfying the Heyting axioms automatically
satisfies the `(K)` axiom. -/
theorem satisfiesK_of_satisfiesHeyting {L : Type*} [Lattice L] [BoundedOrder L]
    [ImplicativeModalLattice L] (hH : SatisfiesHeyting L) : SatisfiesK L := by
  rw [satisfiesK_iff]; intro a b
  refine ((satisfiesHeyting_iff_adj L).mp hH (ImplicativeModalLattice.box a)
    (ImplicativeModalLattice.box b) _).mp ?_
  rw [← ImplicativeModalLattice.box_inf]
  exact ImplicativeModalLattice.box_mono (((satisfiesHeyting_iff L).mp hH).1 a b)

/-- Syntactic axiom set for minimal intuitionistic modal logic: Heyting axioms plus `(K)`. -/
def axIML : Set (ModalFormula × ModalFormula) := axHeyting ∪ axK
theorem axIML_def : axIML = axHeyting ∪ axK := by simp only [axIML]

private theorem nle_toImplicativeModalLattice_toNLE {L : Type*} [Lattice L] [BoundedOrder L]
    [inst : NormalLatticeExpansion modalSimType L] :
    @ImplicativeModalLattice.toNLE L _ _ (NormalLatticeExpansion.toImplicativeModalLattice L) =
      inst := by
  have hop : (@ImplicativeModalLattice.toNLE L _ _
      (NormalLatticeExpansion.toImplicativeModalLattice L)).op = inst.op := by
    funext j v; cases j
    · change inst.op .dia (fun _ => v 0) = inst.op .dia v
      congr 1; funext k; exact congrArg v (Subsingleton.elim 0 k)
    · change inst.op .box (fun _ => v 0) = inst.op .box v
      congr 1; funext k; exact congrArg v (Subsingleton.elim 0 k)
    · exact (nle_imp_eq_toImplicativeModalLattice_imp v).symm
  cases h1 : @ImplicativeModalLattice.toNLE L _ _
    (NormalLatticeExpansion.toImplicativeModalLattice L)
  cases inst; rw [h1] at hop; cases hop; rfl

/-- The syntactic `(K)` axiom is already derivable from the Heyting axioms alone. -/
theorem derives_axK_of_axHeyting : ∀ s ∈ axK, Derives modalSimType axHeyting s.1 s.2 := by
  intro s hs
  refine completeness_derives fun A hA => ?_
  let _ := A.instLattice; let _ := A.instBoundedOrder; let _ := A.instNLE
  let _ : ImplicativeModalLattice A.carrier :=
    NormalLatticeExpansion.toImplicativeModalLattice A.carrier
  have hH : SatisfiesHeyting A.carrier := by
    refine (valid_axHeyting_iff A.carrier).mp fun t ht => ?_
    rw [nle_toImplicativeModalLattice_toNLE]
    exact (validSequentInNLE_def A t.1 t.2).mp (hA t ht)
  have hK := (valid_axK_iff A.carrier).mpr (satisfiesK_of_satisfiesHeyting hH) s hs
  rw [nle_toImplicativeModalLattice_toNLE] at hK
  exact (validSequentInNLE_def A s.1 s.2).mpr hK

/-- Derivability in `Λ^→_{□◇} + axIML` coincides with derivability in `Λ^→_{□◇} + axHeyting`. -/
theorem derives_axIML_iff_derives_axHeyting (φ ψ : ModalFormula) :
    Derives modalSimType axIML φ ψ ↔ Derives modalSimType axHeyting φ ψ := by
  refine ⟨Derives.trans_axioms fun s hs => ?_,
    Derives.mono_axioms (by rw [axIML_def]; exact Set.subset_union_left)⟩
  rw [axIML_def, Set.mem_union] at hs
  exact hs.elim Derives.ax (derives_axK_of_axHeyting s)

/-- Evaluating a modal formula in the canonical modal frame under the represented valuation
`ζ₁ ∘ v` commutes with the canonical embedding `ζ₁`. -/
theorem eval_canonicalNLEFrame_zeta₁ {L : Type u} [Lattice L] [BoundedOrder L]
    [NormalLatticeExpansion modalSimType L] (v : ℕ → L) (φ : ModalFormula) :
    (ModalModel.mk (F := canonicalNLEFrame modalSimType L) (fun n => zeta₁ L (v n))).interp φ =
      zeta₁ L (φ.eval v) := by
  let F : ModalFrame.{u} := canonicalNLEFrame modalSimType L
  let M : ModalModel F := ⟨fun n => zeta₁ L (v n)⟩
  let _ := F.fullComplexAlgebra
  change M.interp φ = zeta₁ L (φ.eval v)
  induction φ with
  | var _ | top | bot => simp [M]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [M, ih₁, ih₂]
  | op j args ih =>
    rw [ModalModel.interp_apply, Formula.eval_op, Formula.eval_op,
      SortedFrame.fullComplexAlgebra_op]
    have harg : (fun k => Formula.eval M.val (args k)) = zeta₁ L ∘ (fun k => (args k).eval v) :=
      funext fun k => (M.interp_apply (args k)).symm.trans (ih k)
    rw [harg]
    exact singleSortedOp_canonicalRel_apply_zeta₁ modalSimType L j (fun k => (args k).eval v)

/-- Soundness of minimal intuitionistic modal logic with respect to Heyting frames. -/
theorem soundness_iml_heytingFrames {φ ψ : ModalFormula}
    (h : Derives modalSimType axIML φ ψ) :
    ∀ (F : ModalFrame.{u}), F.IsHeytingFrame → ValidSequentInModalFrame F φ ψ := fun F hH =>
  soundness_modal_ext F (fun s hs => by
    rw [axIML_def, Set.mem_union] at hs
    exact hs.elim (F.isHeytingFrame_iff_valid_axHeyting.mp hH s) (hH.valid_axK s)) h

private structure ULiftModalAlg (L : Type 0) : Type u where
  down : L

private instance {L : Type 0} [Lattice L] : Lattice (ULiftModalAlg.{u} L) where
  le a b := a.down ≤ b.down
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm a b h₁ h₂ := by cases a; cases b; exact congrArg ULiftModalAlg.mk (le_antisymm h₁ h₂)
  sup a b := ⟨a.down ⊔ b.down⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf a b := ⟨a.down ⊓ b.down⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf

private instance {L : Type 0} [Lattice L] [BoundedOrder L] :
    BoundedOrder (ULiftModalAlg.{u} L) where
  top := ⟨⊤⟩
  bot := ⟨⊥⟩
  le_top _ := le_top
  bot_le _ := bot_le

private theorem ULiftModalAlg.down_sup {L : Type 0} [Lattice L] (a b : ULiftModalAlg.{u} L) :
    (a ⊔ b).down = a.down ⊔ b.down := rfl
private theorem ULiftModalAlg.down_inf {L : Type 0} [Lattice L] (a b : ULiftModalAlg.{u} L) :
    (a ⊓ b).down = a.down ⊓ b.down := rfl
private theorem ULiftModalAlg.down_top {L : Type 0} [Lattice L] [BoundedOrder L] :
    (⊤ : ULiftModalAlg.{u} L).down = ⊤ := rfl
private theorem ULiftModalAlg.down_bot {L : Type 0} [Lattice L] [BoundedOrder L] :
    (⊥ : ULiftModalAlg.{u} L).down = ⊥ := rfl

private instance {L : Type 0} [Lattice L] [BoundedOrder L]
    [NormalLatticeExpansion modalSimType L] :
    NormalLatticeExpansion modalSimType (ULiftModalAlg.{u} L) where
  op j v := ⟨NormalLatticeExpansion.op (τ := modalSimType) j (fun k => (v k).down)⟩
  isNormal j :=
    { map_join := fun k v a b => by
        have hupd : ∀ x : ULiftModalAlg.{u} L,
            (fun i => (Function.update v k x i).down) =
              Function.update (fun i => (v i).down) k x.down := fun x => by
          funext i; by_cases hi : i = k; · subst hi; simp
          · simp [hi]
        cases hin : (modalSimType j).input k <;> cases hout : (modalSimType j).output <;>
        · apply congrArg ULiftModalAlg.mk
          have h := (NormalLatticeExpansion.isNormal (τ := modalSimType) (L := L) j).map_join
            k (fun i => (v i).down) a.down b.down
          rw [hin, hout] at h
          simpa only [SortSign.join_one, SortSign.join_dual, hupd,
            ULiftModalAlg.down_sup, ULiftModalAlg.down_inf] using h
      map_zero := fun k v => by
        have hupd : ∀ x : ULiftModalAlg.{u} L,
            (fun i => (Function.update v k x i).down) =
              Function.update (fun i => (v i).down) k x.down := fun x => by
          funext i; by_cases hi : i = k; · subst hi; simp
          · simp [hi]
        cases hin : (modalSimType j).input k <;> cases hout : (modalSimType j).output <;>
        · apply congrArg ULiftModalAlg.mk
          have h := (NormalLatticeExpansion.isNormal (τ := modalSimType) (L := L) j).map_zero
            k (fun i => (v i).down)
          rw [hin, hout] at h
          simpa only [SortSign.zero_one, SortSign.zero_dual, hupd,
            ULiftModalAlg.down_bot, ULiftModalAlg.down_top] using h }

private theorem eval_uLiftModalAlg {L : Type 0} [Lattice L] [BoundedOrder L]
    [NormalLatticeExpansion modalSimType L] (v : ℕ → ULiftModalAlg.{u} L) (φ : ModalFormula) :
    (φ.eval v).down = φ.eval (fun n => (v n).down) := by
  induction φ with
  | var _ => simp
  | top => simp [ULiftModalAlg.down_top]
  | bot => simp [ULiftModalAlg.down_bot]
  | and _ _ ih₁ ih₂ => simp [ULiftModalAlg.down_inf, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ULiftModalAlg.down_sup, ih₁, ih₂]
  | op j args ih =>
    simp only [Formula.eval_op]
    change NormalLatticeExpansion.op (τ := modalSimType) j (fun k => ((args k).eval v).down) =
      NormalLatticeExpansion.op (τ := modalSimType) j (fun k => (args k).eval (fun n => (v n).down))
    congr 1; funext k; exact ih k

/-- Completeness of minimal intuitionistic modal logic with respect to Heyting frames. -/
theorem completeness_iml_heytingFrames {φ ψ : ModalFormula}
    (h : ∀ (F : ModalFrame.{u}), F.IsHeytingFrame → ValidSequentInModalFrame F φ ψ) :
    Derives modalSimType axIML φ ψ := by
  let L₀ := LindenbaumAlg modalSimType axIML
  let L := ULiftModalAlg.{u} L₀
  let F : ModalFrame.{u} := canonicalNLEFrame modalSimType L
  have hHeytL : @SatisfiesHeyting L _ _
      (NormalLatticeExpansion.toImplicativeModalLattice L).toImplicativeLattice := by
    let _ : ImplicativeModalLattice L := NormalLatticeExpansion.toImplicativeModalLattice L
    refine (valid_axHeyting_iff L).mp fun s hs => ?_
    rw [nle_toImplicativeModalLattice_toNLE, validSequentInAlg_iff]; intro v
    change (s.1.eval v).down ≤ (s.2.eval v).down
    rw [eval_uLiftModalAlg, eval_uLiftModalAlg]
    exact (validSequentInAlg_iff L₀ s.1 s.2).mp
      (lindenbaumAlg_valid_axiom (Γ := axIML) (by rw [axIML_def]; exact Set.mem_union_left _ hs))
      (fun n => (v n).down)
  have hvalid : ValidSequentInModalFrame F φ ψ :=
    h F (canonicalNLEFrame_isHeytingFrame_of_nle L hHeytL)
  let vL : ℕ → L := fun n => ⟨lindenbaumVal modalSimType axIML n⟩
  let M : ModalModel F := ⟨fun n => zeta₁ L (vL n)⟩
  have hle : M.interp φ ≤ M.interp ψ :=
    (validSequentInModalModel_iff_le M φ ψ).mp ((validSequentInModalFrame_iff F φ ψ).mp hvalid M)
  rw [eval_canonicalNLEFrame_zeta₁ vL φ, eval_canonicalNLEFrame_zeta₁ vL ψ,
    (zeta₁ L).le_iff_le] at hle
  change (φ.eval vL).down ≤ (ψ.eval vL).down at hle
  rw [eval_uLiftModalAlg, eval_uLiftModalAlg] at hle
  have hv_eq : (fun n => (vL n).down) = lindenbaumVal modalSimType axIML := rfl
  rwa [hv_eq, eval_lindenbaumVal, eval_lindenbaumVal, LindenbaumAlg.mk_le_mk_iff] at hle

/-- Soundness and completeness of minimal intuitionistic modal logic with respect to Heyting
frames. -/
theorem sound_and_complete_iml_heytingFrames (φ ψ : ModalFormula) :
    Derives modalSimType axIML φ ψ ↔
      ∀ (F : ModalFrame.{u}), F.IsHeytingFrame → ValidSequentInModalFrame F φ ψ :=
  ⟨soundness_iml_heytingFrames, completeness_iml_heytingFrames⟩

/-- Soundness and completeness of the Heyting extension `Λ^→_{□◇} + axHeyting` with respect to
Heyting frames. -/
theorem sound_and_complete_heyting_heytingFrames (φ ψ : ModalFormula) :
    Derives modalSimType axHeyting φ ψ ↔
      ∀ (F : ModalFrame.{u}), F.IsHeytingFrame → ValidSequentInModalFrame F φ ψ :=
  (derives_axIML_iff_derives_axHeyting φ ψ).symm.trans (sound_and_complete_iml_heytingFrames φ ψ)

end Papers.arxiv_2412_15736
