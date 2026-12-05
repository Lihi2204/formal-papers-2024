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
public import Mathlib.Order.Completion

/-!
# Refined Frames, Point Operators, and K-Frames

The intermediate structure of principal closed and open stable sets and its Dedekind-MacNeille
completion, lower and upper approximations of the complex box operator, refined frames and point
operators, K-frames, and soundness of the minimal distribution-free normal modal logic `K^→_{□◇}`
from Chrysafis Hartonas, *Distribution-Free Normal Modal Logics* (`arXiv:2412.15736v1`).

## Main definitions and results

* `PolarityFrame.IsIntermediateElem`, `IntermediateStructure`, `intermediateMacNeilleIso`:
  the intermediate poset `Q = Q₁ ∪ Q∂` of principal closed and open stable sets and the order
  isomorphism `DedekindCut (IntermediateStructure F) ≃o StableSet F`.
* `ModalFrame.mem_boxOp_open₁_iff`, `ModalFrame.mem_diaOp_gamma₁_iff`,
  `diaOp_gamma₁_printed_formula_false`: pointwise membership characterizations on intermediate
  elements (alongside `ModalFrame.mem_impOp_gamma_open_iff`) and a two-point classical Kripke
  K-frame counterexample to the printed single-sorted membership formula for `⟐ (Γ x)`.
* `ModalFrame.S11Box`, `ModalFrame.upperBox`, `ModalFrame.lowerBoxGamma`, `ModalFrame.lowerBox`:
  the derived relation `S^{11}_□` and the upper and lower MacNeille approximations of `⊞`.
* `ModalFrame.AxiomF1`–`ModalFrame.AxiomF6`, `ModalFrame.IsPreRefinedFrame`,
  `ModalFrame.IsRefinedFrame`, `ModalFrame.ptImp`, `ModalFrame.ptBoxDual`, `ModalFrame.ptDia`,
  `ModalFrame.ptBox₁`: frame axioms, point operators, monotonicity, and intermediate-element
  identities.
* `ModalFrame.AxiomFK`, `ModalFrame.IsKFrame`, `ModalFrame.axiomFK_iff_ptBoxDual_ptImp_le`,
  `ModalFrame.axiomFK_iff_intermediate_K`, `k_prop`, `satisfiesK_of_isKFrame`,
  `soundness_K_modal`: K-frames, validation of `(K)`, and soundness of `K^→_{□◇}`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_15736

universe u

private theorem fun_fin1_eq {α : Sort*} (u : Fin 1 → α) : u = fun _ => u 0 :=
  funext fun k => congrArg u (Subsingleton.elim k 0)

private theorem impArgs_eq_tuple {F : PolarityFrame.{u}}
    (u : (k : Fin (modalSimType .imp).arity) → F.SortCarrier ((modalSimType .imp).input k)) :
    u = impArgs F (u 0) (u 1) := by
  funext ⟨k, _⟩
  match k with
  | 0 => exact (impArgs_zero F (u 0) (u 1)).symm
  | 1 => exact (impArgs_one F (u 0) (u 1)).symm

/-! ### Intermediate structure `Q = Q₁ ∪ Q∂` and Dedekind-MacNeille completion -/

namespace PolarityFrame
variable (F : PolarityFrame.{u})

/-- A stable set belongs to the intermediate structure `Q = Q₁ ∪ Q∂` if it is a principal closed
element `Γ x` (`x ∈ Z₁`) or a principal open element `{y}'` (`y ∈ Z∂`). -/
def IsIntermediateElem (A : StableSet F) : Prop :=
  A ∈ Set.range F.gamma₁ ∪ Set.range F.open₁
theorem isIntermediateElem_def :
    F.IsIntermediateElem = fun A => A ∈ Set.range F.gamma₁ ∪ Set.range F.open₁ := by
  funext A; exact propext Iff.rfl
theorem isIntermediateElem_iff (A : StableSet F) :
    F.IsIntermediateElem A ↔ (∃ x : F.Z₁, F.gamma₁ x = A) ∨ (∃ y : F.ZDual, F.open₁ y = A) :=
  Iff.rfl
@[simp] theorem isIntermediateElem_gamma₁ (x : F.Z₁) : F.IsIntermediateElem (F.gamma₁ x) :=
  Or.inl ⟨x, rfl⟩
@[simp] theorem isIntermediateElem_open₁ (y : F.ZDual) : F.IsIntermediateElem (F.open₁ y) :=
  Or.inr ⟨y, rfl⟩
end PolarityFrame

/-- The intermediate structure `Q = Q₁ ∪ Q∂` of principal closed and open stable sets of a
polarity frame `F`, partially ordered by inclusion (`≤`). -/
abbrev IntermediateStructure (F : PolarityFrame.{u}) :=
  {A : StableSet F // F.IsIntermediateElem A}

section IntermediateMacNeille
variable (F : PolarityFrame.{u})

/-- Every stable set is the join of all intermediate elements below it (join-density of `Q`). -/
theorem eq_biSup_intermediate (A : StableSet F) :
    A = ⨆ (q : IntermediateStructure F) (_ : q.1 ≤ A), q.1 := by
  apply le_antisymm
  · conv_lhs => rw [F.eq_biSup_gamma₁ A]
    exact iSup₂_le fun x hx => le_iSup₂_of_le ⟨F.gamma₁ x, F.isIntermediateElem_gamma₁ x⟩
      ((F.gamma₁_le_iff x A).mpr hx) le_rfl
  · exact iSup₂_le fun _ hq => hq

/-- Every stable set is the meet of all intermediate elements above it (meet-density of `Q`). -/
theorem eq_biInf_intermediate (A : StableSet F) :
    A = ⨅ (q : IntermediateStructure F) (_ : A ≤ q.1), q.1 := by
  apply le_antisymm
  · exact le_iInf₂ fun _ hq => hq
  · conv_rhs => rw [F.eq_biInf_open₁ A]
    exact le_iInf₂ fun y hy => iInf₂_le_of_le ⟨F.open₁ y, F.isIntermediateElem_open₁ y⟩
      ((F.le_open₁_iff A y).mpr hy) le_rfl

private theorem upperPolar_le_intermediate (A : StableSet F) :
    upperPolar (· ≤ ·) {q : IntermediateStructure F | q.1 ≤ A} =
      {q : IntermediateStructure F | A ≤ q.1} := by
  ext r; simp only [mem_upperPolar_iff, Set.mem_ofPred_eq]
  refine ⟨fun h => ?_, fun h q hq => Subtype.coe_le_coe.mp (le_trans hq h)⟩
  rw [F.eq_biSup_gamma₁ A]
  exact iSup₂_le fun x hx => Subtype.coe_le_coe.mpr <|
    h (a := ⟨F.gamma₁ x, F.isIntermediateElem_gamma₁ x⟩) ((F.gamma₁_le_iff x A).mpr hx)

private theorem lowerPolar_ge_intermediate (A : StableSet F) :
    lowerPolar (· ≤ ·) {q : IntermediateStructure F | A ≤ q.1} =
      {q : IntermediateStructure F | q.1 ≤ A} := by
  ext r; simp only [mem_lowerPolar_iff, Set.mem_ofPred_eq]
  refine ⟨fun h => ?_, fun h q hq => Subtype.coe_le_coe.mp (le_trans h hq)⟩
  rw [F.eq_biInf_open₁ A]
  exact le_iInf₂ fun y hy => Subtype.coe_le_coe.mpr <|
    h (b := ⟨F.open₁ y, F.isIntermediateElem_open₁ y⟩) ((F.le_open₁_iff A y).mpr hy)

private theorem sSup_image_le_intermediate (A : StableSet F) :
    sSup (Subtype.val '' {q : IntermediateStructure F | q.1 ≤ A}) = A := by
  apply le_antisymm
  · exact sSup_le <| by rintro _ ⟨q, hq, rfl⟩; exact hq
  · conv_lhs => rw [F.eq_biSup_gamma₁ A]
    exact iSup₂_le fun x hx =>
      le_sSup ⟨⟨F.gamma₁ x, F.isIntermediateElem_gamma₁ x⟩, (F.gamma₁_le_iff x A).mpr hx, rfl⟩

/-- Order isomorphism between the Dedekind-MacNeille completion of the intermediate structure
`Q = Q₁ ∪ Q∂` and the complete lattice `𝒢(Z₁)` of Galois stable sets. -/
noncomputable def intermediateMacNeilleIso :
    DedekindCut (IntermediateStructure F) ≃o StableSet F where
  toFun C := sSup (Subtype.val '' C.left)
  invFun A :=
    { extent := {q : IntermediateStructure F | q.1 ≤ A}
      intent := {q : IntermediateStructure F | A ≤ q.1}
      upperPolar_extent := upperPolar_le_intermediate F A
      lowerPolar_intent := lowerPolar_ge_intermediate F A }
  left_inv C := by
    have hinj := (DedekindCut.factorEmbedding (OrderEmbedding.subtype F.IsIntermediateElem)).inj'
    exact hinj (sSup_image_le_intermediate F (sSup (Subtype.val '' C.left)))
  right_inv A := sSup_image_le_intermediate F A
  map_rel_iff' :=
    (DedekindCut.factorEmbedding (OrderEmbedding.subtype F.IsIntermediateElem)).map_rel_iff'

theorem intermediateMacNeilleIso_apply (C : DedekindCut (IntermediateStructure F)) :
    intermediateMacNeilleIso F C = sSup (Subtype.val '' C.left) := by
  simp only [intermediateMacNeilleIso]; rfl
@[simp] theorem intermediateMacNeilleIso_symm_left (A : StableSet F) :
    ((intermediateMacNeilleIso F).symm A).left = {q : IntermediateStructure F | q.1 ≤ A} := by
  simp only [intermediateMacNeilleIso]; rfl
@[simp] theorem intermediateMacNeilleIso_symm_right (A : StableSet F) :
    ((intermediateMacNeilleIso F).symm A).right = {q : IntermediateStructure F | A ≤ q.1} := by
  simp only [intermediateMacNeilleIso]; rfl
@[simp] theorem intermediateMacNeilleIso_principal (q : IntermediateStructure F) :
    intermediateMacNeilleIso F (DedekindCut.principal q) = q.1 :=
  DedekindCut.factorEmbedding_principal (OrderEmbedding.subtype F.IsIntermediateElem) q

/-- Dual representation of `intermediateMacNeilleIso` as a meet over the right cut `C.right`. -/
theorem intermediateMacNeilleIso_eq_sInf (C : DedekindCut (IntermediateStructure F)) :
    intermediateMacNeilleIso F C = sInf (Subtype.val '' C.right) := by
  set A := intermediateMacNeilleIso F C
  have hC : C = (intermediateMacNeilleIso F).symm A :=
    ((intermediateMacNeilleIso F).symm_apply_apply C).symm
  rw [hC, intermediateMacNeilleIso_symm_right]
  apply le_antisymm
  · exact le_sInf <| by rintro _ ⟨q, hq, rfl⟩; exact hq
  · conv_rhs => rw [F.eq_biInf_open₁ A]
    exact le_iInf₂ fun y hy =>
      sInf_le ⟨⟨F.open₁ y, F.isIntermediateElem_open₁ y⟩, (F.le_open₁_iff A y).mpr hy, rfl⟩
end IntermediateMacNeille

/-! ### Complex operator monotonicity, intermediate membership, and box approximations -/

namespace ModalFrame

section OperatorBasics
variable (F : ModalFrame.{u})

/-- Monotonicity of the complex box operator `⊞`. -/
theorem boxOp_mono {A B : StableSet F.toPolarityFrame} (h : A ≤ B) : F.boxOp A ≤ F.boxOp B := by
  let _ := F.toImplicativeModalLattice
  rw [F.boxOp_apply, F.boxOp_apply]; exact ImplicativeModalLattice.box_mono h

/-- Monotonicity of the complex diamond operator `⟐`. -/
theorem diaOp_mono {A B : StableSet F.toPolarityFrame} (h : A ≤ B) : F.diaOp A ≤ F.diaOp B := by
  let _ := F.toImplicativeModalLattice
  rw [F.diaOp_apply, F.diaOp_apply]; exact ImplicativeModalLattice.dia_mono h

/-- Antitonicity of the complex implication operator `⇒` in its first argument. -/
theorem impOp_anti_left {A₁ A₂ C : StableSet F.toPolarityFrame} (h : A₁ ≤ A₂) :
    F.impOp A₂ C ≤ F.impOp A₁ C := by
  let _ := F.toImplicativeModalLattice
  rw [F.impOp_apply, F.impOp_apply]; exact ImplicativeLattice.imp_anti_left h C

/-- Monotonicity of the complex implication operator `⇒` in its second argument. -/
theorem impOp_mono_right {A C₁ C₂ : StableSet F.toPolarityFrame} (h : C₁ ≤ C₂) :
    F.impOp A C₁ ≤ F.impOp A C₂ := by
  let _ := F.toImplicativeModalLattice
  rw [F.impOp_apply, F.impOp_apply]; exact ImplicativeLattice.imp_mono_right A h

/-- Distribution of `⇒` over bounded indexed joins on the left and meets on the right. -/
theorem impOp_biSup_biInf {ι κ : Sort*} {p : ι → Prop} {q : κ → Prop}
    (A : ι → StableSet F.toPolarityFrame) (C : κ → StableSet F.toPolarityFrame) :
    F.impOp (⨆ i, ⨆ (_ : p i), A i) (⨅ j, ⨅ (_ : q j), C j) =
      ⨅ i, ⨅ (_ : p i), ⨅ j, ⨅ (_ : q j), F.impOp (A i) (C j) := by
  rw [F.impOp_iSup_iInf]
  refine iInf_congr fun i => ?_
  have hinner : (⨅ j, F.impOp (⨆ (_ : p i), A i) (⨅ (_ : q j), C j)) =
      ⨅ j, ⨅ (_ : p i), ⨅ (_ : q j), F.impOp (A i) (C j) :=
    iInf_congr fun j => F.impOp_iSup_iInf (fun _ : p i => A i) (fun _ : q j => C j)
  rw [hinner, iInf_comm]

/-- Pointwise membership characterization for `⊞ ({y}')`:
`z ∈ ⊞ ({y}') ↔ ∀ w, z R''_□ w → w ⊥ y`. -/
theorem mem_boxOp_open₁_iff (z : F.Z₁) (y : F.ZDual) :
    z ∈ (F.boxOp (F.open₁ y)).extent ↔ ∀ w, F.RBoxDoublePrime z w → F.upv w y := by
  simp only [F.mem_boxOp_iff, PolarityFrame.mem_open₁_iff]

/-- Pointwise membership characterization for `⟐ (Γ x)` (repaired from the printed single-sorted
condition): `z ∈ ⟐ (Γ x) ↔ ∀ y, (∀ v, y R''_◇ v → x ⊥ v) → z ⊥ y`. -/
theorem mem_diaOp_gamma₁_iff (z x : F.Z₁) :
    z ∈ (F.diaOp (F.gamma₁ x)).extent ↔
      ∀ y : F.ZDual, (∀ v : F.ZDual, F.RDiaDoublePrime y v → F.upv x v) → F.upv z y := by
  rw [← (F.diaOp (F.gamma₁ x)).lowerPolar_intent, mem_lowerPolar_iff]
  simp only [F.mem_intent_diaOp_iff, PolarityFrame.mem_intent_gamma₁_iff]

/-- Equivalent intent-inclusion form of `mem_diaOp_gamma₁_iff`:
`z ∈ ⟐ (Γ x) ↔ ∀ y, {v | y R''_◇ v} ⊆ (Γ x).intent → z ⊥ y`. -/
theorem mem_diaOp_gamma₁_iff_subset_intent (z x : F.Z₁) :
    z ∈ (F.diaOp (F.gamma₁ x)).extent ↔
      ∀ y : F.ZDual, {v : F.ZDual | F.RDiaDoublePrime y v} ⊆ (F.gamma₁ x).intent → F.upv z y := by
  rw [F.mem_diaOp_gamma₁_iff]
  simp only [Set.subset_def, Set.mem_ofPred_eq, PolarityFrame.mem_intent_gamma₁_iff]
end OperatorBasics

/-! ### `S^{11}_□` and lower/upper MacNeille approximations of `⊞` -/

section BoxApproximations
variable (F : ModalFrame.{u})

/-- Definition `S11box defn`: the derived relation `S^{11}_□ ⊆ Z₁ × Z₁` given by
`z S^{11}_□ x ↔ z R''_□ ⊆ Γ x`. -/
def S11Box (z x : F.Z₁) : Prop := ∀ w : F.Z₁, F.RBoxDoublePrime z w → F.le₁ x w
theorem S11Box_def : F.S11Box = fun z x => ∀ w : F.Z₁, F.RBoxDoublePrime z w → F.le₁ x w := by
  funext z x; exact propext Iff.rfl
theorem S11Box_iff (z x : F.Z₁) :
    F.S11Box z x ↔ ∀ w : F.Z₁, F.RBoxDoublePrime z w → F.le₁ x w := Iff.rfl
/-- Subset formulation of `S^{11}_□`: `z S^{11}_□ x ↔ {w | z R''_□ w} ⊆ Γ x`. -/
theorem s11Box_iff_subset_gamma₁ (z x : F.Z₁) :
    F.S11Box z x ↔ {w : F.Z₁ | F.RBoxDoublePrime z w} ⊆ (F.gamma₁ x).extent := by
  simp only [S11Box_iff, Set.subset_def, Set.mem_ofPred_eq, PolarityFrame.mem_gamma₁_iff]
/-- Equivalence in Definition `S11box defn`: `z S^{11}_□ x ↔ z ∈ ⊞ (Γ x)`. -/
theorem s11Box_iff_mem_boxOp_gamma₁ (z x : F.Z₁) :
    F.S11Box z x ↔ z ∈ (F.boxOp (F.gamma₁ x)).extent := by
  simp only [S11Box_iff, F.mem_boxOp_iff, PolarityFrame.mem_gamma₁_iff]
/-- `S^{11}_□` is monotone in its first argument with respect to `le₁`. -/
theorem s11Box_mono_left {z₁ z₂ x : F.Z₁} (hz : F.le₁ z₁ z₂) (h : F.S11Box z₁ x) :
    F.S11Box z₂ x := fun w hw => h w (F.rBoxDoublePrime_anti_left hz hw)
/-- `S^{11}_□` is antitone in its second argument with respect to `le₁`. -/
theorem s11Box_anti_right {z x₁ x₂ : F.Z₁} (hx : F.le₁ x₂ x₁) (h : F.S11Box z x₁) :
    F.S11Box z x₂ := fun w hw => F.le₁_trans hx (h w hw)

/-- The upper approximation `⊞^u` of the box operator on stable sets, coinciding with `⊞`. -/
def upperBox (A : StableSet F.toPolarityFrame) : StableSet F.toPolarityFrame := F.boxOp A
theorem upperBox_def : F.upperBox = F.boxOp := by funext A; simp only [upperBox]
@[simp] theorem upperBox_apply (A : StableSet F.toPolarityFrame) :
    F.upperBox A = F.boxOp A := by simp only [upperBox]

/-- Upper approximation of `⊞` from open elements: `⊞^u A = ⋂_{y ∈ A'} ⊞ ({y}')`. -/
theorem upperBox_eq_biInf_open₁ (A : StableSet F.toPolarityFrame) :
    F.upperBox A = ⨅ y ∈ A.intent, F.boxOp (F.open₁ y) := by
  rw [upperBox_apply]; conv_lhs => rw [F.toPolarityFrame.eq_biInf_open₁ A]
  simp only [F.boxOp_iInf]

/-- Equivalent order-theoretic form: `⊞^u A = ⋂_{{y}' ≥ A} ⊞ ({y}')`. -/
theorem upperBox_eq_biInf_open₁_le (A : StableSet F.toPolarityFrame) :
    F.upperBox A = ⨅ (y : F.ZDual) (_ : A ≤ F.open₁ y), F.boxOp (F.open₁ y) := by
  rw [F.upperBox_eq_biInf_open₁]; simp only [PolarityFrame.le_open₁_iff]

/-- `upperBox` coincides with the upper MacNeille extension of `⊞` restricted to `Q`. -/
theorem upperBox_eq_biInf_intermediate (A : StableSet F.toPolarityFrame) :
    F.upperBox A =
      ⨅ (q : IntermediateStructure F.toPolarityFrame) (_ : A ≤ q.1), F.boxOp q.1 := by
  apply le_antisymm
  · rw [upperBox_apply]
    exact le_iInf₂ fun q hq => F.boxOp_mono hq
  · rw [F.upperBox_eq_biInf_open₁_le]
    exact le_iInf₂ fun y hy =>
      iInf₂_le_of_le ⟨F.open₁ y, F.isIntermediateElem_open₁ y⟩ hy le_rfl

/-- MacNeille-cut formulation of `upperBox`: `⊞^u A = ⋂_{q ∈ (iso⁻¹ A).right} ⊞ q`. -/
theorem upperBox_eq_macNeille_upper (A : StableSet F.toPolarityFrame) :
    F.upperBox A =
      ⨅ q ∈ ((intermediateMacNeilleIso F.toPolarityFrame).symm A).right, F.boxOp q.1 := by
  rw [F.upperBox_eq_biInf_intermediate, intermediateMacNeilleIso_symm_right]; rfl

/-- Lower box value on principal closed elements: `⊞^ℓ (Γ x) = ⊞ (Γ x)` (with extent
`S^{11}_□ x`). -/
def lowerBoxGamma (x : F.Z₁) : StableSet F.toPolarityFrame := F.boxOp (F.gamma₁ x)
theorem lowerBoxGamma_def : F.lowerBoxGamma = fun x => F.boxOp (F.gamma₁ x) := by
  funext x; simp only [lowerBoxGamma]
@[simp] theorem lowerBoxGamma_apply (x : F.Z₁) :
    F.lowerBoxGamma x = F.boxOp (F.gamma₁ x) := by simp only [lowerBoxGamma]
/-- The extent of `lowerBoxGamma x` is the section `{z | z S^{11}_□ x}`. -/
theorem extent_lowerBoxGamma (x : F.Z₁) :
    (F.lowerBoxGamma x).extent = {z : F.Z₁ | F.S11Box z x} :=
  Set.ext fun z => by rw [lowerBoxGamma_apply, ← F.s11Box_iff_mem_boxOp_gamma₁]; rfl

/-- Definition `lower box defn`: the lower approximation `⊞^ℓ A = ⋁_{x ∈ A} ⊞ (Γ x)` of `⊞`. -/
def lowerBox (A : StableSet F.toPolarityFrame) : StableSet F.toPolarityFrame :=
  ⨆ x ∈ A.extent, F.lowerBoxGamma x
theorem lowerBox_def : F.lowerBox = fun A => ⨆ x ∈ A.extent, F.lowerBoxGamma x := by
  funext A; simp only [lowerBox]
theorem lowerBox_apply (A : StableSet F.toPolarityFrame) :
    F.lowerBox A = ⨆ x ∈ A.extent, F.lowerBoxGamma x := by simp only [lowerBox]

/-- Monotonicity of `lowerBox`. -/
theorem lowerBox_mono {A B : StableSet F.toPolarityFrame} (h : A ≤ B) :
    F.lowerBox A ≤ F.lowerBox B := by
  rw [lowerBox_apply, lowerBox_apply]
  exact iSup₂_le fun x hx => le_iSup₂_of_le x (Concept.extent_subset_extent_iff.mpr h hx) le_rfl

/-- The lower approximation is always contained in the upper box operator: `⊞^ℓ A ≤ ⊞ A`. -/
theorem lowerBox_le_boxOp (A : StableSet F.toPolarityFrame) : F.lowerBox A ≤ F.boxOp A := by
  rw [lowerBox_apply]
  exact iSup₂_le fun x hx => by
    rw [lowerBoxGamma_apply]; exact F.boxOp_mono ((F.gamma₁_le_iff x A).mpr hx)

/-- `lowerBox` agrees with `boxOp` on principal closed elements: `⊞^ℓ (Γ x) = ⊞ (Γ x)`. -/
@[simp] theorem lowerBox_gamma₁ (x : F.Z₁) : F.lowerBox (F.gamma₁ x) = F.boxOp (F.gamma₁ x) := by
  apply le_antisymm (F.lowerBox_le_boxOp (F.gamma₁ x))
  rw [lowerBox_apply]
  exact le_iSup₂_of_le x (F.mem_self_gamma₁ x) (by rw [lowerBoxGamma_apply])

/-- Order-theoretic characterization: `⊞^ℓ A = ⋁_{Γ x ≤ A} ⊞^ℓ (Γ x)`. -/
theorem lowerBox_eq_biSup_gamma_le (A : StableSet F.toPolarityFrame) :
    F.lowerBox A = ⨆ (x : F.Z₁) (_ : F.gamma₁ x ≤ A), F.lowerBox (F.gamma₁ x) := by
  rw [lowerBox_apply]
  simp only [PolarityFrame.gamma₁_le_iff, lowerBox_gamma₁, lowerBoxGamma_apply]

/-- `lowerBox` coincides with the lower MacNeille extension of `⊞` from closed elements `Q₁`. -/
theorem lowerBox_eq_biSup_boxOp_gamma_le (A : StableSet F.toPolarityFrame) :
    F.lowerBox A = ⨆ (x : F.Z₁) (_ : F.gamma₁ x ≤ A), F.boxOp (F.gamma₁ x) := by
  rw [lowerBox_eq_biSup_gamma_le]; simp only [lowerBox_gamma₁]

/-- MacNeille-cut formulation of `lowerBox` over closed elements in `(iso⁻¹ A).left`. -/
theorem lowerBox_eq_macNeille_lower_closed (A : StableSet F.toPolarityFrame) :
    F.lowerBox A =
      ⨆ q ∈ ((intermediateMacNeilleIso F.toPolarityFrame).symm A).left,
        ⨆ (_ : q.1 ∈ Set.range F.gamma₁), F.boxOp q.1 := by
  rw [F.lowerBox_eq_biSup_boxOp_gamma_le, intermediateMacNeilleIso_symm_left]
  apply le_antisymm
  · exact iSup₂_le fun x hx => le_iSup₂_of_le ⟨F.gamma₁ x, F.isIntermediateElem_gamma₁ x⟩ hx
      (le_iSup_of_le ⟨x, rfl⟩ le_rfl)
  · exact iSup₂_le fun _ hq => iSup_le fun ⟨x, hx⟩ =>
      le_iSup₂_of_le x (hx.symm ▸ hq) (hx ▸ le_rfl)
end BoxApproximations

/-! ### Refined frame axioms `(F1)`–`(F6)` and point operators -/

section RefinedFrames
variable (F : ModalFrame.{u})

/-- Axiom `(F1)` of Table `refined frames axioms`: the polarity frame is separated. -/
def AxiomF1 : Prop := F.toPolarityFrame.IsSeparated
theorem axiomF1_iff : F.AxiomF1 ↔ F.toPolarityFrame.IsSeparated := Iff.rfl
/-- Every `ModalFrame` satisfies `(F1)`. -/
theorem axiomF1_holds : F.AxiomF1 := F.separated

/-- Axiom `(F2)` of Table `refined frames axioms`: `R_□`, `R_◇`, and `T` are increasing in their
first argument and decreasing in every other argument place. -/
def AxiomF2 : Prop :=
  (∀ y₁ y₂ v₁ v₂ : F.ZDual, F.leDual y₁ y₂ → F.leDual v₂ v₁ → F.RBox y₁ v₁ → F.RBox y₂ v₂) ∧
  (∀ z₁ z₂ x₁ x₂ : F.Z₁, F.le₁ z₁ z₂ → F.le₁ x₂ x₁ → F.RDia z₁ x₁ → F.RDia z₂ x₂) ∧
  (∀ (y₁ y₂ : F.ZDual) (x₁ x₂ : F.Z₁) (v₁ v₂ : F.ZDual),
    F.leDual y₁ y₂ → F.le₁ x₂ x₁ → F.leDual v₂ v₁ → F.TImp y₁ x₁ v₁ → F.TImp y₂ x₂ v₂)
theorem axiomF2_iff :
    F.AxiomF2 ↔
      (∀ y₁ y₂ v₁ v₂ : F.ZDual, F.leDual y₁ y₂ → F.leDual v₂ v₁ → F.RBox y₁ v₁ → F.RBox y₂ v₂) ∧
      (∀ z₁ z₂ x₁ x₂ : F.Z₁, F.le₁ z₁ z₂ → F.le₁ x₂ x₁ → F.RDia z₁ x₁ → F.RDia z₂ x₂) ∧
      (∀ (y₁ y₂ : F.ZDual) (x₁ x₂ : F.Z₁) (v₁ v₂ : F.ZDual),
        F.leDual y₁ y₂ → F.le₁ x₂ x₁ → F.leDual v₂ v₁ → F.TImp y₁ x₁ v₁ → F.TImp y₂ x₂ v₂) :=
  Iff.rfl

/-- Equivalence of `(F2)` with the generic sorted-relation monotonicity condition over all
`j : ModalOp`. -/
theorem axiomF2_iff_rel :
    F.AxiomF2 ↔ ∀ (j : ModalOp)
      (w₁ w₂ : F.SortCarrier (modalSimType j).output)
      (u₁ u₂ : (k : Fin (modalSimType j).arity) → F.SortCarrier ((modalSimType j).input k)),
      F.sortLe (modalSimType j).output w₁ w₂ →
      (∀ k, F.sortLe ((modalSimType j).input k) (u₂ k) (u₁ k)) →
      F.rel j w₁ u₁ → F.rel j w₂ u₂ := by
  constructor
  · rintro ⟨hBox, hDia, hImp⟩ j w₁ w₂ u₁ u₂ hw hu hrel
    cases j
    · rw [fun_fin1_eq u₁] at hrel; rw [fun_fin1_eq u₂]
      exact (F.RDia_iff w₂ (u₂ 0)).mp (hDia w₁ w₂ (u₁ 0) (u₂ 0)
        ((F.sortLe_one w₁ w₂).mp hw) ((F.sortLe_one (u₂ 0) (u₁ 0)).mp (hu 0))
        ((F.RDia_iff w₁ (u₁ 0)).mpr hrel))
    · rw [fun_fin1_eq u₁] at hrel; rw [fun_fin1_eq u₂]
      exact (F.RBox_iff w₂ (u₂ 0)).mp (hBox w₁ w₂ (u₁ 0) (u₂ 0)
        ((F.sortLe_dual w₁ w₂).mp hw) ((F.sortLe_dual (u₂ 0) (u₁ 0)).mp (hu 0))
        ((F.RBox_iff w₁ (u₁ 0)).mpr hrel))
    · rw [impArgs_eq_tuple u₁] at hrel; rw [impArgs_eq_tuple u₂]
      exact (F.TImp_iff w₂ (u₂ 0) (u₂ 1)).mp (hImp w₁ w₂ (u₁ 0) (u₂ 0) (u₁ 1) (u₂ 1)
        ((F.sortLe_dual w₁ w₂).mp hw) ((F.sortLe_one (u₂ 0) (u₁ 0)).mp (hu 0))
        ((F.sortLe_dual (u₂ 1) (u₁ 1)).mp (hu 1)) ((F.TImp_iff w₁ (u₁ 0) (u₁ 1)).mpr hrel))
  · intro h; refine ⟨?_, ?_, ?_⟩
    · intro y₁ y₂ v₁ v₂ hy hv hR
      exact (F.RBox_iff y₂ v₂).mpr (h .box y₁ y₂ (fun _ => v₁) (fun _ => v₂)
        ((F.sortLe_dual y₁ y₂).mpr hy) (fun _ => (F.sortLe_dual v₂ v₁).mpr hv)
        ((F.RBox_iff y₁ v₁).mp hR))
    · intro z₁ z₂ x₁ x₂ hz hx hR
      exact (F.RDia_iff z₂ x₂).mpr (h .dia z₁ z₂ (fun _ => x₁) (fun _ => x₂)
        ((F.sortLe_one z₁ z₂).mpr hz) (fun _ => (F.sortLe_one x₂ x₁).mpr hx)
        ((F.RDia_iff z₁ x₁).mp hR))
    · intro y₁ y₂ x₁ x₂ v₁ v₂ hy hx hv hT
      refine (F.TImp_iff y₂ x₂ v₂).mpr (h .imp y₁ y₂
        (impArgs F.toPolarityFrame x₁ v₁) (impArgs F.toPolarityFrame x₂ v₂)
        ((F.sortLe_dual y₁ y₂).mpr hy) (fun ⟨k, _⟩ => ?_) ((F.TImp_iff y₁ x₁ v₁).mp hT))
      match k with
      | 0 => exact (F.sortLe_one x₂ x₁).mpr hx
      | 1 => exact (F.sortLe_dual v₂ v₁).mpr hv

/-- Axiom `(F3)` of Table `refined frames axioms`: every section `R_j u` of `R_□`, `R_◇`, and `T`
is a principal closed element `Γ w`. -/
def AxiomF3 : Prop :=
  (∀ v : F.ZDual, ∃ w : F.ZDual, ∀ y : F.ZDual, F.RBox y v ↔ F.leDual w y) ∧
  (∀ x : F.Z₁, ∃ w : F.Z₁, ∀ z : F.Z₁, F.RDia z x ↔ F.le₁ w z) ∧
  (∀ (x : F.Z₁) (v : F.ZDual), ∃ w : F.ZDual, ∀ y : F.ZDual, F.TImp y x v ↔ F.leDual w y)
theorem axiomF3_iff :
    F.AxiomF3 ↔
      (∀ v : F.ZDual, ∃ w : F.ZDual, ∀ y : F.ZDual, F.RBox y v ↔ F.leDual w y) ∧
      (∀ x : F.Z₁, ∃ w : F.Z₁, ∀ z : F.Z₁, F.RDia z x ↔ F.le₁ w z) ∧
      (∀ (x : F.Z₁) (v : F.ZDual), ∃ w : F.ZDual, ∀ y : F.ZDual, F.TImp y x v ↔ F.leDual w y) :=
  Iff.rfl

/-- Set-equality formulation of `(F3)` in terms of principal closed elements `Γ w`. -/
theorem axiomF3_iff_extent_gamma :
    F.AxiomF3 ↔
      (∀ v : F.ZDual, ∃ w : F.ZDual, {y | F.RBox y v} = (F.gammaDual w).extent) ∧
      (∀ x : F.Z₁, ∃ w : F.Z₁, {z | F.RDia z x} = (F.gamma₁ w).extent) ∧
      (∀ (x : F.Z₁) (v : F.ZDual),
        ∃ w : F.ZDual, {y | F.TImp y x v} = (F.gammaDual w).extent) := by
  simp only [axiomF3_iff, Set.ext_iff, Set.mem_ofPred_eq, PolarityFrame.mem_gammaDual_iff,
    PolarityFrame.mem_gamma₁_iff]

/-- Equivalence of `(F3)` with the generic sorted-relation closedness condition over all
`j : ModalOp`. -/
theorem axiomF3_iff_rel :
    F.AxiomF3 ↔ ∀ (j : ModalOp)
      (u : (k : Fin (modalSimType j).arity) → F.SortCarrier ((modalSimType j).input k)),
      ∃ w : F.SortCarrier (modalSimType j).output,
        {p | F.rel j p u} = (F.gammaSort (modalSimType j).output w).extent := by
  rw [F.axiomF3_iff_extent_gamma]; constructor
  · rintro ⟨hBox, hDia, hImp⟩ j u; cases j
    · rcases hDia (u 0) with ⟨w, hw⟩; refine ⟨w, Set.ext fun z => ?_⟩
      rw [Set.mem_ofPred_eq, fun_fin1_eq u, ← F.RDia_iff z (u 0), PolarityFrame.gammaSort_one]
      exact Set.ext_iff.mp hw z
    · rcases hBox (u 0) with ⟨w, hw⟩; refine ⟨w, Set.ext fun y => ?_⟩
      rw [Set.mem_ofPred_eq, fun_fin1_eq u, ← F.RBox_iff y (u 0), PolarityFrame.gammaSort_dual]
      exact Set.ext_iff.mp hw y
    · rcases hImp (u 0) (u 1) with ⟨w, hw⟩; refine ⟨w, Set.ext fun y => ?_⟩
      rw [Set.mem_ofPred_eq, impArgs_eq_tuple u, ← F.TImp_iff y (u 0) (u 1),
        PolarityFrame.gammaSort_dual]
      exact Set.ext_iff.mp hw y
  · intro h; refine ⟨?_, ?_, ?_⟩
    · intro v; rcases h .box (fun _ => v) with ⟨w, hw⟩; refine ⟨w, Set.ext fun y => ?_⟩
      rw [Set.mem_ofPred_eq, F.RBox_iff]
      simpa only [Set.mem_ofPred_eq, PolarityFrame.gammaSort_dual] using Set.ext_iff.mp hw y
    · intro x; rcases h .dia (fun _ => x) with ⟨w, hw⟩; refine ⟨w, Set.ext fun z => ?_⟩
      rw [Set.mem_ofPred_eq, F.RDia_iff]
      simpa only [Set.mem_ofPred_eq, PolarityFrame.gammaSort_one] using Set.ext_iff.mp hw z
    · intro x v; rcases h .imp (impArgs F.toPolarityFrame x v) with ⟨w, hw⟩
      refine ⟨w, Set.ext fun y => ?_⟩; rw [Set.mem_ofPred_eq, F.TImp_iff]
      simpa only [Set.mem_ofPred_eq, PolarityFrame.gammaSort_dual] using Set.ext_iff.mp hw y

/-- Axiom `(F4)` of Table `refined frames axioms`: every frame relation `R_j` is smooth. -/
def AxiomF4 : Prop := ∀ j : ModalOp, IsSmooth (F.rel j)
theorem axiomF4_iff : F.AxiomF4 ↔ ∀ j : ModalOp, IsSmooth (F.rel j) := Iff.rfl
/-- Every `ModalFrame` satisfies `(F4)`. -/
theorem axiomF4_holds : F.AxiomF4 := F.smooth

/-- Axiom `(F5)` of Table `refined frames axioms`: for each `x ∈ Z₁`, the section `S^{11}_□ x`
is a principal closed element `Γ w` of `𝒢(Z₁)`. -/
def AxiomF5 : Prop := ∀ x : F.Z₁, ∃ w : F.Z₁, ∀ z : F.Z₁, F.S11Box z x ↔ F.le₁ w z
theorem axiomF5_iff :
    F.AxiomF5 ↔ ∀ x : F.Z₁, ∃ w : F.Z₁, ∀ z : F.Z₁, F.S11Box z x ↔ F.le₁ w z := Iff.rfl
/-- Set-equality formulation of `(F5)`: `{z | z S^{11}_□ x} = (Γ w).extent`. -/
theorem axiomF5_iff_extent_gamma₁ :
    F.AxiomF5 ↔ ∀ x : F.Z₁, ∃ w : F.Z₁, {z : F.Z₁ | F.S11Box z x} = (F.gamma₁ w).extent := by
  simp only [axiomF5_iff, Set.ext_iff, Set.mem_ofPred_eq, PolarityFrame.mem_gamma₁_iff]
/-- Algebraic formulation of `(F5)`: `⊞ (Γ x) = Γ w` for some `w ∈ Z₁`. -/
theorem axiomF5_iff_boxOp_gamma₁ :
    F.AxiomF5 ↔ ∀ x : F.Z₁, ∃ w : F.Z₁, F.boxOp (F.gamma₁ x) = F.gamma₁ w := by
  simp only [axiomF5_iff, Concept.ext_iff, Set.ext_iff, ← F.s11Box_iff_mem_boxOp_gamma₁,
    PolarityFrame.mem_gamma₁_iff]

/-- Axiom `(F6)` of Table `refined frames axioms` (restricted join-distributivity of `⊞`):
for every stable set `A`, `⊞ (⋁_{x ∈ A} Γ x) ≤ ⋁_{x ∈ A} ⊞ (Γ x)`. -/
def AxiomF6 : Prop :=
  ∀ A : StableSet F.toPolarityFrame,
    F.boxOp (⨆ x ∈ A.extent, F.gamma₁ x) ≤ ⨆ x ∈ A.extent, F.boxOp (F.gamma₁ x)
theorem axiomF6_iff :
    F.AxiomF6 ↔ ∀ A : StableSet F.toPolarityFrame,
      F.boxOp (⨆ x ∈ A.extent, F.gamma₁ x) ≤ ⨆ x ∈ A.extent, F.boxOp (F.gamma₁ x) := Iff.rfl
/-- Axiom `(F6)` is equivalent to `⊞^u A ≤ ⊞^ℓ A` for every stable set `A`. -/
theorem axiomF6_iff_upperBox_le_lowerBox :
    F.AxiomF6 ↔ ∀ A : StableSet F.toPolarityFrame, F.upperBox A ≤ F.lowerBox A := by
  rw [axiomF6_iff]; refine forall_congr' fun A => ?_
  rw [← F.toPolarityFrame.eq_biSup_gamma₁ A, upperBox_apply, lowerBox_apply]
  simp only [lowerBoxGamma_apply]
/-- Axiom `(F6)` is equivalent to equality `⊞ A = ⊞^ℓ A` for every stable set `A`. -/
theorem axiomF6_iff_boxOp_eq_lowerBox :
    F.AxiomF6 ↔ ∀ A : StableSet F.toPolarityFrame, F.boxOp A = F.lowerBox A := by
  rw [F.axiomF6_iff_upperBox_le_lowerBox]
  exact ⟨fun h A => le_antisymm (h A) (F.lowerBox_le_boxOp A),
    fun h A => by rw [upperBox_apply, h]⟩
/-- Axiom `(F6)` is equivalent to equality `⊞^u A = ⊞^ℓ A` for every stable set `A`. -/
theorem axiomF6_iff_upperBox_eq_lowerBox :
    F.AxiomF6 ↔ ∀ A : StableSet F.toPolarityFrame, F.upperBox A = F.lowerBox A := by
  simp only [F.axiomF6_iff_boxOp_eq_lowerBox, upperBox_apply]

/-- Under `(F6)`, `lowerBox` coincides with the full lower MacNeille extension of `⊞` over `Q`. -/
theorem lowerBox_eq_macNeille_lower_of_axiomF6 (h6 : F.AxiomF6)
    (A : StableSet F.toPolarityFrame) :
    F.lowerBox A =
      ⨆ q ∈ ((intermediateMacNeilleIso F.toPolarityFrame).symm A).left, F.boxOp q.1 := by
  rw [intermediateMacNeilleIso_symm_left]; apply le_antisymm
  · rw [F.lowerBox_eq_biSup_boxOp_gamma_le]
    exact iSup₂_le fun x hx =>
      le_iSup₂_of_le ⟨F.gamma₁ x, F.isIntermediateElem_gamma₁ x⟩ hx le_rfl
  · refine iSup₂_le fun q hq => ?_
    rw [← (F.axiomF6_iff_boxOp_eq_lowerBox.mp h6 A)]; exact F.boxOp_mono hq

/-- A modal frame is pre-refined if it satisfies axioms `(F1)`–`(F4)` of Table
`refined frames axioms` (`(F1)` and `(F4)` already hold for every `ModalFrame`). -/
def IsPreRefinedFrame : Prop := F.AxiomF2 ∧ F.AxiomF3
theorem isPreRefinedFrame_iff : F.IsPreRefinedFrame ↔ F.AxiomF2 ∧ F.AxiomF3 := Iff.rfl
/-- Equivalence of `IsPreRefinedFrame` with the explicit conjunction of `(F1)`–`(F4)`. -/
theorem isPreRefinedFrame_iff_F1_to_F4 :
    F.IsPreRefinedFrame ↔ F.AxiomF1 ∧ F.AxiomF2 ∧ F.AxiomF3 ∧ F.AxiomF4 :=
  ⟨fun ⟨h2, h3⟩ => ⟨F.axiomF1_holds, h2, h3, F.axiomF4_holds⟩, fun ⟨_, h2, h3, _⟩ => ⟨h2, h3⟩⟩
/-- Projection to axiom `(F2)` from `IsPreRefinedFrame`. -/
theorem IsPreRefinedFrame.axiomF2 {F : ModalFrame.{u}} (h : F.IsPreRefinedFrame) :
    F.AxiomF2 := h.1
/-- Projection to axiom `(F3)` from `IsPreRefinedFrame`. -/
theorem IsPreRefinedFrame.axiomF3 {F : ModalFrame.{u}} (h : F.IsPreRefinedFrame) :
    F.AxiomF3 := h.2

/-- A modal frame is refined if it satisfies all axioms `(F1)`–`(F6)` of Table
`refined frames axioms`. -/
def IsRefinedFrame : Prop := F.IsPreRefinedFrame ∧ F.AxiomF5 ∧ F.AxiomF6
theorem isRefinedFrame_iff :
    F.IsRefinedFrame ↔ F.IsPreRefinedFrame ∧ F.AxiomF5 ∧ F.AxiomF6 := Iff.rfl
/-- Equivalence of `IsRefinedFrame` with the explicit conjunction of `(F1)`–`(F6)`. -/
theorem isRefinedFrame_iff_F1_to_F6 :
    F.IsRefinedFrame ↔
      F.AxiomF1 ∧ F.AxiomF2 ∧ F.AxiomF3 ∧ F.AxiomF4 ∧ F.AxiomF5 ∧ F.AxiomF6 :=
  ⟨fun ⟨⟨h2, h3⟩, h5, h6⟩ => ⟨F.axiomF1_holds, h2, h3, F.axiomF4_holds, h5, h6⟩,
   fun ⟨_, h2, h3, _, h5, h6⟩ => ⟨⟨h2, h3⟩, h5, h6⟩⟩
/-- Projection to `IsPreRefinedFrame` from `IsRefinedFrame`. -/
theorem IsRefinedFrame.isPreRefined {F : ModalFrame.{u}} (hr : F.IsRefinedFrame) :
    F.IsPreRefinedFrame := hr.1
/-- Projection to axiom `(F5)` from `IsRefinedFrame`. -/
theorem IsRefinedFrame.axiomF5 {F : ModalFrame.{u}} (hr : F.IsRefinedFrame) : F.AxiomF5 := hr.2.1
/-- Projection to axiom `(F6)` from `IsRefinedFrame`. -/
theorem IsRefinedFrame.axiomF6 {F : ModalFrame.{u}} (hr : F.IsRefinedFrame) : F.AxiomF6 := hr.2.2

/-! ### Point operators (Definition `point operators defn`) -/

/-- Point operator `▷ : Z₁ × Z∂ → Z∂` for implication: `v T x y ↔ x ▷ y ⪯ v`. -/
noncomputable def ptImp (h : F.IsPreRefinedFrame) (x : F.Z₁) (y : F.ZDual) : F.ZDual :=
  Classical.choose (h.axiomF3.2.2 x y)
/-- Equation `point ops and relations` for `T`: `v T x y ↔ x ▷ y ⪯ v`. -/
theorem tImp_iff_leDual_ptImp (h : F.IsPreRefinedFrame) (v : F.ZDual) (x : F.Z₁) (y : F.ZDual) :
    F.TImp v x y ↔ F.leDual (F.ptImp h x y) v := Classical.choose_spec (h.axiomF3.2.2 x y) v
/-- Uniqueness characterization of `ptImp` via separation `(F1)`. -/
theorem ptImp_eq_iff (h : F.IsPreRefinedFrame) (x : F.Z₁) (y w : F.ZDual) :
    F.ptImp h x y = w ↔ ∀ v : F.ZDual, F.TImp v x y ↔ F.leDual w v := by
  refine ⟨fun heq v => heq ▸ F.tImp_iff_leDual_ptImp h v x y, fun hw => ?_⟩
  exact F.separated.antisymmDual
    ((F.tImp_iff_leDual_ptImp h w x y).mp ((hw w).mpr (F.leDual_refl w)))
    ((hw (F.ptImp h x y)).mp ((F.tImp_iff_leDual_ptImp h _ x y).mpr (F.leDual_refl _)))
/-- Section equality for `T`: `{v | v T x y} = (Γ (x ▷ y)).extent`. -/
theorem setOf_tImp_eq_extent_gammaDual (h : F.IsPreRefinedFrame) (x : F.Z₁) (y : F.ZDual) :
    {v : F.ZDual | F.TImp v x y} = (F.gammaDual (F.ptImp h x y)).extent :=
  Set.ext fun v => (F.tImp_iff_leDual_ptImp h v x y).trans (F.mem_gammaDual_iff _ v).symm
/-- Self-membership for `ptImp`: `(x ▷ y) T x y`. -/
theorem tImp_ptImp_self (h : F.IsPreRefinedFrame) (x : F.Z₁) (y : F.ZDual) :
    F.TImp (F.ptImp h x y) x y := (F.tImp_iff_leDual_ptImp h _ x y).mpr (F.leDual_refl _)
/-- Monotonicity of `ptImp` in both arguments. -/
theorem ptImp_mono (h : F.IsPreRefinedFrame) {x₁ x₂ : F.Z₁} {y₁ y₂ : F.ZDual}
    (hx : F.le₁ x₁ x₂) (hy : F.leDual y₁ y₂) :
    F.leDual (F.ptImp h x₁ y₁) (F.ptImp h x₂ y₂) :=
  (F.tImp_iff_leDual_ptImp h (F.ptImp h x₂ y₂) x₁ y₁).mp <|
    h.axiomF2.2.2 _ _ x₂ x₁ y₂ y₁ (F.leDual_refl _) hx hy (F.tImp_ptImp_self h x₂ y₂)

/-- Dual-sort point operator `⊟ : Z∂ → Z∂` for necessity: `v R_□ y ↔ ⊟ y ⪯ v`. -/
noncomputable def ptBoxDual (h : F.IsPreRefinedFrame) (y : F.ZDual) : F.ZDual :=
  Classical.choose (h.axiomF3.1 y)
/-- Equation `point ops and relations` for `R_□`: `v R_□ y ↔ ⊟ y ⪯ v`. -/
theorem rBox_iff_leDual_ptBoxDual (h : F.IsPreRefinedFrame) (v y : F.ZDual) :
    F.RBox v y ↔ F.leDual (F.ptBoxDual h y) v := Classical.choose_spec (h.axiomF3.1 y) v
/-- Uniqueness characterization of `ptBoxDual` via separation `(F1)`. -/
theorem ptBoxDual_eq_iff (h : F.IsPreRefinedFrame) (y w : F.ZDual) :
    F.ptBoxDual h y = w ↔ ∀ v : F.ZDual, F.RBox v y ↔ F.leDual w v := by
  refine ⟨fun heq v => heq ▸ F.rBox_iff_leDual_ptBoxDual h v y, fun hw => ?_⟩
  exact F.separated.antisymmDual
    ((F.rBox_iff_leDual_ptBoxDual h w y).mp ((hw w).mpr (F.leDual_refl w)))
    ((hw (F.ptBoxDual h y)).mp ((F.rBox_iff_leDual_ptBoxDual h _ y).mpr (F.leDual_refl _)))
/-- Section equality for `R_□`: `{v | v R_□ y} = (Γ (⊟ y)).extent`. -/
theorem setOf_rBox_eq_extent_gammaDual (h : F.IsPreRefinedFrame) (y : F.ZDual) :
    {v : F.ZDual | F.RBox v y} = (F.gammaDual (F.ptBoxDual h y)).extent :=
  Set.ext fun v => (F.rBox_iff_leDual_ptBoxDual h v y).trans (F.mem_gammaDual_iff _ v).symm
/-- Self-membership for `ptBoxDual`: `(⊟ y) R_□ y`. -/
theorem rBox_ptBoxDual_self (h : F.IsPreRefinedFrame) (y : F.ZDual) :
    F.RBox (F.ptBoxDual h y) y := (F.rBox_iff_leDual_ptBoxDual h _ y).mpr (F.leDual_refl _)
/-- Monotonicity of `ptBoxDual` with respect to `leDual`. -/
theorem ptBoxDual_mono (h : F.IsPreRefinedFrame) {y₁ y₂ : F.ZDual} (hy : F.leDual y₁ y₂) :
    F.leDual (F.ptBoxDual h y₁) (F.ptBoxDual h y₂) :=
  (F.rBox_iff_leDual_ptBoxDual h (F.ptBoxDual h y₂) y₁).mp <|
    h.axiomF2.1 _ _ y₂ y₁ (F.leDual_refl _) hy (F.rBox_ptBoxDual_self h y₂)

/-- Point operator `◊ : Z₁ → Z₁` for possibility: `z R_◇ x ↔ ◊ x ⪯ z`. -/
noncomputable def ptDia (h : F.IsPreRefinedFrame) (x : F.Z₁) : F.Z₁ :=
  Classical.choose (h.axiomF3.2.1 x)
/-- Equation `point ops and relations` for `R_◇`: `z R_◇ x ↔ ◊ x ⪯ z`. -/
theorem rDia_iff_le₁_ptDia (h : F.IsPreRefinedFrame) (z x : F.Z₁) :
    F.RDia z x ↔ F.le₁ (F.ptDia h x) z := Classical.choose_spec (h.axiomF3.2.1 x) z
/-- Uniqueness characterization of `ptDia` via separation `(F1)`. -/
theorem ptDia_eq_iff (h : F.IsPreRefinedFrame) (x w : F.Z₁) :
    F.ptDia h x = w ↔ ∀ z : F.Z₁, F.RDia z x ↔ F.le₁ w z := by
  refine ⟨fun heq z => heq ▸ F.rDia_iff_le₁_ptDia h z x, fun hw => ?_⟩
  exact F.separated.antisymm₁
    ((F.rDia_iff_le₁_ptDia h w x).mp ((hw w).mpr (F.le₁_refl w)))
    ((hw (F.ptDia h x)).mp ((F.rDia_iff_le₁_ptDia h _ x).mpr (F.le₁_refl _)))
/-- Section equality for `R_◇`: `{z | z R_◇ x} = (Γ (◊ x)).extent`. -/
theorem setOf_rDia_eq_extent_gamma₁ (h : F.IsPreRefinedFrame) (x : F.Z₁) :
    {z : F.Z₁ | F.RDia z x} = (F.gamma₁ (F.ptDia h x)).extent :=
  Set.ext fun z => (F.rDia_iff_le₁_ptDia h z x).trans (F.mem_gamma₁_iff _ z).symm
/-- Self-membership for `ptDia`: `(◊ x) R_◇ x`. -/
theorem rDia_ptDia_self (h : F.IsPreRefinedFrame) (x : F.Z₁) : F.RDia (F.ptDia h x) x :=
  (F.rDia_iff_le₁_ptDia h _ x).mpr (F.le₁_refl _)
/-- Monotonicity of `ptDia` with respect to `le₁`. -/
theorem ptDia_mono (h : F.IsPreRefinedFrame) {x₁ x₂ : F.Z₁} (hx : F.le₁ x₁ x₂) :
    F.le₁ (F.ptDia h x₁) (F.ptDia h x₂) :=
  (F.rDia_iff_le₁_ptDia h (F.ptDia h x₂) x₁).mp <|
    h.axiomF2.2.1 _ _ x₂ x₁ (F.le₁_refl _) hx (F.rDia_ptDia_self h x₂)

/-- First-sort point operator `⊟ : Z₁ → Z₁` for necessity under `(F5)`:
`z S^{11}_□ x ↔ ⊟ x ⪯ z`. -/
noncomputable def ptBox₁ (h5 : F.AxiomF5) (x : F.Z₁) : F.Z₁ := Classical.choose (h5 x)
/-- Specification of `ptBox₁`: `z S^{11}_□ x ↔ ⊟ x ⪯ z`. -/
theorem s11Box_iff_le₁_ptBox₁ (h5 : F.AxiomF5) (z x : F.Z₁) :
    F.S11Box z x ↔ F.le₁ (F.ptBox₁ h5 x) z := Classical.choose_spec (h5 x) z
/-- Uniqueness characterization of `ptBox₁` via separation `(F1)`. -/
theorem ptBox₁_eq_iff (h5 : F.AxiomF5) (x w : F.Z₁) :
    F.ptBox₁ h5 x = w ↔ ∀ z : F.Z₁, F.S11Box z x ↔ F.le₁ w z := by
  refine ⟨fun heq z => heq ▸ F.s11Box_iff_le₁_ptBox₁ h5 z x, fun hw => ?_⟩
  exact F.separated.antisymm₁
    ((F.s11Box_iff_le₁_ptBox₁ h5 w x).mp ((hw w).mpr (F.le₁_refl w)))
    ((hw (F.ptBox₁ h5 x)).mp ((F.s11Box_iff_le₁_ptBox₁ h5 _ x).mpr (F.le₁_refl _)))
/-- Section equality for `S^{11}_□`: `{z | z S^{11}_□ x} = (Γ (⊟ x)).extent`. -/
theorem setOf_s11Box_eq_extent_gamma₁ (h5 : F.AxiomF5) (x : F.Z₁) :
    {z : F.Z₁ | F.S11Box z x} = (F.gamma₁ (F.ptBox₁ h5 x)).extent :=
  Set.ext fun z => (F.s11Box_iff_le₁_ptBox₁ h5 z x).trans (F.mem_gamma₁_iff _ z).symm
/-- Self-membership for `ptBox₁`: `(⊟ x) S^{11}_□ x`. -/
theorem s11Box_ptBox₁_self (h5 : F.AxiomF5) (x : F.Z₁) : F.S11Box (F.ptBox₁ h5 x) x :=
  (F.s11Box_iff_le₁_ptBox₁ h5 _ x).mpr (F.le₁_refl _)
/-- Monotonicity of `ptBox₁` with respect to `le₁`. -/
theorem ptBox₁_mono (h5 : F.AxiomF5) {x₁ x₂ : F.Z₁} (hx : F.le₁ x₁ x₂) :
    F.le₁ (F.ptBox₁ h5 x₁) (F.ptBox₁ h5 x₂) :=
  (F.s11Box_iff_le₁_ptBox₁ h5 (F.ptBox₁ h5 x₂) x₁).mp <|
    F.s11Box_anti_right hx (F.s11Box_ptBox₁_self h5 x₂)

/-! ### Dual-relation and intermediate-element identities for point operators -/

/-- Dual implication relation in terms of `ptImp`: `u T' x y ↔ u ⊥ (x ▷ y)`. -/
theorem tPrime_iff_upv_ptImp (h : F.IsPreRefinedFrame) (u x : F.Z₁) (y : F.ZDual) :
    F.TPrime u x y ↔ F.upv u (F.ptImp h x y) := by
  rw [F.TPrime_iff]
  exact ⟨fun hT => hT _ (F.tImp_ptImp_self h x y), fun hupv v hv =>
    F.upv_mono (F.le₁_refl u) ((F.tImp_iff_leDual_ptImp h v x y).mp hv) hupv⟩

/-- Complex implication on intermediate elements: `Γ x ⇒ {y}' = {x ▷ y}'`. -/
theorem impOp_gamma₁_open₁_eq (h : F.IsPreRefinedFrame) (x : F.Z₁) (y : F.ZDual) :
    F.impOp (F.gamma₁ x) (F.open₁ y) = F.open₁ (F.ptImp h x y) :=
  Concept.ext <| Set.ext fun u => by
    rw [F.mem_impOp_gamma_open_iff, PolarityFrame.mem_open₁_iff, F.tPrime_iff_upv_ptImp h]

/-- Dual box relation in terms of `ptBoxDual`: `u R'_□ v ↔ u ⊥ (⊟ v)`. -/
theorem rBoxPrime_iff_upv_ptBoxDual (h : F.IsPreRefinedFrame) (u : F.Z₁) (v : F.ZDual) :
    F.RBoxPrime u v ↔ F.upv u (F.ptBoxDual h v) := by
  rw [F.RBoxPrime_iff]
  exact ⟨fun hR => hR _ (F.rBox_ptBoxDual_self h v), fun hupv y hy =>
    F.upv_mono (F.le₁_refl u) ((F.rBox_iff_leDual_ptBoxDual h y v).mp hy) hupv⟩

/-- Double dual box relation in terms of `ptBoxDual`: `x R''_□ z ↔ ∀ v, x ⊥ (⊟ v) → z ⊥ v`. -/
theorem rBoxDoublePrime_iff_ptBoxDual (h : F.IsPreRefinedFrame) (x z : F.Z₁) :
    F.RBoxDoublePrime x z ↔ ∀ v : F.ZDual, F.upv x (F.ptBoxDual h v) → F.upv z v := by
  simp only [F.RBoxDoublePrime_iff, F.rBoxPrime_iff_upv_ptBoxDual h]

/-- Complex box on principal open elements: `⊞ ({y}') = {⊟ y}'`. -/
theorem boxOp_open₁_eq (h : F.IsPreRefinedFrame) (y : F.ZDual) :
    F.boxOp (F.open₁ y) = F.open₁ (F.ptBoxDual h y) := by
  apply Concept.ext; ext z
  rw [F.extent_boxOp_eq_lowerPolar_boxImgOp, mem_lowerPolar_iff, PolarityFrame.mem_open₁_iff]
  constructor
  · intro hz
    exact (F.rBoxPrime_iff_upv_ptBoxDual h z y).mp <| (F.RBoxPrime_iff z y).mpr fun w hw =>
      hz ((F.mem_boxImgOp_iff _ w).mpr
        ⟨y, (F.mem_intent_open₁_iff y y).mpr (F.leDual_refl y), hw⟩)
  · intro hupv w hw
    rcases (F.mem_boxImgOp_iff _ w).mp hw with ⟨v, hv, hR⟩
    rw [PolarityFrame.mem_intent_open₁_iff] at hv
    exact (F.RBoxPrime_iff z v).mp ((F.rBoxPrime_iff_upv_ptBoxDual h z v).mpr
      (F.upv_mono (F.le₁_refl z) (F.ptBoxDual_mono h hv) hupv)) w hR

/-- Complex box on principal closed elements under `(F5)`: `⊞ (Γ x) = Γ (⊟ x)`. -/
theorem boxOp_gamma₁_eq (h5 : F.AxiomF5) (x : F.Z₁) :
    F.boxOp (F.gamma₁ x) = F.gamma₁ (F.ptBox₁ h5 x) :=
  Concept.ext <| Set.ext fun z => by
    rw [← F.s11Box_iff_mem_boxOp_gamma₁, F.s11Box_iff_le₁_ptBox₁ h5, PolarityFrame.mem_gamma₁_iff]

/-- Dual diamond relation in terms of `ptDia`: `y R'_◇ z ↔ (◊ z) ⊥ y`. -/
theorem rDiaPrime_iff_upv_ptDia (h : F.IsPreRefinedFrame) (y : F.ZDual) (z : F.Z₁) :
    F.RDiaPrime y z ↔ F.upv (F.ptDia h z) y := by
  rw [F.RDiaPrime_iff]
  exact ⟨fun hR => hR _ (F.rDia_ptDia_self h z), fun hupv w hw =>
    F.upv_mono ((F.rDia_iff_le₁_ptDia h w z).mp hw) (F.leDual_refl y) hupv⟩

/-- Double dual diamond relation in terms of `ptDia`: `y R''_◇ v ↔ ∀ z, (◊ z) ⊥ y → z ⊥ v`. -/
theorem rDiaDoublePrime_iff_ptDia (h : F.IsPreRefinedFrame) (y v : F.ZDual) :
    F.RDiaDoublePrime y v ↔ ∀ z : F.Z₁, F.upv (F.ptDia h z) y → F.upv z v := by
  simp only [F.RDiaDoublePrime_iff, F.rDiaPrime_iff_upv_ptDia h]

/-- Powerset diamond image of a principal closed set: `◇_◇ (Γ x) = (Γ (◊ x)).extent`. -/
theorem diaImgOp_gamma₁_eq (h : F.IsPreRefinedFrame) (x : F.Z₁) :
    F.diaImgOp (F.gamma₁ x).extent = (F.gamma₁ (F.ptDia h x)).extent := by
  ext z; rw [F.mem_diaImgOp_iff, PolarityFrame.mem_gamma₁_iff, ← F.rDia_iff_le₁_ptDia h]
  refine ⟨fun ⟨x', hx', hR⟩ => ?_, fun hR => ⟨x, F.mem_self_gamma₁ x, hR⟩⟩
  rw [PolarityFrame.mem_gamma₁_iff] at hx'
  exact h.axiomF2.2.1 z z x' x (F.le₁_refl z) hx' hR

/-- Complex diamond on principal closed elements: `⟐ (Γ x) = Γ (◊ x)`. -/
theorem diaOp_gamma₁_eq (h : F.IsPreRefinedFrame) (x : F.Z₁) :
    F.diaOp (F.gamma₁ x) = F.gamma₁ (F.ptDia h x) := by
  rw [F.diaOp_eq_ofObjects_diaImgOp, F.diaImgOp_gamma₁_eq h]
  exact Concept.ext' (by rw [Concept.intent_ofObjects, Concept.upperPolar_extent])

/-- Join expansion of `diaOp` via `ptDia`: `⟐ A = ⋁_{x ∈ A} Γ (◊ x)`. -/
theorem diaOp_eq_biSup_ptDia (h : F.IsPreRefinedFrame) (A : StableSet F.toPolarityFrame) :
    F.diaOp A = ⨆ x ∈ A.extent, F.gamma₁ (F.ptDia h x) := by
  conv_lhs => rw [F.toPolarityFrame.eq_biSup_gamma₁ A]
  simp only [F.diaOp_iSup, F.diaOp_gamma₁_eq h]

/-- Meet expansion of `boxOp` via `ptBoxDual`: `⊞ C = ⋂_{y ∈ C'} {⊟ y}'`. -/
theorem boxOp_eq_biInf_ptBoxDual (h : F.IsPreRefinedFrame) (C : StableSet F.toPolarityFrame) :
    F.boxOp C = ⨅ y ∈ C.intent, F.open₁ (F.ptBoxDual h y) := by
  conv_lhs => rw [F.toPolarityFrame.eq_biInf_open₁ C]
  simp only [F.boxOp_iInf, F.boxOp_open₁_eq h]

/-- Join expansion of `lowerBox` via `ptBox₁` under `(F5)`: `⊞^ℓ A = ⋁_{x ∈ A} Γ (⊟ x)`. -/
theorem lowerBox_eq_biSup_ptBox₁ (h5 : F.AxiomF5) (A : StableSet F.toPolarityFrame) :
    F.lowerBox A = ⨆ x ∈ A.extent, F.gamma₁ (F.ptBox₁ h5 x) := by
  rw [F.lowerBox_apply]; simp only [F.lowerBoxGamma_apply, F.boxOp_gamma₁_eq h5]

/-- Join expansion of `boxOp` via `ptBox₁` in a refined frame: `⊞ A = ⋁_{x ∈ A} Γ (⊟ x)`. -/
theorem boxOp_eq_biSup_ptBox₁ (hr : F.IsRefinedFrame) (A : StableSet F.toPolarityFrame) :
    F.boxOp A = ⨆ x ∈ A.extent, F.gamma₁ (F.ptBox₁ hr.axiomF5 x) := by
  rw [F.axiomF6_iff_boxOp_eq_lowerBox.mp hr.axiomF6 A, F.lowerBox_eq_biSup_ptBox₁ hr.axiomF5]
end RefinedFrames

/-! ### K-frames and Proposition `K-prop` -/

section KFrames
variable (F : ModalFrame.{u})

/-- Axiom `(FK)` of Definition `K-frames defn`:
`∀ x ∈ Z₁, ∀ y, v, w ∈ Z∂, (v T (⊟ x) (⊟ y) ∧ w ⪯ x ▷ y) → v R_□ w`. -/
def AxiomFK (hr : F.IsRefinedFrame) : Prop :=
  ∀ (x : F.Z₁) (y v w : F.ZDual),
    F.TImp v (F.ptBox₁ hr.axiomF5 x) (F.ptBoxDual hr.isPreRefined y) ∧
      F.leDual w (F.ptImp hr.isPreRefined x y) → F.RBox v w
theorem axiomFK_iff (hr : F.IsRefinedFrame) :
    F.AxiomFK hr ↔
      ∀ (x : F.Z₁) (y v w : F.ZDual),
        F.TImp v (F.ptBox₁ hr.axiomF5 x) (F.ptBoxDual hr.isPreRefined y) ∧
          F.leDual w (F.ptImp hr.isPreRefined x y) → F.RBox v w := Iff.rfl

/-- Definition `K-frames defn`: a modal frame is a K-frame if it is a refined frame satisfying
axiom `(FK)`. -/
def IsKFrame : Prop := ∃ hr : F.IsRefinedFrame, F.AxiomFK hr
theorem isKFrame_iff : F.IsKFrame ↔ ∃ hr : F.IsRefinedFrame, F.AxiomFK hr := Iff.rfl
/-- Projection to `IsRefinedFrame` from `IsKFrame`. -/
theorem IsKFrame.isRefined {F : ModalFrame.{u}} (hK : F.IsKFrame) : F.IsRefinedFrame := hK.1
/-- Projection to `AxiomFK` from `IsKFrame`. -/
theorem IsKFrame.axiomFK {F : ModalFrame.{u}} (hK : F.IsKFrame) : F.AxiomFK hK.isRefined := hK.2

/-- Axiom `(FK)` is equivalent to the point inequality `⊟ (x ▷ y) ⪯ (⊟ x) ▷ (⊟ y)`. -/
theorem axiomFK_iff_ptBoxDual_ptImp_le (hr : F.IsRefinedFrame) :
    F.AxiomFK hr ↔
      ∀ (x : F.Z₁) (y : F.ZDual),
        F.leDual (F.ptBoxDual hr.isPreRefined (F.ptImp hr.isPreRefined x y))
          (F.ptImp hr.isPreRefined (F.ptBox₁ hr.axiomF5 x) (F.ptBoxDual hr.isPreRefined y)) := by
  constructor
  · intro hFK x y
    exact (F.rBox_iff_leDual_ptBoxDual hr.isPreRefined _ _).mp <|
      hFK x y (F.ptImp hr.isPreRefined (F.ptBox₁ hr.axiomF5 x) (F.ptBoxDual hr.isPreRefined y))
        (F.ptImp hr.isPreRefined x y) ⟨F.tImp_ptImp_self hr.isPreRefined _ _, F.leDual_refl _⟩
  · rintro hle x y v w ⟨hT, hw⟩
    rw [F.rBox_iff_leDual_ptBoxDual hr.isPreRefined]
    exact F.leDual_trans (F.ptBoxDual_mono hr.isPreRefined hw)
      (F.leDual_trans (hle x y) ((F.tImp_iff_leDual_ptImp hr.isPreRefined _ _ _).mp hT))

/-- Axiom `(FK)` is equivalent to the K-inclusion in the intermediate structure:
`⊞ (Γ x ⇒ {y}') ≤ ⊞ (Γ x) ⇒ ⊞ ({y}')`. -/
theorem axiomFK_iff_intermediate_K (hr : F.IsRefinedFrame) :
    F.AxiomFK hr ↔
      ∀ (x : F.Z₁) (y : F.ZDual),
        F.boxOp (F.impOp (F.gamma₁ x) (F.open₁ y)) ≤
          F.impOp (F.boxOp (F.gamma₁ x)) (F.boxOp (F.open₁ y)) := by
  rw [F.axiomFK_iff_ptBoxDual_ptImp_le hr]; refine forall₂_congr fun x y => ?_
  rw [F.impOp_gamma₁_open₁_eq hr.isPreRefined, F.boxOp_open₁_eq hr.isPreRefined,
    F.boxOp_gamma₁_eq hr.axiomF5, F.boxOp_open₁_eq hr.isPreRefined,
    F.impOp_gamma₁_open₁_eq hr.isPreRefined, PolarityFrame.open₁_le_open₁_iff]

/-- Sufficiency criterion for the K-axiom: if `(K)` holds on intermediate elements `Γ x, {y}'` and
axiom `(F6)` (`⊞^u ≤ ⊞^ℓ`) holds, then `⊞ (A ⇒ C) ≤ ⊞ A ⇒ ⊞ C` for all stable sets `A, C`. -/
theorem boxOp_impOp_le_of_intermediate_K_of_axiomF6
    (hK_int : ∀ (x : F.Z₁) (y : F.ZDual),
      F.boxOp (F.impOp (F.gamma₁ x) (F.open₁ y)) ≤
        F.impOp (F.boxOp (F.gamma₁ x)) (F.boxOp (F.open₁ y)))
    (h6 : F.AxiomF6) (A C : StableSet F.toPolarityFrame) :
    F.boxOp (F.impOp A C) ≤ F.impOp (F.boxOp A) (F.boxOp C) := by
  calc
    F.boxOp (F.impOp A C)
      = F.boxOp (⨅ x ∈ A.extent, ⨅ y ∈ C.intent, F.impOp (F.gamma₁ x) (F.open₁ y)) := by
          rw [F.impOp_eq_biInf_gamma_open A C]
    _ = ⨅ x ∈ A.extent, ⨅ y ∈ C.intent, F.boxOp (F.impOp (F.gamma₁ x) (F.open₁ y)) := by
          simp only [F.boxOp_iInf]
    _ ≤ ⨅ x ∈ A.extent, ⨅ y ∈ C.intent,
          F.impOp (F.boxOp (F.gamma₁ x)) (F.boxOp (F.open₁ y)) :=
          iInf₂_mono fun x _ => iInf₂_mono fun y _ => hK_int x y
    _ = F.impOp (⨆ x ∈ A.extent, F.boxOp (F.gamma₁ x))
          (⨅ y ∈ C.intent, F.boxOp (F.open₁ y)) :=
          (F.impOp_biSup_biInf (fun x => F.boxOp (F.gamma₁ x))
            (fun y => F.boxOp (F.open₁ y))).symm
    _ = F.impOp (⨆ x ∈ A.extent, F.boxOp (F.gamma₁ x))
          (F.boxOp (⨅ y ∈ C.intent, F.open₁ y)) := by simp only [F.boxOp_iInf]
    _ ≤ F.impOp (F.boxOp (⨆ x ∈ A.extent, F.gamma₁ x)) (F.boxOp C) := by
          rw [← F.toPolarityFrame.eq_biInf_open₁ C]; exact F.impOp_anti_left (h6 A)
    _ = F.impOp (F.boxOp A) (F.boxOp C) := by rw [← F.toPolarityFrame.eq_biSup_gamma₁ A]
end KFrames

end ModalFrame

/-- Proposition `K-prop`: in any K-frame `F`, `⊞ (A ⇒ C) ≤ ⊞ A ⇒ ⊞ C` for all stable sets
`A, C`. -/
theorem k_prop {F : ModalFrame.{u}} (hK : F.IsKFrame) (A C : StableSet F.toPolarityFrame) :
    F.boxOp (F.impOp A C) ≤ F.impOp (F.boxOp A) (F.boxOp C) :=
  F.boxOp_impOp_le_of_intermediate_K_of_axiomF6
    ((F.axiomFK_iff_intermediate_K hK.isRefined).mp hK.axiomFK) hK.isRefined.axiomF6 A C

/-- The full complex implicative modal lattice of any K-frame satisfies algebraic axiom `(K)`. -/
theorem satisfiesK_of_isKFrame {F : ModalFrame.{u}} (hK : F.IsKFrame) :
    @SatisfiesK (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice := by
  let _ := F.toImplicativeModalLattice; rw [satisfiesK_iff]; intro A C
  rw [← F.boxOp_apply, ← F.boxOp_apply, ← F.impOp_apply, ← F.impOp_apply, ← F.boxOp_apply]
  exact k_prop hK A C

/-- Every K-frame validates the syntactic K-axiom `□(p₀ → p₁) ⊢ □p₀ → □p₁`. -/
theorem valid_axK_of_isKFrame {F : ModalFrame.{u}} (hK : F.IsKFrame) :
    ∀ s ∈ axK, ValidSequentInModalFrame F s.1 s.2 := by
  intro s hs
  rw [validSequentInModalFrame_iff_validSequentInAlg, ← F.toImplicativeModalLattice_toNLE]
  exact (@valid_axK_iff (StableSet F.toPolarityFrame) _ _ F.toImplicativeModalLattice).mpr
    (satisfiesK_of_isKFrame hK) s hs

/-- Soundness of the minimal distribution-free normal modal logic `K^→_{□◇}` in K-frames. -/
theorem soundness_K_modal {F : ModalFrame.{u}} (hK : F.IsKFrame)
    {φ ψ : ModalFormula} (h : Derives modalSimType axK φ ψ) :
    ValidSequentInModalFrame F φ ψ :=
  soundness_modal_ext F (valid_axK_of_isKFrame hK) h

/-! ### Counterexample to the printed single-sorted membership formula for `⟐ (Γ x)` -/

/-- Counterexample on a two-point classical Kripke K-frame (`Z₁ = Z∂ = ULift Bool`, `I = (=)`,
`R_□ = R_◇ = (=)`, `v T x y ↔ v = y`) showing that the printed single-sorted condition
`∀ y, y R''_◇ ⊆ Γ x → z ⊥ y` fails to characterize `z ∈ ⟐ (Γ x)`. -/
theorem diaOp_gamma₁_printed_formula_false :
    ∃ (R : ∀ j : ModalOp, SortedRel (classicalKripkePolarity (ULift.{u} Bool)) (modalSimType j)),
      let F : ModalFrame.{u} := classicalKripkeFrame modalSimType (ULift.{u} Bool) R
      F.IsKFrame ∧
      ∃ x z : ULift.{u} Bool,
        z ∈ (F.diaOp (F.gamma₁ x)).extent ∧
        ¬ (∀ y : ULift.{u} Bool,
          ({v : ULift.{u} Bool | F.RDiaDoublePrime y v} ⊆ (F.gamma₁ x).extent) →
            F.upv z y) := by
  let R : ∀ j : ModalOp,
      SortedRel (classicalKripkePolarity (ULift.{u} Bool)) (modalSimType j)
    | .dia => fun z u => z = u 0
    | .box => fun y u => y = u 0
    | .imp => fun y u => y = u 1
  let F : ModalFrame.{u} := classicalKripkeFrame modalSimType (ULift.{u} Bool) R
  have hRBox : ∀ y v : ULift.{u} Bool, F.RBox y v ↔ y = v := fun y v => F.RBox_iff y v
  have hRDia : ∀ z x : ULift.{u} Bool, F.RDia z x ↔ z = x := fun z x => F.RDia_iff z x
  have hTImp : ∀ (y x v : ULift.{u} Bool), F.TImp y x v ↔ y = v := fun y x v => F.TImp_iff y x v
  have hUpv : ∀ x y : ULift.{u} Bool, F.upv x y ↔ x ≠ y :=
    classicalKripkePolarity_upv (ULift.{u} Bool)
  have hBoxP : ∀ x v : ULift.{u} Bool, F.RBoxPrime x v ↔ x ≠ v := fun x v => by
    rw [F.RBoxPrime_iff]
    exact ⟨fun h hEq => (hUpv x v).mp (h v ((hRBox v v).mpr rfl)) hEq,
      fun h y hy => (hUpv x y).mpr (by rw [(hRBox y v).mp hy]; exact h)⟩
  have hBoxDP : ∀ x z : ULift.{u} Bool, F.RBoxDoublePrime x z ↔ z = x := fun x z => by
    rw [F.RBoxDoublePrime_iff]
    refine ⟨fun h => ?_, fun hEq v hv => (hUpv z v).mpr (hEq ▸ (hBoxP x v).mp hv)⟩
    by_contra hne; exact (hUpv z z).mp (h z ((hBoxP x z).mpr (Ne.symm hne))) rfl
  have hS11 : ∀ z x : ULift.{u} Bool, F.S11Box z x ↔ x = z := fun z x => by
    rw [F.S11Box_iff]
    refine ⟨fun h => (le₁_iff_eq (ULift.{u} Bool) x z).mp (h z ((hBoxDP z z).mpr rfl)),
      fun hEq w hw => (le₁_iff_eq (ULift.{u} Bool) x w).mpr (hEq.trans ((hBoxDP z w).mp hw).symm)⟩
  have hboxId : ∀ A : StableSet F.toPolarityFrame, F.boxOp A = A := fun A =>
    Concept.ext <| Set.ext fun z => by
      rw [F.mem_boxOp_iff]
      exact ⟨fun h => h z ((hBoxDP z z).mpr rfl), fun hz w hw => ((hBoxDP z w).mp hw).symm ▸ hz⟩
  have hF2 : F.AxiomF2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro y₁ y₂ v₁ v₂ hy hv hR; rw [leDual_iff_eq] at hy hv; subst hy; subst hv; exact hR
    · intro z₁ z₂ x₁ x₂ hz hx hR; rw [le₁_iff_eq] at hz hx; subst hz; subst hx; exact hR
    · intro y₁ y₂ x₁ x₂ v₁ v₂ hy hx hv hT
      rw [leDual_iff_eq] at hy hv; rw [le₁_iff_eq] at hx; subst hy; subst hx; subst hv; exact hT
  have hF3 : F.AxiomF3 := by
    refine ⟨fun v => ⟨v, fun y => ?_⟩, fun x => ⟨x, fun z => ?_⟩, fun x v => ⟨v, fun y => ?_⟩⟩
    · rw [hRBox, leDual_iff_eq, eq_comm]
    · rw [hRDia, le₁_iff_eq, eq_comm]
    · rw [hTImp, leDual_iff_eq, eq_comm]
  have hF5 : F.AxiomF5 := fun x => ⟨x, fun z => by rw [hS11, le₁_iff_eq]⟩
  have hF6 : F.AxiomF6 := fun A => by simp only [hboxId]; exact le_rfl
  have hr : F.IsRefinedFrame := ⟨⟨hF2, hF3⟩, hF5, hF6⟩
  have hFK : F.AxiomFK hr := by
    rw [F.axiomFK_iff_intermediate_K hr]; intro x y; simp only [hboxId]; exact le_rfl
  have hDiaP : ∀ y z : ULift.{u} Bool, F.RDiaPrime y z ↔ z ≠ y := fun y z => by
    rw [F.RDiaPrime_iff]
    exact ⟨fun h hEq => (hUpv z y).mp (h z ((hRDia z z).mpr rfl)) hEq,
      fun h w hw => (hUpv w y).mpr (by rw [(hRDia w z).mp hw]; exact h)⟩
  have hDiaDP : ∀ y v : ULift.{u} Bool, F.RDiaDoublePrime y v ↔ v = y := fun y v => by
    rw [F.RDiaDoublePrime_iff]
    refine ⟨fun h => ?_, fun hEq z hz => (hUpv z v).mpr (hEq ▸ (hDiaP y z).mp hz)⟩
    by_contra hne; exact (hUpv v v).mp (h v ((hDiaP y v).mpr hne)) rfl
  refine ⟨R, ⟨hr, hFK⟩, ULift.up true, ULift.up true, ?_, ?_⟩
  · rw [F.diaOp_gamma₁_eq hr.isPreRefined, PolarityFrame.mem_gamma₁_iff,
      ← F.rDia_iff_le₁_ptDia hr.isPreRefined]
    exact (hRDia _ _).mpr rfl
  · intro hprinted
    have hsub : {v : ULift.{u} Bool | F.RDiaDoublePrime (ULift.up true) v} ⊆
        (F.gamma₁ (ULift.up true)).extent := by
      intro v hv; rw [PolarityFrame.mem_gamma₁_iff, le₁_iff_eq]
      exact ((hDiaDP _ _).mp hv).symm
    exact (hUpv _ _).mp (hprinted (ULift.up true) hsub) rfl

end Papers.arxiv_2412_15736
