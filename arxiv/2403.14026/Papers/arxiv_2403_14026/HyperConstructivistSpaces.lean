module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willem Conradie, Krishna Manoorkar,
   Alessandra Palmigiano, Mattia Panettiere, "Modal reduction principles: a parametric shift to
   graphs", arXiv:2403.14026, https://arxiv.org/abs/2403.14026. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_14026.RelationalApproximation
public import Papers.arxiv_2403_14026.RelationalCompositions

/-!
# Hyper-Constructivist Approximation Spaces and Applications to Rough Set Theory

Sections 4 (lines 1610–1688), 1 (line 273), and 7 (lines 2587–2595, 2678–2745) of Willem
Conradie, Krishna Manoorkar, Alessandra Palmigiano, and Mattia Panettiere, *"Modal reduction
principles: a parametric shift to graphs"* (`arXiv:2403.14026v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_14026.HyperConstructivistApproxSpace`: hyper-constructivist approximation
  spaces ($E \subseteq R_\Box \;;_\Box\; R_{\blacksquare}$), with `IsEReflexive`, `IsESymmetric`,
  `IsETransitive`, and `IsPawlak`.
- Section 4 ALBA and relational correspondence chains for $\Box p \le \Diamond p$, and Section 7
  Kripke collapse, modal correspondences, `IsPawlak.pawlak_properties`, and
  `nonDistribPawlakSpace`.

## Source correspondence

- `MRP_graph.tex`, §4 (`\label{def:graph based approximation spaces}`, lines 1614–1674):
  `HyperConstructivistApproxSpace`, `GraphBasedFrame.IsPawlak`,
  `KripkeLFrame.forall_core_subset_preimage_iff_id_subset_comp`,
  `GraphBasedFrame.converseEdge_subset_compDia_iff_edge_subset_compBox`,
  `HyperConstructivistApproxSpace.boxConcept_le_diaConcept`.
- `MRP_graph.tex`, §7 & §1 (line 273): `HyperConstructivistApproxSpace.ofKripke`,
  `GraphBasedFrame.ofKripke_isPawlak_iff`, `GraphBasedFrame.validSequent_box_le_var_iff`,
  `GraphBasedFrame.validSequent_dia_box_le_var_iff`,
  `GraphBasedFrame.validSequent_box_le_box_box_iff`,
  `GraphBasedFrame.compBox_relBox_subset_iff_forall`,
  `HyperConstructivistApproxSpace.IsPawlak.pawlak_properties`, `nonDistribPawlakSpace`.

## Formalization Notes

- In `MRP_graph.tex` (`arXiv:2403.14026v1`, §1, line 273), the introductory table writes
  $z_3 E z_4$ instead of $z_4 E z_3$ in the correspondent of $\Box p \vdash \Box\Box p$:
  contraposing $z_3 \in E^{[1]}[R_\Box^{[0]}[\{z_1\}]]$ gives $(z_4, z_3) \in E \to
  (z_4, z_1) \in R_\Box$ (`GraphBasedFrame.compBox_relBox_subset_iff_forall`), failing with
  $z_3 E z_4$ at $(2, 0, 1)$ on `pentagonPawlakFrame`
  (`pentagonPawlakFrame_not_transposed_box_four`).
-/

public section
namespace Papers.arxiv_2403_14026
open Set ReflexiveGraph

/-! ### 1. Hyper-constructivist approximation spaces and relational subclasses -/

/-- A *hyper-constructivist* (*evidentialist*) *approximation space* is a graph-based
$\mathcal{L}$-frame satisfying $E \subseteq R_\Box \;;_\Box\; R_{\blacksquare}$. -/
@[ext] structure HyperConstructivistApproxSpace (Z : Type*) extends GraphBasedFrame Z where
  /-- Seriality condition $E \subseteq R_\Box \;;_\Box\; R_{\blacksquare}$. -/
  edge_subset_compBox_relBox_relBlackBox :
    edge ⊆ toReflexiveGraph.compBox relBox toGraphBasedFrame.relBlackBox

namespace GraphBasedFrame
section Subclasses
variable {Z : Type*} (F : GraphBasedFrame Z)
/-- $E$-reflexivity: $E \subseteq R_\Box$ and $D \subseteq R_\Diamond$. -/
def IsEReflexive : Prop := F.edge ⊆ F.relBox ∧ F.converseEdge ⊆ F.relDia
/-- $E$-symmetry on $R_{\blacksquare} \subseteq R_\Box$ and $R_{\Diamondblack}$. -/
def IsESymmetric : Prop := F.relBlackBox ⊆ F.relBox ∧ F.relBlackDia ⊆ F.relDia
/-- $E$-transitivity for $R_\Box \;;_\Box\; R_\Box$ and $R_\Diamond \;;_\Diamond\; R_\Diamond$. -/
def IsETransitive : Prop :=
  F.compBox F.relBox F.relBox ⊆ F.relBox ∧ F.compDia F.relDia F.relDia ⊆ F.relDia
/-- Pawlak condition: $E$-reflexive, $E$-symmetric, and $E$-transitive. -/
def IsPawlak : Prop := F.IsEReflexive ∧ F.IsESymmetric ∧ F.IsETransitive
lemma isEReflexive_def :
    F.IsEReflexive = (F.edge ⊆ F.relBox ∧ F.converseEdge ⊆ F.relDia) := by rfl
lemma isESymmetric_def :
    F.IsESymmetric = (F.relBlackBox ⊆ F.relBox ∧ F.relBlackDia ⊆ F.relDia) := by rfl
lemma isETransitive_def : F.IsETransitive =
    (F.compBox F.relBox F.relBox ⊆ F.relBox ∧ F.compDia F.relDia F.relDia ⊆ F.relDia) := by rfl
lemma isPawlak_def : F.IsPawlak = (F.IsEReflexive ∧ F.IsESymmetric ∧ F.IsETransitive) := by rfl
@[simp, grind =] lemma isEReflexive_iff :
    F.IsEReflexive ↔ F.edge ⊆ F.relBox ∧ F.converseEdge ⊆ F.relDia := by rw [isEReflexive_def]
@[simp, grind =] lemma isESymmetric_iff :
    F.IsESymmetric ↔ F.relBlackBox ⊆ F.relBox ∧ F.relBlackDia ⊆ F.relDia := by
  rw [isESymmetric_def]
@[simp, grind =] lemma isETransitive_iff : F.IsETransitive ↔
    F.compBox F.relBox F.relBox ⊆ F.relBox ∧ F.compDia F.relDia F.relDia ⊆ F.relDia := by
  rw [isETransitive_def]
@[simp, grind =] lemma isPawlak_iff :
    F.IsPawlak ↔ F.IsEReflexive ∧ F.IsESymmetric ∧ F.IsETransitive := by rw [isPawlak_def]
/-- Every $E$-reflexive frame satisfies $E \subseteq R_\Box \;;_\Box\; R_{\blacksquare}$. -/
theorem IsEReflexive.edge_subset_compBox_relBox_relBlackBox {F : GraphBasedFrame Z}
    (h : F.IsEReflexive) : F.edge ⊆ F.compBox F.relBox F.relBlackBox := by
  rcases F.isEReflexive_iff.mp h with ⟨hBox, hDia⟩
  exact fun ⟨a, z⟩ haz ↦ F.toReflexiveGraph.mem_compBox_iff.mpr fun ha ↦ mem_relSqLower_iff.mp ha
    (F.mem_upPolar_iff.mpr fun b hb hbz ↦ mem_relSqLower_singleton.mp hb
      (F.mem_relBlackBox_iff.mpr (hDia (F.mem_converseEdge_iff.mpr hbz)))) (hBox haz)
end Subclasses
end GraphBasedFrame

/-! ### 2. Seriality motivation, ALBA outputs, and relational equivalence chains -/

private def boxLeDiaMRP : AnalyticInductiveMRP := ⟨.var, .box .var, .var, .dia .var⟩

namespace KripkeLFrame
section Seriality
variable {W P : Type*} (X : KripkeLFrame W)
lemma validSequent_box_le_dia_iff (p : P) : X.ValidSequent (.box (.var p)) (.dia (.var p)) ↔
    ∀ S : Set W, X.relBox.core S ⊆ X.relDia.preimage S :=
  X.validSequent_toNDModalFormula_iff (.box .var) (.dia .var) p
lemma forall_core_subset_preimage_iff_alba_dia :
    (∀ S : Set W, X.relBox.core S ⊆ X.relDia.preimage S) ↔
      ∀ w : W, ({w} : Set W) ⊆ X.relDia.preimage (X.relBlackDia.preimage {w}) :=
  (X.validSequent_box_le_dia_iff ()).symm.trans
    (boxLeDiaMRP.toTypeA.validSequent_kripkeLFrame_iff X ())
lemma forall_core_subset_preimage_iff_alba_box :
    (∀ S : Set W, X.relBox.core S ⊆ X.relDia.preimage S) ↔
      ∀ w : W, X.relBox.core (X.relBlackBox.core ({w} : Set W)ᶜ) ⊆ ({w} : Set W)ᶜ :=
  (X.validSequent_box_le_dia_iff ()).symm.trans
    (boxLeDiaMRP.toTypeB.validSequent_kripkeLFrame_iff X ())
lemma alba_dia_iff_forall_exists :
    (∀ w : W, ({w} : Set W) ⊆ X.relDia.preimage (X.relBlackDia.preimage {w})) ↔
      ∀ w : W, ∃ v : W, (w, v) ∈ X.relDia ∧ (v, w) ∈ X.relBlackDia :=
  forall_congr' fun w ↦ singleton_subset_iff.trans
    ⟨fun ⟨v, hv, hwv⟩ ↦ ⟨v, hwv, by simpa using hv⟩,
      fun ⟨v, hwv, hvw⟩ ↦ ⟨v, ⟨w, mem_singleton w, hvw⟩, hwv⟩⟩
lemma alba_box_iff_forall_exists :
    (∀ w : W, X.relBox.core (X.relBlackBox.core ({w} : Set W)ᶜ) ⊆ ({w} : Set W)ᶜ) ↔
      ∀ w : W, ∃ v : W, (w, v) ∈ X.relBox ∧ (v, w) ∈ X.relBlackBox :=
  forall_congr' fun _ ↦ by
    rw [subset_compl_singleton_iff, SetRel.mem_core]; push Not
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by rw [SetRel.mem_core]; push Not; simp
lemma id_subset_comp_relDia_relBlackDia_iff : SetRel.id ⊆ X.relDia.comp X.relBlackDia ↔
    ∀ w : W, ∃ v : W, (w, v) ∈ X.relDia ∧ (v, w) ∈ X.relBlackDia :=
  ⟨fun h w ↦ h (rfl : (w, w).1 = (w, w).2), fun h ⟨a, b⟩ hab ↦ by cases hab; exact h a⟩
lemma id_subset_comp_relBox_relBlackBox_iff : SetRel.id ⊆ X.relBox.comp X.relBlackBox ↔
    ∀ w : W, ∃ v : W, (w, v) ∈ X.relBox ∧ (v, w) ∈ X.relBlackBox :=
  ⟨fun h w ↦ h (rfl : (w, w).1 = (w, w).2), fun h ⟨a, b⟩ hab ↦ by cases hab; exact h a⟩
/-- Equivalence of $[R_\Box] S \subseteq \langle R_\Diamond \rangle S$ with both Kripke seriality
inclusions. -/
theorem forall_core_subset_preimage_iff_id_subset_comp :
    ((∀ S : Set W, X.relBox.core S ⊆ X.relDia.preimage S) ↔
      SetRel.id ⊆ X.relDia.comp X.relBlackDia) ∧
      ((∀ S : Set W, X.relBox.core S ⊆ X.relDia.preimage S) ↔
        SetRel.id ⊆ X.relBox.comp X.relBlackBox) :=
  ⟨X.forall_core_subset_preimage_iff_alba_dia.trans
    (X.alba_dia_iff_forall_exists.trans X.id_subset_comp_relDia_relBlackDia_iff.symm),
    X.forall_core_subset_preimage_iff_alba_box.trans
      (X.alba_box_iff_forall_exists.trans X.id_subset_comp_relBox_relBlackBox_iff.symm)⟩
/-- Collapse of $\Delta \subseteq R \circ R^{-1}$ on `ofSingle R` to `R.IsSerial`. -/
theorem ofSingle_id_subset_comp_iff_isSerial (R : SetRel W W) :
    SetRel.id ⊆ (ofSingle R).relBox.comp (ofSingle R).relBlackBox ↔ R.IsSerial := by
  rw [(ofSingle R).id_subset_comp_relBox_relBlackBox_iff, SetRel.isSerial_iff]
  exact forall_congr' fun _ ↦ exists_congr fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩
end Seriality
end KripkeLFrame

namespace GraphBasedFrame
section Seriality
variable {Z P : Type*} (F : GraphBasedFrame Z)
lemma validSequent_box_le_dia_iff_forall_le (p : P) :
    F.ValidSequent (.box (.var p)) (.dia (.var p)) ↔
      ∀ c : F.ConceptLattice, F.boxConcept c ≤ F.diaConcept c :=
  F.validSequent_toNDModalFormula_iff (.box .var) (.dia .var) p
lemma forall_boxConcept_le_diaConcept_iff_alba_atom :
    (∀ c : F.ConceptLattice, F.boxConcept c ≤ F.diaConcept c) ↔
      ∀ z : Z, F.atomConcept z ≤ F.diaConcept (F.blackDiaConcept (F.atomConcept z)) :=
  (F.validSequent_box_le_dia_iff_forall_le ()).symm.trans
    (boxLeDiaMRP.toTypeA.validSequent_graphBasedFrame_iff F ())
lemma forall_boxConcept_le_diaConcept_iff_alba_coatom :
    (∀ c : F.ConceptLattice, F.boxConcept c ≤ F.diaConcept c) ↔
      ∀ z : Z, F.boxConcept (F.blackBoxConcept (F.coatomConcept z)) ≤ F.coatomConcept z :=
  (F.validSequent_box_le_dia_iff_forall_le ()).symm.trans
    (boxLeDiaMRP.toTypeB.validSequent_graphBasedFrame_iff F ())
lemma alba_atom_box_le_dia_iff_polar_cl10 :
    (∀ z : Z, F.atomConcept z ≤ F.diaConcept (F.blackDiaConcept (F.atomConcept z))) ↔
      ∀ z : Z, relSqLower F.relDia (F.downPolar (relSqLower F.relBlackDia (F.cl10 {z}))) ⊆
        F.upPolar {z} := forall_congr' fun z ↦ by
  rw [← Concept.intent_subset_intent_iff, F.diaConcept_intent, F.blackDiaConcept_extent,
    F.atomConcept_extent, F.atomConcept_intent]
lemma alba_coatom_box_le_dia_iff_polar_cl01 :
    (∀ z : Z, F.boxConcept (F.blackBoxConcept (F.coatomConcept z)) ≤ F.coatomConcept z) ↔
      ∀ z : Z, relSqLower F.relBox (F.upPolar (relSqLower F.relBlackBox (F.cl01 {z}))) ⊆
        F.downPolar {z} := forall_congr' fun z ↦ by
  rw [← Concept.extent_subset_extent_iff, F.boxConcept_extent, F.blackBoxConcept_intent,
    F.coatomConcept_intent, F.coatomConcept_extent]
lemma polar_cl10_box_le_dia_iff_polar :
    (∀ z : Z, relSqLower F.relDia (F.downPolar (relSqLower F.relBlackDia (F.cl10 {z}))) ⊆
        F.upPolar {z}) ↔
      ∀ z : Z, relSqLower F.relDia (F.downPolar (relSqLower F.relBlackDia {z})) ⊆ F.upPolar {z} :=
  forall_congr' fun z ↦ by rw [F.isDiaCompatible_relBlackDia.relSqLower_cl10 {z}]
lemma polar_cl01_box_le_dia_iff_polar :
    (∀ z : Z, relSqLower F.relBox (F.upPolar (relSqLower F.relBlackBox (F.cl01 {z}))) ⊆
        F.downPolar {z}) ↔
      ∀ z : Z, relSqLower F.relBox (F.upPolar (relSqLower F.relBlackBox {z})) ⊆ F.downPolar {z} :=
  forall_congr' fun z ↦ by rw [F.isBoxCompatible_relBlackBox.relSqLower_cl01 {z}]
lemma polar_dia_iff_converseEdge_subset_compDia :
    (∀ z : Z, relSqLower F.relDia (F.downPolar (relSqLower F.relBlackDia {z})) ⊆ F.upPolar {z}) ↔
      (∀ x z : Z, (x, z) ∈ F.converseEdge →
        x ∉ relSqLower F.relDia (F.downPolar (relSqLower F.relBlackDia {z}))) ∧
      F.converseEdge ⊆ F.compDia F.relDia F.relBlackDia := by
  refine ⟨fun h ↦ ?_, fun ⟨h, _⟩ z x hx u hu hzu ↦
    h x z (F.mem_converseEdge_iff.mpr (hu ▸ hzu)) hx⟩
  have h1 : ∀ x z, (x, z) ∈ F.converseEdge →
      x ∉ relSqLower F.relDia (F.downPolar (relSqLower F.relBlackDia {z})) := fun x z hxz hx ↦
    F.mem_upPolar_iff.mp (h z hx) (mem_singleton z) (F.mem_converseEdge_iff.mp hxz)
  exact ⟨h1, fun ⟨x, z⟩ hxz ↦ F.toReflexiveGraph.mem_compDia_iff.mpr (h1 x z hxz)⟩
lemma polar_box_iff_edge_subset_compBox :
    (∀ z : Z, relSqLower F.relBox (F.upPolar (relSqLower F.relBlackBox {z})) ⊆ F.downPolar {z}) ↔
      (∀ a z : Z, (a, z) ∈ F.edge →
        a ∉ relSqLower F.relBox (F.upPolar (relSqLower F.relBlackBox {z}))) ∧
      F.edge ⊆ F.compBox F.relBox F.relBlackBox := by
  refine ⟨fun h ↦ ?_, fun ⟨h, _⟩ z a ha u hu hau ↦ h a z (hu ▸ hau) ha⟩
  have h1 : ∀ a z, (a, z) ∈ F.edge →
      a ∉ relSqLower F.relBox (F.upPolar (relSqLower F.relBlackBox {z})) := fun a z haz ha ↦
    F.mem_downPolar_iff.mp (h z ha) (mem_singleton z) haz
  exact ⟨h1, fun ⟨a, z⟩ haz ↦ F.toReflexiveGraph.mem_compBox_iff.mpr (h1 a z haz)⟩
/-- Complex-algebra characterization of $E \subseteq R_\Box \;;_\Box\; R_{\blacksquare}$. -/
theorem forall_boxConcept_le_diaConcept_iff_edge_subset_compBox :
    (∀ c : F.ConceptLattice, F.boxConcept c ≤ F.diaConcept c) ↔
      F.edge ⊆ F.compBox F.relBox F.relBlackBox :=
  F.forall_boxConcept_le_diaConcept_iff_alba_coatom.trans <|
    F.alba_coatom_box_le_dia_iff_polar_cl01.trans <| F.polar_cl01_box_le_dia_iff_polar.trans
      ⟨fun h ↦ (F.polar_box_iff_edge_subset_compBox.mp h).2, fun h ↦
        F.polar_box_iff_edge_subset_compBox.mpr
          ⟨fun _ _ haz ↦ F.toReflexiveGraph.mem_compBox_iff.mp (h haz), h⟩⟩
/-- Algebra characterization of $D \subseteq R_\Diamond \;;_\Diamond\; R_{\Diamondblack}$. -/
theorem forall_boxConcept_le_diaConcept_iff_converseEdge_subset_compDia :
    (∀ c : F.ConceptLattice, F.boxConcept c ≤ F.diaConcept c) ↔
      F.converseEdge ⊆ F.compDia F.relDia F.relBlackDia :=
  F.forall_boxConcept_le_diaConcept_iff_alba_atom.trans <|
    F.alba_atom_box_le_dia_iff_polar_cl10.trans <| F.polar_cl10_box_le_dia_iff_polar.trans
      ⟨fun h ↦ (F.polar_dia_iff_converseEdge_subset_compDia.mp h).2, fun h ↦
        F.polar_dia_iff_converseEdge_subset_compDia.mpr
          ⟨fun _ _ hxz ↦ F.toReflexiveGraph.mem_compDia_iff.mp (h hxz), h⟩⟩
/-- Equivalence $D \subseteq R_\Diamond \;;_\Diamond\; R_{\Diamondblack} \iff E \subseteq
R_\Box \;;_\Box\; R_{\blacksquare}$. -/
theorem converseEdge_subset_compDia_iff_edge_subset_compBox :
    F.converseEdge ⊆ F.compDia F.relDia F.relBlackDia ↔
      F.edge ⊆ F.compBox F.relBox F.relBlackBox :=
  F.forall_boxConcept_le_diaConcept_iff_converseEdge_subset_compDia.symm.trans
    F.forall_boxConcept_le_diaConcept_iff_edge_subset_compBox
lemma ofKripkeLFrame_seriality_collapse {W : Type*} (X : KripkeLFrame W) :
    ((ofKripkeLFrame X).converseEdge ⊆
        (ofKripkeLFrame X).compDia (ofKripkeLFrame X).relDia (ofKripkeLFrame X).relBlackDia ↔
      SetRel.id ⊆ X.relDia.comp X.relBlackDia) ∧
      ((ofKripkeLFrame X).edge ⊆
          (ofKripkeLFrame X).compBox (ofKripkeLFrame X).relBox (ofKripkeLFrame X).relBlackBox ↔
        SetRel.id ⊆ X.relBox.comp X.relBlackBox) := by simp [ofKripkeLFrame_toReflexiveGraph]
end Seriality

/-! ### 3. Kripke collapse, Sahlqvist correspondences, and rough-set transfer -/

section KripkeCollapse
variable {S : Type*} (R : SetRel S S)
/-- Collapse of $E \subseteq R_\Box \;;_\Box\; R_{\blacksquare}$ on $\mathbb{F}_{(S, R)}$. -/
theorem ofKripke_edge_subset_compBox_iff_isSerial :
    (ofKripke R).edge ⊆ (ofKripke R).compBox (ofKripke R).relBox (ofKripke R).relBlackBox ↔
      R.IsSerial := by
  rw [ofKripke_edge, ofKripke_toReflexiveGraph, discrete_compBox, ofKripke_relBox]
  exact KripkeLFrame.ofSingle_id_subset_comp_iff_isSerial R
lemma ofKripke_isEReflexive_iff : (ofKripke R).IsEReflexive ↔ R.IsRefl := by
  simp [isEReflexive_iff, ofKripke_toReflexiveGraph, SetRel.id_subset_iff]
lemma ofKripke_isESymmetric_iff : (ofKripke R).IsESymmetric ↔ R.IsSymm := by
  rw [isESymmetric_iff]; change R.inv ⊆ R ∧ R.inv ⊆ R ↔ R.IsSymm; rw [and_self]
  exact ⟨fun h ↦ ⟨fun _ _ hxy ↦ h hxy⟩, fun h ⟨x, y⟩ hxy ↦ h.symm y x hxy⟩
lemma ofKripke_isETransitive_iff : (ofKripke R).IsETransitive ↔ R.IsTrans := by
  simp only [isETransitive_iff, ofKripke_toReflexiveGraph, discrete_compBox, discrete_compDia,
    ofKripke_relBox, ofKripke_relDia, and_self]
  exact ⟨fun h ↦ ⟨fun _ _ _ hxy hyz ↦ h ⟨_, hxy, hyz⟩⟩,
    fun h ⟨x, z⟩ ⟨y, hxy, hyz⟩ ↦ h.trans x y z hxy hyz⟩
/-- Collapse of the Pawlak condition on $\mathbb{F}_{(S, R)}$ to equivalence relations. -/
theorem ofKripke_isPawlak_iff :
    (ofKripke R).IsPawlak ↔ R.IsRefl ∧ R.IsSymm ∧ R.IsTrans := by
  rw [isPawlak_iff, ofKripke_isEReflexive_iff, ofKripke_isESymmetric_iff,
    ofKripke_isETransitive_iff]
end KripkeCollapse
section Correspondences
variable {Z P : Type*} (F : GraphBasedFrame Z)
private lemma validSequent_op_iff (s t : UnaryModalWord) (p : P)
    (f g : F.ConceptLattice → F.ConceptLattice)
    (hs : ∀ c, F.evalStarWord s.toStar c = f c) (ht : ∀ c, F.evalStarWord t.toStar c = g c) :
    F.ValidSequent (s.toNDModalFormula p) (t.toNDModalFormula p) ↔
      ∀ c : F.ConceptLattice, f c ≤ g c :=
  (F.validSequent_toNDModalFormula_iff s t p).trans <| forall_congr' fun c ↦ by rw [hs c, ht c]
/-- Correspondence $\mathbb{F} \models p \vdash \Diamond p \iff D \subseteq R_\Diamond$. -/
theorem validSequent_var_le_dia_iff (p : P) :
    F.ValidSequent (.var p) (.dia (.var p)) ↔ F.converseEdge ⊆ F.relDia :=
  (F.validSequent_op_iff .var (.dia .var) p id F.diaConcept (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
    ⟨fun h ↦ relSqLower_singleton_subset_iff.mp fun a ↦ by
      simpa only [id_eq, F.diaConcept_intent, F.atomConcept_extent, F.atomConcept_intent,
        F.isDiaCompatible_relDia.relSqLower_cl10,
        F.toReflexiveGraph.relSqLower_converseEdge] using
        Concept.intent_subset_intent_iff.mpr (h (F.atomConcept a)),
     fun h c ↦ Concept.intent_subset_intent_iff.mp <| by
      rw [F.diaConcept_intent, id_eq, ← c.upperPolar_extent]
      exact fun _ hx _ hb hbx ↦ hx hb (h (F.mem_converseEdge_iff.mpr hbx))⟩
/-- Correspondence $\mathbb{F} \models \Box p \vdash p \iff E \subseteq R_\Box$. -/
theorem validSequent_box_le_var_iff (p : P) :
    F.ValidSequent (.box (.var p)) (.var p) ↔ F.edge ⊆ F.relBox :=
  (F.validSequent_op_iff (.box .var) .var p F.boxConcept id (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
    ⟨fun h ↦ relSqLower_singleton_subset_iff.mp fun x ↦ by
      simpa only [id_eq, F.boxConcept_extent, F.coatomConcept_intent, F.coatomConcept_extent,
        F.isBoxCompatible_relBox.relSqLower_cl01, F.toReflexiveGraph.relSqLower_edge] using
        Concept.extent_subset_extent_iff.mpr (h (F.coatomConcept x)),
     fun h c ↦ Concept.extent_subset_extent_iff.mp <| by
      rw [F.boxConcept_extent, id_eq, ← c.lowerPolar_intent]
      exact fun _ ha _ hy hay ↦ ha hy (h hay)⟩
lemma forall_upPolar_singleton_eq_downPolar_iff_isSymm :
    (∀ z : Z, F.upPolar {z} = F.downPolar {z}) ↔ F.edge.IsSymm := by
  change (∀ z : Z, relSqLower F.converseEdge {z} = relSqLower F.edge {z}) ↔ F.edge.IsSymm
  rw [relSqLower_singleton_eq_iff]
  exact ⟨fun h ↦ ⟨fun _ _ hxy ↦ h ▸ F.mem_converseEdge_iff.mpr hxy⟩,
    fun h ↦ Set.ext fun ⟨x, y⟩ ↦ ⟨fun hxy ↦ h.symm y x hxy, fun hxy ↦ h.symm x y hxy⟩⟩
lemma edge_subset_relBox_iff_converseEdge_subset_relDia_of_isSymm (hE : F.edge.IsSymm)
    (hR : F.relDia = F.relBox) : F.edge ⊆ F.relBox ↔ F.converseEdge ⊆ F.relDia := by
  have hCE : F.converseEdge = F.edge :=
    Set.ext fun ⟨x, y⟩ ↦ ⟨fun h ↦ hE.symm y x h, fun h ↦ hE.symm x y h⟩
  rw [hCE, hR]
lemma relBlackDia_subset_relDia_iff_relBox_subset_relBlackBox :
    F.relBlackDia ⊆ F.relDia ↔ F.relBox ⊆ F.relBlackBox :=
  ⟨fun h _ hax ↦ h hax, fun h _ hxa ↦ h hxa⟩
lemma relBlackBox_subset_relBox_iff_relDia_subset_relBlackDia :
    F.relBlackBox ⊆ F.relBox ↔ F.relDia ⊆ F.relBlackDia :=
  ⟨fun h _ hxa ↦ h hxa, fun h _ hax ↦ h hax⟩
/-- Correspondence $\mathbb{F} \models p \vdash \Box\Diamond p$. -/
theorem validSequent_var_le_box_dia_iff (p : P) :
    F.ValidSequent (.var p) (.box (.dia (.var p))) ↔ F.relBlackDia ⊆ F.relDia :=
  (F.validSequent_op_iff .var (.box (.dia .var)) p id (fun c ↦ F.boxConcept (F.diaConcept c))
      (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
    ⟨fun h ↦ relSqLower_singleton_subset_iff.mp fun a ↦ by
      simpa only [id_eq, F.diaConcept_intent, F.blackDiaConcept_intent, F.atomConcept_extent,
        F.isDiaCompatible_relDia.relSqLower_cl10,
        F.isDiaCompatible_relBlackDia.relSqLower_cl10] using
        Concept.intent_subset_intent_iff.mpr
          ((F.gc_blackDiaConcept_boxConcept _ _).mpr (h (F.atomConcept a))),
     fun h c ↦ (F.gc_blackDiaConcept_boxConcept c (F.diaConcept c)).mp <|
      Concept.intent_subset_intent_iff.mp fun _ hx _ hb hxb ↦ hx hb (h hxb)⟩
/-- Correspondence $\mathbb{F} \models \Diamond\Box p \vdash p$. -/
theorem validSequent_dia_box_le_var_iff (p : P) :
    F.ValidSequent (.dia (.box (.var p))) (.var p) ↔ F.relBlackBox ⊆ F.relBox :=
  (F.validSequent_op_iff (.dia (.box .var)) .var p (fun c ↦ F.diaConcept (F.boxConcept c)) id
      (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
    ⟨fun h ↦ relSqLower_singleton_subset_iff.mp fun x ↦ by
      simpa only [id_eq, F.boxConcept_extent, F.blackBoxConcept_extent, F.coatomConcept_intent,
        F.isBoxCompatible_relBox.relSqLower_cl01,
        F.isBoxCompatible_relBlackBox.relSqLower_cl01] using
        Concept.extent_subset_extent_iff.mpr
          ((F.gc_diaConcept_blackBoxConcept _ _).mp (h (F.coatomConcept x))),
     fun h c ↦ (F.gc_diaConcept_blackBoxConcept (F.boxConcept c) c).mpr <|
      Concept.extent_subset_extent_iff.mp fun _ ha _ hy hay ↦ ha hy (h hay)⟩
lemma isESymmetric_iff_relBox_eq_relBlackBox : F.IsESymmetric ↔ F.relBox = F.relBlackBox := by
  rw [F.isESymmetric_iff, F.relBlackDia_subset_relDia_iff_relBox_subset_relBlackBox]
  exact ⟨fun ⟨h1, h2⟩ ↦ subset_antisymm h2 h1, fun h ↦ ⟨h.symm.subset, h.subset⟩⟩
lemma IsESymmetric.boxConcept_eq_blackBoxConcept {F : GraphBasedFrame Z} (hS : F.IsESymmetric) :
    F.boxConcept = F.blackBoxConcept := by
  ext c z; simp [F.isESymmetric_iff_relBox_eq_relBlackBox.mp hS]
lemma IsESymmetric.diaConcept_eq_blackDiaConcept {F : GraphBasedFrame Z} (hS : F.IsESymmetric) :
    F.diaConcept = F.blackDiaConcept := by
  rcases F.isESymmetric_iff.mp hS with ⟨h1, h2⟩
  have hEq : F.relDia = F.relBlackDia := Set.ext fun _ ↦
    ⟨fun h ↦ F.relBlackBox_subset_relBox_iff_relDia_subset_relBlackDia.mp h1 h, fun h ↦ h2 h⟩
  funext c; apply Concept.ext'; simp [hEq]
lemma IsESymmetric.gc_diaConcept_boxConcept {F : GraphBasedFrame Z} (hS : F.IsESymmetric) :
    GaloisConnection F.diaConcept F.boxConcept :=
  hS.boxConcept_eq_blackBoxConcept ▸ F.gc_diaConcept_blackBoxConcept
lemma compDia_relDia_subset_iff_polar : F.compDia F.relDia F.relDia ⊆ F.relDia ↔
    ∀ x : Z, relSqLower F.relDia {x} ⊆
      relSqLower F.relDia (F.downPolar (relSqLower F.relDia {x})) :=
  relSqLower_singleton_subset_iff.symm.trans <|
    forall_congr' fun x ↦ by rw [F.toReflexiveGraph.relSqLower_compDia_singleton]
/-- Correspondence $\mathbb{F} \models \Diamond\Diamond p \vdash \Diamond p$. -/
theorem validSequent_dia_dia_le_dia_iff (p : P) :
    F.ValidSequent (.dia (.dia (.var p))) (.dia (.var p)) ↔
      F.compDia F.relDia F.relDia ⊆ F.relDia :=
  (F.validSequent_op_iff (.dia (.dia .var)) (.dia .var) p
      (fun c ↦ F.diaConcept (F.diaConcept c)) F.diaConcept (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
    ⟨fun h ↦ F.compDia_relDia_subset_iff_polar.mpr fun x ↦ by
      simpa only [F.diaConcept_intent, F.diaConcept_extent, F.atomConcept_extent,
        F.isDiaCompatible_relDia.relSqLower_cl10] using
        Concept.intent_subset_intent_iff.mpr (h (F.atomConcept x)),
     fun hSub c ↦ Concept.intent_subset_intent_iff.mp <| by
      rw [F.diaConcept_intent, F.diaConcept_intent, F.diaConcept_extent,
        ← F.toReflexiveGraph.relSqLower_compDia F.isDiaCompatible_relDia F.isDiaCompatible_relDia]
      exact fun _ hy _ hx hyx ↦ hy hx (hSub hyx)⟩
lemma compBox_relBox_subset_iff_polar : F.compBox F.relBox F.relBox ⊆ F.relBox ↔
    ∀ x : Z, relSqLower F.relBox {x} ⊆
      relSqLower F.relBox (F.upPolar (relSqLower F.relBox {x})) :=
  relSqLower_singleton_subset_iff.symm.trans <|
    forall_congr' fun x ↦ by rw [F.toReflexiveGraph.relSqLower_compBox_singleton]
/-- Correspondence $\mathbb{F} \models \Box p \vdash \Box\Box p$. -/
theorem validSequent_box_le_box_box_iff (p : P) :
    F.ValidSequent (.box (.var p)) (.box (.box (.var p))) ↔
      F.compBox F.relBox F.relBox ⊆ F.relBox :=
  (F.validSequent_op_iff (.box .var) (.box (.box .var)) p
      F.boxConcept (fun c ↦ F.boxConcept (F.boxConcept c)) (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
    ⟨fun h ↦ F.compBox_relBox_subset_iff_polar.mpr fun x ↦ by
      simpa only [F.boxConcept_extent, F.boxConcept_intent, F.coatomConcept_intent,
        F.isBoxCompatible_relBox.relSqLower_cl01] using
        Concept.extent_subset_extent_iff.mpr (h (F.coatomConcept x)),
     fun hSub c ↦ Concept.extent_subset_extent_iff.mp <| by
      rw [F.boxConcept_extent, F.boxConcept_extent, F.boxConcept_intent,
        ← F.toReflexiveGraph.relSqLower_compBox F.isBoxCompatible_relBox F.isBoxCompatible_relBox]
      exact fun _ ha _ hx hax ↦ ha hx (hSub hax)⟩
/-- Exact first-order unravelling of $R_\Box \;;_\Box\; R_\Box \subseteq R_\Box$. -/
theorem compBox_relBox_subset_iff_forall : F.compBox F.relBox F.relBox ⊆ F.relBox ↔
    ∀ z₁ z₂ z₃ : Z, ((∀ z₄ : Z, (z₄, z₃) ∈ F.edge → (z₄, z₁) ∈ F.relBox) ∧
      (z₂, z₃) ∈ F.relBox) → (z₂, z₁) ∈ F.relBox := by
  refine ⟨fun h z₁ z₂ z₃ ⟨hz₃, hz₂⟩ ↦ h <| F.toReflexiveGraph.mem_compBox_iff.mpr fun ha ↦ ?_,
    fun h ⟨z₂, z₁⟩ hm ↦ ?_⟩
  · exact mem_relSqLower_iff.mp ha
      (F.mem_upPolar_iff.mpr fun z₄ hz₄ hE ↦ mem_relSqLower_singleton.mp hz₄ (hz₃ z₄ hE)) hz₂
  · have hm' := F.toReflexiveGraph.mem_compBox_iff.mp hm
    rw [mem_relSqLower_iff] at hm'; push Not at hm'; rcases hm' with ⟨z₃, hz₃, hz₂⟩
    exact h z₁ z₂ z₃ ⟨fun z₄ hE ↦ by_contra fun hn ↦
      F.mem_upPolar_iff.mp hz₃ (mem_relSqLower_singleton.mpr hn) hE, hz₂⟩
lemma compBox_relBox_subset_iff_forall_of_isSymm (hE : F.edge.IsSymm) :
    F.compBox F.relBox F.relBox ⊆ F.relBox ↔
      ∀ z₁ z₂ z₃ : Z, ((∀ z₄ : Z, (z₃, z₄) ∈ F.edge → (z₄, z₁) ∈ F.relBox) ∧
        (z₂, z₃) ∈ F.relBox) → (z₂, z₁) ∈ F.relBox := by
  rw [F.compBox_relBox_subset_iff_forall]
  exact forall₃_congr fun _ _ _ ↦ imp_congr_left <| and_congr_left fun _ ↦
    forall_congr' fun _ ↦ imp_congr_left ⟨fun h ↦ hE.symm _ _ h, fun h ↦ hE.symm _ _ h⟩
end Correspondences
end GraphBasedFrame

private abbrev pG := GraphBasedFrame.pentagonGraph
/-- Finite `GraphBasedFrame` on `pentagonGraph` ($R_\Diamond = \varnothing$, $R_\Box = E$)
separating $\Box p \le p$ from $p \le \Diamond p$. -/
def pentagonAsymmetricReflFrame : GraphBasedFrame (Fin 3) :=
  ⟨pG, ∅, pG.edge, pG.isDiaCompatible_empty, pG.isBoxCompatible_edge⟩
/-- On `pentagonAsymmetricReflFrame`, $E$ is not symmetric and $\Box p \le p$ holds whereas
$p \le \Diamond p$ fails. -/
theorem pentagonAsymmetricReflFrame_box_le_var_and_not_var_le_dia :
    ¬ pentagonAsymmetricReflFrame.edge.IsSymm ∧
      pentagonAsymmetricReflFrame.ValidSequent (.box (.var ())) (.var ()) ∧
      ¬ pentagonAsymmetricReflFrame.ValidSequent (.var ()) (.dia (.var ())) := by
  rw [pentagonAsymmetricReflFrame.validSequent_box_le_var_iff,
    pentagonAsymmetricReflFrame.validSequent_var_le_dia_iff]
  refine ⟨fun hS ↦ ?_, Subset.rfl, fun h ↦ notMem_empty _ (h (a := (0, 0)) (Or.inl rfl))⟩
  have h10 := hS.symm (0 : Fin 3) 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  change ((1 : Fin 3), (0 : Fin 3)) ∈ pG.edge at h10
  rw [GraphBasedFrame.mem_pentagonGraph_edge] at h10; revert h10; decide
/-- Pawlak graph-based frame on `pentagonGraph` with $R_\Diamond = D$ and $R_\Box = E$. -/
def pentagonPawlakFrame : GraphBasedFrame (Fin 3) :=
  ⟨pG, pG.converseEdge, pG.edge, pG.isDiaCompatible_converseEdge, pG.isBoxCompatible_edge⟩
/-- `pentagonPawlakFrame` validates $\Box p \vdash \Box\Box p$ and $R_\Box \;;_\Box\; R_\Box
\subseteq R_\Box$, while the transposed condition with $(z_3, z_4) \in E$ fails. -/
theorem pentagonPawlakFrame_not_transposed_box_four :
    pentagonPawlakFrame.ValidSequent (.box (.var ())) (.box (.box (.var ()))) ∧
      pentagonPawlakFrame.compBox pentagonPawlakFrame.relBox pentagonPawlakFrame.relBox ⊆
        pentagonPawlakFrame.relBox ∧
      ¬ (∀ z₁ z₂ z₃ : Fin 3, ((∀ z₄ : Fin 3, (z₃, z₄) ∈ pentagonPawlakFrame.edge →
          (z₄, z₁) ∈ pentagonPawlakFrame.relBox) ∧ (z₂, z₃) ∈ pentagonPawlakFrame.relBox) →
        (z₂, z₁) ∈ pentagonPawlakFrame.relBox) := by
  have hSub := pG.isBoxCompatible_edge.compBox_edge.subset
  refine ⟨(pentagonPawlakFrame.validSequent_box_le_box_box_iff ()).mpr hSub, hSub, fun h ↦ ?_⟩
  have h02 := h 2 0 1
  change ((∀ z₄ : Fin 3, (1, z₄) ∈ pG.edge → (z₄, 2) ∈ pG.edge) ∧ (0, 1) ∈ pG.edge) →
    (0, 2) ∈ pG.edge at h02
  simp only [GraphBasedFrame.mem_pentagonGraph_edge] at h02; revert h02; decide

/-! ### 4. Pawlak hyper-constructivist spaces and non-distributive Pawlak witness -/

namespace HyperConstructivistApproxSpace
section Operations
variable {Z S P : Type*} (H : HyperConstructivistApproxSpace Z)
/-- $E$-reflexivity of a hyper-constructivist approximation space. -/
def IsEReflexive : Prop := H.toGraphBasedFrame.IsEReflexive
/-- $E$-symmetry of a hyper-constructivist approximation space. -/
def IsESymmetric : Prop := H.toGraphBasedFrame.IsESymmetric
/-- $E$-transitivity of a hyper-constructivist approximation space. -/
def IsETransitive : Prop := H.toGraphBasedFrame.IsETransitive
/-- Pawlak condition on a hyper-constructivist approximation space. -/
def IsPawlak : Prop := H.toGraphBasedFrame.IsPawlak
lemma isEReflexive_def : H.IsEReflexive = H.toGraphBasedFrame.IsEReflexive := by rfl
lemma isESymmetric_def : H.IsESymmetric = H.toGraphBasedFrame.IsESymmetric := by rfl
lemma isETransitive_def : H.IsETransitive = H.toGraphBasedFrame.IsETransitive := by rfl
lemma isPawlak_def : H.IsPawlak = H.toGraphBasedFrame.IsPawlak := by rfl
@[simp, grind =] lemma isEReflexive_iff :
    H.IsEReflexive ↔ H.toGraphBasedFrame.IsEReflexive := by rw [isEReflexive_def]
@[simp, grind =] lemma isESymmetric_iff :
    H.IsESymmetric ↔ H.toGraphBasedFrame.IsESymmetric := by rw [isESymmetric_def]
@[simp, grind =] lemma isETransitive_iff :
    H.IsETransitive ↔ H.toGraphBasedFrame.IsETransitive := by rw [isETransitive_def]
@[simp, grind =] lemma isPawlak_iff : H.IsPawlak ↔ H.toGraphBasedFrame.IsPawlak := by
  rw [isPawlak_def]
/-- Construction of a `HyperConstructivistApproxSpace` from an $E$-reflexive `GraphBasedFrame`. -/
@[expose] def ofIsEReflexive (F : GraphBasedFrame Z) (h : F.IsEReflexive) :
    HyperConstructivistApproxSpace Z := ⟨F, h.edge_subset_compBox_relBox_relBlackBox⟩
@[simp] lemma ofIsEReflexive_toGraphBasedFrame (F : GraphBasedFrame Z) (h : F.IsEReflexive) :
    (ofIsEReflexive F h).toGraphBasedFrame = F := rfl
/-- Lower-below-upper law $[R_\Box] c \le \langle R_\Diamond \rangle c$. -/
theorem boxConcept_le_diaConcept (c : H.ConceptLattice) : H.boxConcept c ≤ H.diaConcept c :=
  H.toGraphBasedFrame.forall_boxConcept_le_diaConcept_iff_edge_subset_compBox.mpr
    H.edge_subset_compBox_relBox_relBlackBox c
lemma validSequent_box_le_dia (p : P) : H.ValidSequent (.box (.var p)) (.dia (.var p)) :=
  (H.toGraphBasedFrame.validSequent_box_le_dia_iff_forall_le p).mpr H.boxConcept_le_diaConcept
lemma converseEdge_subset_compDia_relDia_relBlackDia :
    H.converseEdge ⊆ H.compDia H.relDia H.relBlackDia :=
  H.toGraphBasedFrame.converseEdge_subset_compDia_iff_edge_subset_compBox.mpr
    H.edge_subset_compBox_relBox_relBlackBox
/-- Embedding of any serial generalized approximation space $(S, R)$. -/
@[expose] def ofKripke (R : SetRel S S) (hR : R.IsSerial) : HyperConstructivistApproxSpace S :=
  ⟨GraphBasedFrame.ofKripke R,
    (GraphBasedFrame.ofKripke_edge_subset_compBox_iff_isSerial R).mpr hR⟩
@[simp] lemma ofKripke_toGraphBasedFrame (R : SetRel S S) (hR : R.IsSerial) :
    (ofKripke R hR).toGraphBasedFrame = GraphBasedFrame.ofKripke R := rfl
end Operations
namespace IsPawlak
section General
variable {Z : Type*} {H : HyperConstructivistApproxSpace Z}
lemma diaConcept_sup (_ : H.IsPawlak) (a b : H.ConceptLattice) :
    H.diaConcept (a ⊔ b) = H.diaConcept a ⊔ H.diaConcept b := H.diaConcept_sup _ _
lemma boxConcept_inf (_ : H.IsPawlak) (a b : H.ConceptLattice) :
    H.boxConcept (a ⊓ b) = H.boxConcept a ⊓ H.boxConcept b := H.boxConcept_inf _ _
end General
section WithPawlak
variable {Z : Type*} {H : HyperConstructivistApproxSpace Z} (hP : H.IsPawlak)
include hP
private lemma unpack : (H.edge ⊆ H.relBox ∧ H.converseEdge ⊆ H.relDia) ∧
    H.toGraphBasedFrame.IsESymmetric ∧
    (H.compBox H.relBox H.relBox ⊆ H.relBox ∧ H.compDia H.relDia H.relDia ⊆ H.relDia) := by
  rcases H.toGraphBasedFrame.isPawlak_iff.mp (H.isPawlak_iff.mp hP) with ⟨hR, hS, hT⟩
  exact ⟨H.toGraphBasedFrame.isEReflexive_iff.mp hR, hS,
    H.toGraphBasedFrame.isETransitive_iff.mp hT⟩
lemma gc_diaConcept_boxConcept : GaloisConnection H.diaConcept H.boxConcept :=
  hP.unpack.2.1.gc_diaConcept_boxConcept
lemma diaConcept_le_of_le_boxConcept {a b : H.ConceptLattice} (h : a ≤ H.boxConcept b) :
    H.diaConcept a ≤ b := (hP.gc_diaConcept_boxConcept a b).mpr h
lemma le_boxConcept_of_diaConcept_le {a b : H.ConceptLattice} (h : H.diaConcept a ≤ b) :
    a ≤ H.boxConcept b := (hP.gc_diaConcept_boxConcept a b).mp h
lemma boxConcept_le (a : H.ConceptLattice) : H.boxConcept a ≤ a :=
  (H.validSequent_toNDModalFormula_iff (.box .var) .var ()).mp
    ((H.validSequent_box_le_var_iff ()).mpr hP.unpack.1.1) a
lemma le_diaConcept (a : H.ConceptLattice) : a ≤ H.diaConcept a :=
  (H.validSequent_toNDModalFormula_iff .var (.dia .var) ()).mp
    ((H.validSequent_var_le_dia_iff ()).mpr hP.unpack.1.2) a
lemma le_boxConcept_diaConcept (a : H.ConceptLattice) : a ≤ H.boxConcept (H.diaConcept a) :=
  hP.gc_diaConcept_boxConcept.le_u_l a
lemma diaConcept_boxConcept_le (a : H.ConceptLattice) : H.diaConcept (H.boxConcept a) ≤ a :=
  hP.gc_diaConcept_boxConcept.l_u_le a
lemma diaConcept_diaConcept_le (a : H.ConceptLattice) :
    H.diaConcept (H.diaConcept a) ≤ H.diaConcept a :=
  (H.validSequent_toNDModalFormula_iff (.dia (.dia .var)) (.dia .var) ()).mp
    ((H.validSequent_dia_dia_le_dia_iff ()).mpr hP.unpack.2.2.2) a
lemma le_boxConcept_boxConcept (a : H.ConceptLattice) :
    H.boxConcept a ≤ H.boxConcept (H.boxConcept a) :=
  (H.validSequent_toNDModalFormula_iff (.box .var) (.box (.box .var)) ()).mp
    ((H.validSequent_box_le_box_box_iff ()).mpr hP.unpack.2.2.1) a
lemma diaConcept_idem (a : H.ConceptLattice) :
    H.diaConcept (H.diaConcept a) = H.diaConcept a :=
  le_antisymm (hP.diaConcept_diaConcept_le a) (hP.le_diaConcept (H.diaConcept a))
lemma boxConcept_idem (a : H.ConceptLattice) :
    H.boxConcept (H.boxConcept a) = H.boxConcept a :=
  le_antisymm (hP.boxConcept_le (H.boxConcept a)) (hP.le_boxConcept_boxConcept a)
/-- Summary of rough approximation laws on any Pawlak hyper-constructivist approximation space. -/
theorem pawlak_properties (a b : H.ConceptLattice) :
    H.diaConcept (a ⊔ b) = H.diaConcept a ⊔ H.diaConcept b ∧
      H.boxConcept (a ⊓ b) = H.boxConcept a ⊓ H.boxConcept b ∧
      (H.diaConcept a ≤ b ↔ a ≤ H.boxConcept b) ∧ (H.boxConcept a ≤ a ∧ a ≤ H.diaConcept a) ∧
      (a ≤ H.boxConcept (H.diaConcept a) ∧ H.diaConcept (H.boxConcept a) ≤ a) ∧
      (H.diaConcept (H.diaConcept a) ≤ H.diaConcept a ∧
        H.boxConcept a ≤ H.boxConcept (H.boxConcept a)) :=
  ⟨hP.diaConcept_sup a b, hP.boxConcept_inf a b, hP.gc_diaConcept_boxConcept a b,
    ⟨hP.boxConcept_le a, hP.le_diaConcept a⟩,
    ⟨hP.le_boxConcept_diaConcept a, hP.diaConcept_boxConcept_le a⟩,
    ⟨hP.diaConcept_diaConcept_le a, hP.le_boxConcept_boxConcept a⟩⟩
end WithPawlak
end IsPawlak
end HyperConstructivistApproxSpace

section DisjointSumWitness
section SumHelpers
variable {Z₁ Z₂ : Type*} {G₁ : ReflexiveGraph Z₁} {G₂ : ReflexiveGraph Z₂}
  {R₁ T₁ : SetRel Z₁ Z₁} {R₂ T₂ : SetRel Z₂ Z₂}
private def sumRel (R₁ : SetRel Z₁ Z₁) (R₂ : SetRel Z₂ Z₂) : SetRel (Z₁ ⊕ Z₂) (Z₁ ⊕ Z₂) :=
  {p | match p.1, p.2 with
    | .inl a, .inl b => (a, b) ∈ R₁ | .inr x, .inr y => (x, y) ∈ R₂ | _, _ => False}
@[simp] private lemma mem_sumRel_inl {a b : Z₁} :
    (.inl a, .inl b) ∈ sumRel R₁ R₂ ↔ (a, b) ∈ R₁ := Iff.rfl
@[simp] private lemma mem_sumRel_inr {x y : Z₂} :
    (.inr x, .inr y) ∈ sumRel R₁ R₂ ↔ (x, y) ∈ R₂ := Iff.rfl
@[simp] private lemma not_sumRel_lr {a : Z₁} {y : Z₂} : (.inl a, .inr y) ∉ sumRel R₁ R₂ := id
@[simp] private lemma not_sumRel_rl {x : Z₂} {b : Z₁} : (.inr x, .inl b) ∉ sumRel R₁ R₂ := id
private lemma sum_subset_iff {A B : Set (Z₁ ⊕ Z₂)} :
    A ⊆ B ↔ Sum.inl ⁻¹' A ⊆ Sum.inl ⁻¹' B ∧ Sum.inr ⁻¹' A ⊆ Sum.inr ⁻¹' B :=
  ⟨fun h ↦ ⟨preimage_mono h, preimage_mono h⟩,
    fun ⟨h1, h2⟩ z hz ↦ by cases z with | inl _ => exact h1 hz | inr _ => exact h2 hz⟩
private lemma sumRel_inv (R₁ : SetRel Z₁ Z₁) (R₂ : SetRel Z₂ Z₂) :
    (sumRel R₁ R₂).inv = sumRel R₁.inv R₂.inv := by ext ⟨u, v⟩; cases u <;> cases v <;> rfl
private lemma sumRel_subset_iff : sumRel R₁ R₂ ⊆ sumRel T₁ T₂ ↔ R₁ ⊆ T₁ ∧ R₂ ⊆ T₂ :=
  ⟨fun h ↦ ⟨fun ⟨a, b⟩ hab ↦ h (a := (.inl a, .inl b)) hab,
      fun ⟨x, y⟩ hxy ↦ h (a := (.inr x, .inr y)) hxy⟩,
    fun ⟨h1, h2⟩ ⟨u, v⟩ huv ↦ by
      cases u <;> cases v <;> first | exact h1 huv | exact h2 huv | nomatch huv⟩
private lemma pre_inl_sqL (R₁ : SetRel Z₁ Z₁) (R₂ : SetRel Z₂ Z₂) (Y : Set (Z₁ ⊕ Z₂)) :
    Sum.inl ⁻¹' relSqLower (sumRel R₁ R₂) Y = relSqLower R₁ (Sum.inl ⁻¹' Y) := by
  ext a; simp only [mem_preimage, mem_relSqLower_iff]; exact ⟨fun h b hb ↦ h (x := .inl b) hb,
    fun h v hv ↦ by cases v with | inl _ => exact h hv | inr _ => exact id⟩
private lemma pre_inr_sqL (R₁ : SetRel Z₁ Z₁) (R₂ : SetRel Z₂ Z₂) (Y : Set (Z₁ ⊕ Z₂)) :
    Sum.inr ⁻¹' relSqLower (sumRel R₁ R₂) Y = relSqLower R₂ (Sum.inr ⁻¹' Y) := by
  ext x; simp only [mem_preimage, mem_relSqLower_iff]; exact ⟨fun h y hy ↦ h (x := .inr y) hy,
    fun h v hv ↦ by cases v with | inl _ => exact id | inr _ => exact h hv⟩
private abbrev sumGraph (G₁ : ReflexiveGraph Z₁) (G₂ : ReflexiveGraph Z₂) :
    ReflexiveGraph (Z₁ ⊕ Z₂) :=
  ⟨sumRel G₁.edge G₂.edge, ⟨fun z ↦ by
    cases z with | inl a => exact G₁.edge.refl a | inr x => exact G₂.edge.refl x⟩⟩
private lemma sumGraph_isBoxCompatible (h₁ : G₁.IsBoxCompatible R₁) (h₂ : G₂.IsBoxCompatible R₂) :
    (sumGraph G₁ G₂).IsBoxCompatible (sumRel R₁ R₂) :=
  ⟨(sumGraph G₁ G₂).cl10_relSqLower_singleton_iff_forall.mpr fun Y ↦ sum_subset_iff.mpr
    ⟨by simpa [cl10_def, downPolar, upPolar, ← relSqLower_inv, sumRel_inv, pre_inl_sqL] using
        (h₁.cl10_relSqLower_eq (Sum.inl ⁻¹' Y)).subset,
     by simpa [cl10_def, downPolar, upPolar, ← relSqLower_inv, sumRel_inv, pre_inr_sqL] using
        (h₂.cl10_relSqLower_eq (Sum.inr ⁻¹' Y)).subset⟩,
   (sumGraph G₁ G₂).cl01_relSqUpper_singleton_iff_forall.mpr fun B ↦ sum_subset_iff.mpr
    ⟨by simpa [cl01_def, downPolar, upPolar, ← relSqLower_inv, sumRel_inv, pre_inl_sqL] using
        (h₁.cl01_relSqUpper_eq (Sum.inl ⁻¹' B)).subset,
     by simpa [cl01_def, downPolar, upPolar, ← relSqLower_inv, sumRel_inv, pre_inr_sqL] using
        (h₂.cl01_relSqUpper_eq (Sum.inr ⁻¹' B)).subset⟩⟩
private lemma sumGraph_isDiaCompatible (h₁ : G₁.IsDiaCompatible R₁) (h₂ : G₂.IsDiaCompatible R₂) :
    (sumGraph G₁ G₂).IsDiaCompatible (sumRel R₁ R₂) := by
  rw [← isBoxCompatible_inv_iff, sumRel_inv]
  exact sumGraph_isBoxCompatible (G₁.isBoxCompatible_inv_iff.mpr h₁)
    (G₂.isBoxCompatible_inv_iff.mpr h₂)
private lemma sumGraph_compBox : (sumGraph G₁ G₂).compBox (sumRel R₁ R₂) (sumRel T₁ T₂) =
    sumRel (G₁.compBox R₁ T₁) (G₂.compBox R₂ T₂) := by
  have hi1 (a : Z₁) : Sum.inl ⁻¹' ({Sum.inl a} : Set (Z₁ ⊕ Z₂)) = {a} := by ext; simp
  have hi2 (a : Z₁) : Sum.inr ⁻¹' ({Sum.inl a} : Set (Z₁ ⊕ Z₂)) = ∅ := by ext; simp
  have hr1 (x : Z₂) : Sum.inl ⁻¹' ({Sum.inr x} : Set (Z₁ ⊕ Z₂)) = ∅ := by ext; simp
  have hr2 (x : Z₂) : Sum.inr ⁻¹' ({Sum.inr x} : Set (Z₁ ⊕ Z₂)) = {x} := by ext; simp
  have hU1 : relSqLower G₁.edge.inv Set.univ = ∅ := relSqUpper_univ G₁.edge
  have hU2 : relSqLower G₂.edge.inv Set.univ = ∅ := relSqUpper_univ G₂.edge
  exact relSqLower_singleton_eq_iff.mp fun z ↦ by
    cases z <;> refine subset_antisymm (sum_subset_iff.mpr ⟨?_, ?_⟩)
      (sum_subset_iff.mpr ⟨?_, ?_⟩) <;> simp [upPolar, ← relSqLower_inv, sumRel_inv,
        pre_inl_sqL, pre_inr_sqL, hi1, hi2, hr1, hr2, hU1, hU2]
private lemma sumGraph_compDia : (sumGraph G₁ G₂).compDia (sumRel R₁ R₂) (sumRel T₁ T₂) =
    sumRel (G₁.compDia R₁ T₁) (G₂.compDia R₂ T₂) := by
  have hd : (sumGraph G₁ G₂).dualGraph = sumGraph G₁.dualGraph G₂.dualGraph :=
    ReflexiveGraph.ext (sumRel_inv G₁.edge G₂.edge)
  change (sumGraph G₁ G₂).dualGraph.compBox (sumRel R₁ R₂) (sumRel T₁ T₂) = _
  rw [hd]; exact sumGraph_compBox
end SumHelpers

private def nonDistribPawlakFrame : GraphBasedFrame (Fin 3 ⊕ Fin 2) :=
  ⟨sumGraph pentagonPawlakFrame.toReflexiveGraph (discrete (Fin 2)),
    sumRel pentagonPawlakFrame.relDia Set.univ, sumRel pentagonPawlakFrame.relBox Set.univ,
    sumGraph_isDiaCompatible pentagonPawlakFrame.isDiaCompatible_relDia
      (isDiaCompatible_discrete _),
    sumGraph_isBoxCompatible pentagonPawlakFrame.isBoxCompatible_relBox
      (isBoxCompatible_discrete _)⟩
private lemma nonDistribPawlakFrame_isEReflexive : nonDistribPawlakFrame.IsEReflexive := by
  rw [GraphBasedFrame.isEReflexive_iff]
  refine ⟨sumRel_subset_iff.mpr ⟨Subset.rfl, subset_univ _⟩, ?_⟩
  change (sumRel _ SetRel.id).inv ⊆ _; rw [sumRel_inv]
  exact sumRel_subset_iff.mpr ⟨Subset.rfl, subset_univ _⟩

/-- Finite Pawlak hyper-constructivist approximation space on `Fin 3 ⊕ Fin 2` whose underlying
graph is neither symmetric nor transitive and whose concept lattice is non-distributive. -/
def nonDistribPawlakSpace : HyperConstructivistApproxSpace (Fin 3 ⊕ Fin 2) :=
  HyperConstructivistApproxSpace.ofIsEReflexive nonDistribPawlakFrame
    nonDistribPawlakFrame_isEReflexive
private abbrev ns := nonDistribPawlakSpace
@[simp] private lemma ns_edge : ns.edge = sumRel pG.edge SetRel.id := rfl
@[simp] private lemma ns_relDia : ns.relDia = sumRel pG.converseEdge Set.univ := rfl
private lemma dia_atom_le_coatom_iff {Z : Type*} (F : GraphBasedFrame Z) (u v : Z) :
    F.diaConcept (F.atomConcept u) ≤ F.coatomConcept v ↔ (v, u) ∉ F.relDia := by
  rw [F.le_coatomConcept_iff, F.diaConcept_intent, F.atomConcept_extent,
    F.isDiaCompatible_relDia.relSqLower_cl10, mem_relSqLower_singleton]
private lemma concept_le_iff_coatom {Z : Type*} (G : ReflexiveGraph Z) (c d : G.ConceptLattice) :
    c ≤ d ↔ ∀ z : Z, d ≤ G.coatomConcept z → c ≤ G.coatomConcept z := by
  simp only [G.le_coatomConcept_iff]; exact Concept.intent_subset_intent_iff.symm
private lemma concept_eq_bot_iff {Z : Type*} (G : ReflexiveGraph Z) (c : G.ConceptLattice) :
    c = ⊥ ↔ ∀ z : Z, ¬ G.atomConcept z ≤ c := by
  rw [← le_bot_iff, ← Concept.extent_subset_extent_iff, G.bot_extent, subset_empty_iff,
    eq_empty_iff_forall_notMem]; simp [G.atomConcept_le_iff]

/-- Joint non-vacuity properties of `nonDistribPawlakSpace`: it is Pawlak, $E$ is neither
symmetric nor transitive, its concept lattice is non-distributive, and it admits a concept $c$
with $\bot < \Box c < c < \Diamond c < \top$. -/
theorem nonDistribPawlakSpace_spec :
    nonDistribPawlakSpace.IsPawlak ∧ ¬ nonDistribPawlakSpace.edge.IsSymm ∧
      ¬ nonDistribPawlakSpace.edge.IsTrans ∧
      (∃ a b c : nonDistribPawlakSpace.ConceptLattice, (a ⊔ b) ⊓ c ≠ (a ⊓ c) ⊔ (b ⊓ c)) ∧
      (∃ c : nonDistribPawlakSpace.ConceptLattice,
        ⊥ < nonDistribPawlakSpace.boxConcept c ∧ nonDistribPawlakSpace.boxConcept c < c ∧
          c < nonDistribPawlakSpace.diaConcept c ∧ nonDistribPawlakSpace.diaConcept c < ⊤) := by
  have hSymm : ns.IsESymmetric := by
    rw [HyperConstructivistApproxSpace.isESymmetric_iff, GraphBasedFrame.isESymmetric_iff]
    change (sumRel _ Set.univ).inv ⊆ _ ∧ (sumRel _ Set.univ).inv ⊆ _; rw [sumRel_inv, sumRel_inv]
    exact ⟨sumRel_subset_iff.mpr ⟨Subset.rfl, subset_univ _⟩,
      sumRel_subset_iff.mpr ⟨Subset.rfl, subset_univ _⟩⟩
  have hTrans : ns.IsETransitive := by
    rw [HyperConstructivistApproxSpace.isETransitive_iff, GraphBasedFrame.isETransitive_iff]
    change (sumGraph _ _).compBox (sumRel _ _) (sumRel _ _) ⊆ _ ∧
      (sumGraph _ _).compDia (sumRel _ _) (sumRel _ _) ⊆ _
    rw [sumGraph_compBox, sumGraph_compDia]
    exact ⟨sumRel_subset_iff.mpr ⟨pG.isBoxCompatible_edge.compBox_edge.subset, subset_univ _⟩,
      sumRel_subset_iff.mpr ⟨pG.isDiaCompatible_converseEdge.compDia_converseEdge.subset,
        subset_univ _⟩⟩
  have hPawlak : ns.IsPawlak := ns.isPawlak_iff.mpr
    (nonDistribPawlakFrame.isPawlak_iff.mpr ⟨nonDistribPawlakFrame_isEReflexive, hSymm, hTrans⟩)
  have hNotSymm : ¬ ns.edge.IsSymm := fun h ↦ by
    have h10 := h.symm (Sum.inl (0 : Fin 3)) (Sum.inl (1 : Fin 3)) (by simp); simp at h10
  have hNotTrans : ¬ ns.edge.IsTrans := fun h ↦ by
    have h02 := h.trans (Sum.inl (0 : Fin 3)) (Sum.inl (1 : Fin 3)) (Sum.inl (2 : Fin 3))
      (by simp) (by simp); simp at h02
  have hNonDist : ∃ a b c : ns.ConceptLattice, (a ⊔ b) ⊓ c ≠ (a ⊓ c) ⊔ (b ⊓ c) := by
    let a := ns.atomConcept (.inl 2); let b := ns.atomConcept (.inl 0)
    let c := ns.coatomConcept (.inl 0)
    have hac : a ≤ c := by simp [a, c]
    have hbc : b ⊓ c = ⊥ := (concept_eq_bot_iff _ _).mpr fun z hz ↦ by
      rcases le_inf_iff.mp hz with ⟨hb, hc⟩; rcases z with x | y
      · have hx2 := hb.trans (show b ≤ ns.coatomConcept (.inl 2) by simp [b])
        simp only [c, le_coatomConcept_iff, atomConcept_intent, mem_upPolar_iff,
          mem_singleton_iff, forall_eq, ns_edge, mem_sumRel_inl,
          GraphBasedFrame.mem_pentagonGraph_edge] at hx2 hc
        match x with | 0 | 1 | 2 => revert hx2 hc; decide
      · exact absurd (hb.trans (show b ≤ ns.coatomConcept (.inr y) by simp [b])) (by simp)
    have h1_in : ns.atomConcept (.inl 1) ≤ (a ⊔ b) ⊓ c :=
      le_inf ((concept_le_iff_coatom _ _ _).mpr fun z hz ↦ by
        rcases sup_le_iff.mp hz with ⟨ha, hb⟩; rcases z with x | y
        · simp only [a, b, le_coatomConcept_iff, atomConcept_intent, mem_upPolar_iff,
            mem_singleton_iff, forall_eq, ns_edge, mem_sumRel_inl,
            GraphBasedFrame.mem_pentagonGraph_edge] at ha hb ⊢
          match x with | 0 | 1 | 2 => revert ha hb; decide
        · simp) (by simp [c])
    have h1_not : ¬ ns.atomConcept (.inl 1) ≤ a := fun h1 ↦
      absurd (h1.trans (show a ≤ ns.coatomConcept (.inl 1) by simp [a])) (by simp)
    refine ⟨a, b, c, fun hEq ↦ h1_not ?_⟩
    rw [inf_eq_left.mpr hac, hbc, sup_bot_eq] at hEq; exact hEq ▸ h1_in
  have hChain : ∃ c : ns.ConceptLattice,
      ⊥ < ns.boxConcept c ∧ ns.boxConcept c < c ∧ c < ns.diaConcept c ∧ ns.diaConcept c < ⊤ := by
    let c := ns.atomConcept (.inl 2) ⊔ ns.atomConcept (.inr 0)
    have hc_inr1 : c ≤ ns.coatomConcept (.inr 1) := sup_le (by simp) (by simp)
    have hdia_not : ¬ ns.diaConcept (ns.atomConcept (.inr 0)) ≤ ns.coatomConcept (.inr 1) := by
      rw [dia_atom_le_coatom_iff]; simp
    refine ⟨c, lt_of_le_of_ne bot_le fun hEq ↦ ?_,
      lt_of_le_of_ne (hPawlak.boxConcept_le c) fun hEq ↦ ?_,
      lt_of_le_of_ne (hPawlak.le_diaConcept c) fun hEq ↦ ?_,
      lt_of_le_of_ne le_top fun hEq ↦ ?_⟩
    · have h2_box : ns.atomConcept (.inl 2) ≤ ns.boxConcept c :=
        (hPawlak.gc_diaConcept_boxConcept _ _).mp <| le_sup_of_le_left <|
          (concept_le_iff_coatom _ _ _).mpr fun z hz ↦ by
            rw [dia_atom_le_coatom_iff]; cases z with | inl _ => simpa using hz | inr _ => simp
      exact absurd ((hEq ▸ h2_box).trans bot_le :
        ns.atomConcept (.inl 2) ≤ ns.coatomConcept (.inl 2)) (by simp)
    · exact hdia_not <| ((hPawlak.gc_diaConcept_boxConcept _ _).mpr
        (le_sup_right.trans hEq.symm.le)).trans hc_inr1
    · exact hdia_not <| (hPawlak.gc_diaConcept_boxConcept.monotone_l le_sup_right).trans
        (hEq.symm.le.trans hc_inr1)
    · have hdia_inl1 : ns.diaConcept c ≤ ns.coatomConcept (.inl 1) := by
        rw [hPawlak.diaConcept_sup]
        exact sup_le (by rw [dia_atom_le_coatom_iff]; simp) (by rw [dia_atom_le_coatom_iff]; simp)
      exact absurd (le_top.trans (hEq ▸ hdia_inl1) :
        ns.atomConcept (.inl 1) ≤ ns.coatomConcept (.inl 1)) (by simp)
  exact ⟨hPawlak, hNotSymm, hNotTrans, hNonDist, hChain⟩

/-- No Kripke frame $(S, R)$ has concept lattice order-isomorphic to that of
`nonDistribPawlakSpace`. -/
theorem isEmpty_orderIso_ofKripke_nonDistribPawlakSpace (S : Type*) (R : SetRel S S) :
    IsEmpty ((GraphBasedFrame.ofKripke R).ConceptLattice ≃o
      nonDistribPawlakSpace.ConceptLattice) :=
  ⟨fun e ↦
    let f : Set S ≃o ns.ConceptLattice := (discreteConceptOrderIso S).symm.trans e
    let ⟨a, b, c, hne⟩ := nonDistribPawlakSpace_spec.2.2.2.1
    hne (by simpa only [map_inf, map_sup, OrderIso.apply_symm_apply] using
      congrArg f (inf_sup_right (f.symm a) (f.symm b) (f.symm c)))⟩
end DisjointSumWitness

end Papers.arxiv_2403_14026
