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

public import Mathlib.Order.WithBot
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2403_14026.GraphBasedModels

/-!
# Case Studies on Informational Entropy: Social Media Networks and Rashomon

Section 3 (`\label{ssec:twocases studies}`, `MRP_graph.tex`, lines 1166–1532) of Conradie,
Manoorkar, Palmigiano, and Panettiere, *"Modal reduction principles: a parametric shift to graphs"*
(`arXiv:2403.14026v1`), formalized under standard Lean axioms.

## Main declarations

- `RashomonAgent`, `RashomonMainChar`, `rashomonGraph`, `rashomonConceptOrderIso`,
  `rashomonConceptLattice_distrib`: the four-agent *Rashomon* reflexive graph and its nine-element
  distributive concept lattice.
- `rashomonRelB`, `rashomonRelL`, `rashomonRelS`, `gc_rashomonDiaB_rashomonBoxB`,
  `gc_rashomonDiaL_rashomonBoxL`, `gc_rashomonDiaS_rashomonBoxS`,
  `rashomonBoxB_sup_rashomonBoxL_sup_rashomonBoxS`,
  `rashomonDiaB_inf_rashomonDiaL_inf_rashomonDiaS`: $E$-compatible agent testimony relations,
  adjoint modalities, rough-approximation laws, and collective recovery identities.

## Source correspondence

- **§3.1 Social media news network & echo chambers** (`MRP_graph.tex`, lines 1171–1202):
  `GraphBasedModel.satisfies_iff_forall_edge`, `GraphBasedModel.refutes_iff_forall_edge`,
  `GraphBasedModel.not_refutes_of_satisfies`,
  `GraphBasedModel.exists_source_satisfies_of_not_refutes`, `pentagonSourceRefutesModel`,
  `exists_edge_refutes_and_satisfies`, `GraphBasedModel.refutes_iff_of_preimage_edge_eq`,
  `GraphBasedModel.satisfies_iff_of_image_edge_eq`,
  `GraphBasedFrame.boxConcept_extent_subset_of_edge_subset`,
  `GraphBasedFrame.diaConcept_intent_subset_of_converseEdge_subset`.
- **§3.2 Rashomon graph, 9-element distributive lattice & modalities** (lines 1203–1532):
  `RashomonAgent`, `RashomonMainChar`, `rashomonGraph`, `rashomonGraph_isTrans`,
  `rashomonGraph_cl10_eq_self_iff`, `rashomonBot`..`rashomonTop`, `rashomonConceptEquivFin9`,
  `natCard_rashomonConceptLattice`, `rashomonConceptOrderIso`, `rashomonConceptLattice_distrib`,
  `rashomonRelB`, `rashomonRelL`, `rashomonRelS`, `gc_rashomonDiaB_rashomonBoxB`,
  `gc_rashomonDiaL_rashomonBoxL`, `gc_rashomonDiaS_rashomonBoxS`, `RashomonMainChar.box_le`,
  `RashomonMainChar.le_dia`, `RashomonMainChar.le_box_dia`, `RashomonMainChar.dia_box_le`,
  `RashomonMainChar.box_le_box_box`, `RashomonMainChar.dia_dia_le_dia`,
  `rashomonBoxB_sup_rashomonBoxL_sup_rashomonBoxS`,
  `rashomonDiaB_inf_rashomonDiaL_inf_rashomonDiaS`.

## Formalization Notes

- In `arXiv:2403.14026v1`, §3.2 (`MRP_graph.tex`, lines 1364–1511), the red descending arrows in
  the three Hasse diagrams depict $\Box_b$, $\Box_\ell$, and $\Box_s$, whereas the blue ascending
  arrows in the first ($s \mapsto bs$, $\ell s \mapsto b\ell s$), second ($b \mapsto b\ell$,
  $bs \mapsto b\ell s$), and third ($b \mapsto bs$, $b\ell \mapsto b\ell s$) diagrams are not left
  adjoints to $\Box_b$, $\Box_\ell$, and $\Box_s$ (`not_galoisConnection_tikzBlueB_rashomonBoxB`,
  `not_galoisConnection_tikzBlueL_rashomonBoxL`, `not_galoisConnection_tikzBlueS_rashomonBoxS`):
  the first and third diagrams interchange $\Diamond_b$ ($b \mapsto bs$, $b\ell \mapsto b\ell s$)
  and $\Diamond_s$ ($s \mapsto bs$, $\ell s \mapsto b\ell s$), and the second shifts $\Diamond_\ell$
  ($\ell \mapsto b\ell$, $\ell s \mapsto b\ell s$) to $\{b, bs\}$. All algebraic claims in lines
  1513–1517 hold verbatim for the true adjoint pairs $\Diamond_u \dashv \Box_u$.
-/

@[expose] public section

namespace Papers.arxiv_2403_14026
open Set

/-! ### 1. Social media news network and echo chambers (§3.1) -/

namespace GraphBasedModel
section SocialMedia
variable {Z P : Type*} (M : GraphBasedModel Z P)
/-- Universal follower-equilibrium clause: `z` confirms `φ` iff no $E$-follower refutes `φ`. -/
theorem satisfies_iff_forall_edge (z : Z) (φ : NDModalStarFormula P) :
    M.Satisfies z φ ↔ ∀ z', (z, z') ∈ M.frame.edge → ¬ M.Refutes z' φ := by
  rw [M.satisfies_iff_mem_extent, ← (M.evalStarFormula φ).lowerPolar_intent, mem_lowerPolar_iff]
  exact ⟨fun h z' hE hz' ↦ h ((M.refutes_iff_mem_intent z' φ).mp hz') hE,
    fun h z' hz' hE ↦ h z' hE ((M.refutes_iff_mem_intent z' φ).mpr hz')⟩
/-- Universal source-equilibrium clause: `z` refutes `φ` iff no $E$-source confirms `φ`. -/
theorem refutes_iff_forall_edge (z : Z) (φ : NDModalStarFormula P) :
    M.Refutes z φ ↔ ∀ z', (z', z) ∈ M.frame.edge → ¬ M.Satisfies z' φ := by
  rw [M.refutes_iff_mem_intent, ← (M.evalStarFormula φ).upperPolar_extent, mem_upperPolar_iff]
  exact ⟨fun h z' hE hz' ↦ h ((M.satisfies_iff_mem_extent z' φ).mp hz') hE,
    fun h z' hz' hE ↦ h z' hE ((M.satisfies_iff_mem_extent z' φ).mpr hz')⟩
/-- Reflexivity of $E$ ensures that any account confirming `φ` does not refute `φ`. -/
theorem not_refutes_of_satisfies {z : Z} {φ : NDModalStarFormula P} (h : M.Satisfies z φ) :
    ¬ M.Refutes z φ := (M.satisfies_iff_forall_edge z φ).mp h z (M.frame.edge.refl z)
/-- Any account `z` not refuting `φ` has an $E$-predecessor (source) `z''` confirming `φ`. -/
theorem exists_source_satisfies_of_not_refutes {z : Z} {φ : NDModalStarFormula P}
    (h : ¬ M.Refutes z φ) : ∃ z'', (z'', z) ∈ M.frame.edge ∧ M.Satisfies z'' φ := by
  rw [M.refutes_iff_forall_edge] at h; push Not at h; exact h
/-- Accounts with the same information sources refute the exact same $\mathcal{L}^*$-formulas. -/
theorem refutes_iff_of_preimage_edge_eq {z₁ z₂ : Z}
    (h : {w | (w, z₁) ∈ M.frame.edge} = {w | (w, z₂) ∈ M.frame.edge})
    (φ : NDModalStarFormula P) : M.Refutes z₁ φ ↔ M.Refutes z₂ φ := by
  have hw (w : Z) : (w, z₁) ∈ M.frame.edge ↔ (w, z₂) ∈ M.frame.edge := Set.ext_iff.mp h w
  simp only [M.refutes_iff_forall_edge, hw]
/-- Accounts with the same followers confirm the exact same $\mathcal{L}^*$-formulas. -/
theorem satisfies_iff_of_image_edge_eq {z₁ z₂ : Z}
    (h : {w | (z₁, w) ∈ M.frame.edge} = {w | (z₂, w) ∈ M.frame.edge})
    (φ : NDModalStarFormula P) : M.Satisfies z₁ φ ↔ M.Satisfies z₂ φ := by
  have hw (w : Z) : (z₁, w) ∈ M.frame.edge ↔ (z₂, w) ∈ M.frame.edge := Set.ext_iff.mp h w
  simp only [M.satisfies_iff_forall_edge, hw]
end SocialMedia
end GraphBasedModel

/-- Witness social-media model on `pentagonFrame` assigning the news item to $(\{1, 2\}, \{0\})$. -/
def pentagonSourceRefutesModel : GraphBasedModel (Fin 3) Unit :=
  ⟨GraphBasedFrame.pentagonFrame, fun _ ↦ GraphBasedFrame.pentagonGraph.coatomConcept 0⟩
/-- Concrete witness: source `0` of follower `1` refutes `p` while follower `1` confirms `p`. -/
theorem pentagonSourceRefutesModel_edge_refutes_satisfies :
    ((0 : Fin 3), (1 : Fin 3)) ∈ pentagonSourceRefutesModel.frame.edge ∧
      pentagonSourceRefutesModel.Refutes 0 (.var ()) ∧
      pentagonSourceRefutesModel.Satisfies 1 (.var ()) :=
  ⟨by change ((0 : Fin 3), (1 : Fin 3)) ∈ GraphBasedFrame.pentagonGraph.edge; simp,
    (pentagonSourceRefutesModel.refutes_iff_mem_intent 0 (.var ())).mpr
      (GraphBasedFrame.pentagonGraph.subset_cl01 {0} (mem_singleton 0)),
    (pentagonSourceRefutesModel.satisfies_iff_mem_extent 1 (.var ())).mpr
      (show (1 : Fin 3) ∈ GraphBasedFrame.pentagonGraph.downPolar {0} by simp)⟩
/-- Existence of accounts `(z, z') ∈ E` such that source `z` refutes `p` while `z'` confirms `p`. -/
theorem exists_edge_refutes_and_satisfies :
    ∃ (M : GraphBasedModel (Fin 3) Unit) (z z' : Fin 3),
      (z, z') ∈ M.frame.edge ∧ M.Refutes z (.var ()) ∧ M.Satisfies z' (.var ()) :=
  ⟨pentagonSourceRefutesModel, 0, 1, pentagonSourceRefutesModel_edge_refutes_satisfies⟩

namespace GraphBasedFrame
section EchoChambers
variable {Z : Type*} (F : GraphBasedFrame Z)
/-- Under $E \subseteq R_\Box$, core news sources `(F.boxConcept c).extent` lie in `c.extent`. -/
theorem boxConcept_extent_subset_of_edge_subset (hBox : F.edge ⊆ F.relBox)
    (c : F.ConceptLattice) : (F.boxConcept c).extent ⊆ c.extent := by
  intro z hz; rw [F.boxConcept_extent, ReflexiveGraph.mem_relSqLower_iff] at hz
  rw [← c.lowerPolar_intent, mem_lowerPolar_iff]; exact fun x hx hE ↦ hz hx (hBox hE)
/-- Under $E \subseteq R_\Box$, `[R_\Box] c ≤ c` holds for every concept `c`. -/
theorem boxConcept_le_of_edge_subset (hBox : F.edge ⊆ F.relBox) (c : F.ConceptLattice) :
    F.boxConcept c ≤ c :=
  Concept.extent_subset_extent_iff.mp (F.boxConcept_extent_subset_of_edge_subset hBox c)
/-- Under $E \subseteq R_\Box$, `c.intent ⊆ (F.boxConcept c).intent` holds for every concept `c`. -/
theorem intent_subset_boxConcept_intent_of_edge_subset (hBox : F.edge ⊆ F.relBox)
    (c : F.ConceptLattice) : c.intent ⊆ (F.boxConcept c).intent :=
  Concept.intent_subset_intent_iff.mpr (F.boxConcept_le_of_edge_subset hBox c)
/-- Under $E^{-1} \subseteq R_\Diamond$, core followers `(F.diaConcept c).intent` lie in
`c.intent`. -/
theorem diaConcept_intent_subset_of_converseEdge_subset (hDia : F.converseEdge ⊆ F.relDia)
    (c : F.ConceptLattice) : (F.diaConcept c).intent ⊆ c.intent := by
  intro z hz; rw [F.diaConcept_intent, ReflexiveGraph.mem_relSqLower_iff] at hz
  rw [← c.upperPolar_extent, mem_upperPolar_iff]
  exact fun a ha hE ↦ hz ha (hDia (F.mem_converseEdge_iff.mpr hE))
/-- Under $E^{-1} \subseteq R_\Diamond$, `c ≤ ⟨R_\Diamond⟩ c` holds for every concept `c`. -/
theorem le_diaConcept_of_converseEdge_subset (hDia : F.converseEdge ⊆ F.relDia)
    (c : F.ConceptLattice) : c ≤ F.diaConcept c :=
  Concept.intent_subset_intent_iff.mp (F.diaConcept_intent_subset_of_converseEdge_subset hDia c)
/-- Under $E^{-1} \subseteq R_\Diamond$, `c.extent ⊆ (F.diaConcept c).extent` holds for all `c`. -/
theorem extent_subset_diaConcept_extent_of_converseEdge_subset
    (hDia : F.converseEdge ⊆ F.relDia) (c : F.ConceptLattice) :
    c.extent ⊆ (F.diaConcept c).extent :=
  Concept.extent_subset_extent_iff.mpr (F.le_diaConcept_of_converseEdge_subset hDia c)
end EchoChambers
end GraphBasedFrame

namespace GraphBasedModel
section EchoChamberModels
variable {Z P : Type*} (M : GraphBasedModel Z P)
/-- Under $E \subseteq R_\Box$, confirming $\Box \varphi$ implies confirming $\varphi$. -/
theorem satisfies_of_satisfies_box (hBox : M.frame.edge ⊆ M.frame.relBox) {z : Z}
    {φ : NDModalStarFormula P} (h : M.Satisfies z (.box φ)) : M.Satisfies z φ :=
  (M.satisfies_iff_mem_extent z φ).mpr <|
    M.frame.boxConcept_extent_subset_of_edge_subset hBox _
      ((M.satisfies_iff_mem_extent z (.box φ)).mp h)
/-- Under $E^{-1} \subseteq R_\Diamond$, refuting $\Diamond \varphi$ implies refuting $\varphi$. -/
theorem refutes_of_refutes_dia (hDia : M.frame.converseEdge ⊆ M.frame.relDia) {z : Z}
    {φ : NDModalStarFormula P} (h : M.Refutes z (.dia φ)) : M.Refutes z φ :=
  (M.refutes_iff_mem_intent z φ).mpr <|
    M.frame.diaConcept_intent_subset_of_converseEdge_subset hDia _
      ((M.refutes_iff_mem_intent z (.dia φ)).mp h)
/-- Under $E^{-1} \subseteq R_\Diamond$, confirming $\varphi$ implies confirming
$\Diamond \varphi$. -/
theorem satisfies_dia_of_satisfies (hDia : M.frame.converseEdge ⊆ M.frame.relDia) {z : Z}
    {φ : NDModalStarFormula P} (h : M.Satisfies z φ) : M.Satisfies z (.dia φ) :=
  (M.satisfies_iff_mem_extent z (.dia φ)).mpr <|
    M.frame.extent_subset_diaConcept_extent_of_converseEdge_subset hDia _
      ((M.satisfies_iff_mem_extent z φ).mp h)
end EchoChamberModels
end GraphBasedModel

/-! ### 2. Rashomon witness graph and 9-element distributive concept lattice (§3.2) -/

/-- The four testifying characters $Z = \{z_b, z_\ell, z_s, z_w\}$ in the *Rashomon* case study. -/
inductive RashomonAgent : Type
  /-- The bandit ($z_b$). -/ | bandit : RashomonAgent
  /-- The samurai's wife ($z_\ell$). -/ | wife : RashomonAgent
  /-- The samurai ($z_s$). -/ | samurai : RashomonAgent
  /-- The woodcutter witness ($z_w$). -/ | woodcutter : RashomonAgent
  deriving DecidableEq
/-- Default inhabitant `bandit` of `RashomonAgent`. -/
instance RashomonAgent.instInhabited : Inhabited RashomonAgent := ⟨.bandit⟩
/-- Finite enumeration `{bandit, wife, samurai, woodcutter}` of `RashomonAgent`. -/
instance RashomonAgent.instFintype : Fintype RashomonAgent where
  elems := {.bandit, .wife, .samurai, .woodcutter}
  complete x := by cases x <;> decide
/-- There are `4` testifying characters in `RashomonAgent`. -/
@[simp] lemma card_rashomonAgent : Fintype.card RashomonAgent = 4 := rfl

/-- The three main protagonists $\{b, \ell, s\}$ in the *Rashomon* case study. -/
inductive RashomonMainChar : Type
  /-- The bandit ($b$). -/ | bandit : RashomonMainChar
  /-- The samurai's wife ($\ell$). -/ | wife : RashomonMainChar
  /-- The samurai ($s$). -/ | samurai : RashomonMainChar
  deriving DecidableEq
/-- Default inhabitant `bandit` of `RashomonMainChar`. -/
instance RashomonMainChar.instInhabited : Inhabited RashomonMainChar := ⟨.bandit⟩
/-- Finite enumeration `{bandit, wife, samurai}` of `RashomonMainChar`. -/
instance RashomonMainChar.instFintype : Fintype RashomonMainChar where
  elems := {.bandit, .wife, .samurai}
  complete u := by cases u <;> decide
/-- Inclusion of the three main protagonists into all four *Rashomon* testimonies. -/
def RashomonMainChar.toAgent : RashomonMainChar → RashomonAgent
  | .bandit => .bandit | .wife => .wife | .samurai => .samurai
private lemma toAgent_injective : Function.Injective RashomonMainChar.toAgent := by
  intro u v h; cases u <;> cases v <;> cases h <;> rfl
private lemma toAgent_ne_woodcutter (u : RashomonMainChar) : u.toAgent ≠ .woodcutter := by
  cases u <;> decide
private lemma exists_toAgent_of_ne_woodcutter {x : RashomonAgent} (hx : x ≠ .woodcutter) :
    ∃ u : RashomonMainChar, u.toAgent = x := by
  cases x with
  | bandit => exact ⟨.bandit, rfl⟩ | wife => exact ⟨.wife, rfl⟩ | samurai => exact ⟨.samurai, rfl⟩
  | woodcutter => exact False.elim (hx rfl)

/-- Moral-compatibility reflexive graph $(Z, E)$ of the *Rashomon* testimonies: $(x, y) \in E$
iff $x = y$ or $x$ is the woodcutter $z_w$. -/
def rashomonGraph : ReflexiveGraph RashomonAgent :=
  ⟨{p : RashomonAgent × RashomonAgent | p.1 = p.2 ∨ p.1 = .woodcutter}, ⟨fun _ ↦ Or.inl rfl⟩⟩
/-- Membership in `rashomonGraph.edge` holds iff `x = y` or `x = .woodcutter`. -/
@[simp] lemma mem_rashomonGraph_edge {x y : RashomonAgent} :
    (x, y) ∈ rashomonGraph.edge ↔ x = y ∨ x = .woodcutter := Iff.rfl
/-- Transitivity of the *Rashomon* moral-compatibility relation $E$. -/
theorem rashomonGraph_isTrans : rashomonGraph.edge.IsTrans :=
  ⟨fun {_ _ _} hxy hyz ↦ (mem_rashomonGraph_edge.mp hxy).elim (fun h ↦ h ▸ hyz) Or.inr⟩

private lemma rashomonGraph_upPolar_of_mem {B : Set RashomonAgent} (h : .woodcutter ∈ B) :
    rashomonGraph.upPolar B = ∅ := eq_empty_of_forall_notMem fun _ hy ↦ hy h (Or.inr rfl)
private lemma rashomonGraph_upPolar_of_notMem {B : Set RashomonAgent} (h : .woodcutter ∉ B) :
    rashomonGraph.upPolar B = Bᶜ := by
  ext y; simp only [ReflexiveGraph.mem_upPolar_iff, mem_rashomonGraph_edge, mem_compl_iff]
  exact ⟨fun hy hyB ↦ hy hyB (Or.inl rfl),
    fun hyB a haB hE ↦ hE.elim (fun hay ↦ hyB (hay ▸ haB)) (fun haw ↦ h (haw ▸ haB))⟩
private lemma rashomonGraph_downPolar_of_mem {Y : Set RashomonAgent} (h : .woodcutter ∈ Y) :
    rashomonGraph.downPolar Y = Yᶜ := by
  ext a; simp only [ReflexiveGraph.mem_downPolar_iff, mem_rashomonGraph_edge, mem_compl_iff]
  exact ⟨fun ha haY ↦ ha haY (Or.inl rfl),
    fun haY y hyY hE ↦ hE.elim (fun hay ↦ haY (hay.symm ▸ hyY)) (fun haw ↦ haY (haw.symm ▸ h))⟩
private lemma rashomonGraph_cl10_of_mem {B : Set RashomonAgent} (h : .woodcutter ∈ B) :
    rashomonGraph.cl10 B = Set.univ := by
  rw [ReflexiveGraph.cl10_def, rashomonGraph_upPolar_of_mem h, ReflexiveGraph.downPolar_empty]
private lemma rashomonGraph_cl10_of_notMem {B : Set RashomonAgent} (h : .woodcutter ∉ B) :
    rashomonGraph.cl10 B = B := by
  rw [ReflexiveGraph.cl10_def, rashomonGraph_upPolar_of_notMem h,
    rashomonGraph_downPolar_of_mem h, compl_compl]
private lemma rashomonGraph_cl01_of_mem {Y : Set RashomonAgent} (h : .woodcutter ∈ Y) :
    rashomonGraph.cl01 Y = Y := by
  rw [ReflexiveGraph.cl01_def, rashomonGraph_downPolar_of_mem h,
    rashomonGraph_upPolar_of_notMem (by simp [h]), compl_compl]

/-- Exact characterization of closed extents of `rashomonGraph`: `cl10 B = B` iff membership of
the woodcutter forces `B = Set.univ`. -/
theorem rashomonGraph_cl10_eq_self_iff {B : Set RashomonAgent} :
    rashomonGraph.cl10 B = B ↔ (.woodcutter ∈ B → B = Set.univ) := by
  refine ⟨fun hEq hw ↦ hEq.symm.trans (rashomonGraph_cl10_of_mem hw), fun h ↦ ?_⟩
  by_cases hw : .woodcutter ∈ B
  · rw [h hw, ReflexiveGraph.cl10_def, ReflexiveGraph.upPolar_univ, ReflexiveGraph.downPolar_empty]
  · exact rashomonGraph_cl10_of_notMem hw

/-- Formal concept `(B, Bᶜ)` of `rashomonGraph` for any `B` avoiding the woodcutter. -/
def rashomonConceptOfNotMem (B : Set RashomonAgent) (hB : .woodcutter ∉ B) :
    rashomonGraph.ConceptLattice :=
  ⟨B, Bᶜ, by exact rashomonGraph_upPolar_of_notMem hB,
    by exact (rashomonGraph_downPolar_of_mem hB).trans (compl_compl B)⟩
/-- Extent of `rashomonConceptOfNotMem B hB` equals `B`. -/
@[simp] lemma rashomonConceptOfNotMem_extent (B : Set RashomonAgent) (hB : .woodcutter ∉ B) :
    (rashomonConceptOfNotMem B hB).extent = B := rfl
/-- Intent of `rashomonConceptOfNotMem B hB` equals `Bᶜ`. -/
@[simp] lemma rashomonConceptOfNotMem_intent (B : Set RashomonAgent) (hB : .woodcutter ∉ B) :
    (rashomonConceptOfNotMem B hB).intent = Bᶜ := rfl

/-- Bottom concept $(\varnothing, b\ell sw)$ of `rashomonGraph`. -/
def rashomonBot : rashomonGraph.ConceptLattice := ⊥
/-- Atom concept $(b, \ell sw)$ of `rashomonGraph`. -/
def rashomonB : rashomonGraph.ConceptLattice := rashomonConceptOfNotMem {.bandit} (by simp)
/-- Atom concept $(\ell, bsw)$ of `rashomonGraph`. -/
def rashomonL : rashomonGraph.ConceptLattice := rashomonConceptOfNotMem {.wife} (by simp)
/-- Atom concept $(s, b\ell w)$ of `rashomonGraph`. -/
def rashomonS : rashomonGraph.ConceptLattice := rashomonConceptOfNotMem {.samurai} (by simp)
/-- Concept $(b\ell, sw)$ of `rashomonGraph`. -/
def rashomonBL : rashomonGraph.ConceptLattice := rashomonConceptOfNotMem {.bandit, .wife} (by simp)
/-- Concept $(bs, \ell w)$ of `rashomonGraph`. -/
def rashomonBS : rashomonGraph.ConceptLattice :=
  rashomonConceptOfNotMem {.bandit, .samurai} (by simp)
/-- Concept $(\ell s, bw)$ of `rashomonGraph`. -/
def rashomonLS : rashomonGraph.ConceptLattice := rashomonConceptOfNotMem {.wife, .samurai} (by simp)
/-- Coatom concept $(b\ell s, w)$ of `rashomonGraph`. -/
def rashomonBLS : rashomonGraph.ConceptLattice :=
  rashomonConceptOfNotMem {.bandit, .wife, .samurai} (by simp)
/-- Top concept $(b\ell sw, \varnothing)$ of `rashomonGraph`. -/
def rashomonTop : rashomonGraph.ConceptLattice := ⊤

/-- Explicit enumeration of the 9 formal concepts of `rashomonGraph` indexed by `Fin 9`. -/
def rashomonConceptOfFin9 : Fin 9 → rashomonGraph.ConceptLattice
  | 0 => rashomonBot | 1 => rashomonB | 2 => rashomonL | 3 => rashomonS | 4 => rashomonBL
  | 5 => rashomonBS | 6 => rashomonLS | 7 => rashomonBLS | 8 => rashomonTop

/-- Bijection between `rashomonGraph.ConceptLattice` and `Fin 9` enumerating all 9 concepts. -/
noncomputable def rashomonConceptEquivFin9 : rashomonGraph.ConceptLattice ≃ Fin 9 where
  toFun c := by
    classical
    exact if .woodcutter ∈ c.extent then 8
      else if .bandit ∈ c.extent then
        if .wife ∈ c.extent then (if .samurai ∈ c.extent then 7 else 4)
        else (if .samurai ∈ c.extent then 5 else 1)
      else if .wife ∈ c.extent then (if .samurai ∈ c.extent then 6 else 2)
      else (if .samurai ∈ c.extent then 3 else 0)
  invFun := rashomonConceptOfFin9
  left_inv c := by
    classical
    by_cases hw : .woodcutter ∈ c.extent
    · simp only [hw, ↓reduceIte, rashomonConceptOfFin9, rashomonTop]
      exact Concept.ext <| rashomonGraph.top_extent.trans <|
        (rashomonGraph_cl10_of_mem hw).symm.trans (rashomonGraph.concept_cl10_extent c)
    · simp only [hw, ↓reduceIte]
      by_cases hb : .bandit ∈ c.extent <;> by_cases hl : .wife ∈ c.extent <;>
        by_cases hs : .samurai ∈ c.extent <;>
        simp only [hb, hl, hs, ↓reduceIte, rashomonConceptOfFin9, rashomonBot, rashomonB,
          rashomonL, rashomonS, rashomonBL, rashomonBS, rashomonLS, rashomonBLS] <;>
        apply Concept.ext <;> ext x <;> cases x <;> simp [rashomonGraph.bot_extent, hb, hl, hs, hw]
  right_inv i := by
    classical
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
        simp [rashomonConceptOfFin9, rashomonBot, rashomonB, rashomonL, rashomonS, rashomonBL,
          rashomonBS, rashomonLS, rashomonBLS, rashomonTop, rashomonGraph.bot_extent,
          rashomonGraph.top_extent]

/-- Exhaustive classification of the 9 formal concepts of `rashomonGraph`. -/
theorem rashomonConcept_cases (c : rashomonGraph.ConceptLattice) :
    c = rashomonBot ∨ c = rashomonB ∨ c = rashomonL ∨ c = rashomonS ∨ c = rashomonBL ∨
      c = rashomonBS ∨ c = rashomonLS ∨ c = rashomonBLS ∨ c = rashomonTop := by
  rw [← rashomonConceptEquivFin9.symm_apply_apply c]
  exact match rashomonConceptEquivFin9 c with
    | 0 => Or.inl rfl | 1 => Or.inr (Or.inl rfl) | 2 => Or.inr (Or.inr (Or.inl rfl))
    | 3 => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 4 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | 5 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | 6 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | 7 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    | 8 => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-- The *Rashomon* concept lattice has cardinality `9`. -/
@[simp] theorem natCard_rashomonConceptLattice : Nat.card rashomonGraph.ConceptLattice = 9 :=
  Nat.card_eq_of_equiv_fin rashomonConceptEquivFin9

/-- Canonical order isomorphism between `rashomonGraph.ConceptLattice` and `Set RashomonMainChar`
topped with a new maximum element `⊤`. -/
noncomputable def rashomonConceptOrderIso :
    rashomonGraph.ConceptLattice ≃o WithTop (Set RashomonMainChar) where
  toFun c := by
    classical exact if .woodcutter ∈ c.extent then ⊤ else ↑(RashomonMainChar.toAgent ⁻¹' c.extent)
  invFun x := match x with
    | ⊤ => ⊤
    | (S : Set RashomonMainChar) => rashomonConceptOfNotMem (RashomonMainChar.toAgent '' S)
        (by rintro ⟨u, _, hu⟩; exact toAgent_ne_woodcutter u hu)
  left_inv c := by
    classical
    by_cases hw : .woodcutter ∈ c.extent
    · simp only [hw, ↓reduceIte]
      exact Concept.ext <| rashomonGraph.top_extent.trans <|
        (rashomonGraph_cl10_of_mem hw).symm.trans (rashomonGraph.concept_cl10_extent c)
    · simp only [hw, ↓reduceIte]; apply Concept.ext; ext x
      simp only [rashomonConceptOfNotMem_extent, mem_image, mem_preimage]
      refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ?_⟩
      obtain ⟨u, rfl⟩ := exists_toAgent_of_ne_woodcutter fun hxw ↦ hw (hxw ▸ hx)
      exact ⟨u, hx, rfl⟩
  right_inv x := by
    classical
    cases x with
    | top => simp [rashomonGraph.top_extent]
    | coe S =>
        have hw : .woodcutter ∉ RashomonMainChar.toAgent '' S := by
          rintro ⟨u, _, hu⟩; exact toAgent_ne_woodcutter u hu
        simp [hw, toAgent_injective.preimage_image]
  map_rel_iff' {c₁ c₂} := by
    classical dsimp only [Equiv.coe_fn_mk]
    by_cases hw₂ : .woodcutter ∈ c₂.extent
    · have hc₂ : c₂ = ⊤ := Concept.ext <| ((rashomonGraph_cl10_of_mem hw₂).symm.trans
        (rashomonGraph.concept_cl10_extent c₂)).symm.trans rashomonGraph.top_extent.symm
      subst hc₂; simp [rashomonGraph.top_extent]
    · by_cases hw₁ : .woodcutter ∈ c₁.extent
      · simp only [hw₁, hw₂, ↓reduceIte, top_le_iff, WithTop.coe_ne_top, false_iff]
        exact fun hle ↦ hw₂ (Concept.extent_subset_extent_iff.mpr hle hw₁)
      · simp only [hw₁, hw₂, ↓reduceIte, WithTop.coe_le_coe, ← Concept.extent_subset_extent_iff]
        refine ⟨fun h x hx ↦ ?_, fun h _ hu ↦ h hu⟩
        obtain ⟨u, rfl⟩ := exists_toAgent_of_ne_woodcutter fun hxw ↦ hw₁ (hxw ▸ hx)
        exact h hx

/-- Distributivity of the *Rashomon* concept lattice $\mathbb{L}$. -/
theorem rashomonConceptLattice_distrib (x y z : rashomonGraph.ConceptLattice) :
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) :=
  rashomonConceptOrderIso.injective <| by
    simpa only [map_inf, map_sup] using
      inf_sup_left (rashomonConceptOrderIso x) (rashomonConceptOrderIso y)
        (rashomonConceptOrderIso z)

/-! ### 3. Agent-specific epistemic relations, adjoint modalities, and knowable truth (§3.2) -/

section ParametricSingleEdge
private def rashomonAddEdge (u v : RashomonAgent) : SetRel RashomonAgent RashomonAgent :=
  rashomonGraph.edge ∪ {(u, v)}
private lemma isBoxCompatible_rashomonAddEdge {u v : RashomonAgent} (hv : v ≠ .woodcutter) :
    rashomonGraph.IsBoxCompatible (rashomonAddEdge u v) := by
  refine ⟨fun y ↦ (rashomonGraph_cl10_of_notMem fun h ↦
    ReflexiveGraph.mem_relSqLower_iff.mp h (mem_singleton y) (Or.inl (Or.inr rfl))).le,
    fun b ↦ ?_⟩
  by_cases hb : b = .woodcutter
  · subst hb
    have hEmpty : ReflexiveGraph.relSqUpper (rashomonAddEdge u v) {.woodcutter} = ∅ :=
      eq_empty_of_forall_notMem fun _ hy ↦ hy (mem_singleton _) (Or.inl (Or.inr rfl))
    rw [hEmpty, ReflexiveGraph.cl01_def, ReflexiveGraph.downPolar_empty,
      ReflexiveGraph.upPolar_univ]
  · refine (rashomonGraph_cl01_of_mem ?_).le; rw [ReflexiveGraph.mem_relSqUpper_singleton]
    exact fun h ↦ h.elim (fun hE ↦ hb (hE.elim id id)) (fun hEq ↦ hv (Prod.mk.inj hEq).2.symm)
private lemma boxOfCompatible_rashomonAddEdge_ofNotMem {u v : RashomonAgent}
    (hv : v ≠ .woodcutter) (B : Set RashomonAgent) (hB : .woodcutter ∉ B) :
    rashomonGraph.boxOfCompatible (rashomonAddEdge u v) (isBoxCompatible_rashomonAddEdge hv)
        (rashomonConceptOfNotMem B hB) =
      rashomonConceptOfNotMem {a ∈ B | a = u → v ∈ B} (fun h ↦ hB h.1) := by
  apply Concept.ext; ext a
  simp only [ReflexiveGraph.boxOfCompatible_extent, rashomonConceptOfNotMem_intent,
    rashomonConceptOfNotMem_extent, ReflexiveGraph.mem_relSqLower_iff, mem_compl_iff,
    rashomonAddEdge, mem_union, mem_rashomonGraph_edge, mem_singleton_iff, Prod.mk.injEq,
    mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨by_contra fun haB ↦ h haB (Or.inl (Or.inl rfl)),
      fun hau ↦ by_contra fun hvB ↦ h hvB (Or.inr ⟨hau, rfl⟩)⟩, ?_⟩
  rintro ⟨haB, hauv⟩ y hyB (hE | ⟨rfl, rfl⟩)
  · exact hE.elim (fun hay ↦ hyB (hay ▸ haB)) (fun haw ↦ hB (haw ▸ haB))
  · exact hyB (hauv rfl)
private lemma diaOfCompatible_rashomonAddEdge_ofNotMem {u v : RashomonAgent}
    (hv : v ≠ .woodcutter) (B : Set RashomonAgent) (hB : .woodcutter ∉ B) :
    rashomonGraph.diaOfCompatible (rashomonAddEdge u v).inv
        (rashomonGraph.isDiaCompatible_inv_iff.mpr (isBoxCompatible_rashomonAddEdge hv))
        (rashomonConceptOfNotMem B hB) =
      rashomonConceptOfNotMem {a | a ∈ B ∨ (a = v ∧ u ∈ B)}
        (fun h ↦ h.elim hB fun h' ↦ hv h'.1.symm) := by
  apply Concept.ext'; ext y
  simp only [ReflexiveGraph.diaOfCompatible_intent, ReflexiveGraph.relSqLower_inv,
    rashomonConceptOfNotMem_extent, rashomonConceptOfNotMem_intent,
    ReflexiveGraph.mem_relSqUpper_iff, rashomonAddEdge, mem_union, mem_rashomonGraph_edge,
    mem_singleton_iff, Prod.mk.injEq, mem_compl_iff, mem_ofPred_eq]
  refine ⟨fun h hy ↦ hy.elim (fun hyB ↦ h hyB (Or.inl (Or.inl rfl)))
      (fun ⟨hyv, huB⟩ ↦ h huB (Or.inr ⟨rfl, hyv⟩)), ?_⟩
  rintro h a haB ((rfl | rfl) | ⟨rfl, rfl⟩)
  · exact h (Or.inl haB)
  · exact hB haB
  · exact h (Or.inr ⟨rfl, haB⟩)
private lemma diaOfCompatible_rashomonAddEdge_top {u v : RashomonAgent} (hv : v ≠ .woodcutter) :
    rashomonGraph.diaOfCompatible (rashomonAddEdge u v).inv
        (rashomonGraph.isDiaCompatible_inv_iff.mpr (isBoxCompatible_rashomonAddEdge hv)) ⊤ = ⊤ := by
  apply Concept.ext'
  rw [ReflexiveGraph.diaOfCompatible_intent, ReflexiveGraph.relSqLower_inv,
    rashomonGraph.top_extent, rashomonGraph.top_intent]
  exact eq_empty_of_forall_notMem fun y hy ↦ hy (mem_univ y) (Or.inl (Or.inl rfl))
private lemma boxOfCompatible_rashomonAddEdge_le {u v : RashomonAgent} (hv : v ≠ .woodcutter)
    (c : rashomonGraph.ConceptLattice) :
    rashomonGraph.boxOfCompatible (rashomonAddEdge u v) (isBoxCompatible_rashomonAddEdge hv) c ≤
      c :=
  (GraphBasedFrame.mk rashomonGraph (rashomonAddEdge u v).inv (rashomonAddEdge u v)
    (rashomonGraph.isDiaCompatible_inv_iff.mpr (isBoxCompatible_rashomonAddEdge hv))
    (isBoxCompatible_rashomonAddEdge hv)).boxConcept_le_of_edge_subset subset_union_left c
private lemma le_diaOfCompatible_rashomonAddEdge {u v : RashomonAgent} (hv : v ≠ .woodcutter)
    (c : rashomonGraph.ConceptLattice) :
    c ≤ rashomonGraph.diaOfCompatible (rashomonAddEdge u v).inv
      (rashomonGraph.isDiaCompatible_inv_iff.mpr (isBoxCompatible_rashomonAddEdge hv)) c :=
  (GraphBasedFrame.mk rashomonGraph (rashomonAddEdge u v).inv (rashomonAddEdge u v)
    (rashomonGraph.isDiaCompatible_inv_iff.mpr (isBoxCompatible_rashomonAddEdge hv))
    (isBoxCompatible_rashomonAddEdge hv)).le_diaConcept_of_converseEdge_subset
    (fun _ hx ↦ Or.inl hx) c
private lemma boxOfCompatible_rashomonAddEdge_idem {u v : RashomonAgent} (hv : v ≠ .woodcutter)
    (c : rashomonGraph.ConceptLattice) :
    let box := rashomonGraph.boxOfCompatible (rashomonAddEdge u v)
      (isBoxCompatible_rashomonAddEdge hv)
    box (box c) = box c := by
  intro box; by_cases hw : .woodcutter ∈ c.extent
  · have hc : c = ⊤ := Concept.ext <| ((rashomonGraph_cl10_of_mem hw).symm.trans
      (rashomonGraph.concept_cl10_extent c)).symm.trans rashomonGraph.top_extent.symm
    have htop : box ⊤ = ⊤ := (rashomonGraph.gc_diaOfCompatible_inv_boxOfCompatible _ _).u_top
    rw [hc, htop, htop]
  · have hc : c = rashomonConceptOfNotMem c.extent hw := Concept.ext rfl
    dsimp only [box]
    rw [hc, boxOfCompatible_rashomonAddEdge_ofNotMem hv,
      boxOfCompatible_rashomonAddEdge_ofNotMem hv]
    apply Concept.ext; ext a; simp only [rashomonConceptOfNotMem_extent, mem_ofPred_eq]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hau ↦ ⟨h.2 hau, fun _ ↦ h.2 hau⟩⟩⟩
end ParametricSingleEdge

/-- Bandit's epistemic compatibility relation $R_b := E \cup \{(z_b, z_s)\}$. -/
def rashomonRelB : SetRel RashomonAgent RashomonAgent := rashomonGraph.edge ∪ {(.bandit, .samurai)}
/-- Wife's epistemic compatibility relation $R_\ell := E \cup \{(z_\ell, z_b)\}$. -/
def rashomonRelL : SetRel RashomonAgent RashomonAgent := rashomonGraph.edge ∪ {(.wife, .bandit)}
/-- Samurai's epistemic compatibility relation $R_s := E \cup \{(z_s, z_b)\}$. -/
def rashomonRelS : SetRel RashomonAgent RashomonAgent := rashomonGraph.edge ∪ {(.samurai, .bandit)}
/-- Proper inclusion $E \subsetneq R_b$. -/
theorem rashomonGraph_edge_ssubset_rashomonRelB : rashomonGraph.edge ⊂ rashomonRelB :=
  ⟨subset_union_left, fun h ↦ nomatch mem_rashomonGraph_edge.mp (h (Or.inr rfl))⟩
/-- Proper inclusion $E \subsetneq R_\ell$. -/
theorem rashomonGraph_edge_ssubset_rashomonRelL : rashomonGraph.edge ⊂ rashomonRelL :=
  ⟨subset_union_left, fun h ↦ nomatch mem_rashomonGraph_edge.mp (h (Or.inr rfl))⟩
/-- Proper inclusion $E \subsetneq R_s$. -/
theorem rashomonGraph_edge_ssubset_rashomonRelS : rashomonGraph.edge ⊂ rashomonRelS :=
  ⟨subset_union_left, fun h ↦ nomatch mem_rashomonGraph_edge.mp (h (Or.inr rfl))⟩
/-- $\Box$-$E$-compatibility of the bandit's epistemic relation $R_b$. -/
theorem isBoxCompatible_rashomonRelB : rashomonGraph.IsBoxCompatible rashomonRelB :=
  isBoxCompatible_rashomonAddEdge (by decide)
/-- $\Box$-$E$-compatibility of the wife's epistemic relation $R_\ell$. -/
theorem isBoxCompatible_rashomonRelL : rashomonGraph.IsBoxCompatible rashomonRelL :=
  isBoxCompatible_rashomonAddEdge (by decide)
/-- $\Box$-$E$-compatibility of the samurai's epistemic relation $R_s$. -/
theorem isBoxCompatible_rashomonRelS : rashomonGraph.IsBoxCompatible rashomonRelS :=
  isBoxCompatible_rashomonAddEdge (by decide)
/-- $\Diamond$-$E$-compatibility of the converse bandit relation $R_b^{-1}$. -/
theorem isDiaCompatible_rashomonRelB_inv : rashomonGraph.IsDiaCompatible rashomonRelB.inv :=
  rashomonGraph.isDiaCompatible_inv_iff.mpr isBoxCompatible_rashomonRelB
/-- $\Diamond$-$E$-compatibility of the converse wife relation $R_\ell^{-1}$. -/
theorem isDiaCompatible_rashomonRelL_inv : rashomonGraph.IsDiaCompatible rashomonRelL.inv :=
  rashomonGraph.isDiaCompatible_inv_iff.mpr isBoxCompatible_rashomonRelL
/-- $\Diamond$-$E$-compatibility of the converse samurai relation $R_s^{-1}$. -/
theorem isDiaCompatible_rashomonRelS_inv : rashomonGraph.IsDiaCompatible rashomonRelS.inv :=
  rashomonGraph.isDiaCompatible_inv_iff.mpr isBoxCompatible_rashomonRelS
/-- Bandit's lower-approximation box modality $\Box_b : \mathbb{L} \to \mathbb{L}$. -/
def rashomonBoxB : rashomonGraph.ConceptLattice → rashomonGraph.ConceptLattice :=
  rashomonGraph.boxOfCompatible rashomonRelB isBoxCompatible_rashomonRelB
/-- Bandit's upper-approximation diamond modality $\Diamond_b : \mathbb{L} \to \mathbb{L}$. -/
def rashomonDiaB : rashomonGraph.ConceptLattice → rashomonGraph.ConceptLattice :=
  rashomonGraph.diaOfCompatible rashomonRelB.inv isDiaCompatible_rashomonRelB_inv
/-- Wife's lower-approximation box modality $\Box_\ell : \mathbb{L} \to \mathbb{L}$. -/
def rashomonBoxL : rashomonGraph.ConceptLattice → rashomonGraph.ConceptLattice :=
  rashomonGraph.boxOfCompatible rashomonRelL isBoxCompatible_rashomonRelL
/-- Wife's upper-approximation diamond modality $\Diamond_\ell : \mathbb{L} \to \mathbb{L}$. -/
def rashomonDiaL : rashomonGraph.ConceptLattice → rashomonGraph.ConceptLattice :=
  rashomonGraph.diaOfCompatible rashomonRelL.inv isDiaCompatible_rashomonRelL_inv
/-- Samurai's lower-approximation box modality $\Box_s : \mathbb{L} \to \mathbb{L}$. -/
def rashomonBoxS : rashomonGraph.ConceptLattice → rashomonGraph.ConceptLattice :=
  rashomonGraph.boxOfCompatible rashomonRelS isBoxCompatible_rashomonRelS
/-- Samurai's upper-approximation diamond modality $\Diamond_s : \mathbb{L} \to \mathbb{L}$. -/
def rashomonDiaS : rashomonGraph.ConceptLattice → rashomonGraph.ConceptLattice :=
  rashomonGraph.diaOfCompatible rashomonRelS.inv isDiaCompatible_rashomonRelS_inv
/-- Galois adjunction $\Diamond_b \dashv \Box_b$ on the *Rashomon* concept lattice. -/
theorem gc_rashomonDiaB_rashomonBoxB : GaloisConnection rashomonDiaB rashomonBoxB :=
  rashomonGraph.gc_diaOfCompatible_inv_boxOfCompatible rashomonRelB isBoxCompatible_rashomonRelB
/-- Galois adjunction $\Diamond_\ell \dashv \Box_\ell$ on the *Rashomon* concept lattice. -/
theorem gc_rashomonDiaL_rashomonBoxL : GaloisConnection rashomonDiaL rashomonBoxL :=
  rashomonGraph.gc_diaOfCompatible_inv_boxOfCompatible rashomonRelL isBoxCompatible_rashomonRelL
/-- Galois adjunction $\Diamond_s \dashv \Box_s$ on the *Rashomon* concept lattice. -/
theorem gc_rashomonDiaS_rashomonBoxS : GaloisConnection rashomonDiaS rashomonBoxS :=
  rashomonGraph.gc_diaOfCompatible_inv_boxOfCompatible rashomonRelS isBoxCompatible_rashomonRelS

private lemma rashomonBot_eq : rashomonBot = rashomonConceptOfNotMem ∅ (by simp) :=
  Concept.ext rashomonGraph.bot_extent
private lemma rashomonBoxB_ofNotMem (B) (h) : rashomonBoxB (rashomonConceptOfNotMem B h) =
    rashomonConceptOfNotMem {a ∈ B | a = .bandit → .samurai ∈ B} (fun x ↦ h x.1) :=
  boxOfCompatible_rashomonAddEdge_ofNotMem (by decide) B h
private lemma rashomonDiaB_ofNotMem (B) (h) : rashomonDiaB (rashomonConceptOfNotMem B h) =
    rashomonConceptOfNotMem {a | a ∈ B ∨ (a = .samurai ∧ .bandit ∈ B)}
      (fun x ↦ x.elim h fun y ↦ nomatch y.1) :=
  diaOfCompatible_rashomonAddEdge_ofNotMem (by decide) B h
private lemma rashomonBoxL_ofNotMem (B) (h) : rashomonBoxL (rashomonConceptOfNotMem B h) =
    rashomonConceptOfNotMem {a ∈ B | a = .wife → .bandit ∈ B} (fun x ↦ h x.1) :=
  boxOfCompatible_rashomonAddEdge_ofNotMem (by decide) B h
private lemma rashomonDiaL_ofNotMem (B) (h) : rashomonDiaL (rashomonConceptOfNotMem B h) =
    rashomonConceptOfNotMem {a | a ∈ B ∨ (a = .bandit ∧ .wife ∈ B)}
      (fun x ↦ x.elim h fun y ↦ nomatch y.1) :=
  diaOfCompatible_rashomonAddEdge_ofNotMem (by decide) B h
private lemma rashomonBoxS_ofNotMem (B) (h) : rashomonBoxS (rashomonConceptOfNotMem B h) =
    rashomonConceptOfNotMem {a ∈ B | a = .samurai → .bandit ∈ B} (fun x ↦ h x.1) :=
  boxOfCompatible_rashomonAddEdge_ofNotMem (by decide) B h
private lemma rashomonDiaS_ofNotMem (B) (h) : rashomonDiaS (rashomonConceptOfNotMem B h) =
    rashomonConceptOfNotMem {a | a ∈ B ∨ (a = .bandit ∧ .samurai ∈ B)}
      (fun x ↦ x.elim h fun y ↦ nomatch y.1) :=
  diaOfCompatible_rashomonAddEdge_ofNotMem (by decide) B h

/-- Evaluation of $\Box_b$ on all 9 concepts: `BL ↦ L`, `B ↦ ⊥`, and fixes the other 7. -/
theorem rashomonBoxB_values :
    rashomonBoxB rashomonBL = rashomonL ∧ rashomonBoxB rashomonB = rashomonBot ∧
      rashomonBoxB rashomonBot = rashomonBot ∧ rashomonBoxB rashomonL = rashomonL ∧
      rashomonBoxB rashomonS = rashomonS ∧ rashomonBoxB rashomonBS = rashomonBS ∧
      rashomonBoxB rashomonLS = rashomonLS ∧ rashomonBoxB rashomonBLS = rashomonBLS ∧
      rashomonBoxB rashomonTop = rashomonTop := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gc_rashomonDiaB_rashomonBoxB.u_top⟩ <;>
    simp only [rashomonBot_eq, rashomonB, rashomonL, rashomonS, rashomonBL, rashomonBS, rashomonLS,
      rashomonBLS, rashomonBoxB_ofNotMem] <;> apply Concept.ext <;> ext x <;> cases x <;> simp
/-- Evaluation of $\Diamond_b$ on all 9 concepts: `B ↦ BS`, `BL ↦ BLS`, and fixes the other 7. -/
theorem rashomonDiaB_values :
    rashomonDiaB rashomonB = rashomonBS ∧ rashomonDiaB rashomonBL = rashomonBLS ∧
      rashomonDiaB rashomonBot = rashomonBot ∧ rashomonDiaB rashomonL = rashomonL ∧
      rashomonDiaB rashomonS = rashomonS ∧ rashomonDiaB rashomonBS = rashomonBS ∧
      rashomonDiaB rashomonLS = rashomonLS ∧ rashomonDiaB rashomonBLS = rashomonBLS ∧
      rashomonDiaB rashomonTop = rashomonTop := by
  have ht := diaOfCompatible_rashomonAddEdge_top (u := .bandit) (v := .samurai) (by decide)
  refine ⟨?_, ?_, gc_rashomonDiaB_rashomonBoxB.l_bot, ?_, ?_, ?_, ?_, ?_, ht⟩ <;> simp only [
    rashomonB, rashomonL, rashomonS, rashomonBL, rashomonBS, rashomonLS, rashomonBLS,
    rashomonDiaB_ofNotMem] <;> apply Concept.ext <;> ext x <;> cases x <;> simp
/-- Evaluation of $\Box_\ell$ on all 9 concepts: `LS ↦ S`, `L ↦ ⊥`, and fixes the other 7. -/
theorem rashomonBoxL_values :
    rashomonBoxL rashomonLS = rashomonS ∧ rashomonBoxL rashomonL = rashomonBot ∧
      rashomonBoxL rashomonBot = rashomonBot ∧ rashomonBoxL rashomonB = rashomonB ∧
      rashomonBoxL rashomonS = rashomonS ∧ rashomonBoxL rashomonBL = rashomonBL ∧
      rashomonBoxL rashomonBS = rashomonBS ∧ rashomonBoxL rashomonBLS = rashomonBLS ∧
      rashomonBoxL rashomonTop = rashomonTop := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gc_rashomonDiaL_rashomonBoxL.u_top⟩ <;>
    simp only [rashomonBot_eq, rashomonB, rashomonL, rashomonS, rashomonBL, rashomonBS, rashomonLS,
      rashomonBLS, rashomonBoxL_ofNotMem] <;> apply Concept.ext <;> ext x <;> cases x <;> simp
/-- Evaluation of $\Diamond_\ell$ on all 9 concepts: `L ↦ BL`, `LS ↦ BLS`, and fixes the other 7. -/
theorem rashomonDiaL_values :
    rashomonDiaL rashomonL = rashomonBL ∧ rashomonDiaL rashomonLS = rashomonBLS ∧
      rashomonDiaL rashomonBot = rashomonBot ∧ rashomonDiaL rashomonB = rashomonB ∧
      rashomonDiaL rashomonS = rashomonS ∧ rashomonDiaL rashomonBL = rashomonBL ∧
      rashomonDiaL rashomonBS = rashomonBS ∧ rashomonDiaL rashomonBLS = rashomonBLS ∧
      rashomonDiaL rashomonTop = rashomonTop := by
  have ht := diaOfCompatible_rashomonAddEdge_top (u := .wife) (v := .bandit) (by decide)
  refine ⟨?_, ?_, gc_rashomonDiaL_rashomonBoxL.l_bot, ?_, ?_, ?_, ?_, ?_, ht⟩ <;> simp only [
    rashomonB, rashomonL, rashomonS, rashomonBL, rashomonBS, rashomonLS, rashomonBLS,
    rashomonDiaL_ofNotMem] <;> apply Concept.ext <;> ext x <;> cases x <;> simp
/-- Evaluation of $\Box_s$ on all 9 concepts: `LS ↦ L`, `S ↦ ⊥`, and fixes the other 7. -/
theorem rashomonBoxS_values :
    rashomonBoxS rashomonLS = rashomonL ∧ rashomonBoxS rashomonS = rashomonBot ∧
      rashomonBoxS rashomonBot = rashomonBot ∧ rashomonBoxS rashomonB = rashomonB ∧
      rashomonBoxS rashomonL = rashomonL ∧ rashomonBoxS rashomonBL = rashomonBL ∧
      rashomonBoxS rashomonBS = rashomonBS ∧ rashomonBoxS rashomonBLS = rashomonBLS ∧
      rashomonBoxS rashomonTop = rashomonTop := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gc_rashomonDiaS_rashomonBoxS.u_top⟩ <;>
    simp only [rashomonBot_eq, rashomonB, rashomonL, rashomonS, rashomonBL, rashomonBS, rashomonLS,
      rashomonBLS, rashomonBoxS_ofNotMem] <;> apply Concept.ext <;> ext x <;> cases x <;> simp
/-- Evaluation of $\Diamond_s$ on all 9 concepts: `S ↦ BS`, `LS ↦ BLS`, and fixes the other 7. -/
theorem rashomonDiaS_values :
    rashomonDiaS rashomonS = rashomonBS ∧ rashomonDiaS rashomonLS = rashomonBLS ∧
      rashomonDiaS rashomonBot = rashomonBot ∧ rashomonDiaS rashomonB = rashomonB ∧
      rashomonDiaS rashomonL = rashomonL ∧ rashomonDiaS rashomonBL = rashomonBL ∧
      rashomonDiaS rashomonBS = rashomonBS ∧ rashomonDiaS rashomonBLS = rashomonBLS ∧
      rashomonDiaS rashomonTop = rashomonTop := by
  have ht := diaOfCompatible_rashomonAddEdge_top (u := .samurai) (v := .bandit) (by decide)
  refine ⟨?_, ?_, gc_rashomonDiaS_rashomonBoxS.l_bot, ?_, ?_, ?_, ?_, ?_, ht⟩ <;> simp only [
    rashomonB, rashomonL, rashomonS, rashomonBL, rashomonBS, rashomonLS, rashomonBLS,
    rashomonDiaS_ofNotMem] <;> apply Concept.ext <;> ext x <;> cases x <;> simp

namespace RashomonMainChar
/-- Lower-approximation operator $\Box_u$ for each main character $u \in \{b, \ell, s\}$. -/
def box : RashomonMainChar → rashomonGraph.ConceptLattice → rashomonGraph.ConceptLattice
  | .bandit => rashomonBoxB | .wife => rashomonBoxL | .samurai => rashomonBoxS
/-- Upper-approximation operator $\Diamond_u$ for each main character $u \in \{b, \ell, s\}$. -/
def dia : RashomonMainChar → rashomonGraph.ConceptLattice → rashomonGraph.ConceptLattice
  | .bandit => rashomonDiaB | .wife => rashomonDiaL | .samurai => rashomonDiaS
/-- Galois adjunction $\Diamond_u \dashv \Box_u$ for every $u \in \{b, \ell, s\}$. -/
theorem gc_dia_box : ∀ u : RashomonMainChar, GaloisConnection u.dia u.box
  | .bandit => gc_rashomonDiaB_rashomonBoxB | .wife => gc_rashomonDiaL_rashomonBoxL
  | .samurai => gc_rashomonDiaS_rashomonBoxS
/-- First *Rashomon* modal axiom: $\Box_u c \le c$ for every $u \in \{b, \ell, s\}$ and $c$. -/
theorem box_le (u : RashomonMainChar) (c : rashomonGraph.ConceptLattice) : u.box c ≤ c := by
  cases u <;> exact boxOfCompatible_rashomonAddEdge_le (by decide) c
/-- Second *Rashomon* modal axiom: $c \le \Diamond_u c$ for every $u \in \{b, \ell, s\}$ and $c$. -/
theorem le_dia (u : RashomonMainChar) (c : rashomonGraph.ConceptLattice) : c ≤ u.dia c := by
  cases u <;> exact le_diaOfCompatible_rashomonAddEdge (by decide) c
/-- Third *Rashomon* modal axiom: $c \le \Box_u (\Diamond_u c)$ for every $u \in \{b, \ell, s\}$. -/
theorem le_box_dia (u : RashomonMainChar) (c) : c ≤ u.box (u.dia c) := (u.gc_dia_box).le_u_l c
/-- Fourth *Rashomon* modal axiom: $\Diamond_u (\Box_u c) \le c$ for all $u \in \{b, \ell, s\}$. -/
theorem dia_box_le (u : RashomonMainChar) (c) : u.dia (u.box c) ≤ c := (u.gc_dia_box).l_u_le c
/-- Fifth *Rashomon* modal axiom: $\Box_u c \le \Box_u (\Box_u c)$ for $u \in \{b, \ell, s\}$. -/
theorem box_le_box_box (u : RashomonMainChar) (c) : u.box c ≤ u.box (u.box c) := by
  cases u <;> exact (boxOfCompatible_rashomonAddEdge_idem (by decide) c).symm.le
/-- Sixth *Rashomon* modal axiom: $\Diamond_u (\Diamond_u c) \le \Diamond_u c$ for all $u$. -/
theorem dia_dia_le_dia (u : RashomonMainChar) (c) : u.dia (u.dia c) ≤ u.dia c :=
  (u.gc_dia_box).l_le ((u.gc_dia_box).l_le ((u.le_box_dia c).trans (u.box_le_box_box (u.dia c))))
end RashomonMainChar

/-- Exact collective lower-approximation recovery: $\Box_b c \vee \Box_\ell c \vee \Box_s c = c$. -/
theorem rashomonBoxB_sup_rashomonBoxL_sup_rashomonBoxS (c : rashomonGraph.ConceptLattice) :
    rashomonBoxB c ⊔ rashomonBoxL c ⊔ rashomonBoxS c = c := by
  refine le_antisymm (sup_le (sup_le (RashomonMainChar.bandit.box_le c)
    (RashomonMainChar.wife.box_le c)) (RashomonMainChar.samurai.box_le c)) ?_
  have hB := rashomonBoxB_values; have hL := rashomonBoxL_values
  rcases rashomonConcept_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact le_sup_of_le_left (le_sup_of_le_left (by first
        | exact hB.2.2.1.ge | exact hB.2.2.2.1.ge | exact hB.2.2.2.2.1.ge
        | exact hB.2.2.2.2.2.1.ge | exact hB.2.2.2.2.2.2.1.ge | exact hB.2.2.2.2.2.2.2.1.ge
        | exact hB.2.2.2.2.2.2.2.2.ge))
    | exact le_sup_of_le_left (le_sup_of_le_right
        (by first | exact hL.2.2.2.1.ge | exact hL.2.2.2.2.2.1.ge))

/-- Exact collective upper-approximation recovery:
$\Diamond_b c \wedge \Diamond_\ell c \wedge \Diamond_s c = c$. -/
theorem rashomonDiaB_inf_rashomonDiaL_inf_rashomonDiaS (c : rashomonGraph.ConceptLattice) :
    rashomonDiaB c ⊓ rashomonDiaL c ⊓ rashomonDiaS c = c := by
  refine le_antisymm ?_ (le_inf (le_inf (RashomonMainChar.bandit.le_dia c)
    (RashomonMainChar.wife.le_dia c)) (RashomonMainChar.samurai.le_dia c))
  have hB := rashomonDiaB_values; have hL := rashomonDiaL_values
  rcases rashomonConcept_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact inf_le_of_left_le (inf_le_of_left_le (by first
        | exact hB.2.2.1.le | exact hB.2.2.2.1.le | exact hB.2.2.2.2.1.le
        | exact hB.2.2.2.2.2.1.le | exact hB.2.2.2.2.2.2.1.le | exact hB.2.2.2.2.2.2.2.1.le
        | exact hB.2.2.2.2.2.2.2.2.le))
    | exact inf_le_of_left_le (inf_le_of_right_le
        (by first | exact hL.2.2.2.1.le | exact hL.2.2.2.2.2.1.le))

/-! ### 4. TikZ blue-arrow non-adjunction witnesses (§3.2, source erratum) -/

/-- Ascending blue-arrow assignment in the first TikZ diagram (`S ↦ BS`, `LS ↦ BLS`). -/
noncomputable def tikzBlueB (c : rashomonGraph.ConceptLattice) : rashomonGraph.ConceptLattice := by
  classical exact if c = rashomonS then rashomonBS else if c = rashomonLS then rashomonBLS else c
/-- Ascending blue-arrow assignment in the second TikZ diagram (`B ↦ BL`, `BS ↦ BLS`). -/
noncomputable def tikzBlueL (c : rashomonGraph.ConceptLattice) : rashomonGraph.ConceptLattice := by
  classical exact if c = rashomonB then rashomonBL else if c = rashomonBS then rashomonBLS else c
/-- Ascending blue-arrow assignment in the third TikZ diagram (`B ↦ BS`, `BL ↦ BLS`). -/
noncomputable def tikzBlueS (c : rashomonGraph.ConceptLattice) : rashomonGraph.ConceptLattice := by
  classical exact if c = rashomonB then rashomonBS else if c = rashomonBL then rashomonBLS else c

private lemma ne_fin9 (i j : Fin 9) (h : i ≠ j) :
    rashomonConceptOfFin9 i ≠ rashomonConceptOfFin9 j :=
  rashomonConceptEquivFin9.symm.injective.ne h
private lemma not_gc_of_fixes_box_bot {f g : rashomonGraph.ConceptLattice →
    rashomonGraph.ConceptLattice} {c : rashomonGraph.ConceptLattice} {x : RashomonAgent}
    (hx : x ∈ c.extent) (hf : f c ≤ c) (hg : g c = rashomonBot) : ¬ GaloisConnection f g :=
  fun hgc ↦ absurd (Concept.extent_subset_extent_iff.mpr (hg ▸ (hgc c c).mp hf) hx)
    (by rw [rashomonBot, rashomonGraph.bot_extent]; exact notMem_empty x)

/-- The blue-arrow map drawn in the first TikZ diagram is not left adjoint to $\Box_b$. -/
theorem not_galoisConnection_tikzBlueB_rashomonBoxB :
    ¬ GaloisConnection tikzBlueB rashomonBoxB :=
  not_gc_of_fixes_box_bot (mem_singleton RashomonAgent.bandit)
    (by classical simp [tikzBlueB, show rashomonB ≠ rashomonS from ne_fin9 1 3 (by decide),
      show rashomonB ≠ rashomonLS from ne_fin9 1 6 (by decide)]) rashomonBoxB_values.2.1
/-- The blue-arrow map drawn in the second TikZ diagram is not left adjoint to $\Box_\ell$. -/
theorem not_galoisConnection_tikzBlueL_rashomonBoxL :
    ¬ GaloisConnection tikzBlueL rashomonBoxL :=
  not_gc_of_fixes_box_bot (mem_singleton RashomonAgent.wife)
    (by classical simp [tikzBlueL, show rashomonL ≠ rashomonB from ne_fin9 2 1 (by decide),
      show rashomonL ≠ rashomonBS from ne_fin9 2 5 (by decide)]) rashomonBoxL_values.2.1
/-- The blue-arrow map drawn in the third TikZ diagram is not left adjoint to $\Box_s$. -/
theorem not_galoisConnection_tikzBlueS_rashomonBoxS :
    ¬ GaloisConnection tikzBlueS rashomonBoxS :=
  not_gc_of_fixes_box_bot (mem_singleton RashomonAgent.samurai)
    (by classical simp [tikzBlueS, show rashomonS ≠ rashomonB from ne_fin9 3 1 (by decide),
      show rashomonS ≠ rashomonBL from ne_fin9 3 4 (by decide)]) rashomonBoxS_values.2.1

end Papers.arxiv_2403_14026
