module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00429.DenseGadget

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gadget Slices, Decomposition Helpers, and Initial $(l, b)$-Matching ($q = 2$)

This module provides the gadget-slice builders and inverse classification lemmas for problematic
$K^p_2$ gadgets and active dense-subgraph gadgets in `denseAuxGraph G p w`, the original-edge
partition and incidence-degree decomposition helpers, and the existence of an initial
$(l, b)$-matching of linear cardinality at most $3|V|$ for $p \ge 3$ from Paluch and Wasylkiewicz
(`arXiv:2405.00429v1`).

## Main declarations

- `Papers.arxiv_2405_00429.mkProbGadget`, `Papers.arxiv_2405_00429.mkProbGadget_spec`,
  `Papers.arxiv_2405_00429.IsDenseGadgetChoice`,
  `Papers.arxiv_2405_00429.isDenseGadgetChoice_def`,
  `Papers.arxiv_2405_00429.isDenseGadgetChoice_iff`.
- `Papers.arxiv_2405_00429.exists_denseGadget_doubleCenter`,
  `Papers.arxiv_2405_00429.exists_denseGadget_centerClass`,
  `Papers.arxiv_2405_00429.exists_denseGadget_twoClass`,
  `Papers.arxiv_2405_00429.probGadget_slice_spec`,
  `Papers.arxiv_2405_00429.denseGadget_slice_spec`.
- `Papers.arxiv_2405_00429.edgeDegree_erase_mk_add`,
  `Papers.arxiv_2405_00429.edgeDegree_insert_two_pos`,
  `Papers.arxiv_2405_00429.disjoint_prob_active_inducedEdges`,
  `Papers.arxiv_2405_00429.reassemble_orig_edges`,
  `Papers.arxiv_2405_00429.orig_partition_self`,
  `Papers.arxiv_2405_00429.edgeIncCard_denseAuxGraph_orig_decomp`,
  `Papers.arxiv_2405_00429.edgeIncCard_orig_eq_of_mem_denseCore`,
  `Papers.arxiv_2405_00429.orig_edgeIncCard_lower_of_mem_denseCore`.
- `Papers.arxiv_2405_00429.dense_exists_linear_card_intervalMatching`,
  `Papers.arxiv_2405_00429.denseAuxGraph_admits_intervalMatching`.

## Source correspondence

`partite.tex` (Subsection 5.2, dense subgraph gadget analysis) and
`running.tex` (Subsection 6.2, initial linear-cardinality $(l, b)$-matching) (`arXiv:2405.00429v1`).
All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Graph Finset

/-! ### 1. Gadget Slice Builders and Inverse Classification -/

section GadgetSlices

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {p : ℕ} {w : Sym2 V → ℝ}

/-- Constructive problematic-$K^p_2$ gadget slice selecting half-edges at `u₁ ∈ c₁` and
`u₂ ∈ c₂` together with connection edges to `probGlob H hH` for all remaining classes. -/
noncomputable def mkProbGadget {H : G.EquipartiteSubgraph p 2}
    (hH : H ∈ probKptFinset G p w) {c₁ c₂ : Finset V} (hc₁ : c₁ ∈ H.classes)
    (hc₂ : c₂ ∈ H.classes) {u₁ u₂ : V} (hu₁ : u₁ ∈ c₁) (hu₂ : u₂ ∈ c₂) :
    Finset E(denseAuxGraph G p w) :=
  insert (denseEdgeMk (.probHalf H hH c₁ hc₁ u₁ hu₁))
    (insert (denseEdgeMk (.probHalf H hH c₂ hc₂ u₂ hu₂))
      (((H.classes.erase c₁).erase c₂).attach.image fun x ↦
        denseEdgeMk (.probConn H hH x.1
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2)))))

private lemma card_filter_attach_eq_ite {α : Type*} [DecidableEq α] (S : Finset α)
    (P : ↥S → Prop) [DecidablePred P] (a₀ : α) (hiff : ∀ x : ↥S, P x ↔ x.1 = a₀) :
    (S.attach.filter P).card = if a₀ ∈ S then 1 else 0 := by
  split_ifs with ha
  · refine Finset.card_eq_one.mpr ⟨⟨a₀, ha⟩, ?_⟩
    ext ⟨x, hx⟩; simp [Finset.mem_filter, hiff ⟨x, hx⟩, Subtype.mk.injEq]
  · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun ⟨x, hx⟩ _ hp ↦
      ha ((hiff ⟨x, hx⟩).mp hp ▸ hx))

/-- Specification of `mkProbGadget`: containment in `probGadgetAll H`, cardinality `p`, weight
`H.extractPotential w u₁ + H.extractPotential w u₂`, and exact vertex incidence degrees. -/
theorem mkProbGadget_spec (hp : 3 ≤ p) {H : G.EquipartiteSubgraph p 2}
    (hH : H ∈ probKptFinset G p w) {c₁ c₂ : Finset V} (hc₁ : c₁ ∈ H.classes)
    (hc₂ : c₂ ∈ H.classes) (hne : c₁ ≠ c₂) {u₁ u₂ : V} (hu₁ : u₁ ∈ c₁) (hu₂ : u₂ ∈ c₂) :
    let F := mkProbGadget hH hc₁ hc₂ hu₁ hu₂
    F ⊆ probGadgetAll H ∧ F.card = p ∧
    (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) F =
      H.extractPotential w u₁ + H.extractPotential w u₂ ∧
    (∀ v : V, (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.orig v)) =
      (if v = u₁ then 1 else 0) + (if v = u₂ then 1 else 0)) ∧
    (∀ (c) (hc : c ∈ H.classes),
      (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.probSub H hH c hc)) = 1) ∧
    (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.probGlob H hH)) = p - 2 := by
  classical
  intro F
  let S := (H.classes.erase c₁).erase c₂
  let f : ↥S → E(denseAuxGraph G p w) := fun x ↦
    denseEdgeMk (.probConn H hH x.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2)))
  let C := S.attach.image f
  let d₁ : DenseEdge G p w := .probHalf H hH c₁ hc₁ u₁ hu₁
  let d₂ : DenseEdge G p w := .probHalf H hH c₂ hc₂ u₂ hu₂
  have he12 : denseEdgeMk d₁ ≠ denseEdgeMk d₂ :=
    fun h ↦ hne (DenseEdge.probHalf.inj (Subtype.mk.inj h)).2.1
  have he₂C : denseEdgeMk d₂ ∉ C := fun h ↦ by
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; nomatch Subtype.mk.inj h
  have he₁_not : denseEdgeMk d₁ ∉ insert (denseEdgeMk d₂) C := by
    rw [Finset.mem_insert]; rintro (h | h)
    · exact he12 h
    · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; nomatch Subtype.mk.inj h
  have hinj : Function.Injective f :=
    fun _ _ hab ↦ Subtype.ext (DenseEdge.probConn.inj (Subtype.mk.inj hab)).2
  have hC_card : C.card = p - 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hc₂⟩),
      Finset.card_erase_of_mem hc₁, H.card_classes]; omega
  refine ⟨fun e he ↦ ?_, ?_, ?_, fun v ↦ ?_, fun c hc ↦ ?_, ?_⟩
  · simp only [F, mkProbGadget, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
      true_and] at he; rcases he with rfl | rfl | ⟨_, rfl⟩ <;> exact mem_probGadgetAll.mpr rfl
  · change (insert (denseEdgeMk d₁) (insert (denseEdgeMk d₂) C)).card = p
    rw [Finset.card_insert_of_notMem he₁_not, Finset.card_insert_of_notMem he₂C, hC_card]; omega
  · change (denseAuxGraph G p w).edgeWeightSum _
        (insert (denseEdgeMk d₁) (insert (denseEdgeMk d₂) C)) = _
    rw [Graph.edgeWeightSum_insert_of_notMem _ he₁_not,
      Graph.edgeWeightSum_insert_of_notMem _ he₂C, Graph.edgeWeightSum_def,
      Finset.sum_eq_zero fun _ he ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he; exact denseWeight_probConn hH _]
    simp [d₁, d₂]
  · change (denseAuxGraph G p w).edgeIncCard
        (insert (denseEdgeMk d₁) (insert (denseEdgeMk d₂) C)) _ = _
    rw [edgeIncCard_insert_denseEdgeMk he₁_not, edgeIncCard_insert_denseEdgeMk he₂C,
      edgeIncCard_image_denseEdge hinj]
    simp only [f, d₁, d₂, denseEdgeEnds_probHalf, denseEdgeEnds_probConn, Sym2.mem_iff,
      DenseVert.orig.injEq, reduceCtorEq, or_false, Finset.filter_false, Finset.card_empty]
    omega
  · change (denseAuxGraph G p w).edgeIncCard
        (insert (denseEdgeMk d₁) (insert (denseEdgeMk d₂) C)) _ = 1
    rw [edgeIncCard_insert_denseEdgeMk he₁_not, edgeIncCard_insert_denseEdgeMk he₂C,
      edgeIncCard_image_denseEdge hinj]
    rw [card_filter_attach_eq_ite S _ c fun x ↦ by simp [f, Sym2.mem_iff, eq_comm]]
    by_cases h1 : c = c₁ <;> by_cases h2 : c = c₂
    · exact absurd (h1.symm.trans h2) hne
    · subst h1; simp [S, d₁, d₂, hne]
    · subst h2; simp [S, d₁, d₂, hne.symm]
    · simp [S, d₁, d₂, h1, h2, hc]
  · change (denseAuxGraph G p w).edgeIncCard
        (insert (denseEdgeMk d₁) (insert (denseEdgeMk d₂) C)) _ = p - 2
    rw [edgeIncCard_insert_denseEdgeMk he₁_not, edgeIncCard_insert_denseEdgeMk he₂C,
      edgeIncCard_image_denseEdge hinj]
    simp only [f, d₁, d₂, denseEdgeEnds_probHalf, denseEdgeEnds_probConn, Sym2.mem_iff,
      reduceCtorEq, or_false, or_true, ↓reduceIte, add_zero, Finset.filter_true]
    rw [← Finset.card_image_of_injective _ hinj]; exact hC_card

/-- Predicate stating that `F` is a valid slice inside the active dense gadget of `A` realizing
half-edge endpoints `u₁, u₂`. -/
def IsDenseGadgetChoice (A : Finset V) (hA : A ∈ activeDenseSets G p w)
    (F : Finset E(denseAuxGraph G p w)) (u₁ u₂ : V) : Prop :=
  F ⊆ denseGadgetAll A ∧ F.card = (denseNonCoreClasses G p A).card + 2 ∧
  (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) F =
    densePotential G p w A u₁ + densePotential G p w A u₂ ∧
  (∀ v : V, (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.orig v)) =
    (if v = u₁ then 1 else 0) + (if v = u₂ then 1 else 0)) ∧
  (∀ (c) (hc : c ∈ denseNonCoreClasses G p A),
    (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.denseClassSub A hA c hc)) = 1) ∧
  (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.denseCenterSub A hA)) = 2 ∧
  (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.denseGlob A hA)) =
    (denseNonCoreClasses G p A).card

/-- Definitional unfolding of `IsDenseGadgetChoice`. -/
theorem isDenseGadgetChoice_def (A : Finset V) (hA : A ∈ activeDenseSets G p w)
    (F : Finset E(denseAuxGraph G p w)) (u₁ u₂ : V) :
    IsDenseGadgetChoice A hA F u₁ u₂ =
      (F ⊆ denseGadgetAll A ∧ F.card = (denseNonCoreClasses G p A).card + 2 ∧
      (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) F =
        densePotential G p w A u₁ + densePotential G p w A u₂ ∧
      (∀ v : V, (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.orig v)) =
        (if v = u₁ then 1 else 0) + (if v = u₂ then 1 else 0)) ∧
      (∀ (c) (hc : c ∈ denseNonCoreClasses G p A),
        (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.denseClassSub A hA c hc)) = 1) ∧
      (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.denseCenterSub A hA)) = 2 ∧
      (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.denseGlob A hA)) =
        (denseNonCoreClasses G p A).card) := by unfold IsDenseGadgetChoice; rfl

/-- Characterization of `IsDenseGadgetChoice`. -/
@[simp] theorem isDenseGadgetChoice_iff (A : Finset V) (hA : A ∈ activeDenseSets G p w)
    (F : Finset E(denseAuxGraph G p w)) (u₁ u₂ : V) :
    IsDenseGadgetChoice A hA F u₁ u₂ ↔
      (F ⊆ denseGadgetAll A ∧ F.card = (denseNonCoreClasses G p A).card + 2 ∧
      (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) F =
        densePotential G p w A u₁ + densePotential G p w A u₂ ∧
      (∀ v : V, (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.orig v)) =
        (if v = u₁ then 1 else 0) + (if v = u₂ then 1 else 0)) ∧
      (∀ (c) (hc : c ∈ denseNonCoreClasses G p A),
        (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.denseClassSub A hA c hc)) = 1) ∧
      (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.denseCenterSub A hA)) = 2 ∧
      (denseAuxGraph G p w).edgeIncCard F (denseVertMk (.denseGlob A hA)) =
        (denseNonCoreClasses G p A).card) := by rw [isDenseGadgetChoice_def]

private lemma denseConn_union_spec {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    (S : Finset (Finset V)) (hS : S ⊆ denseNonCoreClasses G p A) (B : Finset Bool) :
    let C := (S.attach.image fun x ↦ denseEdgeMk (.denseClassConn A hA x.1 (hS x.2))) ∪
      B.image (fun i ↦ denseEdgeMk (.denseCenterConn A hA i))
    C ⊆ denseGadgetAll A ∧ C.card = S.card + B.card ∧
    (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) C = 0 ∧
    (∀ v : V, (denseAuxGraph G p w).edgeIncCard C (denseVertMk (.orig v)) = 0) ∧
    (denseAuxGraph G p w).edgeIncCard C (denseVertMk (.denseCenterSub A hA)) = B.card ∧
    (denseAuxGraph G p w).edgeIncCard C (denseVertMk (.denseGlob A hA)) = S.card + B.card ∧
    (∀ (c) (hc : c ∈ denseNonCoreClasses G p A),
      (denseAuxGraph G p w).edgeIncCard C (denseVertMk (.denseClassSub A hA c hc)) =
        if c ∈ S then 1 else 0) ∧
    ∀ d : DenseEdge G p w, (∀ x : ↥S, d ≠ .denseClassConn A hA x.1 (hS x.2)) →
      (∀ i, d ≠ .denseCenterConn A hA i) → denseEdgeMk d ∉ C := by
  classical
  intro C
  set C₁ := S.attach.image fun x ↦ denseEdgeMk (.denseClassConn A hA x.1 (hS x.2))
  set C₂ := B.image fun i ↦ denseEdgeMk (.denseCenterConn A hA i)
  have hinj₁ : Function.Injective
      (fun x : ↥S ↦ denseEdgeMk (.denseClassConn A hA x.1 (hS x.2))) :=
    fun _ _ hab ↦ Subtype.ext (DenseEdge.denseClassConn.inj (Subtype.mk.inj hab)).2
  have hinj₂ : Function.Injective (fun i : Bool ↦ denseEdgeMk (.denseCenterConn A hA i)) :=
    fun _ _ hab ↦ (DenseEdge.denseCenterConn.inj (Subtype.mk.inj hab)).2
  have hdisj : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    nomatch Subtype.mk.inj h
  refine ⟨fun e he ↦ ?_, ?_, ?_, fun v ↦ ?_, ?_, ?_, fun c hc ↦ ?_, fun d hd₁ hd₂ hdC ↦ ?_⟩
  · rcases Finset.mem_union.mp he with h | h <;>
      { obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h; exact mem_denseGadgetAll.mpr rfl }
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj₁,
      Finset.card_attach, Finset.card_image_of_injective _ hinj₂]
  · rw [Graph.edgeWeightSum_def, Finset.sum_eq_zero]; intro e he
    rcases Finset.mem_union.mp he with h | h <;>
      { obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h; simp }
  · rw [Graph.edgeIncCard_union_of_disjoint hdisj, edgeIncCard_image_denseEdge hinj₁,
      edgeIncCard_image_denseEdge hinj₂]; simp
  · rw [Graph.edgeIncCard_union_of_disjoint hdisj, edgeIncCard_image_denseEdge hinj₁,
      edgeIncCard_image_denseEdge hinj₂]; simp
  · rw [Graph.edgeIncCard_union_of_disjoint hdisj, edgeIncCard_image_denseEdge hinj₁,
      edgeIncCard_image_denseEdge hinj₂]; simp
  · rw [Graph.edgeIncCard_union_of_disjoint hdisj, edgeIncCard_image_denseEdge hinj₁,
      edgeIncCard_image_denseEdge hinj₂]
    simp only [denseEdgeEnds_denseClassConn, denseEdgeEnds_denseCenterConn, Sym2.mem_iff,
      reduceCtorEq, or_false, Finset.filter_false, Finset.card_empty, add_zero]
    exact card_filter_attach_eq_ite S _ c fun x ↦ by simp [eq_comm]
  · rcases Finset.mem_union.mp hdC with h | h
    · obtain ⟨x, _, h⟩ := Finset.mem_image.mp h; exact hd₁ x (Subtype.mk.inj h).symm
    · obtain ⟨i, _, h⟩ := Finset.mem_image.mp h; exact hd₂ i (Subtype.mk.inj h).symm

private lemma exists_denseGadget_of_pair {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    (S : Finset (Finset V)) (hS : S ⊆ denseNonCoreClasses G p A) (B : Finset Bool)
    (hSB : S.card + B.card = (denseNonCoreClasses G p A).card)
    (d₁ d₂ : DenseEdge G p w) (hd₁ : denseEdgePart d₁ = .inr (.inr A))
    (hd₂ : denseEdgePart d₂ = .inr (.inr A)) (hd12 : denseEdgeMk d₁ ≠ denseEdgeMk d₂)
    (hd₁conn : (∀ x : ↥S, d₁ ≠ .denseClassConn A hA x.1 (hS x.2)) ∧
      ∀ i, d₁ ≠ .denseCenterConn A hA i)
    (hd₂conn : (∀ x : ↥S, d₂ ≠ .denseClassConn A hA x.1 (hS x.2)) ∧
      ∀ i, d₂ ≠ .denseCenterConn A hA i)
    {u₁ u₂ : V} (hwt : denseWeight G p w (denseEdgeMk d₁) + denseWeight G p w (denseEdgeMk d₂) =
      densePotential G p w A u₁ + densePotential G p w A u₂)
    (horig : ∀ v, (if DenseVert.orig v ∈ denseEdgeEnds d₁ then 1 else 0) +
      (if DenseVert.orig v ∈ denseEdgeEnds d₂ then 1 else 0) =
      (if v = u₁ then 1 else 0) + (if v = u₂ then 1 else 0))
    (hcls : ∀ (c) (hc : c ∈ denseNonCoreClasses G p A), (if c ∈ S then 1 else 0) +
      (if DenseVert.denseClassSub A hA c hc ∈ denseEdgeEnds d₁ then 1 else 0) +
      (if DenseVert.denseClassSub A hA c hc ∈ denseEdgeEnds d₂ then 1 else 0) = 1)
    (hcen : B.card + (if DenseVert.denseCenterSub A hA ∈ denseEdgeEnds d₁ then 1 else 0) +
      (if DenseVert.denseCenterSub A hA ∈ denseEdgeEnds d₂ then 1 else 0) = 2)
    (hglob : DenseVert.denseGlob A hA ∉ denseEdgeEnds d₁ ∧
      DenseVert.denseGlob A hA ∉ denseEdgeEnds d₂) :
    ∃ F, IsDenseGadgetChoice A hA F u₁ u₂ := by
  classical
  obtain ⟨hCsub, hCcard, hCwt, hCorig, hCcen, hCglob, hCcls, hCnot⟩ :=
    denseConn_union_spec hA S hS B
  let C := (S.attach.image fun x ↦ denseEdgeMk (.denseClassConn A hA x.1 (hS x.2))) ∪
    B.image (fun i ↦ denseEdgeMk (.denseCenterConn A hA i))
  have he₂C : denseEdgeMk d₂ ∉ C := hCnot d₂ hd₂conn.1 hd₂conn.2
  have he₁_not : denseEdgeMk d₁ ∉ insert (denseEdgeMk d₂) C := by
    rw [Finset.mem_insert]; exact not_or.mpr ⟨hd12, hCnot d₁ hd₁conn.1 hd₁conn.2⟩
  refine ⟨insert (denseEdgeMk d₁) (insert (denseEdgeMk d₂) C), fun e he ↦ ?_, ?_, ?_, fun v ↦ ?_,
    fun c hc ↦ ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert] at he; rcases he with rfl | rfl | he <;>
      [exact mem_denseGadgetAll.mpr hd₁; exact mem_denseGadgetAll.mpr hd₂; exact hCsub he]
  · rw [Finset.card_insert_of_notMem he₁_not, Finset.card_insert_of_notMem he₂C, hCcard, hSB]
  · rw [Graph.edgeWeightSum_insert_of_notMem _ he₁_not,
      Graph.edgeWeightSum_insert_of_notMem _ he₂C, hCwt, add_zero, hwt]
  · rw [edgeIncCard_insert_denseEdgeMk he₁_not, edgeIncCard_insert_denseEdgeMk he₂C, hCorig v,
      zero_add, add_comm _ (if DenseVert.orig v ∈ denseEdgeEnds d₁ then 1 else 0), horig v]
  · rw [edgeIncCard_insert_denseEdgeMk he₁_not, edgeIncCard_insert_denseEdgeMk he₂C, hCcls c hc]
    have := hcls c hc; omega
  · rw [edgeIncCard_insert_denseEdgeMk he₁_not, edgeIncCard_insert_denseEdgeMk he₂C, hCcen]
    have := hcen; omega
  · rw [edgeIncCard_insert_denseEdgeMk he₁_not, edgeIncCard_insert_denseEdgeMk he₂C, hCglob, hSB]
    simp [hglob.1, hglob.2]

/-- Existence of a dense-gadget slice selecting both parallel half-edges at the center `c_A`. -/
theorem exists_denseGadget_doubleCenter {A : Finset V} (hA : A ∈ activeDenseSets G p w) :
    ∃ F, IsDenseGadgetChoice A hA F
      (activeDenseCenter G p w A hA) (activeDenseCenter G p w A hA) :=
  exists_denseGadget_of_pair hA (denseNonCoreClasses G p A) Finset.Subset.rfl ∅
    (by simp) (.denseCenterHalf A hA false) (.denseCenterHalf A hA true) rfl rfl
    (fun h ↦ nomatch DenseEdge.denseCenterHalf.inj (Subtype.mk.inj h))
    ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩ ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩
    (by simp) (fun v ↦ by simp) (fun c hc ↦ by simp [hc]) (by simp) (by simp)

/-- Existence of a dense-gadget slice selecting one center half-edge and one non-core class
half-edge at `u₂ ∈ c₂`. -/
theorem exists_denseGadget_centerClass {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {c₂ : Finset V} (hc₂ : c₂ ∈ denseNonCoreClasses G p A) {u₂ : V} (hu₂ : u₂ ∈ c₂) :
    ∃ F, IsDenseGadgetChoice A hA F (activeDenseCenter G p w A hA) u₂ :=
  exists_denseGadget_of_pair hA ((denseNonCoreClasses G p A).erase c₂) (Finset.erase_subset _ _)
    {false} (by simpa using Finset.card_erase_add_one hc₂)
    (.denseCenterHalf A hA false) (.denseClassHalf A hA c₂ hc₂ u₂ hu₂) rfl rfl
    (fun h ↦ nomatch Subtype.mk.inj h)
    ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩ ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩
    (by simp) (fun v ↦ by simp)
    (fun c hc ↦ by by_cases h : c = c₂ <;> simp [h, hc]) (by simp) (by simp)

/-- Existence of a dense-gadget slice selecting half-edges at `u₁ ∈ c₁` and `u₂ ∈ c₂` for
distinct non-core classes `c₁ ≠ c₂`. -/
theorem exists_denseGadget_twoClass {A : Finset V} (hA : A ∈ activeDenseSets G p w)
    {c₁ c₂ : Finset V} (hc₁ : c₁ ∈ denseNonCoreClasses G p A)
    (hc₂ : c₂ ∈ denseNonCoreClasses G p A) (hne : c₁ ≠ c₂)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ c₁) (hu₂ : u₂ ∈ c₂) :
    ∃ F, IsDenseGadgetChoice A hA F u₁ u₂ :=
  exists_denseGadget_of_pair hA (((denseNonCoreClasses G p A).erase c₁).erase c₂)
    ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) {false, true}
    (by have := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne.symm, hc₂⟩)
        have := Finset.card_erase_add_one hc₁; simp; omega)
    (.denseClassHalf A hA c₁ hc₁ u₁ hu₁) (.denseClassHalf A hA c₂ hc₂ u₂ hu₂) rfl rfl
    (fun h ↦ hne (DenseEdge.denseClassHalf.inj (Subtype.mk.inj h)).2.1)
    ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩ ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩
    (by simp) (fun v ↦ by simp)
    (fun c hc ↦ by
      by_cases h1 : c = c₁ <;> by_cases h2 : c = c₂
      · exact absurd (h1.symm.trans h2) hne
      · subst h1; simp [hne]
      · subst h2; simp [hne.symm]
      · simp [h1, h2, hc])
    (by simp) (by simp)

/-- Every `(l, b)`-matching `M'` of `denseAuxGraph G p w` intersects the problematic gadget of
`H ∈ probKptFinset G p w` in a slice of the form `mkProbGadget hH hc₁ hc₂ hu₁ hu₂`. -/
theorem probGadget_slice_spec (hp : 3 ≤ p)
    {M' : Finset E(denseAuxGraph G p w)}
    (hM' : (denseAuxGraph G p w).IsIntervalMatching (denseLower G p w) (denseUpper G p w) M')
    {H : G.EquipartiteSubgraph p 2} (hH : H ∈ probKptFinset G p w) :
    ∃ (c₁ c₂ : Finset V) (hc₁ : c₁ ∈ H.classes) (hc₂ : c₂ ∈ H.classes), c₁ ≠ c₂ ∧
      ∃ (u₁ : V) (hu₁ : u₁ ∈ c₁) (u₂ : V) (hu₂ : u₂ ∈ c₂),
        M' ∩ probGadgetAll H = mkProbGadget hH hc₁ hc₂ hu₁ hu₂ := by
  classical
  have hsub_deg : ∀ {c : Finset V} (hc : c ∈ H.classes),
      (denseAuxGraph G p w).edgeIncCard M' (denseVertMk (.probSub H hH c hc)) = 1 := fun hc ↦ by
    have h := (Graph.isIntervalMatching_def _ _ _ _).mp hM' (denseVertMk (.probSub H hH _ hc))
    rw [denseLower_probSub, denseUpper_probSub] at h; omega
  have hglob_deg :
      (denseAuxGraph G p w).edgeIncCard M' (denseVertMk (.probGlob H hH)) = p - 2 := by
    have h := (Graph.isIntervalMatching_def _ _ _ _).mp hM' (denseVertMk (.probGlob H hH))
    rw [denseLower_probGlob, denseUpper_probGlob] at h; omega
  let Cconn : Finset (Finset V) := (H.classes.attach.filter fun c ↦
    denseEdgeMk (.probConn H hH c.1 c.2) ∈ M').image Subtype.val
  have hCconn_sub : Cconn ⊆ H.classes := fun _ hc ↦ by
    obtain ⟨c, _, heq⟩ := Finset.mem_image.mp hc; exact heq ▸ c.2
  have hmem_Cconn : ∀ {c : Finset V} (hc : c ∈ H.classes),
      c ∈ Cconn ↔ denseEdgeMk (.probConn H hH c hc) ∈ M' := fun hc ↦
    ⟨fun h ↦ by
      obtain ⟨⟨_, _⟩, hf, heq⟩ := Finset.mem_image.mp h
      dsimp only at heq; subst heq; exact (Finset.mem_filter.mp hf).2,
     fun h ↦ Finset.mem_image.mpr
      ⟨⟨_, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩, rfl⟩⟩
  have hCconn_card : Cconn.card = p - 2 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, ← hglob_deg,
      Graph.edgeIncCard_def]
    refine Finset.card_bij (fun c _ ↦ denseEdgeMk (.probConn H hH c.1 c.2))
      (fun c hc ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).2,
        (denseAuxGraph_inc_iff _ _).mpr (by simp)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (DenseEdge.probConn.inj (Subtype.mk.inj h)).2)
      (fun ⟨e₁, _⟩ he ↦ ?_)
    obtain ⟨heM, hinc⟩ := Finset.mem_filter.mp he
    have hmem := (denseAuxGraph_inc_iff e₁ _).mp hinc
    cases e₁ with
    | orig _ _ => obtain ⟨_, _, h⟩ := Sym2.mem_map.mp hmem; cases h
    | probConn _ _ c hc =>
      rcases Sym2.mem_iff.mp hmem with h | h
      · cases h
      · cases DenseVert.probGlob.inj h
        exact ⟨⟨c, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heM⟩, rfl⟩
    | _ => rcases Sym2.mem_iff.mp hmem with h | h <;> cases h
  obtain ⟨c₁, c₂, hne, hsdiff_eq⟩ := Finset.card_eq_two.mp (by
    rw [Finset.card_sdiff_of_subset hCconn_sub, H.card_classes, hCconn_card]; omega :
      (H.classes \ Cconn).card = 2)
  have hc₁_sd : c₁ ∈ H.classes \ Cconn := hsdiff_eq ▸ Finset.mem_insert_self _ _
  have hc₂_sd : c₂ ∈ H.classes \ Cconn :=
    hsdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hhalf_ex : ∀ {c : Finset V} (hc : c ∈ H.classes), c ∉ Cconn →
      ∃ (u : V) (hu : u ∈ c), denseEdgeMk (.probHalf H hH c hc u hu) ∈ M' := fun hc hnot ↦ by
    have h1 := hsub_deg hc; rw [Graph.edgeIncCard_def] at h1
    obtain ⟨⟨e₁, _⟩, he⟩ := Finset.card_pos.mp (h1.symm ▸ Nat.zero_lt_one)
    obtain ⟨heM, hinc⟩ := Finset.mem_filter.mp he
    have hmem := (denseAuxGraph_inc_iff e₁ _).mp hinc
    cases e₁ with
    | orig _ _ => obtain ⟨_, _, h⟩ := Sym2.mem_map.mp hmem; cases h
    | probHalf _ _ _ _ u hu =>
      rcases Sym2.mem_iff.mp hmem with h | h
      · cases h
      · obtain ⟨rfl, rfl⟩ := DenseVert.probSub.inj h; exact ⟨u, hu, heM⟩
    | probConn _ _ _ _ =>
      rcases Sym2.mem_iff.mp hmem with h | h
      · obtain ⟨rfl, rfl⟩ := DenseVert.probSub.inj h; exact absurd ((hmem_Cconn hc).mpr heM) hnot
      · cases h
    | _ => rcases Sym2.mem_iff.mp hmem with h | h <;> cases h
  have hc₁ := (Finset.mem_sdiff.mp hc₁_sd).1; have hc₂ := (Finset.mem_sdiff.mp hc₂_sd).1
  obtain ⟨u₁, hu₁, hu₁M⟩ := hhalf_ex hc₁ (Finset.mem_sdiff.mp hc₁_sd).2
  obtain ⟨u₂, hu₂, hu₂M⟩ := hhalf_ex hc₂ (Finset.mem_sdiff.mp hc₂_sd).2
  have hsub_gad : mkProbGadget hH hc₁ hc₂ hu₁ hu₂ ⊆ M' ∩ probGadgetAll H := fun e he ↦ by
    simp only [mkProbGadget, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
      true_and] at he
    rcases he with rfl | rfl | ⟨⟨c, hc_er⟩, rfl⟩
    · exact Finset.mem_inter.mpr ⟨hu₁M, mem_probGadgetAll.mpr rfl⟩
    · exact Finset.mem_inter.mpr ⟨hu₂M, mem_probGadgetAll.mpr rfl⟩
    · have hc2 : c ≠ c₂ := (Finset.mem_erase.mp hc_er).1
      have hc1 : c ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_er).2).1
      have hc : c ∈ H.classes := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_er)
      have hc_in : c ∈ Cconn := by_contra fun hnot ↦ by
        have h12 : c ∈ ({c₁, c₂} : Finset (Finset V)) :=
          hsdiff_eq ▸ Finset.mem_sdiff.mpr ⟨hc, hnot⟩
        simp [hc1, hc2] at h12
      exact Finset.mem_inter.mpr ⟨(hmem_Cconn hc).mp hc_in, mem_probGadgetAll.mpr rfl⟩
  have hcard_le : (M' ∩ probGadgetAll H).card ≤ p := by
    let subInc (c : {c // c ∈ H.classes}) : Finset E(denseAuxGraph G p w) :=
      M'.filter fun e ↦ (denseAuxGraph G p w).Inc e.1 (.probSub H hH c.1 c.2)
    have hcov_sub : M' ∩ probGadgetAll H ⊆ H.classes.attach.biUnion subInc := fun ⟨e₁, _⟩ he ↦ by
      obtain ⟨heM, hown⟩ := Finset.mem_inter.mp he; have hp_eq := mem_probGadgetAll.mp hown
      cases e₁ with
      | probHalf _ _ c hc _ _ | probConn _ _ c hc =>
        cases Sum.inl.inj (Sum.inr.inj hp_eq)
        exact Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _,
          Finset.mem_filter.mpr ⟨heM, (denseAuxGraph_inc_iff _ _).mpr (by simp)⟩⟩
      | _ => nomatch hp_eq
    calc (M' ∩ probGadgetAll H).card ≤ (H.classes.attach.biUnion subInc).card :=
          Finset.card_le_card hcov_sub
      _ ≤ ∑ c ∈ H.classes.attach, (subInc c).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ H.classes.attach, 1 := Finset.sum_congr rfl fun c _ ↦ by
            have := hsub_deg c.2
            rwa [Graph.edgeIncCard_def] at this
      _ = p := by rw [Finset.sum_const, Finset.card_attach, H.card_classes, smul_eq_mul, mul_one]
  refine ⟨c₁, c₂, hc₁, hc₂, hne, u₁, hu₁, u₂, hu₂,
    (Finset.eq_of_subset_of_card_le hsub_gad ?_).symm⟩
  rw [(mkProbGadget_spec hp hH hc₁ hc₂ hne hu₁ hu₂).2.1]; exact hcard_le

/-- Inverse classification of the slice `M' ∩ denseGadgetAll A` of an `(l, b)`-matching `M'`
at an active dense set `A ∈ activeDenseSets G p w`: either it selects two half-edges across an
edge `(u₁, u₂)` with `u₂ ∈ A \ denseCore G p A`, or it selects both center half-edges at `c_A`.
-/
theorem denseGadget_slice_spec
    {M' : Finset E(denseAuxGraph G p w)}
    (hM' : (denseAuxGraph G p w).IsIntervalMatching (denseLower G p w) (denseUpper G p w) M')
    {A : Finset V} (hA : A ∈ activeDenseSets G p w) :
    let Fd := M' ∩ denseGadgetAll A; let c_A := activeDenseCenter G p w A hA
    Fd.card = (denseNonCoreClasses G p A).card + 2 ∧
    ((∃ u₁ ∈ A, ∃ u₂ ∈ A \ denseCore G p A, G.Adj u₁ u₂ ∧
        (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) Fd =
          densePotential G p w A u₁ + densePotential G p w A u₂ ∧
        ∀ v : V, (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig v)) =
          (if v = u₁ then 1 else 0) + (if v = u₂ then 1 else 0)) ∨
      ((denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) Fd =
          2 * densePotential G p w A c_A ∧
        ∀ v : V, (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig v)) =
          if v = c_A then 2 else 0)) := by
  classical
  intro Fd c_A
  have hAdense : IsDenseSet G p A := (mem_activeDenseSets_iff.mp hA).1
  set nc := denseNonCoreClasses G p A
  let incSub (c : {c // c ∈ nc}) : Finset E(denseAuxGraph G p w) :=
    M'.filter fun e ↦ (denseAuxGraph G p w).Inc e.1 (.denseClassSub A hA c.1 c.2)
  let incCen : Finset E(denseAuxGraph G p w) :=
    M'.filter fun e ↦ (denseAuxGraph G p w).Inc e.1 (.denseCenterSub A hA)
  have hsub_card : ∀ c : {c // c ∈ nc}, (incSub c).card = 1 := fun c ↦ by
    have h := (Graph.isIntervalMatching_def _ _ _ _).mp hM'
      (denseVertMk (.denseClassSub A hA c.1 c.2))
    rw [denseLower_denseClassSub, denseUpper_denseClassSub, Graph.edgeIncCard_def] at h
    exact le_antisymm h.2 h.1
  have hcen_card : incCen.card = 2 := by
    have h := (Graph.isIntervalMatching_def _ _ _ _).mp hM' (denseVertMk (.denseCenterSub A hA))
    rw [denseLower_denseCenterSub, denseUpper_denseCenterSub, Graph.edgeIncCard_def] at h
    exact le_antisymm h.2 h.1
  have hpd_sub : (nc.attach : Set {c // c ∈ nc}).PairwiseDisjoint incSub :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun ⟨e₁, _⟩ h1 h2 ↦ by
      have m1 := (denseAuxGraph_inc_iff e₁ _).mp (Finset.mem_filter.mp h1).2
      have m2 := (denseAuxGraph_inc_iff e₁ _).mp (Finset.mem_filter.mp h2).2
      cases e₁ with
      | orig _ _ => obtain ⟨_, _, h⟩ := Sym2.mem_map.mp m1; cases h
      | denseClassHalf _ _ _ _ _ _ =>
        rcases Sym2.mem_iff.mp m1 with h | h <;>
          [cases h; obtain ⟨rfl, rfl⟩ := DenseVert.denseClassSub.inj h]
        rcases Sym2.mem_iff.mp m2 with h | h <;>
          [cases h; obtain ⟨_, hEq⟩ := DenseVert.denseClassSub.inj h]
        exact hne (Subtype.ext hEq.symm)
      | denseClassConn _ _ _ _ =>
        rcases Sym2.mem_iff.mp m1 with h | h <;>
          [obtain ⟨rfl, rfl⟩ := DenseVert.denseClassSub.inj h; cases h]
        rcases Sym2.mem_iff.mp m2 with h | h <;>
          [obtain ⟨_, hEq⟩ := DenseVert.denseClassSub.inj h; cases h]
        exact hne (Subtype.ext hEq.symm)
      | _ => rcases Sym2.mem_iff.mp m1 with h | h <;> cases h
  have hdisj_sc : Disjoint (nc.attach.biUnion incSub) incCen :=
    Finset.disjoint_left.mpr fun ⟨e₁, _⟩ h1 h2 ↦ by
      obtain ⟨_, _, hc1⟩ := Finset.mem_biUnion.mp h1
      have m1 := (denseAuxGraph_inc_iff e₁ _).mp (Finset.mem_filter.mp hc1).2
      have m2 := (denseAuxGraph_inc_iff e₁ _).mp (Finset.mem_filter.mp h2).2
      cases e₁ with
      | orig _ _ => obtain ⟨_, _, h⟩ := Sym2.mem_map.mp m1; cases h
      | denseClassHalf _ _ _ _ _ _ | denseClassConn _ _ _ _ =>
        rcases Sym2.mem_iff.mp m2 with h2' | h2' <;> cases h2'
      | _ => rcases Sym2.mem_iff.mp m1 with h1' | h1' <;> cases h1'
  have hFd_eq : Fd = nc.attach.biUnion incSub ∪ incCen := by
    ext ⟨e₁, _⟩
    simp only [Fd, Finset.mem_inter, mem_denseGadgetAll, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_attach, true_and, incSub, incCen, Finset.mem_filter, denseAuxGraph_inc_iff]
    cases e₁ with
    | orig _ _ | probHalf _ _ _ _ _ _ | probConn _ _ _ _ => simp
    | denseClassHalf A' hA' c hc _ _ =>
      by_cases hAA : A' = A
      · subst hAA
        simp only [denseEdgePart_denseClassHalf, denseEdgeEnds_denseClassHalf, Sym2.mem_iff,
          reduceCtorEq, false_or, and_true]
        exact ⟨fun h ↦ Or.inl ⟨⟨c, hc⟩, h, rfl⟩,
          fun h ↦ h.elim (fun ⟨_, hm, _⟩ ↦ hm) (fun ⟨_, hc'⟩ ↦ nomatch hc')⟩
      · simp [hAA, Ne.symm hAA]
    | denseClassConn A' hA' c hc =>
      by_cases hAA : A' = A
      · subst hAA
        simp only [denseEdgePart_denseClassConn, denseEdgeEnds_denseClassConn, Sym2.mem_iff,
          reduceCtorEq, or_false, and_true]
        exact ⟨fun h ↦ Or.inl ⟨⟨c, hc⟩, h, rfl⟩,
          fun h ↦ h.elim (fun ⟨_, hm, _⟩ ↦ hm) (fun ⟨_, hc'⟩ ↦ nomatch hc')⟩
      · simp [hAA, Ne.symm hAA]
    | denseCenterHalf A' hA' i | denseCenterConn A' hA' i =>
      by_cases hAA : A' = A <;> simp [hAA, Ne.symm]
  have hFd_card : Fd.card = nc.card + 2 := by
    rw [hFd_eq, Finset.card_union_of_disjoint hdisj_sc, Finset.card_biUnion hpd_sub, hcen_card,
      Finset.sum_congr rfl fun c _ ↦ hsub_card c, Finset.sum_const, Finset.card_attach,
      smul_eq_mul, mul_one]
  set Fd_conn := Fd.filter fun e ↦ DenseVert.denseGlob A hA ∈ denseEdgeEnds e.1
  set Fd_half := Fd.filter fun e ↦ DenseVert.denseGlob A hA ∉ denseEdgeEnds e.1
  have hdisj_ch : Disjoint Fd_conn Fd_half := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion_ch : Fd_conn ∪ Fd_half = Fd := Finset.filter_union_filter_not_eq _ Fd
  have hconn_eq : Fd_conn =
      M'.filter (fun e ↦ (denseAuxGraph G p w).Inc e.1 (denseVertMk (.denseGlob A hA)).1) := by
    ext ⟨e₁, _⟩
    simp only [Fd_conn, Fd, Finset.mem_filter, Finset.mem_inter, mem_denseGadgetAll,
      denseAuxGraph_inc_iff]
    refine ⟨fun ⟨⟨heM, _⟩, hinc⟩ ↦ ⟨heM, hinc⟩, fun ⟨heM, hinc⟩ ↦ ⟨⟨heM, ?_⟩, hinc⟩⟩
    cases e₁ with
    | orig _ _ => obtain ⟨_, _, h⟩ := Sym2.mem_map.mp hinc; cases h
    | denseClassConn _ _ _ _ | denseCenterConn _ _ _ =>
      rcases Sym2.mem_iff.mp hinc with h | h
      · cases h
      · cases h; rfl
    | _ => rcases Sym2.mem_iff.mp hinc with h | h <;> cases h
  have hconn_card : Fd_conn.card = nc.card := by
    have h := (Graph.isIntervalMatching_def _ _ _ _).mp hM' (denseVertMk (.denseGlob A hA))
    rw [denseLower_denseGlob, denseUpper_denseGlob] at h; rw [hconn_eq, ← Graph.edgeIncCard_def]
    exact le_antisymm h.2 h.1
  have hhalf_card : Fd_half.card = 2 := by
    have := Finset.card_union_of_disjoint hdisj_ch; rw [hunion_ch, hFd_card, hconn_card] at this
    omega
  have hconn_wt : (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) Fd_conn = 0 := by
    rw [Graph.edgeWeightSum_def]; refine Finset.sum_eq_zero fun ⟨e₁, _⟩ he ↦ ?_
    obtain ⟨heFd, hinc⟩ := Finset.mem_filter.mp he
    have hp_eq := mem_denseGadgetAll.mp (Finset.mem_inter.mp heFd).2
    cases e₁ with
    | denseClassConn _ _ _ _ => exact denseWeight_denseClassConn _ _
    | denseCenterConn _ _ _ => exact denseWeight_denseCenterConn _ _
    | denseClassHalf _ _ _ _ _ _ | denseCenterHalf _ _ _ =>
      rcases Sym2.mem_iff.mp hinc with h | h <;> cases h
    | _ => nomatch hp_eq
  have hconn_orig : ∀ v : V,
      (denseAuxGraph G p w).edgeIncCard Fd_conn (denseVertMk (.orig v)) = 0 := fun v ↦
    edgeIncCard_eq_zero_of_forall fun ⟨e₁, _⟩ he horig ↦ by
      obtain ⟨heFd, hinc⟩ := Finset.mem_filter.mp he
      have hp_eq := mem_denseGadgetAll.mp (Finset.mem_inter.mp heFd).2
      cases e₁ with
      | denseClassConn _ _ _ _ | denseCenterConn _ _ _ =>
        rcases Sym2.mem_iff.mp horig with h | h <;> cases h
      | denseClassHalf _ _ _ _ _ _ | denseCenterHalf _ _ _ =>
        rcases Sym2.mem_iff.mp hinc with h | h <;> cases h
      | _ => nomatch hp_eq
  obtain ⟨e₁, e₂, he12, hhalf_eq⟩ := Finset.card_eq_two.mp hhalf_card
  have he₁_mem : e₁ ∈ Fd_half := hhalf_eq ▸ Finset.mem_insert_self _ _
  have he₂_mem : e₂ ∈ Fd_half :=
    hhalf_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hhalf_wt : (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) Fd =
      denseWeight G p w e₁ + denseWeight G p w e₂ := by
    rw [← hunion_ch, Graph.edgeWeightSum_union_of_disjoint _ hdisj_ch, hconn_wt, zero_add,
      hhalf_eq, Graph.edgeWeightSum_insert_of_notMem _ (Finset.notMem_singleton.mpr he12),
      Graph.edgeWeightSum_def, Finset.sum_singleton]
  have hhalf_orig : ∀ v : V, (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig v)) =
      (if DenseVert.orig v ∈ denseEdgeEnds e₁.1 then 1 else 0) +
      (if DenseVert.orig v ∈ denseEdgeEnds e₂.1 then 1 else 0) := fun v ↦ by
    have he12' : denseEdgeMk e₁.1 ∉ ({denseEdgeMk e₂.1} : Finset E(denseAuxGraph G p w)) :=
      Finset.notMem_singleton.mpr he12
    rw [← hunion_ch, Graph.edgeIncCard_union_of_disjoint hdisj_ch, hconn_orig v, zero_add,
      hhalf_eq, show e₁ = denseEdgeMk e₁.1 from rfl, show e₂ = denseEdgeMk e₂.1 from rfl,
      edgeIncCard_insert_denseEdgeMk he12', Graph.edgeIncCard_singleton]
    simp only [denseAuxGraph_inc_iff]; omega
  have hhalf_shape : ∀ e ∈ Fd_half,
      (∃ (c : Finset V) (hc : c ∈ nc) (u : V) (hu : u ∈ c),
        e = denseEdgeMk (.denseClassHalf A hA c hc u hu)) ∨
      (∃ i : Bool, e = denseEdgeMk (.denseCenterHalf A hA i)) := fun ⟨d, _⟩ hd ↦ by
    obtain ⟨heFd, hng⟩ := Finset.mem_filter.mp hd
    have hp_eq := mem_denseGadgetAll.mp (Finset.mem_inter.mp heFd).2
    cases d with
    | denseClassHalf _ _ c hc u hu =>
      cases Sum.inr.inj (Sum.inr.inj hp_eq); exact Or.inl ⟨c, hc, u, hu, rfl⟩
    | denseCenterHalf _ _ i => cases Sum.inr.inj (Sum.inr.inj hp_eq); exact Or.inr ⟨i, rfl⟩
    | denseClassConn _ _ _ _ | denseCenterConn _ _ _ =>
      cases Sum.inr.inj (Sum.inr.inj hp_eq); exact absurd (by simp) hng
    | _ => nomatch hp_eq
  refine ⟨hFd_card, ?_⟩
  rcases hhalf_shape e₁ he₁_mem with ⟨c₁, hc₁, u₁, hu₁, rfl⟩ | ⟨i₁, rfl⟩ <;>
    rcases hhalf_shape e₂ he₂_mem with ⟨c₂, hc₂, u₂, hu₂, rfl⟩ | ⟨i₂, rfl⟩
  · have hc12 : c₁ ≠ c₂ := fun hcc ↦ by
      subst hcc
      have hsub2 : ({denseEdgeMk (.denseClassHalf A hA c₁ hc₁ u₁ hu₁),
          denseEdgeMk (.denseClassHalf A hA c₁ hc₂ u₂ hu₂)} :
            Finset E(denseAuxGraph G p w)) ⊆ incSub ⟨c₁, hc₁⟩ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp he₁_mem).1).1,
            (denseAuxGraph_inc_iff _ _).mpr (by simp)⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp he₂_mem).1).1,
            (denseAuxGraph_inc_iff _ _).mpr (by simp)⟩
      have hcard2 := (Finset.card_pair he12).symm ▸ Finset.card_le_card hsub2
      rw [hsub_card ⟨c₁, hc₁⟩] at hcard2; omega
    have hu₁s := denseNonCoreClasses_subset_sdiff hAdense hc₁ hu₁
    exact Or.inl ⟨u₁, (Finset.mem_sdiff.mp hu₁s).1, u₂,
      denseNonCoreClasses_subset_sdiff hAdense hc₂ hu₂,
      adj_of_mem_denseNonCoreClasses_ne hAdense hc₁ hc₂ hc12 hu₁ hu₂,
      by simpa using hhalf_wt, fun v ↦ by simpa using hhalf_orig v⟩
  · have hu₁s := denseNonCoreClasses_subset_sdiff hAdense hc₁ hu₁
    have hcA_mem := activeDenseCenter_mem hA
    exact Or.inl ⟨c_A, denseCore_subset A hcA_mem, u₁, hu₁s,
      adj_of_mem_denseCore hAdense.1 hcA_mem (Finset.mem_sdiff.mp hu₁s).1
        fun h ↦ (Finset.mem_sdiff.mp hu₁s).2 (h ▸ hcA_mem),
      by rw [hhalf_wt, denseWeight_denseClassHalf, denseWeight_denseCenterHalf, add_comm],
      fun v ↦ by rw [hhalf_orig v]; simp [c_A, add_comm]⟩
  · have hu₂s := denseNonCoreClasses_subset_sdiff hAdense hc₂ hu₂
    have hcA_mem := activeDenseCenter_mem hA
    exact Or.inl ⟨c_A, denseCore_subset A hcA_mem, u₂, hu₂s,
      adj_of_mem_denseCore hAdense.1 hcA_mem (Finset.mem_sdiff.mp hu₂s).1
        fun h ↦ (Finset.mem_sdiff.mp hu₂s).2 (h ▸ hcA_mem),
      by simpa using hhalf_wt, fun v ↦ by simpa [c_A] using hhalf_orig v⟩
  · exact Or.inr
      ⟨by rw [hhalf_wt, denseWeight_denseCenterHalf, denseWeight_denseCenterHalf]; ring,
       fun v ↦ by rw [hhalf_orig v]; by_cases hv : v = c_A <;> simp [c_A, hv]⟩

end GadgetSlices

/-! ### 2. Edge-Degree and Original-Edge Decomposition Helpers -/

section DecompositionHelpers

variable {V : Type*}

/-- Erasing `s(u₁, u₂)` (`u₁ ≠ u₂`) from `E` decreases `edgeDegree` at `u₁` and `u₂` by `1`
each. -/
theorem edgeDegree_erase_mk_add [DecidableEq V] {E : Finset (Sym2 V)}
    {u₁ u₂ : V} (he : s(u₁, u₂) ∈ E) (hne : u₁ ≠ u₂) (x : V) :
    SimpleGraph.edgeDegree (E.erase s(u₁, u₂)) x +
      ((if x = u₁ then 1 else 0) + (if x = u₂ then 1 else 0)) =
      SimpleGraph.edgeDegree E x := by
  have hpos : (if x ∈ s(u₁, u₂) then 1 else 0) ≤ SimpleGraph.edgeDegree E x := by
    split_ifs with hx
    · exact edgeDegree_pos_iff.mpr ⟨s(u₁, u₂), he, hx⟩
    · exact Nat.zero_le _
  rw [edgeDegree_erase_of_mem he x]
  by_cases h1 : x = u₁ <;> by_cases h2 : x = u₂
  · exact absurd (h1.symm.trans h2) hne
  · subst h1; simp [h2] at hpos ⊢; omega
  · subst h2; simp [h1] at hpos ⊢; omega
  · have hxnot : x ∉ s(u₁, u₂) := by simp [Sym2.mem_iff, h1, h2]
    simp [h1, h2, hxnot]

/-- Inserting `s(a, b)` and `s(a, c)` into `E` yields positive `edgeDegree` at `a`, `b`, and `c`.
-/
theorem edgeDegree_insert_two_pos [DecidableEq V] {E : Finset (Sym2 V)}
    {a b c : V} {x : V} (hx : x = a ∨ x = b ∨ x = c) :
    1 ≤ SimpleGraph.edgeDegree (insert s(a, b) (insert s(a, c) E)) x := by
  rcases hx with rfl | rfl | rfl
  · exact Nat.succ_le_iff.mpr (edgeDegree_pos_iff.mpr ⟨s(x, b), Finset.mem_insert_self _ _,
      Sym2.mem_mk_left _ _⟩)
  · exact Nat.succ_le_iff.mpr (edgeDegree_pos_iff.mpr ⟨s(a, x), Finset.mem_insert_self _ _,
      Sym2.mem_mk_right _ _⟩)
  · exact Nat.succ_le_iff.mpr (edgeDegree_pos_iff.mpr ⟨s(a, x),
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Sym2.mem_mk_right _ _⟩)

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {p : ℕ} {w : Sym2 V → ℝ}

/-- Induced edge finsets of problematic `K^p_2` subgraphs and active dense sets are pairwise
disjoint and mutually disjoint. -/
theorem disjoint_prob_active_inducedEdges (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2))
    (hw_ind : IsPartiteVertexInduced G p 2 w) :
    ((probKptFinset G p w : Set (G.EquipartiteSubgraph p 2)).PairwiseDisjoint
      fun H ↦ inducedEdges G H.verts) ∧
    ((activeDenseSets G p w : Set (Finset V)).PairwiseDisjoint fun A ↦ inducedEdges G A) ∧
    Disjoint ((probKptFinset G p w).biUnion fun H ↦ inducedEdges G H.verts)
      ((activeDenseSets G p w).biUnion fun A ↦ inducedEdges G A) :=
  ⟨fun _ h₁ _ h₂ hne ↦ disjoint_inducedEdges (probKptFinset_pairwiseDisjoint h₁ h₂ hne),
   fun _ h₁ _ h₂ hne ↦ disjoint_inducedEdges (dense_disjoint_of_ne hp hb
     (mem_activeDenseSets_iff.mp h₁).1 (mem_activeDenseSets_iff.mp h₂).1 hne),
   Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ by
     obtain ⟨H, hH, heH⟩ := Finset.mem_biUnion.mp he₁
     obtain ⟨A, hA, heA⟩ := Finset.mem_biUnion.mp he₂
     exact Finset.disjoint_left.mp (disjoint_inducedEdges (dense_disjoint_problematic hp hb
       (mem_activeDenseSets_iff.mp hA).1 hw_ind (mem_probKptFinset_iff.mp hH))) heH heA⟩

/-- Reassembly formulas (graph containment, total weight, and vertex degrees) for replacing the
problematic-`K^p_2` and active-dense induced parts of `E₀` by `Ep` and `Ed`. -/
theorem reassemble_orig_edges (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2))
    (hw_ind : IsPartiteVertexInduced G p 2 w) (E₀ : Finset (Sym2 V))
    {Ep : G.EquipartiteSubgraph p 2 → Finset (Sym2 V)} {Ed : Finset V → Finset (Sym2 V)}
    (hEp : ∀ H ∈ probKptFinset G p w, Ep H ⊆ inducedEdges G H.verts)
    (hEd : ∀ A ∈ activeDenseSets G p w, Ed A ⊆ inducedEdges G A) :
    let U := ((probKptFinset G p w).biUnion fun H ↦ inducedEdges G H.verts) ∪
      ((activeDenseSets G p w).biUnion fun A ↦ inducedEdges G A)
    let E_new := (E₀ \ U) ∪ (probKptFinset G p w).biUnion Ep ∪ (activeDenseSets G p w).biUnion Ed
    (E₀ ⊆ G.edgeFinset → E_new ⊆ G.edgeFinset) ∧
    SimpleGraph.edgeSetWeight w E_new = SimpleGraph.edgeSetWeight w (E₀ \ U) +
      (∑ H ∈ probKptFinset G p w, SimpleGraph.edgeSetWeight w (Ep H)) +
      (∑ A ∈ activeDenseSets G p w, SimpleGraph.edgeSetWeight w (Ed A)) ∧
    (∀ v : V, SimpleGraph.edgeDegree E_new v = SimpleGraph.edgeDegree (E₀ \ U) v +
      (∑ H ∈ probKptFinset G p w, SimpleGraph.edgeDegree (Ep H) v) +
      (∑ A ∈ activeDenseSets G p w, SimpleGraph.edgeDegree (Ed A) v)) := by
  intro U E_new
  obtain ⟨hpdP, hpdD, hdisjPD⟩ := disjoint_prob_active_inducedEdges hp hb hw_ind
  have hpdEp : (probKptFinset G p w : Set _).PairwiseDisjoint Ep :=
    fun _ h₁ _ h₂ hne ↦ (hpdP h₁ h₂ hne).mono (hEp _ h₁) (hEp _ h₂)
  have hpdEd : (activeDenseSets G p w : Set _).PairwiseDisjoint Ed :=
    fun _ h₁ _ h₂ hne ↦ (hpdD h₁ h₂ hne).mono (hEd _ h₁) (hEd _ h₂)
  have hsubP := Finset.biUnion_mono hEp; have hsubD := Finset.biUnion_mono hEd
  have hd1 : Disjoint (E₀ \ U) ((probKptFinset G p w).biUnion Ep) :=
    Finset.disjoint_left.mpr fun _ he₁ he₂ ↦
      (Finset.mem_sdiff.mp he₁).2 (Finset.mem_union_left _ (hsubP he₂))
  have hd2 : Disjoint ((E₀ \ U) ∪ (probKptFinset G p w).biUnion Ep)
      ((activeDenseSets G p w).biUnion Ed) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr fun _ he₁ he₂ ↦
        (Finset.mem_sdiff.mp he₁).2 (Finset.mem_union_right _ (hsubD he₂)),
       hdisjPD.mono hsubP hsubD⟩
  refine ⟨fun hE₀ ↦ Finset.union_subset (Finset.union_subset (Finset.sdiff_subset.trans hE₀)
      (Finset.biUnion_subset.mpr fun H hH ↦ (hEp H hH).trans (inducedEdges_subset H.verts)))
      (Finset.biUnion_subset.mpr fun A hA ↦ (hEd A hA).trans (inducedEdges_subset A)), ?_,
    fun v ↦ ?_⟩
  · rw [edgeSetWeight_union_disjoint w hd2, edgeSetWeight_union_disjoint w hd1,
      edgeSetWeight_biUnion_disjoint w hpdEp, edgeSetWeight_biUnion_disjoint w hpdEd]
  · rw [edgeDegree_union_disjoint hd2, edgeDegree_union_disjoint hd1,
      edgeDegree_biUnion_disjoint hpdEp, edgeDegree_biUnion_disjoint hpdEd]

/-- Canonical partition of any `E₀ : Finset (Sym2 V)` into its exterior part `E₀ \ U` and its
intersections with problematic-`K^p_2` and active-dense induced edge sets. -/
theorem orig_partition_self (E₀ : Finset (Sym2 V)) :
    let U := ((probKptFinset G p w).biUnion fun H ↦ inducedEdges G H.verts) ∪
      ((activeDenseSets G p w).biUnion fun A ↦ inducedEdges G A)
    E₀ = (E₀ \ U) ∪ (probKptFinset G p w).biUnion (fun H ↦ E₀ ∩ inducedEdges G H.verts) ∪
      (activeDenseSets G p w).biUnion (fun A ↦ E₀ ∩ inducedEdges G A) := by
  intro U; ext e; simp only [U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion,
    Finset.mem_inter]
  by_cases heU : (∃ a ∈ probKptFinset G p w, e ∈ inducedEdges G a.verts) ∨
      ∃ a ∈ activeDenseSets G p w, e ∈ inducedEdges G a
  · rcases heU with ⟨H, hH, heH⟩ | ⟨A, hA, heA⟩
    · exact ⟨fun he ↦ Or.inl (Or.inr ⟨H, hH, he, heH⟩), fun h ↦ by tauto⟩
    · exact ⟨fun he ↦ Or.inr ⟨A, hA, he, heA⟩, fun h ↦ by tauto⟩
  · exact ⟨fun he ↦ Or.inl (Or.inl ⟨he, heU⟩), fun h ↦ by tauto⟩

/-- Decomposition of `(denseAuxGraph G p w).edgeIncCard M' (denseVertMk (.orig v))` into original
edge degree plus problematic-gadget and active-dense gadget incidences. -/
theorem edgeIncCard_denseAuxGraph_orig_decomp {M' : Finset E(denseAuxGraph G p w)} (v : V) :
    (denseAuxGraph G p w).edgeIncCard M' (denseVertMk (.orig v)) =
      SimpleGraph.edgeDegree (origEdgesOf M') v +
      (∑ H ∈ probKptFinset G p w,
        (denseAuxGraph G p w).edgeIncCard (M' ∩ probGadgetAll H) (denseVertMk (.orig v))) +
      (∑ A ∈ activeDenseSets G p w,
        (denseAuxGraph G p w).edgeIncCard (M' ∩ denseGadgetAll A) (denseVertMk (.orig v))) := by
  conv_lhs => rw [denseMatching_partition_eq M']
  rw [combDenseEdges_edgeIncCard (fun _ _ ↦ Finset.inter_subset_right)
      (fun _ _ ↦ Finset.inter_subset_right),
    liftOrigEdges_edgeIncCard_orig (origEdgesOf_subset M')]

/-- At any core vertex `v ∈ denseCore G p A`, the incidence count of `M'` at `.orig v` equals the
original degree in `origEdgesOf M' ∩ inducedEdges G A` plus the gadget contribution of `A` (when
`A ∈ activeDenseSets G p w`). -/
theorem edgeIncCard_orig_eq_of_mem_denseCore (hp : 3 ≤ p)
    (hb : IsBoundedGraph G (2 * p - 2)) (hw_ind : IsPartiteVertexInduced G p 2 w)
    (M' : Finset E(denseAuxGraph G p w)) {A : Finset V} (hA : IsDenseSet G p A)
    {v : V} (hvC : v ∈ denseCore G p A) :
    (denseAuxGraph G p w).edgeIncCard M' (denseVertMk (.orig v)) =
      SimpleGraph.edgeDegree (origEdgesOf M' ∩ inducedEdges G A) v +
      if A ∈ activeDenseSets G p w then
        (denseAuxGraph G p w).edgeIncCard (M' ∩ denseGadgetAll A) (denseVertMk (.orig v))
      else 0 := by
  have hfp : ∀ H ∈ probKptFinset G p w,
      (denseAuxGraph G p w).edgeIncCard (M' ∩ probGadgetAll H) (denseVertMk (.orig v)) = 0 :=
    fun H hH ↦ edgeIncCard_eq_zero_of_forall fun ⟨e₁, _⟩ he hvinc ↦ by
      have hp_eq := mem_probGadgetAll.mp (Finset.mem_inter.mp he).2
      cases e₁ with
      | probHalf H' _ c' hc' u hu =>
        cases Sum.inl.inj (Sum.inr.inj hp_eq)
        rcases Sym2.mem_iff.mp hvinc with h | h
        · cases DenseVert.orig.inj h
          exact Finset.disjoint_left.mp
            (dense_disjoint_problematic hp hb hA hw_ind (mem_probKptFinset_iff.mp hH))
            (EquipartiteSubgraph.mem_verts_of_mem hc' hu) (denseCore_subset A hvC)
        · cases h
      | probConn _ _ _ _ => rcases Sym2.mem_iff.mp hvinc with h | h <;> cases h
      | _ => nomatch hp_eq
  have hfd_ne : ∀ B ∈ activeDenseSets G p w, B ≠ A →
      (denseAuxGraph G p w).edgeIncCard (M' ∩ denseGadgetAll B) (denseVertMk (.orig v)) = 0 :=
    fun B hB hne ↦ edgeIncCard_eq_zero_of_forall fun ⟨e₁, _⟩ he hvinc ↦ by
      have hp_eq := mem_denseGadgetAll.mp (Finset.mem_inter.mp he).2
      have hvNotB : v ∉ B := fun hvB ↦ Finset.disjoint_left.mp
        (dense_disjoint_of_ne hp hb (mem_activeDenseSets_iff.mp hB).1 hA hne)
        hvB (denseCore_subset A hvC)
      cases e₁ with
      | denseClassHalf B' _ c' hc' u hu =>
        cases Sum.inr.inj (Sum.inr.inj hp_eq)
        rcases Sym2.mem_iff.mp hvinc with h | h
        · cases DenseVert.orig.inj h
          exact hvNotB (Finset.mem_sdiff.mp
            (denseNonCoreClasses_subset_sdiff (mem_activeDenseSets_iff.mp hB).1 hc' hu)).1
        · cases h
      | denseCenterHalf B' hB' _ =>
        cases Sum.inr.inj (Sum.inr.inj hp_eq)
        rcases Sym2.mem_iff.mp hvinc with h | h
        · cases DenseVert.orig.inj h; exact hvNotB (denseCore_subset B (activeDenseCenter_mem hB'))
        · cases h
      | denseClassConn _ _ _ _ | denseCenterConn _ _ _ =>
        rcases Sym2.mem_iff.mp hvinc with h | h <;> cases h
      | _ => nomatch hp_eq
  rw [edgeIncCard_denseAuxGraph_orig_decomp,
    edgeDegree_inter_inducedEdges_of_mem_denseCore (origEdgesOf_subset M') hvC,
    Finset.sum_eq_zero hfp]
  split_ifs with hAct
  · rw [Finset.sum_eq_single A (fun B hB hne ↦ hfd_ne B hB hne)
      (fun hnot ↦ absurd hAct hnot), add_zero]
  · rw [Finset.sum_eq_zero (fun B hB ↦ hfd_ne B hB (fun h ↦ hAct (h ▸ hB))), add_zero, add_zero]

/-- Lower bound `1` on the sum of original degree in `G[A]` and dense-gadget incidence at every
core vertex `v ∈ denseCore G p A` for any `(l, b)`-matching `M'`. -/
theorem orig_edgeIncCard_lower_of_mem_denseCore (hp : 3 ≤ p)
    (hb : IsBoundedGraph G (2 * p - 2)) (hw_ind : IsPartiteVertexInduced G p 2 w)
    {M' : Finset E(denseAuxGraph G p w)}
    (hM' : (denseAuxGraph G p w).IsIntervalMatching (denseLower G p w) (denseUpper G p w) M')
    {A : Finset V} (hA : IsDenseSet G p A) {v : V} (hvC : v ∈ denseCore G p A) :
    1 ≤ SimpleGraph.edgeDegree (origEdgesOf M' ∩ inducedEdges G A) v +
      if A ∈ activeDenseSets G p w then
        (denseAuxGraph G p w).edgeIncCard (M' ∩ denseGadgetAll A) (denseVertMk (.orig v))
      else 0 := by
  have hlow := ((Graph.isIntervalMatching_def _ _ _ _).mp hM' (denseVertMk (.orig v))).1
  have hdeg := (mem_denseCore_iff.mp hvC).2.2
  have hlo1 : origLower G (2 * p - 2) v = 1 := by
    rw [origLower_def]; split_ifs <;> omega
  rwa [denseLower_orig, hlo1,
    edgeIncCard_orig_eq_of_mem_denseCore hp hb hw_ind M' hA hvC] at hlow

end DecompositionHelpers

/-! ### 3. Initial Linear-Cardinality $(l, b)$-Matching -/

section InitialIntervalMatching

variable {V : Type*}

/-- Every `(2 * p - 2)`-bounded graph (`3 ≤ p`) admits an `(l, b)`-matching `M'` of
`denseAuxGraph G p w` of cardinality at most `3 * Fintype.card V`. -/
theorem dense_exists_linear_card_intervalMatching {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {p : ℕ} (hp : 3 ≤ p)
    (hb : IsBoundedGraph G (2 * p - 2)) (w : Sym2 V → ℝ) :
    ∃ M' : Finset E(denseAuxGraph G p w),
      (denseAuxGraph G p w).IsIntervalMatching (denseLower G p w) (denseUpper G p w) M' ∧
      M'.card ≤ 3 * Fintype.card V := by
  classical
  let Centers : Finset V :=
    (activeDenseSets G p w).attach.image fun A ↦ activeDenseCenter G p w A.1 A.2
  have hCen_le : ∀ H : G.EquipartiteSubgraph p 2, (H.verts ∩ Centers).card ≤ 1 := fun H ↦
    Finset.card_le_one.mpr fun x hx y hy ↦ by
      obtain ⟨A₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
      obtain ⟨A₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
      have h1 := dense_verts_eq_of_inter_nonempty hp hb (mem_activeDenseSets_iff.mp A₁.2).1
        ⟨_, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
          denseCore_subset _ (activeDenseCenter_mem A₁.2)⟩⟩
      have h2 := dense_verts_eq_of_inter_nonempty hp hb (mem_activeDenseSets_iff.mp A₂.2).1
        ⟨_, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
          denseCore_subset _ (activeDenseCenter_mem A₂.2)⟩⟩
      have hAeq : A₁ = A₂ := Subtype.ext (h1.symm.trans h2); subst hAeq; rfl
  have hprob_choice : ∀ H : {H // H ∈ probKptFinset G p w},
      ∃ q : Finset V × Finset V × V × V,
        q.1 ∈ H.1.classes ∧ q.2.1 ∈ H.1.classes ∧ q.1 ≠ q.2.1 ∧
        q.2.2.1 ∈ q.1 ∧ q.2.2.2 ∈ q.2.1 ∧ q.2.2.1 ∉ Centers ∧ q.2.2.2 ∉ Centers := fun H ↦ by
    let Good := H.1.classes.filter fun c ↦ Disjoint c Centers
    let Bad := H.1.classes.filter fun c ↦ ¬ Disjoint c Centers
    have hBad_le : Bad.card ≤ 1 := Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ ↦ by
      by_contra hne
      obtain ⟨x, hxc₁, hxC⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hc₁).2
      obtain ⟨y, hyc₂, hyC⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hc₂).2
      have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp
        (H.1.pairwiseDisjoint (Finset.mem_filter.mp hc₁).1 (Finset.mem_filter.mp hc₂).1 hne)
        hxc₁ (h ▸ hyc₂)
      have hsub : ({x, y} : Finset V) ⊆ H.1.verts ∩ Centers := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr
            ⟨EquipartiteSubgraph.mem_verts_of_mem (Finset.mem_filter.mp hc₁).1 hxc₁, hxC⟩
        · exact Finset.mem_inter.mpr
            ⟨EquipartiteSubgraph.mem_verts_of_mem (Finset.mem_filter.mp hc₂).1 hyc₂, hyC⟩
      have h2 : 2 ≤ (H.1.verts ∩ Centers).card := by
        simpa [Finset.card_pair hxy] using Finset.card_le_card hsub
      have h1 := hCen_le H.1; omega
    have hGood_gt : 1 < Good.card := by
      have hun := Finset.filter_union_filter_not_eq (fun c ↦ Disjoint c Centers) H.1.classes
      have hsum := Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter_not H.1.classes H.1.classes (fun c ↦ Disjoint c Centers))
      change (Good ∪ Bad).card = Good.card + Bad.card at hsum
      rw [hun, H.1.card_classes] at hsum; omega
    obtain ⟨c₁, hc₁g, c₂, hc₂g, hne⟩ := Finset.one_lt_card.mp hGood_gt
    have hc₁ := (Finset.mem_filter.mp hc₁g).1; have hc₂ := (Finset.mem_filter.mp hc₂g).1
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by rw [H.1.card_mem c₁ hc₁]; decide)
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by rw [H.1.card_mem c₂ hc₂]; decide)
    exact ⟨⟨c₁, c₂, u₁, u₂⟩, hc₁, hc₂, hne, hu₁, hu₂,
      Finset.disjoint_left.mp (Finset.mem_filter.mp hc₁g).2 hu₁,
      Finset.disjoint_left.mp (Finset.mem_filter.mp hc₂g).2 hu₂⟩
  let sel (H : {H // H ∈ probKptFinset G p w}) := (hprob_choice H).choose
  have hsel (H : {H // H ∈ probKptFinset G p w}) := (hprob_choice H).choose_spec
  let aOf (H : {H // H ∈ probKptFinset G p w}) : V := (sel H).2.2.1
  let bOf (H : {H // H ∈ probKptFinset G p w}) : V := (sel H).2.2.2
  have hab_ne : ∀ H, aOf H ≠ bOf H := fun H h ↦
    Finset.disjoint_left.mp (H.1.pairwiseDisjoint (hsel H).1 (hsel H).2.1 (hsel H).2.2.1)
      (hsel H).2.2.2.1 (show aOf H ∈ (sel H).2.1 from h ▸ (hsel H).2.2.2.2.1)
  have hab_edge : ∀ H, s(aOf H, bOf H) ∈ G.edgeFinset := fun H ↦
    H.1.edges_subset_edgeFinset (EquipartiteSubgraph.mk_mem_edges.mpr ⟨(sel H).1, (hsel H).1,
      (sel H).2.1, (hsel H).2.1, (hsel H).2.2.1, (hsel H).2.2.2.1, (hsel H).2.2.2.2.1⟩)
  let Fp : G.EquipartiteSubgraph p 2 → Finset E(denseAuxGraph G p w) := fun H ↦
    if hH : H ∈ probKptFinset G p w then mkProbGadget hH (hsel ⟨H, hH⟩).1 (hsel ⟨H, hH⟩).2.1
      (hsel ⟨H, hH⟩).2.2.2.1 (hsel ⟨H, hH⟩).2.2.2.2.1 else ∅
  let Fd : Finset V → Finset E(denseAuxGraph G p w) := fun A ↦
    if hA : A ∈ activeDenseSets G p w then (exists_denseGadget_doubleCenter hA).choose else ∅
  let P_pts : Finset V := (probKptFinset G p w).attach.biUnion fun H ↦ {aOf H, bOf H}
  have hP_pts_iff : ∀ v : V, v ∈ P_pts ↔
      ∃ H : {H // H ∈ probKptFinset G p w}, v = aOf H ∨ v = bOf H := fun v ↦ by simp [P_pts]
  have hP_disj_C : Disjoint P_pts Centers := Finset.disjoint_left.mpr fun v hvP hvC ↦ by
    obtain ⟨H, rfl | rfl⟩ := (hP_pts_iff v).mp hvP
    exacts [(hsel H).2.2.2.2.2.1 hvC, (hsel H).2.2.2.2.2.2 hvC]
  have hFp_orig : ∀ v : V, (∑ H ∈ probKptFinset G p w,
        (denseAuxGraph G p w).edgeIncCard (Fp H) (denseVertMk (.orig v))) =
      if v ∈ P_pts then 1 else 0 := fun v ↦ by
    rw [← Finset.sum_attach (probKptFinset G p w)]
    have hcongr : ∀ H ∈ (probKptFinset G p w).attach,
        (denseAuxGraph G p w).edgeIncCard (Fp H.1) (denseVertMk (.orig v)) =
        if v ∈ ({aOf H, bOf H} : Finset V) then 1 else 0 := fun H _ ↦ by
      have hs := hsel H
      simp only [Fp, H.2, ↓reduceDIte,
        (mkProbGadget_spec hp H.2 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1).2.2.2.1 v]
      change (if v = aOf H then 1 else 0) + (if v = bOf H then 1 else 0) = _
      have hne := hab_ne H
      by_cases h1 : v = aOf H <;> by_cases h2 : v = bOf H <;> simp_all
    rw [Finset.sum_congr rfl hcongr]; split_ifs with hvP
    · obtain ⟨H₀, hH₀⟩ := (hP_pts_iff v).mp hvP
      refine (Finset.sum_eq_single H₀ (fun H' _ hne ↦ ite_eq_right_iff.mpr fun hv' ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_attach _ H₀) hnot)).trans (by simp [hH₀])
      have hv₀ : v ∈ H₀.1.verts := hH₀.elim
        (fun h ↦ h ▸ EquipartiteSubgraph.mem_verts_of_mem (hsel H₀).1 (hsel H₀).2.2.2.1)
        (fun h ↦ h ▸ EquipartiteSubgraph.mem_verts_of_mem (hsel H₀).2.1 (hsel H₀).2.2.2.2.1)
      have hv₁ : v ∈ H'.1.verts := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        exact hv'.elim
          (fun h ↦ h ▸ EquipartiteSubgraph.mem_verts_of_mem (hsel H').1 (hsel H').2.2.2.1)
          (fun h ↦ h ▸ EquipartiteSubgraph.mem_verts_of_mem (hsel H').2.1 (hsel H').2.2.2.2.1)
      exact absurd (Finset.disjoint_left.mp
        (probKptFinset_pairwiseDisjoint H₀.2 H'.2 (Subtype.coe_ne_coe.mpr hne.symm)) hv₀ hv₁)
        False.elim
    · exact Finset.sum_eq_zero fun H _ ↦ ite_eq_right_iff.mpr fun hv ↦
        absurd (Finset.mem_biUnion.mpr ⟨H, Finset.mem_attach _ H, hv⟩) hvP
  have hFd_orig : ∀ v : V, (∑ A ∈ activeDenseSets G p w,
        (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.orig v))) =
      if v ∈ Centers then 2 else 0 := fun v ↦ by
    rw [← Finset.sum_attach (activeDenseSets G p w)]
    have hcongr : ∀ A ∈ (activeDenseSets G p w).attach,
        (denseAuxGraph G p w).edgeIncCard (Fd A.1) (denseVertMk (.orig v)) =
        if v = activeDenseCenter G p w A.1 A.2 then 2 else 0 := fun A _ ↦ by
      simp only [Fd, A.2, ↓reduceDIte]
      rw [(exists_denseGadget_doubleCenter A.2).choose_spec.2.2.2.1 v]
      by_cases hv : v = activeDenseCenter G p w A.1 A.2 <;> simp [hv]
    rw [Finset.sum_congr rfl hcongr]; split_ifs with hvC
    · obtain ⟨A₀, _, rfl⟩ := Finset.mem_image.mp hvC
      refine (Finset.sum_eq_single A₀ (fun A' _ hne ↦ ite_eq_right_iff.mpr fun hEq ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_attach _ A₀) hnot)).trans (by simp)
      exact absurd (Finset.disjoint_left.mp (dense_disjoint_of_ne hp hb
        (mem_activeDenseSets_iff.mp A₀.2).1 (mem_activeDenseSets_iff.mp A'.2).1
        (Subtype.coe_ne_coe.mpr hne.symm)) (denseCore_subset _ (activeDenseCenter_mem A₀.2))
        (hEq ▸ denseCore_subset _ (activeDenseCenter_mem A'.2))) False.elim
    · exact Finset.sum_eq_zero fun A _ ↦ ite_eq_right_iff.mpr fun hEq ↦
        absurd (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_attach _ A)) hvC
  have hnbr_cen_le : ∀ v : V, (G.neighborFinset v ∩ Centers).card ≤ 1 := fun v ↦
    Finset.card_le_one.mpr fun x hx y hy ↦ by
      obtain ⟨A₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
      obtain ⟨A₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
      have hvA₁ := (mem_denseCore_iff.mp (activeDenseCenter_mem A₁.2)).2.1 v
        ((G.mem_neighborFinset v _).mp (Finset.mem_inter.mp hx).1).symm
      have hvA₂ := (mem_denseCore_iff.mp (activeDenseCenter_mem A₂.2)).2.1 v
        ((G.mem_neighborFinset v _).mp (Finset.mem_inter.mp hy).1).symm
      have hAeq : A₁ = A₂ := Subtype.ext (by_contra fun hne ↦
        Finset.disjoint_left.mp (dense_disjoint_of_ne hp hb
          (mem_activeDenseSets_iff.mp A₁.2).1 (mem_activeDenseSets_iff.mp A₂.2).1 hne) hvA₁ hvA₂)
      subst hAeq; rfl
  let S_rem : Finset V :=
    Finset.univ.filter fun v : V ↦ v ∉ Centers ∧ v ∉ P_pts ∧ G.degree v = 2 * p - 1
  have hS_pos : ∀ v : {v // v ∈ S_rem}, (G.neighborFinset v.1 \ Centers).Nonempty := fun v ↦ by
    rw [← Finset.card_pos]
    have h1 := Finset.card_sdiff_add_card_inter (G.neighborFinset v.1) Centers
    rw [G.card_neighborFinset_eq_degree, (Finset.mem_filter.mp v.2).2.2.2] at h1
    have h2 := hnbr_cen_le v.1; omega
  let E₀ : Finset (Sym2 V) := S_rem.attach.image fun v ↦ s(v.1, (hS_pos v).choose)
  have hE₀_sub : E₀ ⊆ G.edgeFinset := Finset.image_subset_iff.mpr fun v _ ↦
    SimpleGraph.mem_edgeFinset.mpr
      ((G.mem_neighborFinset v.1 _).mp (Finset.mem_sdiff.mp (hS_pos v).choose_spec).1)
  have hE₀_cen : ∀ z ∈ Centers, SimpleGraph.edgeDegree E₀ z = 0 := fun z hzC ↦ by
    rw [SimpleGraph.edgeDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he hze; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    rcases Sym2.mem_iff.mp hze with rfl | rfl
    · exact (Finset.mem_filter.mp v.2).2.1 hzC
    · exact (Finset.mem_sdiff.mp (hS_pos v).choose_spec).2 hzC
  have hab_not_E₀ : ∀ H : {H // H ∈ probKptFinset G p w}, s(aOf H, bOf H) ∉ E₀ := fun H hmem ↦ by
    obtain ⟨v, _, hvEq⟩ := Finset.mem_image.mp hmem
    have hvin : v.1 ∈ s(aOf H, bOf H) := hvEq ▸ Sym2.mem_mk_left _ _
    exact (Finset.mem_filter.mp v.2).2.2.1 (Finset.mem_biUnion.mpr ⟨H, Finset.mem_attach _ H, by
      rcases Sym2.mem_iff.mp hvin with h | h <;> simp [h]⟩)
  have hFp_ok : ∀ H (hH : H ∈ probKptFinset G p w), Fp H ⊆ probGadgetAll H ∧
      (∀ (c) (hc : c ∈ H.classes),
        (denseAuxGraph G p w).edgeIncCard (Fp H) (denseVertMk (.probSub H hH c hc)) = 1) ∧
      (denseAuxGraph G p w).edgeIncCard (Fp H) (denseVertMk (.probGlob H hH)) = p - 2 :=
    fun H hH ↦ by
      simp only [Fp, hH, ↓reduceDIte]; have hs := hsel ⟨H, hH⟩
      have hsp := mkProbGadget_spec hp hH hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
      exact ⟨hsp.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
  have hFd_ok : ∀ A (hA : A ∈ activeDenseSets G p w), Fd A ⊆ denseGadgetAll A ∧
      (∀ (c) (hc : c ∈ denseNonCoreClasses G p A),
        (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.denseClassSub A hA c hc)) = 1) ∧
      (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.denseCenterSub A hA)) = 2 ∧
      (denseAuxGraph G p w).edgeIncCard (Fd A) (denseVertMk (.denseGlob A hA)) =
        (denseNonCoreClasses G p A).card := fun A hA ↦ by
    simp only [Fd, hA, ↓reduceDIte]; have hs := (exists_denseGadget_doubleCenter hA).choose_spec
    exact ⟨hs.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩
  refine ⟨combDenseEdges E₀ Fp Fd,
    combDenseEdges_isIntervalMatching hE₀_sub hFp_ok hFd_ok fun z ↦ ?_, ?_⟩
  · dsimp only; rw [hFp_orig z, hFd_orig z, origLower_def, origUpper_def]
    by_cases hzC : z ∈ Centers
    · have hzNotP : z ∉ P_pts := fun h ↦ Finset.disjoint_left.mp hP_disj_C h hzC
      obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hzC
      have hdeg := (mem_denseCore_iff.mp (activeDenseCenter_mem A.2)).2.2
      rw [hE₀_cen _ hzC]; simp only [hzNotP, hzC, ↓reduceIte, hdeg]; split_ifs <;> omega
    · simp only [hzC, ↓reduceIte, add_zero]; by_cases hzP : z ∈ P_pts
      · simp only [hzP, ↓reduceIte]; obtain ⟨H, hzH⟩ := (hP_pts_iff z).mp hzP
        have hzin : z ∈ s(aOf H, bOf H) := by rcases hzH with rfl | rfl <;> simp
        have hle := SimpleGraph.edgeDegree_edgeFinset G (v := z) ▸
          edgeDegree_mono (Finset.insert_subset (hab_edge H) hE₀_sub) z
        rw [edgeDegree_insert_of_notMem (hab_not_E₀ H) z] at hle
        simp only [hzin, ↓reduceIte] at hle; split_ifs <;> omega
      · simp only [hzP, ↓reduceIte, add_zero]
        refine ⟨?_, SimpleGraph.edgeDegree_edgeFinset G (v := z) ▸ edgeDegree_mono hE₀_sub z⟩
        split_ifs with hdeg
        · have hzS : z ∈ S_rem := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzC, hzP, by omega⟩
          exact edgeDegree_pos_iff.mpr ⟨s(z, (hS_pos ⟨z, hzS⟩).choose),
            Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨z, hzS⟩), Sym2.mem_mk_left _ _⟩
        · exact Nat.zero_le _
  · rw [combDenseEdges_card hE₀_sub (fun H hH ↦ (hFp_ok H hH).1) (fun A hA ↦ (hFd_ok A hA).1)]
    have hE₀_le : E₀.card ≤ Fintype.card V :=
      Finset.card_image_le.trans (by
        rw [Finset.card_attach]
        exact (Finset.card_le_card (Finset.subset_univ S_rem)).trans Finset.card_univ.le)
    have hFp_le : (∑ H ∈ probKptFinset G p w, (Fp H).card) ≤ Fintype.card V := by
      calc (∑ H ∈ probKptFinset G p w, (Fp H).card)
          = ∑ _ ∈ probKptFinset G p w, p := Finset.sum_congr rfl fun H hH ↦ by
              simp only [Fp, hH, ↓reduceDIte]; have hs := hsel ⟨H, hH⟩
              exact (mkProbGadget_spec hp hH hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1).2.1
        _ ≤ ∑ H ∈ probKptFinset G p w, H.verts.card :=
              Finset.sum_le_sum fun H _ ↦ by rw [H.card_verts]; omega
        _ = ((probKptFinset G p w).biUnion EquipartiteSubgraph.verts).card :=
              (Finset.card_biUnion probKptFinset_pairwiseDisjoint).symm
        _ ≤ Fintype.card V :=
              (Finset.card_le_card (Finset.subset_univ _)).trans Finset.card_univ.le
    have hpd_act : (activeDenseSets G p w : Set (Finset V)).PairwiseDisjoint id :=
      fun _ h₁ _ h₂ hne ↦ dense_disjoint_of_ne hp hb
        (mem_activeDenseSets_iff.mp h₁).1 (mem_activeDenseSets_iff.mp h₂).1 hne
    have hFd_le : (∑ A ∈ activeDenseSets G p w, (Fd A).card) ≤ Fintype.card V := by
      calc (∑ A ∈ activeDenseSets G p w, (Fd A).card)
          ≤ ∑ A ∈ activeDenseSets G p w, A.card := Finset.sum_le_sum fun A hA ↦ by
              have hAd := (mem_activeDenseSets_iff.mp hA).1
              simp only [Fd, hA, ↓reduceDIte]
              rw [(exists_denseGadget_doubleCenter hA).choose_spec.2.1, hAd.1]
              have := denseNonCoreClasses_card_add_half_core hp hb hAd
              have := (denseCore_even_and_four_le hp hb hAd).2; omega
        _ = ((activeDenseSets G p w).biUnion id).card := (Finset.card_biUnion hpd_act).symm
        _ ≤ Fintype.card V :=
              (Finset.card_le_card (Finset.subset_univ _)).trans Finset.card_univ.le
    omega

/-- In any `(2 * p - 2)`-bounded graph (`3 ≤ p`), `denseAuxGraph G p w` admits at least one
`(l, b)`-matching. -/
theorem denseAuxGraph_admits_intervalMatching {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {p : ℕ} (hp : 3 ≤ p)
    (hb : IsBoundedGraph G (2 * p - 2)) (w : Sym2 V → ℝ) :
    ∃ M' : Finset E(denseAuxGraph G p w),
      (denseAuxGraph G p w).IsIntervalMatching (denseLower G p w) (denseUpper G p w) M' :=
  let ⟨M', hM', _⟩ := dense_exists_linear_card_intervalMatching hp hb w; ⟨M', hM'⟩

end InitialIntervalMatching

end Papers.arxiv_2405_00429
