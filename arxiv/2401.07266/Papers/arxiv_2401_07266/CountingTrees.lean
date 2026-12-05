module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Papers.arxiv_2401_07266.CountingTreesMoments

/-!
# Moments, Variance `o(m^2)`, and Proposition 1.4 (`counting trees`)

Shared-vertex and diagonal double-cherry pair bounds, first and second moments, variance `o(m^2)`,
Chebyshev's inequality, and **Proposition 1.4** (`main2.tex`, lines 172–173 and 571–593) of
Byrne, Desai, and Tait (`arXiv:2401.07266`).

## Main declarations

- `Papers.«arxiv-2401.07266».ncard_isTree_doubleCherryEdge_share_le`: `|A_{ij} ∩ A_{ik}|` bound.
- `Papers.«arxiv-2401.07266».ncard_attachmentPairs_diag_le`: diagonal attachment-pair bound.
- `Papers.«arxiv-2401.07266».labeledTrees`, `Papers.«arxiv-2401.07266».card_labeledTrees`.
- `Papers.«arxiv-2401.07266».doubleCherryAttachmentMean`,
  `Papers.«arxiv-2401.07266».doubleCherryAttachmentSecondMoment`,
  `Papers.«arxiv-2401.07266».doubleCherryAttachmentVariance`.
- `Papers.«arxiv-2401.07266».tendsto_doubleCherryAttachmentMean_div`,
  `Papers.«arxiv-2401.07266».tendsto_doubleCherryAttachmentVariance_div`.
- `Papers.«arxiv-2401.07266».tendsto_proportion_doubleCherryEdgeCount_eq_zero`: `ℙ[X = 0] → 0`.
- `Papers.«arxiv-2401.07266».tendsto_proportion_trees_spex_completeBipartite`: Proposition 1.4.

## Source correspondence & errata

`main2.tex`, Proposition 1.4 (lines 172–173) and Section 2.6
(lines 571–593). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2401_07266

open Filter Finset SimpleGraph Topology

/-! ### 1. Shared-Vertex and Diagonal Attachment-Pair Bounds (`main2.tex` lines 579–582) -/

private lemma finite_simpleGraph (V : Type*) [Finite V] : Finite (SimpleGraph V) :=
  Finite.of_injective (fun G : SimpleGraph V ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h

private lemma ncard_swap_eq {α β : Type*} (P : α → β → Prop) :
    {ab : α × β | P ab.1 ab.2}.ncard = {ba : β × α | P ba.2 ba.1}.ncard := by
  simp only [← Nat.card_coe_set_eq]
  exact Nat.card_congr ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨(b, a), h⟩, fun ⟨⟨b, a⟩, h⟩ ↦ ⟨(a, b), h⟩,
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩

private lemma mul_choose_pow_le {m r : ℕ} : (m * m.choose 2) ^ r ≤ m ^ (3 * r) := by
  have hc : m.choose 2 ≤ m ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left m (Nat.sub_le m 1))
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((Nat.mul_le_mul_left m hc).trans (by ring_nf; exact le_rfl)) r

private lemma injOn_share_left {m : ℕ} {a b c : Fin m}
    {E : Set (SimpleGraph (Fin m) ×
      ((Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) ×
       (Fin m × Finset (Fin m) × Fin m × Finset (Fin m))))}
    (hE : ∀ z ∈ E, IsDoubleCherryAttachment z.1 a b z.2.1 ∧
      IsDoubleCherryAttachment z.1 a c z.2.2 ∧ z.2.1.1 = z.2.2.1) :
    Set.InjOn (fun z ↦ (z.1, [(z.2.1.1, z.2.1.2.1),
      (z.2.1.2.2.1, z.2.1.2.2.2), (z.2.2.2.2.1, z.2.2.2.2.2)])) E := by
  rintro ⟨_, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ h1 ⟨_, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ h2 hEq
  obtain ⟨rfl, hf⟩ := Prod.mk.inj hEq
  obtain ⟨hp1, hp2, hu⟩ := hE _ h1; obtain ⟨hp1', hp2', hu'⟩ := hE _ h2
  dsimp only at hu hu' hf
  have hL := ((cherry_eq_or_disjoint (attachment_cherries hp1).2.2.1.1
    (attachment_cherries hp1).2.2.1.2 (attachment_cherries hp2).2.2.1.1
    (attachment_cherries hp2).2.2.1.2).1 hu).2
  have hL' := ((cherry_eq_or_disjoint (attachment_cherries hp1').2.2.1.1
    (attachment_cherries hp1').2.2.1.2 (attachment_cherries hp2').2.2.1.1
    (attachment_cherries hp2').2.2.1.2).1 hu').2
  dsimp only at hL hL'
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hf
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩ := hf
  subst hu hu' hL hL'; rfl

/-- **Shared-vertex attachment-pair bound (`main2.tex` line 579)**: for `16 ≤ m` and pairwise
distinct `i, j, k : Fin m`, the number of triples `(T, p₁, p₂)` where `T` is a labeled tree on
`Fin m` with attachments `p₁` on `(i, j)` and `p₂` on `(i, k)` is at most
`m ^ 9 * (3 * m ^ (m - 13)) + m ^ 12 * (3 * m ^ (m - 16))`. -/
theorem ncard_attachmentPairs_share_le {m : ℕ} (hm : 16 ≤ m) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    {Tp : SimpleGraph (Fin m) ×
        ((Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) ×
         (Fin m × Finset (Fin m) × Fin m × Finset (Fin m))) |
      Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 i j Tp.2.1 ∧
        IsDoubleCherryAttachment Tp.1 i k Tp.2.2}.ncard ≤
      m ^ 9 * (3 * m ^ (m - 13)) + m ^ 12 * (3 * m ^ (m - 16)) := by
  let _ := finite_simpleGraph (Fin m)
  let K : Set (Fin m) := {i, j, k}
  let P := (Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) ×
    (Fin m × Finset (Fin m) × Fin m × Finset (Fin m))
  let Base := {Tp : SimpleGraph (Fin m) × P |
    Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 i j Tp.2.1 ∧
      IsDoubleCherryAttachment Tp.1 i k Tp.2.2}
  let E_eq := {Tp ∈ Base | Tp.2.1.1 = Tp.2.2.1}
  let E_ne := {Tp ∈ Base | Tp.2.1.1 ≠ Tp.2.2.1}
  have hunion : Base ⊆ E_eq ∪ E_ne := fun Tp hB ↦
    (em (Tp.2.1.1 = Tp.2.2.1)).imp (fun h ↦ ⟨hB, h⟩) (fun h ↦ ⟨hB, h⟩)
  have h1_le : E_eq.ncard ≤ m ^ 9 * (3 * m ^ (m - 13)) := by
    have hfam := ncard_cherryList_le (K := K) (a := i) (b := j) (c := i) (d := k)
      (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K]) [i, j, k] (by simp [K])
      (E := E_eq) Prod.fst
      (fun z : SimpleGraph (Fin m) × P ↦
        [(z.2.1.1, z.2.1.2.1), (z.2.1.2.2.1, z.2.1.2.2.2), (z.2.2.2.2.1, z.2.2.2.2.2)])
      (3 * m ^ (m - 13))
      (injOn_share_left fun _ h ↦ ⟨h.1.2.1, h.1.2.2, h.2⟩)
      (fun ⟨T, _, _⟩ ⟨⟨hT, hp1, hp2⟩, _⟩ ↦ by
        obtain ⟨hadj1, hA1, hc1, hc2⟩ := attachment_cherries hp1
        obtain ⟨hadj2, hA2, _, hc4⟩ := attachment_cherries hp2
        refine ⟨hT, hadj1, hadj2, fun v hv ↦ ?_, .cons hc1 (.cons hc2 (.cons hc4 .nil)), ?_⟩
        · rcases hv with rfl | rfl | rfl
          exacts [⟨j, hA1⟩, ⟨i, hA1.symm⟩, ⟨i, hA2.symm⟩]
        · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
          exact ⟨⟨cherry_center_ne hc1 hc2 (Or.inl hij), cherry_center_ne hc1 hc4 (Or.inl hik)⟩,
            cherry_center_ne hc2 hc4 (Or.inl hjk)⟩)
      (fun cs hval hlen ↦ by
        have hcard : Nat.card {z : Fin m // z ∉ cherryVerts cs} = m - 9 := by
          rw [natCard_compl_cherryVerts hval, Nat.card_fin, hlen]; rfl
        dsimp only
        rw [ncard_setOf_isTree_adj_adj_share (by rw [hcard]; omega)
          (fun h ↦ hij (congrArg Subtype.val h)) (fun h ↦ hik (congrArg Subtype.val h))
          (fun h ↦ hjk (congrArg Subtype.val h)), hcard]
        exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.sub_le m 9) _))
    exact hfam.trans (Nat.mul_le_mul_right _ (mul_choose_pow_le (r := 3)))
  have h2_le : E_ne.ncard ≤ m ^ 12 * (3 * m ^ (m - 16)) := by
    have hfam := ncard_cherryList_le (K := K) (a := i) (b := j) (c := i) (d := k)
      (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K]) [i, j, i, k] (by simp [K])
      (E := E_ne) Prod.fst
      (fun z : SimpleGraph (Fin m) × P ↦ [(z.2.1.1, z.2.1.2.1), (z.2.1.2.2.1, z.2.1.2.2.2),
        (z.2.2.1, z.2.2.2.1), (z.2.2.2.2.1, z.2.2.2.2.2)])
      (3 * m ^ (m - 16))
      (fun ⟨_, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ _ ⟨_, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ _ h ↦ by cases h; rfl)
      (fun ⟨T, _, _⟩ ⟨⟨hT, hp1, hp2⟩, hu_ne⟩ ↦ by
        obtain ⟨hadj1, hA1, hc1, hc2⟩ := attachment_cherries hp1
        obtain ⟨hadj2, hA2, hc3, hc4⟩ := attachment_cherries hp2
        refine ⟨hT, hadj1, hadj2, fun v hv ↦ ?_,
          .cons hc1 (.cons hc2 (.cons hc3 (.cons hc4 .nil))), ?_⟩
        · rcases hv with rfl | rfl | rfl
          exacts [⟨j, hA1⟩, ⟨i, hA1.symm⟩, ⟨i, hA2.symm⟩]
        · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
          exact ⟨⟨cherry_center_ne hc1 hc2 (Or.inl hij), hu_ne,
              cherry_center_ne hc1 hc4 (Or.inl hik)⟩,
            ⟨cherry_center_ne hc2 hc3 (Or.inl hij.symm), cherry_center_ne hc2 hc4 (Or.inl hjk)⟩,
            cherry_center_ne hc3 hc4 (Or.inl hik)⟩)
      (fun cs hval hlen ↦ by
        have hcard : Nat.card {z : Fin m // z ∉ cherryVerts cs} = m - 12 := by
          rw [natCard_compl_cherryVerts hval, Nat.card_fin, hlen]; rfl
        dsimp only
        rw [ncard_setOf_isTree_adj_adj_share (by rw [hcard]; omega)
          (fun h ↦ hij (congrArg Subtype.val h)) (fun h ↦ hik (congrArg Subtype.val h))
          (fun h ↦ hjk (congrArg Subtype.val h)), hcard]
        exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.sub_le m 12) _))
    exact hfam.trans (Nat.mul_le_mul_right _ (mul_choose_pow_le (r := 4)))
  exact (Set.ncard_le_ncard hunion (Set.toFinite _)).trans
    ((Set.ncard_union_le E_eq E_ne).trans (Nat.add_le_add h1_le h2_le))

/-- **Upper bound on `|A_{ij} ∩ A_{ik}|` (`main2.tex` line 579)**. -/
theorem ncard_isTree_doubleCherryEdge_share_le {m : ℕ} (hm : 16 ≤ m) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    {T : SimpleGraph (Fin m) | T.IsTree ∧ DoubleCherryEdge T i j ∧ DoubleCherryEdge T i k}.ncard ≤
      m ^ 9 * (3 * m ^ (m - 13)) + m ^ 12 * (3 * m ^ (m - 16)) := by
  let _ := finite_simpleGraph (Fin m)
  let P := (Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) ×
    (Fin m × Finset (Fin m) × Fin m × Finset (Fin m))
  refine (le_trans ?_ (Set.ncard_image_le (s := {Tp : SimpleGraph (Fin m) × P |
    Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 i j Tp.2.1 ∧
      IsDoubleCherryAttachment Tp.1 i k Tp.2.2}) (f := Prod.fst) (Set.toFinite _))).trans
    (ncard_attachmentPairs_share_le hm hij hik hjk)
  refine Set.ncard_le_ncard (fun T ⟨hT, hA1, hA2⟩ ↦ ?_) (Set.toFinite _)
  obtain ⟨p₁, hp₁⟩ := (doubleCherryEdge_iff_exists_attachment T i j).mp hA1
  obtain ⟨p₂, hp₂⟩ := (doubleCherryEdge_iff_exists_attachment T i k).mp hA2
  exact ⟨(T, p₁, p₂), ⟨hT, hp₁, hp₂⟩, rfl⟩

/-- **Diagonal attachment-pair bound**: for `15 ≤ m` and `i ≠ j : Fin m`, the number of triples
`(T, p₁, p₂)` where `T` is a labeled tree on `Fin m` with attachments `p₁, p₂` on `(i, j)` is at
most `8 * m ^ (m - 3)`. -/
theorem ncard_attachmentPairs_diag_le {m : ℕ} (hm : 15 ≤ m) {i j : Fin m} (hij : i ≠ j) :
    {Tp : SimpleGraph (Fin m) ×
        ((Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) ×
         (Fin m × Finset (Fin m) × Fin m × Finset (Fin m))) |
      Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 i j Tp.2.1 ∧
        IsDoubleCherryAttachment Tp.1 i j Tp.2.2}.ncard ≤
      8 * m ^ (m - 3) := by
  let _ := finite_simpleGraph (Fin m)
  let P := (Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) ×
    (Fin m × Finset (Fin m) × Fin m × Finset (Fin m))
  have hpow_diag : ∀ {r : ℕ}, 3 * r + 3 ≤ m →
      (m * m.choose 2) ^ r * (2 * m ^ (m - 3 * r - 3)) ≤ 2 * m ^ (m - 3) := fun {r} hr ↦
    calc (m * m.choose 2) ^ r * (2 * m ^ (m - 3 * r - 3))
        ≤ m ^ (3 * r) * (2 * m ^ (m - 3 * r - 3)) := Nat.mul_le_mul_right _ mul_choose_pow_le
      _ = 2 * (m ^ (3 * r) * m ^ (m - 3 * r - 3)) := by ring
      _ = 2 * m ^ (m - 3) := by rw [← pow_add, show 3 * r + (m - 3 * r - 3) = m - 3 by omega]
  have hfib_single : ∀ {a b : Fin m} (hab : a ≠ b) {r : ℕ} (_ : 3 * r + 3 ≤ m)
      (cs : List (Fin m × Fin m × Fin m × Fin m))
      (hval : ValidCherryList ({a, b} : Set (Fin m)) cs), cs.length = r →
      let hdisj := disjoint_core_cherryVerts hval
      {T' : SimpleGraph {z : Fin m // z ∉ cherryVerts cs} | T'.IsTree ∧
        T'.Adj ⟨a, Set.disjoint_left.mp hdisj (by simp)⟩
               ⟨b, Set.disjoint_left.mp hdisj (by simp)⟩ ∧
        T'.Adj ⟨a, Set.disjoint_left.mp hdisj (by simp)⟩
               ⟨b, Set.disjoint_left.mp hdisj (by simp)⟩}.ncard ≤
        2 * m ^ (m - 3 * r - 3) := fun {a b} hab {r} hrm cs hval hlen ↦ by
    have hcard : Nat.card {z : Fin m // z ∉ cherryVerts cs} = m - 3 * r := by
      rw [natCard_compl_cherryVerts hval, Nat.card_fin, hlen]
    have ha0 : a ∉ cherryVerts cs := Set.disjoint_left.mp (disjoint_core_cherryVerts hval) (by simp)
    have hb0 : b ∉ cherryVerts cs := Set.disjoint_left.mp (disjoint_core_cherryVerts hval) (by simp)
    simp_rw [show ∀ G : SimpleGraph {z : Fin m // z ∉ cherryVerts cs},
      (G.IsTree ∧ G.Adj ⟨a, ha0⟩ ⟨b, hb0⟩ ∧ G.Adj ⟨a, ha0⟩ ⟨b, hb0⟩) ↔
        (G.IsTree ∧ G.Adj ⟨a, ha0⟩ ⟨b, hb0⟩) from fun _ ↦ by tauto]
    rw [ncard_setOf_isTree_adj (by omega) (fun h ↦ hab (congrArg Subtype.val h)), hcard]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.sub_le m (3 * r)) _)
  have h01_gen : ∀ {a b : Fin m}, a ≠ b →
      {Tp : SimpleGraph (Fin m) × P |
        (Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 a b Tp.2.1 ∧
          IsDoubleCherryAttachment Tp.1 a b Tp.2.2) ∧
        Tp.2.1.1 = Tp.2.2.1 ∧ Tp.2.1.2.2.1 ≠ Tp.2.2.2.2.1}.ncard ≤ 2 * m ^ (m - 3) :=
    fun {a b} hab ↦ (ncard_cherryList_le (K := {a, b}) (a := a) (b := b) (c := a) (d := b)
      (by simp) (by simp) (by simp) (by simp) [a, b, b] (by simp)
      (E := {Tp : SimpleGraph (Fin m) × P |
        (Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 a b Tp.2.1 ∧
          IsDoubleCherryAttachment Tp.1 a b Tp.2.2) ∧
        Tp.2.1.1 = Tp.2.2.1 ∧ Tp.2.1.2.2.1 ≠ Tp.2.2.2.2.1})
      Prod.fst
      (fun z : SimpleGraph (Fin m) × P ↦
        [(z.2.1.1, z.2.1.2.1), (z.2.1.2.2.1, z.2.1.2.2.2), (z.2.2.2.2.1, z.2.2.2.2.2)])
      (2 * m ^ (m - 3 * 3 - 3))
      (injOn_share_left fun _ h ↦ ⟨h.1.2.1, h.1.2.2, h.2.1⟩)
      (fun ⟨T, _, _⟩ ⟨⟨hT, hp1, hp2⟩, _, hv_ne⟩ ↦ by
        obtain ⟨hadj1, hA, hc1, hc2⟩ := attachment_cherries hp1
        obtain ⟨_, _, _, hc4⟩ := attachment_cherries hp2
        refine ⟨hT, hadj1, hadj1, fun v hv ↦ hv.elim (fun h ↦ ⟨b, h ▸ hA⟩)
          (fun h ↦ ⟨a, Set.mem_singleton_iff.mp h ▸ hA.symm⟩),
          .cons hc1 (.cons hc2 (.cons hc4 .nil)), ?_⟩
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
        exact ⟨⟨cherry_center_ne hc1 hc2 (Or.inl hab), cherry_center_ne hc1 hc4 (Or.inl hab)⟩,
          hv_ne⟩)
      (hfib_single hab (by simp; omega))).trans (hpow_diag (r := 3) (by simp; omega))
  let Base := {Tp : SimpleGraph (Fin m) × P |
    Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 i j Tp.2.1 ∧
      IsDoubleCherryAttachment Tp.1 i j Tp.2.2}
  let E00 := {Tp ∈ Base | Tp.2.1.1 = Tp.2.2.1 ∧ Tp.2.1.2.2.1 = Tp.2.2.2.2.1}
  let E01 := {Tp ∈ Base | Tp.2.1.1 = Tp.2.2.1 ∧ Tp.2.1.2.2.1 ≠ Tp.2.2.2.2.1}
  let E10 := {Tp ∈ Base | Tp.2.1.1 ≠ Tp.2.2.1 ∧ Tp.2.1.2.2.1 = Tp.2.2.2.2.1}
  let E11 := {Tp ∈ Base | Tp.2.1.1 ≠ Tp.2.2.1 ∧ Tp.2.1.2.2.1 ≠ Tp.2.2.2.2.1}
  have hcov : Base ⊆ (E00 ∪ E01) ∪ (E10 ∪ E11) := fun Tp hB ↦ by
    by_cases hu : Tp.2.1.1 = Tp.2.2.1 <;> by_cases hv : Tp.2.1.2.2.1 = Tp.2.2.2.2.1 <;>
      simp [E00, E01, E10, E11, hB, hu, hv]
  have h00 : E00.ncard ≤ 2 * m ^ (m - 3) :=
    (ncard_cherryList_le (K := {i, j}) (a := i) (b := j) (c := i) (d := j)
      (by simp) (by simp) (by simp) (by simp) [i, j] (by simp) (E := E00) Prod.fst
      (fun z : SimpleGraph (Fin m) × P ↦ [(z.2.1.1, z.2.1.2.1), (z.2.1.2.2.1, z.2.1.2.2.2)])
      (2 * m ^ (m - 3 * 2 - 3))
      (fun ⟨_, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ ⟨⟨_, hp1, hp2⟩, hu, hv⟩
          ⟨_, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ ⟨⟨_, hp1', hp2'⟩, hu', hv'⟩ hEq ↦ by
        obtain ⟨rfl, hf⟩ := Prod.mk.inj hEq; dsimp only at hu hv hu' hv' hf
        obtain ⟨_, _, hc1, hc2⟩ := attachment_cherries hp1
        obtain ⟨_, _, hc3, hc4⟩ := attachment_cherries hp2
        obtain ⟨_, _, hc1', hc2'⟩ := attachment_cherries hp1'
        obtain ⟨_, _, hc3', hc4'⟩ := attachment_cherries hp2'
        have hL1 := ((cherry_eq_or_disjoint hc1.1 hc1.2 hc3.1 hc3.2).1 hu).2
        have hL2 := ((cherry_eq_or_disjoint hc2.1 hc2.2 hc4.1 hc4.2).1 hv).2
        have hL1' := ((cherry_eq_or_disjoint hc1'.1 hc1'.2 hc3'.1 hc3'.2).1 hu').2
        have hL2' := ((cherry_eq_or_disjoint hc2'.1 hc2'.2 hc4'.1 hc4'.2).1 hv').2
        dsimp only at hL1 hL2 hL1' hL2'
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hf
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hf
        subst hu hv hu' hv' hL1 hL2 hL1' hL2'; rfl)
      (fun ⟨T, _, _⟩ ⟨⟨hT, hp1, _⟩, _⟩ ↦ by
        obtain ⟨hadj1, hA, hc1, hc2⟩ := attachment_cherries hp1
        refine ⟨hT, hadj1, hadj1, fun v hv ↦ hv.elim (fun h ↦ ⟨j, h ▸ hA⟩)
          (fun h ↦ ⟨i, Set.mem_singleton_iff.mp h ▸ hA.symm⟩), .cons hc1 (.cons hc2 .nil), ?_⟩
        simp only [List.pairwise_cons, List.mem_singleton, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, forall_eq]
        exact cherry_center_ne hc1 hc2 (Or.inl hij))
      (hfib_single hij (by simp; omega))).trans (hpow_diag (r := 2) (by simp; omega))
  have h10 : E10.ncard ≤ 2 * m ^ (m - 3) := by
    let sw (p : Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) :=
      (p.2.2.1, p.2.2.2, p.1, p.2.1)
    have hinj : Set.InjOn (fun x : SimpleGraph (Fin m) × P ↦ (x.1, sw x.2.1, sw x.2.2)) E10 :=
      fun ⟨_, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ _ ⟨_, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ _ h ↦ by cases h; rfl
    rw [← hinj.ncard_image]
    refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (h01_gen hij.symm)
    rintro _ ⟨⟨T, p₁, p₂⟩, ⟨⟨hT, hp1, hp2⟩, hu, hv⟩, rfl⟩
    exact ⟨⟨hT, isDoubleCherryAttachment_swap hp1, isDoubleCherryAttachment_swap hp2⟩, hv, hu⟩
  have h11 : E11.ncard ≤ 2 * m ^ (m - 3) :=
    (ncard_cherryList_le (K := {i, j}) (a := i) (b := j) (c := i) (d := j)
      (by simp) (by simp) (by simp) (by simp) [i, j, i, j] (by simp) (E := E11) Prod.fst
      (fun z : SimpleGraph (Fin m) × P ↦ [(z.2.1.1, z.2.1.2.1), (z.2.1.2.2.1, z.2.1.2.2.2),
        (z.2.2.1, z.2.2.2.1), (z.2.2.2.2.1, z.2.2.2.2.2)])
      (2 * m ^ (m - 3 * 4 - 3))
      (fun ⟨_, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ _ ⟨_, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ _ h ↦ by cases h; rfl)
      (fun ⟨T, _, _⟩ ⟨⟨hT, hp1, hp2⟩, hu_ne, hv_ne⟩ ↦ by
        obtain ⟨hadj1, hA, hc1, hc2⟩ := attachment_cherries hp1
        obtain ⟨_, _, hc3, hc4⟩ := attachment_cherries hp2
        refine ⟨hT, hadj1, hadj1, fun v hv ↦ hv.elim (fun h ↦ ⟨j, h ▸ hA⟩)
          (fun h ↦ ⟨i, Set.mem_singleton_iff.mp h ▸ hA.symm⟩),
          .cons hc1 (.cons hc2 (.cons hc3 (.cons hc4 .nil))), ?_⟩
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
        exact ⟨⟨cherry_center_ne hc1 hc2 (Or.inl hij), hu_ne,
            cherry_center_ne hc1 hc4 (Or.inl hij)⟩,
          ⟨cherry_center_ne hc2 hc3 (Or.inl hij.symm), hv_ne⟩,
          cherry_center_ne hc3 hc4 (Or.inl hij)⟩)
      (hfib_single hij (by simp; omega))).trans (hpow_diag (r := 4) (by simp; omega))
  have h01 : E01.ncard ≤ 2 * m ^ (m - 3) := h01_gen hij
  calc Base.ncard ≤ ((E00 ∪ E01) ∪ (E10 ∪ E11)).ncard := Set.ncard_le_ncard hcov (Set.toFinite _)
    _ ≤ (E00 ∪ E01).ncard + (E10 ∪ E11).ncard := Set.ncard_union_le _ _
    _ ≤ (E00.ncard + E01.ncard) + (E10.ncard + E11.ncard) :=
      Nat.add_le_add (Set.ncard_union_le _ _) (Set.ncard_union_le _ _)
    _ ≤ 8 * m ^ (m - 3) := by omega

/-! ### 2. Asymptotics, Variance `o(m^2)`, Chebyshev, and Proposition 1.4 (`main2.tex` 572–593) -/

private def ltPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

private lemma ltPairs_pair_inj {m : ℕ} {p₁ p₂ : Fin m × Fin m}
    (h1 : p₁.1 < p₁.2) (h2 : p₂.1 < p₂.2)
    (hEq : ({p₁.1, p₁.2} : Finset (Fin m)) = {p₂.1, p₂.2}) : p₁ = p₂ := by
  have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := hEq ▸ by simp
  have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := hEq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  rcases hm1 with e1 | e1 <;> rcases hm2 with e2 | e2
  exacts [(h1.ne (e1.trans e2.symm)).elim, Prod.ext e1 e2,
    (lt_asymm h1 (e1 ▸ e2 ▸ h2)).elim, (h1.ne (e1.trans e2.symm)).elim]

private lemma card_ltPairs (m : ℕ) : (ltPairs m).card = m.choose 2 := by
  rw [show m.choose 2 = ((Finset.univ : Finset (Fin m)).powersetCard 2).card by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin m)))
    (fun p hp ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩)
    (fun _ hp₁ _ hp₂ hEq ↦
      ltPairs_pair_inj (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 hEq)
    (fun L hL ↦ ?_)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hL).2
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩

private lemma card_disjoint_ltPairs_le (m : ℕ) :
    ((ltPairs m ×ˢ ltPairs m).filter fun pq ↦
      Disjoint ({pq.1.1, pq.1.2} : Finset (Fin m)) {pq.2.1, pq.2.2}).card ≤
      m.choose 2 * (m - 2).choose 2 := by
  have hsub : ((ltPairs m ×ˢ ltPairs m).filter fun pq ↦
      Disjoint ({pq.1.1, pq.1.2} : Finset (Fin m)) {pq.2.1, pq.2.2}) ⊆
    (ltPairs m).biUnion fun p ↦
      ((ltPairs m).filter fun q ↦ Disjoint ({p.1, p.2} : Finset (Fin m)) {q.1, q.2}).image
        (fun q ↦ (p, q)) := fun ⟨p, q⟩ hpq ↦ by
    obtain ⟨hmem, hdisj⟩ := Finset.mem_filter.mp hpq
    exact Finset.mem_biUnion.mpr ⟨p, (Finset.mem_product.mp hmem).1,
      Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem).2, hdisj⟩, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hinner : ∀ p ∈ ltPairs m,
      (((ltPairs m).filter fun q ↦ Disjoint ({p.1, p.2} : Finset (Fin m)) {q.1, q.2}).image
        (fun q ↦ (p, q))).card ≤ (m - 2).choose 2 := fun p hp ↦ by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      ← show ((Finset.univ \ {p.1, p.2} : Finset (Fin m)).powersetCard 2).card = (m - 2).choose 2 by
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, Finset.card_pair (Finset.mem_filter.mp hp).2.ne]]
    exact Finset.card_le_card_of_injOn (fun q ↦ ({q.1, q.2} : Finset (Fin m)))
      (fun q hq ↦ Finset.mem_powersetCard.mpr ⟨fun z hz ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
          fun hzp ↦ Finset.disjoint_left.mp (Finset.mem_filter.mp hq).2 hzp hz⟩,
        Finset.card_pair (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.ne⟩)
      (fun _ hq₁ _ hq₂ hEq ↦ ltPairs_pair_inj
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2 hEq)
  calc ∑ p ∈ ltPairs m, _ ≤ ∑ _p ∈ ltPairs m, (m - 2).choose 2 := Finset.sum_le_sum hinner
    _ = m.choose 2 * (m - 2).choose 2 := by rw [Finset.sum_const, card_ltPairs, smul_eq_mul]

private lemma card_overlap_ltPairs_le (m : ℕ) :
    ((ltPairs m ×ˢ ltPairs m).filter fun pq ↦
      pq.1 ≠ pq.2 ∧ ¬ Disjoint ({pq.1.1, pq.1.2} : Finset (Fin m)) {pq.2.1, pq.2.2}).card ≤
      4 * m ^ 3 := by
  let S := (ltPairs m ×ˢ ltPairs m).filter fun pq ↦
    pq.1 ≠ pq.2 ∧ ¬ Disjoint ({pq.1.1, pq.1.2} : Finset (Fin m)) {pq.2.1, pq.2.2}
  let A1 := S.filter fun pq ↦ pq.1.1 = pq.2.1; let A2 := S.filter fun pq ↦ pq.1.1 = pq.2.2
  let A3 := S.filter fun pq ↦ pq.1.2 = pq.2.1; let A4 := S.filter fun pq ↦ pq.1.2 = pq.2.2
  have hcov : S ⊆ (A1 ∪ A2) ∪ (A3 ∪ A4) := fun pq hpq ↦ by
    obtain ⟨_, hz1, hz2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hpq).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    simp only [Finset.mem_union, Finset.mem_filter, A1, A2, A3, A4]
    rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;>
      first | exact Or.inl (Or.inl ⟨hpq, h⟩) | exact Or.inl (Or.inr ⟨hpq, h⟩) |
        exact Or.inr (Or.inl ⟨hpq, h⟩) | exact Or.inr (Or.inr ⟨hpq, h⟩)
  have hfin : ∀ (p : (Fin m × Fin m) × (Fin m × Fin m) → Prop) [DecidablePred p]
      (f : (Fin m × Fin m) × (Fin m × Fin m) → Fin m × Fin m × Fin m),
      (∀ a b, p a → p b → f a = f b → a = b) → (S.filter p).card ≤ m ^ 3 :=
    fun _ _ f hinj ↦ (Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _)
      fun a ha b hb ↦ hinj a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2).trans
      (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
          ring_nf; rfl)
  have h1 : A1.card ≤ m ^ 3 := hfin _ (fun pq ↦ (pq.1.1, pq.1.2, pq.2.2)) fun
      ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ e1 e2 h ↦ by
    dsimp only at e1 e2 h; subst e1 e2; cases h; rfl
  have h2 : A2.card ≤ m ^ 3 := hfin _ (fun pq ↦ (pq.1.1, pq.1.2, pq.2.1)) fun
      ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ e1 e2 h ↦ by
    dsimp only at e1 e2 h; subst e1 e2; cases h; rfl
  have h3 : A3.card ≤ m ^ 3 := hfin _ (fun pq ↦ (pq.1.2, pq.1.1, pq.2.2)) fun
      ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ e1 e2 h ↦ by
    dsimp only at e1 e2 h; subst e1 e2; cases h; rfl
  have h4 : A4.card ≤ m ^ 3 := hfin _ (fun pq ↦ (pq.1.2, pq.1.1, pq.2.1)) fun
      ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ e1 e2 h ↦ by
    dsimp only at e1 e2 h; subst e1 e2; cases h; rfl
  calc S.card ≤ ((A1 ∪ A2) ∪ (A3 ∪ A4)).card := Finset.card_le_card hcov
    _ ≤ (A1 ∪ A2).card + (A3 ∪ A4).card := Finset.card_union_le _ _
    _ ≤ (A1.card + A2.card) + (A3.card + A4.card) :=
      Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
    _ ≤ 4 * m ^ 3 := by omega

private lemma ncard_overlap_fiber_le {m : ℕ} (hm : 16 ≤ m)
    {pq : (Fin m × Fin m) × (Fin m × Fin m)}
    (hpq : pq ∈ (ltPairs m ×ˢ ltPairs m).filter fun pq ↦
      pq.1 ≠ pq.2 ∧ ¬ Disjoint ({pq.1.1, pq.1.2} : Finset (Fin m)) {pq.2.1, pq.2.2}) :
    {Tp : SimpleGraph (Fin m) ×
        ((Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) ×
         (Fin m × Finset (Fin m) × Fin m × Finset (Fin m))) |
      Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 pq.1.1 pq.1.2 Tp.2.1 ∧
        IsDoubleCherryAttachment Tp.1 pq.2.1 pq.2.2 Tp.2.2}.ncard ≤
      6 * m ^ (m - 4) := by
  let _ := finite_simpleGraph (Fin m)
  let P := (Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) ×
    (Fin m × Finset (Fin m) × Fin m × Finset (Fin m))
  obtain ⟨hprod, hne_pq, hnd⟩ := Finset.mem_filter.mp hpq
  have hp_lt := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
  have hq_lt := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).2
  have h6 : m ^ 9 * (3 * m ^ (m - 13)) + m ^ 12 * (3 * m ^ (m - 16)) = 6 * m ^ (m - 4) := by
    rw [show m ^ 9 * (3 * m ^ (m - 13)) = 3 * (m ^ 9 * m ^ (m - 13)) by ring,
      show m ^ 12 * (3 * m ^ (m - 16)) = 3 * (m ^ 12 * m ^ (m - 16)) by ring,
      ← pow_add, ← pow_add, show 9 + (m - 13) = m - 4 by omega,
      show 12 + (m - 16) = m - 4 by omega]; ring
  have hsh : ∀ {a b c : Fin m}, a ≠ b → a ≠ c → b ≠ c →
      {Tp : SimpleGraph (Fin m) × P |
        Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 a b Tp.2.1 ∧
          IsDoubleCherryAttachment Tp.1 a c Tp.2.2}.ncard ≤ 6 * m ^ (m - 4) :=
    fun hab hac hbc ↦ h6 ▸ ncard_attachmentPairs_share_le hm hab hac hbc
  let sw (p : Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) := (p.2.2.1, p.2.2.2, p.1, p.2.1)
  have hcomm_l : ∀ a b c d : Fin m,
      {Tp : SimpleGraph (Fin m) × P | Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 a b Tp.2.1 ∧
        IsDoubleCherryAttachment Tp.1 c d Tp.2.2}.ncard ≤
      {Tp : SimpleGraph (Fin m) × P | Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 b a Tp.2.1 ∧
        IsDoubleCherryAttachment Tp.1 c d Tp.2.2}.ncard := fun a b c d ↦ by
    rw [← Set.InjOn.ncard_image (f := fun x : SimpleGraph (Fin m) × P ↦ (x.1, sw x.2.1, x.2.2))
      (fun ⟨_, ⟨_, _, _, _⟩, _⟩ _ ⟨_, ⟨_, _, _, _⟩, _⟩ _ h ↦ by cases h; rfl)]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨⟨T, p₁, p₂⟩, ⟨hT, h1, h2⟩, rfl⟩; exact ⟨hT, isDoubleCherryAttachment_swap h1, h2⟩
  have hcomm_r : ∀ a b c d : Fin m,
      {Tp : SimpleGraph (Fin m) × P | Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 a b Tp.2.1 ∧
        IsDoubleCherryAttachment Tp.1 c d Tp.2.2}.ncard ≤
      {Tp : SimpleGraph (Fin m) × P | Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 a b Tp.2.1 ∧
        IsDoubleCherryAttachment Tp.1 d c Tp.2.2}.ncard := fun a b c d ↦ by
    rw [← Set.InjOn.ncard_image (f := fun x : SimpleGraph (Fin m) × P ↦ (x.1, x.2.1, sw x.2.2))
      (fun ⟨_, _, ⟨_, _, _, _⟩⟩ _ ⟨_, _, ⟨_, _, _, _⟩⟩ _ h ↦ by cases h; rfl)]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨⟨T, p₁, p₂⟩, ⟨hT, h1, h2⟩, rfl⟩; exact ⟨hT, h1, isDoubleCherryAttachment_swap h2⟩
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  rcases pq with ⟨⟨a, b⟩, ⟨c, d⟩⟩; dsimp only at hp_lt hq_lt hne_pq hz1 hz2 ⊢
  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
  · exact hsh hp_lt.ne hq_lt.ne (fun h ↦ hne_pq (Prod.ext rfl h))
  · exact (hcomm_r z b c z).trans (hsh hp_lt.ne hq_lt.ne' (lt_trans hq_lt hp_lt).ne')
  · exact (hcomm_l a z z d).trans (hsh hp_lt.ne' hq_lt.ne (lt_trans hp_lt hq_lt).ne)
  · exact (hcomm_l a z c z).trans
      ((hcomm_r z a c z).trans (hsh hp_lt.ne' hq_lt.ne' (fun h ↦ hne_pq (Prod.ext h rfl))))

/-- Finite set of all labeled trees on `Fin m`. -/
noncomputable def labeledTrees (m : ℕ) : Finset (SimpleGraph (Fin m)) :=
  let _ := finite_simpleGraph (Fin m)
  (Set.toFinite {T : SimpleGraph (Fin m) | T.IsTree}).toFinset

@[simp]
theorem mem_labeledTrees {m : ℕ} {T : SimpleGraph (Fin m)} :
    T ∈ labeledTrees m ↔ T.IsTree := by
  let _ := finite_simpleGraph (Fin m)
  exact Set.Finite.mem_toFinset _

theorem card_labeledTrees_eq_ncard (m : ℕ) :
    (labeledTrees m).card = {T : SimpleGraph (Fin m) | T.IsTree}.ncard := by
  let _ := finite_simpleGraph (Fin m); exact (Set.ncard_eq_toFinset_card _ _).symm

theorem card_labeledTrees {m : ℕ} (hm : 1 ≤ m) : (labeledTrees m).card = m ^ (m - 2) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [card_labeledTrees_eq_ncard, ncard_setOf_isTree, Nat.card_fin]

private lemma totalDoubleCherryAttachments_eq_sum {m : ℕ} (T : SimpleGraph (Fin m)) :
    totalDoubleCherryAttachments T =
      ∑ ij ∈ ltPairs m, doubleCherryAttachmentCount T ij.1 ij.2 := by
  have hsw := ncard_swap_eq (fun (ij : Fin m × Fin m)
      (p : Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) ↦
    ij.1 < ij.2 ∧ IsDoubleCherryAttachment T ij.1 ij.2 p)
  have hset :
      {ba : (Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) × (Fin m × Fin m) |
        ba.2.1 < ba.2.2 ∧ IsDoubleCherryAttachment T ba.2.1 ba.2.2 ba.1} =
      {ba | ba.2 ∈ ltPairs m ∧ IsDoubleCherryAttachment T ba.2.1 ba.2.2 ba.1} := by
    ext ⟨p, ij⟩; simp [ltPairs]
  rw [totalDoubleCherryAttachments_def, hsw, hset,
    ncard_prod_fiber_eq (ltPairs m) (fun p ij ↦ IsDoubleCherryAttachment T ij.1 ij.2 p)]
  simp only [doubleCherryAttachmentCount_def]

/-- Exact first-moment sum of anchored double-cherry attachments over all labeled trees on
`Fin m` (`main2.tex`, line 574). -/
theorem sum_labeledTrees_attachments {m : ℕ} (hm : 9 ≤ m) :
    ∑ T ∈ labeledTrees m, totalDoubleCherryAttachments T =
      m.choose 2 *
        ((m - 2) * (m - 3).choose 2 * (m - 5) * (m - 6).choose 2 * (2 * (m - 6) ^ (m - 9))) := by
  let _ := finite_simpleGraph (Fin m)
  simp_rw [totalDoubleCherryAttachments_eq_sum]
  rw [Finset.sum_comm]
  have hfib : ∀ ij ∈ ltPairs m,
      ∑ T ∈ labeledTrees m, doubleCherryAttachmentCount T ij.1 ij.2 =
        (m - 2) * (m - 3).choose 2 * (m - 5) * (m - 6).choose 2 * (2 * (m - 6) ^ (m - 9)) :=
    fun ij hij ↦ by
      simp_rw [doubleCherryAttachmentCount_def]
      rw [← ncard_prod_fiber_eq (labeledTrees m),
        ncard_swap_eq (P := fun p T ↦ T ∈ labeledTrees m ∧ IsDoubleCherryAttachment T ij.1 ij.2 p)]
      simp_rw [mem_labeledTrees]
      exact ncard_isTree_doubleCherryAttachment_eq hm (Finset.mem_filter.mp hij).2.ne
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, card_ltPairs, smul_eq_mul]

/-- Second-moment upper bound on `∑ T, (totalDoubleCherryAttachments T) ^ 2` decomposing pairs into
diagonal, overlapping, and disjoint edge pairs (`main2.tex`, lines 579–586). -/
theorem sum_labeledTrees_attachments_sq_le {m : ℕ} (hm : 16 ≤ m) :
    ∑ T ∈ labeledTrees m, (totalDoubleCherryAttachments T) ^ 2 ≤
      m.choose 2 * (8 * m ^ (m - 3)) + 4 * m ^ 3 * (6 * m ^ (m - 4)) +
        m.choose 2 * (m - 2).choose 2 * (m ^ 4 * (m.choose 2) ^ 4 * (4 * (m - 12) ^ (m - 16))) := by
  let _ := finite_simpleGraph (Fin m)
  have hsq : ∀ T : SimpleGraph (Fin m), (totalDoubleCherryAttachments T) ^ 2 =
      ∑ pq ∈ ltPairs m ×ˢ ltPairs m,
        doubleCherryAttachmentCount T pq.1.1 pq.1.2 *
          doubleCherryAttachmentCount T pq.2.1 pq.2.2 := fun T ↦ by
    rw [totalDoubleCherryAttachments_eq_sum, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  simp_rw [hsq]; rw [Finset.sum_comm]
  let P := (Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) ×
    (Fin m × Finset (Fin m) × Fin m × Finset (Fin m))
  let F (pq : (Fin m × Fin m) × (Fin m × Fin m)) :=
    {Tp : SimpleGraph (Fin m) × P |
      Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 pq.1.1 pq.1.2 Tp.2.1 ∧
        IsDoubleCherryAttachment Tp.1 pq.2.1 pq.2.2 Tp.2.2}.ncard
  have hF_eq : ∀ pq, ∑ T ∈ labeledTrees m,
      doubleCherryAttachmentCount T pq.1.1 pq.1.2 *
        doubleCherryAttachmentCount T pq.2.1 pq.2.2 = F pq := fun pq ↦ by
    have hmul : ∀ T : SimpleGraph (Fin m),
        doubleCherryAttachmentCount T pq.1.1 pq.1.2 * doubleCherryAttachmentCount T pq.2.1 pq.2.2 =
        {p12 : P | IsDoubleCherryAttachment T pq.1.1 pq.1.2 p12.1 ∧
          IsDoubleCherryAttachment T pq.2.1 pq.2.2 p12.2}.ncard := fun T ↦ by
      simp_rw [doubleCherryAttachmentCount_def, ← Set.ncard_prod]; rfl
    simp_rw [hmul]; rw [← ncard_prod_fiber_eq (labeledTrees m),
      ncard_swap_eq (P := fun (p12 : P) T ↦
        T ∈ labeledTrees m ∧ IsDoubleCherryAttachment T pq.1.1 pq.1.2 p12.1 ∧
          IsDoubleCherryAttachment T pq.2.1 pq.2.2 p12.2)]
    simp_rw [mem_labeledTrees]; rfl
  simp_rw [hF_eq]
  let P_all := ltPairs m ×ˢ ltPairs m
  let P_diag := P_all.filter fun pq ↦ pq.1 = pq.2
  let P_ov := P_all.filter fun pq ↦
    pq.1 ≠ pq.2 ∧ ¬ Disjoint ({pq.1.1, pq.1.2} : Finset (Fin m)) {pq.2.1, pq.2.2}
  let P_disj := P_all.filter fun pq ↦
    Disjoint ({pq.1.1, pq.1.2} : Finset (Fin m)) {pq.2.1, pq.2.2}
  have hcov : P_all ⊆ (P_diag ∪ P_ov) ∪ P_disj := fun pq hpq ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, P_diag, P_ov, P_disj]
    by_cases hd : Disjoint ({pq.1.1, pq.1.2} : Finset (Fin m)) {pq.2.1, pq.2.2}
    · exact Or.inr ⟨hpq, hd⟩
    · exact (eq_or_ne pq.1 pq.2).elim (fun h ↦ Or.inl (Or.inl ⟨hpq, h⟩))
        (fun h ↦ Or.inl (Or.inr ⟨hpq, h, hd⟩))
  have hs_diag : ∑ pq ∈ P_diag, F pq ≤ m.choose 2 * (8 * m ^ (m - 3)) := by
    have hcard_d : P_diag.card ≤ m.choose 2 := by
      rw [← card_ltPairs]
      exact Finset.card_le_card_of_injOn Prod.fst
        (fun pq hpq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hpq).1).1)
        fun ⟨_, _⟩ h1 ⟨_, _⟩ h2 hEq ↦ by
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
          dsimp only at e1 e2 hEq; subst e1 e2 hEq; rfl
    calc ∑ pq ∈ P_diag, F pq ≤ ∑ _pq ∈ P_diag, 8 * m ^ (m - 3) := Finset.sum_le_sum fun pq hpq ↦ by
          obtain ⟨hprod, heq⟩ := Finset.mem_filter.mp hpq
          rcases pq with ⟨p1, p2⟩; dsimp only at heq; subst heq
          exact ncard_attachmentPairs_diag_le (by omega)
            (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2.ne
      _ = P_diag.card * (8 * m ^ (m - 3)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m.choose 2 * (8 * m ^ (m - 3)) := Nat.mul_le_mul_right _ hcard_d
  have hs_ov : ∑ pq ∈ P_ov, F pq ≤ 4 * m ^ 3 * (6 * m ^ (m - 4)) :=
    (Finset.sum_le_sum fun _ hpq ↦ ncard_overlap_fiber_le hm hpq).trans (by
      rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_overlap_ltPairs_le m))
  have hs_disj : ∑ pq ∈ P_disj, F pq ≤
      m.choose 2 * (m - 2).choose 2 * (m ^ 4 * (m.choose 2) ^ 4 * (4 * (m - 12) ^ (m - 16))) := by
    refine (Finset.sum_le_sum fun pq hpq ↦ ?_).trans (by
      rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_disjoint_ltPairs_le m))
    obtain ⟨hprod, hdisj⟩ := Finset.mem_filter.mp hpq
    have hd := Finset.disjoint_iff_ne.mp hdisj
    exact ncard_attachmentPairs_disjoint_le
      (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2.ne
      (hd _ (by simp) _ (by simp)) (hd _ (by simp) _ (by simp))
      (hd _ (by simp) _ (by simp)) (hd _ (by simp) _ (by simp))
      (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).2.ne
  have hsum_union : ∀ A B : Finset ((Fin m × Fin m) × (Fin m × Fin m)),
      ∑ pq ∈ A ∪ B, F pq ≤ ∑ pq ∈ A, F pq + ∑ pq ∈ B, F pq := fun A B ↦ by
    have h1 := Finset.sum_sdiff (f := F) (Finset.subset_union_left (s₁ := A) (s₂ := B))
    have h2 : ∑ pq ∈ (A ∪ B) \ A, F pq ≤ ∑ pq ∈ B, F pq :=
      Finset.sum_le_sum_of_subset fun x hx ↦
        (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left (Finset.mem_sdiff.mp hx).2
    omega
  calc ∑ pq ∈ P_all, F pq ≤ ∑ pq ∈ (P_diag ∪ P_ov) ∪ P_disj, F pq :=
        Finset.sum_le_sum_of_subset hcov
    _ ≤ ∑ pq ∈ P_diag ∪ P_ov, F pq + ∑ pq ∈ P_disj, F pq := hsum_union _ _
    _ ≤ (∑ pq ∈ P_diag, F pq + ∑ pq ∈ P_ov, F pq) + ∑ pq ∈ P_disj, F pq :=
      Nat.add_le_add_right (hsum_union _ _) _
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add hs_diag hs_ov) hs_disj

/-- Mean number of anchored double-cherry attachments over uniformly random labeled trees on
`Fin m` (`main2.tex` line 574). -/
noncomputable def doubleCherryAttachmentMean (m : ℕ) : ℝ :=
  (∑ T ∈ labeledTrees m, (totalDoubleCherryAttachments T : ℝ)) / ((labeledTrees m).card : ℝ)

theorem doubleCherryAttachmentMean_def (m : ℕ) :
    doubleCherryAttachmentMean m = (∑ T ∈ labeledTrees m,
      (totalDoubleCherryAttachments T : ℝ)) / ((labeledTrees m).card : ℝ) := by rfl

/-- Second moment of anchored double-cherry attachments over uniformly random labeled trees on
`Fin m` (`main2.tex` line 587). -/
noncomputable def doubleCherryAttachmentSecondMoment (m : ℕ) : ℝ :=
  (∑ T ∈ labeledTrees m, ((totalDoubleCherryAttachments T : ℝ) ^ 2)) / ((labeledTrees m).card : ℝ)

theorem doubleCherryAttachmentSecondMoment_def (m : ℕ) :
    doubleCherryAttachmentSecondMoment m = (∑ T ∈ labeledTrees m,
      ((totalDoubleCherryAttachments T : ℝ) ^ 2)) / ((labeledTrees m).card : ℝ) := by rfl

/-- Variance of anchored double-cherry attachments over uniformly random labeled trees on `Fin m`
(`main2.tex` line 591). -/
noncomputable def doubleCherryAttachmentVariance (m : ℕ) : ℝ :=
  (∑ T ∈ labeledTrees m,
    ((totalDoubleCherryAttachments T : ℝ) - doubleCherryAttachmentMean m) ^ 2) /
    ((labeledTrees m).card : ℝ)

theorem doubleCherryAttachmentVariance_def (m : ℕ) :
    doubleCherryAttachmentVariance m = (∑ T ∈ labeledTrees m,
      ((totalDoubleCherryAttachments T : ℝ) - doubleCherryAttachmentMean m) ^ 2) /
      ((labeledTrees m).card : ℝ) := by rfl

/-- **Exponential shifted-power limit (`main2.tex` line 572)**: for fixed `c, d : ℕ`,
`(((m - c : ℕ) : ℝ) / m) ^ (m - d) → exp (-c)` as `m → ∞`. -/
theorem tendsto_sub_div_pow_exp_neg (c d : ℕ) :
    Tendsto (fun m : ℕ ↦ (((m - c : ℕ) : ℝ) / (m : ℝ)) ^ (m - d))
      atTop (𝓝 (Real.exp (-(c : ℝ)))) := by
  have hu1 : Tendsto (fun m : ℕ ↦ 1 + (-(c : ℝ)) / (m : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hquot : Tendsto (fun m : ℕ ↦
      (1 + (-(c : ℝ)) / (m : ℝ)) ^ m / (1 + (-(c : ℝ)) / (m : ℝ)) ^ d)
      atTop (𝓝 (Real.exp (-(c : ℝ)))) := by
    have hdiv := (Real.tendsto_one_add_div_pow_exp (-(c : ℝ))).div (hu1.pow d)
      (pow_ne_zero d one_ne_zero)
    rwa [one_pow, div_one] at hdiv
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (c + d + 1)] with m hm
  let base : ℝ := ((m - c : ℕ) : ℝ) / (m : ℝ)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbase : 1 + (-(c : ℝ)) / (m : ℝ) = base := by
    dsimp only [base]; rw [Nat.cast_sub (by omega : c ≤ m)]; field_simp; ring
  have hbase_ne : base ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hm_ne
  rw [hbase, show base ^ m = base ^ (m - d) * base ^ d by
    rw [← pow_add, Nat.sub_add_cancel (by omega)], mul_div_cancel_right₀ _ (pow_ne_zero d hbase_ne)]

private lemma two_mul_choose_two (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rcases n with _ | n
    · rfl
    · rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.mul_add, ih]
      simp only [Nat.add_sub_cancel]; ring

private lemma tendsto_sub_div_self (c : ℕ) :
    Tendsto (fun m : ℕ ↦ ((m - c : ℕ) : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ ↦ (1 : ℝ) - (c : ℝ) / (m : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (c + 1)] with m hm
  rw [Nat.cast_sub (by omega : c ≤ m), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_choose_two_div_sq (c : ℕ) :
    Tendsto (fun m : ℕ ↦ (((m - c).choose 2 : ℕ) : ℝ) / ((m : ℝ) ^ 2)) atTop (𝓝 (1 / 2)) := by
  have hlim : Tendsto (fun m : ℕ ↦
      (1 / 2 : ℝ) * (((m - c : ℕ) : ℝ) / (m : ℝ)) * (((m - (c + 1) : ℕ) : ℝ) / (m : ℝ)))
      atTop (𝓝 (1 / 2)) := by
    simpa using (tendsto_const_nhds.mul (tendsto_sub_div_self c)).mul
      (tendsto_sub_div_self (c + 1))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (c + 1)] with m hm
  have hch : (2 : ℝ) * (((m - c).choose 2 : ℕ) : ℝ) =
      ((m - c : ℕ) : ℝ) * ((m - (c + 1) : ℕ) : ℝ) := by
    exact_mod_cast (two_mul_choose_two (m - c)).trans (by rw [Nat.sub_sub])
  rw [show (((m - c).choose 2 : ℕ) : ℝ) = (1 / 2 : ℝ) * ((m - c : ℕ) : ℝ) *
    ((m - (c + 1) : ℕ) : ℝ) by linarith]; ring

/-- **Pairwise anchored double-cherry probability asymptotic (`main2.tex` line 573)**:
`m * (|{(T, p) : A_{ij}}| / m ^ (m - 2)) → 1 / (2 * exp 6)` as `m → ∞`. -/
theorem tendsto_doubleCherryAttachment_pair_prob :
    Tendsto
      (fun m : ℕ ↦ (m : ℝ) *
        ((((m - 2) * (m - 3).choose 2 * (m - 5) * (m - 6).choose 2 *
          (2 * (m - 6) ^ (m - 9)) : ℕ) : ℝ) / ((m : ℝ) ^ (m - 2))))
      atTop (𝓝 (1 / (2 * Real.exp 6))) := by
  have hprod : Tendsto (fun m : ℕ ↦
      (((m - 2 : ℕ) : ℝ) / (m : ℝ)) * ((((m - 3).choose 2 : ℕ) : ℝ) / ((m : ℝ) ^ 2)) *
        (((m - 5 : ℕ) : ℝ) / (m : ℝ)) * ((((m - 6).choose 2 : ℕ) : ℝ) / ((m : ℝ) ^ 2)) *
        (2 * (((m - 6 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 9)))
      atTop (𝓝 (1 * (1 / 2) * 1 * (1 / 2) * (2 * Real.exp (-(6 : ℝ))))) :=
    ((((tendsto_sub_div_self 2).mul (tendsto_choose_two_div_sq 3)).mul
      (tendsto_sub_div_self 5)).mul (tendsto_choose_two_div_sq 6)).mul
      (tendsto_const_nhds.mul (tendsto_sub_div_pow_exp_neg 6 9))
  have hval : (1 : ℝ) * (1 / 2) * 1 * (1 / 2) * (2 * Real.exp (-(6 : ℝ))) =
      1 / (2 * Real.exp 6) := by
    have : Real.exp 6 ≠ 0 := Real.exp_ne_zero 6; rw [Real.exp_neg]; field_simp
  rw [hval] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 9] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hP_ne : ((m : ℝ) ^ (m - 9)) ≠ 0 := pow_ne_zero _ hm_ne
  rw [div_pow, show m - 2 = (m - 9) + 7 by omega, pow_add]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hm_ne, hP_ne]

/-- **Scaled first-moment asymptotic (`main2.tex` line 574)**:
`doubleCherryAttachmentMean m / m → 1 / (4 * exp 6)` as `m → ∞`. -/
theorem tendsto_doubleCherryAttachmentMean_div :
    Tendsto (fun m : ℕ ↦ doubleCherryAttachmentMean m / (m : ℝ))
      atTop (𝓝 (1 / (4 * Real.exp 6))) := by
  have hprod := (tendsto_choose_two_div_sq 0).mul tendsto_doubleCherryAttachment_pair_prob
  rw [show (1 / 2 : ℝ) * (1 / (2 * Real.exp 6)) = 1 / (4 * Real.exp 6) by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 9] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_ne : ((m : ℝ) ^ (m - 2)) ≠ 0 := pow_ne_zero _ hm_ne
  rw [doubleCherryAttachmentMean, ← Nat.cast_sum, sum_labeledTrees_attachments hm,
    card_labeledTrees (by omega), Nat.sub_zero]
  simp only [Nat.cast_mul, Nat.cast_pow]
  field_simp [hm_ne, hcard_ne]

private lemma doubleCherryAttachmentVariance_eq {m : ℕ} (hm : 1 ≤ m) :
    doubleCherryAttachmentVariance m =
      doubleCherryAttachmentSecondMoment m - (doubleCherryAttachmentMean m) ^ 2 := by
  have hcard_ne : ((labeledTrees m).card : ℝ) ≠ 0 := by
    rw [card_labeledTrees hm, Nat.cast_pow]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  let μ := doubleCherryAttachmentMean m
  have hsum_f : ∑ T ∈ labeledTrees m, (totalDoubleCherryAttachments T : ℝ) =
      ((labeledTrees m).card : ℝ) * μ := (mul_div_cancel₀ _ hcard_ne).symm
  have hsum_sq : ∑ T ∈ labeledTrees m, ((totalDoubleCherryAttachments T : ℝ) - μ) ^ 2 =
      (∑ T ∈ labeledTrees m, (totalDoubleCherryAttachments T : ℝ) ^ 2) -
        ((labeledTrees m).card : ℝ) * μ ^ 2 := by
    have h1 : ∑ T ∈ labeledTrees m, ((totalDoubleCherryAttachments T : ℝ) - μ) ^ 2 =
        ∑ T ∈ labeledTrees m, ((totalDoubleCherryAttachments T : ℝ) ^ 2 -
          2 * μ * (totalDoubleCherryAttachments T : ℝ) + μ ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hsum_f]; ring
  rw [doubleCherryAttachmentVariance, doubleCherryAttachmentSecondMoment, hsum_sq, sub_div,
    mul_div_cancel_left₀ _ hcard_ne]

/-- **Scaled second-moment and variance asymptotics (`main2.tex` lines 587–591)**:
`doubleCherryAttachmentSecondMoment m / m ^ 2 → 1 / (16 * exp 12)` and
`doubleCherryAttachmentVariance m / m ^ 2 → 0` (`Var = o(m ^ 2)`). -/
theorem tendsto_doubleCherryAttachmentVariance_div :
    Tendsto (fun m : ℕ ↦ doubleCherryAttachmentSecondMoment m / ((m : ℝ) ^ 2))
        atTop (𝓝 (1 / (16 * Real.exp 12))) ∧
      Tendsto (fun m : ℕ ↦ doubleCherryAttachmentVariance m / ((m : ℝ) ^ 2))
        atTop (𝓝 0) := by
  have hexp12 : (Real.exp 6) ^ 2 = Real.exp 12 := by rw [sq, ← Real.exp_add]; norm_num
  have hmean_sq : Tendsto (fun m : ℕ ↦ (doubleCherryAttachmentMean m / (m : ℝ)) ^ 2)
      atTop (𝓝 (1 / (16 * Real.exp 12))) := by
    have h := tendsto_doubleCherryAttachmentMean_div.pow 2
    rwa [show (1 / (4 * Real.exp 6)) ^ 2 = 1 / (16 * Real.exp 12) by rw [← hexp12]; ring] at h
  have hdisj_prob : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ 2 *
      ((((m ^ 4 * (m.choose 2) ^ 4 * (4 * (m - 12) ^ (m - 16)) : ℕ) : ℝ)) /
        ((m : ℝ) ^ (m - 2)))) atTop (𝓝 (1 / (4 * Real.exp 12))) := by
    have hp := ((tendsto_choose_two_div_sq 0).pow 4).mul
      ((tendsto_const_nhds (x := (4 : ℝ))).mul (tendsto_sub_div_pow_exp_neg 12 16))
    have hval : (1 / 2 : ℝ) ^ 4 * (4 * Real.exp (-(12 : ℝ))) = 1 / (4 * Real.exp 12) := by
      have : Real.exp 12 ≠ 0 := Real.exp_ne_zero 12; rw [Real.exp_neg]; field_simp; norm_num
    simp only [Nat.cast_ofNat] at hp; rw [hval] at hp; simp_rw [Nat.sub_zero] at hp
    refine hp.congr' ?_
    filter_upwards [eventually_ge_atTop 16] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hP_ne : ((m : ℝ) ^ (m - 16)) ≠ 0 := pow_ne_zero _ hm_ne
    rw [div_pow, div_pow, show m - 2 = (m - 16) + 14 by omega, pow_add]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; field_simp [hm_ne, hP_ne]
  let U₂ (m : ℕ) : ℝ :=
    8 * ((m.choose 2 : ℝ) / ((m : ℝ) ^ 2)) * (1 / (m : ℝ)) + 24 * (1 / (m : ℝ)) +
      ((m.choose 2 : ℝ) / ((m : ℝ) ^ 2)) * ((((m - 2).choose 2 : ℕ) : ℝ) / ((m : ℝ) ^ 2)) *
        ((m : ℝ) ^ 2 * ((((m ^ 4 * (m.choose 2) ^ 4 *
          (4 * (m - 12) ^ (m - 16)) : ℕ) : ℝ)) / ((m : ℝ) ^ (m - 2))))
  have h1m : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hU₂ : Tendsto U₂ atTop (𝓝 (1 / (16 * Real.exp 12))) := by
    have hc0 := tendsto_choose_two_div_sq 0; simp_rw [Nat.sub_zero] at hc0
    have h := (((tendsto_const_nhds (x := (8 : ℝ))).mul hc0).mul h1m).add
      ((tendsto_const_nhds (x := (24 : ℝ))).mul h1m) |>.add
      ((hc0.mul (tendsto_choose_two_div_sq 2)).mul hdisj_prob)
    rwa [show 8 * (1 / 2 : ℝ) * 0 + 24 * 0 +
      (1 / 2) * (1 / 2) * (1 / (4 * Real.exp 12)) = 1 / (16 * Real.exp 12) by ring] at h
  have hvar_nonneg : ∀ m : ℕ, 0 ≤ doubleCherryAttachmentVariance m := fun m ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  have hM2_upper : ∀ᶠ m in atTop, doubleCherryAttachmentSecondMoment m / ((m : ℝ) ^ 2) ≤ U₂ m := by
    filter_upwards [eventually_ge_atTop 16] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdenom_pos : (0 : ℝ) < ((labeledTrees m).card : ℝ) * ((m : ℝ) ^ 2) := by
      rw [card_labeledTrees (by omega)]; positivity
    have hnum_le : ∑ T ∈ labeledTrees m, ((totalDoubleCherryAttachments T : ℝ) ^ 2) ≤
        ((m.choose 2 * (8 * m ^ (m - 3)) + 4 * m ^ 3 * (6 * m ^ (m - 4)) +
          m.choose 2 * (m - 2).choose 2 *
            (m ^ 4 * (m.choose 2) ^ 4 * (4 * (m - 12) ^ (m - 16))) : ℕ) : ℝ) := by
      exact_mod_cast sum_labeledTrees_attachments_sq_le hm
    rw [doubleCherryAttachmentSecondMoment, div_div]
    refine (div_le_div_of_nonneg_right hnum_le hdenom_pos.le).trans (le_of_eq ?_)
    rw [card_labeledTrees (by omega)]; dsimp only [U₂]
    have hP4 : ((m : ℝ) ^ (m - 4)) ≠ 0 := pow_ne_zero _ hm_pos.ne'
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (m : ℝ) ^ (m - 2) = (m : ℝ) ^ (m - 4) * (m : ℝ) ^ 2 by
        rw [← pow_add, show (m - 4) + 2 = m - 2 by omega],
      show (m : ℝ) ^ (m - 3) = (m : ℝ) ^ (m - 4) * (m : ℝ) by
        rw [← pow_succ, show (m - 4) + 1 = m - 3 by omega]]
    field_simp [hm_pos.ne', hP4]; ring
  have hM2_lower : ∀ᶠ m in atTop,
      (doubleCherryAttachmentMean m / (m : ℝ)) ^ 2 ≤
        doubleCherryAttachmentSecondMoment m / ((m : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hdiff : doubleCherryAttachmentVariance m / ((m : ℝ) ^ 2) =
        doubleCherryAttachmentSecondMoment m / ((m : ℝ) ^ 2) -
          (doubleCherryAttachmentMean m / (m : ℝ)) ^ 2 := by
      rw [doubleCherryAttachmentVariance_eq hm, sub_div, div_pow]
    linarith [div_nonneg (hvar_nonneg m) (sq_nonneg (m : ℝ))]
  have hM2_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' hmean_sq hU₂ hM2_lower hM2_upper
  refine ⟨hM2_lim, ?_⟩
  refine ((by simpa using (hM2_lim.sub hmean_sq).congr (fun _ ↦ rfl) :
    Tendsto (fun m : ℕ ↦ doubleCherryAttachmentSecondMoment m / ((m : ℝ) ^ 2) -
      (doubleCherryAttachmentMean m / (m : ℝ)) ^ 2) atTop (𝓝 0))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [doubleCherryAttachmentVariance_eq hm, sub_div, div_pow]

/-- **Chebyshev's inequality for `X(T) = 0` (`main2.tex` line 592)**: the proportion of labeled
trees on `Fin m` with `doubleCherryEdgeCount T = 0` tends to `0` as `m → ∞`. -/
theorem tendsto_proportion_doubleCherryEdgeCount_eq_zero :
    Tendsto
      (fun m : ℕ ↦
        ({T : SimpleGraph (Fin m) | T.IsTree ∧ doubleCherryEdgeCount T = 0}.ncard : ℝ) /
          ({T : SimpleGraph (Fin m) | T.IsTree}.ncard : ℝ))
      atTop (𝓝 0) := by
  have hμ_sq : Tendsto (fun m : ℕ ↦ (doubleCherryAttachmentMean m / (m : ℝ)) ^ 2)
      atTop (𝓝 ((1 / (4 * Real.exp 6)) ^ 2)) := tendsto_doubleCherryAttachmentMean_div.pow 2
  have hpos_lim : (0 : ℝ) < (1 / (4 * Real.exp 6)) ^ 2 := by positivity
  have hquot : Tendsto (fun m : ℕ ↦
      (doubleCherryAttachmentVariance m / ((m : ℝ) ^ 2)) /
        ((doubleCherryAttachmentMean m / (m : ℝ)) ^ 2)) atTop (𝓝 0) := by
    have hdiv := tendsto_doubleCherryAttachmentVariance_div.2.div hμ_sq hpos_lim.ne'
    rwa [zero_div] at hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hquot
    (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  filter_upwards [eventually_ge_atTop 1, hμ_sq.eventually (eventually_gt_nhds hpos_lim)]
    with m hm hμ_pos
  let Z := (labeledTrees m).filter fun T ↦ totalDoubleCherryAttachments T = 0
  have hZ_eq : ({T : SimpleGraph (Fin m) | T.IsTree ∧ doubleCherryEdgeCount T = 0}).ncard =
      Z.card := by
    rw [show {T : SimpleGraph (Fin m) | T.IsTree ∧ doubleCherryEdgeCount T = 0} = (Z : Set _) by
      ext T; simp [Z, doubleCherryEdgeCount_eq_zero_iff], Set.ncard_coe_finset]
  have hcheb_sum : (Z.card : ℝ) * (doubleCherryAttachmentMean m) ^ 2 ≤
      ∑ T ∈ labeledTrees m,
        ((totalDoubleCherryAttachments T : ℝ) - doubleCherryAttachmentMean m) ^ 2 :=
    calc (Z.card : ℝ) * (doubleCherryAttachmentMean m) ^ 2
        = ∑ _T ∈ Z, (doubleCherryAttachmentMean m) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ T ∈ Z, ((totalDoubleCherryAttachments T : ℝ) - doubleCherryAttachmentMean m) ^ 2 :=
          Finset.sum_congr rfl fun T hT ↦ by
            rw [(Finset.mem_filter.mp hT).2, Nat.cast_zero, zero_sub, neg_sq]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _
  have hN_pos : (0 : ℝ) < ((labeledTrees m).card : ℝ) := by rw [card_labeledTrees hm]; positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have hdiv1 : ((Z.card : ℝ) / ((labeledTrees m).card : ℝ)) *
      (doubleCherryAttachmentMean m / (m : ℝ)) ^ 2 ≤
      doubleCherryAttachmentVariance m / ((m : ℝ) ^ 2) := by
    have h := div_le_div_of_nonneg_right hcheb_sum (mul_pos hN_pos hm2_pos).le
    refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
    · rw [div_pow]; field_simp [hN_pos.ne', hm2_pos.ne']
    · rw [doubleCherryAttachmentVariance, div_div]
  rw [hZ_eq, ← card_labeledTrees_eq_ncard]; exact (le_div_iff₀ hμ_pos).mpr hdiv1

/-- **Proposition 1.4 (`\label{counting trees}`, `main2.tex` lines 172–173)**: the proportion of
all labeled `m`-vertex trees `T` such that for some `k`, `SPEX(n, T) = K_{k, n - k}` for all
sufficiently large `n`, approaches `1` as `m → ∞`. -/
theorem tendsto_proportion_trees_spex_completeBipartite :
    Filter.Tendsto
      (fun m : ℕ ↦
        ({T : SimpleGraph (Fin m) | T.IsTree ∧
            ∃ k : ℕ, ∀ᶠ n in Filter.atTop, ∀ G : SimpleGraph (Fin n),
              G ∈ SPEXFamily n {toFinGraphSigma T} ↔
                Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (n - k)))}.ncard : ℝ) /
          ({T : SimpleGraph (Fin m) | T.IsTree}.ncard : ℝ))
      Filter.atTop (nhds 1) := by
  have hlow_lim : Tendsto
      (fun m : ℕ ↦ (1 : ℝ) -
        ({T : SimpleGraph (Fin m) | T.IsTree ∧ doubleCherryEdgeCount T = 0}.ncard : ℝ) /
          ({T : SimpleGraph (Fin m) | T.IsTree}.ncard : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub tendsto_proportion_doubleCherryEdgeCount_eq_zero).congr
      (fun _ ↦ rfl)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    let _ := finite_simpleGraph (Fin m)
    let All := {T : SimpleGraph (Fin m) | T.IsTree}
    let Good := {T : SimpleGraph (Fin m) | T.IsTree ∧
      ∃ k : ℕ, ∀ᶠ n in Filter.atTop, ∀ G : SimpleGraph (Fin n),
        G ∈ SPEXFamily n {toFinGraphSigma T} ↔
          Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (n - k)))}
    let Bad := {T : SimpleGraph (Fin m) | T.IsTree ∧ doubleCherryEdgeCount T = 0}
    have hcov : All ⊆ Good ∪ Bad := fun T hT ↦ by
      by_cases h0 : doubleCherryEdgeCount T = 0
      · exact Or.inr ⟨hT, h0⟩
      · rw [doubleCherryEdgeCount_def] at h0
        obtain ⟨⟨i, j⟩, _, hA⟩ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_ne_zero h0)
        obtain ⟨k, _, hk⟩ := spex_tree_of_double_cherry_edge hT hA
        exact Or.inl ⟨hT, k, hk⟩
    have hcard_le : (All.ncard : ℝ) ≤ (Good.ncard : ℝ) + (Bad.ncard : ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le Good Bad)
    have hAll_pos : (0 : ℝ) < (All.ncard : ℝ) := by
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; rw [ncard_setOf_isTree, Nat.card_fin]; positivity
    have hdiv := div_le_div_of_nonneg_right hcard_le hAll_pos.le
    rw [div_self hAll_pos.ne', add_div] at hdiv; linarith
  · filter_upwards [eventually_ge_atTop 1] with m hm
    let _ := finite_simpleGraph (Fin m)
    have hAll_pos : (0 : ℝ) < ({T : SimpleGraph (Fin m) | T.IsTree}.ncard : ℝ) := by
      let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; rw [ncard_setOf_isTree, Nat.card_fin]; positivity
    exact (div_le_one hAll_pos).mpr (Nat.cast_le.mpr
      (Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)))

end Papers.arxiv_2401_07266
