module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Chahua, Juan Gutierrez, "On Tuza's
   Conjecture in Dense Graphs", arXiv:2405.11409v1, https://arxiv.org/abs/2405.11409v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11409.Defs
public import Papers.arxiv_2405_11409.PackingExtension
public import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
public import PaperLib.Combinatorics.TrianglePacking.Hitting

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tuza's Conjecture for Dense Tripartite Graphs

Formalization of Section 3 (`3partite.tex`), the tripartite abstract claim (`main.tex`), and the
counterexample to the `intro.tex` informal `1.8 * ν(G)` implication from Luis Chahua and Juan
Gutiérrez, *On Tuza's Conjecture in Dense Graphs* (`arXiv:2405.11409`), proved in Lean with
standard axioms on `SimpleGraph`.

## Main declarations

- `Papers.arxiv_2405_11409.chromaticIndex_le_maxDegree_of_isBipartite`: König's line coloring
  theorem $\chi'(G) \leq \Delta(G)$ for bipartite graphs.
- `Papers.arxiv_2405_11409.minTriangleHitting_le_dense_tripartite`,
  `Papers.arxiv_2405_11409.minTriangleHitting_le_dense_tripartite_of_isKLGraph`: the upper bound
  $\tau(G) \leq \frac{n^2}{3(4m - n^2)} \nu(G)$ for tripartite graphs with $m > n^2 / 4$.
- `Papers.arxiv_2405_11409.minTriangleHitting_lt_mul_of_dense_tripartite`,
  `Papers.arxiv_2405_11409.minTriangleHitting_lt_twentyeight_fifteenths_of_dense_tripartite`:
  edge-density threshold $\tau(G) < \alpha \nu(G)$ and the $\frac{33}{112} n^2 \Rightarrow
  \frac{28}{15} \nu(G)$ specialization.
- `Papers.arxiv_2405_11409.minTriangleHitting_lt_twentyeight_fifteenths_of_minDegree_gt`,
  `Papers.arxiv_2405_11409.minTriangleHitting_lt_twentyeight_fifteenths_of_minDegree_ge_59_100`:
  minimum-degree thresholds $\delta(G) > \frac{33n}{56}$ and $\delta(G) \geq 0.59n$ yielding
  $\tau(G) < \frac{28}{15} \nu(G)$.
- `Papers.arxiv_2405_11409.completeTripartite66`,
  `Papers.arxiv_2405_11409.completeTripartite66_tripartite_counterexample`: a $39$-regular
  tripartite graph on $66$ vertices (`Fin 22 × Fin 3`) with $1287$ edges and
  $\delta = 39 \geq 0.59 \cdot 66$ whose Theorem 12 coefficient satisfies
  $\frac{66^2}{3(4 \cdot 1287 - 66^2)} = \frac{11}{6} > \frac{9}{5}$, refuting the `intro.tex`
  claim that Theorem 12 implies $\tau(G) < 1.8 \nu(G)$ whenever $\delta(G) \geq 0.59n$.

## Source correspondence

- `\label{prop:Konig}` (`3partite.tex`, lines 5–7): `chromaticIndex_le_maxDegree_of_isBipartite`.
- `\label{thm:3partite}` (`3partite.tex`, lines 11–39):
  `minTriangleHitting_le_dense_tripartite`, `minTriangleHitting_le_dense_tripartite_of_isKLGraph`.
- Corollary 13 (`3partite.tex`, lines 41–43):
  `minTriangleHitting_lt_mul_of_dense_tripartite`,
  `minTriangleHitting_lt_twentyeight_fifteenths_of_dense_tripartite`.
- Abstract (`main.tex`, line 130):
  `minTriangleHitting_lt_twentyeight_fifteenths_of_minDegree_gt`.
- Introduction bullet (`intro.tex`, line 31):
  `minTriangleHitting_lt_twentyeight_fifteenths_of_minDegree_ge_59_100`,
  `completeTripartite66`, `completeTripartite66_tripartite_counterexample`.
-/

public section

open Finset

namespace Papers.arxiv_2405_11409

/-! ### König's line coloring theorem (Proposition 11) -/

section Konig

/-- **König's Line Coloring Theorem** (Proposition 11): every finite bipartite simple graph `G`
satisfies `chromaticIndex G ≤ G.maxDegree`. -/
theorem chromaticIndex_le_maxDegree_of_isBipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBipartite) :
    chromaticIndex G ≤ G.maxDegree :=
  (chromaticIndex_le_iff_colorable_lineGraph G G.maxDegree).mpr hG.colorable_lineGraph_maxDegree

/-- Exact equality `chromaticIndex G = G.maxDegree` for every finite bipartite graph `G`. -/
theorem chromaticIndex_eq_maxDegree_of_isBipartite {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBipartite) :
    chromaticIndex G = G.maxDegree :=
  le_antisymm (chromaticIndex_le_maxDegree_of_isBipartite G hG) (maxDegree_le_chromaticIndex G)

end Konig

/-! ### Helper lemmas for dense tripartite graphs (Theorem 12) -/

section TripartiteHelpers

private lemma card_edgeFinset_le_mul_of_isBipartitePartition {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hAB : IsBipartitePartition G A B) :
    #G.edgeFinset ≤ #A * #B := by
  have hbw : G.IsBipartiteWith (A : Set V) (B : Set V) := hAB.isBipartiteWith
  calc #G.edgeFinset = ∑ v ∈ A, G.degree v :=
        (SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbw).symm
    _ ≤ ∑ _v ∈ A, #B := Finset.sum_le_sum fun v hv ↦ by
        simpa using SimpleGraph.isBipartiteWith_degree_le hbw (Finset.mem_coe.mpr hv)
    _ = #A * #B := by simp

private lemma card_perm_filter_eq_factorial_pred {α : Type*} [Fintype α] [DecidableEq α]
    (x y : α) :
    #(Finset.univ.filter fun σ : Equiv.Perm α ↦ σ x = y) = (Fintype.card α - 1).factorial := by
  let F : α → Finset (Equiv.Perm α) := fun z ↦ Finset.univ.filter fun σ : Equiv.Perm α ↦ σ x = z
  have hconst : ∀ z : α, #(F z) = #(F y) := fun z ↦
    Finset.card_bij (fun σ _ ↦ Equiv.swap z y * σ)
      (fun _ hσ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hσ).2]⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun σ hσ ↦ ⟨Equiv.swap z y * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [(Finset.mem_filter.mp hσ).2]⟩, by simp [← mul_assoc]⟩)
  have hdisj : Pairwise fun z₁ z₂ : α ↦ Disjoint (F z₁) (F z₂) := fun _ _ hne ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hpart : (Finset.univ : Finset (Equiv.Perm α)) = Finset.univ.biUnion F := by ext σ; simp [F]
  have hmul : Fintype.card α * #(F y) = (Fintype.card α).factorial := by
    calc Fintype.card α * #(F y) = ∑ _z : α, #(F y) := by simp
      _ = ∑ z : α, #(F z) := Finset.sum_congr rfl fun z _ ↦ (hconst z).symm
      _ = #(Finset.univ.biUnion F) := (Finset.card_biUnion fun _ _ _ _ hne ↦ hdisj hne).symm
      _ = (Fintype.card α).factorial := by rw [← hpart, Finset.card_univ, Fintype.card_perm]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.mpr ⟨x⟩).ne'
  rw [hm] at hmul ⊢
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.factorial_succ] at hmul ⊢
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 1) hmul

private lemma exists_unique_in_parts_of_isTripartitePartition {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {I₁ I₂ I₃ : Finset V}
    (hpart : IsTripartitePartition G I₁ I₂ I₃) {t : Finset V} (ht : G.IsNClique 3 t) :
    ∃ u₁ u₂ u₃ : V, u₁ ∈ I₁ ∧ u₂ ∈ I₂ ∧ u₃ ∈ I₃ ∧ t = {u₁, u₂, u₃} := by
  obtain ⟨hd12, hd13, hd23, hunion, hI1, hI2, hI3⟩ := isTripartitePartition_iff.mp hpart
  have hle1 : ∀ I : Finset V, G.IsIndepSet (I : Set V) → #(t ∩ I) ≤ 1 := fun _ hI ↦
    Finset.card_le_one.mpr fun _ hx _ hy ↦ by_contra fun hne ↦ hI (Finset.mem_inter.mp hx).2
      (Finset.mem_inter.mp hy).2 hne (ht.isClique (Finset.mem_inter.mp hx).1
        (Finset.mem_inter.mp hy).1 hne)
  have hsum : #(t ∩ I₁) + #(t ∩ I₂) + #(t ∩ I₃) = #t := by
    have hd12' : Disjoint (t ∩ I₁) (t ∩ I₂) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd12
    have hd123' : Disjoint (t ∩ I₁ ∪ t ∩ I₂) (t ∩ I₃) :=
      Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd13,
         Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd23⟩
    rw [← Finset.card_union_of_disjoint hd12', ← Finset.card_union_of_disjoint hd123']
    congr 1; ext v
    have hv := Finset.ext_iff.mp hunion v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hv
    simp only [Finset.mem_union, Finset.mem_inter]; tauto
  have hcard3 : #t = 3 := ht.card_eq
  have hc1 := hle1 I₁ hI1; have hc2 := hle1 I₂ hI2; have hc3 := hle1 I₃ hI3
  obtain ⟨u₁, hu₁⟩ := Finset.card_eq_one.mp (by omega : #(t ∩ I₁) = 1)
  obtain ⟨u₂, hu₂⟩ := Finset.card_eq_one.mp (by omega : #(t ∩ I₂) = 1)
  obtain ⟨u₃, hu₃⟩ := Finset.card_eq_one.mp (by omega : #(t ∩ I₃) = 1)
  have hu₁m : u₁ ∈ t ∩ I₁ := hu₁ ▸ Finset.mem_singleton_self u₁
  have hu₂m : u₂ ∈ t ∩ I₂ := hu₂ ▸ Finset.mem_singleton_self u₂
  have hu₃m : u₃ ∈ t ∩ I₃ := hu₃ ▸ Finset.mem_singleton_self u₃
  refine ⟨u₁, u₂, u₃, (Finset.mem_inter.mp hu₁m).2, (Finset.mem_inter.mp hu₂m).2,
    (Finset.mem_inter.mp hu₃m).2, Finset.eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_⟩
  · have hv_univ : v ∈ I₁ ∪ I₂ ∪ I₃ := hunion ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hv_univ with hv12 | hv3
    · rcases Finset.mem_union.mp hv12 with hv1 | hv2
      · simp [Finset.mem_singleton.mp (hu₁ ▸ Finset.mem_inter.mpr ⟨hv, hv1⟩)]
      · simp [Finset.mem_singleton.mp (hu₂ ▸ Finset.mem_inter.mpr ⟨hv, hv2⟩)]
    · simp [Finset.mem_singleton.mp (hu₃ ▸ Finset.mem_inter.mpr ⟨hv, hv3⟩)]
  · have hne12 : u₁ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp hd12
      (Finset.mem_inter.mp hu₁m).2 (h ▸ (Finset.mem_inter.mp hu₂m).2)
    have hne13 : u₁ ≠ u₃ := fun h ↦ Finset.disjoint_left.mp hd13
      (Finset.mem_inter.mp hu₁m).2 (h ▸ (Finset.mem_inter.mp hu₃m).2)
    have hne23 : u₂ ≠ u₃ := fun h ↦ Finset.disjoint_left.mp hd23
      (Finset.mem_inter.mp hu₂m).2 (h ▸ (Finset.mem_inter.mp hu₃m).2)
    rw [hcard3, Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]

private lemma twenty_seven_mul_le_sum_cube {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * a * b * c ≤ (a + b + c) ^ 3 := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
    mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (c - a)),
    mul_nonneg hc (sq_nonneg (a - b))]

private lemma triangleCount_le_maxPart_mul_maxEdgeDisjointTriangles {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {I₁ I₂ I₃ : Finset V}
    (hpart : IsTripartitePartition G I₁ I₂ I₃) (h32 : #I₃ ≤ #I₂) (h21 : #I₂ ≤ #I₁)
    (hc_pos : 0 < #I₃) :
    G.triangleCount ≤ #I₁ * G.maxEdgeDisjointTriangles := by
  classical
  obtain ⟨hd12, hd13, hd23, hunion, _, _, _⟩ := isTripartitePartition_iff.mp hpart
  let partOf : V → Fin 3 := fun v ↦ if v ∈ I₁ then 0 else if v ∈ I₂ then 1 else 2
  have hpart0 : ∀ {w : V}, w ∈ I₁ → partOf w = 0 := fun hw ↦ by simp [partOf, hw]
  have hpart1 : ∀ {w : V}, w ∈ I₂ → partOf w = 1 := fun {w} hw ↦ by
    simp [partOf, Finset.disjoint_right.mp hd12 hw, hw]
  have hpart2 : ∀ {w : V}, w ∈ I₃ → partOf w = 2 := fun {w} hw ↦ by
    simp [partOf, Finset.disjoint_right.mp hd13 hw, Finset.disjoint_right.mp hd23 hw]
  have hmem : ∀ w : V, w ∈ I₁ ∨ w ∈ I₂ ∨ w ∈ I₃ := fun w ↦ by
    have hw := Finset.ext_iff.mp hunion w
    simpa [Finset.mem_union, Finset.mem_univ, iff_true, or_assoc] using hw
  let G' : SimpleGraph V := SimpleGraph.comap partOf (⊤ : SimpleGraph (Fin 3))
  have hG'part : IsTripartitePartition G' I₁ I₂ I₃ := by
    rw [isTripartitePartition_iff]
    refine ⟨hd12, hd13, hd23, hunion,
      fun u hu v hv _ hadj ↦ hadj ((hpart0 hu).trans (hpart0 hv).symm),
      fun u hu v hv _ hadj ↦ hadj ((hpart1 hu).trans (hpart1 hv).symm),
      fun u hu v hv _ hadj ↦ hadj ((hpart2 hu).trans (hpart2 hv).symm)⟩
  let X : Finset V := I₂ ∪ I₃
  let H' : SimpleGraph (X : Set V) := G'.induce (X : Set V)
  have hHBipWith : H'.IsBipartiteWith {x : (X : Set V) | x.1 ∈ I₂}
      {x : (X : Set V) | x.1 ∈ I₃} := by
    refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ Finset.disjoint_left.mp hd23 hxA hxB,
      fun u v hadj ↦ ?_⟩
    change partOf u.1 ≠ partOf v.1 at hadj
    rcases Finset.mem_union.mp u.2 with hu | hu <;>
    rcases Finset.mem_union.mp v.2 with hv | hv
    · exact absurd ((hpart1 hu).trans (hpart1 hv).symm) hadj
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
    · exact absurd ((hpart2 hu).trans (hpart2 hv).symm) hadj
  have hHmax : H'.maxDegree ≤ #I₁ := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
    rcases Finset.mem_union.mp x.2 with hx | hx
    · have hle : H'.degree x ≤ #I₃ := by
        rw [← H'.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn (fun y : (X : Set V) ↦ y.1) (fun y hy ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h)
        rcases hHBipWith.mem_of_adj ((H'.mem_neighborFinset x y).mp hy) with ⟨_, hyB⟩ | ⟨hxB, _⟩
        · exact hyB
        · exact False.elim (Finset.disjoint_left.mp hd23 hx hxB)
      exact hle.trans (h32.trans h21)
    · have hle : H'.degree x ≤ #I₂ := by
        rw [← H'.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn (fun y : (X : Set V) ↦ y.1) (fun y hy ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h)
        rcases hHBipWith.mem_of_adj ((H'.mem_neighborFinset x y).mp hy) with ⟨hxA, _⟩ | ⟨_, hyA⟩
        · exact False.elim (Finset.disjoint_left.mp hd23 hxA hx)
        · exact hyA
      exact hle.trans h21
  have hchi : chromaticIndex H' ≤ #I₁ :=
    (chromaticIndex_le_maxDegree_of_isBipartite H' hHBipWith.isBipartite).trans hHmax
  have hdisjXY : Disjoint X I₁ := Finset.disjoint_union_left.mpr ⟨hd12.symm, hd13.symm⟩
  have hunionXY : X ∪ I₁ = Finset.univ := by
    rw [← hunion]; ext v; simp only [X, Finset.mem_union]; tauto
  have hadjXY : ∀ u ∈ X, ∀ v ∈ I₁, G'.Adj u v := fun u hu v hv ↦ by
    change partOf u ≠ partOf v
    rcases Finset.mem_union.mp hu with hu2 | hu3
    · simp [hpart1 hu2, hpart0 hv]
    · simp [hpart2 hu3, hpart0 hv]
  obtain ⟨P', hP', _, hP'_card⟩ :=
    exists_packing_of_complete_bipartite_join_of_chromaticIndex_le G' hdisjXY hunionXY hadjXY hchi
  have hH_edges : #I₂ * #I₃ ≤ #H'.edgeFinset := by
    let φ : I₂ × I₃ → Sym2 (X : Set V) := fun p ↦
      s(⟨p.1.1, Finset.mem_union_left _ p.1.2⟩, ⟨p.2.1, Finset.mem_union_right _ p.2.2⟩)
    have hφ_mem : ∀ p ∈ (Finset.univ : Finset (I₂ × I₃)), φ p ∈ H'.edgeFinset := fun p _ ↦ by
      rw [SimpleGraph.mem_edgeFinset]; change partOf p.1.1 ≠ partOf p.2.1
      simp [hpart1 p.1.2, hpart2 p.2.2]
    have hφ_inj : Set.InjOn φ (Finset.univ : Finset (I₂ × I₃)) := fun p _ q _ hpq ↦ by
      have hm1 : (⟨p.1.1, Finset.mem_union_left _ p.1.2⟩ : (X : Set V)) ∈ φ q :=
        hpq ▸ Sym2.mem_mk_left _ _
      have hm2 : (⟨p.2.1, Finset.mem_union_right _ p.2.2⟩ : (X : Set V)) ∈ φ q :=
        hpq ▸ Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.mp hm1 with h1 | h1
      · rcases Sym2.mem_iff.mp hm2 with h2 | h2
        · exact False.elim (Finset.disjoint_right.mp hd23 p.2.2
            (congrArg (fun z : (X : Set V) ↦ z.1) h2 ▸ q.1.2))
        · exact Prod.ext (Subtype.ext (congrArg (fun z : (X : Set V) ↦ z.1) h1))
            (Subtype.ext (congrArg (fun z : (X : Set V) ↦ z.1) h2))
      · exact False.elim (Finset.disjoint_left.mp hd23 p.1.2
          (congrArg (fun z : (X : Set V) ↦ z.1) h1 ▸ q.2.2))
    simpa [Fintype.card_prod, Fintype.card_coe] using
      Finset.card_le_card_of_injOn φ hφ_mem hφ_inj
  have hP'_bc : #I₂ * #I₃ ≤ #P' := hH_edges.trans hP'_card
  let e : (I₁ ⊕ I₂ ⊕ I₃) ≃ V :=
    { toFun := fun s ↦ match s with
        | Sum.inl x => x.1 | Sum.inr (Sum.inl y) => y.1 | Sum.inr (Sum.inr z) => z.1
      invFun := fun v ↦ if hv1 : v ∈ I₁ then Sum.inl ⟨v, hv1⟩
        else if hv2 : v ∈ I₂ then Sum.inr (Sum.inl ⟨v, hv2⟩)
        else Sum.inr (Sum.inr ⟨v, (hmem v).elim (fun h ↦ (hv1 h).elim)
          (fun h ↦ h.elim (fun h2 ↦ (hv2 h2).elim) id)⟩)
      left_inv := fun s ↦ by
        rcases s with x | y | z
        · simp [x.2]
        · simp [Finset.disjoint_right.mp hd12 y.2, y.2]
        · simp [Finset.disjoint_right.mp hd13 z.2, Finset.disjoint_right.mp hd23 z.2]
      right_inv := fun v ↦ by
        by_cases hv1 : v ∈ I₁
        · simp [hv1]
        · by_cases hv2 : v ∈ I₂ <;> simp [hv1, hv2] }
  let combine : Equiv.Perm I₁ × Equiv.Perm I₂ × Equiv.Perm I₃ → Equiv.Perm V :=
    fun σ ↦ e.permCongr (σ.1.sumCongr (σ.2.1.sumCongr σ.2.2))
  have hcomb_inj : Function.Injective combine := fun σ₁ σ₂ h ↦ by
    have hs := e.permCongr.injective h
    refine Prod.ext (by ext x; simpa using DFunLike.congr_fun hs (Sum.inl x)) (Prod.ext
      (by ext y; simpa using DFunLike.congr_fun hs (Sum.inr (Sum.inl y)))
      (by ext z; simpa using DFunLike.congr_fun hs (Sum.inr (Sum.inr z))))
  have hcomb_apply1 : ∀ σ (x : I₁), combine σ x.1 = (σ.1 x).1 := fun σ x ↦ by
    change e ((σ.1.sumCongr (σ.2.1.sumCongr σ.2.2)) (e.symm x.1)) = _
    rw [show e.symm x.1 = Sum.inl x by simp [e, x.2]]; rfl
  have hcomb_apply2 : ∀ σ (y : I₂), combine σ y.1 = (σ.2.1 y).1 := fun σ y ↦ by
    change e ((σ.1.sumCongr (σ.2.1.sumCongr σ.2.2)) (e.symm y.1)) = _
    rw [show e.symm y.1 = Sum.inr (Sum.inl y) by
      simp [e, Finset.disjoint_right.mp hd12 y.2, y.2]]; rfl
  have hcomb_apply3 : ∀ σ (z : I₃), combine σ z.1 = (σ.2.2 z).1 := fun σ z ↦ by
    change e ((σ.1.sumCongr (σ.2.1.sumCongr σ.2.2)) (e.symm z.1)) = _
    rw [show e.symm z.1 = Sum.inr (Sum.inr z) by
      simp [e, Finset.disjoint_right.mp hd13 z.2, Finset.disjoint_right.mp hd23 z.2]]; rfl
  let perms : Finset (Equiv.Perm V) :=
    (Finset.univ : Finset (Equiv.Perm I₁ × Equiv.Perm I₂ × Equiv.Perm I₃)).map
      ⟨combine, hcomb_inj⟩
  have hperms_card : #perms = (#I₁).factorial * (#I₂).factorial * (#I₃).factorial := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_perm, Fintype.card_perm, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_coe, mul_assoc]
  have hpair_count : ∀ t ∈ G.cliqueFinset 3, ∀ t' ∈ P',
      #(perms.filter fun π ↦ t = t'.map π.toEmbedding) =
        (#I₁ - 1).factorial * (#I₂ - 1).factorial * (#I₃ - 1).factorial := by
    intro t ht t' ht'
    obtain ⟨u₁, u₂, u₃, hu1, hu2, hu3, rfl⟩ := exists_unique_in_parts_of_isTripartitePartition
      hpart (SimpleGraph.mem_cliqueFinset_iff.mp ht)
    obtain ⟨v₁, v₂, v₃, hv1, hv2, hv3, rfl⟩ := exists_unique_in_parts_of_isTripartitePartition
      hG'part (hP'.isNClique ht')
    let S₁ : Finset (Equiv.Perm I₁) := Finset.univ.filter fun σ₁ ↦ σ₁ ⟨v₁, hv1⟩ = ⟨u₁, hu1⟩
    let S₂ : Finset (Equiv.Perm I₂) := Finset.univ.filter fun σ₂ ↦ σ₂ ⟨v₂, hv2⟩ = ⟨u₂, hu2⟩
    let S₃ : Finset (Equiv.Perm I₃) := Finset.univ.filter fun σ₃ ↦ σ₃ ⟨v₃, hv3⟩ = ⟨u₃, hu3⟩
    have hmap_eq : ∀ σ : Equiv.Perm I₁ × Equiv.Perm I₂ × Equiv.Perm I₃,
        ({u₁, u₂, u₃} : Finset V) = ({v₁, v₂, v₃} : Finset V).map (combine σ).toEmbedding ↔
          σ ∈ S₁ ×ˢ S₂ ×ˢ S₃ := fun σ ↦ by
      have hmap : ({v₁, v₂, v₃} : Finset V).map (combine σ).toEmbedding =
          {(σ.1 ⟨v₁, hv1⟩).1, (σ.2.1 ⟨v₂, hv2⟩).1, (σ.2.2 ⟨v₃, hv3⟩).1} := by
        simp [Finset.map_insert, Finset.map_singleton, hcomb_apply1 σ ⟨v₁, hv1⟩,
          hcomb_apply2 σ ⟨v₂, hv2⟩, hcomb_apply3 σ ⟨v₃, hv3⟩]
      rw [hmap]; constructor
      · intro heq
        have h1m : (σ.1 ⟨v₁, hv1⟩).1 ∈ ({u₁, u₂, u₃} : Finset V) := by rw [heq]; simp
        have h2m : (σ.2.1 ⟨v₂, hv2⟩).1 ∈ ({u₁, u₂, u₃} : Finset V) := by rw [heq]; simp
        have h3m : (σ.2.2 ⟨v₃, hv3⟩).1 ∈ ({u₁, u₂, u₃} : Finset V) := by rw [heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m h3m
        have h1e : (σ.1 ⟨v₁, hv1⟩).1 = u₁ := h1m.elim id fun h ↦ h.elim
          (fun h2 ↦ False.elim (Finset.disjoint_left.mp hd12 (σ.1 ⟨v₁, hv1⟩).2 (h2 ▸ hu2)))
          (fun h3 ↦ False.elim (Finset.disjoint_left.mp hd13 (σ.1 ⟨v₁, hv1⟩).2 (h3 ▸ hu3)))
        have h2e : (σ.2.1 ⟨v₂, hv2⟩).1 = u₂ := h2m.elim
          (fun h1 ↦ False.elim (Finset.disjoint_right.mp hd12 (σ.2.1 ⟨v₂, hv2⟩).2 (h1 ▸ hu1)))
          fun h ↦ h.elim id
            (fun h3 ↦ False.elim (Finset.disjoint_left.mp hd23 (σ.2.1 ⟨v₂, hv2⟩).2 (h3 ▸ hu3)))
        have h3e : (σ.2.2 ⟨v₃, hv3⟩).1 = u₃ := h3m.elim
          (fun h1 ↦ False.elim (Finset.disjoint_right.mp hd13 (σ.2.2 ⟨v₃, hv3⟩).2 (h1 ▸ hu1)))
          fun h ↦ h.elim
            (fun h2 ↦ False.elim (Finset.disjoint_right.mp hd23 (σ.2.2 ⟨v₃, hv3⟩).2 (h2 ▸ hu2)))
            id
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext h1e⟩,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext h2e⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext h3e⟩⟩⟩
      · intro hmσ
        rcases Finset.mem_product.mp hmσ with ⟨hσ1, hσ23⟩
        rcases Finset.mem_product.mp hσ23 with ⟨hσ2, hσ3⟩
        rw [congrArg Subtype.val (Finset.mem_filter.mp hσ1).2,
          congrArg Subtype.val (Finset.mem_filter.mp hσ2).2,
          congrArg Subtype.val (Finset.mem_filter.mp hσ3).2]
    have hcard_eq : #(perms.filter fun π ↦
        ({u₁, u₂, u₃} : Finset V) = ({v₁, v₂, v₃} : Finset V).map π.toEmbedding) =
        #(S₁ ×ˢ S₂ ×ˢ S₃) := by
      refine (Finset.card_bij (fun σ _ ↦ combine σ) (fun σ hσ ↦ ?_)
        (fun _ _ _ _ h ↦ hcomb_inj h) (fun π hπ ↦ ?_)).symm
      · simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, perms]
        exact ⟨⟨σ, rfl⟩, (hmap_eq σ).mpr hσ⟩
      · obtain ⟨hmπ, heπ⟩ := Finset.mem_filter.mp hπ
        obtain ⟨σ, _, rfl⟩ := Finset.mem_map.mp hmπ
        exact ⟨σ, (hmap_eq σ).mp heπ, rfl⟩
    rw [hcard_eq, Finset.card_product, Finset.card_product, mul_assoc]
    have c1 : #S₁ = (#I₁ - 1).factorial := by
      simpa [S₁, Fintype.card_coe] using
        card_perm_filter_eq_factorial_pred (⟨v₁, hv1⟩ : I₁) ⟨u₁, hu1⟩
    have c2 : #S₂ = (#I₂ - 1).factorial := by
      simpa [S₂, Fintype.card_coe] using
        card_perm_filter_eq_factorial_pred (⟨v₂, hv2⟩ : I₂) ⟨u₂, hu2⟩
    have c3 : #S₃ = (#I₃ - 1).factorial := by
      simpa [S₃, Fintype.card_coe] using
        card_perm_filter_eq_factorial_pred (⟨v₃, hv3⟩ : I₃) ⟨u₃, hu3⟩
    rw [c1, c2, c3, ← mul_assoc]
  have hperm_bound := perm_sum_le_mul_maxEdgeDisjointTriangles G G' Subset.rfl hP' perms
  have hsum_eval : (∑ t ∈ G.cliqueFinset 3, ∑ t' ∈ P',
      #(perms.filter fun π ↦ t = t'.map π.toEmbedding)) =
      G.triangleCount * #P' *
        ((#I₁ - 1).factorial * (#I₂ - 1).factorial * (#I₃ - 1).factorial) := by
    calc (∑ t ∈ G.cliqueFinset 3, ∑ t' ∈ P', #(perms.filter fun π ↦ t = t'.map π.toEmbedding))
        = ∑ t ∈ G.cliqueFinset 3, ∑ _t' ∈ P',
            ((#I₁ - 1).factorial * (#I₂ - 1).factorial * (#I₃ - 1).factorial) :=
          Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun t' ht' ↦
            hpair_count t ht t' ht'
      _ = G.triangleCount * #P' *
            ((#I₁ - 1).factorial * (#I₂ - 1).factorial * (#I₃ - 1).factorial) := by
          rw [G.triangleCount_def]; simp [mul_assoc]
  rw [hsum_eval] at hperm_bound
  have ha_pos : 0 < #I₁ := lt_of_lt_of_le hc_pos (h32.trans h21)
  have hb_pos : 0 < #I₂ := lt_of_lt_of_le hc_pos h32
  have hfac : ∀ {k : ℕ}, 0 < k → k.factorial = k * (k - 1).factorial := fun hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; simp [Nat.factorial_succ]
  let F := (#I₁ - 1).factorial * (#I₂ - 1).factorial * (#I₃ - 1).factorial
  have hbound_F : G.triangleCount * #P' * F ≤
      (#I₁ * #I₂ * #I₃ * G.maxEdgeDisjointTriangles) * F := calc
    G.triangleCount * #P' * F ≤ #perms * G.maxEdgeDisjointTriangles := hperm_bound
    _ = (#I₁).factorial * (#I₂).factorial * (#I₃).factorial * G.maxEdgeDisjointTriangles := by
        rw [hperms_card]
    _ = (#I₁ * #I₂ * #I₃ * G.maxEdgeDisjointTriangles) * F := by
        rw [hfac ha_pos, hfac hb_pos, hfac hc_pos]; dsimp [F]; ring
  have hcancel_F := Nat.le_of_mul_le_mul_right hbound_F
    (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
  have hcancel_bc : G.triangleCount * (#I₂ * #I₃) ≤
      (#I₁ * G.maxEdgeDisjointTriangles) * (#I₂ * #I₃) := calc
    G.triangleCount * (#I₂ * #I₃) ≤ G.triangleCount * #P' := Nat.mul_le_mul_left _ hP'_bc
    _ ≤ #I₁ * #I₂ * #I₃ * G.maxEdgeDisjointTriangles := hcancel_F
    _ = (#I₁ * G.maxEdgeDisjointTriangles) * (#I₂ * #I₃) := by ring
  exact Nat.le_of_mul_le_mul_right hcancel_bc (mul_pos hb_pos hc_pos)

end TripartiteHelpers

/-! ### Dense tripartite theorems (Theorem 12, Corollary 13, and minimum-degree bounds) -/

section MainResults

/-- **Theorem 12 (`\label{thm:3partite}`)**: every tripartite graph `G = (I₁, I₂, I₃, E(G))` with
`n = Fintype.card V` vertices and `m = #G.edgeFinset > n² / 4` edges satisfies
`τ(G) ≤ (n² / (3 * (4 * m - n²))) * ν(G)`. -/
theorem minTriangleHitting_le_dense_tripartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I₁ I₂ I₃ : Finset V}
    (hpart : IsTripartitePartition G I₁ I₂ I₃)
    (hdense : (Fintype.card V : ℝ) ^ 2 / 4 < (#G.edgeFinset : ℝ)) :
    (G.minTriangleHitting : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 / (3 * (4 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) ^ 2)) *
        (G.maxEdgeDisjointTriangles : ℝ) := by
  classical
  obtain ⟨J₁, J₂, J₃, hJpart, h32, h21⟩ := hpart.exists_sorted
  obtain ⟨hd12, hd13, hd23, hunion, hI1, hI2, hI3⟩ := isTripartitePartition_iff.mp hJpart
  have hsum_card : #J₁ + #J₂ + #J₃ = Fintype.card V := hJpart.card_sum_eq
  have hc_pos : 0 < #J₃ := by
    by_contra! hc0
    have hJ3_empty : J₃ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc0)
    have hJ12_bip : IsBipartitePartition G J₁ J₂ := by
      rw [isBipartitePartition_iff]
      exact ⟨hd12, by simpa [hJ3_empty] using hunion, hI1, hI2⟩
    have hm_le := card_edgeFinset_le_mul_of_isBipartitePartition G hJ12_bip
    have hsq : 4 * (#J₁ * #J₂) ≤ (#J₁ + #J₂) ^ 2 := by
      zify; nlinarith [sq_nonneg ((#J₁ : ℤ) - #J₂)]
    have hn : #J₁ + #J₂ = Fintype.card V := by
      simpa [Nat.eq_zero_of_le_zero hc0] using hsum_card
    rw [hn] at hsq
    have hm_real : 4 * (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
      exact_mod_cast (by omega : 4 * #G.edgeFinset ≤ Fintype.card V ^ 2)
    linarith
  have htri_le := triangleCount_le_maxPart_mul_maxEdgeDisjointTriangles G hJpart h32 h21 hc_pos
  have hnsb : Fintype.card V * (4 * #G.edgeFinset) ≤
      Fintype.card V ^ 3 + 9 * G.triangleCount := by
    have h := G.nordhaus_stewart_bollobas_nat; linarith
  have hτ_le : G.minTriangleHitting ≤ #J₂ * #J₃ := by
    let F : Finset (Sym2 V) := (J₂ ×ˢ J₃).image fun p ↦ s(p.1, p.2)
    let H : SimpleGraph V := G.deleteEdges (F : Set (Sym2 V))
    have hbw : H.IsBipartiteWith (J₁ : Set V) ((J₂ ∪ J₃ : Finset V) : Set V) := by
      refine ⟨Finset.disjoint_coe.mpr (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
        fun u v hadj ↦ ?_⟩
      have hadjG : G.Adj u v := SimpleGraph.deleteEdges_le _ hadj
      have hnotF : s(u, v) ∉ (F : Set (Sym2 V)) := by
        intro hmem
        have hadj' : (G.deleteEdges (F : Set (Sym2 V))).Adj u v := hadj
        rw [SimpleGraph.deleteEdges_adj] at hadj'
        exact hadj'.2 hmem
      have hmem : ∀ w : V, w ∈ J₁ ∨ w ∈ J₂ ∨ w ∈ J₃ := fun w ↦ by
        have hw := Finset.ext_iff.mp hunion w
        simpa [Finset.mem_union, Finset.mem_univ, iff_true, or_assoc] using hw
      rcases hmem u with hu | hu | hu <;> rcases hmem v with hv | hv | hv
      · exact absurd hadjG (hI1 hu hv hadjG.ne)
      · exact Or.inl ⟨hu, Finset.mem_coe.mpr (Finset.mem_union_left _ hv)⟩
      · exact Or.inl ⟨hu, Finset.mem_coe.mpr (Finset.mem_union_right _ hv)⟩
      · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ hu), hv⟩
      · exact absurd hadjG (hI2 hu hv hadjG.ne)
      · exact False.elim (hnotF (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)))
      · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_union_right _ hu), hv⟩
      · exact False.elim (hnotF (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr ⟨hv, hu⟩, Sym2.eq_swap⟩)))
      · exact absurd hadjG (hI3 hu hv hadjG.ne)
    calc G.minTriangleHitting ≤ #F :=
          SimpleGraph.minTriangleHitting_le_card_of_cliqueFree_deleteEdges
            (hbw.isBipartite.cliqueFree (by decide : 2 < 3))
      _ ≤ #(J₂ ×ˢ J₃) := Finset.card_image_le
      _ = #J₂ * #J₃ := Finset.card_product J₂ J₃
  set n : ℝ := (Fintype.card V : ℝ); set m : ℝ := (#G.edgeFinset : ℝ)
  set a : ℝ := (#J₁ : ℝ); set b : ℝ := (#J₂ : ℝ); set c : ℝ := (#J₃ : ℝ)
  set τ : ℝ := (G.minTriangleHitting : ℝ); set ν : ℝ := (G.maxEdgeDisjointTriangles : ℝ)
  have ha0 : 0 ≤ a := Nat.cast_nonneg _; have hb0 : 0 ≤ b := Nat.cast_nonneg _
  have hc0 : 0 ≤ c := Nat.cast_nonneg _; have hν0 : 0 ≤ ν := Nat.cast_nonneg _
  have hn_eq : a + b + c = n := by dsimp [a, b, c, n]; exact_mod_cast hsum_card
  have hc_posR : 0 < c := Nat.cast_pos.mpr hc_pos
  have hn_pos : 0 < n := by linarith
  have hden_pos : 0 < 4 * m - n ^ 2 := by linarith
  have hnsbR : n * (4 * m - n ^ 2) ≤ 9 * (G.triangleCount : ℝ) := by
    have h1 : n * (4 * m) ≤ n ^ 3 + 9 * (G.triangleCount : ℝ) := by
      dsimp [n, m]; exact_mod_cast hnsb
    linarith
  have htriR : (G.triangleCount : ℝ) ≤ a * ν := by dsimp [a, ν]; exact_mod_cast htri_le
  have hτR : τ ≤ b * c := by dsimp [τ, b, c]; exact_mod_cast hτ_le
  have hamgm : 27 * a * b * c ≤ n ^ 3 := by
    rw [← hn_eq]; exact twenty_seven_mul_le_sum_cube ha0 hb0 hc0
  have hτ_mul : τ * (3 * (4 * m - n ^ 2)) ≤ n ^ 2 * ν := by
    have h1 : 9 * τ ≤ 9 * (b * c) := by linarith
    have h2 : n * (4 * m - n ^ 2) ≤ 9 * a * ν := by linarith
    have h3 := mul_le_mul h2 h1 (by positivity) (by positivity)
    have h4 : (9 * a * ν) * (9 * (b * c)) = 3 * (27 * a * b * c) * ν := by ring
    have h5 : 3 * (27 * a * b * c) * ν ≤ 3 * n ^ 3 * ν := by gcongr
    have h6 : 3 * n * (τ * (3 * (4 * m - n ^ 2))) ≤ 3 * n * (n ^ 2 * ν) := by
      calc 3 * n * (τ * (3 * (4 * m - n ^ 2))) = (n * (4 * m - n ^ 2)) * (9 * τ) := by ring
        _ ≤ (9 * a * ν) * (9 * (b * c)) := h3
        _ = 3 * (27 * a * b * c) * ν := h4
        _ ≤ 3 * n ^ 3 * ν := h5
        _ = 3 * n * (n ^ 2 * ν) := by ring
    exact le_of_mul_le_mul_left h6 (by positivity : 0 < 3 * n)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 3 * (4 * m - n ^ 2))]
  exact hτ_mul

/-- Statement of Theorem 12 using `IsKLGraph G 0 3` directly. -/
theorem minTriangleHitting_le_dense_tripartite_of_isKLGraph {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsKLGraph G 0 3)
    (hdense : (Fintype.card V : ℝ) ^ 2 / 4 < (#G.edgeFinset : ℝ)) :
    (G.minTriangleHitting : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 / (3 * (4 * (#G.edgeFinset : ℝ) - (Fintype.card V : ℝ) ^ 2)) *
        (G.maxEdgeDisjointTriangles : ℝ) := by
  obtain ⟨X, hX⟩ := isKLGraph_iff.mp hG
  have hpart : IsTripartitePartition G (X 0) (X 1) (X 2) := by
    rw [isTripartitePartition_def]; convert hX using 1; ext i; fin_cases i <;> rfl
  exact minTriangleHitting_le_dense_tripartite G hpart hdense

/-- **Corollary 13 (`3partite.tex`, lines 41–43), parametric form**: for any `α > 0`, every
tripartite graph `G` with `((1 + 3 * α) / (12 * α)) * n² < m` satisfies `τ(G) < α * ν(G)`. -/
theorem minTriangleHitting_lt_mul_of_dense_tripartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I₁ I₂ I₃ : Finset V}
    (hpart : IsTripartitePartition G I₁ I₂ I₃) {α : ℝ} (hα : 0 < α)
    (hdense : (1 + 3 * α) / (12 * α) * (Fintype.card V : ℝ) ^ 2 < (#G.edgeFinset : ℝ)) :
    (G.minTriangleHitting : ℝ) < α * (G.maxEdgeDisjointTriangles : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ); set m : ℝ := (#G.edgeFinset : ℝ)
  have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
  have h1_4_lt : n ^ 2 / 4 < m := by
    have hcoeff : (1 : ℝ) / 4 < (1 + 3 * α) / (12 * α) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    have hn2 : 0 ≤ n ^ 2 := sq_nonneg n
    nlinarith
  have hn_pos : 0 < n := by
    by_contra! hn0
    have hn_eq0 : n = 0 := le_antisymm hn0 (Nat.cast_nonneg _)
    have hV0 : Fintype.card V = 0 :=
      Nat.cast_injective (by simpa [n] using hn_eq0 : ((Fintype.card V : ℕ) : ℝ) = ((0 : ℕ) : ℝ))
    have _ : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    have hm0 : #G.edgeFinset = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
    have hm_eq0 : m = 0 := by simp [m, hm0]
    rw [hn_eq0, hm_eq0] at h1_4_lt; norm_num at h1_4_lt
  have hthm12 := minTriangleHitting_le_dense_tripartite G hpart h1_4_lt
  have hcoeff_lt : n ^ 2 / (3 * (4 * m - n ^ 2)) < α := by
    rw [div_lt_iff₀ (by linarith : 0 < 3 * (4 * m - n ^ 2))]
    have hmul : (1 + 3 * α) * n ^ 2 < 12 * α * m := by
      rwa [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 12 * α), mul_comm m (12 * α)] at
        hdense
    linarith
  have htri_pos : ¬ G.CliqueFree 3 := fun hcf ↦ by
    have h0 : G.triangleCount = 0 := G.triangleCount_eq_zero_iff.mpr hcf
    have hnsb : Fintype.card V * (4 * #G.edgeFinset) ≤ Fintype.card V ^ 3 := by
      have h := G.nordhaus_stewart_bollobas_nat; rw [h0, mul_zero, add_zero] at h; linarith
    have hnsbR : n * (4 * m) ≤ n ^ 3 := by dsimp [n, m]; exact_mod_cast hnsb
    have h4m : 4 * m ≤ n ^ 2 := by nlinarith
    linarith
  have hν_pos : (0 : ℝ) < (G.maxEdgeDisjointTriangles : ℝ) := by
    exact_mod_cast
      Nat.pos_of_ne_zero (fun h ↦ htri_pos (G.maxEdgeDisjointTriangles_eq_zero_iff.mp h))
  exact lt_of_le_of_lt hthm12 (mul_lt_mul_of_pos_right hcoeff_lt hν_pos)

/-- **Corollary 13 (`3partite.tex`, line 42), specialization `α = 28 / 15`**: every tripartite
graph `G` with `(33 / 112) * n² < m` satisfies `τ(G) < (28 / 15) * ν(G)`. -/
theorem minTriangleHitting_lt_twentyeight_fifteenths_of_dense_tripartite {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {I₁ I₂ I₃ : Finset V}
    (hpart : IsTripartitePartition G I₁ I₂ I₃)
    (hdense : (33 / 112 : ℝ) * (Fintype.card V : ℝ) ^ 2 < (#G.edgeFinset : ℝ)) :
    (G.minTriangleHitting : ℝ) < (28 / 15 : ℝ) * (G.maxEdgeDisjointTriangles : ℝ) := by
  refine minTriangleHitting_lt_mul_of_dense_tripartite
    G hpart (by norm_num : (0 : ℝ) < 28 / 15) ?_
  convert hdense using 2; norm_num

/-- **Abstract tripartite bound (`main.tex`, line 130)**: every nonempty tripartite graph `G` with
`(33 / 56) * n < δ(G)` satisfies `τ(G) < (28 / 15) * ν(G)`. -/
theorem minTriangleHitting_lt_twentyeight_fifteenths_of_minDegree_gt {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {I₁ I₂ I₃ : Finset V}
    (hpart : IsTripartitePartition G I₁ I₂ I₃)
    (hdeg : (33 / 56 : ℝ) * (Fintype.card V : ℝ) < (G.minDegree : ℝ)) :
    (G.minTriangleHitting : ℝ) < (28 / 15 : ℝ) * (G.maxEdgeDisjointTriangles : ℝ) := by
  refine minTriangleHitting_lt_twentyeight_fifteenths_of_dense_tripartite G hpart ?_
  have hsum : Fintype.card V * G.minDegree ≤ 2 * #G.edgeFinset := calc
    Fintype.card V * G.minDegree = ∑ _v : V, G.minDegree := by simp
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ G.minDegree_le_degree v
    _ = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have hsumR : (Fintype.card V : ℝ) * (G.minDegree : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast hsum
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : (33 / 56 : ℝ) * (Fintype.card V : ℝ) ^ 2 <
      (Fintype.card V : ℝ) * (G.minDegree : ℝ) := by nlinarith
  linarith

/-- **Minimum-degree `0.59n` form (`intro.tex`, line 31, valid `28/15` bound)**: every nonempty
tripartite graph `G` with `0.59 * n ≤ δ(G)` satisfies `τ(G) < (28 / 15) * ν(G)`. -/
theorem minTriangleHitting_lt_twentyeight_fifteenths_of_minDegree_ge_59_100 {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {I₁ I₂ I₃ : Finset V} (hpart : IsTripartitePartition G I₁ I₂ I₃)
    (hdeg : (59 / 100 : ℝ) * (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ)) :
    (G.minTriangleHitting : ℝ) < (28 / 15 : ℝ) * (G.maxEdgeDisjointTriangles : ℝ) := by
  refine minTriangleHitting_lt_twentyeight_fifteenths_of_minDegree_gt G hpart ?_
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  linarith [mul_lt_mul_of_pos_right (by norm_num : (33 / 56 : ℝ) < 59 / 100) hn_pos]

end MainResults

/-! ### Counterexample to the `intro.tex` `< 1.8 * ν(G)` implication -/

section Counterexample

private def gapBipartite (x y : Fin 22) : Bool :=
  if x.1 < 11 then y.1 < 11 && (y.1 == x.1 || y.1 == (x.1 + 1) % 11)
  else if y.1 < 11 then y.1 == x.1 - 11
  else y.1 - 11 == x.1 - 11 || y.1 - 11 == ((x.1 - 11) + 1) % 11

private lemma gapBipartite_row_card (x : Fin 22) :
    #(Finset.univ.filter fun y : Fin 22 ↦ gapBipartite x y = true) =
      if x.1 < 11 then 2 else 3 := by revert x; decide

private lemma gapBipartite_col_card (y : Fin 22) :
    #(Finset.univ.filter fun x : Fin 22 ↦ gapBipartite x y = true) =
      if y.1 < 11 then 3 else 2 := by revert y; decide

/-- A `39`-regular tripartite graph on `Fin 22 × Fin 3` (`n = 66` vertices, `m = 1287` edges,
minimum degree `39 ≥ 0.59 * 66`) serving as a counterexample to the `intro.tex:31` claim that
Theorem 12 yields `< 1.8 * ν(G)` whenever `δ(G) ≥ 0.59n`. -/
def completeTripartite66 : SimpleGraph (Fin 22 × Fin 3) where
  Adj u v :=
    (v.2 = u.2 + 1 ∧
      (if u.1.1 < 11 then v.1.1 < 11 && (v.1.1 == u.1.1 || v.1.1 == (u.1.1 + 1) % 11)
      else if v.1.1 < 11 then v.1.1 == u.1.1 - 11
      else v.1.1 - 11 == u.1.1 - 11 || v.1.1 - 11 == ((u.1.1 - 11) + 1) % 11) = false) ∨
    (u.2 = v.2 + 1 ∧
      (if v.1.1 < 11 then u.1.1 < 11 && (u.1.1 == v.1.1 || u.1.1 == (v.1.1 + 1) % 11)
      else if u.1.1 < 11 then u.1.1 == v.1.1 - 11
      else u.1.1 - 11 == v.1.1 - 11 || u.1.1 - 11 == ((v.1.1 - 11) + 1) % 11) = false)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    · have : (0 : Fin 3) = 1 := by simpa using congrArg (· - u.2) h1
      exact absurd this (by decide)⟩

/-- Adjacency characterization for `completeTripartite66`. -/
@[simp, grind =]
theorem completeTripartite66_adj_iff (u v : Fin 22 × Fin 3) :
    completeTripartite66.Adj u v ↔
      (v.2 = u.2 + 1 ∧
        (if u.1.1 < 11 then v.1.1 < 11 && (v.1.1 == u.1.1 || v.1.1 == (u.1.1 + 1) % 11)
        else if v.1.1 < 11 then v.1.1 == u.1.1 - 11
        else v.1.1 - 11 == u.1.1 - 11 || v.1.1 - 11 == ((u.1.1 - 11) + 1) % 11) = false) ∨
      (u.2 = v.2 + 1 ∧
        (if v.1.1 < 11 then u.1.1 < 11 && (u.1.1 == v.1.1 || u.1.1 == (v.1.1 + 1) % 11)
        else if u.1.1 < 11 then u.1.1 == v.1.1 - 11
        else u.1.1 - 11 == v.1.1 - 11 || u.1.1 - 11 == ((v.1.1 - 11) + 1) % 11) = false) :=
  Iff.rfl

private lemma completeTripartite66_adj_iff_gap (u v : Fin 22 × Fin 3) :
    completeTripartite66.Adj u v ↔
      (v.2 = u.2 + 1 ∧ gapBipartite u.1 v.1 = false) ∨
        (u.2 = v.2 + 1 ∧ gapBipartite v.1 u.1 = false) := by
  rw [completeTripartite66_adj_iff]; rfl

instance instDecidableAdjCompleteTripartite66 : DecidableRel completeTripartite66.Adj :=
  fun u v ↦ decidable_of_iff' _ (completeTripartite66_adj_iff u v)

/-- `completeTripartite66` is tripartite with three balanced parts of size `22`. -/
theorem completeTripartite66_isTripartitePartition :
    IsTripartitePartition completeTripartite66
      (Finset.univ.filter fun v : Fin 22 × Fin 3 ↦ v.2 = 0)
      (Finset.univ.filter fun v : Fin 22 × Fin 3 ↦ v.2 = 1)
      (Finset.univ.filter fun v : Fin 22 × Fin 3 ↦ v.2 = 2) := by
  rw [isTripartitePartition_iff]
  have hdisj : ∀ a b : Fin 3, a ≠ b →
      Disjoint (Finset.univ.filter fun v : Fin 22 × Fin 3 ↦ v.2 = a)
        (Finset.univ.filter fun v : Fin 22 × Fin 3 ↦ v.2 = b) := fun _ _ hab ↦
    Finset.disjoint_left.mpr fun _ ha hb ↦
      hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
  have hindep : ∀ a : Fin 3, completeTripartite66.IsIndepSet
      ((Finset.univ.filter fun v : Fin 22 × Fin 3 ↦ v.2 = a) : Set (Fin 22 × Fin 3)) :=
    fun a _ hu _ hv _ hadj ↦ by
      rw [completeTripartite66_adj_iff_gap] at hadj
      rcases hadj with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2] at h <;>
        · have : (0 : Fin 3) = 1 := by simpa using congrArg (· - a) h
          exact absurd this (by decide)
  refine ⟨hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 1 2 (by decide), ?_,
    hindep 0, hindep 1, hindep 2⟩
  ext ⟨_, c⟩
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  fin_cases c <;> simp

/-- Every vertex in `completeTripartite66` has degree `39`. -/
theorem completeTripartite66_degree (u : Fin 22 × Fin 3) :
    completeTripartite66.degree u = 39 := by
  rw [← completeTripartite66.card_neighborFinset_eq_degree]
  let S₁ : Finset (Fin 22 × Fin 3) :=
    (Finset.univ.filter fun y : Fin 22 ↦ gapBipartite u.1 y = false).map
      ⟨fun y ↦ (y, u.2 + 1), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  let S₂ : Finset (Fin 22 × Fin 3) :=
    (Finset.univ.filter fun y : Fin 22 ↦ gapBipartite y u.1 = false).map
      ⟨fun y ↦ (y, u.2 + 2), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hplus1_eq : ∀ c : Fin 3, u.2 = c + 1 ↔ c = u.2 + 2 := by
    rcases u with ⟨_, cu⟩; intro c; change cu = c + 1 ↔ c = cu + 2
    fin_cases cu <;> fin_cases c <;> decide
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ hw1 hw2 ↦ by
    rcases Finset.mem_map.mp hw1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hw2 with ⟨_, _, heq⟩
    exact (fun h ↦ absurd (add_left_cancel h) (by decide : (1 : Fin 3) ≠ 2))
      (congrArg Prod.snd heq).symm
  have hnei : completeTripartite66.neighborFinset u = S₁ ∪ S₂ := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, completeTripartite66_adj_iff_gap, Finset.mem_union]
    simp only [S₁, S₂, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hc, hgap⟩ | ⟨hc, hgap⟩)
      · exact Or.inl ⟨w.1, hgap, Prod.ext rfl hc.symm⟩
      · exact Or.inr ⟨w.1, hgap, Prod.ext rfl ((hplus1_eq w.2).mp hc).symm⟩
    · rintro (⟨y, hgap, rfl⟩ | ⟨y, hgap, rfl⟩)
      · exact Or.inl ⟨rfl, hgap⟩
      · exact Or.inr ⟨(hplus1_eq (u.2 + 2)).mpr rfl, hgap⟩
  have hcomp_row : #(Finset.univ.filter fun y : Fin 22 ↦ gapBipartite u.1 y = false) =
      22 - if u.1.1 < 11 then 2 else 3 := by
    have hnot : (Finset.univ.filter fun y : Fin 22 ↦ ¬ (gapBipartite u.1 y = true)) =
        Finset.univ.filter fun y : Fin 22 ↦ gapBipartite u.1 y = false := by ext y; simp
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 22)))
      (p := fun y ↦ gapBipartite u.1 y = true)
    rw [hnot, Finset.card_univ, Fintype.card_fin, gapBipartite_row_card] at hsum; omega
  have hcomp_col : #(Finset.univ.filter fun y : Fin 22 ↦ gapBipartite y u.1 = false) =
      22 - if u.1.1 < 11 then 3 else 2 := by
    have hnot : (Finset.univ.filter fun y : Fin 22 ↦ ¬ (gapBipartite y u.1 = true)) =
        Finset.univ.filter fun y : Fin 22 ↦ gapBipartite y u.1 = false := by ext y; simp
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 22)))
      (p := fun y ↦ gapBipartite y u.1 = true)
    rw [hnot, Finset.card_univ, Fintype.card_fin, gapBipartite_col_card] at hsum; omega
  rw [hnei, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    hcomp_row, hcomp_col]
  split_ifs <;> decide

/-- `completeTripartite66` has minimum degree `39`. -/
theorem completeTripartite66_minDegree : completeTripartite66.minDegree = 39 := by
  refine le_antisymm ?_ (SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun v ↦
    (completeTripartite66_degree v).ge)
  simpa [completeTripartite66_degree (0, 0)] using completeTripartite66.minDegree_le_degree (0, 0)

/-- `completeTripartite66` has `1287` edges. -/
theorem completeTripartite66_card_edgeFinset : #completeTripartite66.edgeFinset = 1287 := by
  have hsum := completeTripartite66.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ _v : Fin 22 × Fin 3, completeTripartite66.degree _v = 66 * 39 := by
    calc ∑ v : Fin 22 × Fin 3, completeTripartite66.degree v
        = ∑ _v : Fin 22 × Fin 3, 39 :=
          Finset.sum_congr rfl fun v _ ↦ completeTripartite66_degree v
      _ = 66 * 39 := by simp [Fintype.card_prod]
  omega

/-- Counterexample to the introduction summary (`intro.tex`, line 31): `completeTripartite66` is a
`66`-vertex tripartite graph with `δ = 39 ≥ 0.59 * 66` and `m = 1287` edges (`m > n² / 4`), yet the
Theorem 12 coefficient `n² / (3 * (4 * m - n²)) = 11 / 6` strictly exceeds `9 / 5 = 1.8`. -/
theorem completeTripartite66_tripartite_counterexample :
    IsTripartitePartition completeTripartite66
      (Finset.univ.filter fun v : Fin 22 × Fin 3 ↦ v.2 = 0)
      (Finset.univ.filter fun v : Fin 22 × Fin 3 ↦ v.2 = 1)
      (Finset.univ.filter fun v : Fin 22 × Fin 3 ↦ v.2 = 2) ∧
    Fintype.card (Fin 22 × Fin 3) = 66 ∧
    (59 / 100 : ℝ) * (Fintype.card (Fin 22 × Fin 3) : ℝ) ≤
      (completeTripartite66.minDegree : ℝ) ∧
    (Fintype.card (Fin 22 × Fin 3) : ℝ) ^ 2 / 4 <
      (#completeTripartite66.edgeFinset : ℝ) ∧
    (9 / 5 : ℝ) <
      (Fintype.card (Fin 22 × Fin 3) : ℝ) ^ 2 /
        (3 * (4 * (#completeTripartite66.edgeFinset : ℝ) -
          (Fintype.card (Fin 22 × Fin 3) : ℝ) ^ 2)) := by
  refine ⟨completeTripartite66_isTripartitePartition, by decide, ?_, ?_, ?_⟩ <;>
    simp only [Fintype.card_prod, Fintype.card_fin, completeTripartite66_minDegree,
      completeTripartite66_card_edgeFinset] <;>
    norm_num

end Counterexample

end Papers.arxiv_2405_11409
