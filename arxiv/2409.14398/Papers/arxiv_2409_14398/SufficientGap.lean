module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Anna Geisler, "Minimum degree
   k and k-connectedness usually arrive together", arXiv:2409.14398,
   https://arxiv.org/abs/2409.14398, DOI: https://doi.org/10.1016/j.disc.2025.114453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14398.SufficientDistance

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Component-Order Gap Lemma and High-Degree Core Component Gap (Diskin–Geisler)

Section 3 component-order gap lemma (Lemma 3.3, `main.tex` l.181–225) and its
high-degree core component corollary for Sahar Diskin and Anna Geisler, *Minimum degree $k$ and
$k$-connectedness usually arrive together* (`arXiv:2409.14398`).

## Main declarations

- `Papers.arxiv_2409_14398.tendsto_bondMeasure_no_small_boundary_connected`,
  `Papers.arxiv_2409_14398.tendsto_bondMeasure_gap`,
  `Papers.arxiv_2409_14398.tendsto_bondMeasure_highDeg_components_large`.

## Source correspondence

- `main.tex` (`arXiv:2409.14398`):
  - `\label{l: gap}` (Lemma 3.3, `l.181–225`): `tendsto_bondMeasure_no_small_boundary_connected`,
    `tendsto_bondMeasure_gap`.
  - `l.229–230` (components of $G_1[C_1 \setminus K]$ have order $> C d \log n$):
    `tendsto_bondMeasure_highDeg_components_large`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14398

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped Finset Topology ENNReal

/-! ### 5. Lemma 3.3 (`\label{l: gap}`, `main.tex` l.181–225) and `C_p` component gap -/

private noncomputable def bdryAvoidEdges {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (S K : Finset V) : Finset G.edgeSet := by
  classical exact Finset.univ.filter fun e : G.edgeSet ↦
    (e : Sym2 V).Crosses (S : Set V) ∧ ∀ x ∈ K, x ∉ (e : Sym2 V)

private def gapBadSet {V : Type*} (G : SimpleGraph V) (k s : ℕ) : Set (G.edgeSet → Bool) :=
  {ω | ∃ K : Finset V, #K ≤ k ∧ ∃ S : Finset V, Disjoint S K ∧ #S = s ∧
    ((G.bondOpenGraph ω).induce (S : Set V)).Connected ∧
    ({e ∈ (G.bondOpenGraph ω).edgeBoundarySet (S : Set V) | ∀ x ∈ K, x ∉ e}).ncard ≤ s}

private lemma card_bdryAvoidEdges_filter_open {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (ω : G.edgeSet → Bool) (S K : Finset V) :
    #((bdryAvoidEdges G S K).filter fun e ↦ ω e = true) =
      ({e ∈ (G.bondOpenGraph ω).edgeBoundarySet (S : Set V) | ∀ x ∈ K, x ∉ e}).ncard := by
  classical
  have hfin : ({e ∈ (G.bondOpenGraph ω).edgeBoundarySet (S : Set V) | ∀ x ∈ K, x ∉ e}).Finite :=
    (Set.toFinite G.edgeSet).subset fun _ he ↦ edgeSet_mono (G.bondOpenGraph_le ω) he.1.1
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  refine Finset.card_bij (fun (e : G.edgeSet) _ ↦ (e : Sym2 V)) (fun e he ↦ by
      simp only [Finset.mem_filter, bdryAvoidEdges, Finset.mem_univ, true_and] at he
      exact hfin.mem_toFinset.mpr ⟨⟨(G.bondOpenGraph_edgeSet ω).symm ▸ ⟨e.2, he.2⟩, he.1.1⟩,
        he.1.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ by
      obtain ⟨⟨he_open, hcross⟩, havoid⟩ := hfin.mem_toFinset.mp he
      obtain ⟨heG, htrue⟩ := (G.bondOpenGraph_edgeSet ω).subset he_open
      exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcross, havoid⟩, htrue⟩, rfl⟩)

private lemma card_bdryAvoidEdges_le_mul {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (S K : Finset V) :
    #(bdryAvoidEdges G S K) ≤ #S * d := by
  classical
  refine (Finset.card_le_card (t := S.biUnion (incEdges G)) fun ⟨e, heG⟩ he ↦ by
    have hcr := (Finset.mem_filter.mp he).2.1
    induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.crosses_mk_iff.mp hcr with ⟨hx, _⟩ | ⟨hy, _⟩
      · exact Finset.mem_biUnion.mpr ⟨x, hx, (mem_incEdges G x _).mpr (Sym2.mem_mk_left x y)⟩
      · exact Finset.mem_biUnion.mpr ⟨y, hy, (mem_incEdges G y _).mpr (Sym2.mem_mk_right x y)⟩
    ).trans (Finset.card_biUnion_le.trans_eq (by simp [card_incEdges_eq_degree, hreg.degree_eq]))

private lemma mul_sub_le_card_bdryAvoidEdges {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) {S K : Finset V} (hSK : Disjoint S K) :
    #S * (d - #S - #K) ≤ #(bdryAvoidEdges G S K) := by
  classical
  let A : V → Finset G.edgeSet := fun u ↦ incEdges G u ∩ bdryAvoidEdges G S K
  have hdisj : (S : Set V).PairwiseDisjoint A := fun u₁ hu₁ u₂ hu₂ hne ↦
    Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
      have hcr := (Finset.mem_filter.mp (Finset.mem_inter.mp he₁).2).2.1
      rw [eq_mk_of_mem_of_mem hne ((mem_incEdges G u₁ e).mp (Finset.mem_inter.mp he₁).1)
        ((mem_incEdges G u₂ e).mp (Finset.mem_inter.mp he₂).1), Sym2.crosses_mk_iff] at hcr
      rcases hcr with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h hu₂; exact h hu₁]
  have hA_card : ∀ u ∈ S, d - #S - #K ≤ #(A u) := fun u hu ↦ by
    have hsub : ((incEdges G u) \ A u).image (Subtype.val : G.edgeSet → Sym2 V) ⊆
        (S ∪ K).image (fun w ↦ s(u, w)) := fun s hs ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs; rw [Finset.mem_sdiff] at he
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp ((mem_incEdges G u e).mp he.1)
      refine Finset.mem_image.mpr ⟨w, ?_, hw.symm⟩
      by_contra hwSK; rw [Finset.mem_union, not_or] at hwSK
      refine he.2 (Finset.mem_inter.mpr ⟨he.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩)
      · rw [hw, Sym2.crosses_mk_iff]; exact Or.inl ⟨hu, hwSK.1⟩
      · intro x hx hxe; rcases Sym2.mem_iff.mp (hw ▸ hxe) with rfl | rfl
        · exact Finset.disjoint_left.mp hSK hu hx
        · exact hwSK.2 hx
    have hbad : #((incEdges G u) \ A u) ≤ #S + #K := (Finset.card_image_of_injective _
      Subtype.val_injective).symm.trans_le <|
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_union_le S K))
    have hsum := Finset.card_sdiff_add_card_eq_card (s := A u) (t := incEdges G u)
      Finset.inter_subset_left
    rw [card_incEdges_eq_degree, hreg.degree_eq u] at hsum; omega
  exact (by simp : #S * (d - #S - #K) = ∑ _u ∈ S, (d - #S - #K)).trans_le <|
    ((Finset.sum_le_sum hA_card).trans_eq (Finset.card_biUnion hdisj).symm).trans
      (Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right))

private lemma ncard_edgeBoundarySet_le_card_bdryAvoidEdges_add {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (S K : Finset V) :
    (G.edgeBoundarySet (S : Set V)).ncard ≤ #(bdryAvoidEdges G S K) + #K * d := by
  classical
  have hB_eq : #(Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V).Crosses (S : Set V)) =
      (G.edgeBoundarySet (S : Set V)).ncard := by
    rw [G.edgeBoundarySet_def]; exact card_filter_edgeSet_eq_ncard G (·.Crosses (S : Set V))
  refine hB_eq ▸ ((Finset.card_le_card (t := bdryAvoidEdges G S K ∪ K.biUnion (incEdges G))
    fun e he ↦ by
      by_cases havoid : ∀ x ∈ K, x ∉ (e : Sym2 V)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ e, (Finset.mem_filter.mp he).2, havoid⟩)
      · push Not at havoid; obtain ⟨x, hxK, hxe⟩ := havoid
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨x, hxK, (mem_incEdges G x e).mpr hxe⟩)).trans
    (Finset.card_union_le _ _)).trans <| Nat.add_le_add_left
      (Finset.card_biUnion_le.trans_eq (by simp [card_incEdges_eq_degree, hreg.degree_eq])) _

private noncomputable def treeEdges {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (T : G.Subgraph) : Finset G.edgeSet := by
  classical exact Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ T.edgeSet

private lemma card_treeEdges_of_isTree {V : Type*} [Finite V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {T : G.Subgraph} (hT : T.coe.IsTree) :
    #(treeEdges G T) = T.verts.ncard - 1 := by
  classical
  have hcoe_card := hT.ncard_edgeSet_add_one
  have himg : Sym2.map (Subtype.val : T.verts → V) '' T.coe.edgeSet = T.edgeSet := by
    ext e; induction e using Sym2.ind with
    | _ x y =>
      simp only [Set.mem_image, Subgraph.mem_edgeSet]
      refine ⟨fun ⟨e', he', heq⟩ ↦ ?_, fun hxy ↦
        ⟨s(⟨x, T.edge_vert hxy⟩, ⟨y, T.edge_vert (T.adj_symm hxy)⟩), hxy, rfl⟩⟩
      induction e' using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk] at heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact he'; exact T.adj_symm he']
  rw [show #(treeEdges G T) = T.edgeSet.ncard by
      simpa [treeEdges, Set.inter_eq_right.mpr T.edgeSet_subset] using
        card_filter_edgeSet_eq_ncard G (· ∈ T.edgeSet),
    ← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  rw [Nat.card_coe_set_eq] at hcoe_card; have : T.verts.ncard = T.verts.encard.toNat := rfl; omega

private lemma disjoint_treeEdges_bdryAvoidEdges {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (T : G.Subgraph) (S K : Finset V) (hverts : T.verts = (S : Set V)) :
    Disjoint (treeEdges G T : Set G.edgeSet) (bdryAvoidEdges G S K : Set G.edgeSet) := by
  classical
  refine Set.disjoint_left.mpr fun ⟨e, _⟩ heT heB ↦ ?_
  have h1 : e ∈ T.edgeSet := (Finset.mem_filter.mp heT).2
  have h2 : e.Crosses (S : Set V) := (Finset.mem_filter.mp heB).2.1
  induction e using Sym2.ind with
  | _ u v =>
    rw [Subgraph.mem_edgeSet] at h1
    rcases Sym2.crosses_mk_iff.mp h2 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h (Finset.mem_coe.mp (hverts ▸ T.edge_vert (T.adj_symm h1)))
    · exact h (Finset.mem_coe.mp (hverts ▸ T.edge_vert h1))

private lemma exists_rootedSubtree_of_connected_induce {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (ω : G.edgeSet → Bool) {S : Finset V} (hSne : S.Nonempty)
    (hconn : ((G.bondOpenGraph ω).induce (S : Set V)).Connected) :
    ∃ v : V, ∃ T ∈ G.rootedSubtrees v #S,
      T.verts = (S : Set V) ∧ ∀ e ∈ treeEdges G T, ω e = true := by
  classical
  obtain ⟨v, hv⟩ := hSne; obtain ⟨T₀, hT₀le, hT₀⟩ := hconn.exists_isTree_le
  let T : G.Subgraph :=
    { verts := (S : Set V), Adj := fun x y ↦ ∃ (hx : x ∈ S) (hy : y ∈ S), T₀.Adj ⟨x, hx⟩ ⟨y, hy⟩
      adj_sub := fun ⟨_, _, h⟩ ↦ G.bondOpenGraph_le ω (hT₀le h), edge_vert := fun ⟨hx, _, _⟩ ↦ hx
      symm := ⟨fun _ _ ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩⟩ }
  refine ⟨v, T, ⟨hv, by simp [T],
    (show T.coe = T₀ by ext ⟨x, hx⟩ ⟨y, hy⟩; exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hx, hy, h⟩⟩) ▸
      hT₀⟩, rfl, fun ⟨e, heG⟩ he ↦ ?_⟩
  have hmem : e ∈ T.edgeSet := (Finset.mem_filter.mp he).2
  induction e using Sym2.ind with
  | _ x y => rcases Subgraph.mem_edgeSet.mp hmem with ⟨_, _, hadj⟩
             exact ((G.bondOpenGraph_adj ω x y).mp (hT₀le hadj)).2

private lemma gap_fixed_size_rpow_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [G.LocallyFinite] (p : unitInterval) {d k s Mmin : ℕ} {φ α δ γ : ℝ}
    (hreg : G.IsRegularOfDegree d) (hn : 1 ≤ Fintype.card V) (hd : 1 ≤ d) (hs1 : 1 ≤ s)
    (hsM : s ≤ Mmin) (hlog1 : 1 ≤ Real.log (Fintype.card V : ℝ)) (hφ1 : 1 ≤ φ)
    (hdp : (d : ℝ) * (p : ℝ) ≤ Real.log (Fintype.card V : ℝ)) (h1p : 0 < 1 - (p : ℝ))
    (hqd : (1 - (p : ℝ)) ^ d = φ / (Fintype.card V : ℝ)) (hα1 : α ≤ 1)
    (hM_real : α * (d : ℝ) * (s : ℝ) ≤ (Mmin - s : ℕ)) (hφδ : φ ≤ (Fintype.card V : ℝ) ^ δ)
    (hlsqδ : (Real.exp 1 * Real.log (Fintype.card V : ℝ)) ^ 2 ≤ (Fintype.card V : ℝ) ^ δ)
    (hγ : (k : ℝ) + 1 - (α - 2 * δ) * (s : ℝ) ≤ -γ)
    (hM : ∀ K S : Finset V, #K ≤ k → Disjoint S K → #S = s → Mmin ≤ #(bdryAvoidEdges G S K)) :
    (G.bondMeasure p).real (gapBadSet G k s) ≤ ((k : ℝ) + 1) * (Fintype.card V : ℝ) ^ (-γ) := by
  classical
  set n := Fintype.card V; set Ks : Finset (Finset V) := Finset.univ.filter fun K ↦ #K ≤ k
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
  have h1p0 : 0 ≤ 1 - (p : ℝ) := h1p.le; have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hφ0 : 0 ≤ φ := by linarith
  let Ev : Finset V → G.Subgraph → Set (G.edgeSet → Bool) := fun K T ↦
    if Disjoint (Set.toFinite T.verts).toFinset K then
      {ω | ∀ e ∈ treeEdges G T, ω e = true} ∩
        {ω | #((bdryAvoidEdges G (Set.toFinite T.verts).toFinset K).filter
          fun e ↦ ω e = true) ≤ s} else ∅
  have hcover : gapBadSet G k s ⊆ ⋃ K ∈ Ks, ⋃ v ∈ (Finset.univ : Finset V),
      ⋃ T ∈ (G.finite_rootedSubtrees v s).toFinset, Ev K T :=
    fun ω ⟨K, hK, S, hSK, hS, hconn, hbdry⟩ ↦ by
      obtain ⟨v, T, hTmem, hTverts, hTopen⟩ := exists_rootedSubtree_of_connected_induce G ω
        (Finset.card_pos.mp (by omega)) hconn
      have hTfin : (Set.toFinite T.verts).toFinset = S := by ext x; simp [hTverts]
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK⟩)
        (Set.mem_biUnion (Finset.mem_univ v)
          (Set.mem_biUnion ((G.finite_rootedSubtrees v s).mem_toFinset.mpr (hS ▸ hTmem)) ?_))
      simp only [Ev, hTfin, hSK, ↓reduceIte]
      exact ⟨hTopen, by change #((bdryAvoidEdges G S K).filter _) ≤ s
                        rw [card_bdryAvoidEdges_filter_open]; exact hbdry⟩
  have hterm : ∀ K ∈ Ks, ∀ v : V, ∀ T ∈ (G.finite_rootedSubtrees v s).toFinset,
      (G.bondMeasure p).real (Ev K T) ≤
        (p : ℝ) ^ (s - 1) * (Real.exp 1 * Real.log n) ^ s * (1 - (p : ℝ)) ^ (Mmin - s) := by
    intro K hK v T hT; dsimp only [Ev]; split_ifs with hdisj_SK
    · set S := (Set.toFinite T.verts).toFinset
      have hTmem := (G.finite_rootedSubtrees v s).mem_toFinset.mp hT
      have hTverts : T.verts = (S : Set V) := by simp [S]
      have hScard : #S = s := by rw [← Set.ncard_coe_finset, ← hTverts]; exact hTmem.2.1
      have hM_ge := hM K S (Finset.mem_filter.mp hK).2 hdisj_SK hScard
      rw [bondMeasure_real_inter_of_disjoint_blockSigma G p
          (disjoint_treeEdges_bdryAvoidEdges G T S K hTverts)
          (measurableSet_blockSigma_forall_eq G (treeEdges G T) true)
          (measurableSet_blockSigma_card_open_le G (bdryAvoidEdges G S K) s),
        bondMeasure_def, bernoulliHomMeasure_real_forall_true,
        card_treeEdges_of_isTree G hTmem.2.2, hTmem.2.1, ← bondMeasure_def,
        bondMeasure_real_card_open_le, mul_assoc]
      have htail := binomial_tail_le_exp_mul_pow p hd (hsM.trans hM_ge)
        (hScard ▸ card_bdryAvoidEdges_le_mul hreg S K)
      have hmax : max 1 ((d : ℝ) * (p : ℝ)) ≤ Real.log n := max_le hlog1 hdp
      have hpow : (1 - (p : ℝ)) ^ (#(bdryAvoidEdges G S K) - s) ≤ (1 - (p : ℝ)) ^ (Mmin - s) :=
        pow_le_pow_of_le_one h1p0 (sub_le_self 1 hp0) (by omega)
      have hmx0 : 0 ≤ max 1 ((d : ℝ) * (p : ℝ)) := by positivity
      exact mul_le_mul_of_nonneg_left (htail.trans (by gcongr)) (pow_nonneg hp0 _)
    · simp only [measureReal_empty]; positivity
  have hKs : (#Ks : ℝ) ≤ ((k : ℝ) + 1) * (n : ℝ) ^ k := by
    exact_mod_cast (Finset.card_le_card (t := (Finset.range (k + 1)).biUnion fun j ↦
      Finset.powersetCard j (Finset.univ : Finset V)) fun K hK ↦ Finset.mem_biUnion.mpr ⟨#K,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hK).2),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ K, rfl⟩⟩).trans <|
      Finset.card_biUnion_le.trans <| by
        simpa using Finset.sum_le_sum fun j hj ↦ (Nat.choose_le_pow n j).trans
          (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  have htree := sum_ncard_rootedSubtrees_le_of_regular G hreg hs1
  have hstep : (Real.exp 1 * (d : ℝ)) ^ (s - 1) * (p : ℝ) ^ (s - 1) ≤
      (Real.exp 1 * Real.log n) ^ s := by
    rw [← mul_pow, mul_assoc]
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hdp (Real.exp_pos 1).le) _).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
        (by linarith [Real.add_one_le_exp (1 : ℝ)]) hlog1) (Nat.sub_le s 1))
  have hbase : (Real.exp 1 * Real.log n) ^ 2 * (φ * (n : ℝ) ^ (-α)) ≤ (n : ℝ) ^ (-(α - 2 * δ)) :=
    (mul_le_mul hlsqδ (mul_le_mul_of_nonneg_right hφδ (Real.rpow_nonneg hn0.le _))
      (by positivity) (by positivity)).trans_eq <| by
      rw [← mul_assoc, ← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
  have h1p_le := one_sub_thresholdProb_rpow_le hn hφ1 h1p hqd hα1 hM_real
  calc _ ≤ (#Ks : ℝ) * ((∑ v : V, ((G.rootedSubtrees v s).ncard : ℝ)) *
          ((p : ℝ) ^ (s - 1) * (Real.exp 1 * Real.log n) ^ s * (1 - (p : ℝ)) ^ (Mmin - s))) :=
        (measureReal_mono hcover (measure_ne_top _ _)).trans <|
        (measureReal_biUnion_finset_le _ _).trans <|
        (Finset.sum_le_sum fun K hK ↦ (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun v _ ↦ (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun T hT ↦ hterm K hK v T hT))).trans_eq <| by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]; congr 2
          exact Finset.sum_congr rfl fun v _ ↦ by
            rw [Set.ncard_eq_toFinset_card _ (G.finite_rootedSubtrees v s)]
    _ ≤ (((k : ℝ) + 1) * (n : ℝ) ^ k) * (((n : ℝ) * (Real.exp 1 * (d : ℝ)) ^ (s - 1)) *
          ((p : ℝ) ^ (s - 1) * (Real.exp 1 * Real.log n) ^ s * (1 - (p : ℝ)) ^ (Mmin - s))) :=
        mul_le_mul hKs (mul_le_mul_of_nonneg_right htree (by positivity))
          (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity))
          (by positivity)
    _ = ((k : ℝ) + 1) * (n : ℝ) ^ (k + 1) *
          (((Real.exp 1 * (d : ℝ)) ^ (s - 1) * (p : ℝ) ^ (s - 1)) *
            (Real.exp 1 * Real.log n) ^ s) * (1 - (p : ℝ)) ^ (Mmin - s) := by rw [pow_succ]; ring
    _ ≤ ((k : ℝ) + 1) * (n : ℝ) ^ (k + 1) *
          ((Real.exp 1 * Real.log n) ^ s * (Real.exp 1 * Real.log n) ^ s) *
          (φ * (n : ℝ) ^ (-α)) ^ s := by gcongr
    _ = ((k : ℝ) + 1) * (n : ℝ) ^ (k + 1) *
          ((Real.exp 1 * Real.log n) ^ 2 * (φ * (n : ℝ) ^ (-α))) ^ s := by
        rw [← pow_add, ← two_mul, pow_mul, mul_assoc, ← mul_pow]
    _ ≤ ((k : ℝ) + 1) * (n : ℝ) ^ (k + 1) * ((n : ℝ) ^ (-(α - 2 * δ))) ^ s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase s) (by positivity)
    _ ≤ ((k : ℝ) + 1) * (n : ℝ) ^ (-γ) := by
        rw [mul_assoc, ← Real.rpow_natCast (n : ℝ) (k + 1), ← Real.rpow_natCast _ s,
          ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
          (by push_cast; linarith)) (by positivity)

private lemma gap_regime1_cover {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [G.LocallyFinite] (ω : G.edgeSet → Bool) {K S : Finset V} {k : ℕ}
    (hK : #K ≤ k) (hSK : Disjoint S K) (hS2 : 2 ≤ #S) (hSk1 : #S ≤ k + 1)
    (hconn : ((G.bondOpenGraph ω).induce (S : Set V)).Connected)
    (hbdry : ({e ∈ (G.bondOpenGraph ω).edgeBoundarySet (S : Set V) | ∀ x ∈ K, x ∉ e}).ncard ≤ #S) :
    ∃ u : V, ∃ v ∈ G.neighborFinset u,
      #((incEdges G u ∪ incEdges G v).filter fun e ↦ ω e = true) ≤ 5 * k + 3 := by
  classical
  obtain ⟨u, hu, w, hw, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #S)
  obtain ⟨walk⟩ := hconn ⟨u, hu⟩ ⟨w, hw⟩
  cases walk with
  | nil => exact absurd rfl hne
  | @cons _ b _ huv _ =>
    refine ⟨u, b.1, (mem_neighborFinset G u b.1).mpr (G.bondOpenGraph_le ω huv), ?_⟩
    set Fuv : Finset G.edgeSet := (incEdges G u ∪ incEdges G b.1).filter fun e ↦ ω e = true
    let A_in := Fuv.filter fun (e : G.edgeSet) ↦
      ∃ w ∈ S ∪ K, (e : Sym2 V) = s(u, w) ∨ (e : Sym2 V) = s(b.1, w)
    let A_out := Fuv.filter fun (e : G.edgeSet) ↦
      (e : Sym2 V).Crosses (S : Set V) ∧ ∀ x ∈ K, x ∉ (e : Sym2 V)
    have hsub : Fuv ⊆ A_in ∪ A_out := fun e he ↦ by
      obtain ⟨x, hxS, hxuv, hxe⟩ : ∃ x ∈ S, (x = u ∨ x = b.1) ∧ x ∈ (e : Sym2 V) :=
        (Finset.mem_union.mp (Finset.mem_filter.mp he).1).elim
          (fun h ↦ ⟨u, hu, Or.inl rfl, (mem_incEdges G u e).mp h⟩)
          (fun h ↦ ⟨b.1, b.2, Or.inr rfl, (mem_incEdges G b.1 e).mp h⟩)
      obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hxe
      by_cases hySK : y ∈ S ∪ K
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, y, hySK,
          hxuv.elim (fun h ↦ Or.inl (h ▸ hy)) (fun h ↦ Or.inr (h ▸ hy))⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,
          hy ▸ Sym2.crosses_mk_iff.mpr (Or.inl ⟨hxS, fun h ↦ hySK (Finset.mem_union_left _ h)⟩),
          fun z hz hze ↦ ?_⟩)
        rcases Sym2.mem_iff.mp (hy ▸ hze) with rfl | rfl
        · exact Finset.disjoint_left.mp hSK hxS hz
        · exact hySK (Finset.mem_union_right _ hz)
    have hAin : #A_in ≤ 2 * (#S + #K) := by
      have himg : A_in.image (Subtype.val : G.edgeSet → Sym2 V) ⊆
          (S ∪ K).image (fun y ↦ s(u, y)) ∪ (S ∪ K).image (fun y ↦ s(b.1, y)) := fun s hs ↦ by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨_, y, hy, h | h⟩ := Finset.mem_filter.mp he
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hy, h.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, h.symm⟩)
      have := (Finset.card_image_of_injective _ Subtype.val_injective).symm.trans_le
        ((Finset.card_le_card himg).trans (Finset.card_union_le _ _))
      have := Finset.card_image_le (f := fun y ↦ s(u, y)) (s := S ∪ K)
      have := Finset.card_image_le (f := fun y ↦ s(b.1, y)) (s := S ∪ K)
      have := Finset.card_union_le S K; omega
    have hAout : #A_out ≤ #S := (Finset.card_le_card fun e he ↦ by
      simp only [A_out, Fuv, bdryAvoidEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨he.2, he.1.2⟩).trans ((card_bdryAvoidEdges_filter_open G ω S K).symm ▸ hbdry)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega

private lemma component_supp_finset {V : Type*} [Finite V] {H : SimpleGraph V} {U : Set V}
    (c : (H.induce U).ConnectedComponent) :
    ∃ S : Finset V, (S : Set V) = Subtype.val '' c.supp ∧ #S = c.supp.ncard ∧ S.Nonempty ∧
      (H.induce (S : Set V)).Connected ∧ (∀ x ∈ S, x ∈ U) ∧
      (∀ u ∈ S, ∀ w ∉ S, H.Adj u w → w ∉ U) := by
  classical
  let S : Finset V := (Set.toFinite (Subtype.val '' c.supp)).toFinset
  have hScoe : (S : Set V) = Subtype.val '' c.supp := Set.Finite.coe_toFinset _
  let e : ((H.induce U).induce c.supp) ≃g H.induce (Subtype.val '' c.supp) :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
      left_inv := fun ⟨⟨x, hx⟩, hxc⟩ ↦ Subtype.ext (Subtype.ext
        (Classical.choose_spec (⟨⟨x, hx⟩, hxc, rfl⟩ : x ∈ Subtype.val '' c.supp)).2)
      right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (Classical.choose_spec hy).2
      map_rel_iff' := fun {_ _} ↦ Iff.rfl }
  refine ⟨S, hScoe, by rw [← Set.ncard_coe_finset, hScoe,
      Set.ncard_image_of_injective _ Subtype.val_injective],
    (let ⟨x, hx⟩ := c.nonempty_supp; ⟨x.1, Finset.mem_coe.mp (hScoe.symm ▸ ⟨x, hx, rfl⟩)⟩),
    hScoe.symm ▸ e.connected_iff.mp c.maximal_connected_induce_supp.prop,
    fun x hx ↦ let ⟨⟨_, hxU⟩, _, rfl⟩ := hScoe ▸ Finset.mem_coe.mpr hx; hxU,
    fun u hu w hw huw hwU ↦ ?_⟩
  obtain ⟨⟨u', hu'U⟩, hu'c, rfl⟩ := hScoe ▸ Finset.mem_coe.mpr hu
  have hadj' : (H.induce U).Adj ⟨u', hu'U⟩ ⟨w, hwU⟩ := huw
  have hwc : (⟨w, hwU⟩ : U) ∈ c.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hu'c ⊢
    exact (ConnectedComponent.eq.mpr hadj'.reachable.symm).trans hu'c
  exact hw (Finset.mem_coe.mp (hScoe.symm ▸ ⟨⟨w, hwU⟩, hwc, rfl⟩))

section GapTheorems

variable {V : ℕ → Type*} [∀ m, Fintype (V m)]
  (G : ∀ m, SimpleGraph (V m)) [∀ m, (G m).LocallyFinite]
  {d : ℕ → ℕ} {a : ℝ} (ha : 0 < a) (hd_tendsto : Tendsto d atTop atTop)
  (hd_le : ∀ᶠ m in atTop, (d m : ℝ) ≤ (Fintype.card (V m) : ℝ) ^ (1 - a))
  (hreg : ∀ᶠ m in atTop, (G m).IsRegularOfDegree (d m))
  {φ : ℕ → ℝ} (hφ_tendsto : Tendsto φ atTop atTop)
  (hφ_subpoly : ∀ δ > (0 : ℝ), ∀ᶠ m in atTop, φ m ≤ (Fintype.card (V m) : ℝ) ^ δ)
  {ε C : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (hC : 0 < C)
  (hloc : ∀ᶠ m in atTop, ∀ U : Set (V m),
    (U.ncard : ℝ) ≤ C * (d m : ℝ) * Real.log (Fintype.card (V m)) →
      (1 - ε) * (d m : ℝ) * (U.ncard : ℝ) ≤ (((G m).edgeBoundarySet U).ncard : ℝ))

include ha hd_tendsto hd_le hreg hφ_tendsto hφ_subpoly hε0 hε hC hloc

/-- Under local near-regular expansion `(P2)`, whp under `thresholdProb |V m| (d m) (φ m)`, every
connected `S` disjoint from `K` (`#K ≤ k`) of order `2 ≤ #S ≤ C * d * log n` has strictly more
than `#S` open boundary edges avoiding `K`. -/
theorem tendsto_bondMeasure_no_small_boundary_connected (k : ℕ) :
    Tendsto (fun m ↦ ((G m).bondMeasure (thresholdProb (Fintype.card (V m)) (d m) (φ m))).real
        {ω | ∀ K : Finset (V m), #K ≤ k → ∀ S : Finset (V m), Disjoint S K →
          2 ≤ #S → (#S : ℝ) ≤ C * (d m : ℝ) * Real.log (Fintype.card (V m)) →
          (((G m).bondOpenGraph ω).induce (S : Set (V m))).Connected →
            #S < ({e ∈ ((G m).bondOpenGraph ω).edgeBoundarySet (S : Set (V m)) |
              ∀ x ∈ K, x ∉ e}).ncard}) atTop (𝓝 1) := by
  classical
  obtain ⟨hd_le_n, hn_tendsto⟩ := tendsto_card_of_hd ha hd_tendsto hd_le
  have hnR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn_tendsto
  have hsqrt_tendsto : Tendsto (fun m ↦ Nat.sqrt (d m)) atTop atTop := tendsto_atTop.mpr fun b ↦
    (hd_tendsto.eventually_ge_atTop (b * b)).mono fun _ hm ↦ Nat.le_sqrt.mpr hm
  set R : ℕ := 5 * k + 3; set η : ℝ := 1 / (12 * ((k : ℝ) + 2)); set θ : ℝ := (1 - ε) / 4
  have hη : 0 < η := by positivity
  have hθ : 0 < θ := by dsimp only [θ]; linarith
  have hu₁ := tendsto_poly_log_phi_div_rpow hn_tendsto (hφ_tendsto.eventually_ge_atTop 0) hφ_subpoly
    ((R + 1 : ℝ) * (2 : ℝ) ^ R) (by positivity) R 2 (γ := a / 2) (by positivity)
  have hmul : ∀ c > (0 : ℝ), Tendsto (fun m ↦ ((k : ℝ) + 1) * (Fintype.card (V m) : ℝ) ^ (-c))
      atTop (𝓝 0) := fun c hc ↦ by
    simpa using (tendsto_const_nhds (x := (k : ℝ) + 1)).mul ((tendsto_rpow_neg_atTop hc).comp hnR)
  refine tendsto_bondMeasure_compl_eq_one G _ _ (by
    simpa using (hu₁.add (hmul (1 / 4) (by norm_num))).add (hmul 1 zero_lt_one)) ?_
  filter_upwards [hreg, hd_le, hd_le_n, hloc, hd_tendsto.eventually_ge_atTop (R + 2),
    eventually_thresholdProb_basics hd_tendsto hn_tendsto hφ_tendsto hφ_subpoly,
    hφ_subpoly η hη, hφ_subpoly θ hθ,
    eventually_inv_one_sub_thresholdProb_pow_le hd_tendsto hn_tendsto hφ_tendsto hφ_subpoly
      (R + 1) (by positivity : 0 < a / 2),
    eventually_mul_log_pow_le_rpow hn_tendsto (by positivity : 0 < (Real.exp 1) ^ 2) 2 hη,
    eventually_mul_log_pow_le_rpow hn_tendsto (by positivity : 0 < (Real.exp 1) ^ 2) 2 hθ,
    eventually_mul_log_pow_le_rpow hn_tendsto hC 1 zero_lt_one,
    hsqrt_tendsto.eventually_ge_atTop (k + 1),
    (tendsto_natCast_atTop_atTop.comp hd_tendsto).eventually_ge_atTop (4 / η ^ 2),
    (tendsto_natCast_atTop_atTop.comp hd_tendsto).eventually_ge_atTop (2 / θ),
    (tendsto_natCast_atTop_atTop.comp hsqrt_tendsto).eventually_ge_atTop
      (max (2 * (k : ℝ) / θ) (((k : ℝ) + 4) / θ))] with
      m hm_reg hm_dle hm_dn hm_loc hm_dR ⟨hn1, hd1, hlog1, hm_φ1, _, hdp, h1p_pow⟩
      hm_φη hm_φθ hm_inv1 hm_lsqη hm_lsqθ hm_Clog hm_sqk1 hm_dη hm_dθ hm_sqθ
  let _ : Fintype (G m).edgeSet := Fintype.ofFinite _
  dsimp only [Function.comp_apply] at hm_dη hm_dθ hm_sqθ
  set n := Fintype.card (V m); set p := thresholdProb n (d m) (φ m); set μ := (G m).bondMeasure p
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; have hd0 : (0 : ℝ) < d m := Nat.cast_pos.mpr hd1
  have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
  let E1 : Set ((G m).edgeSet → Bool) := ⋃ u ∈ (Finset.univ : Finset (V m)),
    ⋃ v ∈ (G m).neighborFinset u,
      {ω | #((incEdges (G m) u ∪ incEdges (G m) v).filter fun e ↦ ω e = true) ≤ R}
  let E2 := ⋃ s ∈ Finset.Icc (k + 2) (Nat.sqrt (d m)), gapBadSet (G m) k s
  let E3 := ⋃ s ∈ Finset.Ioc (Nat.sqrt (d m)) (Nat.floor (C * (d m : ℝ) * Real.log n)),
    gapBadSet (G m) k s
  have hsplit : ({ω : (G m).edgeSet → Bool | ∀ K : Finset (V m), #K ≤ k →
      ∀ S : Finset (V m), Disjoint S K → 2 ≤ #S → (#S : ℝ) ≤ C * (d m : ℝ) * Real.log n →
      (((G m).bondOpenGraph ω).induce (S : Set (V m))).Connected →
      #S < ({e ∈ ((G m).bondOpenGraph ω).edgeBoundarySet (S : Set (V m)) |
        ∀ x ∈ K, x ∉ e}).ncard})ᶜ ⊆ (E1 ∪ E2) ∪ E3 := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨K, hK, S, hSK, hS2, hSC, hconn, hbdry⟩ := hω
    by_cases h1 : #S ≤ k + 1
    · obtain ⟨u, v, hv, hc⟩ := gap_regime1_cover (G m) ω hK hSK hS2 h1 hconn hbdry
      exact Or.inl (Or.inl (Set.mem_biUnion (Finset.mem_univ u) (Set.mem_biUnion hv hc)))
    · by_cases h2 : #S ≤ Nat.sqrt (d m)
      · exact Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
          ⟨K, hK, S, hSK, rfl, hconn, hbdry⟩))
      · exact Or.inr (Set.mem_biUnion (Finset.mem_Ioc.mpr ⟨by omega, Nat.le_floor hSC⟩)
          ⟨K, hK, S, hSK, rfl, hconn, hbdry⟩)
  have hE1 : μ.real E1 ≤ ((R + 1 : ℝ) * (2 : ℝ) ^ R) * (Real.log n) ^ R * (φ m) ^ 2 *
      (n : ℝ) ^ (-(a / 2)) := by
    refine (bondMeasure_real_biUnion_adj_le (G m) hm_reg hn1 hm_dle (by omega)
      (B := (R + 1 : ℝ) * (2 * Real.log n) ^ R) (by positivity) p hm_inv1.1 h1p_pow hm_inv1.2
      fun u v hv ↦ ?_).trans_eq (by rw [mul_pow]; ring)
    have hcard := card_incEdges_union_of_adj hm_reg ((mem_neighborFinset (G m) u v).mp hv)
    exact (bondMeasure_real_card_open_le_log (G m) p (d := 2 * d m) (r := R) (M := 2 * d m - 1)
      (L := 2 * Real.log n) (by linarith) (by push_cast; linarith) hcard.ge (by omega)
      (by omega)).trans_eq (by rw [show 2 * d m - 1 - R = 2 * d m - (R + 1) by omega])
  have hE2 : μ.real E2 ≤ ((k : ℝ) + 1) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h2sq_le : 2 * (Nat.sqrt (d m) : ℝ) ≤ η * (d m : ℝ) := by
      have hsq : ((Nat.sqrt (d m) : ℝ)) ^ 2 ≤ d m := by rw [sq]; exact_mod_cast Nat.sqrt_le (d m)
      have h1 : 4 ≤ η ^ 2 * (d m : ℝ) := by
        linarith only [(div_le_iff₀ (sq_pos_of_pos hη)).mp hm_dη]
      nlinarith only [hsq, h1, Nat.cast_nonneg (α := ℝ) (Nat.sqrt (d m)), mul_nonneg hη.le hd0.le]
    have h2sq_nat : 2 * Nat.sqrt (d m) ≤ d m := by
      have hη1 : η ≤ 1 := by
        dsimp only [η]; rw [div_le_one (by positivity)]
        linarith only [Nat.cast_nonneg (α := ℝ) k]
      exact_mod_cast h2sq_le.trans (mul_le_of_le_one_left hd0.le hη1)
    have hBad2 : ∀ s ∈ Finset.Icc (k + 2) (Nat.sqrt (d m)),
        μ.real (gapBadSet (G m) k s) ≤ ((k : ℝ) + 1) * (n : ℝ) ^ (-(3 / 4 : ℝ)) := fun s hs ↦ by
      obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Icc.mp hs
      refine gap_fixed_size_rpow_le (G m) p (k := k) (s := s) (Mmin := s * (d m - s - k))
        (α := 1 - η) (δ := η) (γ := 3 / 4) hm_reg hn1 hd1 (by omega)
        (by simpa using Nat.mul_le_mul_left s (by omega : 1 ≤ d m - s - k))
        hlog1 hm_φ1 hdp hm_inv1.1 h1p_pow (by linarith only [hη]) ?_ hm_φη
        (by rw [mul_pow]; exact hm_lsqη) ?_ fun K S hK hSK hS ↦
          (Nat.mul_le_mul_left s (by omega : d m - s - k ≤ d m - s - #K)).trans
            (hS ▸ mul_sub_le_card_bdryAvoidEdges hm_reg hSK)
      · have hle_nat : (d m - 2 * Nat.sqrt (d m)) * s ≤ s * (d m - s - k) - s := by
          rw [show s * (d m - s - k) - s = s * (d m - s - k - 1) by
            symm; rw [Nat.mul_sub_left_distrib, mul_one], mul_comm]
          exact Nat.mul_le_mul_left s (by omega)
        exact (mul_le_mul_of_nonneg_right (by
          rw [Nat.cast_sub h2sq_nat, Nat.cast_mul, Nat.cast_ofNat]; linarith only [h2sq_le] :
          (1 - η) * (d m : ℝ) ≤ ((d m - 2 * Nat.sqrt (d m) : ℕ) : ℝ))
          (Nat.cast_nonneg s)).trans (by exact_mod_cast hle_nat)
      · have h3η : 3 * η * ((k : ℝ) + 2) = 1 / 4 := by
          dsimp only [η]; field_simp [show (k : ℝ) + 2 ≠ 0 by positivity]; ring
        have h13 : 0 ≤ 1 - 3 * η := by nlinarith only [h3η, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        have hprod := mul_nonneg h13 (sub_nonneg.mpr (by exact_mod_cast hs_lo : (k : ℝ) + 2 ≤ s))
        linarith only [h3η, hprod]
    have hcard : (#(Finset.Icc (k + 2) (Nat.sqrt (d m))) : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      (Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega : _ ≤ Nat.sqrt (d m))).trans <|
        (show (Nat.sqrt (d m) : ℝ) = (((Nat.sqrt (d m) : ℝ)) ^ 2) ^ (1 / 2 : ℝ) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num).trans_le
        (Real.rpow_le_rpow (sq_nonneg _)
          (by rw [sq]; exact_mod_cast (Nat.sqrt_le (d m)).trans hm_dn) (by norm_num))
    exact (((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hBad2)).trans <| by
      simpa using mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq <| by
      rw [mul_left_comm, ← Real.rpow_add hn0]; congr 2; norm_num
  have hE3 : μ.real E3 ≤ ((k : ℝ) + 1) * (n : ℝ) ^ (-(1 : ℝ)) := by
    have hBad3 : ∀ s ∈ Finset.Ioc (Nat.sqrt (d m)) (Nat.floor (C * (d m : ℝ) * Real.log n)),
        μ.real (gapBadSet (G m) k s) ≤ ((k : ℝ) + 1) * (n : ℝ) ^ (-(3 : ℝ)) := fun s hs ↦ by
      obtain ⟨hs_gt, hs_fl⟩ := Finset.mem_Ioc.mp hs
      have hsC : (s : ℝ) ≤ C * (d m : ℝ) * Real.log n :=
        (Nat.cast_le.mpr hs_fl).trans (Nat.floor_le (by positivity))
      have hsqs : (Nat.sqrt (d m) : ℝ) ≤ s := by exact_mod_cast hs_gt.le
      set Mmin : ℕ := Nat.ceil ((1 - ε) * (d m : ℝ) * (s : ℝ) - (k : ℝ) * (d m : ℝ))
      have h2k : 2 * (k : ℝ) ≤ (s : ℝ) * θ :=
        (div_le_iff₀ hθ).mp ((le_max_left _ _).trans (hm_sqθ.trans hsqs))
      have hk4 : (k : ℝ) + 4 ≤ (s : ℝ) * θ :=
        (div_le_iff₀ hθ).mp ((le_max_right _ _).trans (hm_sqθ.trans hsqs))
      have h2d : 2 ≤ (d m : ℝ) * θ := (div_le_iff₀ hθ).mp hm_dθ
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      have hM_real : (1 - ε - θ) * (d m : ℝ) * (s : ℝ) ≤ (Mmin : ℝ) - (s : ℝ) := by
        nlinarith only [Nat.le_ceil ((1 - ε) * (d m : ℝ) * (s : ℝ) - (k : ℝ) * (d m : ℝ)),
          h2k, h2d, hd0, hs0]
      have hsM : s ≤ Mmin := by
        exact_mod_cast (show (s : ℝ) ≤ Mmin by
          linarith only [hM_real, mul_nonneg (mul_nonneg (show 0 ≤ 1 - ε - θ by
            dsimp only [θ]; linarith only [hε]) hd0.le) hs0])
      refine gap_fixed_size_rpow_le (G m) p (k := k) (s := s) (Mmin := Mmin) (α := 1 - ε - θ)
        (δ := θ) (γ := 3) hm_reg hn1 hd1 (by omega) hsM hlog1 hm_φ1 hdp hm_inv1.1 h1p_pow
        (by linarith only [hε0, hθ]) (by rw [Nat.cast_sub hsM]; exact hM_real) hm_φθ
        (by rw [mul_pow]; exact hm_lsqθ) (by dsimp only [θ] at hk4 ⊢; linarith only [hk4])
        fun K S hK _ hS ↦ Nat.ceil_le.mpr <| by
          have hSnc : ((S : Set (V m)).ncard : ℝ) = s := by rw [Set.ncard_coe_finset, hS]
          have hlocS := hm_loc (S : Set (V m)) (hSnc ▸ hsC); rw [hSnc] at hlocS
          have hbdR : (((G m).edgeBoundarySet (S : Set (V m))).ncard : ℝ) ≤
              (#(bdryAvoidEdges (G m) S K) : ℝ) + (#K : ℝ) * (d m : ℝ) := by
            exact_mod_cast ncard_edgeBoundarySet_le_card_bdryAvoidEdges_add hm_reg S K
          linarith only [hlocS, hbdR,
            mul_le_mul_of_nonneg_right (show (#K : ℝ) ≤ k by exact_mod_cast hK) hd0.le]
    have hcard : (#(Finset.Ioc (Nat.sqrt (d m)) (Nat.floor (C * (d m : ℝ) * Real.log n))) : ℝ) ≤
        (n : ℝ) ^ 2 := ((Nat.cast_le.mpr (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)).trans
      (Nat.floor_le (by positivity))).trans <| by
        rw [sq, mul_comm C, mul_assoc]
        exact mul_le_mul (by exact_mod_cast hm_dn) (by simpa [Real.rpow_one] using hm_Clog)
          (by positivity) hn0.le
    exact (((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum hBad3)).trans
      (show _ ≤ (n : ℝ) ^ 2 * (((k : ℝ) + 1) * (n : ℝ) ^ (-(3 : ℝ))) by
        rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity))
      ).trans_eq <| by
      rw [mul_left_comm, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn0]; congr 2; norm_num
  have hmono : μ.real _ ≤ μ.real ((E1 ∪ E2) ∪ E3) := measureReal_mono hsplit (measure_ne_top _ _)
  linarith only [hmono, hE1, hE2, hE3, measureReal_union_le (μ := μ) (E1 ∪ E2) E3,
    measureReal_union_le (μ := μ) E1 E2]

/-- Under local near-regular expansion `(P2)`, whp under `thresholdProb |V m| (d m) (φ m)`, for
every `K : Finset (V m)` with `#K ≤ k`, no connected component of
`((G m).bondOpenGraph ω).induce ((K : Set (V m))ᶜ)` has order in `[2, C * d * log n]`. -/
theorem tendsto_bondMeasure_gap (k : ℕ) :
    Tendsto (fun m ↦ ((G m).bondMeasure (thresholdProb (Fintype.card (V m)) (d m) (φ m))).real
        {ω | ∀ K : Finset (V m), #K ≤ k →
          ∀ c : (((G m).bondOpenGraph ω).induce ((K : Set (V m))ᶜ)).ConnectedComponent,
            ¬ (2 ≤ c.supp.ncard ∧
              (c.supp.ncard : ℝ) ≤ C * (d m : ℝ) * Real.log (Fintype.card (V m)))})
      atTop (𝓝 1) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_bondMeasure_no_small_boundary_connected
      G ha hd_tendsto hd_le hreg hφ_tendsto hφ_subpoly hε0 hε hC hloc k)
    tendsto_const_nhds (Eventually.of_forall fun m ↦ measureReal_mono fun ω hω K hk c ⟨h2, hC'⟩ ↦ by
      obtain ⟨S, _, hScard, _, hconn, hSU, hout⟩ := component_supp_finset c
      have hgt := hω K hk S (Finset.disjoint_left.mpr hSU) (hScard.symm ▸ h2) (hScard ▸ hC') hconn
      rw [show {e ∈ ((G m).bondOpenGraph ω).edgeBoundarySet (S : Set (V m)) | ∀ x ∈ K, x ∉ e} = ∅
        by ext e; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
           intro hbd havoid; induction e using Sym2.ind with
           | _ u v =>
             rw [mem_edgeBoundarySet_mk] at hbd; rcases hbd.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
             · exact hout u hu v hv hbd.1 fun hvK ↦ havoid v hvK (Sym2.mem_mk_right u v)
             · exact hout v hv u hu hbd.1.symm fun huK ↦ havoid u huK (Sym2.mem_mk_left u v),
        Set.ncard_empty] at hgt; omega) (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- **High-degree core component gap**: letting `C_p ω` be the vertices of open degree at least `k`,
whp under `thresholdProb |V m| (d m) (φ m)` every connected component of
`((G m).bondOpenGraph ω).induce (C_p ω \ K)` for `#K < k` has order strictly exceeding
`C * d * log n`. -/
theorem tendsto_bondMeasure_highDeg_components_large (k : ℕ) :
    Tendsto (fun m ↦ ((G m).bondMeasure (thresholdProb (Fintype.card (V m)) (d m) (φ m))).real
        {ω | ∀ K : Finset (V m), #K < k →
          ∀ c : (((G m).bondOpenGraph ω).induce
            ({v : V m | k ≤ (((G m).bondOpenGraph ω).neighborSet v).ncard} \
              (K : Set (V m)))).ConnectedComponent,
            C * (d m : ℝ) * Real.log (Fintype.card (V m)) < (c.supp.ncard : ℝ)}) atTop (𝓝 1) := by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_bondMeasure_inter_one G _ _ _
    (tendsto_bondMeasure_inter_one G _ _ _
      (tendsto_bondMeasure_no_small_boundary_connected G ha hd_tendsto hd_le hreg
        hφ_tendsto hφ_subpoly hε0 hε hC hloc k)
      (tendsto_bondMeasure_no_adj_lt_degree G ha hd_tendsto hd_le hreg hφ_tendsto
        hφ_subpoly (k + 1)))
    (tendsto_bondMeasure_no_two_lt_degree_neighbors G ha hd_tendsto hd_le hreg hφ_tendsto
      hφ_subpoly k)) tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards with m
  refine measureReal_mono fun ω ⟨⟨hbdry, hadj_lt⟩, htwo_lt⟩ K hK c ↦ ?_
  by_contra hle; push Not at hle; let H := (G m).bondOpenGraph ω
  obtain ⟨S, _, hScard, hSne, hconn, hSU, hout⟩ := component_supp_finset c
  have hout_lt : ∀ u ∈ S, ∀ w ∉ S, w ∉ K → H.Adj u w → (H.neighborSet w).ncard < k :=
    fun u hu w hwS hwK huw ↦ lt_of_not_ge fun hge ↦ hout u hu w hwS huw ⟨hge, hwK⟩
  by_cases hS1 : #S = 1
  · obtain ⟨v, hvS⟩ := Finset.card_eq_one.mp hS1
    have hv_mem : v ∈ S := hvS ▸ Finset.mem_singleton_self v
    obtain ⟨w, hwN, hwK⟩ := Set.not_subset.mp (fun hsub : H.neighborSet v ⊆ (K : Set (V m)) ↦ by
      have : k ≤ (H.neighborSet v).ncard := (hSU v hv_mem).1
      have := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset K); omega)
    have hw_lt := hout_lt v hv_mem w (hvS ▸ Finset.mem_singleton.not.mpr (H.ne_of_adj hwN).symm)
      hwK hwN
    have hv_le : (H.neighborSet v).ncard ≤ #K + 1 := (Set.ncard_le_ncard (t := (K : Set (V m)) ∪
      {w}) (fun w' hw' ↦ by
        by_cases hw'K : w' ∈ K
        · exact Or.inl hw'K
        · right; rw [Set.mem_singleton_iff]; by_contra hne
          exact htwo_lt v w' w hne hw' hwN ⟨hout_lt v hv_mem w'
            (hvS ▸ Finset.mem_singleton.not.mpr (H.ne_of_adj hw').symm) hw'K hw', hw_lt⟩)
      (Set.toFinite _)).trans <| (Set.ncard_union_le _ _).trans_eq
        (by rw [Set.ncard_coe_finset, Set.ncard_singleton])
    dsimp only [H] at hv_le hw_lt
    exact hadj_lt v w ((G m).bondOpenGraph_le ω hwN) ⟨by omega, by omega⟩
  · have hS2 : 2 ≤ #S := by have := Finset.card_pos.mpr hSne; omega
    have hgt := hbdry K hK.le S (Finset.disjoint_left.mpr fun x hx ↦ (hSU x hx).2) hS2
      (hScard ▸ hle) hconn
    set Eout := {e ∈ H.edgeBoundarySet (S : Set (V m)) | ∀ x ∈ K, x ∉ e}
    have hEfin : Eout.Finite := Set.toFinite _
    have hle_S : Eout.ncard ≤ #S := by
      rw [← hEfin.coe_toFinset, Set.ncard_coe_finset]; obtain ⟨v₀, hv₀⟩ := hSne
      have hex : ∀ e ∈ hEfin.toFinset,
          ∃ u ∈ S, ∃ w ∉ S, w ∉ K ∧ H.Adj u w ∧ e = s(u, w) := fun e he ↦ by
        obtain ⟨hbd, hav⟩ := hEfin.mem_toFinset.mp he
        induction e using Sym2.ind with
        | _ u v =>
          rw [H.mem_edgeBoundarySet_mk] at hbd; rcases hbd.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
          · exact ⟨u, hu, v, hv, fun hvK ↦ hav v hvK (Sym2.mem_mk_right u v), hbd.1, rfl⟩
          · exact ⟨v, hv, u, hu, fun huK ↦ hav u huK (Sym2.mem_mk_left u v),
              hbd.1.symm, Sym2.eq_swap⟩
      refine Finset.card_le_card_of_injOn
        (fun e ↦ if he : e ∈ hEfin.toFinset then Classical.choose (hex e he) else v₀)
        (fun e he ↦ by
          change (if h : e ∈ hEfin.toFinset then Classical.choose (hex e h) else v₀) ∈ S
          split_ifs with h' <;> [exact (Classical.choose_spec (hex e h')).1; exact hv₀])
        (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      simp only [Finset.mem_coe] at he₁ he₂; simp only [he₁, he₂, ↓reduceDIte] at heq
      set u := Classical.choose (hex e₁ he₁)
      obtain ⟨huS, w₁, hw₁S, hw₁K, hadj₁, he₁_eq⟩ := Classical.choose_spec (hex e₁ he₁)
      obtain ⟨_, w₂, hw₂S, hw₂K, hadj₂, he₂_eq⟩ := Classical.choose_spec (hex e₂ he₂)
      rw [← heq] at hadj₂ he₂_eq
      have hw12 : w₁ = w₂ := by
        by_contra hne; exact htwo_lt u w₁ w₂ hne hadj₁ hadj₂
          ⟨hout_lt u huS w₁ hw₁S hw₁K hadj₁, hout_lt u huS w₂ hw₂S hw₂K hadj₂⟩
      rw [he₁_eq, he₂_eq, hw12]
    exact absurd hle_S (not_le.mpr hgt)

end GapTheorems

end Papers.arxiv_2409_14398
